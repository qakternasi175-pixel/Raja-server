'use strict';
/**
 * Raja Battle Royale — online game server
 * Rooms (6-char code), quick matchmaking (max 20/room), lobby sync,
 * host-started matches, in-match state relay, chat, and an admin API.
 * Deploy on Render free tier.
 *
 * Security notes (2027-01-02 audit):
 * - Every client field is validated / rebuilt server-side before relay;
 *   raw client objects are never broadcast as-is.
 * - Per-connection and per-IP rate limits, payload caps, room/player caps.
 * - Friend requests and squad invites are tracked server-side: a response
 *   is only honoured if a matching pending request/invite exists (IDOR fix).
 * - Admin key is compared in constant time and failed attempts are
 *   rate-limited per IP. The key itself only ever lives in the
 *   ADMIN_KEY environment variable — never in client code.
 * - A 10-digit UID is a public identifier, not a credential. Optional
 *   uidToken binding (hello.uidToken, stored only as a SHA-256 hash)
 *   lets an updated client claim its UID; set REQUIRE_UID_TOKEN=1 once
 *   all clients send one. Bindings are in-memory, so they reset when
 *   the free server restarts — real account auth (verified Google ID
 *   token + persistent store) is still the long-term fix.
 */
const http = require('http');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const ADMIN_KEY = process.env.ADMIN_KEY || '';
const REQUIRE_UID_TOKEN = process.env.REQUIRE_UID_TOKEN === '1';
const MAX_PLAYERS = 20; // per room
const MAX_TOTAL_PLAYERS = Number(process.env.MAX_TOTAL_PLAYERS) || 2000;
const MAX_ROOMS = Number(process.env.MAX_ROOMS) || 500;
const MAX_CONN_PER_IP = Number(process.env.MAX_CONN_PER_IP) || 30; // CGNAT-friendly
const MAX_KNOWN_PROFILES = 10000;
const MAX_WS_PAYLOAD = 131072; // 128 KiB; SDP offers are ~10-30 KiB
const MAX_HTTP_BODY = 16384;
const STATE_MIN_INTERVAL_MS = 50; // throttle state relay per player (~20/s)
const FRIEND_REQUEST_TTL_MS = 10 * 60 * 1000;
const SQUAD_INVITE_TTL_MS = 5 * 60 * 1000;
const MAX_PENDING_FRIEND_REQUESTS = 20; // incoming, per target UID
const MAX_PENDING_SQUAD_INVITES = 20; // incoming, per target UID
// --- Matchmaking (step 1) ---
const QUICK_MATCH_TIMEOUT_MS = Number(process.env.QUICK_MATCH_TIMEOUT_MS) || 30000;
const startedAt = Date.now();

const MODES = new Set(['battle-royale', 'classic', 'ranked', 'fast', 'bighead',
  'clash', 'csranked', 'lonewolf', 'guildwar', 'social', 'custom']);
const MAPS = new Set(['island', 'desert', 'jungle', 'city', 'kingdom']);
const ROOM_CODE_RE = /^[ABCDEFGHJKMNPQRSTUVWXYZ23456789]{6}$/;

/** @type {Map<string, object>} roomCode -> room */
const rooms = new Map();
/** @type {Map<string, object>} playerId -> player */
const players = new Map();
/** Friends: uid -> online player; uid -> last known profile (in-memory;
 *  friend lists themselves are kept on each player's phone). */
const onlineByUid = new Map();
const knownProfiles = new Map();
/** Pending friend requests / squad invites, keyed "fromUid->toUid[:code]".
 *  A response without a matching pending entry is dropped. */
const pendingFriendRequests = new Map();
const pendingSquadInvites = new Map();
/** ip -> {count, adminFails:[timestamps]} */
const ipState = new Map();
const validUid = u => /^\d{10}$/.test(String(u || ''));

/** Strip control chars and markup-significant chars from display text. */
function cleanText(v, max, fallback) {
  const s = String(v == null ? '' : v)
    .replace(/[\u0000-\u001f\u007f<>&"'`\\]/g, '')
    .replace(/\s+/g, ' ').trim().slice(0, max);
  return s || fallback || '';
}
function cleanMode(v) { return MODES.has(v) ? v : 'classic'; }
function cleanMap(v) { return MAPS.has(v) ? v : 'island'; }
function finiteNum(v, min, max) {
  const n = Number(v);
  return Number.isFinite(n) ? Math.min(max, Math.max(min, n)) : null;
}
function sha256(s) { return crypto.createHash('sha256').update(String(s)).digest(); }

/** Sliding-window rate limit. Returns true if allowed. */
function rateOk(store, key, limit, windowMs) {
  const now = Date.now();
  let arr = store.get(key);
  if (!arr) { arr = []; store.set(key, arr); }
  while (arr.length && now - arr[0] >= windowMs) arr.shift();
  if (arr.length >= limit) return false;
  arr.push(now);
  return true;
}
const playerRate = (p, key, limit, windowMs) => rateOk(p.buckets, key, limit, windowMs);

function clientIp(req) {
  // On Render the socket peer is the platform proxy and the real client
  // is appended to X-Forwarded-For; take the last entry (earlier ones
  // can be spoofed by the client). Locally there is no header.
  const xff = req.headers && req.headers['x-forwarded-for'];
  if (xff) {
    const parts = String(xff).split(',').map(s => s.trim()).filter(Boolean);
    if (parts.length) return parts[parts.length - 1].slice(0, 64);
  }
  return (req.socket && req.socket.remoteAddress) || 'unknown';
}
function ipEntry(ip) {
  let e = ipState.get(ip);
  if (!e) { e = { count: 0, adminFails: [] }; ipState.set(ip, e); }
  return e;
}

function publicProfile(p) {
  return { uid: p.uid, name: p.name, level: p.level, rank: p.rank,
    online: true, inMatch: !!(p.roomCode && rooms.get(p.roomCode) &&
      rooms.get(p.roomCode).state === 'playing') };
}
function knownProfileView(k) {
  // Explicit fields only — never spread the stored record (it may hold
  // the uidToken hash, which must never leave the server).
  return { uid: k.uid, name: k.name, level: k.level, rank: k.rank,
    online: false, inMatch: false, lastSeen: k.lastSeen };
}
function rememberProfile(player) {
  if (!player.uid) return;
  const prev = knownProfiles.get(player.uid);
  knownProfiles.set(player.uid, {
    uid: player.uid, name: player.name, level: player.level, rank: player.rank,
    lastSeen: Date.now(),
    tokenHash: player.tokenHash || (prev && prev.tokenHash) || null,
  });
  if (knownProfiles.size > MAX_KNOWN_PROFILES) {
    // Drop oldest-seen first; memory must stay bounded.
    const sorted = [...knownProfiles.values()].sort((a, b) => a.lastSeen - b.lastSeen);
    for (let i = 0; i < sorted.length && knownProfiles.size > MAX_KNOWN_PROFILES; i++) {
      if (!onlineByUid.has(sorted[i].uid)) knownProfiles.delete(sorted[i].uid);
    }
  }
}
let maintenance = { on: false, message: '' };
let notice = '';

const uid = () => crypto.randomBytes(8).toString('hex');
function roomCode() {
  const chars = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789'; // no confusing 0/O/1/I/L
  let code;
  do {
    code = Array.from({ length: 6 }, () => chars[crypto.randomInt(chars.length)]).join('');
  } while (rooms.has(code));
  return code;
}

function send(player, obj) {
  if (!player || player.ws.readyState !== 1) return;
  if (player.ws.bufferedAmount > 1048576) { // slow consumer: drop, don't buffer forever
    try { player.ws.terminate(); } catch {}
    return;
  }
  player.ws.send(JSON.stringify(obj));
}
function broadcast(room, obj, exceptId) {
  const msg = JSON.stringify(obj);
  for (const p of room.players.values()) {
    if (p.id === exceptId || p.ws.readyState !== 1) continue;
    if (p.ws.bufferedAmount > 1048576) { try { p.ws.terminate(); } catch {} continue; }
    p.ws.send(msg);
  }
}
// --- Voice chat (WebRTC signaling relay only; audio goes peer-to-peer) ---
function voicePeer(p) {
  return { id: p.id, name: p.name, uid: p.uid, muted: !!p.voiceMuted };
}
function voicePeersInRoom(room, exceptId) {
  return [...room.players.values()]
    .filter(p => p.voice && p.id !== exceptId).map(voicePeer);
}
function leaveVoice(player) {
  if (!player.voice) return;
  player.voice = false;
  player.voiceMuted = false;
  const room = player.roomCode ? rooms.get(player.roomCode) : null;
  if (room) broadcast(room, { type: 'voice-left', playerId: player.id }, player.id);
}

function lobbyPayload(room) {
  return {
    type: 'lobby',
    code: room.code,
    hostId: room.hostId,
    state: room.state,
    mode: room.mode,
    map: room.map,
    botsFill: room.botsFill,
    maxPlayers: MAX_PLAYERS,
    players: [...room.players.values()].map(p => ({
      id: p.id, name: p.name, uid: p.uid, level: p.level, rank: p.rank, ready: p.ready,
      voice: !!p.voice, voiceMuted: !!p.voiceMuted,
    })),
  };
}
function makeRoom(opts = {}) {
  const room = {
    code: roomCode(),
    hostId: null,
    state: 'lobby', // lobby | playing
    mode: cleanMode(opts.mode),
    map: cleanMap(opts.map),
    botsFill: opts.botsFill !== false,
    quick: !!opts.quick,
    targetPlayers: Math.min(MAX_PLAYERS,
      Math.max(2, Math.floor(Number(opts.targetPlayers)) || MAX_PLAYERS)),
    queueTimer: null,
    players: new Map(),
    createdAt: Date.now(),
  };
  rooms.set(room.code, room);
  return room;
}
function joinRoom(player, room) {
  if (player.roomCode === room.code && room.players.has(player.id)) {
    // Already in this room (re-join own code, quick-match re-queue,
    // admin move to same room): leaving first would delete the room
    // when the player is alone in it and orphan them in a room that
    // is no longer in `rooms`, so the match could never start.
    send(player, { type: 'joined', code: room.code, playerId: player.id, isHost: room.hostId === player.id });
    broadcast(room, lobbyPayload(room));
    return;
  }
  leaveRoom(player);
  player.roomCode = room.code;
  player.ready = false;
  room.players.set(player.id, player);
  if (!room.hostId) room.hostId = player.id;
  send(player, { type: 'joined', code: room.code, playerId: player.id, isHost: room.hostId === player.id });
  broadcast(room, lobbyPayload(room));
}
function leaveRoom(player) {
  if (!player.roomCode) { player.voice = false; return; }
  leaveVoice(player); // tell room voice peers before the player goes
  const room = rooms.get(player.roomCode);
  player.roomCode = null;
  if (!room) return;
  room.players.delete(player.id);
  if (room.players.size === 0) {
    if (room.queueTimer) clearTimeout(room.queueTimer);
    rooms.delete(room.code);
    return;
  }
  if (room.hostId === player.id) room.hostId = room.players.keys().next().value;
  broadcast(room, { type: 'player-left', playerId: player.id, name: player.name });
  broadcast(room, lobbyPayload(room));
}
function startMatch(room) {
  if (room.state === 'playing') return;
  if (room.queueTimer) { clearTimeout(room.queueTimer); room.queueTimer = null; }
  room.state = 'playing';
  room.killLog = new Map(); // victimId -> last kill-relay time (dedupe)
  broadcast(room, {
    type: 'match-started', code: room.code, mode: room.mode, map: room.map,
    botsFill: room.botsFill,
    botsNeeded: room.botsFill ? Math.max(0, room.targetPlayers - room.players.size) : 0,
    players: [...room.players.values()].map(p => ({ id: p.id, name: p.name })),
  });
}
function quickMatch(player, opts = {}) {
  const mode = cleanMode(opts.mode);
  const target = Math.min(MAX_PLAYERS,
    Math.max(2, Math.floor(Number(opts.targetPlayers)) || MAX_PLAYERS));
  for (const room of rooms.values()) {
    if (room.quick && room.state === 'lobby' && room.players.size < room.targetPlayers &&
        room.mode === mode && room.targetPlayers === target) {
      joinRoom(player, room);
      send(player, { type: 'matchmaking', code: room.code, mode, waiting: room.players.size,
        target: room.targetPlayers, timeoutSec: Math.round(QUICK_MATCH_TIMEOUT_MS / 1000) });
      if (room.players.size >= room.targetPlayers) startMatch(room); // full: start now
      return;
    }
  }
  if (rooms.size >= MAX_ROOMS) {
    return send(player, { type: 'error', message: 'Server is busy, try again soon' });
  }
  const room = makeRoom({ ...opts, mode, quick: true, targetPlayers: target });
  joinRoom(player, room);
  send(player, { type: 'matchmaking', code: room.code, mode, waiting: 1,
    target: room.targetPlayers, timeoutSec: Math.round(QUICK_MATCH_TIMEOUT_MS / 1000) });
  if (room.players.size >= room.targetPlayers) { startMatch(room); return; }
  // 30s queue: if it does not fill with real players, bots fill the rest.
  room.queueTimer = setTimeout(() => {
    room.queueTimer = null;
    if (room.state === 'lobby' && room.players.size > 0) startMatch(room);
  }, QUICK_MATCH_TIMEOUT_MS);
  if (room.queueTimer.unref) room.queueTimer.unref();
}

function prunePending() {
  const now = Date.now();
  for (const [k, v] of pendingFriendRequests) {
    if (now - v.at > FRIEND_REQUEST_TTL_MS) pendingFriendRequests.delete(k);
  }
  for (const [k, v] of pendingSquadInvites) {
    if (now - v.at > SQUAD_INVITE_TTL_MS) pendingSquadInvites.delete(k);
  }
}

async function handleMessage(player, raw) {
  if (typeof raw !== 'string' || raw.length > MAX_WS_PAYLOAD) return;
  let msg;
  try { msg = JSON.parse(raw); } catch { return; }
  if (!msg || typeof msg !== 'object' || Array.isArray(msg) ||
      typeof msg.type !== 'string' || msg.type.length > 32) return;
  // Overall flood cap (state has its own 50ms throttle and is excluded).
  if (msg.type !== 'state' && !playerRate(player, 'all', 300, 10000)) return;

  if (msg.type !== 'hello' && msg.type !== 'ping' && !player.helloed) {
    return send(player, { type: 'error', message: 'Say hello first' });
  }

  switch (msg.type) {
    case 'hello': {
      if (!playerRate(player, 'hello', 5, 60000)) return;
      const claimedUid = validUid(msg.uid) ? String(msg.uid) : '';
      // One UID per connection: re-hello may refresh the profile, but
      // switching UID mid-connection (impersonation / profile flooding)
      // is refused.
      if (player.helloed && claimedUid && player.uid && claimedUid !== player.uid) {
        return send(player, { type: 'error', message: 'UID cannot change on this connection' });
      }
      player.name = cleanText(msg.name, 24, 'Player');
      player.level = Math.min(100, Math.max(1, Math.floor(Number(msg.level)) || 1));
      player.rank = cleanText(msg.rank, 24, 'Bronze');
      let uidError = '';
      const token = typeof msg.uidToken === 'string' ? msg.uidToken : '';
      const tokenOk = /^[A-Za-z0-9_-]{32,128}$/.test(token);
      if (claimedUid && claimedUid !== player.uid) {
        const known = knownProfiles.get(claimedUid);
        const boundHash = known && known.tokenHash;
        if (boundHash && !(tokenOk && crypto.timingSafeEqual(sha256(token), boundHash))) {
          uidError = 'This UID is protected by another device';
        } else if (REQUIRE_UID_TOKEN && !tokenOk) {
          uidError = 'This UID needs the updated game version';
        } else {
          player.uid = claimedUid;
          if (tokenOk) player.tokenHash = sha256(token); // bind on first claim
        }
      } else if (claimedUid && claimedUid === player.uid && tokenOk && !player.tokenHash) {
        // Same connection, same UID, token supplied only now (e.g. the
        // client helloed before its token was ready): bind it, unless
        // another device has already bound this UID in the meantime.
        const known = knownProfiles.get(claimedUid);
        if (!(known && known.tokenHash)) player.tokenHash = sha256(token);
      }
      player.helloed = true;
      if (player.uid) {
        const old = onlineByUid.get(player.uid);
        if (old && old !== player) { // same UID opened elsewhere: newest wins
          send(old, { type: 'error', message: 'This UID signed in on another device' });
          try { old.ws.close(4002, 'duplicate uid'); } catch {}
        }
        onlineByUid.set(player.uid, player);
        rememberProfile(player);
      }
      if (uidError) send(player, { type: 'error', message: uidError });
      send(player, { type: 'welcome', playerId: player.id, uid: player.uid, notice, maintenance });
      break;
    }
    case 'friend-search': {
      if (!playerRate(player, 'friend-search', 20, 60000)) {
        return send(player, { type: 'friend-search-result', found: false,
          error: 'Too many searches, wait a little' });
      }
      const q = String(msg.uid || '').replace(/\D/g, '');
      if (!validUid(q)) return send(player, { type: 'friend-search-result', found: false, uid: q, error: 'Enter the full 10-digit UID' });
      if (q === player.uid) return send(player, { type: 'friend-search-result', found: false, uid: q, error: 'That is your own UID' });
      const target = onlineByUid.get(q);
      if (target) return send(player, { type: 'friend-search-result', found: true, player: publicProfile(target) });
      const known = knownProfiles.get(q);
      if (known) return send(player, { type: 'friend-search-result', found: true,
        player: knownProfileView(known) });
      return send(player, { type: 'friend-search-result', found: false, uid: q,
        error: 'No player with this UID. Ask your friend to open the game once, then search again.' });
    }
    case 'friend-request': {
      const q = String(msg.uid || '').replace(/\D/g, '');
      if (!player.uid) return send(player, { type: 'error', message: 'Invalid UID' });
      if (!validUid(q) || q === player.uid) return send(player, { type: 'error', message: 'Invalid UID' });
      if (!playerRate(player, 'friend-request', 10, 60000) ||
          !playerRate(player, 'friend-request:' + q, 1, 30000)) {
        return send(player, { type: 'error', message: 'Too many friend requests, wait a little' });
      }
      const target = onlineByUid.get(q);
      if (!target) return send(player, { type: 'error', message: 'Friend is offline. Ask them to open the game, then try again.' });
      prunePending();
      const key = player.uid + '->' + q;
      if (!pendingFriendRequests.has(key)) {
        let incoming = 0;
        for (const v of pendingFriendRequests.values()) if (v.toUid === q) incoming++;
        if (incoming >= MAX_PENDING_FRIEND_REQUESTS) {
          return send(player, { type: 'error', message: 'That player has too many requests right now' });
        }
        pendingFriendRequests.set(key, { fromUid: player.uid, toUid: q, at: Date.now() });
        send(target, { type: 'friend-request', from: publicProfile(player) });
      }
      send(player, { type: 'friend-request-sent', uid: q });
      break;
    }
    case 'friend-response': {
      // IDOR fix: only honour a response to a request this player
      // actually received, and only once.
      const q = String(msg.uid || '').replace(/\D/g, '');
      prunePending();
      const key = q + '->' + player.uid;
      if (!player.uid || !validUid(q) || !pendingFriendRequests.has(key)) {
        if (msg.accept) {
          return send(player, { type: 'error',
            message: 'Friend request expired, ask your friend to send it again' });
        }
        return;
      }
      pendingFriendRequests.delete(key);
      const target = onlineByUid.get(q);
      if (target) send(target, { type: msg.accept ? 'friend-accepted' : 'friend-declined',
        from: publicProfile(player) });
      if (msg.accept) {
        const known = knownProfiles.get(q);
        send(player, { type: 'friend-accepted',
          from: target ? publicProfile(target)
            : (known ? knownProfileView(known) : { uid: q, name: 'Player' }) });
      }
      break;
    }
    case 'squad-invite': {
      const q = String(msg.uid || '').replace(/\D/g, '');
      if (!player.uid) return send(player, { type: 'error', message: 'Invalid UID' });
      if (!validUid(q) || q === player.uid) return send(player, { type: 'error', message: 'Invalid UID' });
      if (!playerRate(player, 'squad-invite', 10, 60000) ||
          !playerRate(player, 'squad-invite:' + q, 1, 15000)) {
        return send(player, { type: 'error', message: 'Too many invites, wait a little' });
      }
      const target = onlineByUid.get(q);
      if (!target) return send(player, { type: 'error', message: 'Friend is offline. Ask them to open the game, then invite again.' });
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      let room = player.roomCode ? rooms.get(player.roomCode) : null;
      if (!room || room.state !== 'lobby') { // make a lobby for the inviter
        if (rooms.size >= MAX_ROOMS) {
          return send(player, { type: 'error', message: 'Server is busy, try again soon' });
        }
        room = makeRoom({ mode: msg.mode, map: msg.map, botsFill: msg.botsFill });
        joinRoom(player, room);
      }
      if (room.players.size >= MAX_PLAYERS) return send(player, { type: 'error', message: 'Room is full' });
      prunePending();
      // One live invite per inviter->target (a fresh invite replaces a
      // stale code) and a cap on incoming invites, so many accounts
      // cannot flood one player with squad invites.
      for (const [k, v] of pendingSquadInvites) {
        if (v.fromUid === player.uid && v.toUid === q) pendingSquadInvites.delete(k);
      }
      let incomingInvites = 0;
      for (const v of pendingSquadInvites.values()) if (v.toUid === q) incomingInvites++;
      if (incomingInvites >= MAX_PENDING_SQUAD_INVITES) {
        return send(player, { type: 'error', message: 'That player has too many invites right now' });
      }
      pendingSquadInvites.set(player.uid + '->' + q + ':' + room.code,
        { fromUid: player.uid, toUid: q, code: room.code, at: Date.now() });
      send(target, { type: 'squad-invite', from: publicProfile(player),
        code: room.code, mode: room.mode, map: room.map });
      send(player, { type: 'squad-invite-sent', uid: q, code: room.code });
      break;
    }
    case 'squad-invite-response': {
      // IDOR fix: accept/decline only for an invite actually sent to
      // this player (joining by room code stays available separately).
      const code = String(msg.code || '').toUpperCase().trim();
      const fromUid = String(msg.uid || '').replace(/\D/g, '');
      prunePending();
      const key = fromUid + '->' + player.uid + ':' + code;
      if (!player.uid || !pendingSquadInvites.has(key)) {
        if (msg.accept) return send(player, { type: 'error', message: 'Invite expired, ask your friend to invite again' });
        return;
      }
      pendingSquadInvites.delete(key);
      const inviter = onlineByUid.get(fromUid);
      if (!msg.accept) {
        if (inviter) send(inviter, { type: 'squad-invite-declined', from: publicProfile(player) });
        break;
      }
      const room = rooms.get(code);
      if (!room) return send(player, { type: 'error', message: 'Room not found' });
      if (room.state !== 'lobby') return send(player, { type: 'error', message: 'Match already started' });
      if (room.players.size >= MAX_PLAYERS) return send(player, { type: 'error', message: 'Room is full' });
      joinRoom(player, room); // now both are in the same lobby; host presses start
      if (inviter) send(inviter, { type: 'squad-invite-accepted', from: publicProfile(player), code });
      break;
    }
    case 'create-room': {
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      if (!playerRate(player, 'room-action', 20, 60000)) {
        return send(player, { type: 'error', message: 'Too many room actions, wait a little' });
      }
      if (rooms.size >= MAX_ROOMS) {
        return send(player, { type: 'error', message: 'Server is busy, try again soon' });
      }
      const room = makeRoom({ mode: msg.mode, map: msg.map, botsFill: msg.botsFill });
      joinRoom(player, room);
      break;
    }
    case 'join-room': {
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      if (!playerRate(player, 'room-action', 20, 60000)) {
        return send(player, { type: 'error', message: 'Too many room actions, wait a little' });
      }
      const code = String(msg.code || '').toUpperCase().trim();
      const room = ROOM_CODE_RE.test(code) ? rooms.get(code) : null;
      if (!room) {
        // Room-code guessing brake.
        if (!playerRate(player, 'join-fail', 10, 60000)) {
          return send(player, { type: 'error', message: 'Too many wrong codes, wait a little' });
        }
        return send(player, { type: 'error', message: 'Room not found' });
      }
      if (room.state !== 'lobby') return send(player, { type: 'error', message: 'Match already started' });
      if (room.players.size >= MAX_PLAYERS) return send(player, { type: 'error', message: 'Room is full' });
      joinRoom(player, room);
      break;
    }
    case 'quick-match': {
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      if (!playerRate(player, 'room-action', 20, 60000)) {
        return send(player, { type: 'error', message: 'Too many room actions, wait a little' });
      }
      quickMatch(player, { mode: msg.mode, map: msg.map, botsFill: msg.botsFill,
        targetPlayers: msg.targetPlayers });
      break;
    }
    case 'ready': {
      if (!playerRate(player, 'ready', 30, 60000)) return;
      player.ready = !!msg.ready;
      const room = rooms.get(player.roomCode);
      if (room) broadcast(room, lobbyPayload(room));
      break;
    }
    case 'start-match': {
      if (!playerRate(player, 'start-match', 10, 60000)) return;
      const room = rooms.get(player.roomCode);
      if (!room) return;
      if (room.hostId !== player.id) return send(player, { type: 'error', message: 'Only the host can start' });
      startMatch(room);
      break;
    }
    case 'state': { // position/rotation/hp/action relay, throttled + validated
      const now = Date.now();
      if (now - player.lastStateAt < STATE_MIN_INTERVAL_MS) return;
      player.lastStateAt = now;
      const room = rooms.get(player.roomCode);
      if (!room || room.state !== 'playing') return;
      if (!Array.isArray(msg.pos) || msg.pos.length !== 3) return;
      const pos = msg.pos.map(v => finiteNum(v, -2000, 2000));
      const rot = finiteNum(msg.rot, -100, 100);
      const hp = finiteNum(msg.hp, 0, 200);
      if (pos.includes(null) || rot === null || hp === null) return;
      // action is "act:weapon:reloadPct:stance" — rebuild from safe parts.
      const parts = String(msg.action || 'idle').split(':');
      const act = /^[a-z-]{1,16}$/.test(parts[0] || '') ? parts[0] : 'idle';
      const weapon = /^[a-z0-9_-]{1,24}$/.test(parts[1] || '') ? parts[1] : 'pistol';
      const rpct = Math.min(100, Math.max(0, Math.floor(Number(parts[2])) || 0));
      const stance = Math.min(2, Math.max(0, Math.floor(Number(parts[3])) || 0));
      broadcast(room, {
        type: 'state', playerId: player.id,
        pos, rot, hp, action: act + ':' + weapon + ':' + rpct + ':' + stance,
      }, player.id);
      break;
    }
    case 'event': { // in-match events: shoot / hit / kill only, rebuilt
      const room = rooms.get(player.roomCode);
      if (!room || room.state !== 'playing') return;
      if (!playerRate(player, 'event', 240, 10000)) return;
      const d = (msg.data && typeof msg.data === 'object' && !Array.isArray(msg.data))
        ? msg.data : {};
      if (msg.event === 'hit') {
        const target = room.players.get(String(d.target || ''));
        const dmg = finiteNum(d.dmg, 0, 120);
        if (!target || target === player || dmg === null) return;
        // One sender cannot machine-gun damage into one target.
        const now = Date.now();
        if (now - (player.lastHitAt.get(target.id) || 0) < 40) return;
        player.lastHitAt.set(target.id, now);
        broadcast(room, { type: 'event', playerId: player.id, event: 'hit',
          data: { target: target.id, dmg, head: !!d.head, fromName: player.name } }, player.id);
      } else if (msg.event === 'kill') {
        const victim = room.players.get(String(d.victimId || ''));
        if (!victim) return;
        const now = Date.now();
        if (room.killLog && now - (room.killLog.get(victim.id) || 0) < 3000) return;
        if (room.killLog) room.killLog.set(victim.id, now);
        broadcast(room, { type: 'event', playerId: player.id, event: 'kill',
          data: { victimId: victim.id, victimName: victim.name,
            // Self-death may name the zone/a bot; killing someone else
            // is always attributed to the sender, never a spoofed name.
            killerName: victim === player ? cleanText(d.killerName, 24, 'Zone')
              : player.name } }, player.id);
      } else if (msg.event === 'shoot') {
        const nums = ['x', 'y', 'z', 'dx', 'dy', 'dz'].map(k => finiteNum(d[k], -2000, 2000));
        if (nums.includes(null)) return;
        const w = /^[a-z0-9_-]{1,24}$/.test(String(d.w || '')) ? String(d.w) : 'ar';
        broadcast(room, { type: 'event', playerId: player.id, event: 'shoot',
          data: { x: nums[0], y: nums[1], z: nums[2],
            dx: nums[3], dy: nums[4], dz: nums[5], w } }, player.id);
      }
      break;
    }
    case 'chat': {
      const room = rooms.get(player.roomCode);
      if (!room) return;
      if (!playerRate(player, 'chat', 10, 10000)) return;
      const text = cleanText(msg.text, 200, '');
      if (text) broadcast(room, { type: 'chat', playerId: player.id, name: player.name, text });
      break;
    }
    case 'voice-join': { // join voice in current room (lobby or match)
      const room = rooms.get(player.roomCode);
      if (!room) return send(player, { type: 'error', message: 'Join a room/squad first, then turn on voice' });
      if (!playerRate(player, 'voice-join', 20, 60000)) return;
      if (!player.voice) {
        const inVoice = [...room.players.values()].filter(p => p.voice).length;
        if (inVoice >= 9) { // client mesh cap is 8 peers + self
          return send(player, { type: 'error', message: 'Voice is full (8)' });
        }
      }
      player.voice = true;
      player.voiceMuted = !!msg.muted;
      send(player, { type: 'voice-peers', peers: voicePeersInRoom(room, player.id) });
      broadcast(room, { type: 'voice-joined', player: voicePeer(player) }, player.id);
      break;
    }
    case 'voice-leave':
      leaveVoice(player);
      send(player, { type: 'voice-left-self' });
      break;
    case 'voice-state': { // mute/unmute (and optional speaking flag)
      if (!player.voice) return;
      if (!playerRate(player, 'voice-state', 180, 60000)) return;
      player.voiceMuted = !!msg.muted;
      const room = rooms.get(player.roomCode);
      if (room) broadcast(room, { type: 'voice-state', playerId: player.id,
        muted: player.voiceMuted, speaking: !!msg.speaking }, player.id);
      break;
    }
    case 'voice-signal': { // WebRTC offer/answer/ICE relay, same room + both in voice only
      const room = rooms.get(player.roomCode);
      const target = room ? room.players.get(String(msg.to || '')) : null;
      const sig = msg.signal;
      if (!room || !player.voice || !target || target === player || !target.voice) return;
      if (!sig || typeof sig !== 'object' || Array.isArray(sig)) return;
      if (!playerRate(player, 'voice-signal', 300, 60000)) return;
      let clean = null;
      if (sig.kind === 'offer' || sig.kind === 'answer') {
        if (typeof sig.sdp !== 'string' || !sig.sdp || sig.sdp.length > 30000) return;
        clean = { kind: sig.kind, sdp: sig.sdp };
      } else if (sig.kind === 'ice') {
        const c = sig.candidate;
        if (c === null || c === undefined) {
          clean = { kind: 'ice', candidate: null };
        } else if (typeof c === 'object' && !Array.isArray(c) &&
            typeof c.candidate === 'string' && c.candidate.length <= 1000) {
          clean = { kind: 'ice', candidate: {
            candidate: c.candidate,
            sdpMid: typeof c.sdpMid === 'string' ? c.sdpMid.slice(0, 64) : null,
            sdpMLineIndex: Number.isInteger(c.sdpMLineIndex) &&
              c.sdpMLineIndex >= 0 && c.sdpMLineIndex <= 32 ? c.sdpMLineIndex : null,
            usernameFragment: typeof c.usernameFragment === 'string'
              ? c.usernameFragment.slice(0, 64) : undefined,
          } };
        } else return;
      } else return;
      send(target, { type: 'voice-signal', from: player.id, name: player.name, signal: clean });
      break;
    }
    case 'leave-room':
      leaveRoom(player);
      send(player, { type: 'left' });
      break;
    case 'ping': {
      if (!playerRate(player, 'ping', 60, 60000)) return;
      const t = finiteNum(msg.t, 0, Number.MAX_SAFE_INTEGER);
      send(player, { type: 'pong', t: t === null ? 0 : t });
      break;
    }
  }
}

// ---------- HTTP ----------
function json(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, {
    'Content-Type': 'application/json',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff',
    'Referrer-Policy': 'no-referrer',
    // The admin panel runs from a different origin (artifact / admin
    // APK), so CORS stays open; the admin key header is the gate and
    // is never accepted from a query string or cookie.
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Headers': 'Content-Type, X-Admin-Key',
    'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
  });
  res.end(body);
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    const declared = Number(req.headers['content-length']);
    if (Number.isFinite(declared) && declared > MAX_HTTP_BODY) {
      req.resume();
      return reject(Object.assign(new Error('Body too large'), { status: 413 }));
    }
    const chunks = [];
    let size = 0;
    req.on('data', c => {
      size += c.length;
      if (size > MAX_HTTP_BODY) {
        reject(Object.assign(new Error('Body too large'), { status: 413 }));
        req.destroy();
        return;
      }
      chunks.push(c);
    });
    req.on('end', () => {
      const text = Buffer.concat(chunks).toString('utf8');
      if (!text) return resolve({});
      try {
        const parsed = JSON.parse(text);
        if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
          return reject(Object.assign(new Error('Body must be a JSON object'), { status: 400 }));
        }
        resolve(parsed);
      } catch {
        reject(Object.assign(new Error('Invalid JSON'), { status: 400 }));
      }
    });
    req.on('error', () => reject(Object.assign(new Error('Bad request'), { status: 400 })));
  });
}
function isAdmin(req) {
  if (!ADMIN_KEY) return false;
  const given = req.headers['x-admin-key'];
  if (typeof given !== 'string' || !given || given.length > 512) return false;
  // Compare digests so length/content do not leak through timing.
  return crypto.timingSafeEqual(sha256(given), sha256(ADMIN_KEY));
}

const server = http.createServer(async (req, res) => {
  let path;
  try { path = new URL(req.url, 'http://localhost').pathname; }
  catch { return json(res, 400, { ok: false, error: 'Bad request' }); }

  if (req.method === 'OPTIONS') return json(res, 204, {});

  if (path === '/' || path === '/health') {
    if (req.method !== 'GET') return json(res, 405, { ok: false, error: 'Method not allowed' });
    return json(res, 200, {
      ok: true, game: 'Raja Battle Royale', status: maintenance.on ? 'maintenance' : 'online',
      playersOnline: players.size, rooms: rooms.size,
      uptimeSec: Math.floor((Date.now() - startedAt) / 1000),
    });
  }

  if (path.startsWith('/admin/')) {
    if (!ADMIN_KEY) return json(res, 503, { ok: false, error: 'ADMIN_KEY is not set on the server' });
    const entry = ipEntry(clientIp(req));
    const now = Date.now();
    entry.adminFails = entry.adminFails.filter(t => now - t < 10 * 60 * 1000);
    if (entry.adminFails.length >= 10) {
      return json(res, 429, { ok: false, error: 'Too many wrong admin keys, wait 10 minutes' });
    }
    if (!isAdmin(req)) {
      entry.adminFails.push(now);
      return json(res, 401, { ok: false, error: 'Wrong admin key' });
    }
    entry.adminFails = [];

    try {
      if (path === '/admin/stats') {
        if (req.method !== 'GET') return json(res, 405, { ok: false, error: 'Method not allowed' });
        return json(res, 200, {
          ok: true, playersOnline: players.size, rooms: rooms.size,
          matchesRunning: [...rooms.values()].filter(r => r.state === 'playing').length,
          maintenance, notice, uptimeSec: Math.floor((Date.now() - startedAt) / 1000),
          roomList: [...rooms.values()].map(r => ({
            code: r.code, state: r.state, mode: r.mode, map: r.map, players: r.players.size,
          })),
          playerList: [...players.values()].map(p => ({
            id: p.id, name: p.name, uid: p.uid, level: p.level, rank: p.rank, room: p.roomCode,
          })),
        });
      }
      const postPaths = ['/admin/notice', '/admin/kick', '/admin/move-player',
        '/admin/start-room', '/admin/close-room', '/admin/maintenance'];
      if (!postPaths.includes(path)) return json(res, 404, { ok: false, error: 'Unknown admin endpoint' });
      if (req.method !== 'POST') return json(res, 405, { ok: false, error: 'Method not allowed' });
      const body = await readBody(req);

      if (path === '/admin/notice') {
        notice = cleanText(body.text, 300, '');
        for (const p of players.values()) send(p, { type: 'notice', text: notice });
        return json(res, 200, { ok: true, notice });
      }
      if (path === '/admin/kick') {
        const target = [...players.values()].find(p => p.id === body.playerId || (body.uid && p.uid === String(body.uid)));
        if (!target) return json(res, 404, { ok: false, error: 'Player not found' });
        send(target, { type: 'kicked', reason: cleanText(body.reason, 200, 'Kicked by admin') });
        target.ws.close(4001, 'kicked');
        return json(res, 200, { ok: true, kicked: target.name });
      }
      if (path === '/admin/move-player') {
        // Admin decides which match/room a player goes to.
        const target = [...players.values()].find(p => p.id === body.playerId || (body.uid && p.uid === String(body.uid)));
        if (!target) return json(res, 404, { ok: false, error: 'Player not found' });
        let room;
        if (body.code === 'new' || !body.code) {
          if (rooms.size >= MAX_ROOMS) return json(res, 409, { ok: false, error: 'Too many rooms' });
          room = makeRoom({ mode: body.mode, map: body.map, botsFill: body.botsFill });
        } else {
          room = rooms.get(String(body.code).toUpperCase().trim());
          if (!room) return json(res, 404, { ok: false, error: 'Room not found' });
          if (room.players.size >= MAX_PLAYERS) return json(res, 409, { ok: false, error: 'Room is full' });
        }
        joinRoom(target, room);
        send(target, { type: 'notice', text: 'Admin moved you to room ' + room.code });
        return json(res, 200, { ok: true, player: target.name, code: room.code });
      }
      if (path === '/admin/start-room') {
        const room = rooms.get(String(body.code || '').toUpperCase().trim());
        if (!room) return json(res, 404, { ok: false, error: 'Room not found' });
        if (room.state === 'playing') return json(res, 409, { ok: false, error: 'Match already started' });
        startMatch(room);
        return json(res, 200, { ok: true, code: room.code, players: room.players.size });
      }
      if (path === '/admin/close-room') {
        const room = rooms.get(String(body.code || '').toUpperCase().trim());
        if (!room) return json(res, 404, { ok: false, error: 'Room not found' });
        for (const p of [...room.players.values()]) {
          send(p, { type: 'notice', text: 'Admin closed this room' });
          leaveRoom(p);
        }
        rooms.delete(room.code);
        return json(res, 200, { ok: true, closed: room.code });
      }
      if (path === '/admin/maintenance') {
        maintenance = { on: !!body.on, message: cleanText(body.message, 200, '') };
        for (const p of players.values()) send(p, { type: 'maintenance', ...maintenance });
        return json(res, 200, { ok: true, maintenance });
      }
    } catch (e) {
      return json(res, e.status || 500, { ok: false, error: e.status ? e.message : 'Server error' });
    }
  }

  json(res, 404, { ok: false, error: 'Not found' });
});

// ---------- WebSocket ----------
const wss = new WebSocketServer({
  server,
  maxPayload: MAX_WS_PAYLOAD,
  perMessageDeflate: false, // avoid compression CPU / zip-bomb surface
  verifyClient: (info, cb) => {
    if (players.size >= MAX_TOTAL_PLAYERS) return cb(false, 503, 'Server full');
    const entry = ipEntry(clientIp(info.req));
    if (entry.count >= MAX_CONN_PER_IP) return cb(false, 429, 'Too many connections');
    cb(true);
  },
});
wss.on('connection', (ws, req) => {
  const ip = clientIp(req);
  ipEntry(ip).count++;
  const player = {
    id: uid(), ws, ip, name: 'Player', uid: '', level: 1, rank: 'Bronze',
    ready: false, roomCode: null, lastStateAt: 0, alive: true,
    voice: false, voiceMuted: false, helloed: false, tokenHash: null,
    buckets: new Map(), lastHitAt: new Map(),
  };
  players.set(player.id, player);
  send(player, { type: 'connected', playerId: player.id, notice, maintenance });

  ws.on('message', raw => {
    handleMessage(player, raw.toString())
      .catch(e => console.warn('[msg]', e.message));
  });
  ws.on('pong', () => { player.alive = true; });
  ws.on('close', () => {
    leaveRoom(player); players.delete(player.id);
    const entry = ipState.get(ip);
    if (entry && entry.count > 0) entry.count--;
    if (player.uid && onlineByUid.get(player.uid) === player) onlineByUid.delete(player.uid);
    rememberProfile(player);
  });
  ws.on('error', () => { try { ws.close(); } catch {} });
});

// Drop dead connections (Render/free proxies can leave half-open sockets)
// and prune bounded-memory bookkeeping.
setInterval(() => {
  for (const p of players.values()) {
    if (!p.alive) { try { p.ws.terminate(); } catch {} continue; }
    p.alive = false;
    try { p.ws.ping(); } catch {}
  }
  prunePending();
  const now = Date.now();
  for (const [ip, e] of ipState) {
    e.adminFails = e.adminFails.filter(t => now - t < 10 * 60 * 1000);
    if (e.count <= 0 && e.adminFails.length === 0) ipState.delete(ip);
  }
  for (const [k, v] of knownProfiles) {
    if (!onlineByUid.has(k) && now - v.lastSeen > 30 * 24 * 3600 * 1000) {
      knownProfiles.delete(k);
    }
  }
}, 30000).unref();

if (require.main === module) {
  if (ADMIN_KEY && ADMIN_KEY.length < 16) {
    console.warn('[security] ADMIN_KEY is short; use a long random key');
  }
  server.listen(PORT, () => {
    console.log(`Raja Battle Royale server listening on port ${PORT}`);
  });
}

module.exports = { server, wss, rooms, players };
