'use strict';
/**
 * Raja Battle Royale — online game server
 * Rooms (6-char code), quick matchmaking (max 20/room), lobby sync,
 * host-started matches, in-match state relay, chat, and an admin API.
 * Deploy on Render free tier.
 */
const http = require('http');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const ADMIN_KEY = process.env.ADMIN_KEY || '';
const MAX_PLAYERS = 20;
const STATE_MIN_INTERVAL_MS = 50; // throttle state relay per player (~20/s)
// --- Matchmaking (step 1) ---
const QUICK_MATCH_TIMEOUT_MS = Number(process.env.QUICK_MATCH_TIMEOUT_MS) || 30000;
const startedAt = Date.now();

/** @type {Map<string, object>} roomCode -> room */
const rooms = new Map();
/** @type {Map<string, object>} playerId -> player */
const players = new Map();
/** Friends: uid -> online player; uid -> last known profile (in-memory;
 *  friend lists themselves are kept on each player's phone). */
const onlineByUid = new Map();
const knownProfiles = new Map();
const validUid = u => /^\d{10}$/.test(String(u || ''));
function publicProfile(p) {
  return { uid: p.uid, name: p.name, level: p.level, rank: p.rank,
    online: true, inMatch: !!(p.roomCode && rooms.get(p.roomCode) &&
      rooms.get(p.roomCode).state === 'playing') };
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
  if (player && player.ws.readyState === 1) player.ws.send(JSON.stringify(obj));
}
function broadcast(room, obj, exceptId) {
  const msg = JSON.stringify(obj);
  for (const p of room.players.values()) {
    if (p.id !== exceptId && p.ws.readyState === 1) p.ws.send(msg);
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
    mode: opts.mode || 'battle-royale',
    map: opts.map || 'island',
    botsFill: opts.botsFill !== false,
    quick: !!opts.quick,
    targetPlayers: MAX_PLAYERS,
    queueTimer: null,
    players: new Map(),
    createdAt: Date.now(),
  };
  rooms.set(room.code, room);
  return room;
}
function joinRoom(player, room) {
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
  broadcast(room, {
    type: 'match-started', code: room.code, mode: room.mode, map: room.map,
    botsFill: room.botsFill,
    botsNeeded: room.botsFill ? Math.max(0, room.targetPlayers - room.players.size) : 0,
    players: [...room.players.values()].map(p => ({ id: p.id, name: p.name })),
  });
}
function quickMatch(player, opts = {}) {
  const mode = opts.mode || 'battle-royale';
  for (const room of rooms.values()) {
    if (room.quick && room.state === 'lobby' && room.players.size < room.targetPlayers &&
        room.mode === mode) {
      joinRoom(player, room);
      send(player, { type: 'matchmaking', code: room.code, mode, waiting: room.players.size,
        target: room.targetPlayers, timeoutSec: Math.round(QUICK_MATCH_TIMEOUT_MS / 1000) });
      if (room.players.size >= room.targetPlayers) startMatch(room); // full: start now
      return;
    }
  }
  const room = makeRoom({ ...opts, mode, quick: true });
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

async function handleMessage(player, raw) {
  let msg;
  try { msg = JSON.parse(raw); } catch { return; }
  if (!msg || typeof msg.type !== 'string') return;

  switch (msg.type) {
    case 'hello': {
      player.name = String(msg.name || 'Player').slice(0, 24);
      player.uid = validUid(msg.uid) ? String(msg.uid) : '';
      player.level = Math.min(100, Math.max(1, Math.floor(Number(msg.level)) || 1));
      player.rank = String(msg.rank || 'Bronze').slice(0, 24);
      if (player.uid) {
        const old = onlineByUid.get(player.uid);
        if (old && old !== player) { // same UID opened elsewhere: newest wins
          send(old, { type: 'error', message: 'This UID signed in on another device' });
          try { old.ws.close(4002, 'duplicate uid'); } catch {}
        }
        onlineByUid.set(player.uid, player);
        knownProfiles.set(player.uid, { uid: player.uid, name: player.name,
          level: player.level, rank: player.rank, lastSeen: Date.now() });
      }
      send(player, { type: 'welcome', playerId: player.id, uid: player.uid, notice, maintenance });
      break;
    }
    case 'friend-search': {
      const q = String(msg.uid || '').replace(/\D/g, '');
      if (!validUid(q)) return send(player, { type: 'friend-search-result', found: false, uid: q, error: 'Enter the full 10-digit UID' });
      if (q === player.uid) return send(player, { type: 'friend-search-result', found: false, uid: q, error: 'That is your own UID' });
      const target = onlineByUid.get(q);
      if (target) return send(player, { type: 'friend-search-result', found: true, player: publicProfile(target) });
      const known = knownProfiles.get(q);
      if (known) return send(player, { type: 'friend-search-result', found: true,
        player: { ...known, online: false, inMatch: false } });
      return send(player, { type: 'friend-search-result', found: false, uid: q,
        error: 'No player with this UID. Ask your friend to open the game once, then search again.' });
    }
    case 'friend-request': {
      const q = String(msg.uid || '').replace(/\D/g, '');
      const target = onlineByUid.get(q);
      if (!validUid(q) || q === player.uid) return send(player, { type: 'error', message: 'Invalid UID' });
      if (!target) return send(player, { type: 'error', message: 'Friend is offline. Ask them to open the game, then try again.' });
      send(target, { type: 'friend-request', from: publicProfile(player) });
      send(player, { type: 'friend-request-sent', uid: q });
      break;
    }
    case 'friend-response': {
      const q = String(msg.uid || '').replace(/\D/g, '');
      const target = onlineByUid.get(q);
      if (target) send(target, { type: msg.accept ? 'friend-accepted' : 'friend-declined',
        from: publicProfile(player) });
      if (msg.accept) send(player, { type: 'friend-accepted',
        from: target ? publicProfile(target) : (knownProfiles.get(q) || { uid: q, name: 'Player' }) });
      break;
    }
    case 'squad-invite': {
      const q = String(msg.uid || '').replace(/\D/g, '');
      const target = onlineByUid.get(q);
      if (!validUid(q) || q === player.uid) return send(player, { type: 'error', message: 'Invalid UID' });
      if (!target) return send(player, { type: 'error', message: 'Friend is offline. Ask them to open the game, then invite again.' });
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      let room = player.roomCode ? rooms.get(player.roomCode) : null;
      if (!room || room.state !== 'lobby') { // make a lobby for the inviter
        room = makeRoom({ mode: msg.mode, map: msg.map, botsFill: msg.botsFill });
        joinRoom(player, room);
      }
      if (room.players.size >= MAX_PLAYERS) return send(player, { type: 'error', message: 'Room is full' });
      send(target, { type: 'squad-invite', from: publicProfile(player),
        code: room.code, mode: room.mode, map: room.map });
      send(player, { type: 'squad-invite-sent', uid: q, code: room.code });
      break;
    }
    case 'squad-invite-response': {
      const code = String(msg.code || '').toUpperCase().trim();
      const room = rooms.get(code);
      const inviter = onlineByUid.get(String(msg.uid || '').replace(/\D/g, ''));
      if (!msg.accept) {
        if (inviter) send(inviter, { type: 'squad-invite-declined', from: publicProfile(player) });
        break;
      }
      if (!room) return send(player, { type: 'error', message: 'Room not found' });
      if (room.state !== 'lobby') return send(player, { type: 'error', message: 'Match already started' });
      if (room.players.size >= MAX_PLAYERS) return send(player, { type: 'error', message: 'Room is full' });
      joinRoom(player, room); // now both are in the same lobby; host presses start
      if (inviter) send(inviter, { type: 'squad-invite-accepted', from: publicProfile(player), code });
      break;
    }
    case 'create-room': {
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      const room = makeRoom({ mode: msg.mode, map: msg.map, botsFill: msg.botsFill });
      joinRoom(player, room);
      break;
    }
    case 'join-room': {
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      const room = rooms.get(String(msg.code || '').toUpperCase().trim());
      if (!room) return send(player, { type: 'error', message: 'Room not found' });
      if (room.state !== 'lobby') return send(player, { type: 'error', message: 'Match already started' });
      if (room.players.size >= MAX_PLAYERS) return send(player, { type: 'error', message: 'Room is full' });
      joinRoom(player, room);
      break;
    }
    case 'quick-match': {
      if (maintenance.on) return send(player, { type: 'error', message: maintenance.message || 'Server maintenance' });
      quickMatch(player, { mode: msg.mode, map: msg.map, botsFill: msg.botsFill });
      break;
    }
    case 'ready': {
      player.ready = !!msg.ready;
      const room = rooms.get(player.roomCode);
      if (room) broadcast(room, lobbyPayload(room));
      break;
    }
    case 'start-match': {
      const room = rooms.get(player.roomCode);
      if (!room) return;
      if (room.hostId !== player.id) return send(player, { type: 'error', message: 'Only the host can start' });
      startMatch(room);
      break;
    }
    case 'state': { // position/rotation/hp/action relay, throttled
      const now = Date.now();
      if (now - player.lastStateAt < STATE_MIN_INTERVAL_MS) return;
      player.lastStateAt = now;
      const room = rooms.get(player.roomCode);
      if (!room || room.state !== 'playing') return;
      broadcast(room, {
        type: 'state', playerId: player.id,
        pos: msg.pos, rot: msg.rot, hp: msg.hp, action: msg.action,
      }, player.id);
      break;
    }
    case 'event': { // generic in-match events: shoot, hit, kill, loot, zone...
      const room = rooms.get(player.roomCode);
      if (!room) return;
      broadcast(room, { type: 'event', playerId: player.id, event: msg.event, data: msg.data }, player.id);
      break;
    }
    case 'chat': {
      const room = rooms.get(player.roomCode);
      if (!room) return;
      const text = String(msg.text || '').slice(0, 200);
      if (text) broadcast(room, { type: 'chat', playerId: player.id, name: player.name, text });
      break;
    }
    case 'voice-join': { // join voice in current room (lobby or match)
      const room = rooms.get(player.roomCode);
      if (!room) return send(player, { type: 'error', message: 'Join a room/squad first, then turn on voice' });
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
      if (!sig || !['offer', 'answer', 'ice'].includes(sig.kind)) return;
      if (JSON.stringify(sig).length > 65536) return; // SDP/ICE are small; drop junk
      send(target, { type: 'voice-signal', from: player.id, name: player.name, signal: sig });
      break;
    }
    case 'leave-room':
      leaveRoom(player);
      send(player, { type: 'left' });
      break;
    case 'ping':
      send(player, { type: 'pong', t: msg.t });
      break;
  }
}

// ---------- HTTP ----------
function json(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, {
    'Content-Type': 'application/json',
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Headers': 'Content-Type, X-Admin-Key',
    'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
  });
  res.end(body);
}
function readBody(req) {
  return new Promise(resolve => {
    let data = '';
    req.on('data', c => { data += c; if (data.length > 100000) req.destroy(); });
    req.on('end', () => { try { resolve(JSON.parse(data || '{}')); } catch { resolve({}); } });
    req.on('error', () => resolve({}));
  });
}
function isAdmin(req) {
  return ADMIN_KEY && req.headers['x-admin-key'] === ADMIN_KEY;
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://localhost');
  const path = url.pathname;

  if (req.method === 'OPTIONS') return json(res, 204, {});

  if (path === '/' || path === '/health') {
    return json(res, 200, {
      ok: true, game: 'Raja Battle Royale', status: maintenance.on ? 'maintenance' : 'online',
      playersOnline: players.size, rooms: rooms.size,
      uptimeSec: Math.floor((Date.now() - startedAt) / 1000),
    });
  }

  if (path.startsWith('/admin/')) {
    if (!ADMIN_KEY) return json(res, 503, { ok: false, error: 'ADMIN_KEY is not set on the server' });
    if (!isAdmin(req)) return json(res, 401, { ok: false, error: 'Wrong admin key' });

    if (path === '/admin/stats' && req.method === 'GET') {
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
    if (path === '/admin/notice' && req.method === 'POST') {
      const body = await readBody(req);
      notice = String(body.text || '').slice(0, 300);
      for (const p of players.values()) send(p, { type: 'notice', text: notice });
      return json(res, 200, { ok: true, notice });
    }
    if (path === '/admin/kick' && req.method === 'POST') {
      const body = await readBody(req);
      const target = [...players.values()].find(p => p.id === body.playerId || (body.uid && p.uid === String(body.uid)));
      if (!target) return json(res, 404, { ok: false, error: 'Player not found' });
      send(target, { type: 'kicked', reason: String(body.reason || 'Kicked by admin') });
      target.ws.close(4001, 'kicked');
      return json(res, 200, { ok: true, kicked: target.name });
    }
    if (path === '/admin/move-player' && req.method === 'POST') {
      // Admin decides which match/room a player goes to.
      const body = await readBody(req);
      const target = [...players.values()].find(p => p.id === body.playerId || (body.uid && p.uid === String(body.uid)));
      if (!target) return json(res, 404, { ok: false, error: 'Player not found' });
      let room;
      if (body.code === 'new' || !body.code) {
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
    if (path === '/admin/start-room' && req.method === 'POST') {
      const body = await readBody(req);
      const room = rooms.get(String(body.code || '').toUpperCase().trim());
      if (!room) return json(res, 404, { ok: false, error: 'Room not found' });
      if (room.state === 'playing') return json(res, 409, { ok: false, error: 'Match already started' });
      startMatch(room);
      return json(res, 200, { ok: true, code: room.code, players: room.players.size });
    }
    if (path === '/admin/close-room' && req.method === 'POST') {
      const body = await readBody(req);
      const room = rooms.get(String(body.code || '').toUpperCase().trim());
      if (!room) return json(res, 404, { ok: false, error: 'Room not found' });
      for (const p of [...room.players.values()]) {
        send(p, { type: 'notice', text: 'Admin closed this room' });
        leaveRoom(p);
      }
      rooms.delete(room.code);
      return json(res, 200, { ok: true, closed: room.code });
    }
    if (path === '/admin/maintenance' && req.method === 'POST') {
      const body = await readBody(req);
      maintenance = { on: !!body.on, message: String(body.message || '').slice(0, 200) };
      for (const p of players.values()) send(p, { type: 'maintenance', ...maintenance });
      return json(res, 200, { ok: true, maintenance });
    }
    return json(res, 404, { ok: false, error: 'Unknown admin endpoint' });
  }

  json(res, 404, { ok: false, error: 'Not found' });
});

// ---------- WebSocket ----------
const wss = new WebSocketServer({ server });
wss.on('connection', ws => {
  const player = {
    id: uid(), ws, name: 'Player', uid: '', level: 1, rank: 'Bronze',
    ready: false, roomCode: null, lastStateAt: 0, alive: true,
    voice: false, voiceMuted: false,
  };
  players.set(player.id, player);
  send(player, { type: 'connected', playerId: player.id, notice, maintenance });

  ws.on('message', raw => { handleMessage(player, raw.toString()).catch(e => console.warn('[msg]', e.message)); });
  ws.on('pong', () => { player.alive = true; });
  ws.on('close', () => {
    leaveRoom(player); players.delete(player.id);
    if (player.uid && onlineByUid.get(player.uid) === player) onlineByUid.delete(player.uid);
    if (player.uid) knownProfiles.set(player.uid, { uid: player.uid, name: player.name,
      level: player.level, rank: player.rank, lastSeen: Date.now() });
  });
  ws.on('error', () => { try { ws.close(); } catch {} });
});

// Drop dead connections (Render/free proxies can leave half-open sockets).
setInterval(() => {
  for (const p of players.values()) {
    if (!p.alive) { try { p.ws.terminate(); } catch {} continue; }
    p.alive = false;
    try { p.ws.ping(); } catch {}
  }
}, 30000).unref();

server.listen(PORT, () => {
  console.log(`Raja Battle Royale server listening on port ${PORT}`);
});
