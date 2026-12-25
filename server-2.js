'use strict';
/**
 * Raja Battle Royale — online game server
 * Rooms (6-char code), quick matchmaking (max 20/room), lobby sync,
 * host-started matches, in-match state relay, chat, and an admin API.
 * Optional PostgreSQL persistence via DATABASE_URL (free Supabase/Neon):
 * accounts, rank, stars, coins, diamonds, violations and bans survive
 * restarts. Without DATABASE_URL it runs in-memory exactly as before.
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
const MODE_TARGET_PLAYERS = {
  'battle-royale': 20, 'br': 20, 'clash': 8, 'clash-squad': 8, 'cs': 8,
  'lone-wolf': 2, 'big-head': 8, 'custom': 20,
};
const RANK_TIERS = ['Bronze', 'Silver', 'Gold', 'Platinum', 'Diamond', 'Heroic', 'Master', 'Grandmaster'];
function rankTier(rank) {
  const i = RANK_TIERS.findIndex(r => r.toLowerCase() === String(rank || '').trim().toLowerCase());
  return i < 0 ? 0 : i;
}
// Players queue with nearby ranks: Bronze/Silver, Gold/Platinum, Diamond/Heroic, Master/Grandmaster.
const rankBand = rank => Math.floor(rankTier(rank) / 2);
const targetForMode = mode => MODE_TARGET_PLAYERS[String(mode || 'battle-royale').toLowerCase()] || MAX_PLAYERS;
// --- Anti-cheat limits (step 2): the server never blindly trusts the phone ---
const AC = {
  maxDamagePerHit: 200,     // one hit can never legitimately do more
  maxShotsPerSecond: 15,
  maxSpeedMps: 90,          // plane/parachute/vehicle/zipline stay under this
  maxHp: 200,
  maxAmmo: 999,
  maxMoney: 20000,          // CS buy money
  maxCurrency: 10000000,    // coins/diamonds claim sanity
  maxStars: 10000,
  maxLevel: 100,
};
const antiCheatLog = []; // recent violations, shown to admin only
function flagCheat(player, reason) {
  player.violations = (player.violations || 0) + 1;
  const entry = { at: new Date().toISOString(), name: player.name, uid: player.uid, reason, count: player.violations };
  antiCheatLog.push(entry);
  if (antiCheatLog.length > 100) antiCheatLog.shift();
  console.warn('[anti-cheat]', JSON.stringify(entry));
  send(player, { type: 'warning', reason, violations: player.violations });
  savePlayer(player); // violations survive restarts when DB is on
}

// --- Persistent database (optional, free PostgreSQL) ---
// Set DATABASE_URL in Render Environment (Supabase/Neon free Postgres).
// No DATABASE_URL -> in-memory mode, nothing breaks.
const DATABASE_URL = process.env.DATABASE_URL || '';
let dbPool = null;
let dbConnected = false;
let dbError = '';
let dbInitPromise = null;

function initDb() {
  if (dbInitPromise) return dbInitPromise;
  dbInitPromise = (async () => {
    if (!DATABASE_URL) { console.log('[db] DATABASE_URL not set, in-memory mode'); return false; }
    let Pool;
    try { ({ Pool } = require('pg')); }
    catch (e) { dbError = 'pg package missing'; console.warn('[db]', dbError); return false; }
    try {
      const local = /localhost|127\.0\.0\.1/.test(DATABASE_URL);
      dbPool = new Pool({
        connectionString: DATABASE_URL,
        ssl: local ? false : { rejectUnauthorized: false },
        max: 5,
        connectionTimeoutMillis: 10000,
      });
      dbPool.on('error', e => { dbConnected = false; dbError = String(e.message || e); console.warn('[db] pool error', dbError); });
      await dbPool.query(`
        CREATE TABLE IF NOT EXISTS players (
          uid TEXT PRIMARY KEY,
          name TEXT NOT NULL DEFAULT 'Player',
          level INTEGER NOT NULL DEFAULT 1,
          rank TEXT NOT NULL DEFAULT 'Bronze',
          stars INTEGER NOT NULL DEFAULT 0,
          coins BIGINT NOT NULL DEFAULT 0,
          diamonds BIGINT NOT NULL DEFAULT 0,
          banned_until TIMESTAMPTZ,
          ban_reason TEXT NOT NULL DEFAULT '',
          violations INTEGER NOT NULL DEFAULT 0,
          created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
          updated_at TIMESTAMPTZ NOT NULL DEFAULT now()
        );
        CREATE TABLE IF NOT EXISTS bans (
          id BIGSERIAL PRIMARY KEY,
          uid TEXT NOT NULL,
          reason TEXT NOT NULL DEFAULT '',
          banned_until TIMESTAMPTZ,
          created_by TEXT NOT NULL DEFAULT '',
          created_at TIMESTAMPTZ NOT NULL DEFAULT now()
        );
        CREATE TABLE IF NOT EXISTS reports (
          id BIGSERIAL PRIMARY KEY,
          reporter_uid TEXT NOT NULL DEFAULT '',
          reported_uid TEXT NOT NULL DEFAULT '',
          reason TEXT NOT NULL DEFAULT '',
          details TEXT NOT NULL DEFAULT '',
          status TEXT NOT NULL DEFAULT 'open',
          created_at TIMESTAMPTZ NOT NULL DEFAULT now()
        );
        CREATE INDEX IF NOT EXISTS idx_bans_uid ON bans(uid);
        CREATE INDEX IF NOT EXISTS idx_reports_reported ON reports(reported_uid);
      `);
      dbConnected = true; dbError = '';
      console.log('[db] PostgreSQL connected, tables ready');
      return true;
    } catch (e) {
      dbConnected = false; dbError = String(e.message || e);
      console.warn('[db] connect failed, in-memory mode:', dbError);
      return false;
    }
  })();
  return dbInitPromise;
}

const clampInt = (v, min, max, dflt) => {
  const n = Math.floor(Number(v));
  return Number.isFinite(n) ? Math.min(max, Math.max(min, n)) : dflt;
};

// Save (upsert) the player's persistent profile. Fire-and-forget safe.
async function savePlayer(player) {
  if (!dbPool || !dbConnected || !player.uid) return;
  try {
    await dbPool.query(
      `INSERT INTO players (uid, name, level, rank, stars, coins, diamonds, violations, updated_at)
       VALUES ($1,$2,$3,$4,$5,$6,$7,$8, now())
       ON CONFLICT (uid) DO UPDATE SET
         name = EXCLUDED.name, level = EXCLUDED.level, rank = EXCLUDED.rank,
         stars = EXCLUDED.stars, coins = EXCLUDED.coins, diamonds = EXCLUDED.diamonds,
         violations = GREATEST(players.violations, EXCLUDED.violations),
         updated_at = now()`,
      [player.uid, player.name, player.level, player.rank,
       player.stars || 0, player.coins || 0, player.diamonds || 0, player.violations || 0]);
  } catch (e) {
    dbConnected = false; dbError = String(e.message || e);
    console.warn('[db] save failed:', dbError);
  }
}

// On hello: load the saved profile if the uid exists, else create it.
// The database is the source of truth for rank/stars/currency/violations/ban.
async function loadOrCreatePlayer(player) {
  if (!player.uid) return;
  await initDb();
  if (!dbPool || !dbConnected) return;
  try {
    const { rows } = await dbPool.query('SELECT * FROM players WHERE uid = $1', [player.uid]);
    if (rows.length) {
      const r = rows[0];
      player.level = clampInt(r.level, 1, AC.maxLevel, 1);
      player.rank = RANK_TIERS[rankTier(r.rank)];
      player.stars = clampInt(r.stars, 0, AC.maxStars, 0);
      player.coins = clampInt(r.coins, 0, AC.maxCurrency, 0);
      player.diamonds = clampInt(r.diamonds, 0, AC.maxCurrency, 0);
      player.violations = Math.max(player.violations || 0, clampInt(r.violations, 0, 1000000, 0));
      player.bannedUntil = r.banned_until ? new Date(r.banned_until).toISOString() : null;
      player.banReason = r.ban_reason || '';
      if (player.name && player.name !== r.name) savePlayer(player); // keep latest display name
    } else {
      await savePlayer(player);
    }
  } catch (e) {
    dbConnected = false; dbError = String(e.message || e);
    console.warn('[db] load failed:', dbError);
  }
}

function profilePayload(player) {
  return {
    uid: player.uid, name: player.name, level: player.level, rank: player.rank,
    stars: player.stars || 0, coins: player.coins || 0, diamonds: player.diamonds || 0,
    violations: player.violations || 0,
    bannedUntil: player.bannedUntil || null, banReason: player.banReason || '',
    database: dbConnected,
  };
}

const startedAt = Date.now();

/** @type {Map<string, object>} roomCode -> room */
const rooms = new Map();
/** @type {Map<string, object>} playerId -> player */
const players = new Map();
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
    rankBand: opts.rankBand ?? null,
    targetPlayers: opts.quick ? targetForMode(opts.mode) : MAX_PLAYERS,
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
  if (!player.roomCode) return;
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
  for (const p of room.players.values()) { // fresh anti-cheat baseline each match
    p.lastPos = null; p.lastPosAt = 0; p.shotTimes = [];
  }
  broadcast(room, {
    type: 'match-started', code: room.code, mode: room.mode, map: room.map,
    botsFill: room.botsFill,
    botsNeeded: room.botsFill ? Math.max(0, room.targetPlayers - room.players.size) : 0,
    players: [...room.players.values()].map(p => ({ id: p.id, name: p.name })),
  });
}
function quickMatch(player, opts = {}) {
  const mode = opts.mode || 'battle-royale';
  const band = rankBand(player.rank);
  for (const room of rooms.values()) {
    if (room.quick && room.state === 'lobby' && room.players.size < room.targetPlayers &&
        room.mode === mode && room.rankBand === band) {
      joinRoom(player, room);
      send(player, { type: 'matchmaking', code: room.code, mode, waiting: room.players.size,
        target: room.targetPlayers, timeoutSec: Math.round(QUICK_MATCH_TIMEOUT_MS / 1000) });
      if (room.players.size >= room.targetPlayers) startMatch(room); // full: start now
      return;
    }
  }
  const room = makeRoom({ ...opts, mode, quick: true, rankBand: band });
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
      player.uid = String(msg.uid || '').slice(0, 16);
      player.level = Number(msg.level) || 1;
      if (player.level < 1 || player.level > AC.maxLevel) {
        flagCheat(player, 'abnormal level ' + player.level);
        player.level = Math.min(AC.maxLevel, Math.max(1, Math.floor(player.level) || 1));
      }
      player.rank = RANK_TIERS[rankTier(msg.rank)]; // unknown rank claims become Bronze
      player.stars = clampInt(msg.stars, 0, AC.maxStars, 0);
      player.coins = clampInt(msg.coins, 0, AC.maxCurrency, 0);
      player.diamonds = clampInt(msg.diamonds, 0, AC.maxCurrency, 0);
      await loadOrCreatePlayer(player); // DB profile wins when DATABASE_URL is set
      send(player, { type: 'welcome', playerId: player.id, notice, maintenance, profile: profilePayload(player) });
      break;
    }
    case 'profile': { // client reports rank/stars/currency changes; server sanity-checks + saves
      if (msg.name !== undefined) player.name = String(msg.name || 'Player').slice(0, 24);
      if (msg.level !== undefined) player.level = clampInt(msg.level, 1, AC.maxLevel, player.level);
      if (msg.rank !== undefined) player.rank = RANK_TIERS[rankTier(msg.rank)];
      if (msg.stars !== undefined) player.stars = clampInt(msg.stars, 0, AC.maxStars, player.stars || 0);
      if (msg.coins !== undefined) player.coins = clampInt(msg.coins, 0, AC.maxCurrency, player.coins || 0);
      if (msg.diamonds !== undefined) player.diamonds = clampInt(msg.diamonds, 0, AC.maxCurrency, player.diamonds || 0);
      await savePlayer(player);
      send(player, { type: 'profile-saved', profile: profilePayload(player) });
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
      // Anti-cheat: position must be finite numbers; impossible jumps are dropped.
      const pos = Array.isArray(msg.pos) ? msg.pos
        : (msg.pos && typeof msg.pos === 'object' ? [msg.pos.x, msg.pos.y, msg.pos.z] : null);
      if (pos) {
        if (!pos.every(v => Number.isFinite(Number(v)))) { flagCheat(player, 'invalid position'); return; }
        const p = pos.map(Number);
        const reset = ['jump', 'land', 'spawn', 'respawn'].includes(String(msg.action || ''));
        if (player.lastPos && !reset) {
          const dt = (now - player.lastPosAt) / 1000;
          const dist = Math.hypot(p[0] - player.lastPos[0], p[1] - player.lastPos[1], p[2] - player.lastPos[2]);
          if (dt > 0 && dist / dt > AC.maxSpeedMps && dist > 30) {
            flagCheat(player, 'speed/teleport ' + Math.round(dist) + 'm in ' + dt.toFixed(2) + 's');
            return; // do not relay, keep last trusted position
          }
        }
        player.lastPos = p; player.lastPosAt = now;
      }
      let hp = msg.hp;
      if (hp !== undefined) {
        hp = Number(hp);
        if (!Number.isFinite(hp) || hp < 0 || hp > AC.maxHp) {
          flagCheat(player, 'abnormal hp ' + msg.hp);
          hp = Number.isFinite(hp) ? Math.min(AC.maxHp, Math.max(0, hp)) : AC.maxHp;
        }
      }
      broadcast(room, {
        type: 'state', playerId: player.id,
        pos: msg.pos, rot: msg.rot, hp, action: msg.action,
      }, player.id);
      break;
    }
    case 'event': { // generic in-match events: shoot, hit, kill, loot, zone...
      const room = rooms.get(player.roomCode);
      if (!room) return;
      const ev = String(msg.event || '');
      const data = (msg.data && typeof msg.data === 'object') ? msg.data : {};
      const now = Date.now();
      // Fire-rate: too many shots in one second = dropped + logged.
      if (ev === 'shoot' || ev === 'fire') {
        player.shotTimes = (player.shotTimes || []).filter(t => now - t < 1000);
        if (player.shotTimes.length >= AC.maxShotsPerSecond) {
          flagCheat(player, 'fire rate too high');
          return;
        }
        player.shotTimes.push(now);
      }
      // Damage cap: one hit/kill claim above the cap is rejected outright.
      const dmg = Number(data.damage ?? data.dmg);
      if (Number.isFinite(dmg) && (dmg < 0 || dmg > AC.maxDamagePerHit)) {
        flagCheat(player, 'abnormal damage ' + dmg);
        return;
      }
      // Ammo / money / currency / rank-star sanity: abnormal claims are rejected.
      const checks = [
        ['ammo', AC.maxAmmo], ['money', AC.maxMoney], ['coins', AC.maxCurrency],
        ['diamonds', AC.maxCurrency], ['stars', AC.maxStars], ['rankPoints', AC.maxStars],
      ];
      for (const [key, max] of checks) {
        if (data[key] === undefined) continue;
        const v = Number(data[key]);
        if (!Number.isFinite(v) || v < 0 || v > max) {
          flagCheat(player, 'abnormal ' + key + ' ' + data[key]);
          return;
        }
      }
      // Persist validated profile changes carried by events.
      let profileChanged = false;
      if (data.coins !== undefined) { player.coins = clampInt(data.coins, 0, AC.maxCurrency, player.coins || 0); profileChanged = true; }
      if (data.diamonds !== undefined) { player.diamonds = clampInt(data.diamonds, 0, AC.maxCurrency, player.diamonds || 0); profileChanged = true; }
      if (data.stars !== undefined) { player.stars = clampInt(data.stars, 0, AC.maxStars, player.stars || 0); profileChanged = true; }
      if (data.rank !== undefined) { player.rank = RANK_TIERS[rankTier(data.rank)]; profileChanged = true; }
      if (profileChanged) savePlayer(player);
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
      database: dbConnected,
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
        database: { configured: !!DATABASE_URL, connected: dbConnected, error: dbConnected ? '' : dbError },
        roomList: [...rooms.values()].map(r => ({
          code: r.code, state: r.state, mode: r.mode, map: r.map, players: r.players.size,
        })),
        playerList: [...players.values()].map(p => ({
          id: p.id, name: p.name, uid: p.uid, level: p.level, rank: p.rank, room: p.roomCode,
          stars: p.stars || 0, coins: p.coins || 0, diamonds: p.diamonds || 0,
          violations: p.violations || 0, bannedUntil: p.bannedUntil || null,
        })),
        antiCheatLog: antiCheatLog.slice(-50),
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
    violations: 0, lastPos: null, lastPosAt: 0, shotTimes: [],
    stars: 0, coins: 0, diamonds: 0, bannedUntil: null, banReason: '',
  };
  players.set(player.id, player);
  send(player, { type: 'connected', playerId: player.id, notice, maintenance });

  ws.on('message', raw => { handleMessage(player, raw.toString()).catch(e => console.warn('[msg]', e.message)); });
  ws.on('pong', () => { player.alive = true; });
  ws.on('close', () => { savePlayer(player); leaveRoom(player); players.delete(player.id); });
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

initDb();
server.listen(PORT, () => {
  console.log(`Raja Battle Royale server listening on port ${PORT}`);
});
