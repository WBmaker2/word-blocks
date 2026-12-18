// 낱말 블록 팡팡 — Word Blocks Pop!
// Canvas 2D + WebAudio only. No external image or sound assets.
//
// 조작: 5×5 글자판에서 이웃한(가로·세로·대각선) 글자 블록을 손가락으로 이어
//       낱말을 만들고 손을 떼면 팡 터집니다. 60초 동안 최고 점수에 도전합니다.
// 키보드: 방향키/WASD 커서 이동, Space 블록 고르기, Enter 완성, Backspace 취소,
//         H 힌트, Esc 선택 취소/일시정지, P 일시정지, M 소리.

import { THEME_WORDS, PLAIN_WORDS } from "./words.js";

const canvas = document.getElementById("game");
const ctx = canvas.getContext("2d");

// ---------------------------------------------------------------------------
// DOM
// ---------------------------------------------------------------------------
const $ = (id) => document.getElementById(id);
const ui = {
  hud: $("hud"),
  score: $("score"),
  comboPill: $("combo-pill"),
  wordCount: $("word-count"),
  timerCard: $("timer-card"),
  timer: $("timer"),
  timerFill: $("timer-fill"),
  themeChip: $("theme-chip"),
  muteBtn: $("mute-btn"),
  iconSoundOn: $("icon-sound-on"),
  iconSoundOff: $("icon-sound-off"),
  pauseBtn: $("pause-btn"),
  wordBar: $("word-bar"),
  wordText: $("word-text"),
  wordScore: $("word-score"),
  boardSlot: $("board-slot"),
  hintBtn: $("hint-btn"),
  hintCount: $("hint-count"),
  shuffleBtn: $("shuffle-btn"),
  shuffleCount: $("shuffle-count"),
  titleScreen: $("title-screen"),
  titleBest: $("title-best"),
  titleCollected: $("title-collected"),
  startBtn: $("start-btn"),
  startLabel: $("start-label"),
  wordbookBtn: $("wordbook-btn"),
  updatesBtn: $("updates-btn"),
  pauseScreen: $("pause-screen"),
  resumeBtn: $("resume-btn"),
  restartPauseBtn: $("restart-pause-btn"),
  quitPauseBtn: $("quit-pause-btn"),
  resultsScreen: $("results-screen"),
  resultsEyebrow: $("results-eyebrow"),
  resultsTitle: $("results-title"),
  resultStars: $("result-stars"),
  finalScore: $("final-score"),
  recordBadge: $("record-badge"),
  finalBest: $("final-best"),
  statWords: $("stat-words"),
  statCombo: $("stat-combo"),
  statTheme: $("stat-theme"),
  foundCount: $("found-count"),
  foundList: $("found-list"),
  againBtn: $("again-btn"),
  homeBtn: $("home-btn"),
  wordbookScreen: $("wordbook-screen"),
  wordbookDesc: $("wordbook-desc"),
  wordbookList: $("wordbook-list"),
  wordbookCloseBtn: $("wordbook-close-btn"),
  updatesScreen: $("updates-screen"),
  updatesCloseBtn: $("updates-close-btn"),
  live: $("live-region"),
};
const starEls = [...ui.resultStars.querySelectorAll(".star-icon")];

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const rand = (a, b) => a + Math.random() * (b - a);
const fmt = (n) => Math.round(n).toLocaleString("ko-KR");

function fmtTime(sec) {
  const s = Math.max(0, Math.ceil(sec));
  if (s >= 60) return `1:${String(s - 60).padStart(2, "0")}`;
  return `0:${String(s).padStart(2, "0")}`;
}

function readStore(key, fallback) {
  try {
    const v = localStorage.getItem(key);
    return v === null ? fallback : v;
  } catch {
    return fallback;
  }
}

function writeStore(key, value) {
  try {
    localStorage.setItem(key, String(value));
  } catch {
    /* storage unavailable — game still works */
  }
}

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t0 = Math.imul(a ^ (a >>> 15), 1 | a);
    t0 = (t0 + Math.imul(t0 ^ (t0 >>> 7), 61 | t0)) ^ t0;
    return ((t0 ^ (t0 >>> 14)) >>> 0) / 4294967296;
  };
}

let prefersReducedMotion = false;
try {
  prefersReducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
} catch {
  /* ignore */
}

function rrect(c, x, y, w, h, r) {
  const rr = Math.max(0, Math.min(r, w / 2, h / 2));
  c.beginPath();
  c.moveTo(x + rr, y);
  c.lineTo(x + w - rr, y);
  c.quadraticCurveTo(x + w, y, x + w, y + rr);
  c.lineTo(x + w, y + h - rr);
  c.quadraticCurveTo(x + w, y + h, x + w - rr, y + h);
  c.lineTo(x + rr, y + h);
  c.quadraticCurveTo(x, y + h, x, y + h - rr);
  c.lineTo(x, y + rr);
  c.quadraticCurveTo(x, y, x + rr, y);
  c.closePath();
}

// ---------------------------------------------------------------------------
// Dictionary, trie & syllable pool
// ---------------------------------------------------------------------------
const SIZE = 5;
const CELLS = SIZE * SIZE;
const DICT = new Map(); // word -> { word, theme|null }
const THEMES = Object.keys(THEME_WORDS);

for (const [theme, list] of Object.entries(THEME_WORDS)) {
  for (const w of list) if (!DICT.has(w)) DICT.set(w, { word: w, theme });
}
for (const w of PLAIN_WORDS) if (!DICT.has(w)) DICT.set(w, { word: w, theme: null });
const ALL_WORDS = [...DICT.keys()];

function makeTrieNode() {
  return { children: new Map(), word: null, theme: null };
}
const TRIE = makeTrieNode();
for (const rec of DICT.values()) {
  let node = TRIE;
  for (const ch of rec.word) {
    let next = node.children.get(ch);
    if (!next) {
      next = makeTrieNode();
      node.children.set(ch, next);
    }
    node = next;
  }
  node.word = rec.word;
  node.theme = rec.theme;
}

// 8-direction neighbours for each of the 25 cells.
const NEIGHBORS = [];
for (let i = 0; i < CELLS; i++) {
  const r = Math.floor(i / SIZE);
  const c = i % SIZE;
  const list = [];
  for (let dr = -1; dr <= 1; dr++) {
    for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const nr = r + dr;
      const nc = c + dc;
      if (nr >= 0 && nr < SIZE && nc >= 0 && nc < SIZE) list.push(nr * SIZE + nc);
    }
  }
  NEIGHBORS.push(list);
}

function isAdjacent(a, b) {
  const ar = Math.floor(a / SIZE);
  const ac = a % SIZE;
  const br = Math.floor(b / SIZE);
  const bc = b % SIZE;
  return a !== b && Math.abs(ar - br) <= 1 && Math.abs(ac - bc) <= 1;
}

// Syllable pool for random fills: the most frequent syllables in the dictionary.
const SYL_TOP = (() => {
  const freq = new Map();
  for (const w of ALL_WORDS) {
    for (const ch of w) freq.set(ch, (freq.get(ch) || 0) + 1);
  }
  const arr = [...freq.entries()].sort((a, b) => b[1] - a[1]).slice(0, 150);
  const total = arr.reduce((s, x) => s + x[1], 0);
  let acc = 0;
  return { chars: arr.map((x) => x[0]), cum: arr.map((x) => (acc += x[1]) / total) };
})();

function randSyllable(rng) {
  const r = rng();
  let lo = 0;
  let hi = SYL_TOP.cum.length - 1;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (SYL_TOP.cum[mid] < r) lo = mid + 1;
    else hi = mid;
  }
  return SYL_TOP.chars[lo];
}

/** All dictionary words currently on the board (8-direction paths, no tile reuse). */
function findAllWords(tiles) {
  const chars = tiles.map((t) => t.ch);
  const found = new Map();

  function dfs(idx, node, path, used) {
    if (node.word && path.length >= 2 && !found.has(node.word)) {
      found.set(node.word, { word: node.word, cells: path.slice(), theme: node.theme });
    }
    if (path.length >= 4) return;
    for (const nb of NEIGHBORS[idx]) {
      if (used[nb]) continue;
      const next = node.children.get(chars[nb]);
      if (!next) continue;
      used[nb] = 1;
      path.push(nb);
      dfs(nb, next, path, used);
      path.pop();
      used[nb] = 0;
    }
  }

  for (let i = 0; i < CELLS; i++) {
    const node = TRIE.children.get(chars[i]);
    if (!node) continue;
    const used = new Uint8Array(CELLS);
    used[i] = 1;
    dfs(i, node, [i], used);
  }
  return [...found.values()];
}

function shuffleArr(arr, rng) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

// ---------------------------------------------------------------------------
// Audio — synthesized with WebAudio, no files
// ---------------------------------------------------------------------------
const sound = (() => {
  const VOLUME = 0.9;
  const PICK_NOTES = [523.25, 659.25, 783.99, 1046.5];
  const ROOTS = [523.25, 587.33, 659.25, 783.99, 880.0];
  let ac = null;
  let master = null;
  let ambGain = null;
  let ambStarted = false;
  let muted = readStore("word-blocks-muted", "0") === "1";
  let ducked = false;

  function ensure() {
    if (ac) {
      if (ac.state === "suspended") ac.resume().catch(() => {});
      return ac;
    }
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return null;
    try {
      ac = new AC();
    } catch {
      ac = null;
      return null;
    }
    master = ac.createGain();
    master.gain.value = muted ? 0 : VOLUME;
    master.connect(ac.destination);
    startAmbient();
    if (ac.state === "suspended") ac.resume().catch(() => {});
    return ac;
  }

  function startAmbient() {
    if (ambStarted || !ac) return;
    ambStarted = true;
    ambGain = ac.createGain();
    ambGain.gain.value = 0.42;
    ambGain.connect(master);

    const pad = (freq, type, gain) => {
      const o = ac.createOscillator();
      o.type = type;
      o.frequency.value = freq;
      const g = ac.createGain();
      g.gain.value = gain;
      o.connect(g);
      g.connect(ambGain);
      o.start();
    };
    pad(130.81, "sine", 0.03);
    pad(196.0, "sine", 0.022);
    pad(261.63, "sine", 0.012);
    pad(329.63, "triangle", 0.006);

    const lfo = ac.createOscillator();
    lfo.frequency.value = 0.08;
    const lfoG = ac.createGain();
    lfoG.gain.value = 0.08;
    lfo.connect(lfoG);
    lfoG.connect(ambGain.gain);
    lfo.start();
  }

  function tone(freq, type, when, dur, gain, freqEnd) {
    if (!ac) return;
    const o = ac.createOscillator();
    const g = ac.createGain();
    o.type = type;
    o.frequency.setValueAtTime(freq, when);
    if (freqEnd) o.frequency.exponentialRampToValueAtTime(Math.max(20, freqEnd), when + dur);
    g.gain.setValueAtTime(0.0001, when);
    g.gain.exponentialRampToValueAtTime(Math.max(0.0002, gain), when + 0.01);
    g.gain.exponentialRampToValueAtTime(0.0001, when + dur);
    o.connect(g);
    g.connect(master);
    o.start(when);
    o.stop(when + dur + 0.05);
  }

  function noise(when, dur, gain, cutoff, type = "lowpass") {
    if (!ac) return;
    const len = Math.max(1, Math.floor(ac.sampleRate * dur));
    const buf = ac.createBuffer(1, len, ac.sampleRate);
    const d = buf.getChannelData(0);
    for (let i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / len, 1.4);
    const src = ac.createBufferSource();
    src.buffer = buf;
    const f = ac.createBiquadFilter();
    f.type = type;
    f.frequency.value = cutoff;
    const g = ac.createGain();
    g.gain.setValueAtTime(gain, when);
    g.gain.exponentialRampToValueAtTime(0.0001, when + dur);
    src.connect(f);
    f.connect(g);
    g.connect(master);
    src.start(when);
  }

  function applyDuck() {
    if (!ac || !ambGain) return;
    ambGain.gain.setTargetAtTime(ducked ? 0.18 : 0.42, ac.currentTime, 0.12);
  }

  return {
    ensure,
    debugState: () => ({ created: !!ac, state: ac ? ac.state : "none", muted, ducked }),
    isMuted: () => muted,
    setMuted(next) {
      muted = next;
      writeStore("word-blocks-muted", muted ? "1" : "0");
      if (!muted) ensure();
      if (ac && master) master.gain.setTargetAtTime(muted ? 0 : VOLUME, ac.currentTime, 0.03);
    },
    toggleMuted() {
      this.setMuted(!muted);
      return muted;
    },
    setDucked(next) {
      ducked = next;
      applyDuck();
    },
    playPick(n) {
      if (!ac) return;
      const f = PICK_NOTES[(Math.max(1, n) - 1) % PICK_NOTES.length];
      const now = ac.currentTime;
      tone(f, "triangle", now, 0.12, 0.065);
      tone(f * 2, "sine", now, 0.07, 0.018);
    },
    playBack() {
      if (!ac) return;
      const now = ac.currentTime;
      tone(392, "sine", now, 0.08, 0.04, 294);
    },
    playInvalid() {
      if (!ac) return;
      const now = ac.currentTime;
      tone(250, "triangle", now, 0.18, 0.075, 170);
      tone(190, "sine", now + 0.02, 0.14, 0.04, 140);
    },
    playDeny() {
      if (!ac) return;
      tone(170, "triangle", ac.currentTime, 0.1, 0.05, 130);
    },
    playPop(len, combo, isTheme) {
      if (!ac) return;
      const now = ac.currentTime;
      const root = ROOTS[(Math.max(1, combo) - 1) % ROOTS.length];
      const steps = [1, 1.25, 1.5, 2.0];
      const n = Math.min(4, len);
      // soft pop thump
      tone(185, "sine", now, 0.13, 0.16, 85);
      for (let i = 0; i < n; i++) {
        const f = root * steps[i];
        tone(f, "triangle", now + i * 0.045, 0.3, 0.1);
        tone(f * 2, "sine", now + i * 0.045, 0.16, 0.03);
      }
      noise(now, 0.2, 0.032, 5200, "highpass");
      if (isTheme) {
        [1318.51, 1567.98, 2093.0].forEach((f, i) => tone(f, "sine", now + 0.08 + i * 0.05, 0.3, 0.075));
        noise(now + 0.06, 0.28, 0.024, 6500, "highpass");
      }
    },
    playCombo(combo) {
      if (!ac) return;
      const now = ac.currentTime;
      const base = combo >= 5 ? 1318.51 : 1046.5;
      tone(base, "triangle", now, 0.2, 0.07);
      tone(base * 1.5, "sine", now + 0.07, 0.24, 0.055);
    },
    playHint() {
      if (!ac) return;
      const now = ac.currentTime;
      tone(880, "sine", now, 0.14, 0.055);
      tone(1174.66, "triangle", now + 0.09, 0.2, 0.05);
    },
    playShuffle() {
      if (!ac) return;
      const now = ac.currentTime;
      noise(now, 0.32, 0.055, 1600, "bandpass");
      tone(320, "triangle", now, 0.26, 0.05, 720);
    },
    playTick(urgent) {
      if (!ac) return;
      tone(urgent ? 980 : 740, "sine", ac.currentTime, 0.055, urgent ? 0.06 : 0.038);
    },
    playStart() {
      if (!ac) return;
      const now = ac.currentTime;
      [523.25, 659.25, 783.99, 1046.5].forEach((f, i) => tone(f, "triangle", now + i * 0.06, 0.32, 0.075));
      noise(now, 0.35, 0.025, 5200, "highpass");
    },
    playEnd(great) {
      if (!ac) return;
      const now = ac.currentTime;
      if (great) {
        [523.25, 659.25, 783.99, 1046.5, 1318.51].forEach((f, i) => {
          tone(f, "triangle", now + i * 0.09, 0.5, 0.1);
          tone(f / 2, "sine", now + i * 0.09, 0.45, 0.04);
        });
        noise(now + 0.08, 0.45, 0.028, 6000, "highpass");
      } else {
        [392.0, 329.63, 261.63].forEach((f, i) => {
          tone(f, "triangle", now + i * 0.15, 0.5, 0.08);
          tone(f / 2, "sine", now + i * 0.15, 0.5, 0.035);
        });
      }
    },
  };
})();

// ---------------------------------------------------------------------------
// Constants & visuals
// ---------------------------------------------------------------------------
const ROUND_TIME = 60;
const POP_DUR = 0.26;
const FALL_DUR = 0.26;
const COMBO_WINDOW = 8.0;
const THEME_MULT = 1.5;
const BASE_SCORE = { 2: 20, 3: 45, 4: 90 };
const STAR_THRESHOLDS = [200, 500, 900];
const HINT_DUR = 3.2;

const TILE_COLORS = [
  { c: "#ff8b82", light: "#ffb8ae", d: "#d65f57" }, // coral
  { c: "#ffd166", light: "#ffe7a3", d: "#dfa63a" }, // sunny
  { c: "#58d8c0", light: "#98efdf", d: "#2fb29a" }, // mint
  { c: "#7ac5ff", light: "#b1dfff", d: "#4d9fe0" }, // sky
  { c: "#c3a8ff", light: "#e2d2ff", d: "#9a7ae3" }, // lilac
  { c: "#ffb16d", light: "#ffd2a6", d: "#e08a45" }, // peach
];

function charColor(ch) {
  let h = 0;
  for (const c of ch) h = (h * 31 + c.codePointAt(0)) >>> 0;
  return h % TILE_COLORS.length;
}

// ---------------------------------------------------------------------------
// State
// ---------------------------------------------------------------------------
let W = 0;
let H = 0;
let DPR = 1;
let t = 0; // visual clock (frozen while paused)
let last = performance.now();

let scene = "title"; // title | playing | paused | results
let modal = null; // null | "wordbook" | "updates"
let round = null;
let attract = null;
let lastTheme = null;

let gameGeom = null;
let attractGeom = null;
let backdropCanvas = null;
let backdropKey = "";

const fx = { particles: [], floats: [] };
let resultAt = 0;
let hudCache = { score: -1, comboShow: null, combo: -1, wordCount: -1, sec: -1, low: null, theme: null };

const progress = loadProgress();
function loadProgress() {
  const fallback = { best: 0, bestStars: 0, rounds: 0, words: [] };
  try {
    const raw = JSON.parse(readStore("word-blocks-progress", ""));
    if (raw && typeof raw === "object") {
      const best = Math.max(0, Math.floor(Number(raw.best) || 0));
      const bestStars = clamp(Math.floor(Number(raw.bestStars) || 0), 0, 3);
      const rounds = Math.max(0, Math.floor(Number(raw.rounds) || 0));
      const seen = new Set();
      const words = [];
      if (Array.isArray(raw.words)) {
        for (const w of raw.words) {
          if (typeof w === "string" && DICT.has(w) && !seen.has(w)) {
            seen.add(w);
            words.push(w);
          }
        }
      }
      return { best, bestStars, rounds, words };
    }
  } catch {
    /* ignore corrupt storage */
  }
  return fallback;
}
function saveProgress() {
  writeStore("word-blocks-progress", JSON.stringify(progress));
}

// ---------------------------------------------------------------------------
// Layout
// ---------------------------------------------------------------------------
function resize() {
  DPR = Math.min(window.devicePixelRatio || 1, 2);
  W = Math.max(320, window.innerWidth);
  H = Math.max(320, window.innerHeight);
  canvas.width = Math.round(W * DPR);
  canvas.height = Math.round(H * DPR);
  canvas.style.width = `${W}px`;
  canvas.style.height = `${H}px`;
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  backdropKey = "";
  computeLayouts();
}

function geomFromRect(r) {
  const size = Math.max(120, r.width || 300);
  const pad = Math.max(9, size * 0.045);
  const gap = Math.max(5, size * 0.018);
  const tile = (size - pad * 2 - gap * 4) / 5;
  return { x: r.left || 0, y: r.top || 0, size, pad, gap, tile };
}

function computeLayouts() {
  const rect = ui.boardSlot.getBoundingClientRect();
  gameGeom = geomFromRect({ left: rect.left, top: rect.top, width: rect.width || 330, height: rect.height || 330 });

  const wide = (W >= 860 && H >= 620) || (W >= 700 && H <= 560 && W >= H * 1.3);
  let cx;
  let cy;
  let size;
  if (wide) {
    size = clamp(Math.min(W * 0.34, H * 0.56), 260, 430);
    cx = W * 0.715;
    cy = H * 0.5;
  } else {
    size = clamp(Math.min(W * 0.58, H * 0.26), 166, 250);
    cx = W * 0.5;
    cy = H * 0.035 + 16 + size * 0.5;
  }
  attractGeom = geomFromRect({ left: cx - size / 2, top: cy - size / 2, width: size, height: size });
}

function cellCenter(geom, idx) {
  const col = idx % SIZE;
  const row = Math.floor(idx / SIZE);
  return {
    x: geom.x + geom.pad + col * (geom.tile + geom.gap) + geom.tile / 2,
    y: geom.y + geom.pad + row * (geom.tile + geom.gap) + geom.tile / 2,
  };
}

// ---------------------------------------------------------------------------
// Backdrop (paper, soft blobs, dots, faint syllables)
// ---------------------------------------------------------------------------
function ensureBackdrop() {
  const key = `${W}x${H}`;
  if (backdropCanvas && backdropKey === key) return;
  backdropKey = key;
  if (!backdropCanvas) backdropCanvas = document.createElement("canvas");
  backdropCanvas.width = Math.round(W * DPR);
  backdropCanvas.height = Math.round(H * DPR);
  const b = backdropCanvas.getContext("2d");
  b.setTransform(DPR, 0, 0, DPR, 0, 0);
  paintBackdrop(b);
}

function paintBackdrop(c) {
  c.fillStyle = "#fff6e7";
  c.fillRect(0, 0, W, H);
  const m = Math.min(W, H);

  // soft colour clouds
  const blobs = [
    [W * 0.07, H * 0.06, m * 0.62, "rgba(255, 125, 138, 0.16)"],
    [W * 0.96, H * 0.93, m * 0.66, "rgba(160, 130, 255, 0.14)"],
    [W * 0.93, H * 0.05, m * 0.5, "rgba(56, 207, 174, 0.13)"],
    [W * 0.04, H * 0.95, m * 0.52, "rgba(124, 198, 255, 0.13)"],
    [W * 0.5, H * 0.5, m * 0.8, "rgba(255, 209, 102, 0.09)"],
  ];
  for (const [bx, by, br, col] of blobs) {
    const g = c.createRadialGradient(bx, by, 0, bx, by, br);
    g.addColorStop(0, col);
    g.addColorStop(1, "rgba(255, 246, 231, 0)");
    c.fillStyle = g;
    c.beginPath();
    c.arc(bx, by, br, 0, Math.PI * 2);
    c.fill();
  }

  // dot grid
  c.fillStyle = "rgba(43, 33, 71, 0.055)";
  const step = 36;
  let row = 0;
  for (let y = 20; y < H; y += step, row++) {
    for (let x = row % 2 === 0 ? 20 : 38; x < W; x += step) {
      c.beginPath();
      c.arc(x, y, 1.6, 0, Math.PI * 2);
      c.fill();
    }
  }

  // faint floating Hangul letters & shapes
  const rng = mulberry32(20261218);
  const glyphs = ["가", "나", "다", "라", "마", "바", "사", "아", "자", "차", "카", "타", "파", "하", "글", "말", "꿈", "별", "팡", "짝"];
  const tints = ["rgba(255, 125, 138, 0.11)", "rgba(56, 207, 174, 0.11)", "rgba(160, 130, 255, 0.11)", "rgba(124, 198, 255, 0.11)", "rgba(230, 160, 40, 0.1)"];
  c.textAlign = "center";
  c.textBaseline = "middle";
  for (let i = 0; i < 14; i++) {
    const gx = rng() * W;
    const gy = rng() * H;
    const sz = (i < 6 ? 58 : 34) + rng() * (i < 6 ? 56 : 26);
    const rot = (rng() - 0.5) * 0.7;
    c.save();
    c.translate(gx, gy);
    c.rotate(rot);
    c.font = `900 ${Math.round(sz)}px "Pretendard", "Apple SD Gothic Neo", "Noto Sans KR", sans-serif`;
    c.fillStyle = tints[Math.floor(rng() * tints.length)];
    c.fillText(glyphs[Math.floor(rng() * glyphs.length)], 0, 0);
    c.restore();
  }
  // little sparkles
  for (let i = 0; i < 12; i++) {
    const sx = rng() * W;
    const sy = rng() * H;
    const sr = 4 + rng() * 6;
    c.save();
    c.translate(sx, sy);
    c.rotate(rng() * Math.PI);
    c.fillStyle = tints[Math.floor(rng() * tints.length)];
    rrect(c, -sr * 0.22, -sr, sr * 0.44, sr * 2, sr * 0.22);
    c.fill();
    rrect(c, -sr, -sr * 0.22, sr * 2, sr * 0.44, sr * 0.22);
    c.fill();
    c.restore();
  }
}

// ---------------------------------------------------------------------------
// Board generation, refill & playability
// ---------------------------------------------------------------------------
function makeTile(ch, opts = {}) {
  return {
    ch,
    ci: charColor(ch),
    drop: opts.drop || 0,
    fallT: opts.fallT === undefined ? 1 : opts.fallT,
    pulse: 0,
  };
}

/** Try to place `word` into empty or matching cells along a random path. */
function embedWord(tiles, word, rng, tries = 55) {
  const chars = [...word];
  const len = chars.length;
  for (let a = 0; a < tries; a++) {
    const start = Math.floor(rng() * CELLS);
    if (tiles[start] && tiles[start].ch !== chars[0]) continue;
    const path = [start];
    const used = new Set(path);
    let pos = start;
    let fail = false;
    for (let s = 1; s < len; s++) {
      const cands = [];
      for (const nb of NEIGHBORS[pos]) {
        if (used.has(nb)) continue;
        const tile = tiles[nb];
        if (!tile || tile.ch === chars[s]) cands.push(nb);
      }
      if (!cands.length) {
        fail = true;
        break;
      }
      const nb = cands[Math.floor(rng() * cands.length)];
      path.push(nb);
      used.add(nb);
      pos = nb;
    }
    if (fail) continue;
    let added = 0;
    for (let s = 0; s < len; s++) if (!tiles[path[s]]) added++;
    if (added === 0) continue;
    for (let s = 0; s < len; s++) {
      const idx = path[s];
      if (!tiles[idx]) tiles[idx] = makeTile(chars[s]);
    }
    return path;
  }
  return null;
}

/** Force `word` onto the board, overwriting letters if needed, and pulse changed tiles. */
function injectWord(tiles, word, rng, tries = 60) {
  const chars = [...word];
  const len = chars.length;
  for (let a = 0; a < tries; a++) {
    const start = Math.floor(rng() * CELLS);
    const path = [start];
    const used = new Set(path);
    let pos = start;
    let fail = false;
    for (let s = 1; s < len; s++) {
      const cands = NEIGHBORS[pos].filter((nb) => !used.has(nb));
      if (!cands.length) {
        fail = true;
        break;
      }
      const nb = cands[Math.floor(rng() * cands.length)];
      path.push(nb);
      used.add(nb);
      pos = nb;
    }
    if (fail) continue;
    let changed = 0;
    for (let s = 0; s < len; s++) {
      const idx = path[s];
      if (tiles[idx].ch !== chars[s]) {
        const old = tiles[idx];
        tiles[idx] = makeTile(chars[s], { drop: 0, fallT: 1 });
        tiles[idx].pulse = 1;
        changed++;
      }
    }
    if (changed > 0 || a > 8) return path;
  }
  return null;
}

function buildBoard(theme, rng, opts = {}) {
  const animate = opts.animate !== false;
  const tiles = new Array(CELLS).fill(null);
  let placed = 0;

  // 1) theme words first (guarantee golden words on the board)
  const themePool = shuffleArr((THEME_WORDS[theme] || []).slice(), rng);
  let themePlaced = 0;
  for (const w of themePool) {
    if (themePlaced >= 3) break;
    if (embedWord(tiles, w, rng)) {
      placed++;
      themePlaced++;
    }
  }
  // 2) mixed general words
  let attempts = 0;
  while (placed < 9 && attempts < 45) {
    attempts++;
    const pool = rng() < 0.45 ? PLAIN_WORDS : ALL_WORDS;
    const w = pool[Math.floor(rng() * pool.length)];
    if (embedWord(tiles, w, rng)) placed++;
  }
  // 3) fill remaining cells with frequent syllables
  for (let i = 0; i < CELLS; i++) {
    if (!tiles[i]) tiles[i] = makeTile(randSyllable(rng));
  }
  // 4) falling-in animation setup
  if (animate) {
    for (let i = 0; i < CELLS; i++) {
      const r = Math.floor(i / SIZE);
      const c = i % SIZE;
      tiles[i].drop = r + 1;
      tiles[i].fallT = -(c * 0.03);
    }
  } else {
    for (let i = 0; i < CELLS; i++) {
      tiles[i].drop = 0;
      tiles[i].fallT = 1;
    }
  }
  return tiles;
}

/** Make sure the board has an active-theme word and at least 4 playable words. */
function ensurePlayable(bs) {
  const rng = bs.rng;
  let words = findAllWords(bs.tiles);
  for (let guard = 0; guard < 16; guard++) {
    const hasTheme = words.some((w) => w.theme === bs.theme);
    if (hasTheme && words.length >= 4) break;
    let target = null;
    if (!hasTheme) {
      const pool = THEME_WORDS[bs.theme] || [];
      const existing = new Set(words.map((w) => w.word));
      const cands = pool.filter((w) => !existing.has(w));
      target = cands.length ? cands[Math.floor(rng() * cands.length)] : pool[Math.floor(rng() * pool.length)];
    } else {
      const existing = new Set(words.map((w) => w.word));
      for (let a = 0; a < 12; a++) {
        const cand = ALL_WORDS[Math.floor(rng() * ALL_WORDS.length)];
        if (!existing.has(cand)) {
          target = cand;
          break;
        }
      }
    }
    if (!target) break;
    injectWord(bs.tiles, target, rng);
    words = findAllWords(bs.tiles);
  }
  bs.boardWords = words;
  return words;
}

/** Remove popped cells, drop tiles above them, spawn new tiles on top. */
function applyRefill(bs, cells) {
  const removed = new Set(cells);
  const old = bs.tiles;
  const next = new Array(CELLS);
  for (let c = 0; c < SIZE; c++) {
    let removedBelow = 0;
    const remain = [];
    for (let r = SIZE - 1; r >= 0; r--) {
      const idx = r * SIZE + c;
      if (removed.has(idx)) {
        removedBelow++;
        continue;
      }
      const tile = old[idx];
      tile.drop = removedBelow;
      tile.fallT = 0;
      remain.unshift(tile);
    }
    const k = removedBelow;
    const count = remain.length;
    for (let j = 0; j < count; j++) next[(j + k) * SIZE + c] = remain[j];
    for (let j = 0; j < k; j++) {
      const tile = makeTile(randSyllable(bs.rng));
      tile.drop = k;
      tile.fallT = -(0.012 * c);
      next[j * SIZE + c] = tile;
    }
  }
  bs.tiles = next;
  ensurePlayable(bs);
}

// ---------------------------------------------------------------------------
// Scoring helpers
// ---------------------------------------------------------------------------
const round5 = (n) => Math.round(n / 5) * 5;

function scoreInfo(word, curCombo, comboTimer, theme) {
  const rec = DICT.get(word);
  if (!rec) return null;
  const base = BASE_SCORE[word.length] || 20;
  const nextCombo = comboTimer > 0 ? curCombo + 1 : 1;
  const mult = 1 + Math.min(nextCombo - 1, 4) * 0.25;
  const isTheme = !!rec.theme && rec.theme === theme;
  const pts = round5(base * mult * (isTheme ? THEME_MULT : 1));
  return { pts, isTheme, nextCombo, mult, base, rec };
}

// ---------------------------------------------------------------------------
// FX (normalised to whichever board geometry is active)
// ---------------------------------------------------------------------------
function addParticle(bx, by, vx, vy, life, r, color, drag = 2.4, grav = 0.7) {
  fx.particles.push({ x: bx, y: by, vx, vy, life, maxLife: life, r, color, drag, grav });
}

function addFloat(bx, by, text, color, fontFrac, life = 0.95, vy = -0.15) {
  fx.floats.push({ x: bx, y: by, text, color, fontFrac, life, maxLife: life, vy });
}

function spawnPopFx(cells, tiles, info, geom) {
  if (!geom) return;
  const size = geom.size;
  const colors = [];
  let sx = 0;
  let sy = 0;
  for (const idx of cells) {
    const c = cellCenter(geom, idx);
    const nx = (c.x - geom.x) / size;
    const ny = (c.y - geom.y) / size;
    colors.push(TILE_COLORS[tiles[idx].ci].c);
    sx += nx;
    sy += ny;
    for (let i = 0; i < 4; i++) {
      const a = rand(0, Math.PI * 2);
      const sp = rand(0.08, 0.3);
      addParticle(nx + rand(-0.02, 0.02), ny + rand(-0.02, 0.02), Math.cos(a) * sp, Math.sin(a) * sp - 0.08, rand(0.3, 0.6), rand(0.006, 0.012), colors[colors.length - 1]);
    }
  }
  const cnt = cells.length;
  const cx = sx / cnt;
  const cy = sy / cnt;
  const extra = 14 + cnt * 4 + (info.isTheme ? 10 : 0);
  const allColors = [...colors, "#ffffff", "#ffe08a", "#ffd166"];
  for (let i = 0; i < extra; i++) {
    const a = rand(0, Math.PI * 2);
    const sp = rand(0.14, 0.5);
    addParticle(cx + rand(-0.03, 0.03), cy + rand(-0.03, 0.03), Math.cos(a) * sp, Math.sin(a) * sp - 0.14, rand(0.42, 0.85), rand(0.007, 0.016), allColors[Math.floor(Math.random() * allColors.length)], 2.2, 0.85);
  }
  if (info.pts > 0) {
    const mainY = clamp(cy - 0.02, 0.17, 0.84);
    addFloat(cx, mainY, `+${info.pts}`, info.isTheme ? "#ffe08a" : "#b9fff0", info.isTheme ? 0.082 : 0.074, 1.0);
    if (info.isTheme) {
      const bonusY = mainY < 0.3 ? mainY + 0.095 : mainY - 0.082;
      addFloat(cx, bonusY, "황금 낱말!", "#ffe08a", 0.042, 1.12);
    } else if (cells.length === 4) {
      const bonusY = mainY < 0.3 ? mainY + 0.088 : mainY - 0.078;
      addFloat(cx, bonusY, "4글자!", "#ffd1dc", 0.038, 1.0);
    }
  }
}

function spawnBurstOnly(cells, tiles, geom, isTheme) {
  spawnPopFx(cells, tiles, { pts: 0, isTheme }, geom);
}

function spawnConfettiFx(geom) {
  if (!geom) return;
  const palette = ["#ff8b82", "#ffd166", "#58d8c0", "#7ac5ff", "#c3a8ff", "#ffb16d", "#ffffff"];
  const n = 64;
  for (let i = 0; i < n; i++) {
    const a = rand(-Math.PI * 0.92, -Math.PI * 0.08);
    const sp = rand(0.35, 0.95);
    addParticle(rand(0.15, 0.85), rand(-0.05, 0.2), Math.cos(a) * sp * 0.7, Math.sin(a) * sp * 0.7, rand(0.9, 1.6), rand(0.009, 0.017), palette[Math.floor(Math.random() * palette.length)], 1.1, 1.0);
  }
}

function updateFx(dt) {
  for (let i = fx.particles.length - 1; i >= 0; i--) {
    const p = fx.particles[i];
    p.vy += p.grav * dt;
    const drag = Math.exp(-p.drag * dt);
    p.vx *= drag;
    p.vy *= drag;
    p.x += p.vx * dt;
    p.y += p.vy * dt;
    p.life -= dt;
    if (p.life <= 0) fx.particles.splice(i, 1);
  }
  for (let i = fx.floats.length - 1; i >= 0; i--) {
    const f = fx.floats[i];
    f.y += f.vy * dt;
    f.vy *= Math.exp(-1.8 * dt);
    f.life -= dt;
    if (f.life <= 0) fx.floats.splice(i, 1);
  }
}

// ---------------------------------------------------------------------------
// Attract (title background) mode
// ---------------------------------------------------------------------------
function pickAttractTheme() {
  const pool = THEMES.filter((x) => x !== lastTheme);
  return pool[Math.floor(Math.random() * pool.length)];
}

function resetAttract() {
  const rng = mulberry32(((Date.now() & 0x7fffffff) ^ Math.floor(Math.random() * 0xffffff)) >>> 0);
  const theme = pickAttractTheme();
  const tiles = buildBoard(theme, rng, { animate: false });
  const bs = {
    theme,
    rng,
    tiles,
    boardWords: [],
    selection: [],
    pop: null,
    hint: null,
    cursor: { idx: 12, visible: false },
  };
  ensurePlayable(bs);
  attract = { bs, phase: "idle", timer: 0.9, targetWord: null, targetCells: [], themeWord: false };
  fx.particles = [];
  fx.floats = [];
}

function updateAttract(dt) {
  if (!attract) return;
  const bs = attract.bs;
  for (const tile of bs.tiles) {
    if (tile.pulse > 0) tile.pulse = Math.max(0, tile.pulse - dt * 3.5);
    if (tile.fallT < 1.2) tile.fallT += dt;
  }
  if (bs.pop) {
    bs.pop.t += dt;
    if (bs.pop.t >= POP_DUR) {
      const cells = bs.pop.cells;
      bs.pop = null;
      applyRefill(bs, cells);
      attract.phase = "idle";
      attract.timer = 1.15;
    }
    return;
  }
  if (attract.phase === "idle") {
    attract.timer -= dt;
    if (attract.timer <= 0) {
      const words = bs.boardWords && bs.boardWords.length ? bs.boardWords : ensurePlayable(bs);
      const longOnes = words.filter((w) => w.cells.length >= 3);
      const pool = longOnes.length ? longOnes : words;
      if (!pool.length) {
        ensurePlayable(bs);
        attract.timer = 0.5;
        return;
      }
      const pick = pool[Math.floor(Math.random() * pool.length)];
      attract.targetWord = pick.word;
      attract.targetCells = pick.cells.slice();
      attract.themeWord = pick.theme === bs.theme;
      bs.selection = [];
      attract.phase = "select";
      attract.timer = 0.16;
    }
    return;
  }
  if (attract.phase === "select") {
    attract.timer -= dt;
    if (attract.timer <= 0) {
      if (bs.selection.length < attract.targetCells.length) {
        bs.selection.push(attract.targetCells[bs.selection.length]);
        attract.timer = 0.12;
      } else {
        attract.phase = "wait";
        attract.timer = 0.3;
      }
    }
    return;
  }
  if (attract.phase === "wait") {
    attract.timer -= dt;
    if (attract.timer <= 0) {
      spawnBurstOnly(attract.targetCells, bs.tiles, attractGeom, attract.themeWord);
      bs.pop = { cells: attract.targetCells.slice(), t: 0, word: attract.targetWord, pts: 0, isTheme: attract.themeWord };
      bs.selection = [];
      attract.phase = "pop";
    }
  }
}

// ---------------------------------------------------------------------------
// Scene / overlay management
// ---------------------------------------------------------------------------
function syncOverlays() {
  document.body.dataset.scene = scene;
  ui.titleScreen.hidden = !(scene === "title" && !modal);
  ui.pauseScreen.hidden = scene !== "paused";
  ui.resultsScreen.hidden = scene !== "results";
  ui.wordbookScreen.hidden = modal !== "wordbook";
  ui.updatesScreen.hidden = modal !== "updates";
  ui.hud.setAttribute("aria-hidden", scene === "playing" || scene === "paused" ? "false" : "true");
}

function focusLater(el, check) {
  setTimeout(() => {
    if (check && !check()) return;
    try {
      el.focus({ preventScroll: true });
    } catch {
      el.focus();
    }
  }, 40);
}

function isSecondaryFocused(primaryBtn) {
  const el = document.activeElement;
  return !!el && el.tagName === "BUTTON" && el !== primaryBtn;
}

function blurActive() {
  const el = document.activeElement;
  if (el && el.tagName === "BUTTON" && typeof el.blur === "function") el.blur();
}

// ---------------------------------------------------------------------------
// HUD / word bar / tools
// ---------------------------------------------------------------------------
function updateHud(force = false) {
  if (!round) return;
  if (force || round.score !== hudCache.score) {
    ui.score.textContent = fmt(round.score);
    hudCache.score = round.score;
  }
  const comboShow = round.combo >= 2;
  if (force || comboShow !== hudCache.comboShow || round.combo !== hudCache.combo) {
    ui.comboPill.hidden = !comboShow;
    ui.comboPill.textContent = `콤보 ×${round.combo}`;
    hudCache.comboShow = comboShow;
    hudCache.combo = round.combo;
  }
  if (force || round.words.length !== hudCache.wordCount) {
    ui.wordCount.textContent = `찾은 낱말 ${round.words.length}개`;
    hudCache.wordCount = round.words.length;
  }
  const sec = Math.max(0, Math.ceil(round.timeLeft));
  if (force || sec !== hudCache.sec) {
    ui.timer.textContent = fmtTime(sec);
    hudCache.sec = sec;
  }
  ui.timerFill.style.transform = `scaleX(${clamp(round.timeLeft / ROUND_TIME, 0, 1)})`;
  const low = round.timeLeft <= 10 && scene === "playing";
  if (force || low !== hudCache.low) {
    ui.timerCard.classList.toggle("low", low);
    hudCache.low = low;
  }
  if (force || round.bs.theme !== hudCache.theme) {
    ui.themeChip.textContent = `오늘의 주제 · ${round.bs.theme}`;
    hudCache.theme = round.bs.theme;
  }
}

function updateTools() {
  const available = scene === "playing" && round && round.timeLeft > 0 && !round.bs.pop;
  if (round) {
    ui.hintCount.textContent = String(round.hintLeft);
    ui.shuffleCount.textContent = String(round.shuffleLeft);
    ui.hintBtn.disabled = !(available && round.hintLeft > 0);
    ui.shuffleBtn.disabled = !(available && round.shuffleLeft > 0);
  } else {
    ui.hintBtn.disabled = true;
    ui.shuffleBtn.disabled = true;
  }
}

function setWordBar(mode, text, scoreText) {
  ui.wordBar.classList.remove("placeholder", "valid", "error");
  if (mode) ui.wordBar.classList.add(mode);
  ui.wordText.textContent = text;
  if (scoreText) {
    ui.wordScore.hidden = false;
    ui.wordScore.textContent = scoreText;
  } else {
    ui.wordScore.hidden = true;
  }
}

function refreshWordBar() {
  if (!round) return;
  if (round.barMsg && t < round.barMsg.until) {
    if (round.barMsg.mode === "error") setWordBar("error", round.barMsg.text, "");
    else setWordBar("valid", round.barMsg.text, round.barMsg.score || "");
    return;
  }
  if (round.barMsg) round.barMsg = null;
  const sel = round.bs.selection;
  if (!sel.length) {
    setWordBar("placeholder", "글자를 이어 보세요", "");
    return;
  }
  const word = sel.map((i) => round.bs.tiles[i].ch).join("");
  const info = sel.length >= 2 ? scoreInfo(word, round.combo, round.comboTimer, round.bs.theme) : null;
  if (info) setWordBar("valid", word, `+${info.pts}`);
  else setWordBar("", word, "");
}

// ---------------------------------------------------------------------------
// Round flow
// ---------------------------------------------------------------------------
function pickTheme() {
  const pool = THEMES.filter((x) => x !== lastTheme);
  const theme = pool[Math.floor(Math.random() * pool.length)];
  lastTheme = theme;
  return theme;
}

function startRound() {
  modal = null;
  const theme = pickTheme();
  const rng = mulberry32(((Date.now() & 0x7fffffff) ^ Math.floor(Math.random() * 0xffffff) ^ (t * 1000)) >>> 0);
  const tiles = buildBoard(theme, rng, { animate: true });
  const bs = {
    theme,
    rng,
    tiles,
    boardWords: [],
    selection: [],
    pop: null,
    hint: null,
    cursor: { idx: 12, visible: false },
  };
  ensurePlayable(bs);
  round = {
    bs,
    score: 0,
    combo: 0,
    comboTimer: 0,
    maxCombo: 0,
    words: [],
    timeLeft: ROUND_TIME,
    hintLeft: 3,
    shuffleLeft: 1,
    lock: 0.46,
    dragging: false,
    pointerId: null,
    barMsg: null,
    lastHintWord: null,
    lastTickSec: ROUND_TIME,
  };
  hudCache = { score: -1, comboShow: null, combo: -1, wordCount: -1, sec: -1, low: null, theme: null };
  fx.particles = [];
  fx.floats = [];
  scene = "playing";
  syncOverlays();
  computeLayouts();
  refreshWordBar();
  updateTools();
  updateHud(true);
  sound.ensure();
  sound.setDucked(false);
  sound.playStart();
  ui.live.textContent = `오늘의 주제는 ${theme}입니다. 60초 동안 낱말을 찾아 보세요!`;
}

function endRound() {
  if (scene !== "playing" || !round) return;
  const r = round;
  r.timeLeft = Math.max(0, r.timeLeft);
  r.dragging = false;
  r.pointerId = null;
  r.bs.selection = [];
  r.bs.pop = null;
  r.bs.hint = null;
  r.barMsg = null;

  const score = r.score;
  const stars = score >= STAR_THRESHOLDS[2] ? 3 : score >= STAR_THRESHOLDS[1] ? 2 : score >= STAR_THRESHOLDS[0] ? 1 : 0;
  const prevBest = progress.best;
  const newBest = score > prevBest;
  if (newBest) progress.best = score;
  if (stars > progress.bestStars) progress.bestStars = stars;
  progress.rounds++;
  const known = new Set(progress.words);
  for (const w of r.words) {
    if (!known.has(w.word)) {
      known.add(w.word);
      progress.words.push(w.word);
    }
  }
  saveProgress();
  resultAt = performance.now();

  const titles = ["한 번 더 도전!", "낱말 탐험가!", "낱말 달인!", "낱말 마법사!"];
  ui.resultsTitle.textContent = titles[stars];
  ui.resultsEyebrow.textContent = "한 판 완료!";
  ui.finalScore.textContent = fmt(score);
  ui.recordBadge.hidden = !newBest;
  ui.finalBest.textContent = fmt(progress.best);
  ui.statWords.textContent = `${r.words.length}개`;
  ui.statCombo.textContent = `×${r.maxCombo}`;
  ui.statTheme.textContent = r.bs.theme;
  ui.resultStars.setAttribute("aria-label", `별 ${stars}개`);
  starEls.forEach((el) => {
    el.classList.remove("filled");
    el.style.animationDelay = "";
  });
  ui.foundCount.textContent = r.words.length ? `(${r.words.length}개)` : "";
  if (r.words.length) {
    ui.foundList.innerHTML = r.words
      .map((w) => `<span class="word-chip${w.theme ? " gold" : ""}${w.len >= 4 ? " long" : ""}">${w.word}<small>+${w.pts}</small></span>`)
      .join("");
  } else {
    ui.foundList.innerHTML = '<span class="empty-words">찾은 낱말이 없어요. 다음 판엔 꼭 찾아봐요!</span>';
  }

  scene = "results";
  syncOverlays();
  updateTools();
  sound.playEnd(newBest && score > 0);
  spawnConfettiFx(gameGeom);
  window.setTimeout(() => {
    starEls.forEach((el, i) => {
      if (i < stars) {
        el.style.animationDelay = `${0.14 + i * 0.22}s`;
        el.classList.add("filled");
      }
    });
  }, 60);
  focusLater(ui.againBtn, () => scene === "results" && !modal);
  ui.live.textContent = `한 판 종료. 점수 ${score}점, 별 ${stars}개, 찾은 낱말 ${r.words.length}개. ${newBest ? "새 최고 기록입니다." : ""}`;
}

function pauseGame() {
  if (scene !== "playing" || !round) return;
  if (round.dragging) {
    round.dragging = false;
    round.pointerId = null;
  }
  round.bs.selection = [];
  round.barMsg = null;
  refreshWordBar();
  sound.setDucked(true);
  scene = "paused";
  syncOverlays();
  updateTools();
  focusLater(ui.resumeBtn, () => scene === "paused" && !modal);
}

function resumeGame() {
  if (scene !== "paused") return;
  sound.ensure();
  sound.setDucked(false);
  scene = "playing";
  syncOverlays();
  updateTools();
  blurActive();
}

function goHome() {
  scene = "title";
  modal = null;
  sound.setDucked(false);
  round = null;
  fx.particles = [];
  fx.floats = [];
  resetAttract();
  syncOverlays();
  updateTitleProgress();
  updateTools();
  focusLater(ui.startBtn, () => scene === "title" && !modal);
}

function updateTitleProgress() {
  ui.titleBest.textContent = progress.best > 0 ? `${fmt(progress.best)}점` : "아직 기록이 없어요";
  ui.titleCollected.textContent = `모은 낱말 ${progress.words.length}개`;
}

function toggleMute() {
  sound.ensure();
  sound.toggleMuted();
  syncMuteButton();
}

function syncMuteButton() {
  const m = sound.isMuted();
  ui.muteBtn.setAttribute("aria-pressed", String(m));
  ui.muteBtn.setAttribute("aria-label", m ? "소리 켜기" : "소리 끄기");
  ui.iconSoundOn.hidden = m;
  ui.iconSoundOff.hidden = !m;
}

// ---------------------------------------------------------------------------
// Selection, submission & tools
// ---------------------------------------------------------------------------
function canInteract() {
  return scene === "playing" && round && !modal && round.timeLeft > 0 && !round.bs.pop && round.lock <= 0;
}

function clearSelection(newBar = true) {
  if (!round) return;
  round.bs.selection = [];
  round.dragging = false;
  round.pointerId = null;
  if (newBar) refreshWordBar();
}

function submitWord(word, cells) {
  if (!round || scene !== "playing" || round.bs.pop || round.timeLeft <= 0) return null;
  const info = scoreInfo(word, round.combo, round.comboTimer, round.bs.theme);
  if (!info) return null;
  round.combo = info.nextCombo;
  if (round.combo > round.maxCombo) round.maxCombo = round.combo;
  round.comboTimer = COMBO_WINDOW;
  round.score += info.pts;
  round.words.push({ word, pts: info.pts, theme: info.isTheme, len: word.length });
  round.bs.hint = null;
  round.lastHintWord = null;
  round.bs.selection = [];
  round.dragging = false;
  round.pointerId = null;
  round.barMsg = { text: word, score: `+${info.pts}`, mode: "popped", until: t + 0.95 };
  round.bs.pop = { cells: cells.slice(), t: 0, word, pts: info.pts, isTheme: info.isTheme };
  refreshWordBar();
  updateTools();
  updateHud(true);
  spawnPopFx(cells, round.bs.tiles, info, gameGeom);
  sound.playPop(word.length, round.combo, info.isTheme);
  if (round.combo === 3 || round.combo === 5) sound.playCombo(round.combo);
  return info;
}

function finishSelection() {
  if (!round) return;
  round.dragging = false;
  round.pointerId = null;
  if (scene !== "playing") return;
  const sel = round.bs.selection;
  if (sel.length >= 2) {
    const word = sel.map((i) => round.bs.tiles[i].ch).join("");
    if (DICT.has(word)) {
      submitWord(word, sel.slice());
      return;
    }
    round.barMsg = { text: "사전에 없는 낱말이에요", mode: "error", until: t + 1.0 };
    round.bs.selection = [];
    sound.playInvalid();
    refreshWordBar();
    return;
  }
  round.bs.selection = [];
  refreshWordBar();
}

function useHint() {
  if (!round || scene !== "playing" || round.bs.pop || round.timeLeft <= 0) return false;
  if (round.hintLeft <= 0) {
    sound.playDeny();
    return false;
  }
  const words = round.bs.boardWords && round.bs.boardWords.length ? round.bs.boardWords : ensurePlayable(round.bs);
  if (!words.length) {
    sound.playDeny();
    return false;
  }
  const rank = (w) => (w.theme === round.bs.theme ? 12 : 0) + w.cells.length * 3;
  let list = words.filter((w) => w.word !== round.lastHintWord);
  if (!list.length) list = words.slice();
  list.sort((a, b) => rank(b) - rank(a));
  const pick = list[0];
  round.hintLeft--;
  round.lastHintWord = pick.word;
  round.bs.hint = { cells: pick.cells.slice(), t: 0, dur: HINT_DUR };
  round.bs.selection = [];
  round.dragging = false;
  round.pointerId = null;
  round.barMsg = null;
  refreshWordBar();
  updateTools();
  sound.playHint();
  ui.live.textContent = `힌트! ${pick.cells.length}글자 낱말의 길을 보여드려요.`;
  return true;
}

function useShuffle() {
  if (!round || scene !== "playing" || round.bs.pop || round.timeLeft <= 0) return false;
  if (round.shuffleLeft <= 0) {
    sound.playDeny();
    return false;
  }
  round.shuffleLeft--;
  round.bs.selection = [];
  round.bs.hint = null;
  round.bs.pop = null;
  round.dragging = false;
  round.pointerId = null;
  round.lastHintWord = null;
  round.barMsg = null;
  round.bs.tiles = buildBoard(round.bs.theme, round.bs.rng, { animate: true });
  ensurePlayable(round.bs);
  round.lock = 0.46;
  refreshWordBar();
  updateTools();
  sound.playShuffle();
  ui.live.textContent = "글자판을 새로 섞었어요.";
  return true;
}

// ---------------------------------------------------------------------------
// Gameplay update
// ---------------------------------------------------------------------------
function updateRound(dt) {
  if (!round) return;
  const bs = round.bs;
  round.lock = Math.max(0, round.lock - dt);
  for (const tile of bs.tiles) {
    if (tile.fallT < 1.2) tile.fallT += dt;
    if (tile.pulse > 0) tile.pulse = Math.max(0, tile.pulse - dt * 3.5);
  }
  if (round.comboTimer > 0) {
    round.comboTimer -= dt;
    if (round.comboTimer <= 0) {
      round.comboTimer = 0;
      round.combo = 0;
      updateHud();
    }
  }
  if (bs.hint) {
    bs.hint.t += dt;
    if (bs.hint.t >= bs.hint.dur) bs.hint = null;
  }
  if (round.barMsg && t >= round.barMsg.until) {
    round.barMsg = null;
    refreshWordBar();
  }
  if (bs.pop) {
    bs.pop.t += dt;
    if (bs.pop.t >= POP_DUR) {
      const cells = bs.pop.cells;
      bs.pop = null;
      applyRefill(bs, cells);
      round.lock = 0.24;
      refreshWordBar();
      updateTools();
    }
  }
  round.timeLeft -= dt;
  const sec = Math.ceil(Math.max(0, round.timeLeft));
  if (sec !== round.lastTickSec) {
    round.lastTickSec = sec;
    if (sec <= 10 && sec > 0) sound.playTick(sec <= 3);
  }
  if (round.timeLeft <= 0) {
    round.timeLeft = 0;
    updateHud(true);
    endRound();
    return;
  }
  updateHud();
}

// ---------------------------------------------------------------------------
// Input — pointer
// ---------------------------------------------------------------------------
function cellFromPointer(e) {
  if (!gameGeom) return -1;
  const g = gameGeom;
  const px = e.clientX - g.x;
  const py = e.clientY - g.y;
  if (px < -g.pad || py < -g.pad || px > g.size + g.pad || py > g.size + g.pad) return -1;
  let best = -1;
  let bestD = 1e9;
  for (let i = 0; i < CELLS; i++) {
    const c = cellCenter(g, i);
    const d = Math.hypot(e.clientX - c.x, e.clientY - c.y);
    if (d < bestD) {
      bestD = d;
      best = i;
    }
  }
  return bestD <= g.tile * 0.66 ? best : -1;
}

ui.boardSlot.addEventListener("pointerdown", (e) => {
  if (!canInteract()) return;
  if (e.pointerType === "mouse" && e.button !== 0) return;
  const idx = cellFromPointer(e);
  if (idx < 0) return;
  e.preventDefault();
  sound.ensure();
  try {
    ui.boardSlot.setPointerCapture(e.pointerId);
  } catch {
    /* older browsers */
  }
  const bs = round.bs;
  bs.cursor.visible = false;
  bs.hint = bs.hint ? bs.hint : null;
  round.barMsg = null;
  round.dragging = true;
  round.pointerId = e.pointerId;
  bs.selection = [idx];
  sound.playPick(1);
  refreshWordBar();
});

ui.boardSlot.addEventListener("pointermove", (e) => {
  if (!round || !round.dragging || e.pointerId !== round.pointerId) return;
  if (scene !== "playing" || round.bs.pop) return;
  const idx = cellFromPointer(e);
  if (idx < 0) return;
  const sel = round.bs.selection;
  const lastIdx = sel[sel.length - 1];
  if (idx === lastIdx) return;
  const pos = sel.indexOf(idx);
  if (pos >= 0) {
    if (pos === sel.length - 2) {
      sel.pop();
      sound.playBack();
      refreshWordBar();
    }
    return;
  }
  if (sel.length >= 4) return;
  if (isAdjacent(lastIdx, idx)) {
    sel.push(idx);
    sound.playPick(sel.length);
    refreshWordBar();
  }
});

function endPointer(e) {
  if (!round || !round.dragging) return;
  if (e && e.pointerId !== undefined && e.pointerId !== round.pointerId) return;
  try {
    if (e && e.pointerId !== undefined) ui.boardSlot.releasePointerCapture(e.pointerId);
  } catch {
    /* ignore */
  }
  finishSelection();
}
ui.boardSlot.addEventListener("pointerup", endPointer);
ui.boardSlot.addEventListener("pointercancel", () => {
  if (round && round.dragging) {
    clearSelection();
  }
});
ui.boardSlot.addEventListener("lostpointercapture", () => {
  /* pointerup normally ends the drag; nothing else to do */
});
ui.boardSlot.addEventListener("contextmenu", (e) => e.preventDefault());

// ---------------------------------------------------------------------------
// Input — keyboard
// ---------------------------------------------------------------------------
function moveCursor(dc, dr) {
  if (!round) return;
  const cur = round.bs.cursor;
  const c = cur.idx % SIZE;
  const r = Math.floor(cur.idx / SIZE);
  cur.idx = clamp(r + dr, 0, SIZE - 1) * SIZE + clamp(c + dc, 0, SIZE - 1);
  cur.visible = true;
}

function toggleCursorTile() {
  if (!canInteract()) return;
  const bs = round.bs;
  const idx = bs.cursor.idx;
  bs.cursor.visible = true;
  const sel = bs.selection;
  if (!sel.length) {
    round.barMsg = null;
    sel.push(idx);
    sound.ensure();
    sound.playPick(1);
    refreshWordBar();
    return;
  }
  const lastIdx = sel[sel.length - 1];
  if (idx === lastIdx) return;
  const pos = sel.indexOf(idx);
  if (pos >= 0) {
    if (pos === sel.length - 2) {
      sel.pop();
      sound.playBack();
      refreshWordBar();
    }
    return;
  }
  if (sel.length < 4 && isAdjacent(lastIdx, idx)) {
    round.barMsg = null;
    sel.push(idx);
    sound.playPick(sel.length);
    refreshWordBar();
  }
}

function submitSelection() {
  if (!round || scene !== "playing" || round.bs.pop) return;
  const sel = round.bs.selection;
  if (sel.length < 2) return;
  const word = sel.map((i) => round.bs.tiles[i].ch).join("");
  if (DICT.has(word)) {
    submitWord(word, sel.slice());
  } else {
    round.barMsg = { text: "사전에 없는 낱말이에요", mode: "error", until: t + 1.0 };
    round.bs.selection = [];
    sound.playInvalid();
    refreshWordBar();
  }
}

function backspaceSelection() {
  if (!round || scene !== "playing" || round.bs.pop) return;
  const sel = round.bs.selection;
  if (!sel.length) return;
  sel.pop();
  sound.playBack();
  refreshWordBar();
}

// ---------------------------------------------------------------------------
// Modals
// ---------------------------------------------------------------------------
function fillWordbook() {
  const words = progress.words.slice().sort((a, b) => a.localeCompare(b, "ko"));
  ui.wordbookDesc.textContent = words.length ? `지금까지 ${words.length}개의 낱말을 찾았어요.` : "아직 찾은 낱말이 없어요. 첫 낱말을 찾아보세요!";
  if (!words.length) {
    ui.wordbookList.innerHTML = '<span class="empty-words">첫 판을 시작해 낱말을 모아 보세요!</span>';
    return;
  }
  ui.wordbookList.innerHTML = words.map((w) => `<span class="word-chip${w.length >= 4 ? " long" : ""}">${w}</span>`).join("");
}

function openWordbook() {
  if (scene !== "title") return;
  modal = "wordbook";
  fillWordbook();
  syncOverlays();
  focusLater(ui.wordbookCloseBtn, () => modal === "wordbook");
}

function openUpdates() {
  if (scene !== "title") return;
  modal = "updates";
  syncOverlays();
  focusLater(ui.updatesCloseBtn, () => modal === "updates");
}

function closeModal() {
  if (!modal) return;
  const was = modal;
  modal = null;
  syncOverlays();
  updateTitleProgress();
  if (scene === "title") {
    const target = was === "updates" ? ui.updatesBtn : ui.wordbookBtn;
    focusLater(target, () => scene === "title" && !modal);
  }
}

// ---------------------------------------------------------------------------
// Rendering — tiles & board
// ---------------------------------------------------------------------------
function drawTile(c, cx, cy, s, ch, ci, opts = {}) {
  const { scale = 1, alpha = 1, ring = null, rot = 0 } = opts;
  const col = TILE_COLORS[ci] || TILE_COLORS[0];
  const inset = s * 0.05;
  const w = s - inset * 2;
  const h = w - s * 0.02;
  const r = s * 0.2;
  c.save();
  c.translate(cx, cy);
  if (rot) c.rotate(rot);
  if (scale !== 1) c.scale(scale, scale);
  c.globalAlpha *= alpha;

  // drop shadow
  c.fillStyle = "rgba(10, 6, 28, 0.3)";
  rrect(c, -w / 2 + s * 0.015, -h / 2 + s * 0.06, w, h, r);
  c.fill();
  // lip
  c.fillStyle = col.d;
  rrect(c, -w / 2, -h / 2 + s * 0.052, w, h, r);
  c.fill();
  // face
  const g = c.createLinearGradient(0, -h / 2, 0, h / 2);
  g.addColorStop(0, col.light);
  g.addColorStop(0.45, col.c);
  g.addColorStop(1, col.c);
  c.fillStyle = g;
  rrect(c, -w / 2, -h / 2, w, h, r);
  c.fill();
  // top gloss
  c.fillStyle = "rgba(255, 255, 255, 0.3)";
  rrect(c, -w / 2 + w * 0.13, -h / 2 + h * 0.08, w * 0.74, h * 0.15, h * 0.075);
  c.fill();

  // syllable
  c.font = `900 ${Math.round(s * 0.44)}px "Pretendard", "Apple SD Gothic Neo", "Noto Sans KR", "Malgun Gothic", system-ui, sans-serif`;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillStyle = "rgba(255, 255, 255, 0.45)";
  c.fillText(ch, 0, -h * 0.04 + s * 0.012);
  c.fillStyle = "#2b2147";
  c.fillText(ch, 0, -h * 0.04);

  if (ring) {
    c.strokeStyle = ring;
    c.lineWidth = Math.max(2.8, s * 0.06);
    rrect(c, -w / 2 - s * 0.04, -h / 2 - s * 0.04, w + s * 0.08, h + s * 0.08, r + s * 0.025);
    c.stroke();
  }
  c.restore();
}

function drawBadge(c, x, y, r, label, fill = "#ffffff", textCol = "#2b2147") {
  c.save();
  c.fillStyle = fill;
  c.beginPath();
  c.arc(x, y, r, 0, Math.PI * 2);
  c.fill();
  c.fillStyle = textCol;
  c.font = `900 ${Math.round(r * 1.25)}px "Pretendard", "Apple SD Gothic Neo", "Noto Sans KR", sans-serif`;
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.fillText(String(label), x, y + r * 0.06);
  c.restore();
}

function easeOutCubic(k) {
  return 1 - Math.pow(1 - clamp(k, 0, 1), 3);
}
function easeInCubic(k) {
  const x = clamp(k, 0, 1);
  return x * x * x;
}

function drawBoard(bs, geom) {
  if (!geom) return;
  const { x, y, size } = geom;
  const rad = size * 0.065;
  const step = geom.tile + geom.gap;

  // tray shadow + body
  ctx.save();
  ctx.shadowColor = "rgba(40, 24, 70, 0.3)";
  ctx.shadowBlur = size * 0.055;
  ctx.shadowOffsetY = size * 0.026;
  const g = ctx.createLinearGradient(0, y, 0, y + size);
  g.addColorStop(0, "#3f3468");
  g.addColorStop(1, "#281f48");
  ctx.fillStyle = g;
  rrect(ctx, x, y, size, size, rad);
  ctx.fill();
  ctx.restore();

  // clipped interior
  ctx.save();
  rrect(ctx, x, y, size, size, rad);
  ctx.clip();

  // dot pattern
  ctx.fillStyle = "rgba(255, 255, 255, 0.055)";
  const dotStep = Math.max(16, size * 0.052);
  let dRow = 0;
  for (let py = y + dotStep * 0.5; py < y + size + dotStep; py += dotStep, dRow++) {
    for (let px = x + (dRow % 2 ? dotStep * 0.5 : 0) + dotStep * 0.3; px < x + size; px += dotStep) {
      ctx.beginPath();
      ctx.arc(px, py, Math.max(1.1, size * 0.0034), 0, Math.PI * 2);
      ctx.fill();
    }
  }
  // subtle top light
  const gloss = ctx.createLinearGradient(0, y, 0, y + size * 0.4);
  gloss.addColorStop(0, "rgba(255,255,255,0.06)");
  gloss.addColorStop(1, "rgba(255,255,255,0)");
  ctx.fillStyle = gloss;
  ctx.fillRect(x, y, size, size * 0.4);

  // --- tiles layer ---
  const popSet = new Map();
  let pop = null;
  if (bs.pop) {
    pop = bs.pop;
    const p = clamp(pop.t / POP_DUR, 0, 1);
    for (const idx of pop.cells) popSet.set(idx, p);
  }
  const sel = bs.selection || [];
  const selPos = new Map();
  sel.forEach((idx, i) => selPos.set(idx, i));

  const drawOne = (idx, extra = {}) => {
    const tile = bs.tiles[idx];
    if (!tile) return;
    const col = idx % SIZE;
    const row = Math.floor(idx / SIZE);
    const cx = x + geom.pad + col * step + geom.tile / 2 + (extra.dx || 0);
    let cy = y + geom.pad + row * step + geom.tile / 2;
    if (tile.drop > 0 && !extra.noDrop) {
      const prog = easeOutCubic(clamp(tile.fallT / FALL_DUR, 0, 1));
      cy -= tile.drop * step * (1 - prog);
    }
    const pulseScale = tile.pulse > 0 ? 1 + 0.09 * Math.sin(clamp(tile.pulse, 0, 1) * Math.PI) : 1;
    drawTile(ctx, cx, cy + (extra.dy || 0), geom.tile, tile.ch, tile.ci, {
      scale: (extra.scale || 1) * pulseScale,
      alpha: extra.alpha === undefined ? 1 : extra.alpha,
      ring: extra.ring || null,
      rot: extra.rot || 0,
    });
  };

  // base tiles (not selected, not popping)
  for (let idx = 0; idx < CELLS; idx++) {
    if (popSet.has(idx) || selPos.has(idx)) continue;
    drawOne(idx);
  }

  // hint path (under selection)
  const lift = geom.tile * 0.07;
  if (bs.hint && bs.hint.cells && bs.hint.cells.length) {
    const hc = bs.hint.cells;
    const pulse = 0.65 + 0.35 * Math.sin(t * 7);
    ctx.save();
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    ctx.strokeStyle = `rgba(255, 209, 102, ${0.5 * pulse})`;
    ctx.lineWidth = geom.tile * 0.14;
    ctx.beginPath();
    hc.forEach((idx, i) => {
      const c = cellCenter(geom, idx);
      if (i === 0) ctx.moveTo(c.x, c.y);
      else ctx.lineTo(c.x, c.y);
    });
    ctx.stroke();
    ctx.strokeStyle = `rgba(255, 236, 170, ${0.95 * pulse})`;
    ctx.lineWidth = geom.tile * 0.06;
    ctx.stroke();
    ctx.restore();
    for (const idx of hc) {
      const c = cellCenter(geom, idx);
      ctx.save();
      ctx.strokeStyle = `rgba(255, 209, 102, ${0.6 + 0.4 * pulse})`;
      ctx.lineWidth = Math.max(3, geom.tile * 0.065);
      const s = geom.tile;
      rrect(ctx, c.x - s / 2 + s * 0.02, c.y - s / 2 + s * 0.02, s * 0.96, s * 0.9, s * 0.2);
      ctx.stroke();
      ctx.restore();
    }
    hc.forEach((idx, i) => {
      const c = cellCenter(geom, idx);
      drawBadge(ctx, c.x + geom.tile * 0.31, c.y - geom.tile * 0.31, geom.tile * 0.115, i + 1, "#ffd166", "#3f2a00");
    });
  }

  // selection path
  if (sel.length) {
    if (sel.length >= 2) {
      ctx.save();
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.globalCompositeOperation = "lighter";
      ctx.strokeStyle = "rgba(255, 214, 130, 0.38)";
      ctx.lineWidth = geom.tile * 0.26;
      ctx.beginPath();
      sel.forEach((idx, i) => {
        const c = cellCenter(geom, idx);
        if (i === 0) ctx.moveTo(c.x, c.y - lift * 0.6);
        else ctx.lineTo(c.x, c.y - lift * 0.6);
      });
      ctx.stroke();
      ctx.restore();
      ctx.save();
      ctx.lineCap = "round";
      ctx.lineJoin = "round";
      ctx.strokeStyle = "rgba(255, 255, 255, 0.92)";
      ctx.lineWidth = geom.tile * 0.1;
      ctx.beginPath();
      sel.forEach((idx, i) => {
        const c = cellCenter(geom, idx);
        if (i === 0) ctx.moveTo(c.x, c.y - lift * 0.6);
        else ctx.lineTo(c.x, c.y - lift * 0.6);
      });
      ctx.stroke();
      ctx.restore();
    }
    // selected tiles raised on top
    for (const idx of sel) {
      drawOne(idx, { scale: 1.055, dy: -lift, ring: "rgba(255,255,255,0.95)", noDrop: true });
    }
    sel.forEach((idx, i) => {
      const c = cellCenter(geom, idx);
      drawBadge(ctx, c.x + geom.tile * 0.32, c.y - geom.tile * 0.32 - lift, geom.tile * 0.12, i + 1, "#ffffff", "#2b2147");
    });
  }

  // popping tiles on top
  if (pop) {
    for (const idx of pop.cells) {
      const p = popSet.get(idx);
      const grow = p < 0.3 ? 1 + 0.14 * (p / 0.3) : 1.14 * (1 - easeInCubic((p - 0.3) / 0.7));
      const alpha = p < 0.55 ? 1 : Math.max(0, 1 - (p - 0.55) / 0.45);
      drawOne(idx, {
        scale: Math.max(0.01, grow),
        alpha,
        rot: p > 0.3 ? (p - 0.3) * 0.5 * (idx % 2 ? 1 : -1) : 0,
        ring: "rgba(255,255,255,0.9)",
        noDrop: true,
      });
    }
  }

  // keyboard cursor
  if (bs.cursor && bs.cursor.visible && canInteract()) {
    const c = cellCenter(geom, bs.cursor.idx);
    const s = geom.tile;
    ctx.save();
    ctx.strokeStyle = "#9edcff";
    ctx.lineWidth = Math.max(2.6, s * 0.055);
    ctx.setLineDash([s * 0.16, s * 0.11]);
    ctx.lineDashOffset = -t * 26;
    rrect(ctx, c.x - s / 2 + s * 0.02, c.y - s / 2 + s * 0.02, s * 0.96, s * 0.9, s * 0.2);
    ctx.stroke();
    ctx.restore();
  }

  ctx.restore();

  // inner outline
  ctx.strokeStyle = "rgba(255, 255, 255, 0.1)";
  ctx.lineWidth = Math.max(1.4, size * 0.005);
  rrect(ctx, x + 1.5, y + 1.5, size - 3, size - 3, Math.max(2, rad - 1.5));
  ctx.stroke();
}

function drawFx(geom) {
  if (!geom) return;
  const { x, y, size } = geom;
  // particles
  for (const p of fx.particles) {
    const a = clamp(p.life / p.maxLife, 0, 1);
    ctx.save();
    ctx.globalAlpha = Math.min(1, a * 1.4);
    ctx.fillStyle = p.color;
    ctx.beginPath();
    ctx.arc(x + p.x * size, y + p.y * size, Math.max(0.6, p.r * size * (0.6 + 0.4 * a)), 0, Math.PI * 2);
    ctx.fill();
    ctx.restore();
  }
  // floating texts
  ctx.save();
  ctx.textAlign = "center";
  ctx.textBaseline = "middle";
  ctx.lineJoin = "round";
  for (const f of fx.floats) {
    const k = clamp(f.life / f.maxLife, 0, 1);
    const age = 1 - k;
    const nx = clamp(f.x, 0.17, 0.83);
    const ny = clamp(f.y - age * 0.03, 0.11, 0.9);
    const px = x + nx * size;
    const py = y + ny * size;
    const fs = Math.max(11, f.fontFrac * size);
    ctx.globalAlpha = Math.min(1, k * 1.7);
    ctx.font = `900 ${Math.round(fs)}px "Pretendard", "Apple SD Gothic Neo", "Noto Sans KR", system-ui, sans-serif`;
    ctx.lineWidth = Math.max(2.6, fs * 0.17);
    ctx.strokeStyle = "rgba(36, 28, 64, 0.88)";
    ctx.strokeText(f.text, px, py);
    ctx.fillStyle = f.color;
    ctx.fillText(f.text, px, py);
  }
  ctx.restore();
}

function render() {
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  ensureBackdrop();
  ctx.drawImage(backdropCanvas, 0, 0, W, H);

  if (scene === "title") {
    if (attract) {
      drawBoard(attract.bs, attractGeom);
      drawFx(attractGeom);
    }
    return;
  }
  if (round) {
    drawBoard(round.bs, gameGeom);
    drawFx(gameGeom);
  }
}

// ---------------------------------------------------------------------------
// Main loop
// ---------------------------------------------------------------------------
function frame(now) {
  const dt = Math.min(Math.max((now - last) / 1000, 0), 0.05);
  last = now;

  if (scene !== "paused") t += dt;
  if (scene === "playing") updateRound(dt);
  else if (scene === "title") updateAttract(dt);

  if (scene !== "paused") updateFx(dt);

  render();
  requestAnimationFrame(frame);
}

// ---------------------------------------------------------------------------
// Events — keyboard & buttons
// ---------------------------------------------------------------------------
const MOVE_KEYS = {
  ArrowUp: [0, -1], KeyW: [0, -1],
  ArrowDown: [0, 1], KeyS: [0, 1],
  ArrowLeft: [-1, 0], KeyA: [-1, 0],
  ArrowRight: [1, 0], KeyD: [1, 0],
};

window.addEventListener("keydown", (e) => {
  const c = e.code;

  if (modal) {
    if (c === "Escape" && !e.repeat) {
      e.preventDefault();
      closeModal();
    }
    return;
  }

  if (c === "KeyM" && !e.repeat) {
    toggleMute();
    return;
  }

  const confirm = c === "Space" || c === "Enter" || c === "NumpadEnter";

  if (scene === "title") {
    if (confirm) {
      if (isSecondaryFocused(ui.startBtn)) return;
      e.preventDefault();
      if (!e.repeat) startRound();
    }
    return;
  }

  if (scene === "playing") {
    if (!round) return;
    if (MOVE_KEYS[c]) {
      e.preventDefault();
      if (!e.repeat) sound.ensure();
      moveCursor(MOVE_KEYS[c][0], MOVE_KEYS[c][1]);
      return;
    }
    if (c === "Space") {
      e.preventDefault();
      if (!e.repeat) {
        sound.ensure();
        toggleCursorTile();
      }
      return;
    }
    if (c === "Enter" || c === "NumpadEnter") {
      e.preventDefault();
      if (!e.repeat) submitSelection();
      return;
    }
    if (c === "Backspace") {
      e.preventDefault();
      if (!e.repeat) backspaceSelection();
      return;
    }
    if (c === "Escape") {
      if (!e.repeat) {
        e.preventDefault();
        if (round.bs.selection.length) clearSelection();
        else pauseGame();
      }
      return;
    }
    if (c === "KeyP" && !e.repeat) {
      e.preventDefault();
      pauseGame();
      return;
    }
    if (c === "KeyH" && !e.repeat) {
      e.preventDefault();
      useHint();
      return;
    }
    return;
  }

  if (scene === "paused") {
    if ((c === "Escape" || c === "KeyP") && !e.repeat) {
      e.preventDefault();
      resumeGame();
      return;
    }
    if (confirm && (!document.activeElement || document.activeElement === document.body)) {
      e.preventDefault();
      if (!e.repeat) resumeGame();
    }
    return;
  }

  if (scene === "results") {
    if (confirm) {
      if (isSecondaryFocused(ui.againBtn)) return;
      e.preventDefault();
      if (!e.repeat && performance.now() - resultAt > 350) startRound();
    }
  }
});

ui.startBtn.addEventListener("click", () => startRound());
ui.wordbookBtn.addEventListener("click", () => openWordbook());
ui.updatesBtn.addEventListener("click", () => openUpdates());
ui.wordbookCloseBtn.addEventListener("click", () => closeModal());
ui.updatesCloseBtn.addEventListener("click", () => closeModal());
ui.wordbookScreen.addEventListener("pointerdown", (e) => {
  if (e.target === ui.wordbookScreen) closeModal();
});
ui.updatesScreen.addEventListener("pointerdown", (e) => {
  if (e.target === ui.updatesScreen) closeModal();
});
ui.resumeBtn.addEventListener("click", () => resumeGame());
ui.restartPauseBtn.addEventListener("click", () => startRound());
ui.quitPauseBtn.addEventListener("click", () => goHome());
ui.againBtn.addEventListener("click", () => startRound());
ui.homeBtn.addEventListener("click", () => goHome());
ui.hintBtn.addEventListener("click", () => useHint());
ui.shuffleBtn.addEventListener("click", () => useShuffle());
ui.pauseBtn.addEventListener("click", () => pauseGame());
ui.muteBtn.addEventListener("click", () => toggleMute());

window.addEventListener("resize", resize);
if (window.visualViewport) window.visualViewport.addEventListener("resize", resize);
document.addEventListener("visibilitychange", () => {
  if (document.hidden && scene === "playing") pauseGame();
});

// ---------------------------------------------------------------------------
// Test hooks & boot
// ---------------------------------------------------------------------------
window.__OHMYGAME_PLAYTEST__ = () => {
  const r = round;
  return {
    scene,
    modal,
    score: r ? r.score : 0,
    best: progress.best,
    bestStars: progress.bestStars,
    wordsFound: r ? r.words.length : 0,
    wordsList: r ? r.words.map((w) => w.word) : [],
    timeLeft: r ? Math.round(r.timeLeft * 10) / 10 : 0,
    combo: r ? r.combo : 0,
    comboTimer: r ? Math.round(r.comboTimer * 10) / 10 : 0,
    maxCombo: r ? r.maxCombo : 0,
    theme: r ? r.bs.theme : null,
    hintLeft: r ? r.hintLeft : 0,
    shuffleLeft: r ? r.shuffleLeft : 0,
    board: r ? r.bs.tiles.map((x) => x.ch).join("") : "",
    selection: r ? { word: r.bs.selection.map((i) => r.bs.tiles[i].ch).join(""), cells: r.bs.selection.slice() } : { word: "", cells: [] },
    pop: r && r.bs.pop ? { word: r.bs.pop.word, t: Math.round(r.bs.pop.t * 100) / 100 } : null,
    lock: r ? Math.round(r.lock * 100) / 100 : 0,
    cursor: r ? { ...r.bs.cursor } : null,
    wordbookCount: progress.words.length,
    rounds: progress.rounds,
    width: W,
    height: H,
  };
};

if (new URLSearchParams(location.search).has("debug")) {
  window.__WORD_DEBUG__ = {
    start: () => startRound(),
    home: () => goHome(),
    end: () => endRound(),
    setTime: (sec) => {
      if (!round) return;
      round.timeLeft = clamp(Number(sec) || 0, 0, ROUND_TIME);
      round.lastTickSec = Math.ceil(round.timeLeft);
      updateHud(true);
    },
    setLock: (v) => {
      if (round) round.lock = Math.max(0, Number(v) || 0);
    },
    board: () => {
      if (!round) return null;
      return {
        theme: round.bs.theme,
        letters: round.bs.tiles.map((x) => x.ch).join(""),
        words: (round.bs.boardWords || []).map((w) => ({ word: w.word, cells: w.cells.slice(), theme: w.theme })),
      };
    },
    solve: (mode = "best") => {
      if (!round || scene !== "playing" || round.bs.pop || round.lock > 0 || round.timeLeft <= 0) return null;
      const words = round.bs.boardWords && round.bs.boardWords.length ? round.bs.boardWords : ensurePlayable(round.bs);
      if (!words.length) return null;
      const list = words.slice();
      const rank = (w) => (w.theme === round.bs.theme ? 100 : 0) + w.cells.length * 10 + (w.cells.length === 4 ? 5 : 0);
      if (mode === "short") list.sort((a, b) => a.cells.length - b.cells.length || rank(b) - rank(a));
      else if (mode === "long") list.sort((a, b) => b.cells.length - a.cells.length || rank(b) - rank(a));
      else list.sort((a, b) => rank(b) - rank(a));
      const pick = list[0];
      const info = submitWord(pick.word, pick.cells.slice());
      return info ? { word: pick.word, pts: info.pts, theme: info.isTheme, combo: round.combo } : null;
    },
    validCells: (word) => {
      if (!round) return null;
      const w = (round.bs.boardWords || []).find((x) => x.word === word);
      return w ? w.cells.slice() : null;
    },
    submitCells: (cells) => {
      if (!round || scene !== "playing") return false;
      if (!Array.isArray(cells) || !cells.length) return false;
      const word = cells.map((i) => round.bs.tiles[i].ch).join("");
      if (!DICT.has(word)) return false;
      round.bs.selection = cells.slice();
      refreshWordBar();
      submitWord(word, cells.slice());
      return true;
    },
    clearSelection: () => clearSelection(),
    hintInfo: () => {
      if (!round || !round.bs.hint) return null;
      const cells = round.bs.hint.cells.slice();
      return { cells, word: cells.map((i) => round.bs.tiles[i].ch).join(""), valid: DICT.has(cells.map((i) => round.bs.tiles[i].ch).join("")), t: Math.round(round.bs.hint.t * 100) / 100 };
    },
    hint: () => useHint(),
    shuffle: () => useShuffle(),
    audio: () => sound.debugState(),
    resetProgress: () => {
      progress.best = 0;
      progress.bestStars = 0;
      progress.rounds = 0;
      progress.words = [];
      saveProgress();
      updateTitleProgress();
      if (modal === "wordbook") fillWordbook();
    },
    starThresholds: () => STAR_THRESHOLDS.slice(),
    dictSize: () => DICT.size,
    isWord: (w) => DICT.has(w),
  };
}

syncMuteButton();
updateTitleProgress();
updateTools();
resize();
resetAttract();
syncOverlays();
last = performance.now();
requestAnimationFrame(frame);
