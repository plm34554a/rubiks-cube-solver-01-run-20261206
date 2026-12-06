// Rubik's cube solver: Kociemba two-phase algorithm, written from scratch.
// Node 22, erasable TypeScript (this file is plain JavaScript with no types).
// Reads /input/<id>/cube.txt (54-letter facelet string, Kociemba order U,R,F,D,L,B)
// and writes /output/<id>/solution.txt for every instance in one run.
// Deterministic: all search budgets are node counts, never the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ constants
const FACES = 'URFDLB';
// 18 moves: face*3 + power (0 = 90 deg clockwise, 1 = 180, 2 = 270).
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
const MOVE_AXIS = [0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 0, 1, 1, 1, 2, 2, 2]; // U/D=0, R/L=1, F/B=2
const MOVE_FACE = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
// Phase-2 moves (subset of the 18): U U2 U' D D2 D' R2 L2 F2 B2.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_AXIS = [0, 0, 0, 0, 0, 0, 1, 1, 2, 2];

// Base quarter-turns U,R,F,D,L,B as cubie permutations / orientation deltas.
// Corners: URF UFL ULB UBR DFR DLF DBL DRB. Edges: UR UF UL UB DR DF DL DB FR FL BL BR.
const CP = [[3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7], [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6]];
const CO = [[0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1]];
const EP = [[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7]];
const EO = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]];
// Facelet positions (0-based into the 54-char string) of each cubie.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const FACE_OF_POS = (() => { const a = new Array(54); for (let f = 0; f < 6; f++) for (let i = 0; i < 9; i++) a[f * 9 + i] = FACES[f]; return a; })();

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const CNK = (() => { const t = []; for (let n = 0; n <= 12; n++) { t[n] = []; for (let k = 0; k <= 12; k++) t[n][k] = (k < 0 || k > n) ? 0 : FACT[n] / (FACT[k] * FACT[n - k]); } return t; })();

// ------------------------------------------------------------------ cubie state
// A cube is {cp, co, ep, eo}: plain arrays, cp/co length 8, ep/eo length 12.
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) { return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() }; }
// Apply one of the 18 moves to a cube, in place. new[to] = old[move[to]] (+ orientation delta).
function applyMove(c, m) {
  const f = MOVE_FACE[m], p = m % 3;
  for (let k = 0; k <= p; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = c.cp[CP[f][i]]; nco[i] = (c.co[CP[f][i]] + CO[f][i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = c.ep[EP[f][i]]; neo[i] = c.eo[EP[f][i]] ^ EO[f][i]; }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
}
function inverseCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string -> cubie state. Returns null on an invalid string.
function cubeFromFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  const c = solvedCube();
  // Corners: find the cubie whose three colours match the position's colours.
  for (let i = 0; i < 8; i++) {
    const cols = [s[CORNER_FACELET[i][0]], s[CORNER_FACELET[i][1]], s[CORNER_FACELET[i][2]]];
    let found = -1;
    for (let j = 0; j < 8; j++) {
      const want = [FACE_OF_POS[CORNER_FACELET[j][0]], FACE_OF_POS[CORNER_FACELET[j][1]], FACE_OF_POS[CORNER_FACELET[j][2]]];
      if (cols[0] === want[0] && cols[1] === want[1] && cols[2] === want[2]) { found = j; c.co[i] = 0; break; }
      if (cols[0] === want[1] && cols[1] === want[2] && cols[2] === want[0]) { found = j; c.co[i] = 2; break; }
      if (cols[0] === want[2] && cols[1] === want[0] && cols[2] === want[1]) { found = j; c.co[i] = 1; break; }
    }
    if (found < 0) return null;
    c.cp[i] = found;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let found = -1;
    for (let j = 0; j < 12; j++) {
      if (a === FACE_OF_POS[EDGE_FACELET[j][0]] && b === FACE_OF_POS[EDGE_FACELET[j][1]]) { found = j; c.eo[i] = 0; break; }
      if (a === FACE_OF_POS[EDGE_FACELET[j][1]] && b === FACE_OF_POS[EDGE_FACELET[j][0]]) { found = j; c.eo[i] = 1; break; }
    }
    if (found < 0) return null;
    c.ep[i] = found;
  }
  return c;
}
// Cubie state -> facelet string.
function faceletsOf(c) {
  // Centres never move: start from the solved string, then fill the cubies.
  const f = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB'.split('');
  for (let i = 0; i < 8; i++) for (let j = 0; j < 3; j++)
    f[CORNER_FACELET[i][(j + c.co[i]) % 3]] = FACE_OF_POS[CORNER_FACELET[c.cp[i]][j]];
  for (let i = 0; i < 12; i++) for (let j = 0; j < 2; j++)
    f[EDGE_FACELET[i][j]] = FACE_OF_POS[EDGE_FACELET[c.ep[i]][(j + c.eo[i]) % 2]];
  return f.join('');
}

// ------------------------------------------------------------------ coordinates
// twist: co[0..6] base 3. flip: eo[0..10] base 2.
// slice: combination rank of the positions of the 4 slice edges (cubies 8..11).
// cp / epUD: factorial (Lehmer) index of the corner / U-D edge permutation.
// slicePerm: factorial index of the order of the 4 slice edges in the middle layer.
function twistOf(co) { let v = 0; for (let i = 6; i >= 0; i--) v = v * 3 + co[i]; return v; }
function flipOf(eo) { let v = 0; for (let i = 10; i >= 0; i--) v = (v << 1) | eo[i]; return v; }
function sliceOf(ep) {
  let rank = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { rank += CNK[i][k + 1]; k++; }
  return rank;
}
function permIndex(p) {
  const n = p.length; let idx = 0;
  for (let i = 0; i < n - 1; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; idx += c * FACT[n - 1 - i]; }
  return idx;
}
function indexToPerm(idx, n) {
  const pool = []; for (let i = 0; i < n; i++) pool.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const d = (idx / f) | 0; idx %= f; p[i] = pool.splice(d, 1)[0]; }
  return p;
}
function twistToCo(t) { const co = new Array(8).fill(0); let s = 0; for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; s += co[i]; } co[7] = (3 - (s % 3)) % 3; return co; }
function flipToEo(t) { const eo = new Array(12).fill(0); let s = 0; for (let i = 0; i < 11; i++) { eo[i] = t & 1; t >>= 1; s += eo[i]; } eo[11] = s % 2; return eo; }
function sliceToEp(s) {
  // Decode combination rank -> positions of slice edges, then ep with slice
  // cubies 8..11 in position order and U/D cubies 0..7 in position order.
  const pos = []; let rem = s;
  for (let k = 4; k >= 1; k--) { let p = k - 1; while (CNK[p + 1][k] <= rem) p++; pos.push(p); rem -= CNK[p][k]; }
  pos.reverse();
  const ep = new Array(12); let si = 0, ui = 0;
  for (let i = 0; i < 12; i++) ep[i] = (si < 4 && pos[si] === i) ? (8 + si++) : (ui++);
  return ep;
}
// epUD index of a full edge permutation (phase-2 state: U/D cubies in slots 0..7).
function epUDOf(ep) { return permIndex(ep.slice(0, 8)); }
function slicePermOf(ep) { return permIndex(ep.slice(8, 12).map((x) => x - 8)); }

// Solved slice coordinate: the 4 slice edges sit at positions 8..11.
const SLICE_SOLVED = 494;
// All tables are built once at startup by decoding a coordinate, applying a
// move to the cubie arrays, and re-encoding. twist/flip/slice/cp use all 18
// moves; epUD/slicePerm only the 10 phase-2 moves (they preserve the U/D vs
// middle-layer edge partition).
// In-place move application on flat arrays, with module-level scratch space
// (no allocation per move: table generation applies ~1.5M moves).
const _tcp = new Array(8), _tco = new Array(8), _tep = new Array(12), _teo = new Array(12);
function applyMoveFlat(cp, co, ep, eo, m) {
  const f = MOVE_FACE[m], p = m % 3;
  for (let k = 0; k <= p; k++) {
    for (let i = 0; i < 8; i++) { _tcp[i] = cp[CP[f][i]]; _tco[i] = (co[CP[f][i]] + CO[f][i]) % 3; }
    for (let i = 0; i < 12; i++) { _tep[i] = ep[EP[f][i]]; _teo[i] = eo[EP[f][i]] ^ EO[f][i]; }
    for (let i = 0; i < 8; i++) { cp[i] = _tcp[i]; co[i] = _tco[i]; }
    for (let i = 0; i < 12; i++) { ep[i] = _tep[i]; eo[i] = _teo[i]; }
  }
}
let TWIST_MV, FLIP_MV, SLICE_MV, CP_MV, EPUD_MV, SPERM_MV;
function buildMoveTables() {
  TWIST_MV = new Int32Array(2187 * 18);
  FLIP_MV = new Int32Array(2048 * 18);
  SLICE_MV = new Int32Array(495 * 18);
  CP_MV = new Int32Array(40320 * 18);
  EPUD_MV = new Int32Array(40320 * 10);
  SPERM_MV = new Int32Array(24 * 10);
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let t = 0; t < 2187; t++) {
    const base = twistToCo(t);
    for (let m = 0; m < 18; m++) { for (let i = 0; i < 8; i++) co[i] = base[i]; applyMoveFlat(cp, co, ep, eo, m); TWIST_MV[t * 18 + m] = twistOf(co); }
  }
  for (let t = 0; t < 2048; t++) {
    const base = flipToEo(t);
    for (let m = 0; m < 18; m++) { for (let i = 0; i < 12; i++) eo[i] = base[i]; applyMoveFlat(cp, co, ep, eo, m); FLIP_MV[t * 18 + m] = flipOf(eo); }
  }
  for (let t = 0; t < 495; t++) {
    const base = sliceToEp(t);
    for (let m = 0; m < 18; m++) { for (let i = 0; i < 12; i++) ep[i] = base[i]; applyMoveFlat(cp, co, ep, eo, m); SLICE_MV[t * 18 + m] = sliceOf(ep); }
  }
  for (let t = 0; t < 40320; t++) {
    const base = indexToPerm(t, 8);
    for (let m = 0; m < 18; m++) { for (let i = 0; i < 8; i++) cp[i] = base[i]; applyMoveFlat(cp, co, ep, eo, m); CP_MV[t * 18 + m] = permIndex(cp); }
  }
  for (let t = 0; t < 40320; t++) {
    const base = indexToPerm(t, 8);
    for (let k = 0; k < 10; k++) {
      for (let i = 0; i < 8; i++) ep[i] = base[i];
      for (let i = 0; i < 4; i++) ep[8 + i] = 8 + i;
      applyMoveFlat(cp, co, ep, eo, P2_MOVES[k]); EPUD_MV[t * 10 + k] = epUDOf(ep);
    }
  }
  for (let t = 0; t < 24; t++) {
    const base = indexToPerm(t, 4);
    for (let k = 0; k < 10; k++) {
      for (let i = 0; i < 8; i++) ep[i] = i;
      for (let i = 0; i < 4; i++) ep[8 + i] = 8 + base[i];
      applyMoveFlat(cp, co, ep, eo, P2_MOVES[k]); SPERM_MV[t * 10 + k] = slicePermOf(ep);
    }
  }
}

// ------------------------------------------------------------------ pruning tables
// BFS over coordinate pairs. Phase 1: slice+twist, slice+flip, twist+flip.
// Phase 2: slicePerm+cornerPerm, slicePerm+edgePerm (phase-2 moves only).
let PR_SLICE_TWIST, PR_SLICE_FLIP, PR_TWIST_FLIP, PR_SLICE_CP, PR_SLICE_EP;
function bfsPrune(size, moves, next, start = 0) {
  const pr = new Int8Array(size).fill(-1);
  pr[start] = 0;
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  q[qt++] = start;
  while (qh < qt) {
    const s = q[qh++], d = pr[s];
    for (let k = 0; k < moves; k++) {
      const ns = next(s, k);
      if (pr[ns] < 0) { pr[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return pr;
}
function buildPruneTables() {
  PR_SLICE_TWIST = bfsPrune(495 * 2187, 18, (s, m) => SLICE_MV[((s / 2187) | 0) * 18 + m] * 2187 + TWIST_MV[(s % 2187) * 18 + m], SLICE_SOLVED * 2187);
  PR_SLICE_FLIP = bfsPrune(495 * 2048, 18, (s, m) => SLICE_MV[((s / 2048) | 0) * 18 + m] * 2048 + FLIP_MV[(s % 2048) * 18 + m], SLICE_SOLVED * 2048);
  PR_TWIST_FLIP = bfsPrune(2187 * 2048, 18, (s, m) => TWIST_MV[((s / 2048) | 0) * 18 + m] * 2048 + FLIP_MV[(s % 2048) * 18 + m]);
  PR_SLICE_CP = bfsPrune(24 * 40320, 10, (s, m) => SPERM_MV[((s / 40320) | 0) * 10 + m] * 40320 + CP_MV[(s % 40320) * 18 + P2_MOVES[m]]);
  PR_SLICE_EP = bfsPrune(24 * 40320, 10, (s, m) => SPERM_MV[((s / 40320) | 0) * 10 + m] * 40320 + EPUD_MV[(s % 40320) * 10 + m]);
}

// ------------------------------------------------------------------ search
// IDA* two-phase search. All budgets are node counts (deterministic).
const INV_MOVE = (() => { const a = new Array(18); for (let m = 0; m < 18; m++) { const p = m % 3; a[m] = m - p + (p === 1 ? 1 : 2 - p); } return a; })();

// Per-solve mutable state, reused across calls (no allocation in the hot loop).
const S = {
  twist: 0, flip: 0, slice: 0, cp: 0, ep: new Array(12),
  nodes: 0, budget: 0, bestLen: 99, bestMoves: null,
  path1: new Array(12), path2: new Array(18),
  attempts: 0, attemptCap: 300, p2Allow: 60000, p2CapAbs: 0, abortLevel: false,
  p2cp: 0, p2ep: 0, p2sp: 0,
};
function prune1(tw, fl, sl) {
  const a = PR_SLICE_TWIST[sl * 2187 + tw];
  const b = PR_SLICE_FLIP[sl * 2048 + fl];
  const c = PR_TWIST_FLIP[tw * 2048 + fl];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function prune2(sp, cp, ep) {
  const a = PR_SLICE_CP[sp * 40320 + cp];
  const b = PR_SLICE_EP[sp * 40320 + ep];
  return a > b ? a : b;
}
// Apply a move to the ep array in place (phase-1 tracking).
function applyEp(ep, m) {
  const f = MOVE_FACE[m], p = m % 3;
  for (let k = 0; k <= p; k++) {
    for (let i = 0; i < 12; i++) _tep[i] = ep[EP[f][i]];
    for (let i = 0; i < 12; i++) ep[i] = _tep[i];
  }
}
// Phase-2 IDA* from the current phase-1 end state. d2 counts down from limit.
function dfs2(depth, maxD2, lastAxis) {
  S.nodes++;
  if (S.nodes > S.p2CapAbs) return 2; // per-attempt cap: give up this start
  if (S.nodes > S.budget) return 2;
  const h = prune2(S.p2sp, S.p2cp, S.p2ep);
  if (depth + h > maxD2) return 0;
  if (depth === maxD2) return (S.p2cp === 0 && S.p2ep === 0 && S.p2sp === 0) ? 1 : 0;
  for (let k = 0; k < 10; k++) {
    if (P2_AXIS[k] === lastAxis) continue;
    const oc = S.p2cp, oe = S.p2ep, os = S.p2sp;
    S.p2cp = CP_MV[S.p2cp * 18 + P2_MOVES[k]];
    S.p2ep = EPUD_MV[S.p2ep * 10 + k];
    S.p2sp = SPERM_MV[S.p2sp * 10 + k];
    S.path2[depth] = P2_MOVES[k];
    const r = dfs2(depth + 1, maxD2, P2_AXIS[k]);
    if (r !== 0) return r;
    S.p2cp = oc; S.p2ep = oe; S.p2sp = os;
  }
  return 0;
}
// Try phase 2 from a phase-1 solution of depth d1. Updates S.bestMoves.
function tryPhase2(d1) {
  S.attempts++;
  S.p2cp = S.cp; S.p2ep = epUDOf(S.ep); S.p2sp = slicePermOf(S.ep);
  const lb2 = prune2(S.p2sp, S.p2cp, S.p2ep);
  const limit = Math.min(18, S.bestLen - 1 - d1);
  if (limit < lb2) return;
  S.p2CapAbs = Math.min(S.budget, S.nodes + S.p2Allow);
  for (let d2 = lb2; d2 <= limit; d2++) {
    if (S.nodes > S.budget || S.nodes > S.p2CapAbs) return;
    const r = dfs2(0, d2, -1);
    if (r === 1) {
      const moves = S.path1.slice(0, d1).concat(S.path2.slice(0, d2));
      S.bestLen = d1 + d2; S.bestMoves = moves;
      return;
    }
    if (r === 2) return; // cap hit: abandon this start
  }
}
// Phase-1 IDA* depth-first search.
function dfs1(depth, maxD1, lastAxis) {
  if (S.abortLevel) return;
  S.nodes++;
  if (S.nodes > S.budget) { S.abortLevel = true; return; }
  const h = prune1(S.twist, S.flip, S.slice);
  if (depth + h > maxD1) return;
  if (depth === maxD1) {
    if (S.twist === 0 && S.flip === 0 && S.slice === SLICE_SOLVED) {
      tryPhase2(depth);
      if (S.attempts >= S.attemptCap) S.abortLevel = true;
    }
    return;
  }
  for (let m = 0; m < 18; m++) {
    if (MOVE_AXIS[m] === lastAxis) continue;
    const ot = S.twist, of = S.flip, os = S.slice, oc = S.cp;
    S.twist = TWIST_MV[S.twist * 18 + m];
    S.flip = FLIP_MV[S.flip * 18 + m];
    S.slice = SLICE_MV[S.slice * 18 + m];
    S.cp = CP_MV[S.cp * 18 + m];
    applyEp(S.ep, m);
    S.path1[depth] = m;
    dfs1(depth + 1, maxD1, MOVE_AXIS[m]);
    S.twist = ot; S.flip = of; S.slice = os; S.cp = oc;
    applyEp(S.ep, INV_MOVE[m]);
    if (S.abortLevel) return;
  }
}
// Solve one cube within a node budget. Returns {moves, nodes} (moves null only
// if the budget ran out before any full solution was found).
function solveCube(cube, budget, attemptCap, p2Cap) {
  S.twist = twistOf(cube.co); S.flip = flipOf(cube.eo); S.slice = sliceOf(cube.ep);
  S.cp = permIndex(cube.cp);
  for (let i = 0; i < 12; i++) S.ep[i] = cube.ep[i];
  S.nodes = 0; S.budget = budget; S.bestLen = 99; S.bestMoves = null;
  S.attempts = 0; S.attemptCap = attemptCap; S.p2Allow = p2Cap;
  const lb1 = prune1(S.twist, S.flip, S.slice);
  for (let d1 = lb1; d1 <= 12; d1++) {
    if (S.nodes >= S.budget) break;
    S.attempts = 0; S.abortLevel = false;
    dfs1(0, d1, -1);
    if (S.bestLen <= d1) break; // a longer phase 1 cannot beat this total
    if (S.nodes >= S.budget) break;
  }
  return { moves: S.bestMoves, nodes: S.nodes };
}
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) out[i] = INV_MOVE[moves[moves.length - 1 - i]];
  return out;
}

// ------------------------------------------------------------------ driver
// Node budgets (deterministic; no clock is ever read).
const FWD_BUDGET = 3500000;
const INV_BUDGET = 2000000;
const ATTEMPT_CAP = 3000;
const P2_ALLOW = 300000;
const GLOBAL_BUDGET = 60000000;

function solveOne(cube, totalNodes) {
  let best = null;
  const fwd = solveCube(cube, Math.min(FWD_BUDGET, Math.max(0, GLOBAL_BUDGET - totalNodes)), ATTEMPT_CAP, P2_ALLOW);
  totalNodes += fwd.nodes;
  if (fwd.moves) best = fwd.moves;
  const inv = solveCube(inverseCube(cube), Math.min(INV_BUDGET, Math.max(0, GLOBAL_BUDGET - totalNodes)), ATTEMPT_CAP, P2_ALLOW);
  totalNodes += inv.nodes;
  if (inv.moves) { const m = invertMoves(inv.moves); if (!best || m.length < best.length) best = m; }
  if (!best) {
    // Last resort: a plain forward search with a large budget and wide caps.
    const fb = solveCube(cube, 2000000, 100000, 1000000);
    totalNodes += fb.nodes;
    if (fb.moves) best = fb.moves;
  }
  return { best, totalNodes };
}

function main() {
  buildMoveTables();
  buildPruneTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  let totalNodes = 0;
  const ids = readdirSync(I).sort();
  const done = [];
  for (const id of ids) {
    const cube = cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (!cube) throw new Error(`${id}/cube.txt names no cube`);
    const { best, totalNodes: tn } = solveOne(cube, totalNodes);
    totalNodes = tn;
    if (!best) throw new Error(`no solution found for ${id}`);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), best.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
    done.push({ id, cube, moves: best });
  }
  // Second pass on the worst cube with whatever global budget is left.
  let worst = done[0];
  for (const d of done) if (d.moves.length > worst.moves.length) worst = d;
  const left = GLOBAL_BUDGET - totalNodes;
  if (left > 200000) {
    const budget = Math.min(left, 3000000);
    let best = worst.moves;
    const fwd = solveCube(worst.cube, budget, 1000, 200000);
    if (fwd.moves && fwd.moves.length < best.length) best = fwd.moves;
    const inv = solveCube(inverseCube(worst.cube), Math.floor(budget / 2), 1000, 200000);
    if (inv.moves) { const m = invertMoves(inv.moves); if (m.length < best.length) best = m; }
    if (best !== worst.moves) {
      writeFileSync(join(O, worst.id, 'solution.txt'), best.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
      worst.moves = best;
    }
  }
}

// ------------------------------------------------------------------ self-test
// Run with `node main.ts selftest`. Checks the model, the tables and one solve.
function selfTest() {
  buildMoveTables();
  buildPruneTables();
  const assert = (ok, msg) => { if (!ok) throw new Error('self-test failed: ' + msg); };
  // Moves: four quarter turns of any face return to solved.
  for (let f = 0; f < 6; f++) {
    const c = solvedCube();
    for (let k = 0; k < 4; k++) applyMove(c, f * 3);
    assert(isSolved(c), 'move x4 not identity, face ' + f);
  }
  // A sequence followed by its inverse solves.
  const c = solvedCube();
  const seq = [0, 4, 7, 11, 15, 2, 5, 9];
  for (const m of seq) applyMove(c, m);
  assert(!isSolved(c), 'sequence should scramble');
  for (let i = seq.length - 1; i >= 0; i--) applyMove(c, INV_MOVE[seq[i]]);
  assert(isSolved(c), 'sequence + inverse should solve');
  // Facelet round-trip on every practice cube.
  const K = '/home/hatch/workspace/makefun/rubiks-cube-solver-01-run-20261206-kit/rubiks-cube-solver-01-run-20261206-kit/practice/input';
  for (let i = 1; i <= 10; i++) {
    const id = 'i' + String(i).padStart(3, '0');
    const s = readFileSync(join(K, id, 'cube.txt'), 'utf8').trim();
    const cube = cubeFromFacelets(s);
    assert(cube !== null, id + ' did not parse');
    assert(faceletsOf(cube) === s, id + ' round-trip mismatch');
  }
  // Coordinate tables are self-consistent: applying a move twice via tables
  // equals the coordinate of the twice-moved cube.
  const t = solvedCube();
  applyMove(t, 4); applyMove(t, 7);
  assert(TWIST_MV[TWIST_MV[0 * 18 + 4] * 18 + 7] === twistOf(t.co), 'twist table');
  assert(FLIP_MV[FLIP_MV[0 * 18 + 4] * 18 + 7] === flipOf(t.eo), 'flip table');
  // Solved slice coordinate is 494 (slice edges at positions 8..11), not 0.
  assert(SLICE_MV[SLICE_MV[494 * 18 + 4] * 18 + 7] === sliceOf(t.ep), 'slice table');
  assert(CP_MV[CP_MV[0 * 18 + 4] * 18 + 7] === permIndex(t.cp), 'cp table');
  // One real solve: practice i002, verify the moves solve the cube.
  const s2 = readFileSync(join(K, 'i002', 'cube.txt'), 'utf8').trim();
  const cube2 = cubeFromFacelets(s2);
  const r = solveCube(cube2, 900000, 300, 60000);
  assert(r.moves !== null, 'i002 no solution');
  const check = cloneCube(cube2);
  for (const m of r.moves) applyMove(check, m);
  assert(isSolved(check), 'i002 solution does not solve');
  console.log('self-test OK; i002 solved in ' + r.moves.length + ' moves, ' + r.nodes + ' nodes');
}

if (process.argv[1] && new URL(import.meta.url).pathname === process.argv[1]) {
  if (process.argv[2] === 'selftest') selfTest();
  else main();
}
