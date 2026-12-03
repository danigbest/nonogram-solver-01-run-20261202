// Nonogram solver — fresh implementation, written in this session.
// Approach: exact per-line solving with a forward/backward placement DP,
// constraint propagation to a fixpoint (seeded: only lines touched by a
// change are re-solved), full probing on the most constrained line, then
// deterministic depth-first search. Search branches on whole line
// placements: it picks a line with few consistent placements and tries
// each placement in order, falling back to single-cell branching when no
// line is tight enough. Work is budgeted by counting line solves, never
// by the clock, so two runs always produce identical bytes. No
// randomness, no Date, no network, stdlib only.

const fs = require("node:fs");
const path = require("node:path");

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || "/input";
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const IDS = ["i001", "i002", "i003", "i004", "i005", "i006", "i007", "i008", "i009", "i010"];

// Work budget (line solves + placement counts), shared by all puzzles.
let WORK = 0;
let WORK_LIMIT = 1200000;
let PER_PUZZLE_LIMIT = 300000;

function parseClue(s) {
  s = (s || "").trim();
  if (s === "" || s === "0") return [];
  return s.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.replace(/\r/g, "").trim().split("\n");
  const dims = lines[0].trim().split(/\s+/).map(Number);
  const w = dims[0];
  const h = dims[1];
  const rows = [];
  for (let r = 0; r < h; r++) rows.push(parseClue(lines[1 + r]));
  const cols = [];
  for (let c = 0; c < w; c++) cols.push(parseClue(lines[1 + h + c]));
  return { w: w, h: h, rows: rows, cols: cols };
}

// Forward/backward placement tables for one line. `line` is an Int8Array:
// 0 unknown, 1 filled, 2 empty. Returns null when no placement is
// consistent with the known cells.
function lineTables(clue, line) {
  const n = line.length;
  const k = clue.length;
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let c = 0; c < n; c++) {
    canFill[c] = line[c] !== 2 ? 1 : 0;
    canEmpty[c] = line[c] !== 1 ? 1 : 0;
  }
  // badFill[i]: cells in [0, i) that cannot be filled.
  // knownFill[i]: known-filled cells in [0, i).
  const badFill = new Uint16Array(n + 1);
  const knownFill = new Uint16Array(n + 1);
  for (let c = 0; c < n; c++) {
    badFill[c + 1] = badFill[c] + (canFill[c] ? 0 : 1);
    knownFill[c + 1] = knownFill[c] + (line[c] === 1 ? 1 : 0);
  }
  // pref[i * (n + 1) + p]: first i blocks fit inside [0, p), covering every
  // known-filled cell there, all other cells there empty-able.
  const stride = n + 1;
  const pref = new Uint8Array((k + 1) * stride);
  pref[0] = 1;
  for (let p = 1; p <= n; p++) pref[p] = pref[p - 1] && canEmpty[p - 1] ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const base = i * stride;
    const prev = (i - 1) * stride;
    for (let p = 0; p <= n; p++) {
      let ok = 0;
      if (p > 0 && pref[base + p - 1] && canEmpty[p - 1]) ok = 1;
      if (!ok && p >= b && badFill[p] - badFill[p - b] === 0) {
        if (p - b === 0) {
          if (pref[prev]) ok = 1;
        } else if (pref[prev + p - b - 1] && canEmpty[p - b - 1]) ok = 1;
      }
      pref[base + p] = ok;
    }
  }
  // suff[i * (n + 2) + p]: blocks i..k-1 fit inside [p, n), covering every
  // known-filled cell there, all other cells there empty-able.
  const sstride = n + 2;
  const suff = new Uint8Array((k + 1) * sstride);
  suff[k * sstride + n] = 1;
  for (let p = n - 1; p >= 0; p--) {
    suff[k * sstride + p] = suff[k * sstride + p + 1] && canEmpty[p] ? 1 : 0;
  }
  for (let i = k - 1; i >= 0; i--) {
    const b = clue[i];
    const base = i * sstride;
    const nxt = (i + 1) * sstride;
    for (let p = n; p >= 0; p--) {
      let ok = 0;
      if (p < n && suff[base + p + 1] && canEmpty[p]) ok = 1;
      if (!ok && p + b <= n && badFill[p + b] - badFill[p] === 0) {
        if (p + b === n) {
          if (suff[nxt + n]) ok = 1;
        } else if (suff[nxt + p + b + 1] && canEmpty[p + b]) ok = 1;
      }
      suff[base + p] = ok;
    }
  }
  if (!pref[k * stride + n]) return null;
  return {
    n: n,
    k: k,
    canFill: canFill,
    canEmpty: canEmpty,
    badFill: badFill,
    knownFill: knownFill,
    pref: pref,
    suff: suff,
    stride: stride,
    sstride: sstride,
  };
}

// Exact line solver. Returns null on contradiction, else an Int8Array of
// deduced values (0 unknown, 1 filled, 2 empty) for every cell.
function solveLine(clue, line) {
  WORK++;
  const n = line.length;
  let unk = 0;
  for (let c = 0; c < n; c++) {
    if (line[c] === 0) {
      unk = 1;
      break;
    }
  }
  if (!unk) {
    // Fully determined line: just check its runs match the clue.
    let bi = 0;
    let run = 0;
    for (let c = 0; c <= n; c++) {
      if (c < n && line[c] === 1) run++;
      else if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return null;
        bi++;
        run = 0;
      }
    }
    if (bi !== clue.length) return null;
    const out = new Int8Array(n);
    for (let c = 0; c < n; c++) out[c] = line[c];
    return out;
  }
  const T = lineTables(clue, line);
  if (T === null) return null;
  const k = T.k;
  const out = new Int8Array(n);
  const fillPoss = new Uint8Array(n);
  for (let i = 0; i < k; i++) {
    const b = clue[i];
    for (let s = 0; s + b <= n; s++) {
      if (T.badFill[s + b] - T.badFill[s] !== 0) continue;
      const leftOk = s === 0 ? !!T.pref[i * T.stride] : !!(T.pref[i * T.stride + s - 1] && T.canEmpty[s - 1]);
      if (!leftOk) continue;
      const e = s + b;
      const rightOk = e === n ? !!T.suff[(i + 1) * T.sstride + n] : !!(T.suff[(i + 1) * T.sstride + e + 1] && T.canEmpty[e]);
      if (!rightOk) continue;
      for (let c = s; c < e; c++) fillPoss[c] = 1;
    }
  }
  for (let c = 0; c < n; c++) {
    let emptyPoss = 0;
    if (T.canEmpty[c]) {
      for (let i = 0; i <= k; i++) {
        if (T.pref[i * T.stride + c] && T.suff[i * T.sstride + c + 1]) {
          emptyPoss = 1;
          break;
        }
      }
    }
    if (fillPoss[c] && !emptyPoss) out[c] = 1;
    else if (!fillPoss[c] && emptyPoss) out[c] = 2;
    else if (!fillPoss[c] && !emptyPoss) return null;
    else out[c] = 0;
  }
  return out;
}

// Count consistent placements of a line, capped at `cap`.
function countPlacements(clue, line, cap) {
  WORK++;
  const n = line.length;
  const k = clue.length;
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let c = 0; c < n; c++) {
    canFill[c] = line[c] !== 2 ? 1 : 0;
    canEmpty[c] = line[c] !== 1 ? 1 : 0;
  }
  const badFill = new Uint16Array(n + 1);
  for (let c = 0; c < n; c++) badFill[c + 1] = badFill[c] + (canFill[c] ? 0 : 1);
  const stride = n + 1;
  const dp = new Float64Array((k + 1) * stride);
  dp[0] = 1;
  for (let p = 1; p <= n; p++) dp[p] = dp[p - 1] && canEmpty[p - 1] ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const base = i * stride;
    const prev = (i - 1) * stride;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && canEmpty[p - 1]) v += dp[base + p - 1];
      if (p >= b && badFill[p] - badFill[p - b] === 0) {
        if (p - b === 0) v += dp[prev];
        else if (canEmpty[p - b - 1]) v += dp[prev + p - b - 1];
      }
      dp[base + p] = v > cap ? cap : v;
    }
  }
  return dp[k * stride + n];
}

// Per-cell fill fractions for one line: for every cell, the fraction of
// consistent placements that fill it. Counts use the same forward/
// backward recurrences as countPlacements but keep full totals, so the
// ratio is the exact per-line marginal under a uniform placement prior.
// Returns null when the line is inconsistent.
function lineBeliefs(clue, line) {
  WORK++;
  const n = line.length;
  const k = clue.length;
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let c = 0; c < n; c++) {
    canFill[c] = line[c] !== 2 ? 1 : 0;
    canEmpty[c] = line[c] !== 1 ? 1 : 0;
  }
  const badFill = new Uint16Array(n + 1);
  for (let c = 0; c < n; c++) badFill[c + 1] = badFill[c] + (canFill[c] ? 0 : 1);
  const stride = n + 1;
  const cp = new Float64Array((k + 1) * stride);
  cp[0] = 1;
  for (let p = 1; p <= n; p++) cp[p] = cp[p - 1] && canEmpty[p - 1] ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const base = i * stride;
    const prev = (i - 1) * stride;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && canEmpty[p - 1]) v += cp[base + p - 1];
      if (p >= b && badFill[p] - badFill[p - b] === 0) {
        if (p - b === 0) v += cp[prev];
        else if (canEmpty[p - b - 1]) v += cp[prev + p - b - 1];
      }
      cp[base + p] = v;
    }
  }
  const sstride = n + 2;
  const cs = new Float64Array((k + 1) * sstride);
  cs[k * sstride + n] = 1;
  for (let p = n - 1; p >= 0; p--) cs[k * sstride + p] = cs[k * sstride + p + 1] && canEmpty[p] ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = clue[i];
    const base = i * sstride;
    const nxt = (i + 1) * sstride;
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && canEmpty[p]) v += cs[base + p + 1];
      if (p + b <= n && badFill[p + b] - badFill[p] === 0) {
        if (p + b === n) v += cs[nxt + n];
        else if (canEmpty[p + b]) v += cs[nxt + p + b + 1];
      }
      cs[base + p] = v;
    }
  }
  const total = cp[k * stride + n];
  if (total <= 0) return null;
  const frac = new Float64Array(n);
  for (let i = 0; i < k; i++) {
    const b = clue[i];
    for (let s = 0; s + b <= n; s++) {
      if (badFill[s + b] - badFill[s] !== 0) continue;
      let left;
      if (s === 0) left = cp[i * stride];
      else if (canEmpty[s - 1]) left = cp[i * stride + s - 1];
      else continue;
      if (left <= 0) continue;
      const e = s + b;
      let right;
      if (e === n) right = cs[(i + 1) * sstride + n];
      else if (canEmpty[e]) right = cs[(i + 1) * sstride + e + 1];
      else continue;
      if (right <= 0) continue;
      const ways = left * right;
      for (let c = s; c < e; c++) frac[c] += ways;
    }
  }
  for (let c = 0; c < n; c++) frac[c] = frac[c] / total;
  return frac;
}

// The unknown cell whose row and column marginals agree most strongly
// (log-odds combination), with the value the combination favours.
// Returns {cell, value, cert} or null.
function pickBeliefCell(grid, P) {
  const w = P.w;
  const h = P.h;
  const line = new Int8Array(w > h ? w : h);
  const rowB = new Array(h);
  const colB = new Array(w);
  for (let r = 0; r < h; r++) {
    let unk = 0;
    for (let c = 0; c < w; c++) if (grid[r * w + c] === 0) unk++;
    if (unk === 0) {
      rowB[r] = null;
      continue;
    }
    for (let c = 0; c < w; c++) line[c] = grid[r * w + c];
    rowB[r] = lineBeliefs(P.rows[r], line.subarray(0, w));
    if (rowB[r] === null) return null;
  }
  for (let c = 0; c < w; c++) {
    let unk = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === 0) unk++;
    if (unk === 0) {
      colB[c] = null;
      continue;
    }
    for (let r = 0; r < h; r++) line[r] = grid[r * w + c];
    colB[c] = lineBeliefs(P.cols[c], line.subarray(0, h));
    if (colB[c] === null) return null;
  }
  let best = null;
  for (let r = 0; r < h; r++) {
    if (!rowB[r]) continue;
    for (let c = 0; c < w; c++) {
      const cell = r * w + c;
      if (grid[cell] !== 0 || !colB[c]) continue;
      let fr = rowB[r][c];
      if (fr < 1e-6) fr = 1e-6;
      if (fr > 1 - 1e-6) fr = 1 - 1e-6;
      let fc = colB[c][r];
      if (fc < 1e-6) fc = 1e-6;
      if (fc > 1 - 1e-6) fc = 1 - 1e-6;
      const lo = Math.log(fr / (1 - fr)) + Math.log(fc / (1 - fc));
      const b = 1 / (1 + Math.exp(-lo));
      const cert = Math.abs(b - 0.5);
      if (!best || cert > best.cert) best = { cell: cell, value: b > 0.5 ? 1 : 2, cert: cert };
    }
  }
  return best;
}

// Enumerate every consistent placement of a line (up to `cap` of them),
// each as a full Int8Array of 1/2 values. `T` is the lineTables result
// for the same clue and line; enumeration is left-to-right and therefore
// deterministic. Returns [] when the line is inconsistent.
function enumPlacements(T, clue, line, cap) {
  const n = T.n;
  const k = clue.length;
  const results = [];
  const cur = new Int8Array(n);
  for (let c = 0; c < n; c++) cur[c] = line[c];
  function rec(i, pos) {
    if (results.length >= cap) return;
    if (pos > n) pos = n; // last block may end exactly at n; clamp the tail
    if (i === k) {
      if (T.knownFill[n] - T.knownFill[pos] !== 0) return;
      const snap = cur.slice();
      for (let c = pos; c < n; c++) if (snap[c] === 0) snap[c] = 2;
      results.push(snap);
      return;
    }
    const b = clue[i];
    for (let s = pos; s + b <= n; s++) {
      if (T.badFill[s + b] - T.badFill[s] !== 0) continue;
      // Gap [pos, s) must hold no known-filled cell; once one appears,
      // no later start can cover it either.
      if (T.knownFill[s] - T.knownFill[pos] !== 0) break;
      const e = s + b;
      let rightOk;
      if (e === n) rightOk = i + 1 === k;
      else rightOk = !!T.suff[(i + 1) * T.sstride + e + 1] && !!T.canEmpty[e];
      if (!rightOk) continue;
      for (let c = pos; c < s; c++) if (cur[c] === 0) cur[c] = 2;
      for (let c = s; c < e; c++) cur[c] = 1;
      let sepSet = false;
      if (e < n && cur[e] === 0) {
        cur[e] = 2;
        sepSet = true;
      }
      rec(i + 1, e + 1);
      for (let c = pos; c < s; c++) if (line[c] === 0) cur[c] = 0;
      for (let c = s; c < e; c++) if (line[c] === 0) cur[c] = 0;
      if (sepSet) cur[e] = 0;
      if (results.length >= cap) return;
    }
  }
  rec(0, 0);
  return results;
}

// Propagate line deductions to a fixpoint. Mutates grid in place.
// seedR/seedC (arrays of line indices, or null for all lines) say which
// lines changed since the last fixpoint; only they and their dependents
// are re-solved. Returns "solved", "stuck" or "contradiction".
function propagate(grid, P, seedR, seedC) {
  const w = P.w;
  const h = P.h;
  const rowQ = [];
  const colQ = [];
  const inR = new Uint8Array(h);
  const inC = new Uint8Array(w);
  function qR(r) {
    if (!inR[r]) {
      rowQ.push(r);
      inR[r] = 1;
    }
  }
  function qC(c) {
    if (!inC[c]) {
      colQ.push(c);
      inC[c] = 1;
    }
  }
  if (seedR && seedC) {
    for (let i = 0; i < seedR.length; i++) qR(seedR[i]);
    for (let i = 0; i < seedC.length; i++) qC(seedC[i]);
  } else {
    for (let r = 0; r < h; r++) qR(r);
    for (let c = 0; c < w; c++) qC(c);
  }
  let ri = 0;
  let ci = 0;
  const line = new Int8Array(w > h ? w : h);
  while (ri < rowQ.length || ci < colQ.length) {
    while (ri < rowQ.length) {
      const r = rowQ[ri++];
      inR[r] = 0;
      for (let c = 0; c < w; c++) line[c] = grid[r * w + c];
      const res = solveLine(P.rows[r], line.subarray(0, w));
      if (res === null) return "contradiction";
      for (let c = 0; c < w; c++) {
        if (res[c] !== 0 && grid[r * w + c] === 0) {
          grid[r * w + c] = res[c];
          qC(c);
        }
      }
    }
    while (ci < colQ.length) {
      const c = colQ[ci++];
      inC[c] = 0;
      for (let r = 0; r < h; r++) line[r] = grid[r * w + c];
      const res = solveLine(P.cols[c], line.subarray(0, h));
      if (res === null) return "contradiction";
      for (let r = 0; r < h; r++) {
        if (res[r] !== 0 && grid[r * w + c] === 0) {
          grid[r * w + c] = res[r];
          qR(r);
        }
      }
    }
  }
  for (let i = 0; i < w * h; i++) if (grid[i] === 0) return "stuck";
  return "solved";
}

// Lines with unknown cells, as {isRow, idx, unk}, cheapest first.
function candidateLines(grid, P) {
  const w = P.w;
  const h = P.h;
  const out = [];
  for (let r = 0; r < h; r++) {
    let unk = 0;
    for (let c = 0; c < w; c++) if (grid[r * w + c] === 0) unk++;
    if (unk > 0) out.push({ isRow: true, idx: r, unk: unk });
  }
  for (let c = 0; c < w; c++) {
    let unk = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === 0) unk++;
    if (unk > 0) out.push({ isRow: false, idx: c, unk: unk });
  }
  out.sort(function (a, b) {
    return a.unk - b.unk || (a.isRow ? 0 : 1) - (b.isRow ? 0 : 1) || a.idx - b.idx;
  });
  return out;
}

function readLine(grid, P, isRow, idx, line) {
  if (isRow) {
    for (let c = 0; c < P.w; c++) line[c] = grid[idx * P.w + c];
    return P.rows[idx];
  }
  for (let r = 0; r < P.h; r++) line[r] = grid[r * P.w + idx];
  return P.cols[idx];
}

// The line with the fewest consistent placements (> 1) among the most
// constrained candidates, or null when every line is already determined.
// Counts are capped at 65, so a count of 65 means "at least 65".
function pickBranchLine(grid, P) {
  const w = P.w;
  const h = P.h;
  const line = new Int8Array(w > h ? w : h);
  const cands = candidateLines(grid, P).slice(0, 8);
  let best = null;
  for (let i = 0; i < cands.length; i++) {
    const cd = cands[i];
    const clue = readLine(grid, P, cd.isRow, cd.idx, line);
    const cnt = countPlacements(clue, line.subarray(0, cd.isRow ? w : h), 65);
    if (cnt > 1 && (!best || cnt < best.count)) {
      best = { isRow: cd.isRow, idx: cd.idx, count: cnt };
      if (cnt === 2) break;
    }
  }
  return best;
}

// Pick a single branch cell: the first cell where placements disagree on
// the line with the fewest consistent placements. Fallback when no line
// is tight enough to branch on whole placements.
function pickBranchCell(grid, P) {
  const w = P.w;
  const h = P.h;
  const line = new Int8Array(w > h ? w : h);
  const cands = candidateLines(grid, P).slice(0, 8);
  let bestCount = Infinity;
  let bestIsRow = true;
  let bestIdx = -1;
  for (let i = 0; i < cands.length; i++) {
    const cd = cands[i];
    const clue = readLine(grid, P, cd.isRow, cd.idx, line);
    const cnt = countPlacements(clue, line.subarray(0, cd.isRow ? w : h), 256);
    if (cnt > 1 && cnt < bestCount) {
      bestCount = cnt;
      bestIsRow = cd.isRow;
      bestIdx = cd.idx;
      if (cnt === 2) break;
    }
  }
  if (bestIdx < 0) {
    for (let i = 0; i < w * h; i++) if (grid[i] === 0) return i;
    return -1;
  }
  const res = solveLine(
    bestIsRow ? P.rows[bestIdx] : P.cols[bestIdx],
    (function () {
      if (bestIsRow) {
        for (let c = 0; c < w; c++) line[c] = grid[bestIdx * w + c];
        return line.subarray(0, w);
      }
      for (let r = 0; r < h; r++) line[r] = grid[r * w + bestIdx];
      return line.subarray(0, h);
    })()
  );
  if (res) {
    if (bestIsRow) {
      for (let c = 0; c < w; c++) {
        if (res[c] === 0 && grid[bestIdx * w + c] === 0) return bestIdx * w + c;
      }
      for (let c = 0; c < w; c++) if (grid[bestIdx * w + c] === 0) return bestIdx * w + c;
    } else {
      for (let r = 0; r < h; r++) {
        if (res[r] === 0 && grid[r * w + bestIdx] === 0) return r * w + bestIdx;
      }
      for (let r = 0; r < h; r++) if (grid[r * w + bestIdx] === 0) return r * w + bestIdx;
    }
  }
  for (let i = 0; i < w * h; i++) if (grid[i] === 0) return i;
  return -1;
}

// Write a placement into the grid; returns the flat indices changed.
function applyPlacement(grid, P, isRow, idx, placement) {
  const changed = [];
  if (isRow) {
    for (let c = 0; c < P.w; c++) {
      const i = idx * P.w + c;
      if (grid[i] === 0) {
        grid[i] = placement[c];
        changed.push(i);
      }
    }
  } else {
    for (let r = 0; r < P.h; r++) {
      const i = r * P.w + idx;
      if (grid[i] === 0) {
        grid[i] = placement[r];
        changed.push(i);
      }
    }
  }
  return changed;
}

function seedsFromChanged(changed, P) {
  const rs = [];
  const cs = [];
  const seenR = {};
  const seenC = {};
  for (let i = 0; i < changed.length; i++) {
    const r = Math.floor(changed[i] / P.w);
    const c = changed[i] % P.w;
    if (!seenR[r]) {
      seenR[r] = 1;
      rs.push(r);
    }
    if (!seenC[c]) {
      seenC[c] = 1;
      cs.push(c);
    }
  }
  return [rs, cs];
}

// One full probing round: every unknown cell is tried with both values
// using seeded propagation on a copy; a value that contradicts proves
// the other, which is applied at once. Stops early once 32 deductions
// are found (the caller re-propagates and starts a fresh round). Returns
// {status, cell}: status is "solved" (grid now holds the solution),
// "progress" (at least one cell was forced), "none" (no deduction
// found) or "budget".
function probeRound(grid, P, startWork, maxAttempts) {
  const w = P.w;
  const h = P.h;
  let found = 0;
  let lastCell = -1;
  let attempts = 0;
  const cap = maxAttempts === undefined ? Infinity : maxAttempts;
  for (let cell = 0; cell < w * h; cell++) {
    if (grid[cell] !== 0) continue;
    const r = Math.floor(cell / w);
    const c = cell % w;
    for (let v = 1; v <= 2; v++) {
      if (WORK > WORK_LIMIT || WORK - startWork > PER_PUZZLE_LIMIT) {
        return { status: found > 0 ? "progress" : "budget", cell: lastCell };
      }
      if (attempts >= cap) return { status: found > 0 ? "progress" : "none", cell: lastCell };
      attempts++;
      const copy = grid.slice();
      copy[cell] = v;
      const st = propagate(copy, P, [r], [c]);
      if (st === "contradiction") {
        grid[cell] = v === 1 ? 2 : 1;
        found++;
        lastCell = cell;
        break; // the other value is proven; no need to test it
      }
      if (st === "solved") {
        for (let i = 0; i < grid.length; i++) grid[i] = copy[i];
        return { status: "solved", cell: cell };
      }
    }
    if (found >= 32) break;
  }
  return { status: found > 0 ? "progress" : "none", cell: lastCell };
}

// Weighted line marginals (cavity): w[c] is the probability cell c is
// filled according to the OTHER direction. Returns, for every cell, the
// marginal probability this line alone assigns to it being filled, with
// the cell's own weight divided out (cavity), or null when the line is
// inconsistent. Verified against brute force on random small lines.
function weightedLineMarginals(clue, line, w) {
  WORK++;
  const n = line.length;
  const k = clue.length;
  // fw: weight a filled cell contributes inside a block (known cells are
  // neutral: 1 when filled, 0 when empty so no block can cover them).
  // gw: weight an empty cell contributes in a gap (known-empty is neutral 1).
  // bw: like fw but known-empty counts as 1, so prefix products never hit 0.
  const fw = new Float64Array(n);
  const gw = new Float64Array(n);
  const bw = new Float64Array(n);
  for (let c = 0; c < n; c++) {
    if (line[c] === 1) {
      fw[c] = 1;
      gw[c] = 0;
      bw[c] = 1;
    } else if (line[c] === 2) {
      fw[c] = 0;
      gw[c] = 1;
      bw[c] = 1;
    } else {
      const cl = Math.min(0.999, Math.max(0.001, w[c]));
      fw[c] = cl;
      gw[c] = 1 - cl;
      bw[c] = cl;
    }
  }
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let c = 0; c < n; c++) {
    canFill[c] = line[c] !== 2 ? 1 : 0;
    canEmpty[c] = line[c] !== 1 ? 1 : 0;
  }
  const badFill = new Uint16Array(n + 1);
  for (let c = 0; c < n; c++) badFill[c + 1] = badFill[c] + (canFill[c] ? 0 : 1);
  const pw = new Float64Array(n + 1);
  pw[0] = 1;
  for (let c = 0; c < n; c++) pw[c + 1] = pw[c] * bw[c];
  const stride = n + 1;
  const cp = new Float64Array((k + 1) * stride);
  cp[0] = 1;
  for (let p = 1; p <= n; p++) cp[p] = canEmpty[p - 1] ? cp[p - 1] * gw[p - 1] : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const base = i * stride;
    const prev = (i - 1) * stride;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && canEmpty[p - 1]) v += cp[base + p - 1] * gw[p - 1];
      if (p >= b && badFill[p] - badFill[p - b] === 0) {
        const bp = pw[p] / pw[p - b];
        if (p - b === 0) v += cp[prev] * bp;
        else if (canEmpty[p - b - 1]) v += cp[prev + p - b - 1] * gw[p - b - 1] * bp;
      }
      cp[base + p] = v;
    }
  }
  const sstride = n + 2;
  const cs = new Float64Array((k + 1) * sstride);
  cs[k * sstride + n] = 1;
  for (let p = n - 1; p >= 0; p--) cs[k * sstride + p] = canEmpty[p] ? cs[k * sstride + p + 1] * gw[p] : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = clue[i];
    const base = i * sstride;
    const nxt = (i + 1) * sstride;
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && canEmpty[p]) v += cs[base + p + 1] * gw[p];
      if (p + b <= n && badFill[p + b] - badFill[p] === 0) {
        const bp = pw[p + b] / pw[p];
        if (p + b === n) v += cs[nxt + n] * bp;
        else if (canEmpty[p + b]) v += cs[nxt + p + b + 1] * gw[p + b] * bp;
      }
      cs[base + p] = v;
    }
  }
  const total = cp[k * stride + n];
  if (!(total > 0)) return null;
  const fill = new Float64Array(n);
  for (let i = 0; i < k; i++) {
    const b = clue[i];
    for (let s = 0; s + b <= n; s++) {
      if (badFill[s + b] - badFill[s] !== 0) continue;
      let left;
      if (s === 0) left = cp[i * stride];
      else if (canEmpty[s - 1]) left = cp[i * stride + s - 1] * gw[s - 1];
      else continue;
      if (left <= 0) continue;
      const e = s + b;
      let right;
      if (e === n) right = cs[(i + 1) * sstride + n];
      else if (canEmpty[e]) right = cs[(i + 1) * sstride + e + 1] * gw[e];
      else continue;
      if (right <= 0) continue;
      const bp = pw[e] / pw[s];
      const ways = left * bp * right;
      for (let c = s; c < e; c++) fill[c] += ways;
    }
  }
  const marg = new Float64Array(n);
  for (let c = 0; c < n; c++) {
    if (line[c] !== 0) {
      marg[c] = line[c] === 1 ? 1 : 0;
      continue;
    }
    const fc = fill[c] / fw[c];
    const ec = (total - fill[c]) / gw[c];
    marg[c] = fc / (fc + ec);
  }
  return marg;
}

// Loopy belief propagation between row and column factors. Messages start
// at each line's density; each iteration recomputes every line's cavity
// marginals from the other direction's messages, damped by half. Returns
// {bel, iters} with the combined per-cell belief, or null when a line is
// inconsistent under the current grid.
function bpBeliefs(P, grid, iters) {
  const w = P.w;
  const h = P.h;
  const rowMsg = new Float64Array(w * h);
  const colMsg = new Float64Array(w * h);
  for (let r = 0; r < h; r++) {
    const tot = P.rows[r].reduce(function (a, b) {
      return a + b;
    }, 0);
    for (let c = 0; c < w; c++) rowMsg[r * w + c] = tot / w;
  }
  for (let c = 0; c < w; c++) {
    const tot = P.cols[c].reduce(function (a, b) {
      return a + b;
    }, 0);
    for (let r = 0; r < h; r++) colMsg[r * w + c] = tot / h;
  }
  const line = new Int8Array(w > h ? w : h);
  const wts = new Float64Array(w > h ? w : h);
  let doneIt = 0;
  for (let it = 0; it < iters; it++) {
    doneIt = it + 1;
    let maxCh = 0;
    for (let r = 0; r < h; r++) {
      for (let c = 0; c < w; c++) {
        line[c] = grid[r * w + c];
        wts[c] = colMsg[r * w + c];
      }
      const m = weightedLineMarginals(P.rows[r], line.subarray(0, w), wts);
      if (m === null) return null;
      for (let c = 0; c < w; c++) {
        const nv = 0.5 * rowMsg[r * w + c] + 0.5 * m[c];
        if (Math.abs(nv - rowMsg[r * w + c]) > maxCh) maxCh = Math.abs(nv - rowMsg[r * w + c]);
        rowMsg[r * w + c] = nv;
      }
    }
    for (let c = 0; c < w; c++) {
      for (let r = 0; r < h; r++) {
        line[r] = grid[r * w + c];
        wts[r] = rowMsg[r * w + c];
      }
      const m = weightedLineMarginals(P.cols[c], line.subarray(0, h), wts);
      if (m === null) return null;
      for (let r = 0; r < h; r++) {
        const nv = 0.5 * colMsg[r * w + c] + 0.5 * m[r];
        if (Math.abs(nv - colMsg[r * w + c]) > maxCh) maxCh = Math.abs(nv - colMsg[r * w + c]);
        colMsg[r * w + c] = nv;
      }
    }
    if (maxCh < 1e-3) break;
  }
  const bel = new Float64Array(w * h);
  for (let i = 0; i < w * h; i++) {
    const a = rowMsg[i];
    const b = colMsg[i];
    bel[i] = (a * b) / (a * b + (1 - a) * (1 - b));
  }
  return { bel: bel, rowMsg: rowMsg, colMsg: colMsg, iters: doneIt };
}

// Agreement decimation: run belief propagation, fix every cell BOTH
// directions agree on almost surely (each direction's message beyond
// `thresh`, or below 1 - thresh), then propagate; repeat until nothing
// new is fixed. Returns {status, fixed}: status is "solved", "stalled",
// "contradiction" or "budget".
function decimate(grid, P, startWork, thresh) {
  const t = thresh === undefined ? 0.99 : thresh;
  let fixedTotal = 0;
  for (let round = 0; round < 40; round++) {
    if (WORK > WORK_LIMIT || WORK - startWork > PER_PUZZLE_LIMIT) return { status: "budget", fixed: fixedTotal };
    const bp = bpBeliefs(P, grid, 40);
    if (bp === null) return { status: "contradiction", fixed: fixedTotal };
    let fixed = 0;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== 0) continue;
      if (bp.rowMsg[i] > t && bp.colMsg[i] > t) {
        grid[i] = 1;
        fixed++;
      } else if (bp.rowMsg[i] < 1 - t && bp.colMsg[i] < 1 - t) {
        grid[i] = 2;
        fixed++;
      }
    }
    fixedTotal += fixed;
    if (fixed === 0) return { status: "stalled", fixed: fixedTotal };
    const st = propagate(grid, P);
    if (st === "solved") return { status: "solved", fixed: fixedTotal };
    if (st === "contradiction") return { status: "contradiction", fixed: fixedTotal };
  }
  return { status: "stalled", fixed: fixedTotal };
}

// Deterministic DFS with an explicit stack. Frames are either whole-line
// placement branches or single-cell branches. `startWork` is the WORK
// value when this puzzle started; the per-puzzle and global caps bound
// the run by work, never by the clock.
function dfs(grid, P, startWork) {
  const stack = [];
  let cur = grid;
  let seedR = null;
  let seedC = null; // null = seed all lines
  function backtrack() {
    while (stack.length > 0) {
      const fr = stack[stack.length - 1];
      if (fr.kind === "cell") {
        stack.pop();
        cur = fr.grid;
        cur[fr.cell] = fr.value;
        seedR = [Math.floor(fr.cell / P.w)];
        seedC = [fr.cell % P.w];
        return true;
      }
      if (fr.next < fr.placements.length) {
        cur = fr.grid.slice();
        const changed = applyPlacement(cur, P, fr.isRow, fr.idx, fr.placements[fr.next]);
        fr.next++;
        const seeds = seedsFromChanged(changed, P);
        seedR = seeds[0];
        seedC = seeds[1];
        return true;
      }
      stack.pop();
    }
    return false;
  }
  while (true) {
    if (WORK > WORK_LIMIT || WORK - startWork > PER_PUZZLE_LIMIT) {
      return { grid: cur, solved: false, why: "budget" };
    }
    const st = propagate(cur, P, seedR, seedC);
    seedR = null;
    seedC = null;
    if (st === "solved") return { grid: cur, solved: true, why: "solved" };
    if (st === "contradiction") {
      if (!backtrack()) return { grid: cur, solved: false, why: "exhausted" };
      continue;
    }
    // Probing at this node: a wrong branch above often shows up here as
    // a cell whose one value contradicts under propagation. Force what
    // probing proves and stay at this node instead of branching blind.
    const pr = probeRound(cur, P, startWork, 800);
    if (pr.status === "solved") return { grid: cur, solved: true, why: "solved" };
    if (pr.status === "budget") return { grid: cur, solved: false, why: "budget" };
    if (pr.status === "progress") continue;
    const bl = pickBranchLine(cur, P);
    if (bl && bl.count <= 4) {
      const line = new Int8Array(bl.isRow ? P.w : P.h);
      const clue = readLine(cur, P, bl.isRow, bl.idx, line);
      WORK++;
      const T = lineTables(clue, line.subarray(0, bl.isRow ? P.w : P.h));
      if (T !== null) {
        const pls = enumPlacements(T, clue, line.subarray(0, bl.isRow ? P.w : P.h), 64);
        if (pls.length > 1 && pls.length <= 64) {
          stack.push({ kind: "line", grid: cur.slice(), isRow: bl.isRow, idx: bl.idx, placements: pls, next: 1 });
          const changed = applyPlacement(cur, P, bl.isRow, bl.idx, pls[0]);
          const seeds = seedsFromChanged(changed, P);
          seedR = seeds[0];
          seedC = seeds[1];
          continue;
        }
      }
    }
    // Belief-guided cell branch: try the value the row/column marginals
    // favour first; backtracking corrects the occasional wrong guess.
    const bc = pickBeliefCell(cur, P);
    if (bc) {
      stack.push({ kind: "cell", grid: cur.slice(), cell: bc.cell, value: bc.value === 1 ? 2 : 1 });
      cur[bc.cell] = bc.value;
      seedR = [Math.floor(bc.cell / P.w)];
      seedC = [bc.cell % P.w];
      continue;
    }
    const cell = pickBranchCell(cur, P);
    if (cell < 0) return { grid: cur, solved: false, why: "exhausted" };
    stack.push({ kind: "cell", grid: cur.slice(), cell: cell, value: 2 });
    cur[cell] = 1;
    seedR = [Math.floor(cell / P.w)];
    seedC = [cell % P.w];
  }
}

function solvePuzzle(P) {
  const startWork = WORK;
  const grid = new Int8Array(P.w * P.h);
  let st = propagate(grid, P);
  if (st === "solved") return { grid: grid, solved: true };
  if (st === "contradiction") return { grid: grid, solved: false };
  // Probing rounds: each finds at least one forced cell, or stops.
  for (let round = 0; round < 10000; round++) {
    if (WORK > WORK_LIMIT || WORK - startWork > PER_PUZZLE_LIMIT) break;
    const pr = probeRound(grid, P, startWork);
    if (pr.status === "solved") return { grid: grid, solved: true };
    if (pr.status === "budget" || pr.status === "none") break;
    // Re-propagate fully: probing may have forced cells anywhere.
    st = propagate(grid, P);
    if (st === "solved") return { grid: grid, solved: true };
    if (st === "contradiction") return { grid: grid, solved: false };
  }
  // Belief propagation + decimation: fix cells both directions agree on
  // almost surely, then let DFS finish the small remainder. If DFS
  // exhausts the decimated grid without a solution, a decimation fix was
  // wrong: retry from the snapshot with a stricter threshold, which
  // excludes the less certain fixes.
  const snap = grid.slice();
  const dc = decimate(grid, P, startWork, 0.99);
  if (dc.status === "solved") return { grid: grid, solved: true };
  const r = dfs(grid, P, startWork);
  if (r.solved) return r;
  if (r.why === "exhausted" && dc.fixed > 0) {
    const grid2 = snap;
    const dc2 = decimate(grid2, P, WORK, 0.9999);
    if (dc2.status !== "solved") {
      const r2 = dfs(grid2, P, WORK);
      if (r2.solved) return r2;
      return r2;
    }
    return { grid: grid2, solved: true };
  }
  return r;
}

function main() {
  const puzzles = {};
  for (let i = 0; i < IDS.length; i++) {
    const id = IDS[i];
    const text = fs.readFileSync(path.join(INPUT_DIR, id, "puzzle.txt"), "utf8");
    puzzles[id] = parsePuzzle(text);
  }
  // Small puzzles first: cheap wins, and the big ones get the remaining budget.
  const order = IDS.slice().sort(function (a, b) {
    return puzzles[a].w * puzzles[a].h - puzzles[b].w * puzzles[b].h;
  });
  const results = {};
  for (let i = 0; i < order.length; i++) results[order[i]] = solvePuzzle(puzzles[order[i]]);
  for (let i = 0; i < IDS.length; i++) {
    const id = IDS[i];
    const P = puzzles[id];
    const grid = results[id].grid;
    const dir = path.join(OUTPUT_DIR, id);
    fs.mkdirSync(dir, { recursive: true });
    const lines = [];
    for (let y = 0; y < P.h; y++) {
      let s = "";
      for (let x = 0; x < P.w; x++) s += grid[y * P.w + x] === 1 ? "#" : ".";
      lines.push(s);
    }
    fs.writeFileSync(path.join(dir, "solution.txt"), lines.join("\n") + "\n", "utf8");
  }
}

main();
