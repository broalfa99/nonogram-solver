// Nonogram solver — deterministic, work-budgeted, no clock, no randomness.
//
// Strategy, built from first principles for this competition:
//   1. Exact line solving by dynamic programming (for every cell of a line,
//      whether it can be filled / can be empty in some completion that
//      respects the cells already fixed). Propagate rows and columns to a
//      fixed point with a dirty-line queue.
//   2. Full-line probing: take the line with the fewest unknown cells and
//      try both values of each of its unknown cells with propagation; a
//      contradiction proves the other value.
//   3. Depth-first backtracking with propagation at every node, branching on
//      the most constrained line, under deterministic node budgets counted
//      in work (line solves), never in wall-clock time, so two runs agree
//      byte for byte. A puzzle that exhausts its budget is answered with its
//      partial grid (unknowns written empty): valid format, zero points,
//      but the run still finishes inside the 60 s wall for the whole set.
//
// Usage: node /bot/main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt). MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories for local testing.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ---------------------------------------------------------------------------
// Exact line solver (DP over block placements), with reusable scratch.
//
// For a line of length n with clue blocks b[0..m-1] and current cell states,
// computes for every position whether it can be filled / can be empty in
// some completion, and fixes the forced cells. Returns 'changed' | 'same' |
// false (contradiction). Scratch buffers are reused across calls.
//
//   pre[k][i]: first k blocks fit in cells [0..i)
//   suf[k][i]: blocks k..m-1 fit in cells [i..n)
//   preB[k][i]: first k blocks fit in [0..i) AND cell i-1 is empty (i=0 ok)
//   sufB[k][i]: blocks k..m-1 fit in [i..n) AND cell i is empty (i=n ok)
//   prefE[i]:  number of EMPTY cells among cells [0..i)  (O(1) block-clear)
// pre/suf serve canEmpty and satisfiability; preB/sufB serve canFill, where
// a block needs a proven empty separator on both sides.
// ---------------------------------------------------------------------------

class LineSolver {
  constructor(maxN, maxM) {
    this.pre = new Uint8Array((maxM + 1) * (maxN + 1));
    this.suf = new Uint8Array((maxM + 1) * (maxN + 1));
    this.preB = new Uint8Array((maxM + 1) * (maxN + 1));
    this.sufB = new Uint8Array((maxM + 1) * (maxN + 1));
    this.prefE = new Int32Array(maxN + 1);
    this.diff = new Int32Array(maxN + 1);
  }

  // cells: Uint8Array length n (values UNKNOWN/EMPTY/FILLED), mutated in place.
  solve(cells, clue, n) {
    const m = clue.length;
    const pre = this.pre, suf = this.suf, prefE = this.prefE, diff = this.diff;
    const preB = this.preB, sufB = this.sufB;
    const W = n + 1;
    const at = (a, k, i) => a[k * W + i];

    prefE[0] = 0;
    for (let i = 0; i < n; i++) prefE[i + 1] = prefE[i] + (cells[i] === EMPTY ? 1 : 0);
    const clear = (a, b) => prefE[b] - prefE[a] === 0; // no EMPTY cell in [a,b)

    // pre[0][i]: prefix all empty-able.
    pre[0] = 1;
    for (let i = 1; i <= n; i++) pre[i] = (pre[i - 1] && cells[i - 1] !== FILLED) ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      const L = clue[k - 1];
      const base = k * W, prevBase = (k - 1) * W;
      pre[base] = 0; // no block fits in zero cells (scratch is reused)
      for (let i = 1; i <= n; i++) {
        let ok = 0;
        if (pre[base + i - 1] && cells[i - 1] !== FILLED) ok = 1;
        else if (i >= L && clear(i - L, i) && (i - L === 0 || cells[i - L - 1] !== FILLED)
          && pre[prevBase + Math.max(i - L - 1, 0)]) ok = 1;
        pre[base + i] = ok;
      }
    }

    // suf[m][i]: suffix all empty-able.
    const mBase = m * W;
    suf[mBase + n] = 1;
    for (let i = n - 1; i >= 0; i--) suf[mBase + i] = (suf[mBase + i + 1] && cells[i] !== FILLED) ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      const L = clue[k];
      const base = k * W, nextBase = (k + 1) * W;
      suf[base + n] = 0; // blocks remain, zero cells left (scratch is reused)
      for (let i = n - 1; i >= 0; i--) {
        let ok = 0;
        if (cells[i] !== FILLED && suf[base + i + 1]) ok = 1;
        else if (i + L <= n && clear(i, i + L) && (i + L === n || cells[i + L] !== FILLED)
          && suf[nextBase + Math.min(i + L + 1, n)]) ok = 1;
        suf[base + i] = ok;
      }
    }

    if (!suf[0]) return false; // no completion at all

    // Boundary-aware tables: preB[k][i] = first k blocks in [0..i) with
    // cell i-1 empty; sufB[k][i] = blocks k.. in [i..n) with cell i empty.
    preB[0] = 1;
    for (let i = 1; i <= n; i++) preB[i] = (preB[i - 1] && cells[i - 1] !== FILLED) ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      const L = clue[k - 1];
      const base = k * W, prevBase = (k - 1) * W;
      preB[base] = 0;
      for (let i = 1; i <= n; i++) {
        let ok = 0;
        if (preB[base + i - 1] && cells[i - 1] !== FILLED) ok = 1;
        else if (i - L - 1 >= 0 && cells[i - 1] !== FILLED && clear(i - L - 1, i - 1)
          && preB[prevBase + (i - L - 1)]) ok = 1;
        preB[base + i] = ok;
      }
    }
    const mBaseB = m * W;
    sufB[mBaseB + n] = 1;
    for (let i = n - 1; i >= 0; i--) sufB[mBaseB + i] = (sufB[mBaseB + i + 1] && cells[i] !== FILLED) ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      const L = clue[k];
      const base = k * W, nextBase = (k + 1) * W;
      sufB[base + n] = 0;
      for (let i = n - 1; i >= 0; i--) {
        let ok = 0;
        if (cells[i] !== FILLED && sufB[base + i + 1]) ok = 1;
        else if (cells[i] !== FILLED && i + 1 + L <= n && clear(i + 1, i + L + 1)
          && sufB[nextBase + (i + L + 1)]) ok = 1;
        sufB[base + i] = ok;
      }
    }

    // canFill via valid block starts, range-marked with a difference array.
    // A start s for block k is valid iff the prefix ends with an empty
    // separator (preB), the block cells are clear, and the suffix starts
    // with an empty separator (sufB).
    diff.fill(0, 0, n + 1);
    for (let k = 0; k < m; k++) {
      const L = clue[k];
      const base = k * W, nextBase = (k + 1) * W;
      for (let s = 0; s + L <= n; s++) {
        if (!preB[base + s]) continue;
        if (!clear(s, s + L)) continue;
        if (!sufB[nextBase + Math.min(s + L, n)]) continue;
        diff[s]++; diff[s + L]--;
      }
    }
    let changed = false;
    let run = 0;
    for (let p = 0; p < n; p++) {
      run += diff[p]; // accumulate for every cell, fixed ones included
      if (cells[p] !== UNKNOWN) continue;
      const canFill = run > 0;
      let canEmpty = 0;
      for (let k = 0; k <= m; k++) {
        if (pre[k * W + p] && suf[k * W + p + 1]) { canEmpty = 1; break; }
      }
      if (!canEmpty && !canFill) return false;
      if (!canEmpty) { cells[p] = FILLED; changed = true; }
      else if (!canFill) { cells[p] = EMPTY; changed = true; }
    }
    return changed ? 'changed' : 'same';
  }
}

// ---------------------------------------------------------------------------
// Grid + propagation
// ---------------------------------------------------------------------------

class Solver {
  constructor(puzzle, budget) {
    this.p = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.grid = new Uint8Array(this.W * this.H); // all UNKNOWN
    this.budget = budget; // shared { work, cap }: deterministic work accounting
    this.ls = new LineSolver(Math.max(this.W, this.H),
      Math.max(...puzzle.rows.map((c) => c.length), ...puzzle.cols.map((c) => c.length)));
    this.line = new Uint8Array(Math.max(this.W, this.H));
    this.prev = new Uint8Array(Math.max(this.W, this.H));
  }

  get(x, y) { return this.grid[y * this.W + x]; }

  readRow(y) {
    const off = y * this.W;
    for (let x = 0; x < this.W; x++) this.line[x] = this.grid[off + x];
  }
  writeRow(y) {
    const off = y * this.W;
    for (let x = 0; x < this.W; x++) this.grid[off + x] = this.line[x];
  }
  readCol(x) {
    for (let y = 0; y < this.H; y++) this.line[y] = this.grid[y * this.W + x];
  }
  writeCol(x) {
    for (let y = 0; y < this.H; y++) this.grid[y * this.W + x] = this.line[y];
  }

  solveOne(isRow, idx) {
    const clue = isRow ? this.p.rows[idx] : this.p.cols[idx];
    const n = isRow ? this.W : this.H;
    if (isRow) this.readRow(idx); else this.readCol(idx);
    this.budget.work++;
    if (this.budget.work > this.budget.cap) return 'aborted';
    const r = this.ls.solve(this.line, clue, n);
    if (r === false) return false;
    if (r === 'changed') {
      if (isRow) this.writeRow(idx); else this.writeCol(idx);
      return 'changed';
    }
    return 'same';
  }

  // Propagate to a fixed point. `seeds` are the line ids to start from
  // (null = all lines, for a fresh grid); a trial/branch changes one cell
  // of an already-propagated grid, so only its row and column can move.
  // Returns 'ok' | 'contradiction' | 'aborted'.
  propagate(dirty, queue, seeds) {
    let qh = 0;
    let qt = 0;
    const total = this.H + this.W;
    const push = (id) => { if (!dirty[id]) { dirty[id] = 1; queue[qt++] = id; } };
    if (seeds) { for (const id of seeds) push(id); }
    else { for (let i = 0; i < total; i++) push(i); }
    while (qh < qt) {
      const id = queue[qh++];
      dirty[id] = 0;
      const isRow = id < this.H;
      const idx = isRow ? id : id - this.H;
      const n = isRow ? this.W : this.H;
      if (isRow) this.readRow(idx); else this.readCol(idx);
      this.prev.set(this.line.subarray(0, n));
      const r = this.solveOne(isRow, idx);
      if (r === false) return 'contradiction';
      if (r === 'aborted') return 'aborted';
      if (r === 'changed') {
        if (isRow) {
          const off = idx * this.W;
          for (let x = 0; x < this.W; x++) {
            if (this.grid[off + x] !== this.prev[x]) push(this.H + x);
          }
        } else {
          for (let y = 0; y < this.H; y++) {
            if (this.grid[y * this.W + idx] !== this.prev[y]) push(y);
          }
        }
      }
    }
    return 'ok';
  }

  countUnknown() {
    let n = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) n++;
    return n;
  }

  isSolved() { return this.countUnknown() === 0; }

  // The line (row or column) with the fewest unknown cells (>0).
  // Returns { isRow, idx, first, count } or null when solved.
  pickLine() {
    let best = null;
    let bestUnknown = Infinity;
    const scan = (isRow, idx, n) => {
      let unk = 0;
      let first = -1;
      for (let i = 0; i < n; i++) {
        const v = isRow ? this.get(i, idx) : this.get(idx, i);
        if (v === UNKNOWN) { unk++; if (first < 0) first = i; }
      }
      if (unk > 0 && unk < bestUnknown) {
        bestUnknown = unk;
        best = { isRow, idx, first, count: unk };
      }
    };
    for (let y = 0; y < this.H; y++) scan(true, y, this.W);
    for (let x = 0; x < this.W; x++) scan(false, x, this.H);
    return best;
  }

  // The k lines with the fewest unknown cells, smallest first.
  candidateLines(k) {
    const out = [];
    const scan = (isRow, idx, n) => {
      let unk = 0;
      for (let i = 0; i < n; i++) {
        const v = isRow ? this.get(i, idx) : this.get(idx, i);
        if (v === UNKNOWN) unk++;
      }
      if (unk > 0) out.push({ isRow, idx, count: unk });
    };
    for (let y = 0; y < this.H; y++) scan(true, y, this.W);
    for (let x = 0; x < this.W; x++) scan(false, x, this.H);
    out.sort((a, b) => a.count - b.count);
    return out.slice(0, k);
  }

  // Unknown cells of a picked line, in order, as [x, y] pairs.
  lineUnknowns(picked) {
    const out = [];
    const n = picked.isRow ? this.W : this.H;
    for (let i = 0; i < n; i++) {
      const v = picked.isRow ? this.get(i, picked.idx) : this.get(picked.idx, i);
      if (v === UNKNOWN) out.push(picked.isRow ? [i, picked.idx] : [picked.idx, i]);
    }
    return out;
  }

  // Try assigning (x,y)=value on a copy and propagate.
  // Returns 'solved' | 'contradiction' | 'stalled' | 'aborted', plus the grid when solved.
  trial(x, y, value, dirty, queue) {
    const saved = this.grid;
    this.grid = saved.slice();
    this.grid[y * this.W + x] = value;
    dirty.fill(0);
    const status = this.propagate(dirty, queue, [y, this.H + x]);
    let result;
    let solvedGrid = null;
    if (status === 'contradiction') result = 'contradiction';
    else if (status === 'aborted') result = 'aborted';
    else if (this.isSolved()) { result = 'solved'; solvedGrid = this.grid; }
    else result = 'stalled';
    this.grid = saved;
    return { result, solvedGrid };
  }
}

// ---------------------------------------------------------------------------
// Line placement enumeration: all completions of one line consistent with
// its fixed cells, as arrays of block starts. Returns null when the count
// reaches `cap` (too many to branch on). Used by the DFS to branch on a
// whole line at once instead of on one cell.
// ---------------------------------------------------------------------------

function enumeratePlacements(cells, clue, n, cap) {
  const m = clue.length;
  const minLen = new Array(m + 1).fill(0);
  for (let k = m - 1; k >= 0; k--) minLen[k] = minLen[k + 1] + clue[k] + (k + 1 < m ? 1 : 0);
  const out = [];
  const line = new Uint8Array(n);
  const rec = (k, pos) => {
    if (out.length >= cap) return;
    if (k === m) {
      for (let i = pos; i < n; i++) if (cells[i] === FILLED) return;
      out.push(line.slice());
      return;
    }
    const L = clue[k];
    for (let s = pos; s + minLen[k] <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (cells[i] === FILLED) { ok = false; break; }
      if (!ok) break; // a filled cell stays inside every wider gap
      for (let j = s; j < s + L; j++) if (cells[j] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + L < n && cells[s + L] === FILLED) continue; // separator must be empty
      for (let j = s; j < s + L; j++) line[j] = 1;
      rec(k + 1, s + L + 1);
      for (let j = s; j < s + L; j++) line[j] = 0;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out.length >= cap ? null : out;
}

// ---------------------------------------------------------------------------
// Per-puzzle driver: propagate, probe, then budgeted DFS.
// ---------------------------------------------------------------------------

function solvePuzzle(puzzle, budgets, budget) {
  const s = new Solver(puzzle, budget);
  const dirty = new Uint8Array(puzzle.height + puzzle.width);
  const queue = new Int32Array(puzzle.width * puzzle.height + puzzle.height + puzzle.width + 64);
  let probes = 0;
  let nodes = 0;
  const stats = (grid, solved) => ({ grid, solved, probes, nodes, work: budget.work });
  if (s.propagate(dirty, queue, null) !== 'ok') return stats(s.grid, false);
  if (s.isSolved()) return stats(s.grid, true);

  // Full-line probing: probe every unknown cell of the most constrained
  // line; a contradiction fixes the cell and restarts the round. Repeat
  // while probes keep proving cells.
  let progress = true;
  while (progress && probes < budgets.probes) {
    progress = false;
    const picked = s.pickLine();
    if (!picked) return stats(s.grid, true);
    for (const [x, y] of s.lineUnknowns(picked)) {
      if (probes >= budgets.probes) break;
      if (s.get(x, y) !== UNKNOWN) continue;
      probes++;
      const fill = s.trial(x, y, FILLED, dirty, queue);
      if (fill.result === 'solved') return stats(fill.solvedGrid, true);
      if (fill.result === 'aborted') return stats(s.grid, false);
      if (fill.result === 'contradiction') {
        s.grid[y * s.W + x] = EMPTY;
        dirty.fill(0);
        if (s.propagate(dirty, queue, [y, s.H + x]) !== 'ok') return stats(s.grid, false);
        if (s.isSolved()) return stats(s.grid, true);
        progress = true;
        break; // line changed: re-pick the most constrained line
      }
      const empty = s.trial(x, y, EMPTY, dirty, queue);
      if (empty.result === 'solved') return stats(empty.solvedGrid, true);
      if (empty.result === 'aborted') return stats(s.grid, false);
      if (empty.result === 'contradiction') {
        s.grid[y * s.W + x] = FILLED;
        dirty.fill(0);
        if (s.propagate(dirty, queue, [y, s.H + x]) !== 'ok') return stats(s.grid, false);
        if (s.isSolved()) return stats(s.grid, true);
        progress = true;
        break;
      }
    }
  }

  // Depth-first search with propagation at every node, deterministic
  // node budget. Branches on a whole line's placements (strong: one branch
  // fixes an entire line), choosing the line with the fewest placements
  // among the most constrained few; falls back to single-cell branching
  // when every candidate line has too many placements to enumerate.
  const maxNodes = budgets.nodes;
  const dfs = (solver) => {
    if (nodes >= maxNodes || budget.work > budget.cap) return null;
    nodes++;
    // Choose the branching line: fewest placements wins.
    let branch = null;
    let branchPlacements = null;
    let fallback = null;
    for (const cand of solver.candidateLines(3)) {
      if (!fallback) fallback = cand;
      const n = cand.isRow ? solver.W : solver.H;
      const cells = new Uint8Array(n);
      for (let i = 0; i < n; i++) cells[i] = cand.isRow ? solver.get(i, cand.idx) : solver.get(cand.idx, i);
      const clue = cand.isRow ? solver.p.rows[cand.idx] : solver.p.cols[cand.idx];
      const placements = enumeratePlacements(cells, clue, n, 60);
      if (placements && (!branchPlacements || placements.length < branchPlacements.length)) {
        branch = cand;
        branchPlacements = placements;
        if (placements.length <= 2) break; // can't do better than 2
      }
    }
    if (branch) {
      const n = branch.isRow ? solver.W : solver.H;
      for (const pl of branchPlacements) {
        const saved = solver.grid;
        solver.grid = saved.slice();
        const seeds = [];
        if (branch.isRow) {
          for (let x = 0; x < n; x++) {
            const v = pl[x] ? FILLED : EMPTY;
            if (solver.grid[branch.idx * solver.W + x] !== v) {
              solver.grid[branch.idx * solver.W + x] = v;
              seeds.push(solver.H + x);
            }
          }
        } else {
          for (let y = 0; y < n; y++) {
            const v = pl[y] ? FILLED : EMPTY;
            if (solver.grid[y * solver.W + branch.idx] !== v) {
              solver.grid[y * solver.W + branch.idx] = v;
              seeds.push(y);
            }
          }
        }
        dirty.fill(0);
        const status = solver.propagate(dirty, queue, seeds);
        let out = null;
        if (status === 'ok') {
          if (solver.isSolved()) out = solver.grid;
          else out = dfs(solver);
        }
        solver.grid = saved;
        if (out) return out;
        if (nodes >= maxNodes || budget.work > budget.cap) return null;
      }
      return null;
    }
    // Too many placements everywhere: branch on the most constrained
    // line's first unknown cell.
    const picked = fallback;
    if (!picked) return solver.grid;
    const [x, y] = solver.lineUnknowns(picked)[0];
    for (const value of [FILLED, EMPTY]) {
      const saved = solver.grid;
      solver.grid = saved.slice();
      solver.grid[y * solver.W + x] = value;
      dirty.fill(0);
      const status = solver.propagate(dirty, queue, [y, solver.H + x]);
      let out = null;
      if (status === 'ok') {
        if (solver.isSolved()) out = solver.grid;
        else out = dfs(solver);
      }
      solver.grid = saved;
      if (out) return out;
      if (nodes >= maxNodes || budget.work > budget.cap) return null;
    }
    return null;
  };
  const found = dfs(s);
  if (found) return stats(found, true);
  return stats(s.grid, false);
}

// ---------------------------------------------------------------------------
// Main: one run answers every instance in /input.
// ---------------------------------------------------------------------------

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// One deterministic work budget for the whole set (line solves performed).
// Each puzzle gets its own allowance, so a hard puzzle can never starve the
// ones after it; at ~25 us a line solve, the allowances sum to ~18 s,
// well inside the 60 s wall even on a slower grader.
const budget = { work: 0, cap: 0 };

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cells = puzzle.width * puzzle.height;
  const budgets = {
    probes: cells <= 900 ? 120 : cells <= 2500 ? 240 : 400,
    nodes: cells <= 900 ? 1000 : cells <= 2500 ? 2000 : 1500,
  };
  budget.cap = budget.work + (cells <= 900 ? 20000 : cells <= 2500 ? 50000 : 100000);
  const { grid, solved, probes, nodes, work } = solvePuzzle(puzzle, budgets, budget);
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`${id}: solved=${solved} probes=${probes} nodes=${nodes} work=${work} unknown=${grid.reduce((a, v) => a + (v === 0 ? 1 : 0), 0)}`);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
