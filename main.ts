// Nonogram solver: exact DP line solving + constraint propagation + DFS search.
// Written from scratch for the make.fun nonogram-solver bounty.
// Usage: node main.ts [inputDir] [outputDir]  (defaults: /input /output)
// Reads /input/i001..i010/puzzle.txt, writes /output/<id>/solution.txt.
// Deterministic: fixed iteration order, fixed branching order, work-based
// node budget (never the wall clock, never the environment).

import { readFileSync, mkdirSync, writeFileSync, existsSync } from "node:fs";
import { join } from "node:path";

// ---------------------------------------------------------------------------
// Line solving: given one line's clue and its current cells (-1 unknown,
// 0 empty, 1 filled), compute the cells forced in every placement that
// agrees with the known cells. Forward/backward dynamic programming over
// block placements; a counting variant gives per-cell fill frequencies
// used to pick good branching cells.
// ---------------------------------------------------------------------------

const MAXN = 128; // lines are at most 70 cells; keep headroom
const fwd = new Uint8Array((MAXN + 1) * (MAXN + 1));
const bwd = new Uint8Array((MAXN + 1) * (MAXN + 1));
const fwdC = new Float64Array((MAXN + 1) * (MAXN + 1));
const bwdC = new Float64Array((MAXN + 1) * (MAXN + 1));
const prefEmpty = new Int32Array(MAXN + 1);
const prefFilled = new Int32Array(MAXN + 1);
const canFill = new Uint8Array(MAXN);
const canEmpty = new Uint8Array(MAXN);

// Fill fwd/bwd boolean tables and prefix sums for this line.
// fwd[j*W+i]: first j blocks fit inside the first i cells.
// bwd[j*W+i]: blocks j..k-1 fit inside cells [i, n).
// Returns false when no placement agrees with the known cells.
function lineDP(clue, cells, n) {
  const k = clue.length;
  const W = n + 1;
  for (let i = 0; i < n; i++) {
    prefEmpty[i + 1] = prefEmpty[i] + (cells[i] === 0 ? 1 : 0);
    prefFilled[i + 1] = prefFilled[i] + (cells[i] === 1 ? 1 : 0);
  }
  fwd[0] = 1;
  for (let i = 1; i <= n; i++) fwd[i] = fwd[i - 1] && cells[i - 1] !== 1 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fwd[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (fwd[base + i - 1] && cells[i - 1] !== 1) {
        v = 1; // cell i-1 stays empty
      } else if (i >= b && prefEmpty[i] - prefEmpty[i - b] === 0) {
        // block j-1 ends at i-1, occupying [i-b, i)
        if (i - b === 0) {
          if (fwd[prev]) v = 1;
        } else if (fwd[prev + i - b - 1] && cells[i - b - 1] !== 1) {
          v = 1; // cell i-b-1 is the separator
        }
      }
      fwd[base + i] = v;
    }
  }
  if (!fwd[k * W + n]) return false;

  bwd[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    bwd[k * W + i] = bwd[k * W + i + 1] && cells[i] !== 1 ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const b = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    bwd[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (bwd[base + i + 1] && cells[i] !== 1) {
        v = 1; // cell i stays empty
      } else if (i + b <= n && prefEmpty[i + b] - prefEmpty[i] === 0) {
        // block j starts at i, occupying [i, i+b)
        if (i + b === n) {
          if (bwd[next + n]) v = 1;
        } else if (bwd[next + i + b + 1] && cells[i + b] !== 1) {
          v = 1; // cell i+b is the separator
        }
      }
      bwd[base + i] = v;
    }
  }
  return true;
}

// out[i] = -1 (not forced), 0 or 1 (forced). Returns false on contradiction.
function solveLine(clue, cells, n, out) {
  const k = clue.length;
  const W = n + 1;
  if (!lineDP(clue, cells, n)) return false;
  for (let p = 0; p < n; p++) {
    canFill[p] = 0;
    canEmpty[p] = 0;
    if (cells[p] === 1) {
      canFill[p] = 1;
    } else if (cells[p] === 0) {
      canEmpty[p] = 1;
    } else {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + p] && bwd[j * W + p + 1]) {
          canEmpty[p] = 1;
          break;
        }
      }
      for (let j = 0; j < k && !canFill[p]; j++) {
        const b = clue[j];
        const sMin = Math.max(0, p - b + 1);
        const sMax = Math.min(p, n - b);
        for (let s = sMin; s <= sMax; s++) {
          if (prefEmpty[s + b] - prefEmpty[s] !== 0) continue;
          const e = s + b - 1;
          const preOk =
            s === 0 ? j === 0 : fwd[j * W + s - 1] && cells[s - 1] !== 1;
          if (!preOk) continue;
          const sufOk =
            e === n - 1
              ? j + 1 === k
              : bwd[(j + 1) * W + e + 2] && cells[e + 1] !== 1;
          if (sufOk) {
            canFill[p] = 1;
            break;
          }
        }
      }
    }
    if (!canFill[p] && !canEmpty[p]) return false;
    out[p] = canFill[p] && !canEmpty[p] ? 1 : !canFill[p] && canEmpty[p] ? 0 : -1;
  }
  return true;
}

// Counting DP, total only (cheap: used to scan all lines for the most
// constrained one). Returns the number of placements (0 = impossible).
function countPlacements(clue, cells, n) {
  const k = clue.length;
  const W = n + 1;
  for (let i = 0; i < n; i++) {
    prefEmpty[i + 1] = prefEmpty[i] + (cells[i] === 0 ? 1 : 0);
  }
  fwdC[0] = 1;
  for (let i = 1; i <= n; i++) {
    fwdC[i] = cells[i - 1] !== 1 ? fwdC[i - 1] : 0;
  }
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fwdC[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== 1) v += fwdC[base + i - 1];
      if (i >= b && prefEmpty[i] - prefEmpty[i - b] === 0) {
        if (i - b === 0) v += fwdC[prev];
        else if (cells[i - b - 1] !== 1) v += fwdC[prev + i - b - 1];
      }
      fwdC[base + i] = v;
    }
  }
  return fwdC[k * W + n];
}

// Counting DP: total placements + per-cell fill/empty placement counts.
// fill[p], empty[p] are Float64Array(n) written by this function.
// Returns the total number of placements (0 when the line is impossible).
function lineCounts(clue, cells, n, fill, empty) {
  const k = clue.length;
  const W = n + 1;
  for (let i = 0; i < n; i++) {
    prefEmpty[i + 1] = prefEmpty[i] + (cells[i] === 0 ? 1 : 0);
    prefFilled[i + 1] = prefFilled[i] + (cells[i] === 1 ? 1 : 0);
  }
  fwdC[0] = 1;
  for (let i = 1; i <= n; i++) {
    fwdC[i] = cells[i - 1] !== 1 ? fwdC[i - 1] : 0;
  }
  for (let j = 1; j <= k; j++) {
    const b = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fwdC[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== 1) v += fwdC[base + i - 1];
      if (i >= b && prefEmpty[i] - prefEmpty[i - b] === 0) {
        if (i - b === 0) v += fwdC[prev];
        else if (cells[i - b - 1] !== 1) v += fwdC[prev + i - b - 1];
      }
      fwdC[base + i] = v;
    }
  }
  const total = fwdC[k * W + n];
  if (total === 0) return 0;

  bwdC[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    bwdC[k * W + i] = cells[i] !== 1 ? bwdC[k * W + i + 1] : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const b = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    bwdC[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== 1) v += bwdC[base + i + 1];
      if (i + b <= n && prefEmpty[i + b] - prefEmpty[i] === 0) {
        if (i + b === n) v += bwdC[next + n];
        else if (cells[i + b] !== 1) v += bwdC[next + i + b + 1];
      }
      bwdC[base + i] = v;
    }
  }

  for (let p = 0; p < n; p++) {
    if (cells[p] === 1) {
      fill[p] = total;
      empty[p] = 0;
    } else if (cells[p] === 0) {
      fill[p] = 0;
      empty[p] = total;
    } else {
      let e = 0;
      for (let j = 0; j <= k; j++) e += fwdC[j * W + p] * bwdC[j * W + p + 1];
      let f = 0;
      for (let j = 0; j < k; j++) {
        const b = clue[j];
        const sMin = Math.max(0, p - b + 1);
        const sMax = Math.min(p, n - b);
        for (let s = sMin; s <= sMax; s++) {
          if (prefEmpty[s + b] - prefEmpty[s] !== 0) continue;
          const eEnd = s + b - 1;
          const pre =
            s === 0
              ? j === 0
                ? 1
                : 0
              : cells[s - 1] !== 1
                ? fwdC[j * W + s - 1]
                : 0;
          if (!pre) continue;
          const suf =
            eEnd === n - 1
              ? j + 1 === k
                ? 1
                : 0
              : cells[eEnd + 1] !== 1
                ? bwdC[(j + 1) * W + eEnd + 2]
                : 0;
          f += pre * suf;
        }
      }
      fill[p] = f;
      empty[p] = e;
    }
  }
  return total;
}

// Enumerate every placement of the line consistent with the known cells.
// Returns an array of Int8Array(n) placements, or null when there are more
// than `limit` of them. Requires lineDP to have just run on this line.
function enumeratePlacements(clue, cells, n, limit) {
  const k = clue.length;
  const W = n + 1;
  const out = [];
  const cur = new Int8Array(n); // 1 where a block sits, else 0
  // Minimum cells needed from block j onward (blocks + separators).
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) {
    minLen[j] = minLen[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  }
  function rec(j, pos) {
    if (out.length >= limit) return;
    // The cell just before pos is this branch's separator (for j > 0):
    // a known-filled cell there rules the whole branch out.
    if (j > 0 && cells[pos - 1] === 1) return;
    if (j === k) {
      // Remaining cells must all be non-filled (pos may run past n when
      // the last block ends exactly at the final cell: then nothing remains).
      if (pos >= n || prefFilled[n] - prefFilled[pos] === 0) out.push(cur.slice());
      return;
    }
    const b = clue[j];
    const lastStart = n - minLen[j];
    for (let s = pos; s <= lastStart; s++) {
      // Gap cells [pos, s) must be non-filled; a filled cell there rules
      // out this start and every later one (the gap only grows).
      if (prefFilled[s] - prefFilled[pos] !== 0) break;
      // Block cells must not cover a known-empty cell.
      if (prefEmpty[s + b] - prefEmpty[s] !== 0) continue;
      // Prefix feasibility: first j blocks fit before s with a separator.
      const preOk =
        s === 0 ? j === 0 : fwd[j * W + s - 1] && cells[s - 1] !== 1;
      if (!preOk) continue;
      // Suffix feasibility: remaining blocks fit after this block.
      const e = s + b - 1;
      const sufOk =
        e === n - 1
          ? j + 1 === k
          : bwd[(j + 1) * W + e + 2] && cells[e + 1] !== 1;
      if (!sufOk) continue;
      for (let t = s; t < s + b; t++) cur[t] = 1;
      rec(j + 1, s + b + 1);
      for (let t = s; t < s + b; t++) cur[t] = 0;
      if (out.length >= limit) return;
    }
  }
  rec(0, 0);
  return out.length >= limit ? null : out;
}

// ---------------------------------------------------------------------------
// Puzzle state + propagation
// ---------------------------------------------------------------------------

class Puzzle {
  constructor(w, h, rows, cols) {
    this.w = w;
    this.h = h;
    this.rows = rows;
    this.cols = cols;
    this.grid = new Int8Array(w * h).fill(-1);
    this.rowUnknown = new Int32Array(h).fill(w);
    this.colUnknown = new Int32Array(w).fill(h);
    this.rowDirty = new Uint8Array(h);
    this.colDirty = new Uint8Array(w);
    this.queue = [];
    this.lineCells = new Int8Array(Math.max(w, h));
    this.lineOut = new Int8Array(Math.max(w, h));
    this.fillCount = new Float64Array(Math.max(w, h));
    this.emptyCount = new Float64Array(Math.max(w, h));
    this.lineSolves = 0; // work counter (deterministic budget unit)
  }

  setCell(r, c, v) {
    const idx = r * this.w + c;
    const cur = this.grid[idx];
    if (cur === v) return true;
    if (cur !== -1) return false;
    this.grid[idx] = v;
    this.rowUnknown[r]--;
    this.colUnknown[c]--;
    if (!this.rowDirty[r]) {
      this.rowDirty[r] = 1;
      this.queue.push(r);
    }
    if (!this.colDirty[c]) {
      this.colDirty[c] = 1;
      this.queue.push(this.h + c);
    }
    return true;
  }

  // Copy one line's current cells into this.lineCells.
  readLine(isRow, idx) {
    const n = isRow ? this.w : this.h;
    if (isRow) {
      const base = idx * this.w;
      for (let i = 0; i < n; i++) this.lineCells[i] = this.grid[base + i];
    } else {
      for (let i = 0; i < n; i++) this.lineCells[i] = this.grid[i * this.w + idx];
    }
    return n;
  }

  // Apply a full placement to one line (0/1 for every cell).
  applyPlacement(isRow, idx, placement) {
    const n = isRow ? this.w : this.h;
    for (let i = 0; i < n; i++) {
      const r = isRow ? idx : i;
      const c = isRow ? i : idx;
      if (!this.setCell(r, c, placement[i])) return false;
    }
    return true;
  }

  processLine(id) {
    let clue, n, isRow;
    if (id < this.h) {
      clue = this.rows[id];
      isRow = true;
      n = this.readLine(true, id);
    } else {
      clue = this.cols[id - this.h];
      isRow = false;
      n = this.readLine(false, id - this.h);
    }
    this.lineSolves++;
    if (!solveLine(clue, this.lineCells, n, this.lineOut)) return false;
    for (let i = 0; i < n; i++) {
      const v = this.lineOut[i];
      if (v !== -1 && this.lineCells[i] === -1) {
        const r = isRow ? id : i;
        const c = isRow ? i : id - this.h;
        if (!this.setCell(r, c, v)) return false;
      }
    }
    return true;
  }

  propagate() {
    while (this.queue.length > 0) {
      const id = this.queue.pop();
      if (id < this.h) {
        if (!this.rowDirty[id]) continue;
        this.rowDirty[id] = 0;
      } else {
        if (!this.colDirty[id - this.h]) continue;
        this.colDirty[id - this.h] = 0;
      }
      if (!this.processLine(id)) return false;
    }
    return true;
  }

  markAllDirty() {
    for (let r = 0; r < this.h; r++) {
      this.rowDirty[r] = 1;
      this.queue.push(r);
    }
    for (let c = 0; c < this.w; c++) {
      this.colDirty[c] = 1;
      this.queue.push(this.h + c);
    }
  }

  unknownTotal() {
    let t = 0;
    for (let r = 0; r < this.h; r++) t += this.rowUnknown[r];
    return t;
  }

  // The line (row or column) with the fewest unknown cells (> 0).
  // Returns { isRow, idx } or null when solved.
  pickBranchLine() {
    let best = -1;
    let bestCount = 1e9;
    let bestIsRow = true;
    for (let r = 0; r < this.h; r++) {
      const u = this.rowUnknown[r];
      if (u > 0 && u < bestCount) {
        bestCount = u;
        best = r;
        bestIsRow = true;
      }
    }
    for (let c = 0; c < this.w; c++) {
      const u = this.colUnknown[c];
      if (u > 0 && u < bestCount) {
        bestCount = u;
        best = c;
        bestIsRow = false;
      }
    }
    if (best < 0) return null;
    return { isRow: bestIsRow, idx: best };
  }

  // The line with the fewest placements (counting DP), among lines that
  // still have unknown cells. Returns { isRow, idx, total } or null.
  pickMinPlacementLine() {
    let best = null;
    let bestTotal = Infinity;
    for (let r = 0; r < this.h; r++) {
      if (this.rowUnknown[r] === 0) continue;
      const n = this.readLine(true, r);
      const total = countPlacements(this.rows[r], this.lineCells, n);
      if (total > 0 && total < bestTotal) {
        bestTotal = total;
        best = { isRow: true, idx: r, total };
      }
    }
    for (let c = 0; c < this.w; c++) {
      if (this.colUnknown[c] === 0) continue;
      const n = this.readLine(false, c);
      const total = countPlacements(this.cols[c], this.lineCells, n);
      if (total > 0 && total < bestTotal) {
        bestTotal = total;
        best = { isRow: false, idx: c, total };
      }
    }
    return best;
  }

  clone() {
    const p = new Puzzle(this.w, this.h, this.rows, this.cols);
    p.grid.set(this.grid);
    p.rowUnknown.set(this.rowUnknown);
    p.colUnknown.set(this.colUnknown);
    p.lineSolves = this.lineSolves;
    return p;
  }

  adopt(other) {
    this.grid.set(other.grid);
    this.rowUnknown.set(other.rowUnknown);
    this.colUnknown.set(other.colUnknown);
    this.lineSolves = other.lineSolves;
  }
}

// Depth-first search with a work-based node budget (branch nodes).
// At each node, the line with the fewest placements is probed: every one
// of its placements is tried with full propagation, contradicting ones
// are dropped, and cells all survivors agree on are fixed. When probing
// fixes nothing new, the search branches over the surviving placements.
// Returns true when a full solution was found and adopted into `pz`.
const PROBE_LIMIT = 128;

function search(pz, budget) {
  for (;;) {
    if (!pz.propagate()) return false;
    if (pz.unknownTotal() === 0) return true;
    if (budget.nodes <= 0) return false;
    const line = pz.pickMinPlacementLine();
    if (line === null) return true;
    const clue = line.isRow ? pz.rows[line.idx] : pz.cols[line.idx];

    // 1. Cell probing on this line: try both values of each unknown cell
    // with full propagation; a value that contradicts fixes the other.
    {
      const n = pz.readLine(line.isRow, line.idx);
      const positions = [];
      for (let p = 0; p < n; p++) {
        if (pz.lineCells[p] === -1) positions.push(p);
      }
      let fixed = 0;
      let dead = false;
      for (const p of positions) {
        const r = line.isRow ? line.idx : p;
        const c = line.isRow ? p : line.idx;
        if (pz.grid[r * pz.w + c] !== -1) continue;
        budget.nodes--;
        const ch1 = pz.clone();
        const ok1 = ch1.setCell(r, c, 1) && ch1.propagate();
        budget.nodes--;
        const ch0 = pz.clone();
        const ok0 = ch0.setCell(r, c, 0) && ch0.propagate();
        if (!ok1 && !ok0) {
          dead = true;
          break;
        }
        if (!ok1) {
          if (pz.setCell(r, c, 0)) fixed++;
        } else if (!ok0) {
          if (pz.setCell(r, c, 1)) fixed++;
        }
        if (budget.nodes <= 0) return false;
      }
      if (dead) return false;
      if (fixed > 0) continue;
    }

    // 2. Placement probing when the line has few placements.
    if (line.total <= PROBE_LIMIT) {
      const n = pz.readLine(line.isRow, line.idx);
      if (!lineDP(clue, pz.lineCells, n)) return false;
      const placements = enumeratePlacements(clue, pz.lineCells, n, PROBE_LIMIT + 1);
      if (placements !== null && placements.length > 0) {
        const survivors = [];
        for (const pl of placements) {
          const child = pz.clone();
          if (!child.applyPlacement(line.isRow, line.idx, pl)) continue;
          if (child.propagate()) survivors.push(child);
        }
        if (survivors.length === 0) return false;
        if (survivors.length === 1) {
          pz.adopt(survivors[0]);
          continue;
        }
        // Fix every cell all survivors agree on (and the parent lacks).
        let changed = 0;
        const g0 = survivors[0].grid;
        const size = pz.w * pz.h;
        for (let i = 0; i < size; i++) {
          if (pz.grid[i] !== -1) continue;
          const v = g0[i];
          let agree = true;
          for (let s = 1; s < survivors.length; s++) {
            if (survivors[s].grid[i] !== v) {
              agree = false;
              break;
            }
          }
          if (agree && v !== -1) {
            const r = Math.floor(i / pz.w);
            const c = i % pz.w;
            if (pz.setCell(r, c, v)) changed++;
          }
        }
        if (changed > 0) continue;
        // Probing fixed nothing new: branch over the survivors.
        budget.nodes--;
        for (const child of survivors) {
          if (search(child, budget)) {
            pz.adopt(child);
            return true;
          }
          if (budget.nodes <= 0) return false;
        }
        return false;
      }
    }

    // Too many placements to probe: branch on the most balanced unknown
    // cell of this line; try the majority value first.
    const n = pz.readLine(line.isRow, line.idx);
    const total = lineCounts(clue, pz.lineCells, n, pz.fillCount, pz.emptyCount);
    if (total === 0) return false;
    let bestP = -1;
    let bestScore = Infinity;
    let bestVal = 1;
    for (let p = 0; p < n; p++) {
      if (pz.lineCells[p] !== -1) continue;
      const f = pz.fillCount[p];
      const e = pz.emptyCount[p];
      const score = Math.abs(f - e) / total; // 0 = perfectly balanced
      if (score < bestScore) {
        bestScore = score;
        bestP = p;
        bestVal = f >= e ? 1 : 0;
      }
    }
    if (bestP < 0) return false;
    budget.nodes--;
    const r = line.isRow ? line.idx : bestP;
    const c = line.isRow ? bestP : line.idx;
    for (let t = 0; t < 2; t++) {
      const v = t === 0 ? bestVal : 1 - bestVal;
      const child = pz.clone();
      if (!child.setCell(r, c, v)) continue;
      if (search(child, budget)) {
        pz.adopt(child);
        return true;
      }
      if (budget.nodes <= 0) return false;
    }
    return false;
  }
}

// ---------------------------------------------------------------------------
// Parsing and output
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split("\n").map((l) => l.trim());
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  for (let r = 0; r < h; r++) {
    const s = lines[1 + r] || "0";
    rows.push(s === "0" ? [] : s.split(/\s+/).map(Number));
  }
  for (let c = 0; c < w; c++) {
    const s = lines[1 + h + c] || "0";
    cols.push(s === "0" ? [] : s.split(/\s+/).map(Number));
  }
  return { w, h, rows, cols };
}

function renderGrid(pz) {
  const out = [];
  for (let r = 0; r < pz.h; r++) {
    let line = "";
    const base = r * pz.w;
    for (let c = 0; c < pz.w; c++) {
      const v = pz.grid[base + c];
      line += v === 1 ? "#" : ".";
    }
    out.push(line);
  }
  return out.join("\n") + "\n";
}

function solveOne(p, budget) {
  const pz = new Puzzle(p.w, p.h, p.rows, p.cols);
  pz.markAllDirty();
  // Work budget scales with puzzle size only (never the clock).
  // `budget` is shared across the whole run (see main): a puzzle gets at
  // most PER_PUZZLE_CAP units, and the run stops searching once the
  // shared budget is spent, so the whole set stays inside the wall.
  const cap = Math.min(PER_PUZZLE_CAP, budget.nodes);
  const local = { nodes: cap };
  const ok = search(pz, local);
  budget.nodes -= cap - local.nodes;
  if (ok) return pz;
  // Search exhausted its budget: still emit a well-formed grid (unknowns
  // as empty). It scores 0, but the instance stays answered.
  return pz;
}

// Total work budget for the whole run, in search node units, shared by
// all 10 puzzles; and the most any single puzzle may spend.
const TOTAL_BUDGET = 25000;
const PER_PUZZLE_CAP = 3000;

function main() {
  // Input/output locations: explicit argv first (local testing), then the
  // process driver's stand-ins for the /input and /output mounts
  // (MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR, as the house baseline reads
  // them), then the sandbox mounts themselves.
  const inputDir =
    process.argv[2] || process.env.MAKEFUN_INPUT_DIR || "/input";
  const outputDir =
    process.argv[3] || process.env.MAKEFUN_OUTPUT_DIR || "/output";
  const budget = { nodes: TOTAL_BUDGET };
  for (let i = 1; i <= 10; i++) {
    const id = "i" + String(i).padStart(3, "0");
    const inFile = join(inputDir, id, "puzzle.txt");
    if (!existsSync(inFile)) continue;
    const puzzle = parsePuzzle(readFileSync(inFile, "utf8"));
    const solved = solveOne(puzzle, budget);
    const outDir = join(outputDir, id);
    mkdirSync(outDir, { recursive: true });
    writeFileSync(join(outDir, "solution.txt"), renderGrid(solved), "utf8");
  }
}

main();
