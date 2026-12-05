// Semi-hyperbolic color codes: construction, distance bounds and exact distance.
//
// A code is given by `tab`, the generator permutations of a smooth quotient G
// of a triangle group (tab[3 * g + x] = g.x for x in {a, b, c}; element 0 is
// the identity), and a side length L.  Base triangle g is adjacent to g.x
// across its side x; each base triangle is cut into L^2 small triangles, which
// are the qubits; the fine vertices are the checks, colored (i0 - i1) mod 3.
//
// For a color C the restricted lattice R_C has the fine vertices of the other
// two colors as vertices and one edge per pair of qubits adjacent across a
// C-edge; its dual is the shrunk lattice S_C.  The two bounds are
//   dres    = median over colors of the shortest nontrivial cycle of R_C,
//   dstring = 2 * min over colors of the shortest nontrivial cycle of S_C,
// and where they differ `cyc` enumerates the short nontrivial cycles of R_C
// and completes each to the lightest logical operator above it.
//
// Runs as a web worker (see the bottom of the file) and under node.
"use strict";

const INF = 1000000000;
const SIDE = [2, 0, 1];   // barycentric coordinate m is zero on side SIDE[m]

class Timeout extends Error {}

// ---------------------------------------------------------------- the code

function buildCode(tab, L) {
  const N = tab.length / 3, L1 = L + 1;
  const pts = [], pidx = new Int32Array(L1 * L1).fill(-1);
  for (let i0 = 0; i0 <= L; i0++) for (let i1 = 0; i1 <= L - i0; i1++) {
    pidx[i0 * L1 + i1] = pts.length;
    pts.push([i0, i1, L - i0 - i1]);
  }
  const P = pts.length, par = new Int32Array(N * P);
  for (let i = 0; i < N * P; i++) par[i] = i;
  const find = x => {
    let r = x;
    while (par[r] !== r) r = par[r];
    while (par[x] !== r) { const y = par[x]; par[x] = r; x = y; }
    return r;
  };
  for (let k = 0; k < P; k++) for (let m = 0; m < 3; m++) if (pts[k][m] === 0) {
    const x = SIDE[m];
    for (let g = 0; g < N; g++) {
      const a = find(g * P + k), b = find(tab[3 * g + x] * P + k);
      if (a !== b) par[b] = a;
    }
  }
  const vid = new Int32Array(N * P).fill(-1), vcol = [];
  const vertex = (g, i0, i1) => {
    const r = find(g * P + pidx[i0 * L1 + i1]);
    if (vid[r] < 0) { vid[r] = vcol.length; vcol.push((((i0 - i1) % 3) + 3) % 3); }
    return vid[r];
  };
  const ups = [], downs = [], uidx = new Int32Array(L1 * L1).fill(-1), didx = new Int32Array(L1 * L1).fill(-1);
  for (let i0 = 0; i0 < L; i0++) for (let i1 = 0; i1 < L - i0; i1++) {
    uidx[i0 * L1 + i1] = ups.length;
    ups.push([i0, i1, L - 1 - i0 - i1]);
  }
  for (let i0 = 0; i0 < L - 1; i0++) for (let i1 = 0; i1 < L - 1 - i0; i1++) {
    didx[i0 * L1 + i1] = ups.length + downs.length;
    downs.push([i0, i1, L - 2 - i0 - i1]);
  }
  const per = L * L, n = N * per;
  const tri = new Int32Array(3 * n);   // tri[3q + c]: the fine vertex of color c of qubit q
  const nb = new Int32Array(3 * n);    // nb[3q + c]: the qubit across the side opposite that vertex
  const v = [0, 0, 0];
  for (let g = 0; g < N; g++) {
    for (let j = 0; j < ups.length; j++) {
      const p = ups[j], q = g * per + j;
      for (let m = 0; m < 3; m++) {
        v[0] = p[0]; v[1] = p[1]; v[2] = p[2]; v[m]++;
        const c = (((v[0] - v[1]) % 3) + 3) % 3;
        tri[3 * q + c] = vertex(g, v[0], v[1]);
        if (p[m] >= 1) {
          v[m] -= 2;
          nb[3 * q + c] = g * per + didx[v[0] * L1 + v[1]];
        } else nb[3 * q + c] = tab[3 * g + SIDE[m]] * per + j;
      }
    }
    for (let j = 0; j < downs.length; j++) {
      const p = downs[j], q = g * per + ups.length + j;
      for (let m = 0; m < 3; m++) {
        v[0] = p[0] + 1; v[1] = p[1] + 1; v[2] = p[2] + 1; v[m]--;   // the vertex missing e_m
        const c = (((v[0] - v[1]) % 3) + 3) % 3;
        tri[3 * q + c] = vertex(g, v[0], v[1]);
        v[0] = p[0]; v[1] = p[1]; v[2] = p[2]; v[m]++;
        nb[3 * q + c] = g * per + uidx[v[0] * L1 + v[1]];
      }
    }
  }
  const nv = vcol.length, b1 = 2 - (nv - 3 * n / 2 + n);
  const code = { n, per, L, tri, nb, nv, vcol, b1, k: 2 * b1, cache: {} };
  signatures(code);
  code.dist = new Int32Array(nv);
  code.seen = new Int32Array(nv);
  code.stamp = 0;
  code.queue = new Int32Array(nv);
  code.pre = new Uint32Array(nv * code.W);
  return code;
}

// Exact H^1 coordinates of every edge of the triangulation, by tree-cotree.
// Edge (q, c) is the side of qubit q opposite its color-c vertex, with id
// 3 * min(q, nb) + c; sigOff[id] is the offset of its row of W words in sig.
function signatures(code) {
  const { n, nv, tri, nb, b1 } = code;
  const deg = new Int32Array(nv + 1);
  for (let q = 0; q < n; q++) for (let c = 0; c < 3; c++) if (q <= nb[3 * q + c])
    for (let x = 0; x < 3; x++) if (x !== c) deg[tri[3 * q + x] + 1]++;
  for (let i = 0; i < nv; i++) deg[i + 1] += deg[i];
  const fill = deg.slice(0, nv), adjv = new Int32Array(deg[nv]), adje = new Int32Array(deg[nv]);
  for (let q = 0; q < n; q++) for (let c = 0; c < 3; c++) if (q <= nb[3 * q + c]) {
    const u = tri[3 * q + (c === 0 ? 1 : 0)], w = tri[3 * q + (c === 2 ? 1 : 2)], e = 3 * q + c;
    adjv[fill[u]] = w; adje[fill[u]++] = e;
    adjv[fill[w]] = u; adje[fill[w]++] = e;
  }
  const intree = new Uint8Array(3 * n), seenV = new Uint8Array(nv), queue = new Int32Array(Math.max(nv, n));
  let qh = 0, qt = 0, count = 1;
  seenV[0] = 1; queue[qt++] = 0;
  while (qh < qt) {
    const u = queue[qh++];
    for (let p = deg[u]; p < deg[u + 1]; p++) {
      const w = adjv[p];
      if (!seenV[w]) { seenV[w] = 1; intree[adje[p]] = 1; queue[qt++] = w; count++; }
    }
  }
  if (count !== nv) throw new Error("surface not connected");
  const eid = (q, c) => 3 * Math.min(q, nb[3 * q + c]) + c;
  const parentEdge = new Int32Array(n).fill(-1), order = new Int32Array(n), seenQ = new Uint8Array(n);
  const cotree = new Uint8Array(3 * n);
  qh = 0; qt = 0; seenQ[0] = 1; queue[qt++] = 0;
  let no = 0;
  while (qh < qt) {
    const q = queue[qh++];
    order[no++] = q;
    for (let c = 0; c < 3; c++) {
      const e = eid(q, c), q2 = nb[3 * q + c];
      if (intree[e] || seenQ[q2]) continue;
      seenQ[q2] = 1; parentEdge[q2] = e; cotree[e] = 1; queue[qt++] = q2;
    }
  }
  if (no !== n) throw new Error("surface not connected");
  const W = Math.max(1, Math.ceil(b1 / 32)), rows = 1 + b1 + n;
  if (rows * W > 4e8) throw new Error("this code is too large to compute in the browser");
  const sig = new Uint32Array(rows * W), sigOff = new Int32Array(3 * n);   // row 0 stays zero
  let k = 0, row = 1;
  for (let q = 0; q < n; q++) for (let c = 0; c < 3; c++) if (q <= nb[3 * q + c]) {
    const e = 3 * q + c;
    if (intree[e]) continue;
    sigOff[e] = row * W;
    if (!cotree[e]) { sig[row * W + (k >> 5)] = (1 << (k & 31)) >>> 0; k++; }
    row++;
  }
  if (k !== b1) throw new Error("wrong number of generators: " + k + " for b1 = " + b1);
  for (let i = n - 1; i >= 0; i--) {
    const q = order[i], pe = parentEdge[q];
    if (pe < 0) continue;
    const o = sigOff[pe];
    for (let c = 0; c < 3; c++) {
      const e = eid(q, c);
      if (e === pe) continue;
      const s = sigOff[e];
      if (s) for (let j = 0; j < W; j++) sig[o + j] ^= sig[s + j];
    }
  }
  code.W = W; code.sig = sig; code.sigOff = sigOff;
}

// Edges of R_C, one per pair of qubits {q1, q2 = nb[q1][C]}: u, v are its ends
// in R_C, c1, c2 the C-colored apexes of the two qubits (its ends in S_C).
function restricted(code, C) {
  if (code.cache["r" + C]) return code.cache["r" + C];
  const { n, tri, nb } = code, A = C === 0 ? 1 : 0, B = C === 2 ? 1 : 2;
  let ne = 0;
  for (let q = 0; q < n; q++) if (q <= nb[3 * q + C]) ne++;
  const eu = new Int32Array(ne), ev = new Int32Array(ne), q1 = new Int32Array(ne), q2 = new Int32Array(ne);
  const c1 = new Int32Array(ne), c2 = new Int32Array(ne);
  let i = 0;
  for (let q = 0; q < n; q++) {
    const r = nb[3 * q + C];
    if (q > r) continue;
    eu[i] = tri[3 * q + A]; ev[i] = tri[3 * q + B]; q1[i] = q; q2[i] = r;
    c1[i] = tri[3 * q + C]; c2[i] = tri[3 * r + C];
    i++;
  }
  return code.cache["r" + C] = { ne, eu, ev, q1, q2, c1, c2, A, B };
}

// Adjacency of R_C ("R") or S_C ("S").  The class of an edge is the sum of the
// two rows of sig at sa and sb (an S_C edge c1 - c2 is homologous to the path
// c1 - u - c2 of two edges of the triangulation).
function graph(code, C, kind) {
  const key = kind + C;
  if (code.cache[key]) return code.cache[key];
  const { nv, nb, sigOff } = code, R = restricted(code, C);
  const x = kind === "R" ? R.eu : R.c1, y = kind === "R" ? R.ev : R.c2;
  const off = new Int32Array(nv + 1);
  for (let i = 0; i < R.ne; i++) { off[x[i] + 1]++; off[y[i] + 1]++; }
  for (let i = 0; i < nv; i++) off[i + 1] += off[i];
  const fill = off.slice(0, nv), m = off[nv];
  const adjv = new Int32Array(m), adje = new Int32Array(m), sa = new Int32Array(m), sb = new Int32Array(m);
  const eid = (q, c) => 3 * Math.min(q, nb[3 * q + c]) + c;
  for (let i = 0; i < R.ne; i++) {
    const a = kind === "R" ? sigOff[eid(R.q1[i], C)] : sigOff[eid(R.q1[i], R.B)];
    const b = kind === "R" ? 0 : sigOff[eid(R.q2[i], R.B)];
    let p = fill[x[i]]++;
    adjv[p] = y[i]; adje[p] = i; sa[p] = a; sb[p] = b;
    p = fill[y[i]]++;
    adjv[p] = x[i]; adje[p] = i; sa[p] = a; sb[p] = b;
  }
  return code.cache[key] = { off, adjv, adje, sa, sb };
}

// Fine vertices of the graph that meet base triangle 0 (orbit representatives).
function baseVertices(code, C, kind) {
  const cols = kind === "S" ? [C] : [0, 1, 2].filter(c => c !== C), out = new Set();
  for (let q = 0; q < code.per; q++) for (const c of cols) out.add(code.tri[3 * q + c]);
  return [...out].sort((a, b) => a - b);
}

// Shortest homologically nontrivial cycle of R_C or S_C.  With `want`, also
// returns the edges of one such cycle.
function systole(code, C, kind, want) {
  const G = graph(code, C, kind), { off, adjv, adje, sa, sb } = G;
  const { W, sig, dist, seen, queue, pre } = code;
  const parV = want ? new Int32Array(code.nv) : null, parE = want ? new Int32Array(code.nv) : null;
  let best = INF, cycle = null;
  for (const r of baseVertices(code, C, kind)) {
    const stamp = ++code.stamp;
    let qh = 0, qt = 0;
    seen[r] = stamp; dist[r] = 0; queue[qt++] = r;
    for (let i = 0; i < W; i++) pre[r * W + i] = 0;
    if (want) parV[r] = -1;
    while (qh < qt) {
      const u = queue[qh++], du = dist[u];
      if (2 * du + 1 >= best) break;
      for (let p = off[u]; p < off[u + 1]; p++) {
        const w = adjv[p], a = sa[p], b = sb[p];
        if (seen[w] !== stamp) {
          seen[w] = stamp; dist[w] = du + 1; queue[qt++] = w;
          for (let i = 0; i < W; i++) pre[w * W + i] = pre[u * W + i] ^ sig[a + i] ^ sig[b + i];
          if (want) { parV[w] = u; parE[w] = adje[p]; }
          continue;
        }
        const len = du + dist[w] + 1;
        if (len >= best) continue;
        let differ = false;
        for (let i = 0; i < W; i++) if (pre[w * W + i] ^ pre[u * W + i] ^ sig[a + i] ^ sig[b + i]) { differ = true; break; }
        if (!differ) continue;
        best = len;
        if (want) {
          cycle = [adje[p]];
          for (let z of [u, w]) while (parV[z] >= 0) { cycle.push(parE[z]); z = parV[z]; }
        }
      }
    }
  }
  return want ? { length: best, cycle } : best;
}

// Shortest cycle of R_C, trivial or not.
function girth(code, C) {
  const { off, adjv, adje } = graph(code, C, "R"), { dist, seen, queue } = code;
  const pe = new Int32Array(code.nv);
  let best = INF;
  for (const r of baseVertices(code, C, "R")) {
    const stamp = ++code.stamp;
    let qh = 0, qt = 0;
    seen[r] = stamp; dist[r] = 0; pe[r] = -1; queue[qt++] = r;
    while (qh < qt) {
      const u = queue[qh++];
      if (2 * dist[u] + 1 >= best) break;
      for (let p = off[u]; p < off[u + 1]; p++) {
        if (adje[p] === pe[u]) continue;
        const w = adjv[p];
        if (seen[w] !== stamp) { seen[w] = stamp; dist[w] = dist[u] + 1; pe[w] = adje[p]; queue[qt++] = w; }
        else best = Math.min(best, dist[u] + dist[w] + 1);
      }
    }
  }
  return best;
}

// A logical of weight 2 * systole(S_C): both qubits of every edge of a
// shortest nontrivial cycle of S_C.
function stringLogical(code, C) {
  const R = restricted(code, C), { cycle } = systole(code, C, "S", true);
  const odd = new Map();
  for (const e of cycle) odd.set(e, !odd.get(e));
  const x = new Set();
  for (const [e, on] of odd) if (on) { x.add(R.q1[e]); x.add(R.q2[e]); }
  return [...x].sort((a, b) => a - b);
}

// ---------------------------------------------------------------- exact solver
// Enumerates every simple, homologically nontrivial cycle gamma of R_C of
// length <= w through an orbit-representative start edge, and evaluates the
// weight of the lightest logical above it, |gamma| + 2 * tjoin(gamma), where
// the T-join pairs up the odd components of gamma in S_C.  When the budget
// left over is at least the girth it also adds every second simple cycle that
// can be linked to gamma within the budget.  Pruning is exact: a partial walk
// s -> v of length j is kept only if j + r <= limit, r being the length of the
// shortest v -> s walk that closes it to a nontrivial cycle.
// Returns { weight, edges }: the least weight <= w found and the cycle (edges
// of R_C) it sits above, or null.

function cyc(code, C, w, girthC, deadline) {
  const R = restricted(code, C), { ne, eu, ev } = R, ec1 = R.c1, ec2 = R.c2;
  const nv = code.nv, Wd = code.W, sig = code.sig;
  const esig = new Int32Array(ne);
  for (let i = 0; i < ne; i++) esig[i] = code.sigOff[3 * R.q1[i] + C];
  const edgeOf = new Int32Array(code.n);
  for (let i = 0; i < ne; i++) { edgeOf[R.q1[i]] = i; edgeOf[R.q2[i]] = i; }
  const startSet = new Set();
  for (let q = 0; q < code.per; q++) startSet.add(edgeOf[q]);
  const starts = [...startSet].sort((a, b) => a - b);

  const roff = new Int32Array(nv + 2), soff = new Int32Array(nv + 2);
  for (let i = 0; i < ne; i++) { roff[eu[i] + 1]++; roff[ev[i] + 1]++; soff[ec1[i] + 1]++; soff[ec2[i] + 1]++; }
  for (let i = 0; i < nv; i++) { roff[i + 1] += roff[i]; soff[i + 1] += soff[i]; }
  const radjv = new Int32Array(2 * ne), radje = new Int32Array(2 * ne);
  const sadjv = new Int32Array(2 * ne), sadje = new Int32Array(2 * ne);
  const rp = roff.slice(0, nv), sp = soff.slice(0, nv);
  for (let i = 0; i < ne; i++) {
    radjv[rp[eu[i]]] = ev[i]; radje[rp[eu[i]]++] = i; radjv[rp[ev[i]]] = eu[i]; radje[rp[ev[i]]++] = i;
    sadjv[sp[ec1[i]]] = ec2[i]; sadje[sp[ec1[i]]++] = i; sadjv[sp[ec2[i]]] = ec1[i]; sadje[sp[ec2[i]]++] = i;
  }
  const estamp = new Int32Array(ne), dS = new Int32Array(nv), dSstamp = new Int32Array(nv), dSq = new Int32Array(nv);
  const onpath = new Uint8Array(nv), onpath2 = new Uint8Array(nv);
  const d0 = new Int32Array(nv), d1 = new Int32Array(nv), pre = new Uint32Array(nv * Wd);
  const pe = new Int32Array(512), sg = new Uint32Array(520 * Wd), comb = new Int32Array(1024);
  const ufp = new Int32Array(nv), ufstamp = new Int32Array(nv), ufcnt = new Int32Array(nv);
  const bfd = new Int32Array(nv), bfstamp = new Int32Array(nv), bfq = new Int32Array(nv), bq = new Int32Array(nv);
  const touched = new Int32Array(1024), odd = new Int32Array(16), D = new Int32Array(256);
  let ecur = 0, dScur = 0, stamp = 0, bstamp = 0, lim = w, sVtx = 0, e0 = 0, best = INF, nodes = 0;
  let extBest = INF, extEll = 0, extS = 0, extE0 = 0, extMax = 0, extList = null, bestList = null;

  const uf = x => {
    if (ufstamp[x] !== stamp) { ufstamp[x] = stamp; ufp[x] = x; ufcnt[x] = 0; return x; }
    while (ufp[x] !== x) { ufp[x] = ufp[ufp[x]]; x = ufp[x]; }
    return x;
  };

  const matchrec = (m, used, cap) => {
    let a = 0;
    while (a < m && (used >> a & 1)) a++;
    if (a === m) return 0;
    let bestv = INF;
    for (let b = a + 1; b < m; b++) if (!(used >> b & 1) && D[16 * a + b] <= cap) {
      const sub = matchrec(m, used | 1 << a | 1 << b, cap - D[16 * a + b]);
      if (sub < INF && D[16 * a + b] + sub < bestv) bestv = D[16 * a + b] + sub;
    }
    return bestv;
  };

  // exact cost of the best completion of the cycle list[0..ell-1], or INF if > lim
  const evaluate = (list, ell) => {
    stamp++;
    let nt = 0;
    for (let i = 0; i < ell; i++) {
      const a = ec1[list[i]], b = ec2[list[i]];
      if (ufstamp[a] !== stamp) touched[nt++] = a;
      const ra = uf(a);
      if (ufstamp[b] !== stamp) touched[nt++] = b;
      const rb = uf(b);
      if (ra !== rb) ufp[rb] = ra;
    }
    for (let i = 0; i < ell; i++) ufcnt[uf(ec1[list[i]])]++;
    let m = 0;
    for (let i = 0; i < nt; i++) {
      const x = touched[i];
      if (uf(x) === x && (ufcnt[x] & 1)) { if (m < 16) odd[m] = x; m++; }
    }
    if (ell + m > lim) return INF;
    if (m === 0) return ell;
    if (m > 16) return INF;
    const cap = (lim - ell) >> 1;
    for (let i = 0; i < m; i++) for (let j = 0; j < m; j++) D[16 * i + j] = INF;
    for (let i = 0; i < m; i++) {
      bstamp++;
      let qh = 0, qt = 0;
      for (let k = 0; k < nt; k++) if (uf(touched[k]) === odd[i]) {
        bfstamp[touched[k]] = bstamp; bfd[touched[k]] = 0; bfq[qt++] = touched[k];
      }
      while (qh < qt) {
        const v = bfq[qh++], dv = bfd[v];
        if (dv >= cap) continue;
        for (let p = soff[v]; p < soff[v + 1]; p++) {
          const u = sadjv[p];
          if (bfstamp[u] === bstamp) continue;
          if (ufstamp[u] === stamp) {
            const r = uf(u);
            for (let j = 0; j < m; j++) if (odd[j] === r && j !== i && dv + 1 < D[16 * i + j]) D[16 * i + j] = dv + 1;
            for (let k = 0; k < nt; k++) if (bfstamp[touched[k]] !== bstamp && uf(touched[k]) === r) {
              bfstamp[touched[k]] = bstamp; bfd[touched[k]] = dv + 1; bfq[qt++] = touched[k];
            }
          } else { bfstamp[u] = bstamp; bfd[u] = dv + 1; bfq[qt++] = u; }
        }
      }
    }
    const t = matchrec(m, 0, cap);
    return t >= INF ? INF : ell + 2 * t;
  };

  // gamma = gamma1 (pe[0..ell-1]) plus a second, edge-disjoint simple cycle
  // gamma2, which has an edge with an apex within S_C distance
  // (lim - ell - |gamma2|) / 2 of an apex of gamma1.
  const dfs2 = (v, depth) => {
    for (let p = roff[v]; p < roff[v + 1]; p++) {
      const e = radje[p], u = radjv[p];
      if (e === comb[extEll + depth - 1] || estamp[e] === ecur) continue;
      if (u === extS) {
        if (e === extE0) continue;
        comb[extEll + depth] = e;
        const c = evaluate(comb, extEll + depth + 1);
        if (c < extBest) { extBest = c; extList = comb.slice(0, extEll + depth + 1); }
        continue;
      }
      if (onpath2[u] || depth + 2 > extMax) continue;
      onpath2[u] = 1; comb[extEll + depth] = e;
      dfs2(u, depth + 1);
      onpath2[u] = 0;
    }
  };

  const extended = ell => {
    const rmax = Math.trunc((lim - ell - girthC) / 2);
    if (lim - ell - girthC < 0) return INF;
    ecur++; dScur++;
    let qh = 0, qt = 0;
    for (let i = 0; i < ell; i++) {
      comb[i] = pe[i]; estamp[pe[i]] = ecur;
      for (const z of [ec1[pe[i]], ec2[pe[i]]]) if (dSstamp[z] !== dScur) { dSstamp[z] = dScur; dS[z] = 0; dSq[qt++] = z; }
    }
    extBest = INF; extEll = ell;
    while (qh < qt) {
      const z = dSq[qh++], dz = dS[z];
      for (let p = soff[z]; p < soff[z + 1]; p++) {
        const u = sadjv[p], e = sadje[p];
        if (dz < rmax && dSstamp[u] !== dScur) { dSstamp[u] = dScur; dS[u] = dz + 1; dSq[qt++] = u; }
        if (estamp[e] === ecur) continue;
        extMax = lim - ell - 2 * dz;
        if (extMax < girthC) continue;
        extS = eu[e]; extE0 = e; comb[ell] = e;
        onpath2[eu[e]] = 1; onpath2[ev[e]] = 1;
        dfs2(ev[e], 1);
        onpath2[eu[e]] = 0; onpath2[ev[e]] = 0;
      }
    }
    return extBest;
  };

  const dfs = (v, depth) => {
    if ((++nodes & 8191) === 0 && Date.now() > deadline) throw new Timeout();
    const cur = depth * Wd, nx = cur + Wd, last = pe[depth - 1];
    for (let p = roff[v]; p < roff[v + 1]; p++) {
      const e = radje[p], u = radjv[p];
      if (e === last) continue;
      const es = esig[e];
      let zero = true;
      for (let i = 0; i < Wd; i++) { const x = sg[cur + i] ^ sig[es + i]; sg[nx + i] = x; if (x) zero = false; }
      if (u === sVtx) {
        if (e === e0 || depth + 1 > lim || zero) continue;
        pe[depth] = e;
        let c = evaluate(pe, depth + 1), list = null;
        if (lim - (depth + 1) >= girthC) { const c2 = extended(depth + 1); if (c2 < c) { c = c2; list = extList; } }
        if (c <= lim) { best = c; bestList = list || pe.slice(0, depth + 1); lim = c - 2; }
        continue;
      }
      if (onpath[u]) continue;
      let same = true;
      for (let i = 0; i < Wd; i++) if (sg[nx + i] !== pre[u * Wd + i]) { same = false; break; }
      if (depth + 1 + (same ? d1[u] : d0[u]) > lim) continue;
      onpath[u] = 1; pe[depth] = e;
      dfs(u, depth + 1);
      onpath[u] = 0;
    }
  };

  // d0: distance from s; d1: shortest walk from s in a class other than the tree path's
  const differs = (v, u, es) => {
    for (let i = 0; i < Wd; i++) if ((pre[v * Wd + i] ^ sig[es + i]) !== pre[u * Wd + i]) return true;
    return false;
  };
  const bfs = s => {
    d0.fill(INF); d1.fill(INF);
    let qh = 0, qt = 0;
    d0[s] = 0; bq[qt++] = s;
    for (let i = 0; i < Wd; i++) pre[s * Wd + i] = 0;
    while (qh < qt) {
      const v = bq[qh++];
      for (let p = roff[v]; p < roff[v + 1]; p++) {
        const u = radjv[p];
        if (d0[u] !== INF) continue;
        d0[u] = d0[v] + 1;
        const es = esig[radje[p]];
        for (let i = 0; i < Wd; i++) pre[u * Wd + i] = pre[v * Wd + i] ^ sig[es + i];
        bq[qt++] = u;
      }
    }
    for (let v = 0; v < nv; v++) if (d0[v] < INF) for (let p = roff[v]; p < roff[v + 1]; p++) {
      const u = radjv[p];
      if (d0[v] + 1 < d1[u] && differs(v, u, esig[radje[p]])) d1[u] = d0[v] + 1;
    }
    for (let changed = true; changed;) {
      changed = false;
      for (let v = 0; v < nv; v++) if (d1[v] < INF) for (let p = roff[v]; p < roff[v + 1]; p++) {
        const u = radjv[p];
        if (d1[v] + 1 >= d1[u]) continue;
        if (!differs(v, u, esig[radje[p]])) { d1[u] = d1[v] + 1; changed = true; }
      }
    }
  };

  for (const start of starts) {
    if (Date.now() > deadline) throw new Timeout();
    e0 = start; sVtx = eu[e0];
    const v0 = ev[e0];
    bfs(sVtx);
    if (v0 === sVtx) continue;
    let same = true;
    for (let i = 0; i < Wd; i++) { sg[Wd + i] = sig[esig[e0] + i]; if (sg[Wd + i] !== pre[v0 * Wd + i]) same = false; }
    pe[0] = e0; onpath[sVtx] = 1; onpath[v0] = 1;
    if (1 + (same ? d1[v0] : d0[v0]) <= lim) dfs(v0, 1);
    onpath[sVtx] = 0; onpath[v0] = 0;
  }
  return best < INF ? { weight: best, edges: Array.from(bestList) } : null;
}

// The lightest logical above a cycle of R_C, as a list of qubits, or null.
//
// Each edge of R_C is a pair of qubits, one at each end of the dual edge of
// S_C.  An operator has no syndrome exactly when the edges holding one of its
// qubits form a cycle of R_C and every C-colored vertex sees an even number of
// its qubits.  So: take one qubit from every edge of the cycle and both qubits
// from the edges of a set F, where F joins up the components of the cycle (in
// S_C) that have an odd number of edges, by shortest paths, pairing them as
// cheaply as possible; then choose which qubit to take from each cycle edge so
// that every vertex comes out even.  The weight is |cycle| + 2 |F|.
function completion(code, C, edges) {
  const R = restricted(code, C), { off, adjv, adje } = graph(code, C, "S"), { c1, c2, q1, q2 } = R;
  const par = new Map();
  const find = x => {
    if (!par.has(x)) par.set(x, x);
    let r = x;
    while (par.get(r) !== r) r = par.get(r);
    while (par.get(x) !== r) { const y = par.get(x); par.set(x, r); x = y; }
    return r;
  };
  for (const e of edges) { const a = find(c1[e]), b = find(c2[e]); if (a !== b) par.set(b, a); }
  const members = new Map(), size = new Map();
  for (const v of [...par.keys()]) { const r = find(v); if (!members.has(r)) members.set(r, []); members.get(r).push(v); }
  for (const e of edges) { const r = find(c1[e]); size.set(r, (size.get(r) || 0) + 1); }
  const odd = [...members.keys()].filter(r => size.get(r) & 1), m = odd.length;

  // shortest paths in S_C between the odd components; moving inside a component is free
  const D = odd.map(() => new Array(m).fill(INF)), reach = odd.map(() => new Array(m).fill(-1)), from = [];
  for (let i = 0; i < m; i++) {
    const dist = new Map(), back = new Map(), queue = [];
    for (const v of members.get(odd[i])) { dist.set(v, 0); queue.push(v); }
    for (let qh = 0, missing = m - 1; qh < queue.length && missing > 0; qh++) {
      const v = queue[qh], dv = dist.get(v);
      for (let p = off[v]; p < off[v + 1]; p++) {
        const u = adjv[p];
        if (dist.has(u)) continue;
        dist.set(u, dv + 1); back.set(u, [v, adje[p]]); queue.push(u);
        if (!par.has(u)) continue;
        const r = find(u), j = odd.indexOf(r);
        if (j >= 0 && j !== i && dv + 1 < D[i][j]) { D[i][j] = dv + 1; reach[i][j] = u; missing--; }
        for (const z of members.get(r)) if (!dist.has(z)) { dist.set(z, dv + 1); back.set(z, [u, -1]); queue.push(z); }
      }
    }
    from.push(back);
  }
  const match = used => {       // cheapest perfect matching of the odd components not yet used
    let a = 0;
    while (a < m && (used >> a & 1)) a++;
    if (a === m) return { cost: 0, pairs: [] };
    let best = { cost: INF, pairs: null };
    for (let b = a + 1; b < m; b++) if (!(used >> b & 1) && D[a][b] < INF) {
      const sub = match(used | 1 << a | 1 << b);
      if (D[a][b] + sub.cost < best.cost) best = { cost: D[a][b] + sub.cost, pairs: [[a, b], ...sub.pairs] };
    }
    return best;
  };
  const matching = match(0);
  if (m > 16 || !matching.pairs) return null;
  const F = new Set();
  for (const [i, j] of matching.pairs) for (let z = reach[i][j]; from[i].has(z);) {
    const [prev, e] = from[i].get(z);
    if (e >= 0) { if (F.has(e)) F.delete(e); else F.add(e); }
    z = prev;
  }

  // which qubit of each cycle edge: a spanning tree of every component, fixed up from the leaves
  const x = new Set(), odds = new Map(), flip = v => odds.set(v, !odds.get(v));
  for (const e of F) { x.add(q1[e]); x.add(q2[e]); flip(c1[e]); flip(c2[e]); }   // odds: vertices still odd
  const take = (e, v) => { x.add(c1[e] === v ? q1[e] : q2[e]); flip(v); };
  const adj = new Map();
  for (const e of edges) for (const [v, w] of [[c1[e], c2[e]], [c2[e], c1[e]]]) {
    if (!adj.has(v)) adj.set(v, []);
    adj.get(v).push([e, w]);
  }
  const usedE = new Set(), seen = new Set();
  for (const root of adj.keys()) {
    if (seen.has(root)) continue;
    const order = [], up = new Map(), stack = [root];
    seen.add(root);
    while (stack.length) {
      const v = stack.pop();
      order.push(v);
      for (const [e, w] of adj.get(v)) {
        if (usedE.has(e)) continue;
        usedE.add(e);
        if (seen.has(w)) take(e, c1[e]);                // not in the tree: either end will do
        else { seen.add(w); up.set(w, [e, v]); stack.push(w); }
      }
    }
    for (let i = order.length - 1; i > 0; i--) {
      const v = order[i], [e, parent] = up.get(v);
      take(e, odds.get(v) ? v : parent);
    }
    if (odds.get(root)) return null;
  }
  // check: no syndrome anywhere
  const count = new Map();
  for (const q of x) for (let c = 0; c < 3; c++) { const v = code.tri[3 * q + c]; count.set(v, !count.get(v)); }
  for (const on of count.values()) if (on) return null;
  return [...x].sort((a, b) => a - b);
}

// ---------------------------------------------------------------- one code

// Parameters of the code: { n, k, dres, dstring, d, status, range, support }.
// status is "bounds" (the bounds agree), "solver", "solver-below-string",
// "open" or "open-timeout" (d is null and `range` holds what is known), or
// "k=0".  `support` is a logical operator of weight d.
function analyze(tab, L, secondsPerColor = 60) {
  const code = buildCode(tab, L), res = { n: code.n, k: code.k, L };
  const sres = [0, 1, 2].map(C => systole(code, C, "R")), sshr = [0, 1, 2].map(C => systole(code, C, "S"));
  const dres = [...sres].sort((a, b) => a - b)[1], dstr = 2 * Math.min(...sshr);
  Object.assign(res, { dres, dstring: dstr, d: null, range: null, support: null });
  if (res.k === 0) res.status = "k=0";
  else if (dres >= dstr) { res.d = dstr; res.status = "bounds"; }
  else {
    const w = dstr - 2, found = [];
    let exhaustive = 0, lightest = null;
    try {
      for (let C = 0; C < 3; C++) {
        if (sres[C] > w) { exhaustive++; continue; }
        const g = girth(code, C), hit = cyc(code, C, w, g, Date.now() + 1000 * secondsPerColor);
        const best = hit ? hit.weight : null;
        if (hit) { found.push(best); if (!lightest || best < lightest.weight) lightest = { C, ...hit }; }
        // exhaustive for this color if the final budget stayed within two girths of the systole
        const lim = best !== null ? best - 2 : w;
        if (lim - sres[C] < 2 * g || (best !== null && best <= sres[C])) exhaustive++;
      }
      const ub = Math.min(dstr, ...found);
      if (exhaustive >= 2) { res.d = ub; res.status = ub === dstr ? "solver" : "solver-below-string"; }
      else { res.status = "open"; res.range = [dres, ub]; }
      if (res.d !== null && res.d < dstr) {
        const x = completion(code, lightest.C, lightest.edges);
        if (x && x.length === res.d) res.support = x;
      }
    } catch (e) {
      if (!(e instanceof Timeout)) throw e;
      res.status = "open-timeout"; res.range = [dres, dstr];
    }
  }
  if (res.d !== null && res.d === dstr) {
    const x = stringLogical(code, sshr.indexOf(Math.min(...sshr)));
    if (x.length === res.d) res.support = x;
  }
  return res;
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = { buildCode, restricted, systole, girth, cyc, stringLogical, completion, analyze };
} else if (typeof self !== "undefined") {
  self.onmessage = ev => {
    const { id, tab, L } = ev.data;
    try {
      self.postMessage({ id, result: analyze(tab, L) });
    } catch (e) {
      self.postMessage({ id, error: String(e && e.message || e) });
    }
  };
}
