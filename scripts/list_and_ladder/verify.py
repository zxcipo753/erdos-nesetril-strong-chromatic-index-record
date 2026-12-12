#!/usr/bin/env python3
"""Exact, deterministic checks for the local mathematical package. Python 3.9+."""
import argparse
import ast
import itertools
import json
import math
from fractions import Fraction as F
from functools import lru_cache


class Rejected(Exception):
    """A failed mathematical or input check, never optimized away."""


def need(ok, reason):
    if not ok:
        raise Rejected(reason)


CONTROLS = []


def reject(reason, fn, *args):
    try:
        fn(*args)
    except Rejected as exc:
        need(exc.args == (reason,), "unintended control failure")
        need(reason not in CONTROLS, "duplicate control")
        CONTROLS.append(reason)
    else:
        raise Rejected("negative control accepted: " + reason)


def ast_counts(source):
    tree = ast.parse(source)
    z = [0, 0, 0, 0]
    safe = {"argparse", "ast", "itertools", "json", "math", "fractions", "functools"}
    for node in ast.walk(tree):
        z[0] += int(isinstance(node, ast.Assert))
        z[1] += int(isinstance(node, ast.Constant) and
                    isinstance(node.value, (float, complex)))
        z[2] += int(isinstance(node, ast.Div))
        if isinstance(node, ast.Import):
            z[3] += sum(a.name not in safe for a in node.names)
        if isinstance(node, ast.ImportFrom):
            z[3] += int(node.level != 0 or node.module not in safe)
    need(z == [0, 0, 0, 0], "source rules")
    return z


def ceildiv(a, b):
    return -((-a) // b)


def rootceil(x):
    return math.isqrt(x - 1) + 1


def clog(x):
    return (x - 1).bit_length()


def cubeceil(x):
    l, r = 0, 1
    while r ** 3 < x:
        r *= 2
    while l + 1 < r:
        m = (l + r) // 2
        if m ** 3 < x:
            l = m
        else:
            r = m
    return r


def forest_constant(lam):
    need(0 <= lam <= F(1, 512), "forest rate")
    need(8 * lam < 1 and 16 * lam * F(1, 1 - 8 * lam) <= F(2, 63)
         < F(1, 16), "forest series")


def menu_check(D, T, A, m):
    need(m == D ** 6, "menu size")
    need(16 <= D and 1 <= T <= D and 1 <= A <= D, "menu range")
    need((3 * D + 4) * D * 4 < D ** 5, "menu lemma")
    need(8 * A * D * m + D + 8 * A * D ** 2 * m ** 2 * (T + 1) <= D ** 18,
         "direct incidence")
    need(m * D + D + 8 * A * D ** 2 * m ** 2 * (T + 1) <= D ** 18,
         "reverse incidence")
    need(72 < D ** 28, "round lemma")


def invariant(marg, T, M):
    need(all(0 <= v <= M for v in marg), "marginal cap")
    need(sum(marg) <= T, "length bound")
    need(32 * sum(v * v for v in marg) < 1, "collision bound")


def constants():
    # Dimensionless worst cases used in the proofs, with log 2 in [2/3,3/4].
    low, high = F(2, 3), F(3, 4)
    need(low == F(1, F(3, 2)) and high == (1 + F(1, 2)) * F(1, 2),
         "integral estimates")
    need((1 - high) * F(1, 2) >= F(1, 8) and
         low - F(1, 4) >= F(1, 4), "indicator tails")
    need(F(1, 4) + F(2, 1024) + F(1, 32) < 1, "prefix separation")
    need((1 << 14) ** 2 == 1 << 28 and
         F(1, 1024) + F(12, 1 << 28) < F(1, 32), "opening budget")
    need(1024 * (F(1, 8) - F(18, 1 << 28)) >= 64, "rejection exponent")
    need(2 * 1024 * 1024 <= 1 << 28, "endpoint conversion")
    need(8 * 3 * 3 == 72 and 72 * 512 < 1 << 16, "loss union")
    forest_constant(F(1, 512))
    need(F(1, 2) * F(1, 4) - F(1, 16) >= F(1, 16), "loss exponent")
    need(low * F(1, 16) - F(1, 128) >= F(1, 64), "endpoint exponent")
    need((1 << 28) >= (1 << 16) * 64 * 64 and
         F(1, 2) * F(1, 4) - F(1, 16) == F(1, 16), "progress")
    need(3 * 16 + 4 < 16 ** 4 and 16 ** 2 > 16 + 8 + 1, "degree powers")
    need(F(1, 1024) + F(12, 1 << 26) < F(1, 32) and
         1024 * (F(1, 8) - F(12, 1 << 36)) >= 64, "small row openings")
    need(2 * 1024 * 1024 <= (1 << 26) and
         48 * 4096 <= (1 << 20) and 48 * (1 << 30) <= (1 << 36),
         "directed rates")
    need(low * F(1, 256) - F(1, 4096) >= F(1, 1024) and
         low * F(1, 32) - F(1, 256) >= F(1, 128), "directed tail")
    need((1 << 30) >= 1024 * 64 and (1 << 16) >= 2 * 128 * 64,
         "directed round")
    need(4 * F(1, 8) >= F(1, 2) and 8 * low - 4 >= F(4, 3) and
         2 * low - 1 >= F(1, 3), "mark tails")
    need(8 * 2 ** 4 < 2 ** 64 and 4 * 2 ** 2 < 2 ** 16 and
         128 * low - 32 >= 16, "mark dependencies")
    need(8 <= 3 * 3 and 2 ** 14 >= 4 * 128, "partition costs")
    need(F(3, 2) ** 2 > 2 and F(23, 16) ** 2 > 2, "rounding")
    need(3 * 16 + 4 <= 16 ** 2 and 3 * 2 ** 2 < 16, "menu logarithm")
    need(2 * 1024 * 1024 <= (1 << 26) and 8 * (3 + 1 + 2) == 48,
         "loss and endpoint factors")
    invariant([F(1, 1024)] * 1024, 1, F(1, 1024))


def fixed_parameters(D, A, b, h):
    l = clog(D)
    need(b >= (1 << 14) * A * l * rootceil(D), "initial slack")
    need(b * h >= (1 << 28) * A * A * D * l * l, "slack product")
    if 2 * b >= D or h >= D:
        return
    T = ceildiv(2 * D * l, b)
    need(16 <= D and A ** 2 <= D and T * b <= 3 * D * l and
         1 <= T <= b and T * l * (1 << 28) * A ** 2 <= 3 * b, "time")
    rho = F(D, D + b)
    need(rho * (1 + F(b, D)) == 1 and
         rho * (F(A, D) + F(A, b)) == F(A, b) and
         T * b >= 2 * D * l, "root induction")
    M = F(1, 1024 * l)
    theta = F(1024 * A * A * l, b)
    need(F(A, D) <= theta < 1 and F(A * A, b) == M * theta and
         2 * theta <= F(h, 1024 * D), "opening threshold")
    need(b // (2 * A) * 4 * A >= b and F(1, 1024) + F(4 * A * l * T, b)
         < F(1, 32), "opening square")
    need((F(1, 8) - F(2 * A * T * T, D)) >= M * 64 * l, "test expense")
    need(h >= 128 and 8 * A * A >= 1, "menu thresholds")
    p = F(b, (1 << 16) * A * A * D * l)
    need(0 < p <= 1 and p * h >= 4096 * l, "activation rate")
    forest_constant(8 * p * A * (T + 1) + 8 * p * A * A * T)
    menu_check(D, T, A, D ** 6)


def directed_parameters(D, b, k):
    l = clog(D)
    need(k >= 1 and b * b >= (1 << 36) * D * l ** 3 and
         b * b >= (1 << 26) * k * D * l ** 2, "directed slack")
    if 2 * b >= D:
        return
    T = ceildiv(2 * D * l, b)
    theta = F(1024 * l, b) * k
    need(T <= b and T * b <= 3 * D * l and b > 4 * k and
         F(1, D) <= theta < 1 and 2 * theta <= F(b, 1024 * D) and
         F(1, 1024) + F(4 * l * T, b) * k < F(1, 32), "directed opening")
    need(1024 * (F(1, 8) - F(4 * T * l, b)) >= 64, "directed rejection")
    p = F(b, (1 << 20) * D * l)
    delta = F(16 * T * l, b)
    need(8 * p * (T + 1) + F(16 * D * l, b) * p <= F(1, 4096)
         and delta <= F(1, (1 << 30) * l) and p * b >= (1 << 16) * l,
         "directed losses")
    menu_check(D, T, 1, D ** 6)


def symbol_margin(budgets, b, k):
    row = [F(1, s + b) for s in budgets]
    need(sum(row) + F(b, k) * max(row) <= 1, "symbol slack")


def threshold(a, c, goal):
    need(a >= 4 and 1 + 3 * (1 << 16) * (2 * a + 3) <=
         (goal - c) * (1 << a), "numerical threshold")


C0 = F(1299882661741, 10 ** 12)
GOAL = F(12999, 10000)


def parameters(full):
    constants()
    threshold(40, C0, GOAL)
    need(GOAL - C0 == F(17338259, 10 ** 12) and
         1 + 3 * (1 << 16) * 83 == 16318465, "decimal input")
    need(2 * C0 - 2 == F(599765323482, 10 ** 12) and
         F(2800000000000000, 10 ** 26) == F(28, 10 ** 12)
         and C0 - F(14, 10 ** 12) == F(1299882661727, 10 ** 12),
         "conditional residual")
    limits = range(1, 201) if full else (1, 4, 12, 36, 40, 42, 68, 80, 110, 161)
    active = 0
    for i in limits:
        for D in ((1 << i), (1 << i) + 1, 2 * ((1 << i) - 1) ** 2):
            l = clog(D)
            need((1 << (l - 1)) < D <= (1 << l) and
                 (rootceil(D) - 1) ** 2 < D <= rootceil(D) ** 2, "roundings")
            for A in (1, 4, 32):
                B = (1 << 14) * A * l * rootceil(D)
                fixed_parameters(D, A, B, B)
                for r in (1, rootceil(D), D):
                    j = rootceil(8 * r)
                    h = ceildiv(B, j)
                    fixed_parameters(D, A, j * B, h)
                    need(h >= 128 * l and j * j <= 16 * r and
                         j * B + 8 * r * h <= 2 * j * B + 8 * r, "reserve trade")
                active += int(2 * B < D)
            b = (1 << 18) * rootceil(D * l ** 3)
            directed_parameters(D, b, 1)
            bc = cubeceil((1 << 26) * D * D * l * l)
            need((bc - 1) ** 3 < (1 << 26) * D * D * l * l <= bc ** 3,
                 "cube ceiling")
            b = max(b, bc)
            directed_parameters(D, b, max(1, F(D, b)))
        if i >= 4:
            for delta in (1 << i, (1 << (i + 1)) - 1):
                d = 2 * delta * delta
                need(clog(d) <= 2 * i + 3 and 2 * rootceil(d) <= 3 * delta,
                     "dyadic degree")
                for c in (F(5, 4), C0, F(199, 100)):
                    need(2 * c * delta * delta - (d - 1) >= F(d, 4) + 1,
                         "strong budget")
                if i >= 40:
                    threshold(i, C0, GOAL)
                    need(math.ceil(C0 * delta * delta) +
                         (1 << 17) * clog(d) * rootceil(d) <= GOAL * delta * delta,
                         "ordinary ceiling")
    need(active > 0, "active examples")
    symbol_margin((4, 5, 17, 33), 64, 1)
    for r in range(1, 40):
        den = 128
        p0 = F(1, den)
        need(p0 >= p0 ** r and 1 - (1 - p0) ** r <= r * p0, "cover coin")
    for d in (2, 13, 1 << 31):
        l = clog(d)
        t = 1 << 14
        t *= l
        # Replace exp(-t/4) by the larger 2**(-t/4) in both reserve tests.
        need(8 * d * d < (1 << (t // 4)), "component local lemma")
        need(4 * d * d < (1 << (16 * l)), "anchor local lemma")
        need(8 * d ** 4 < (1 << (64 * l)), "part local lemma")
        need(2 * d < (1 << (64 * l)), "rejection union")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def adj(n, edges):
    rows = [0] * n
    for x, y in edges:
        need(0 <= x < n and 0 <= y < n and x != y and
             not (rows[x] >> y & 1), "simple host")
        rows[x] |= 1 << y
        rows[y] |= 1 << x
    return rows


def size(mask):
    # Python 3.9 has no int.bit_count.
    return bin(mask).count("1")


def conflict(n, edges):
    a = adj(n, edges)
    D = max(map(size, a), default=0)
    ends = [(1 << i) | (1 << j) for i, j in edges]
    H = [0] * len(edges)
    J = H[:]
    extra = []
    for i, (x, y) in enumerate(edges):
        s, t = a[x] | a[y], a[x] & a[y]
        for j in range(i):
            z = ends[j] & s
            if z:
                H[i] |= 1 << j
                H[j] |= 1 << i
                if z != ends[j] and not (t & z):
                    J[i] |= 1 << j
                    J[j] |= 1 << i
        extra.append((size(t), sum((s & w) == w for w in ends)))
    d = list(map(size, H))
    g = [2 * D * D - v - 1 for v in d]
    need(all(g[i] >= D * t + m for i, (t, m) in enumerate(extra)), "incidence")
    return D, H, J, g, extra


def maximal(p, out, neighbors, path=()):
    if not (p | out):
        yield path
        return
    i = ((p | out) & -(p | out)).bit_length() - 1
    for v in bits(p & ~neighbors[i]):
        yield from maximal(p & neighbors[v], out & neighbors[v], neighbors, path + (v,))
        p ^= 1 << v
        out |= 1 << v


def frac_leq_one(denoms):
    # Sum 2/d exactly without normalizing after each summand.
    num, den = 0, 1
    for d in denoms:
        need(d > 0, "positive diagonal")
        num, den = num * d + 2 * den, den * d
    return num <= den


def psd(mat):
    n = len(mat)
    prev = 1
    for i in range(n):
        v = mat[i][i]
        if v < 0:
            return False
        if not v:
            if any(mat[i][i + 1:]):
                return False
            continue
        for j in range(i + 1, n):
            for k in range(j, n):
                num = mat[j][k] * v - mat[i][j] * mat[i][k]
                q, r = divmod(num, prev)
                need(not r, "fraction-free elimination")
                mat[k][j] = mat[j][k] = q
        prev = v
    return True


def jtest(D, J, Q):
    mask = sum(1 << i for i in Q)
    if all(2 * size(J[i] & mask) <= D * D for i in Q):
        return True
    return psd([[D * D if i == j else -2 * ((J[i] >> j) & 1)
                 for i in Q] for j in Q])


def quadratic(D, H, J, g, Q, weights, half=False):
    need(len(Q) == len(weights) and all(w >= 0 for w in weights), "weight signs")
    need(all(H[i] >> j & 1 for i, j in itertools.combinations(Q, 2)), "strong clique")
    W, Z = sum(weights), sum(w * w for w in weights)
    credit = diff = jj = gsum = 0
    for i, x in zip(Q, weights):
        r = 0
        gsum += g[i] * x * x
        for j, y in zip(Q, weights):
            if J[i] >> j & 1:
                jj += x * y
            else:
                diff += (x - y) ** 2
                r += 1
        need(g[i] >= r, "zero credit")
        credit += (g[i] - r) * x * x
    need(2 * (W * W - gsum) == 2 * (jj - credit) - diff, "quadratic identity")
    if half:
        need(2 * jj <= D * D * Z, "universal J bound")
    return jj, gsum, credit, diff


def small_graphs(full):
    ngraph = nclique = 0
    for n in range(1, 7 if full else 6):
        pairs = tuple(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            ngraph += 1
            if not mask:
                continue
            E = [pairs[i] for i in bits(mask)]
            D, H, J, g, extra = conflict(n, E)
            for Q in maximal((1 << len(E)) - 1, 0, H):
                nclique += 1
                need(jtest(D, J, Q), "small J matrix")
                need(frac_leq_one(D * D + 2 * g[i] for i in Q), "small reciprocal")
                # Stress the sharper condition with the intrinsic internal counts.
                need(frac_leq_one(D * D + 2 * (D * extra[i][0] + extra[i][1])
                                  for i in Q), "padded reciprocal")
                quadratic(D, H, J, g, Q, [1 + i % 3 for i in Q], True)
    need((ngraph, nclique) == ((33867, 49829) if full else (1099, 1287)),
         "exhaustive counts")


def signature(n, edges):
    rows = adj(n, edges)
    degrees = list(map(size, rows))
    groups = {}
    for i, mask in enumerate(rows):
        key = (degrees[i], tuple(sorted(degrees[j] for j in bits(mask))))
        groups.setdefault(key, []).append(i)
    best = None
    pairs = tuple(itertools.combinations(range(n), 2))
    options = [itertools.permutations(groups[k]) for k in sorted(groups)]
    for perm in itertools.product(*options):
        w = sum(perm, ())
        val = sum(((rows[w[i]] >> w[j]) & 1) << t
                  for t, (i, j) in enumerate(pairs))
        if best is None or val < best:
            best = val
    return best


def seven_vertices():
    prev = [[]]
    for n, expected in enumerate((2, 4, 11, 34, 156), 2):
        nxt = {}
        for edges in prev:
            for s in range(1 << (n - 1)):
                e = edges + [(x, n - 1) for x in bits(s)]
                nxt[signature(n, e)] = e
        need(len(nxt) == expected, "small representatives")
        prev = list(nxt.values())
    count = 0
    for edges in prev:
        for s in range(64):
            e = edges + [(i, 6) for i in bits(s)]
            if not e:
                continue
            D, H, J, g, _ = conflict(7, e)
            for Q in maximal((1 << len(e)) - 1, 0, H):
                count += 1
                need(jtest(D, J, Q), "seven-vertex J")
                need(frac_leq_one(D * D + 2 * g[i] for i in Q),
                     "seven-vertex reciprocal")
    need(count == 19166, "seven-vertex clique count")


RIM = [(i, (i + 1) % 8) for i in range(8)]
M8 = RIM + [(i, i + 4) for i in range(4)]


def lift(base, parts):
    offsets = list(itertools.accumulate([0] + list(parts)))
    labels = [range(offsets[i], offsets[i + 1]) for i in range(len(parts))]
    E = []
    mark = []
    for k, (i, j) in enumerate(base):
        for a in labels[i]:
            for b in labels[j]:
                mark.append(k)
                E.append((a, b))
    return E, mark


def structured(full):
    D, H, J, g, _ = conflict(8, M8)
    expected = [(8, 10), (9, 11)]
    need([(i, j) for i, j in itertools.combinations(range(12), 2)
          if not H[i] >> j & 1] == expected, "opposite chords")
    Q = tuple(range(10))
    need([size(J[i] & 1023) for i in Q] == [4, 5, 6, 5, 4, 5, 6, 5, 4, 4]
         and g[:10] == [6] * 8 + [7, 7], "cubic rows")
    need(not jtest(D, J, Q) and
         sum(F(2, 9 + 2 * g[i]) for i in Q) == F(452, 483), "cubic comparison")
    for a in range(1, 5 if full else 3):
        E, mark = lift(M8, [a] * 8)
        data = conflict(8 * a, E)
        Q = tuple(i for i, e in enumerate(mark) if e < 10)
        need(quadratic(*data[:4], Q, [1] * len(Q)) ==
             (48 * a ** 4, 62 * a ** 4, 10 * a ** 4, 0), "blown J obstruction")
    for parts in [(1, 2, 1, 3, 2, 4, 3, 2), (2, 1, 2, 1, 3, 1, 3, 2)]:
        E, mark = lift(M8, parts)
        d, hh, jj, gg, ex = conflict(sum(parts), E)
        for i in range(4):
            Q = [k for k, e in enumerate(mark)
                 if e < 8 or e in (8 + i, 8 + (i + 1) % 4)]
            need(frac_leq_one(d * d + 2 * ex[k][1] for k in Q),
                 "unequal template")
            quadratic(d, hh, jj, gg, Q, [k % 11 for k in Q])
    base = [(i, (i + 1) % 5) for i in range(5)]
    for parts in [[a] * 5 for a in range(1, 6)] + [[2, 3, 5, 1, 2], [1, 4, 2, 1, 3]]:
        E, _ = lift(base, parts)
        d, hh, jj, gg, _ = conflict(sum(parts), E)
        Q = list(range(len(E)))
        need(jtest(d, jj, Q) and frac_leq_one(d * d + 2 * v for v in gg),
             "five links")
        quadratic(d, hh, jj, gg, Q, [i % 5 for i in Q], True)
        if len(set(parts)) == 1:
            a = parts[0]
            need(d == 2 * a and len(E) == 5 * a * a and
                 all(g0 == 3 * a * a for g0 in gg), "balanced example")
    for r, s in ((3, 4), (4, 4), (2, 6), (5, 5)):
        links = [(x, r + y) for x in range(r) for y in range(s)]
        for omit in (0, 1, 2):
            E = [e for i, e in enumerate(links) if not omit or i % 4 != omit]
            Q = list(range(len(E)))
            E.extend(itertools.combinations(range(r), 2))
            d, hh, jj, gg, _ = conflict(r + s, E)
            need(r * s <= d ** 2 and jtest(d, jj, Q), "two shores")
            quadratic(d, hh, jj, gg, Q, [1 + i % 7 for i in Q], True)
    for delta in range(2, 9):
        E = [(0, 1)]
        nxt = 2
        sides = []
        for root in (0, 1):
            outer = []
            for _ in range(delta - 1):
                v = nxt
                nxt += 1
                E.append((root, v))
                for _ in range(delta - 1):
                    outer.append(len(E))
                    E.append((v, nxt))
                    nxt += 1
            sides.append(outer)
        d, hh, _, _, _ = conflict(nxt, E)
        need(d == delta and size(hh[0]) == 2 * delta * (delta - 1) and
             all(not (hh[i] >> j & 1) for i, j in zip(*sides)), "outer pairs")
        for count in range((delta - 1) ** 2 + 1):
            k = delta ** 2 - 1 + count
            need(2 * k - size(hh[0]) == 2 * delta - 2 + 2 * count,
                 "split singletons")


def template_vertices(neigh):
    # Solve each support/tight-row system by integer elimination.
    pts = {(0,) * 8}
    for r in range(1, 9):
        for cols in itertools.combinations(range(8), r):
            for rows in itertools.combinations(neigh, r):
                a = [[(row >> j) & 1 for j in cols] + [1] for row in rows]
                for i in range(r):
                    k = next((j for j in range(i, r) if a[j][i]), None)
                    if k is None:
                        break
                    a[k], a[i] = a[i], a[k]
                    for j in range(r):
                        if j != i and a[j][i]:
                            b, c = a[i][i], a[j][i]
                            a[j] = [b * x - c * y for x, y in zip(a[j], a[i])]
                else:
                    if any(row[-1] * row[i] <= 0 for i, row in enumerate(a)):
                        continue
                    z = [0] * 8
                    for i, j in enumerate(cols):
                        z[j] = F(6 * a[i][-1], a[i][i])
                    if all(sum(z[j] for j in bits(row)) <= 6 for row in neigh):
                        need(all(v.denominator == 1 for v in z), "vertex scale")
                        pts.add(tuple(map(int, z)))
    expected = {(0,) * 8, (2,) * 8}
    for i in range(8):
        expected.add(tuple(6 * int(j == i) for j in range(8)))
        expected.add(tuple(3 * int((j - i) % 8 < 5) for j in range(8)))
    for x, y in M8:
        expected.add(tuple(6 * int(j in (x, y)) for j in range(8)))
    need(pts == expected and len(pts) == 30, "polytope vertices")
    return sorted(pts)


def compat(vertices, neigh):
    tight = []
    for v in vertices:
        rows = sum(1 << i for i, val in enumerate(v) if not val)
        rows += sum(1 << (i + 8) for i, s in enumerate(neigh)
                    if sum(v[j] for j in bits(s)) == 6)
        tight.append(rows)
    priority = sorted(range(len(vertices)), key=lambda i: (-sum(vertices[i]), i))
    ok = [0] * len(vertices)
    for a, b in itertools.combinations_with_replacement(range(1, len(vertices)), 2):
        joint = tight[a] & tight[b]
        first = next(i for i in priority if (joint & ~tight[i]) == 0)
        if first == a or first == b:
            ok[a] |= 1 << b
    return ok


def multi_tuples(ok, pool, t=()):
    if len(t) == 6:
        yield t
        return
    for i in bits(pool):
        yield from multi_tuples(ok, pool & ok[i], t + (i,))


def sextic(full):
    neigh = adj(8, M8)
    v = template_vertices(neigh)
    ok = compat(v, neigh)
    inside = []
    for i, j in M8[:10]:
        s = neigh[i] | neigh[j]
        inside.append([k for k, (a, b) in enumerate(M8) if s >> a & s >> b & 1])
    U = [[tuple(x[i] * y[j] + x[j] * y[i] for i, j in M8) for y in v] for x in v]
    M = [[tuple(sum(z[i] for i in ids) for ids in inside) for z in row] for row in U]
    sparse = [[tuple((i, val) for i, val in enumerate(z[:10]) if val)
               for z in row] for row in U]
    C = 2 * 6 ** 2
    first = 45 * 25 * C ** 3
    need((25, 50 - 32, -64 + 16, 32) == (25, 2 * 9, -2 * 24, 2 * 16),
         "quadratic majorant")

    @lru_cache(maxsize=None)
    def quartet(a, b, c, d):
        total = [150 * C * C] * 10
        for x, y in ((M[a][b], M[c][d]), (M[a][c], M[b][d]), (M[a][d], M[b][c])):
            for i in range(10):
                total[i] += 32 * (x[i] * y[i] - C * (x[i] + y[i]))
        return total

    pairplans = []
    for i, j in itertools.combinations(range(6), 2):
        a, b, c, d = [k for k in range(6) if k != i and k != j]
        pairplans.append((i, j, a, b, c, d))

    def numerator(t):
        n = first
        for i, j, a, b, c, d in pairplans:
            row = sparse[t[i]][t[j]]
            if row:
                q = quartet(t[a], t[b], t[c], t[d])
                for e, z in row:
                    n -= z * q[e]
        return n

    def direct(t):
        # Independent ordered-draw expansion for an arithmetic cross-check.
        total = 0
        for a, b, c, d, i, j in itertools.permutations(t):
            for e, z in sparse[a][b]:
                w, h = M[c][d][e], M[i][j][e]
                total += z * (50 * C * C - 64 * C * w + 32 * w * h)
        need(total % 16 == 0, "polarization divisibility")
        return first - total // 16

    @lru_cache(maxsize=16000)
    def coeff(t):
        div = math.prod(math.factorial(t.count(i)) for i in set(t))
        return numerator(t) * (720 // div)

    negative = []
    zero = count = 0
    for t in multi_tuples(ok, (1 << len(v)) - 2):
        num = numerator(t)
        if num < 0:
            negative.append((coeff(t), t))
        if num == 0:
            zero += 1
        if (full and count % 1879 == 0) or count in (2, 1371, 10003):
            need(num == direct(t), "polarization")
        count += 1
    need((count, zero, len(negative)) == (183230, 16, 305), "sextic counts")
    spent = {}
    for val, t in sorted(negative):
        owes = -val
        choices = []
        for i, j in itertools.combinations(sorted(set(t)), 2):
            x, y = list(t), list(t)
            x[x.index(i)] = j
            y[y.index(j)] = i
            a, b = tuple(sorted(x)), tuple(sorted(y))
            need(sorted(a + b) == sorted(t + t), "square identity")
            choices.append((min(coeff(a) - spent.get(a, 0),
                                coeff(b) - spent.get(b, 0)), a, b))
        for funds, a, b in sorted(choices, reverse=True):
            if not owes or funds <= 0:
                break
            pay = min(funds, owes // 2)
            for k in (a, b):
                spent[k] = spent.get(k, 0) + pay
            owes -= 2 * pay
        need(owes == 0, "sextic deficit")
    need(sum(spent.values()) == -sum(val for val, _ in negative), "total spent")
    for t, paid in spent.items():
        credit(coeff(t), paid)
    quartet.cache_clear()
    coeff.cache_clear()
    return [count, zero, len(negative), 0]


def credit(available, paid):
    need(0 <= paid <= available, "overspent square")


def pmul(x, y):
    p = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            p[i + j] += a * b
    return p


def potential_family(full):
    for r in (1, 2):
        bottom = [[50, -29], [50, -20 + r], [50, -20 + 11 * r]]
        top = [[20, -20], [20], [10]]
        v = [-z for z in pmul(bottom[0], pmul(bottom[1], bottom[2]))]
        for i in range(3):
            res = pmul(top[i], pmul(bottom[(i + 1) % 3], bottom[(i + 2) % 3]))
            for k, z in enumerate(res):
                v[k] += z
        need(v == ([0, 2500, -7000, 1539] if r == 1 else [0, -4000, -2060, -324]),
             "potential sign polynomial")
    need(2500 * 4 > 7000 and (F(2) - F(9, 40)) * 32 >= 8 * 4, "potential range")
    need(F(5, 4) - F(9, 320) == F(391, 320), "example coefficient")
    need(F(60, 171) + F(80, 181) + F(40, 191) == F(1975060, 1970547) > 1 and
         F(60, 171) + F(80, 182) + F(40, 202) == F(517840, 523887) < 1,
         "limiting comparison")
    for u in ([F(1, k) for k in range(4, 51)] if full else [F(1, 4), F(1, 10)]):
        n = u.denominator * 10000
        k = math.ceil((F(5, 4) - F(9, 80) * u) * 4 * n * n)
        q = (5 - 2 * u) * n * n
        parts = [n] * 4 + [n - int(n * u)]
        costs = [0, 0]
        sums = [0, 0]
        for i in range(5):
            s = [(i + h) % 5 for h in (-1, 0, 1, 2)]
            m = sum(parts[x] * parts[y] for x, y in zip(s, s[1:]))
            deficit = 4 * n - sum(parts[x] for x in s)
            d = 8 * n * n - m - deficit - 1
            need(k < d < 7 * n * n, "degree split")
            mass = parts[i] * parts[(i + 1) % 5]
            need(q - 1 <= d and 0 < 2 * k - d <= d, "active module")
            for r in (1, 2):
                def denom(t):
                    return t + (r - 1) * max(0, t - q + 1)
                costs[r - 1] += F(mass, denom(2 * k - d))
                if d >= 5 * n * n:
                    sums[r - 1] += F(mass, denom(10 * n * n - d))
        exterior = 8 * n * n - 4 * n
        ext_count = 2 * n * (1 + u)
        need(exterior >= 7 * n * n and 0 < 2 * k - exterior <= exterior,
             "exterior rows")
        need(costs[0] > 1 and costs[1] + F(2 * ext_count, 2 * k - exterior) < 1,
             "finite strict separation")
        need(sums[1] < sums[0] < 1, "endpoint potential")
    for x in range(1, 7):
        # The module deficit formula is evaluated on the four consecutive
        # positions in the loop above. Check all five rotations independently.
        u = F(1, x + 3)
        z = [1] * 4 + [1 - u]
        values = []
        for i in range(5):
            s = [z[(i + h) % 5] for h in (-1, 0, 1, 2)]
            values.append(sum(a * b for a, b in zip(s, s[1:])))
        need(values == [3 - u, 3, 3 - u, 3 - 2 * u, 3 - 2 * u], "degree triples")


def powers(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def transfer():
    E = [(0, 1), (0, 2), (1, 2)] + [(1, i) for i in (3, 4, 5)] + [
        (2, i) for i in (6, 7, 8)]
    a = adj(9, E)
    cost = [F(1), F(1, 5), F(1, 5)] + [F(0)] * 6
    states = [m for m in range(1, 512) if all(not (a[i] & m) for i in bits(m))]
    families = {}
    for m in states:
        eligible = sum(1 << i for i in range(9) if size(a[i] & m) == 1)
        fam = []
        for mask in powers(eligible):
            blocks = []
            for x in bits(mask):
                own = mask & ~a[x]
                if any((mask & ~a[y]) != own for y in bits(own)):
                    break
                if own not in blocks:
                    blocks.append(own)
            else:
                fam.append(tuple((b, max(cost[i] for i in bits(b))) for b in blocks))
        families[m] = fam

    def step(g):
        return {m: max(sum((g[b] * c for b, c in family), F(0))
                       for family in fam) for m, fam in families.items()}

    g = {m: F(1) for m in states}
    v = step(g)
    v2 = step(v)
    f = {m: 1 + v[m] for m in states}
    tf = step(f)
    need(v[2] == F(6, 5) and max(v2.values()) == F(16, 25) < F(22, 25)
         and all(tf[m] <= f[m] for m in states), "two steps")
    need(F(1, 2) + F(2, 6) <= 1 and F(1) + F(2, 5) > 1,
         "singleton condition")


def proper(a, state):
    return all(not (a[i] >> j & 1) or not state[i] or state[i] != state[j]
               for i in range(len(a)) for j in range(i))


def shift(a, state, paths):
    out = list(state)
    touched = set()
    for path in paths:
        need(not touched.intersection(path) and len(set(path)) == len(path),
             "overlapping paths")
        touched.update(path)
        need(state[path[0]] == 0 and all(state[i] for i in path[1:]),
             "path start")
        for x, y in zip(path, path[1:]):
            blockers = [j for j in bits(a[x]) if state[j] == state[y]]
            need(blockers == [y], "singleton arrow")
            out[x] = state[y]
        out[path[-1]] = 0
    need(proper(a, out) and out.count(0) == state.count(0), "legal shift")
    return out


def clique_groups(a, gs):
    need(all(all(not (a[x] >> y & 1) for x, y in itertools.combinations(g, 2))
             for g in gs), "owner independence")
    need(all(x != y and a[x] >> y & 1 for g, h in itertools.combinations(gs, 2)
             for x in g for y in h), "complete groups")


def finite_paths(a, state, beta, depth):
    n = len(state)
    best = min(p.count(0) for p in itertools.product(range(3), repeat=n) if proper(a, p))
    need(proper(a, state) and best == state.count(0), "maximum colouring")
    roots = [i for i, c in enumerate(state) if not c]
    trees = {}
    arrivals = []
    leaves = {}

    def extend(path, mass, telescoped):
        x = path[-1]
        old = {state[i] for i in path[1:]}
        shifted = shift(a, state, [path])
        need(F(beta[x], beta[path[0]]) * telescoped == mass, "path telescope")
        if len(path) > 1:
            word = tuple(state[i] for i in path[-2:0:-1]) + (-1 - path[0],)
            arrivals.append((path, word, mass))
            node = trees.setdefault(x, {})
            for i, z in enumerate(word):
                branches = node.setdefault(word[:i], {})
                group = branches.setdefault(z, set())
                owner = path[-2 - i]
                group.add(owner)
                need(state[owner] == z or (not state[owner] and -1 - owner == z),
                     "word symbol")
        if len(path) > depth:
            leaves[path] = mass
            return
        counts = [sum(shifted[i] == c for i in bits(a[x])) for c in (1, 2)]
        need(min(counts) > 0, "saturated hole")
        single = [i for i in bits(a[x]) if state[i] and state[i] not in old
                  and sum(state[j] == state[i] for j in bits(a[x])) == 1]
        need(len(single) >= 4 - size(a[x]) - len(old), "extension lower bound")
        if not single:
            leaves[path] = mass
            return
        total = sum(beta[i] for i in single)
        for y in single:
            extend(path + (y,), mass * F(beta[y], total),
                   telescoped * F(beta[x], total))

    for h in roots:
        extend((h,), F(1), F(1))
        need(sum(w for p, w in leaves.items() if p[0] == h) == 1, "forward law")
    for x, tree in trees.items():
        words = [w for p, w, _ in arrivals if p[-1] == x]
        need(len(words) == len(set(words)), "unique words")
        for prefix, kids in tree.items():
            clique_groups(a, list(kids.values()))
            M = {x} if not prefix else tree[prefix[:-1]][prefix[-1]]
            need(all(len(set(bits(a[y])).intersection(M)) == 1
                     for group in kids.values() for y in group), "unique next owner")
    for (p, _, _), (q, _, _) in itertools.combinations(arrivals, 2):
        if set(p).intersection(q):
            continue
        if any(a[x] >> y & 1 and state[i] == state[j]
               for x, i in zip(p, p[1:]) for y, j in zip(q, q[1:])):
            continue
        shift(a, state, [p, q])
    return trees, arrivals


def check_branch(v, D, A):
    need(all(0 <= x <= F(A, D) for x in v), "child cap")
    need(sum(v) <= 1, "branch sum")


def synthetic_trees(full):
    # A tree with colour and terminating hole children at several depths.
    D, b, A = 16, 8, 2
    rho = F(D, D + b)
    rows = []
    for i in range(4):
        v = [F(1 + (j + i) % 2, 16) for j in range(8)]
        check_branch(v, D, A)
        rows.append(v)
    for cap in range(2, 6 if full else 4):
        paths = []

        def rec(word, mass, branch):
            if len(word) == cap:
                paths.append((word, mass, branch))
                return
            index = (sum(word) + len(word)) % len(rows)
            for j, w in enumerate(rows[index]):
                z = 20 + j if j >= 4 or len(word) + 1 == cap else j
                if z in word:
                    continue
                if z >= 20:
                    paths.append((word + (z,), mass * rho * w, branch * w))
                else:
                    rec(word + (z,), mass * rho * w, branch * w)
        rec((), F(1), F(1))
        need(sum(w for _, _, w in paths) <= 1 and
             all(m == w * rho ** len(t) for t, m, w in paths), "backward tilt")
        alpha = sum(m for _, m, _ in paths)
        need(0 < alpha <= 1, "arrival mass")
        symbols = sorted({z for t, _, _ in paths for z in t})
        marg = []
        for z in symbols:
            m = sum(m for t, m, _ in paths if z in t)
            need(m <= F(A, b), "one symbol")
            marg.append(m * F(1, alpha))
        need(sum(marg) <= cap, "normalized opening")
        for j in range(3):
            for ss in itertools.combinations(symbols, j):
                need(sum(m * 3 ** sum(z in ss for z in t) for t, m, _ in paths) <= 1,
                     "marked tilt")
    # A normalized distribution with many tiny marginals, testing the actual M0.
    count = 8192
    M = F(1, count)
    q = [M] * count
    invariant(q, 1, M)
    need(sum(q[i] for i in range(1024)) == F(1, 8) and
         sum(q[i] for i in range(1025)) > F(1, 8), "suffix cutoff")


def check_paths(full):
    E = list(itertools.combinations(range(4), 2))
    E += [(i, y) for i in range(4) for y in (4 + i // 2, 6, 7)]
    E += [(4, 6), (5, 6)]
    tree, arrivals = finite_paths(adj(8, E), [0] * 4 + [1, 1, 2, 2],
                                  [1, 2, 1, 2, 3, 1, 2, 3], 2)
    need(tree[6][()][1] == {4, 5} and len(tree[6][(1,)]) == 4 and
         len(arrivals) == 8, "pooled owners")
    a = adj(4, itertools.combinations(range(4), 2))
    for beta in itertools.product((1, 2, 3) if full else (1, 2), repeat=4):
        tr, arr = finite_paths(a, [0, 0, 1, 2], beta, 2)
        need(set(tr[3][()]) == {-1, -2, 1} and len(arr) == 8, "mixed lengths")
    a = adj(6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])
    finite_paths(a, [0, 1, 2, 0, 1, 2], [1, 2, 3, 3, 2, 1], 2)
    synthetic_trees(full)
    transfer()


def directed_split(n):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for m in range(1 << len(pairs)):
        rows = [0] * n
        for k in bits(m):
            i, j = pairs[k]
            rows[i] |= 1 << j
        losses = [i for i in range(n) if rows[i]]
        if not losses:
            continue
        z = len(losses)
        seen = 0
        count = 0
        for side in range(1 << n):
            w = sum(1 for i in losses if side >> i & 1 and rows[i] & ~side)
            count += w
            seen += int(8 * w >= z)
        need(4 * count >= z * (1 << n) and 8 * seen >= (1 << n), "witness split")


def forest_moments(n):
    pairs = list(itertools.combinations(range(n), 2))
    den = 2048
    for mask in range(1 << len(pairs)):
        a = adj(n, (pairs[i] for i in bits(mask)))
        rate = F(max(map(size, a)), den)
        forest_constant(rate)
        y = 0
        X = (1 << (n - 1)) - 1
        for active in range(1 << n):
            z = sum(bool(a[i] & active) for i in bits(X & active))
            y += (1 << z) * (den - 1) ** (n - size(active))
        # Check against 1+x <= exp(x) with x=p|X|16lambda/(1-8lambda).
        h = F(size(X), den) * 16 * rate * F(1, 1 - 8 * rate)
        need(F(y, den ** n) <= 1 + h, "forest probability space")


def separated(main, reserve, edges):
    need(all(not (a & b) for a, b in zip(main, reserve)), "self separation")
    need(all(not (main[i] & reserve[j] or main[j] & reserve[i]) for i, j in edges),
         "adjacent separation")


def reserve_tests(full):
    E = [(0, 1), (1, 2), (2, 3), (3, 0)]
    for parts in [(0, 0, 1, 1), (0, 1, 2, 3)]:
        g = max(parts) + 1
        used = [{parts[i]} for i in range(4)]
        for i, j in E:
            used[i].add(parts[j])
            used[j].add(parts[i])
        for mask in range(1 << (2 * g)):
            coins = [(mask >> (2 * k)) & 3 for k in range(g)]
            res = [coins[x] for x in parts]
            main = [sum(1 << c for c in range(2)
                        if all(not (coins[i] >> c & 1) for i in part)) for part in used]
            separated(main, res, E)
    # Occurrences of one name split into two components on a path.
    lists = [7, 3, 6, 7]
    edges = E[:3]
    variables = [(0, 3), (0, 8), (1, 15), (2, 1), (2, 12)]
    for mask in range(1 << len(variables)):
        res = [0] * 4
        for j in bits(mask):
            colour, vertices = variables[j]
            for k in bits(vertices):
                res[k] |= 1 << colour
        need(all(not (u & ~v) for u, v in zip(res, lists)), "occurrence entries")
        separated([v ^ u for u, v in zip(res, lists)], res, edges)
    for mask in range(1 << (len(E) * 2)):
        coins = [(mask >> (2 * i)) & 3 for i in range(len(E))]
        res = [coins[i - 1] & coins[i] for i in range(4)]
        main = [3 ^ (coins[i - 1] | coins[i]) for i in range(4)]
        separated(main, res, E)
    for k in range(2, 7 if full else 5):
        for p in range(1 << (2 * k - 1)):
            need(max(size(p), 2 * k - 1 - size(p)) >= k, "global obstruction")
    for m in range(2, 8 if full else 5):
        for a, b in itertools.product(range(1, 1 << m), repeat=2):
            t = size(b & ~a)
            for i in bits(a & b):
                need(size(b & ((1 << i) - 1)) <= t + size(a & ((1 << i) - 1)),
                     "rank shift")
    for k in range(3, 8):
        # Build disjoint tree branches to depth three, check every nonempty
        # subfamily of the root star in the cubic case and larger stars.
        E = []
        layer = [0]
        n = 1
        for i in range(3):
            next_layer = []
            for x in layer:
                for _ in range(k - (i > 0)):
                    E.append((x, n))
                    next_layer.append(n)
                    n += 1
            layer = next_layer
        a = adj(n, E)
        for mask in range(1, 1 << k):
            s = 0
            for i in bits(mask):
                x, y = E[i]
                s |= a[x] | a[y]
            count = sum(bool(s & ((1 << x) | (1 << y))) for x, y in E)
            need(count >= (k - 1) ** 2 * size(mask), "forest expansion")
        first = a[0] | a[1]
        need(sum(bool(first & ((1 << x) | (1 << y))) for x, y in E) - 1 ==
             2 * k * (k - 1), "regular conflict count")
    # Complete bipartite host and the five-cycle blow-up: number of opposite
    # anchors and part-neighbourhood incidence in a small exact experiment.
    for pairs, z in [([(0, 1)], [4, 4]),
                     ([(i, (i + 1) % 5) for i in range(5)], [2] * 5)]:
        E, _ = lift(pairs, z)
        a = adj(sum(z), E)
        D = max(map(size, a))
        opposite = []
        for u, v in E:
            candidates = []
            for j, (x, y) in enumerate(E):
                if u in (x, y) or v in (x, y):
                    continue
                m = (a[u] >> x & a[v] >> y & 1) + (a[v] >> x & a[u] >> y & 1)
                candidates += [j] * m
            need(candidates and len(candidates) <= 2 * len(set(candidates))
                 and len(set(candidates)) <= D * D, "anchor multiplicity")
            opposite.append(min(candidates))
        for i in range(sum(z)):
            parts = {opposite[j] for j, e in enumerate(E) if i in e}
            need(all(a[i] & ((1 << E[k][0]) | (1 << E[k][1])) for k in parts),
                 "anchor incidence")


def transport_check(names):
    # Composite around a directed cycle in the two-name group.
    x = 0
    for step in names:
        x ^= step
    need(x == 0, "cycle transport")


def dp_examples():
    for labels in itertools.product(range(2), repeat=4):
        cycle = [labels[i] ^ labels[(i + 1) % 4] for i in range(4)]
        transport_check(cycle)
        for c in range(2):
            for i in range(4):
                need(c ^ labels[i] ^ cycle[i] == c ^ labels[(i + 1) % 4],
                     "name transport")
    # Forbidden equal entries on central and side triangles, private costs
    # minimized by direct enumeration at each owner.
    sides = [(0, 1, 4), (2, 3, 5)]
    central = (4, 5, 6)
    forbids = [(x, y, 1) for t in sides for x, y in itertools.combinations(t, 2)]
    forbids += [(x, y, 2) for x, y in itertools.combinations(central, 2)]
    owners = [(v, 2) for v in range(4)] + [(6, 1)]

    def optimum(p):
        if any(p[i] == p[j] == c for i, j, c in forbids):
            return -1
        score = 7 - p.count(0)
        for u, c in owners:
            score += max(int(bool(a)) + int(bool(b))
                         for a, b in itertools.product(range(3), repeat=2)
                         if (a == 0 or a != b) and (p[u] != c or c not in (a, b)))
        return score
    p = (0, 0, 0, 0, 1, 1, 2)
    need(optimum(p) == max(optimum(t) for t in itertools.product(range(3), repeat=7))
         == 13, "correspondence optimum")
    for i in range(4):
        w = 4 + i // 2
        need([b for a, b, c in forbids if a == i and c == p[b] == 1] == [w],
             "first blocker")
        need([b for a, b, c in forbids if a == w and c == p[b] == 2] == [6],
             "second blocker")
    need((4, 5, 2) in forbids and (4, 5, 1) not in forbids, "failed fork")


def controls():
    reject("source rules", ast_counts, "assert True")
    reject("forest rate", forest_constant, F(1, 511))
    reject("menu size", menu_check, 16, 1, 1, 16 ** 5)
    reject("menu range", menu_check, 16, 17, 1, 16 ** 6)
    reject("marginal cap", invariant, [F(1, 2)], 1, F(1, 4))
    reject("collision bound", invariant, [F(1, 16)] * 8, 1, F(1, 16))
    reject("length bound", invariant, [F(1, 64)] * 65, 1, F(1, 64))
    D = 1 << 80
    B = (1 << 16) * 80 * (1 << 40)
    reject("initial slack", fixed_parameters, D, 4, B - 1, B + 2)
    reject("slack product", fixed_parameters, D, 4, B, B - 1)
    reject("directed slack", directed_parameters, D, B, 1)
    reject("symbol slack", symbol_margin, [8] + [72] * 63, 16, 1)
    reject("numerical threshold", threshold, 39, C0, GOAL)
    reject("positive diagonal", frac_leq_one, [3, 0])
    reject("simple host", adj, 3, [(0, 1), (1, 0)])
    data = conflict(8, M8)
    reject("universal J bound", quadratic, *data[:4], list(range(10)), [1] * 10, True)
    reject("strong clique", quadratic, *data[:4], [8, 10], [1, 1])
    reject("weight signs", quadratic, *data[:4], [1], [-1])
    reject("overspent square", credit, 143, 144)
    reject("branch sum", check_branch, [F(1, 4)] * 5, 8, 2)
    reject("child cap", check_branch, [F(1, 3)], 8, 2)
    reject("owner independence", clique_groups, [2, 1], [{0, 1}])
    reject("complete groups", clique_groups, [0, 0], [{0}, {1}])
    reject("singleton arrow", shift, [6, 1, 1], [0, 1, 1], [(0, 1)])
    reject("overlapping paths", shift, [4, 4, 3], [0, 0, 1], [(0, 2), (1, 2)])
    reject("self separation", separated, [1], [1], [])
    reject("adjacent separation", separated, [1, 2], [2, 1], [(0, 1)])
    reject("cycle transport", transport_check, [1, 0, 0, 0])
    need(len(CONTROLS) >= 10, "control count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="full")
    full = parser.parse_args().mode == "full"
    with open(__file__, encoding="utf-8") as handle:
        counts = ast_counts(handle.read())
    controls()
    parameters(full)
    potential_family(full)
    check_paths(full)
    directed_split(4 if full else 3)
    forest_moments(5 if full else 4)
    reserve_tests(full)
    dp_examples()
    structured(full)
    small_graphs(full)
    seven_vertices()
    outcome = sextic(full)
    print(json.dumps({"status": "PASS", "ast": counts, "negative_controls": len(CONTROLS),
                      "threshold_power": 40, "J_example": [48, 45], "J_min_order": 8,
                      "sextic_total_zero_negative_unpaid": outcome,
                      "external_certificate_rechecked": False}, sort_keys=True))


if __name__ == "__main__":
    main()
