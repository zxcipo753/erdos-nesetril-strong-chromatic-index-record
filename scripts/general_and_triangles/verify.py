"""Verify the joint strong clique certificate and the sharp restrictions on Python 3.9+."""
import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
import math
import os
from operator import mul
from pathlib import Path

THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
           "MKL_NUM_THREADS")
for variable in THREADS:
    os.environ[variable] = "1"

DIGEST = "2bef77916aa03049e1293469b2c226744feca58791b32eef6797afeb90a6614e"
NUM = 5057713712871998
TUNE = 50577
MIX = 173810
SCALE = 10**16
BETA = (MIX * F(NUM, SCALE) + F(1, 2)) * F(1, MIX+1)
C = 1 + BETA * F(1, 2)
MAX = 7
PAIR = {n: tuple((i, j) for j in range(n) for i in range(j))
        for n in range(1, MAX + 1)}
MASK = {n: (1 << len(p)) - 1 for n, p in PAIR.items()}
UNIT = (2, 1, 0, 0)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pair(i, j):
    if i > j:
        i, j = j, i
    return (j * (j - 1) >> 1) + i


def linker(a, b):
    return sum({1 << pair(i, j) for i in a for j in b if i != j})


JOIN = [[linker(a, b) for b in PAIR[MAX]] for a in PAIR[MAX]]


@lru_cache(None)
def perm(v):
    return tuple(pair(v[i], v[j]) for i, j in PAIR[len(v)])


def move(g, p):
    r = 0
    while g:
        s = g & -g
        r |= 1 << p[s.bit_length() - 1]
        g ^= s
    return r


def subsets(mask):
    v = mask
    while True:
        yield v
        if not v:
            break
        v = (v - 1) & mask


@lru_cache(None)
def compatible(g, red):
    if not 0 < red <= g or (red & g) != red:
        return False
    es = [i for i in range(red.bit_length()) if red >> i & 1]
    return all(g & JOIN[i][j] for i, j in combinations(es, 2))


@lru_cache(None)
def connected(n, g):
    if n < 2 or n > MAX or not 0 < g <= MASK[n]:
        return False
    seen = {0}
    while True:
        old = len(seen)
        for e, (x, y) in enumerate(PAIR[n]):
            if g >> e & 1 and (x in seen or y in seen):
                seen.add(x)
                seen.add(y)
        if len(seen) == old:
            return old == n


def valid(n, g, red, a, b):
    require(connected(n, g), "disconnected graph")
    require(not red or (n <= 6 and compatible(g, red)), "invalid red set")
    require(all(0 <= i < len(PAIR[n]) and (red or g) >> i & 1
                for i in (a, b)), "invalid mark")
    require(g & JOIN[a][b], "separated marks")


class Orbits:
    """Cache transporters to a labelled graph and orbits under its stabilizer."""

    def __init__(self, capacity=40000):
        self.reps = {}
        self.maps = {}
        self.aut = {}
        self.redkeys = {}
        self.lookup = lru_cache(capacity)(self.label)

    def label(self, n, g):
        nbr = [[] for _ in range(n)]
        for e, (x, y) in enumerate(PAIR[n]):
            if g >> e & 1:
                nbr[x].append(y)
                nbr[y].append(x)
        colors = [(len(v), tuple(sorted(len(nbr[x]) for x in v))) for v in nbr]
        order = sorted(range(n), key=colors.__getitem__)
        p = perm(tuple(order.index(i) for i in range(n)))
        h = move(g, p)
        if (n, h) not in self.maps:
            blocks = [tuple(j for j, v in enumerate(order) if colors[v] == key)
                      for key in sorted(set(colors))]
            autos = []
            for choices in product(*(permutations(b) for b in blocks)):
                v = sum(choices, ())
                r = perm(v)
                t = move(h, r)
                if t == h:
                    autos.append(r)
                back = perm(tuple(v.index(i) for i in range(n)))
                self.maps[n, t] = h, back
            self.aut[n, h] = autos
            keys = {}
            es = [e for e in range(len(PAIR[n])) if h >> e & 1]
            for a in es:
                for b in es:
                    if (a, b) in keys:
                        continue
                    key = (n, h, a, b) if h & JOIN[a][b] else None
                    for r in autos:
                        keys[r[a], r[b]] = keys[r[b], r[a]] = key
            self.reps[n, h] = keys
        rep, r = self.maps[n, h]
        return self.reps[n, rep], tuple(r[i] for i in p), rep

    def redkey(self, n, g, red, i, j):
        _, p, h = self.lookup(n, g)
        v = self.redkeys.get((n, h, move(red, p)))
        if v is None:
            return None
        t, keys = v
        return keys[t[p[i]], t[p[j]]]

    def universe(self):
        """Enumerate all connected graphs, then red orbits and their marked pairs."""
        uncolored = set()
        refinement = {}
        parents = {0}
        for n in range(2, MAX+1):
            graphs = {self.lookup(n, g | v)[2] for g in parents
                      for v in subsets(MASK[n] ^ MASK[n-1]) if v}
            require(len(graphs) == (1, 2, 6, 21, 112, 853)[n-2], "host enumeration")
            parents = graphs
            for g in sorted(graphs):
                rep = self.reps[n, g]
                uncolored.update(x for x in rep.values() if x)
                if n > 6:
                    continue
                group = self.aut[n, g]
                counts = Counter(rep.values())
                for r in subsets(g):
                    if (n, g, r) in self.redkeys or not compatible(g, r):
                        continue
                    trans = {}
                    stabilizer = []
                    for t in group:
                        w = move(r, t)
                        if w == r:
                            stabilizer.append(t)
                        if w not in trans:
                            trans[w] = tuple(t.index(i) for i in range(len(t)))
                    keys = {}
                    edges = [i for i in range(len(PAIR[n])) if r >> i & 1]
                    for i in edges:
                        for j in edges:
                            if (i, j) in keys:
                                continue
                            key = (n, g, r, i, j)
                            start = len(keys)
                            for t in stabilizer:
                                keys[t[i], t[j]] = keys[t[j], t[i]] = key
                            base = rep[i, j]
                            # Count ordered marked pairs, allowing interchange, in the two orbits.
                            mult, rem = divmod((len(keys)-start)*len(trans), counts[base])
                            require(base and mult and not rem, "orbit quotient")
                            refinement[key] = base, mult
                    for s, t in trans.items():
                        self.redkeys[n, g, s] = t, keys
        require(Counter(x[0] for x in uncolored) ==
                {2: 1, 3: 4, 4: 25, 5: 178, 6: 1925, 7: 31043}, "uncolored enumeration")
        require(Counter(x[0] for x in refinement) ==
                {2: 1, 3: 8, 4: 144, 5: 4568, 6: 335135}, "color enumeration")
        return uncolored, refinement


def dot(a, b):
    return sum(map(mul, a, b))


dot = getattr(math, "sumprod", dot)


def vectors(row, lines):
    k, m, count = map(int, row[1:4])
    n = k + 2 * m
    require(k >= 1 and m >= 0 and 2 <= k + m and n <= MAX and count > 0,
            "square header")
    flags = [tuple(map(int, s.split("."))) for s in row[4:]]
    require(flags, "empty family")
    root = MASK[k]
    for g, r, a in flags:
        valid(k + m, g, r, a, a)
        require(bool(r) == bool(flags[0][1]) and (g & root, r & root)
                == (flags[0][0] & root, flags[0][1] & root), "root mismatch")
    require(not flags[0][1] or n <= 6, "red order")
    z = []
    for _ in range(count):
        v = list(map(int, next(lines).split()))
        require(1 <= len(v) <= len(flags) and v[-1] != 0, "vector length")
        z.append(v + [0] * (len(flags) - len(v)))
    return k, m, flags, z


@lru_cache(None)
def triangle_free(n, g):
    return all(not (g >> pair(x, y) & g >> pair(x, z) & g >> pair(y, z) & 1)
               for x, y, z in combinations(range(n), 3))


def expand(data, trace=None, sharp=False, optimal=False, shared=None):
    orbit = shared if shared is not None else Orbits()
    tally, colored, stats = Counter(), Counter(), Counter()
    lookup = orbit.lookup

    def put(n, g, r, i, j, value):
        if r:
            key = orbit.redkey(n, g, r, i, j)
            if key:
                colored[key] += value
        else:
            keys, p, _ = lookup(n, g)
            key = keys[p[i], p[j]]
            if key:
                tally[key] += value

    blocks = Counter()
    rows = iter(data.splitlines())
    if sharp:
        h, number = next(rows).split()
        L = int(number)
        require(h == "T" and L > 0 and L % 2 == 0, "sharp header")
        for red in (1, 3, 5, 7):
            put(3, 7, red, 0, 0, L)
        for g in range(34, 64):
            if g & 33 == 33:
                for mask in subsets(g ^ 1):
                    if mask & 32:
                        put(4, g, mask | 1, 0, 5, -(L // 2))
                    if g & 6 and g & 24:
                        put(4, g, mask | 1, 0, 0, L // 2)
    else:
        h, num, scale = next(rows).split()
        expected = NUM
        require(h == "V" and optimal and int(scale) == SCALE
                and int(num) == expected, "certificate header")
        put(3, 7, 0, 0, 0, SCALE)
        for g in range(34, 64):
            if g & 33 == 33:
                put(4, g, 0, 0, 5, -(SCALE // 2))
                if g & 6 and g & 24:
                    put(4, g, 0, 0, 0, SCALE // 2)
    for raw in rows:
        row = raw.split()
        kind = row[0]
        if kind == "O":
            require(optimal and not sharp and len(row) == 6, "optimizer header")
            t, n, g, a, b = map(int, row[1:])
            require(t > 0 and 2 <= n <= MAX - 2, "optimizer row")
            valid(n, g, 0, a, b)
            x, y = PAIR[n][a]
            # Subtract t times the integer version of the conditional inequality.
            put(n, g, 0, a, b, t * TUNE)
            first = (1 << pair(x, n)) | (1 << pair(y, n))
            last = (1 << pair(x, n+1)) | (1 << pair(y, n+1))
            for u in subsets((MASK[n+1] ^ MASK[n]) ^ first):
                put(n+1, g | u | first, 0, a, b, t * 100000)
            new = pair(n, n+1)
            for u in subsets((MASK[n+2] ^ MASK[n]) ^ (1 << new)):
                if not u & (first | last):
                    continue
                graph = g | u | (1 << new)
                put(n+2, graph, 0, b, new, -t * 50000)
                if u & first and u & last:
                    put(n+2, graph, 0, a, b, t * 50000)
            if trace:
                trace.linear(row)
            stats["O"] += 1
            continue
        require(kind in (("D", "Q") if sharp else ("D", "A", "S")), "unknown record")
        multiple = 1
        if kind == "Q":
            multiple = int(row[1])
            require(multiple > 0, "sharp multiplier")
            row = ["S", row[2], row[3], "1"] + row[4:]
            kind = "S"
        if kind != "S":
            require(len(row) == (8 if kind == "D" else 7), "linear header")
            t, n, g, r, a, b = map(int, row[1:7])
            valid(n, g, r, a, b)
            require(r or not sharp, "linear colour mode")
            stats[kind + ("r" if r else "")] += 1
            if kind == "A":
                require(t > 0, "negative multiplier")
                put(n, g, r, a, a, -t)
                put(n, g, r, b, b, -t)
                put(n, g, r, a, b, 2 * t)
            else:
                v = int(row[7])
                require(0 <= v < n < (6 if r else MAX), "extension vertex")
                put(n, g, r, a, b, -t)
                fixed = 1 << pair(v, n)
                for bits in subsets(MASK[n + 1] ^ MASK[n] ^ fixed):
                    ext = bits | fixed
                    if r:
                        for reds in subsets(ext):
                            put(n + 1, g | ext, r | reds, a, b, t)
                    else:
                        put(n + 1, g | ext, 0, a, b, t)
            if trace:
                trace.linear(row)
            continue
        k, m, flags, z = vectors(row, rows)
        n = k + 2 * m
        red = bool(flags[0][1])
        require(red == sharp, "square colour mode")
        stats["Sr" if red else "S"] += 1
        stats["vectors"] += len(z)
        if trace:
            trace.square(k, m, flags, z, multiple)
        columns = list(zip(*z))
        if not hasattr(math, "sumprod"):
            # map(mul) stops at the shorter prefix. Trailing zeros have no effect.
            for i, col in enumerate(columns):
                end = len(col)
                while end and not col[end-1]:
                    end -= 1
                columns[i] = col[:end]
        right = perm(tuple(range(k)) + tuple(range(k + m, n)))
        free = sum(1 << pair(x, y) for x in range(k, k + m) for y in range(k + m, n))
        choices = list(subsets(free))
        for i, (g, r, a) in enumerate(flags):
            h, s, b = move(g, right), move(r, right), right[a]
            for j in range(i + 1):
                t = dot(columns[i], columns[j])
                if not t:
                    continue
                coef = -multiple * t * (1 if i == j else 2)
                f, q, c = flags[j]
                base = h | f
                if red:
                    blocks[n, free, base, s | q, b, c] += coef
                else:
                    for extra in choices:
                        keys, p, _ = lookup(n, base | extra)
                        key = keys[p[b], p[c]]
                        if key:
                            tally[key] += coef
    # Identical partial gluings from separate rank-one records can be added first.
    for (n, free, base, fixed, b, c), coef in blocks.items():
        for extra in subsets(free):
            for reds in subsets(extra):
                put(n, base | extra, fixed | reds, b, c, coef)
    if shared is None:
        orbit.lookup.cache_clear()
    return orbit, tally, colored, stats


def check(data, trace=None, optimal=False, shared=None):
    orb, reduced, colored, stats = expand(data, trace, optimal=optimal, shared=shared)
    require(not colored and bool(stats["O"]) == optimal, "general format")
    if trace:
        trace.finish(reduced, colored)
    require(reduced[UNIT] == -NUM, "unit coefficient")
    nonunit = [v for key, v in reduced.items() if key != UNIT]
    require(nonunit and min(nonunit) > 0, "nonpositive residual")
    by_n = [sum(key[0] == n for key in reduced) for n in range(2, MAX + 1)]
    require(by_n == [1, 4, 25, 178, 1925, 31043], "symbol counts")
    return dict(records=dict(stats), symbols=by_n, red_symbols=len(colored),
                minimum=min(nonunit), coefficient_sum=sum(reduced.values()),
                sum_squares=sum(v * v for v in reduced.values()))


class Finite:
    """Independent map sums. Each map is included, including collisions."""
    def __init__(self, size, edges, weights, bound=MAX):
        self.size = size
        self.bound = bound
        self.adj = [[0] * size for _ in range(size)]
        self.w = [[0] * size for _ in range(size)]
        for i, (x, y) in enumerate(edges):
            self.adj[x][y] = self.adj[y][x] = 1
            self.w[x][y] = self.w[y][x] = weights[i]
        self.d = d = sum(self.adj[0])
        require(d and all(sum(row) == d for row in self.adj), "irregular test graph")
        self.z = sum(t * t for t in weights)
        self.total = sum(weights)
        require(self.z and min(weights) >= 0, "weights")
        self.maps = cache = defaultdict(list)
        self.unit = 2 * self.z * d ** (bound - 2)
        self.spent = 0

        def visit(x, g, r):
            n = len(x)
            if n >= 2:
                if r == g or r == 0 or compatible(g, r):
                    cache[n, g, 0].append(x)
                    if r:
                        cache[n, g, r].append(x)
                else:
                    raise ValueError("non-clique test support")
            if n == bound:
                return
            for v in range(size):
                new, col = g, r
                for i, j in enumerate(x):
                    bit = 1 << pair(i, n)
                    if self.adj[j][v]:
                        new |= bit
                    if self.w[j][v]:
                        col |= bit
                visit(x + (v,), new, col)

        visit((), 0, 0)
        # Compare the local overlap and conflict neighbourhoods directly.
        G = 0
        self.hit = {}
        self.gnum = {}
        for (x, y), w in zip(edges, weights):
            A = {i for i in range(size) if self.adj[i][x]}
            B = {i for i in range(size) if self.adj[i][y]}
            area = A | B
            t = len(A & B)
            m = sum(u in area and v in area for u, v in edges)
            h = sum(u in area or v in area for u, v in edges)
            self.hit[x, y] = self.hit[y, x] = sum(
                self.w[u][v] for u, v in edges if u in area or v in area)
            q = d * t + m
            require(h == 2 * d * d - q, "closed degree")
            self.gnum[x, y] = self.gnum[y, x] = q
            G += q * w * w
        self.target = 2 * (G - self.total**2) * d ** (bound - 4)
        require(self.target * BETA.denominator + BETA.numerator * self.unit >= 0, "finite target")
        obj = 2 * self.value(3, 7, 0, 0, 0)
        for g in range(34, 64):
            if g & 33 == 33:
                obj -= self.value(4, g, 0, 0, 5)
                if g & 6 and g & 24:
                    obj += self.value(4, g, 0, 0, 0)
        require(obj == 2 * self.target, "oriented pairs")

    def value(self, n, g, r, a, b):
        i, j = PAIR[n][a]
        k, l = PAIR[n][b]
        w = self.w
        return self.d ** (self.bound - n) * sum(
            w[x[i]][x[j]] * w[x[k]][x[l]]
            for x in self.maps.get((n, g, r), ()))

    def linear(self, row):
        if row[0] == "O":
            t, n, g, a, b = map(int, row[1:])
            i, j = PAIR[n][a]
            k, l = PAIR[n][b]
            q = 0
            for x in self.maps.get((n, g, 0), ()):
                e = x[i], x[j]
                q += self.w[x[k]][x[l]] * (100000 * self.hit[e] -
                    self.w[x[i]][x[j]] * (TUNE * self.d**2 + 100000 * self.gnum[e]))
            hit = (1 << pair(i, n)) | (1 << pair(j, n))
            last = (1 << pair(i, n+1)) | (1 << pair(j, n+1))
            common = sum(self.value(n+1, g | hit | u, 0, a, b)
                         for u in subsets(MASK[n+1] ^ MASK[n] ^ hit))
            new = pair(n, n+1)
            weighted = internal = 0
            for u in subsets(MASK[n+2] ^ MASK[n] ^ (1 << new)):
                if u & (hit | last):
                    h = g | u | (1 << new)
                    weighted += self.value(n+2, h, 0, b, new)
                    if u & hit and u & last:
                        internal += self.value(n+2, h, 0, a, b)
            value = q * self.d ** (self.bound - n - 2)
            require(value == 50000 * (weighted - internal - 2 * common)
                    - TUNE * self.value(n, g, 0, a, b), "optimizer row on maps")
            self.spent += t * value
            return
        t, n, g, r, a, b = map(int, row[1:7])
        if (n, g, r) not in self.maps:
            return
        if row[0] == "D":
            v = int(row[7])
            lhs = self.value(n, g, r, a, b)
            rhs = 0
            for bits in subsets(MASK[n + 1] ^ MASK[n]):
                if bits >> pair(v, n) & 1:
                    for w in subsets(bits) if r else (0,):
                        rhs += self.value(n + 1, g | bits, r | w, a, b)
            require(lhs == rhs, "degree sample")
        else:
            i, j = PAIR[n][a]
            k, l = PAIR[n][b]
            w = self.w
            val = self.d ** (self.bound - n) * sum(
                (w[x[i]][x[j]] - w[x[k]][x[l]]) ** 2 for x in self.maps[n, g, r])
            require(val == self.value(n, g, r, a, a) + self.value(n, g, r, b, b)
                    - 2 * self.value(n, g, r, a, b), "difference sample")
            self.spent += val * t

    def square(self, k, m, flags, z, multiple=1):
        f = defaultdict(Counter)
        for j, (g, r, a) in enumerate(flags):
            v, w = PAIR[k + m][a]
            for x in self.maps.get((k + m, g, r), ()):
                f[x[:k]][j] += self.w[x[v]][x[w]]
        s = sum(sum(q[j] * t for j, t in row.items()) ** 2
                for row in f.values() for q in z)
        n = k + 2*m
        # Test the matrix entries individually on all realizable pairs of flags.
        nonempty = sorted({j for row in f.values() for j in row})
        if nonempty:
            right = perm(tuple(range(k)) + tuple(range(k + m, n)))
            free = sum(1 << pair(x, y) for x in range(k, k+m) for y in range(k+m, n))
            red = flags[0][1]
            extra = [(h, w) for h in subsets(free) for w in (subsets(h) if red else (0,))]
            for ii, i in enumerate(nonempty):
                g, r, a = flags[i]
                h, w, b = move(g, right), move(r, right), right[a]
                for j in nonempty[:ii+1]:
                    l, q, c = flags[j]
                    key = (k, m, h, w, b, l, q, c)
                    if key in self.checked:
                        continue
                    self.checked.add(key)
                    direct = sum(row[i] * row[j] for row in f.values())
                    glued = sum(self.value(n, h | l | u, w | q | v, b, c)
                                for u, v in extra)
                    require(glued == direct * self.d ** (self.bound-n), "gluing on maps")
        self.spent += multiple * s * self.d ** (self.bound - n)

    def finish(self, raw, colored, scale=SCALE):
        got = sum(t * self.value(n, g, 0, a, b) for (n, g, a, b), t in raw.items())
        got += sum(t * self.value(n, g, r, a, b) for (n, g, r, a, b), t in colored.items())
        require(got == scale * self.target - self.spent, "direct rooted sums")

    def optimizer(self):
        # Test both mixed identities on a single marked edge and rooted triples.
        d = self.d
        for beta in (F(49, 100), F(1, 2), BETA):
            weights = {e: F(d * d, beta * d * d + h) if self.w[e[0]][e[1]]
                       else F(0) for e, h in self.gnum.items()}
            W = sum(weights.values()) * F(1, 2)
            require(sum(t * (beta + F(self.gnum[e], d*d)) * t
                        for e, t in weights.items()) == 2 * W, "optimizer sum")
            for t in weights.values():
                if t:
                    require(beta * t <= 1 <= (beta + 2) * t, "optimizer range")
            # The smaller trial makes the contrary hypothesis true on C5.
            if self.size == 5 and all(weights.values()) and beta == F(49, 100):
                require(W > d*d, "nonvacuous conditional test")
                for (x, y), w in weights.items():
                    area = {v for v in range(self.size) if self.adj[x][v] or self.adj[y][v]}
                    local = sum(a for (u, v), a in weights.items() if u in area or v in area)
                    require(local >= 2*(beta*d*d + self.gnum[x, y])*w, "conditional sign")
            if beta == BETA:
                require(W <= d * d, "reciprocal criterion")
            for (n, g, r), maps in self.maps.items():
                if not r or n not in (2, 3) or not connected(n, g):
                    continue
                for a, (i, j) in enumerate(PAIR[n]):
                    if not (r >> a & 1):
                        continue
                    for b in [None] + [k for k in range(len(PAIR[n])) if r >> k & 1]:
                        lhs = rhs = F(0)
                        for x in maps:
                            v, w = x[i], x[j]
                            h = weights[v, w]
                            p = 1 if b is None else weights[tuple(x[k] for k in PAIR[n][b])]
                            z = [self.adj[v][l] + self.adj[w][l] for l in range(self.size)]
                            common = z.count(2)
                            ordered = sum(bool(z[u]) and bool(z[l]) and self.adj[u][l]
                                          for u in range(self.size) for l in range(self.size))
                            lhs += p * h * (2*d*d*beta + 2*d*common + ordered)
                            rhs += p * 2*d*d
                        require(lhs == rhs, "mixed optimizer extension")
            # Test a mixed (unweighted + weighted) square on a fixed vertex.
            lhs = sum(sum(1 + 3 * weights[u, v] for v in range(self.size)
                          if self.w[u][v])**2 for u in range(self.size))
            rhs = F(0)
            for (n, g, r), maps in self.maps.items():
                if n == 3 and r & 3 == 3:
                    for u, v, w in maps:
                        x, y = weights[u, v], weights[u, w]
                        rhs += 1 + 3*x + 3*y + 9*x*y
            require(lhs == rhs, "mixed square")


class Tests:
    def __init__(self, full):
        cycle = [(i, (i + 1) % 5) for i in range(5)]
        prism = [(a+i, a+(i+1) % 3) for a in (0, 3) for i in range(3)]
        prism += [(i, i+3) for i in range(3)]
        blowup = [(i, j) for i, j in combinations(range(6), 2) if i//2 != j//2]
        self.tests = [
            Finite(3, list(combinations(range(3), 2)), [2, 1, 0]),
            Finite(4, list(combinations(range(4), 2)), [1, 0, 4, 5, 0, 2]),
            Finite(5, cycle, [3, 1, 4, 1, 5]),
            Finite(4, [(0, 1), (1, 2), (2, 3), (3, 0)], [3, 0, 2, 0]),
            Finite(6, prism, [3, 2, 0, 5, 0, 1, 2, 0, 7]),
            Finite(6, blowup, [1, 0, 4, 0, 2, 5, 3, 0, 2, 3, 4, 1])]
        if full:
            self.tests.extend([Finite(2, [(0, 1)], [2]), Finite(5, cycle, [1, 0, 2, 3, 0]),
                               Finite(5, list(combinations(range(5), 2)), list(range(10)))])
        for graph in self.tests:
            graph.checked = set()
            graph.optimizer()

    def reset(self):
        for graph in self.tests:
            graph.spent = 0

    def linear(self, row):
        for graph in self.tests:
            graph.linear(row)

    def square(self, *args):
        for graph in self.tests:
            graph.square(*args)

    def finish(self, raw, colored, scale=SCALE):
        for graph in self.tests:
            graph.finish(raw, colored, scale)


@lru_cache(None)
def triangle_union(n, g):
    cover = 0
    for x, y, z in combinations(range(n), 3):
        t = (1 << pair(x, y)) | (1 << pair(x, z)) | (1 << pair(y, z))
        if g & t == t:
            cover |= t
    return cover


@lru_cache(None)
def triangle_masks(n, g):
    masks = []
    for x, y, z in combinations(range(n), 3):
        t = (1 << pair(x, y)) | (1 << pair(x, z)) | (1 << pair(y, z))
        if g & t == t:
            masks.append(t)
    return masks


def color_check(data, orb, ref, tests, clean):
    _, raw, col, stats = expand(data, tests, True, shared=orb)
    L = int(data.splitlines()[0].split()[1])
    require(not raw and col.keys() <= ref.keys(), "colored expansion")
    tests.finish(raw, col, L)
    unit = orb.redkey(2, 1, 1, 0, 0)
    require(col[unit] == -(L // 2), "colored unit")
    col[unit] += L // 2
    positive = zero = 0
    least = L
    worst = 0
    bad = 0
    for key in ref:
        n, g, r, _, _ = key
        t = col[key]
        active = not (triangle_union(n, g) & (r if clean else g))
        if clean == 2:
            active = all(not ((r & h) & ((r & h)-1)) for h in triangle_masks(n, g))
        if active:
            require(t >= 0, "negative on slice")
            if t:
                positive += 1
                least = min(least, t)
            else:
                zero += 1
        if t < 0:
            bad += 1
            worst = min(worst, t)
    require(positive + zero == (2922, 3627, 15859)[clean], "slice size")
    require(zero == 107, "cycle face")
    if clean == 2:
        require(col[orb.redkey(3, 7, 1, 0, 0)] > 0, "missing triangle term")
        require(10**6 * least > 13*L, "margin on the larger extension")
    require(col[orb.redkey(3, 3, 1, 0, 0)] > 0, "missing boundary term")
    if clean == 1:
        require(10**8 * least > 29961 * L, "margin on the first extension")
    result = dict(records=dict(stats), positive=positive, zero=zero, outside_negative=bad,
                  minimum=str(F(worst, L)))
    if not clean:
        require(bad == 32653 and F(worst, L) == F(-13604269040537187456, 1490116119384765625),
                "raw lift")
        minima = {orb.redkey(6, 16267, r, i, i+1)
                  for r, i in ((13827, 0), (13448, 12), (12803, 0), (12424, 12))}
        require(len(minima) == 4 and minima == {x for x in ref if col[x] == worst},
                "worst patterns")
        # Send only the marked-triangle term down the degree tree.
        # At each order distribute equally among the old vertices.
        credit = Counter()
        for r in (1, 3, 5, 7):
            credit[orb.redkey(3, 7, r, 0, 0)] += 60 * L
        for n in range(3, 6):
            nxt = Counter()
            for key, t in credit.items():
                _, g, r, i, j = key
                if n == 3:
                    col[key] = 60 * col[key] - t
                amt, rem = divmod(t, n)
                require(not rem, "push denominator")
                for v in range(n):
                    fixed = 1 << pair(v, n)
                    for u in subsets(MASK[n+1] ^ MASK[n] ^ fixed):
                        h = u | fixed
                        for w in subsets(h):
                            child = orb.redkey(n+1, g | h, r | w, i, j)
                            if child:
                                nxt[child] += amt
            credit = nxt
        for key, t in credit.items():
            col[key] = 60 * col[key] + t
        for x in ref:
            den = 60 if x in credit or (x[0] == 3 and x[1] == 7 and x[3] == x[4]) else 1
            require(col[x] >= den * worst and (col[x] == den * worst) == (x in minima),
                    "pushed minimum")
        # Rescaling a processed coefficient leaves its sign unchanged.
        result["negative_after_push"] = sum(t < 0 for t in col.values())
        require(result["negative_after_push"] == 30497, "triangle push")
    return result, col, L


def hygiene():
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source, feature_version=(3, 9))
    imports = set()
    counts = [0, 0, 0]
    for node in ast.walk(tree):
        counts[0] += isinstance(node, ast.Assert)
        counts[1] += isinstance(node, ast.Constant) and isinstance(node.value, float)
        counts[2] += isinstance(node, ast.Div)
        if isinstance(node, ast.Import):
            imports.update(t.name for t in node.names)
        if isinstance(node, ast.ImportFrom):
            require(node.level == 0, "relative import")
            imports.add(node.module)
    counts.append(len(imports - {
        "argparse", "ast", "collections", "fractions", "functools", "hashlib",
        "itertools", "json", "math", "os", "operator", "pathlib"
    }))
    require(counts == [0, 0, 0, 0], "AST hygiene")
    require(all(os.environ.get(v) == "1" for v in THREADS), "thread settings")
    return counts


def ceil(n, d):
    return -(-n // d)


def parameters(scale=2**14, activation=2**15, threshold=8192, visit=8):
    require(0 < TUNE * SCALE <= NUM * 100000, "optimizer threshold")
    require(2*C-2 == BETA and F(5, 4) < C < F(6278428742831967, 5000000000000000),
            "palette")
    require(scale >= 2**14 and scale % 16 == 0, "shift budget")
    require(8*1024 <= threshold < scale, "marginal bound")
    require(F(1, 1024) + F(48, scale**2) < F(1, 32), "collision inequality")
    require(F(1, 4)+F(2, 1024)+F(1, 32) < 1, "paired tails")
    require(F(72, scale**2) + F(1, 16) <= F(1, 8), "test rejection")
    require(2*threshold*1024 <= scale**2, "endpoint budget")
    require(visit == 8, "menu visits")
    lam = F(6*visit, activation)
    require(lam < F(1, 512), "conflict probability")
    require(16*lam * F(1, 1-8*lam) < F(1, 16), "forest exponent")
    require(F(scale**2, 3*activation*64) >= F(128, 3) > 40, "local lemma exponent")
    require(12*2**36 < 2**40 and 4*(16+2) <= 16**2, "menu dependency")
    require(F(8, 16**11)+F(1, 16**17)+F(16, 16**3) < 1, "variable count")
    require(F(1, 32)-F(1, 128) >= F(1, 64), "upper tail")
    require(F(1, 8)-F(1, 16) >= F(1, 16), "shift decrease")


def rounding(d, c):
    D = 2*d*d
    K = ceil(c.numerator*d*d, c.denominator)
    ell = (D-1).bit_length()
    b = math.isqrt(D-1)+1
    s = 2**14*ell*b
    require(K-1 < c*d*d <= K and (b-1)**2 < D <= b*b and
            2**(ell-1) < D <= 2**ell, "rounding")
    if K+2*s >= D:
        return False
    T = ceil(2*D*ell, s)
    require((T-1)*s < 2*D*ell <= T*s <= 3*D*ell and T <= s < D, "path length")
    require(4*(2*K-D+1) >= D and 2*K+s < 2*D, "branch range")
    require(8192*ell < s and s*s >= 2**28*D*ell**2, "opening")
    require(16*ell*64*T < s and 8*T*T*16 <= D, "conditional tail")
    require(3*s >= 128*64*2**15*T*ell, "activation")
    m = D**6
    require(8*D*m+D+8*D*D*m*m*(T+1) <= D**18, "menu size")
    return True


def criterion(es, d, q, c):
    require(d >= 1 and 4*c.numerator >= 5*c.denominator, "subcritical palette")
    area = [set() for _ in range(max(max(e) for e in es) + 1)]
    for a, b in es:
        area[a].add(b)
        area[b].add(a)
    closed = []
    for e in q:
        x, y = es[e]
        nbr = area[x] | area[y]
        touched = {i for i, (a, b) in enumerate(es) if a in nbr or b in nbr}
        require(set(q) <= touched, "not a clique")
        closed.append(len(touched))
    # Evaluate the budget by clearing denominators, grouping equal closed degrees.
    a, b = c.numerator * d * d, c.denominator
    left, right = 0, 1
    for t, count in Counter(closed).items():
        p = 2*a-b*t
        require(p > 0, "denominator")
        left, right = left*p + count*b*right, right*p
    require(left <= right, "closed clique budget")
    require(b*len(q) <= a, "clique size")
    for weights in [[1]*len(q), [1+(5*i+1) % 7 for i in q]]:
        require(b*sum(weights)**2 <= sum((2*a-b*t)*w*w for t, w in zip(closed, weights)),
                "irregular quadratic")


def graph_tests(full):
    count = 0
    for n in range(2, 7 if full else 6):
        edges = PAIR[n]
        for g in range(1, MASK[n]+1):
            idx = [i for i in range(len(edges)) if g >> i & 1]
            es = [edges[i] for i in idx]
            d = max(sum(v in e for e in es) for v in range(n))
            c = F(5, 4) if triangle_free(n, g) else C
            adj = [set(j for j, v in enumerate(idx) if j != i and g & JOIN[u][v])
                   for i, u in enumerate(idx)]

            def cliques(q, P, X):
                if not P and not X:
                    yield q
                    return
                h = max(P | X, key=lambda j: len(adj[j] & P))
                for i in sorted(P - adj[h]):
                    yield from cliques(q + [i], P & adj[i], X & adj[i])
                    P.remove(i)
                    X.add(i)

            for q in cliques([], set(range(len(es))), set()):
                criterion(es, d, q, c)
                count += 1
    require(count == (49829 if full else 1287), "clique count")
    for a in (1, 2, 3, 5):
        es = [(i*a+x, ((i+1) % 5)*a+y) for i in range(5) for x in range(a)
              for y in range(a)]
        criterion(es, 2*a, list(range(len(es))), F(5, 4))
        require(len(es) == 5*a*a and F(31, 25)*(2*a)**2 < len(es), "sharpness")
    # A triangle with one red edge and a red pendant edge at its third vertex.
    criterion([(0, 1), (1, 2), (2, 0), (2, 3)], 3, [0, 3], F(5, 4))
    # A blue triangle between the three red pendant edges, with external triangles too.
    es = [(0, 3), (1, 4), (2, 5), (0, 1), (0, 2), (1, 2)]
    criterion(es, 3, [0, 1, 2], F(5, 4))
    criterion(es + [(0, 6), (3, 6)], 4, [0, 1, 2], F(5, 4))
    for c in (C, F(5, 4)):
        require({rounding(2**e + j, c) for e in range(1, 100) for j in (-1, 0, 1)}
                == {True, False}, "both regimes")


def reject(call, reason):
    try:
        call()
    except ValueError as e:
        require(str(e) == reason, "unexpected negative control")
        return
    raise ValueError("accepted corruption")


def digest(data):
    require(sha256(data).hexdigest() == DIGEST, "digest")


def controls(data):
    reject(lambda: digest(data + b" "), "digest")
    reject(lambda: valid(4, 1, 0, 0, 0), "disconnected graph")
    reject(lambda: valid(5, 33 | 64 | 256, 33, 0, 5), "invalid red set")
    reject(lambda: valid(5, 33 | 64 | 256, 0, 0, 5), "separated marks")
    reject(lambda: valid(3, 3, 1, 0, 1), "invalid mark")
    reject(lambda: vectors("S 2 1 1 3.0.0 6.0.1".split(), iter(["1 1"])), "root mismatch")
    reject(lambda: vectors("S 2 0 1 1.0.0".split(), iter(["1 2"])), "vector length")
    reject(lambda: criterion([(0, 1)], 1, [0], F(31, 25)), "subcritical palette")
    reject(lambda: criterion([(0, 1), (2, 3)], 1, [0, 1], C), "not a clique")
    reject(lambda: parameters(scale=128), "shift budget")
    reject(lambda: parameters(threshold=4096), "marginal bound")
    reject(lambda: parameters(activation=32), "conflict probability")
    h = "V " + str(NUM) + " " + str(SCALE) + "\n"
    reject(lambda: expand(h + "A -3 3 3 0 0 1", optimal=True), "negative multiplier")
    reject(lambda: expand(h + "D 1 3 7 0 0 1 3", optimal=True), "extension vertex")
    reject(lambda: expand("T 2\nQ -1 2 0 1.1.0\n1", sharp=True), "sharp multiplier")
    reject(lambda: expand(h + "O -1 2 1 0 0", optimal=True), "optimizer row")
    reject(lambda: expand(h + "O 1 2 1 0", optimal=True), "optimizer header")
    reject(lambda: expand("T 1\n", sharp=True), "sharp header")
    reject(lambda: expand(h + "S 1 3 1 11.1.0\n1", optimal=True), "red order")
    reject(lambda: expand("T 2\nD 1 3 3 0 0 1 1", sharp=True), "linear colour mode")
    reject(lambda: Finite(3, [(0, 1)], [1]), "irregular test graph")
    reject(lambda: parameters(visit=9), "menu visits")
    reject(lambda: expand(h + "E 13", optimal=True), "unknown record")
    reject(lambda: expand(h + "A 1", optimal=True), "linear header")
    h += "O 1 2 1 0 0\n"
    reject(lambda: check(h, optimal=True), "unit coefficient")
    reject(lambda: check(h+"D "+str(NUM+TUNE)+" 2 1 0 0 0 0\nS 3 0 1 3.0.0\n"+
                         str(SCALE), optimal=True), "nonpositive residual")


def cover_check(data, orb, ref, col, scale, tests):
    """Cover the last negative remainder by triangles with at least two red edges."""
    lines = iter(data.splitlines())
    tag, denominator, numerator = next(lines).split()
    a, b = int(numerator), int(denominator)
    require(tag == "W" and a > 0 and b > 0 and 2*a*C*C <= 128*b, "defect constant")
    require(13*(10**8 - 2)*b > 2*10**6*16*a, "sharp boundary constant")

    def label(n, g, r):
        i = (r & -r).bit_length() - 1
        key = orb.redkey(n, g, r, i, i)
        return key[:3] if key else None

    balance = Counter()
    for key in ref:
        if col[key] < 0:
            balance[key[:3]] += b * col[key]
    for r in (3, 7):
        balance[label(3, 7, r)] += a * scale
    number = 0
    for line in lines:
        row = line.split()
        require(len(row) == 6 and row[0] == "P", "cover row")
        t, n, g, r, v = map(int, row[1:])
        require(t > 0 and 3 <= n <= 5 and 0 <= v < n and connected(n, g)
                and compatible(g, r) and any((r & q) & ((r & q)-1)
                    for q in triangle_masks(n, g)), "cover parent")
        number += 1
        factor = scale*t
        balance[label(n, g, r)] -= factor
        fixed = 1 << pair(v, n)
        active = [graph for graph in tests.tests if (n, g, r) in graph.maps]
        seen = [0]*len(active)
        for u in subsets(MASK[n+1] ^ MASK[n] ^ fixed):
            extra = u | fixed
            for w in subsets(extra):
                child = label(n+1, g | extra, r | w)
                if child:
                    balance[child] += factor
                for i, graph in enumerate(active):
                    seen[i] += len(graph.maps.get((n+1, g | extra, r | w), ()))
        for graph, total in zip(active, seen):
            require(total == graph.d*len(graph.maps[n, g, r]), "unweighted degree")
    require(number and None not in balance and min(balance.values()) >= 0, "cover residual")
    require(number == 954, "number of cover records")
    return dict(records=number, ratio=str(F(a, b)), triangle_coefficient=128)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="full")
    full = parser.parse_args().mode == "full"
    ast_counts = hygiene()
    file = Path(__file__).with_name("certificate.txt").read_bytes()
    digest(file)
    body, cover = file.decode("ascii").split("\nW ")
    general, trial, clean, larger = body.split("\nT ")
    parameters()
    controls(file)
    tests = Tests(full)
    orb = Orbits(None)
    universe, ref = orb.universe()
    # Test the full refinement map on every finite host, before weighting its two sides.
    for graph in tests.tests:
        sums = Counter()
        for y, (x, mult) in ref.items():
            n, g, r, i, j = y
            if (n, g, r) in graph.maps:
                sums[x] += mult * graph.value(n, g, r, i, j)
        for x in universe:
            n, g, i, j = x
            if n <= 6:
                require(sums[x] == graph.value(n, g, 0, i, j), "refinement on maps")
    _, raw, col, stats = expand(general, tests, optimal=True, shared=orb)
    require(col.keys() <= ref.keys() and stats["O"] and raw.keys() == universe, "general set")
    require(all(triangle_union(n, g) & r for n, g, r, i, j in col), "localized corrections")
    tests.finish(raw, col)
    require(raw[UNIT] == -NUM, "general unit")
    raw[UNIT] = 0
    small = min(t for k, t in raw.items() if k[0] == 7)
    require(small > 0, "general residual")
    outcome = dict(records=dict(stats), symbols=len(raw), order_seven_minimum=small,
                   negative_before_merge=sum(v < 0 for v in raw.values()),
                   coefficient_sum=sum(raw.values()), sum_squares=sum(v*v for v in raw.values()))
    tests.reset()
    diag, _, _ = color_check("T "+trial, orb, ref, tests, False)
    tests.reset()
    special, residual, scale = color_check("T "+clean, orb, ref, tests, True)
    tests.reset()
    sharp, rem, scale_one = color_check("T "+larger, orb, ref, tests, 2)
    wedge = cover_check("W "+cover, orb, ref, rem, scale_one, tests)
    del rem
    # Refine every uncolored term up to order six and combine on the full universe.
    # These two integers are weights on the *normalized* identities.
    num, den = 1, MIX
    combined = [den * scale * (raw[key] * mult + col[x]) + num * SCALE * residual[x]
                for x, (key, mult) in ref.items()]
    require(min(combined) == 0 and combined.count(0) == 1, "combined residual")
    B = (den * F(NUM, SCALE) + num * F(1, 2)) * F(1, num+den)
    require(MIX > 0 and F(TUNE, 100000) <= B == BETA, "combined gamma")
    del tests
    graph_tests(full)
    print(json.dumps(dict(status="PASS", ast=ast_counts, sha256=DIGEST,
                          b=str(B), c=str(1 + B*F(1, 2)), optimizer_gamma=str(F(TUNE, 100000)),
                          mixing_ratio=MIX, general=outcome, colored_symbols=len(combined),
                          colored_zero=combined.count(0),
                          merged_minimum=str(F(min(t for t in combined if t),
                                               (den+1) * SCALE * scale)),
                          corrections=len(col),
                          lift=diag, clean=special, one=sharp, defect=wedge,
                          clean_c="5/4", negative_controls=26), sort_keys=True))


if __name__ == "__main__":
    main()
