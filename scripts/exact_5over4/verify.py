"""Exact six-position certificate for the strong clique reciprocal inequality."""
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
from pathlib import Path

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
                 "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

DIGEST = "32f5c388348a51e155c7335f5f029e8b75148d87fc55ffbbfb7e7f34151c5954"
BETA = F(1, 2)
PALETTE = 1 + BETA * F(1, 2)
INTERVALS = ((500, 800, 410, 950, 500), (800, 975, 540, 1080, 500),
             (975, 1120, 600, 1170, 500), (1120, 1250, 550, 1250, 500))
EXTRA = 4000000
PAIRS = [tuple((i, j) for j in range(n) for i in range(j)) for n in range(7)]
ALL = [(1 << len(p)) - 1 for p in PAIRS]


def need(ok, why):
    if not ok:
        raise ValueError(why)


def bit(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)


def jumps(a, b):
    return sum({bit(i, j) for i in a for j in b if i != j})


JOIN = tuple(tuple(jumps(a, b) for b in PAIRS[6]) for a in PAIRS[6])


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x - 1) & mask


@lru_cache(None)
def states(mask):
    """All graph and red masks on a set of free pairs."""
    return tuple((g, r) for g in subsets(mask) for r in subsets(g))


def connected(n, g):
    vertices = {0}
    while True:
        before = len(vertices)
        for i, j in PAIRS[n]:
            if g & bit(i, j) and (i in vertices or j in vertices):
                vertices.update((i, j))
        if len(vertices) == before:
            return before == n


def linked(g, r):
    indices = [i for i in range(r.bit_length()) if (r >> i) & 1]
    return all(g & JOIN[i][j] for i, j in combinations(indices, 2))


def check_pattern(n, g, r):
    need(2 <= n <= 6 and 0 < g <= ALL[n] and connected(n, g), "graph")
    need(0 < r <= g and (r & g) == r, "red mask")
    need(linked(g, r), "unlinked red edges")


def transport(p):
    # Two short tables for moving the low eight and the remaining edge bits.
    images = [bit(p[i], p[j]) for i, j in PAIRS[len(p)]]
    def table(bits):
        t = [0]
        for b in bits:
            t.extend([a | b for a in t])
        return t
    return table(images[:8]), table(images[8:])


def move(g, p):
    return p[0][g & 255] | p[1][g >> 8]


def catalog():
    """Start with *all* graph masks. Use colour orbits only after labelling the graph."""
    table = [None] * 7
    labels = []
    for n in range(2, 7):
        lookup = table[n] = [None] * (1 << len(PAIRS[n]))
        maps = [(transport(p), transport(tuple(p.index(i) for i in range(n))))
                for p in permutations(range(n))]
        graph_count = 0
        for g in range(1, ALL[n] + 1):
            if lookup[g] or not connected(n, g):
                continue
            graph_count += 1
            aut, colours = [], {}
            for p, inv in maps:
                h = move(g, p)
                if g == h:
                    aut.append(p)
                lookup[h] = colours, inv[0], inv[1]
            for r in subsets(g):
                if r and r not in colours and linked(g, r):
                    key = len(labels)
                    labels.append((n, g, r))
                    for p in aut:
                        colours[move(r, p)] = key
        need(graph_count == (1, 2, 6, 21, 112)[n-2], "graph enumeration")
    need(Counter(n for n, _, _ in labels) == {2: 1, 3: 5, 4: 47, 5: 676, 6: 23061},
         "colour enumeration")
    triangles = [[bit(a, b) | bit(a, c) | bit(b, c)
                  for a, b, c in combinations(range(n), 3)] for n in range(7)]
    classes = Counter(max((bin(t & r).count("1") for t in triangles[n] if g & t == t),
                          default=0) for n, g, r in labels)
    need(classes == {0: 817, 1: 2632, 2: 9808, 3: 10533}, "triangle classes")
    return table, labels


def label(table, n, g, r):
    colours, lo, hi = table[n][g]
    return colours.get(lo[r & 255] | hi[r >> 8])


def pentagon(table):
    result = set()
    for n in range(2, 7):
        before = len(result)
        for rest in product(range(5), repeat=n-1):
            x = (0,) + rest
            g = sum(bit(i, j) for i, j in PAIRS[n] if (x[i]-x[j]) % 5 in (1, 4))
            if table[n][g]:
                r = label(table, n, g, g)
                need(r is not None, "pentagon compatibility")
                result.add(r)
        need(len(result)-before == (1, 1, 3, 5, 10)[n-2], "pentagon orders")
    need(len(result) == 20 and 0 in result, "pentagon support")
    return result


# Polynomials in the three quantities m, s, t. Keys are sorted monomials.
def plus(*terms):
    out = Counter()
    for term in terms:
        out.update(term)
    return {m: a for m, a in out.items() if a}


def times(*terms):
    out = {"": 1}
    for term in terms:
        acc = Counter()
        for m, a in out.items():
            for n, b in term.items():
                acc["".join(sorted(m+n))] += a*b
        out = acc
    return out


def scale(c, x):
    return {m: a*c for m, a in x.items()}


def minus(x, y):
    return plus(x, scale(-1, y))


def polynomials(par):
    s, t, m = ({"s": 1}, {"t": 1}, {"m": 1})
    g = plus(t, m)
    base = minus(plus({"": BETA}, g), s)
    if not par:
        return base, ()
    low, high, slope, end, tau = (F(j, 1000) for j in par)
    a = plus({"": end}, scale(slope, minus(s, {"": high})))
    x = plus({"": BETA}, scale(tau, t), m)
    left, right = minus(s, {"": low}), minus({"": high}, s)
    target = plus(minus(x, s), scale(-2, times(minus(x, a), minus(x, a))),
                  scale(F(1, high), times(minus(a, s), minus(a, s))))
    return target, (times(left, right), times(right, g),
                    times(right, base), times(left, base))


def check_ranges(ranges):
    previous = 500
    for low, high, slope, end, tau in ranges:
        need(low == previous and low < high <= 1250, "interval coverage")
        need(0 <= tau <= 1000, "triangle factor")
        need(end > 0 and end*1000 + slope*(low-high) > 0, "positive centre")
        previous = high
    need(previous == 1250, "upper endpoint")


def integer(x):
    v = F(x)
    need(v.denominator == 1, "nonintegral coefficient")
    return v.numerator


def moments(table):
    """Orient the anchor 01, then append a separate list of positions per factor."""
    out = {}
    for word in ("", "m", "s", "t", "mm", "ms", "mt", "ss", "st", "tt"):
        n = 2
        graph = red = 1
        internal = []
        for ch in word:
            if ch == "t":
                graph |= bit(0, n) | bit(1, n)
                n += 1
            else:
                graph |= bit(n, n+1)
                if ch == "s":
                    red |= bit(n, n+1)
                else:
                    internal.extend((n, n+1))
                n += 2
        hits = [bit(i, 0) | bit(i, 1) for i in internal]
        counts = Counter()
        for other in subsets(ALL[n] ^ graph):
            h = graph | other
            if not all(h & test for test in hits) or not linked(h, red):
                continue
            # Every new pair is now linked to the anchor or is internal.
            colours, lo, hi = table[n][h]
            for r in subsets(h ^ red):
                mask = red | r
                key = colours.get(lo[mask & 255] | hi[mask >> 8])
                if key is not None:
                    counts[key] += 1
        out[word] = counts, 1 << (len(word) - word.count("t"))
    return out


def polynomial_vector(poly, multiplier, samples, length):
    out = [0] * length
    for word, a in poly.items():
        counts, denom = samples[word]
        weight = integer(multiplier*a*F(1, denom))
        for j, count in counts.items():
            out[j] += weight * count
    return out


def linear_records(table):
    @lru_cache(None)
    def degree(n, g, r, v):
        check_pattern(n, g, r)
        need(n < 6 and 0 <= v < n, "growth vertex")
        parent = label(table, n, g, r)
        coefficients = Counter({parent: -1})
        for h, q in states(ALL[n+1] ^ ALL[n]):
            if h & bit(v, n):
                child = label(table, n+1, g | h, r | q)
                if child is not None:
                    coefficients[child] += 1
        return tuple(coefficients.items())

    @lru_cache(None)
    def attach(n, g, r):
        check_pattern(n, g, r)
        need(n <= 4, "pair order")
        new = bit(n, n+1)
        coefficients = Counter()
        for h, q in states(ALL[n+2] ^ ALL[n] ^ new):
            if h:
                child = label(table, n+2, g | h | new, r | q | new)
                if child is not None:
                    coefficients[child] += 1
        return tuple(coefficients.items())
    return degree, attach


@lru_cache(None)
def right(k, m, g, r):
    check_pattern(k+m, g, r)
    p = transport(tuple(range(k)) + tuple(range(k+m, k+2*m)))
    return move(g, p), move(r, p)


def accumulate_square(blocks, row, multiplier):
    need(multiplier > 0, "square sign")
    k, m = map(int, row[:2])
    need(k >= 1 and m >= 1 and k+2*m <= 6 and len(row) > 2, "square dimensions")
    root = None
    flags = []
    for entry in row[2:]:
        g, r, z = map(int, entry.split("."))
        h, q = right(k, m, g, r)
        typ = (g & ALL[k], r & ALL[k])
        if root is None:
            root = typ
        need(root == typ, "root colours")
        need(z != 0, "zero coordinate")
        for a, b, w in flags:
            blocks[k, m, a | h, b | q] += 2 * multiplier * z * w
        blocks[k, m, g | h, r | q] += multiplier * z * z
        flags.append((g, r, z))


def subtract_squares(table, result, blocks):
    for (k, m, graph, red), value in blocks.items():
        if not value:
            continue
        free = sum(bit(i, j) for i in range(k, k+m) for j in range(k+m, k+2*m))
        for h, r in states(free):
            i = label(table, k+2*m, graph | h, red | r)
            if i is not None:
                result[i] -= value


def parse(data):
    parts = []
    for line in data.decode("ascii").splitlines():
        row = line.split()
        need(len(row) >= 2, "incomplete row")
        if row[0] in ("H", "P"):
            need(len(row) == (2 if row[0] == "H" else 7), "header")
            parts.append((int(row[1]), tuple(map(int, row[2:])), []))
        else:
            need(bool(parts), "missing header")
            parts[-1][2].append(row)
    need(parts and not parts[0][1] and all(par for _, par, _ in parts[1:]), "section order")
    check_ranges([par for _, par, _ in parts[1:]])
    need(tuple(par for _, par, _ in parts[1:]) == INTERVALS, "interval data")
    return parts


def residual(result, face, active):
    zeros = {i for i, x in enumerate(result) if x == 0}
    need(min(result) >= 0, "negative coefficient")
    need(zeros == (face if active else set()), "wrong zero set")


def margins(unit, par, result, labels):
    # Four potential defects on three positions. The all-red path is excluded.
    flags = [i for i, (n, g, r) in enumerate(labels) if n == 3 and (g != 3 or r != 3)]
    need(len(flags) == 4, "defect classes")
    need(min(result[i] for i in flags)*(12000 if par else 100) >= unit,
         "quantitative margin")


def verify_section(table, labels, face, samples, rules, section, trace=None):
    unit, par, rows = section
    need(unit > 0, "scale")
    main, conditional = polynomials(par)
    size = len(labels)
    result = polynomial_vector(main, unit, samples, size)
    bounds = [polynomial_vector(p, EXTRA, samples, size) for p in conditional]
    blocks = Counter()
    stats = Counter()
    degree, attach = rules
    for row in rows:
        kind, price = row[0], int(row[1])
        stats[kind] += 1
        if kind == "D":
            need(len(row) == 6, "degree arity")
            for j, c in degree(*map(int, row[2:])):
                result[j] += price*c
        elif kind == "S":
            accumulate_square(blocks, row[2:], price)
        elif kind in ("L", "U"):
            need(par and price > 0 and len(row) == 5, "interval row")
            n, g, r = map(int, row[2:])
            terms = attach(n, g, r)
            sign = 1 if kind == "L" else -1
            bound = par[0 if sign == 1 else 1]
            result[label(table, n, g, r)] += price*sign*bound*(EXTRA//1000)
            for j, c in terms:
                result[j] -= price*sign*c*(EXTRA//2)
        elif kind == "B":
            need(par and price > 0 and len(row) == 3 and 0 <= int(row[2]) < 4,
                 "bound row")
            for j, x in enumerate(bounds[int(row[2])]):
                result[j] -= price*x
        else:
            raise ValueError("record kind")
    subtract_squares(table, result, blocks)
    active = not par or par[1] == 1250
    residual(result, face, active)
    margins(unit, par, result, labels)
    if trace:
        trace(section, result, main, conditional)
    positive = [x for x in result if x]
    return dict(counts=dict(stats), positive=len(positive), zeros=size-len(positive),
                margin_floor_1e9=10**9 * min(positive) // unit)


def neighbourhoods(n, edges):
    nbrs = [set() for _ in range(n)]
    for a, b in edges:
        nbrs[a].add(b)
        nbrs[b].add(a)
    return nbrs


def cycle_edges(k):
    return [(i, (i+1) % k) for i in range(k)]


def direct_score(s, values, par):
    mean = F(1, len(values))
    base = BETA + mean*sum(t+m for t, m in values) - s
    if not par:
        return base, ()
    low, high, slope, end, tau = (F(j, 1000) for j in par)
    a = end - slope*(high-s)
    costs = [BETA + tau*t+m for t, m in values]
    score = mean*sum(x-s-2*(x-a)**2 for x in costs) + (a-s)**2*F(1, high)
    gap = a*a*(F(1, s)-mean*sum(F(1, x) for x in costs))-score
    need(gap == mean*sum((2-F(1, x))*(x-a)**2 for x in costs) +
         (a-s)**2*(F(1, s)-F(1, high)), "reciprocal identity")
    if low <= s <= high:
        need(score >= 0 and gap >= 0, "test interval")
    return score, ((high-s)*(s-low), (high-s)*(base+s-BETA),
                   (high-s)*base, (s-low)*base)


class MapProbe:
    """Count maps and products directly on a regular graph, with no quotient in the products."""
    def __init__(self, n, edges, selected, labels, samples):
        nbr = neighbourhoods(n, edges)
        d = self.d = len(nbr[0])
        need(d > 0 and all(len(b) == d for b in nbr), "regularity")
        red = [edges[i] for i in selected]
        need(bool(red), "empty sample")
        r = neighbourhoods(n, red)
        self.s = F(len(red), d*d)
        self.values = []
        for a, b in red:
            area = nbr[a] | nbr[b]
            need(all(u in area or v in area for u, v in red), "sample linkage")
            m = sum(u in area and v in area for u, v in edges)
            t = len(nbr[a] & nbr[b])
            closed = sum(u in area or v in area for u, v in edges)
            need(2*d*d-d*t-m == closed, "closed degree identity")
            self.values.append((F(t, d), F(m, d*d)))
        self.unit = 2*len(red)*d**4
        self.count = count = Counter()
        self.prefix = prefix = defaultdict(Counter)

        def visit(x, g, h):
            size = len(x)
            if h:
                count[size, g, h] += 1
                if size <= 5:
                    for m in (1, 2):
                        if size > m and size+m <= 6:
                            prefix[size-m, m, g, h][x[:-m]] += 1
            if size == 6:
                return
            for v in range(n):
                p, q = g, h
                b = 1 << len(PAIRS[size])
                for y in x:
                    if v in nbr[y]:
                        p += b
                    if v in r[y]:
                        q += b
                    b <<= 1
                visit(x+(v,), p, q)
        visit((), 0, 0)
        self.numeric = {i: count[key]*d**(6-key[0])
                        for i, key in enumerate(labels) if count[key]}
        defect = sum(len(star)*(d-len(star)) for star in r)
        defect += 2*sum(len(r[a] & r[b]) for a, b in red)
        value = sum(self.numeric.get(i, 0) for i, (k, g, h) in enumerate(labels)
                    if k == 3 and (g, h) != (3, 3))
        need(value == defect*d**3 and value <= self.unit, "defect on maps")
        for word, (counts, den) in samples.items():
            value = sum(counts[j]*v for j, v in self.numeric.items())
            test = sum(t**word.count("t") * m**word.count("m") *
                       self.s**word.count("s") for t, m in self.values)
            need(value == den * 2*d**4 * test, "moment on maps")
        self.checked = False

    def check_linear(self, rules, labels):
        degree, attach = rules
        for i, (n, g, r) in enumerate(labels):
            if n <= 5 and i in self.numeric:
                for v in range(n):
                    need(sum(c*self.numeric.get(j, 0) for j, c in degree(n, g, r, v)) == 0,
                         "degree on maps")
                if n <= 4:
                    total = sum(c*self.numeric.get(j, 0) for j, c in attach(n, g, r))
                    need(total == 2*self.s*self.numeric[i], "pair on maps")
        self.checked = True

    def compare(self, section, result, main, conditional):
        need(self.checked, "linear checks")
        scale0, par, rows = section
        score, prices = direct_score(self.s, self.values, par)
        lhs = scale0*self.unit*score
        rhs = sum(result[j]*x for j, x in self.numeric.items())
        for row in rows:
            kind, a = row[0], int(row[1])
            if kind == "D":
                continue
            if kind == "S":
                k, m = map(int, row[2:4])
                sums = Counter()
                for part in row[4:]:
                    g, r, z = map(int, part.split("."))
                    for root, count in self.prefix.get((k, m, g, r), {}).items():
                        sums[root] += z*count
                rhs += a*self.d**(6-k-2*m)*sum(v*v for v in sums.values())
            elif kind == "B":
                rhs += EXTRA*a*self.unit*prices[int(row[2])]
            else:
                n, g, r = map(int, row[2:])
                y = self.count[n, g, r]
                if y:
                    gap = self.s-F(par[0], 1000) if kind == "L" else F(par[1], 1000)-self.s
                    rhs += EXTRA*a*gap*y*self.d**(6-n)
        need(lhs == rhs, "direct squares and linear terms")


def direct_tests(full, labels, samples, rules):
    prism = cycle_edges(3) + [(3+i, 3+(i+1) % 3) for i in range(3)]
    prism += [(i, i+3) for i in range(3)]
    examples = [
        (3, cycle_edges(3), range(1)), (3, cycle_edges(3), range(2)),
        (3, cycle_edges(3), range(3)), (5, cycle_edges(5), range(5)),
        (6, prism, range(8)), (6, prism, range(9))]
    if full:
        multipartite = [(i, j) for i, j in PAIRS[6] if i//2 != j//2]
        examples.extend([(2, [(0, 1)], [0]), (4, PAIRS[4], [0, 2, 3, 4]),
                         (5, cycle_edges(5), [0, 2, 3]),
                         (6, multipartite, [0, 2, 3, 4, 7, 8, 10, 11])])
    probes = [MapProbe(*x, labels, samples) for x in examples]
    for p in probes:
        p.check_linear(rules, labels)

    def compare(*args):
        for p in probes:
            p.compare(*args)
    return compare


def finite_bound(es, selected, d, c=PALETTE, offset=0):
    """Check the original closed degrees, including irregular hosts."""
    nbrs = neighbourhoods(1+max(max(e) for e in es), es)
    need(d > 0 and all(len(a) <= d for a in nbrs), "degree bound")
    q = [es[i] for i in selected]
    hist = Counter()
    for x, y in q:
        area = nbrs[x] | nbrs[y]
        need(all(a in area or b in area for a, b in q), "not a strong clique")
        hist[sum(a in area or b in area for a, b in es)] += 1
    a, b = 2*c.numerator*d*d, c.denominator
    left, right = 0, 1
    for size, count in hist.items():
        p = a-b*(size+offset)
        need(p > 0, "nonpositive denominator")
        left, right = left*p + b*count*right, right*p
    need(left <= right, "reciprocal violation")
    need(2*b*len(q) <= a, "clique violation")
    red = neighbourhoods(len(nbrs), q)
    B = sum(len(star)*(d-len(star)) for star in red)
    defect = B + 2*sum(len(red[x] & red[y]) for x, y in q)
    h = sum(b in nbrs[a] for star in red for a, b in combinations(star, 2))
    den = 2*len(q)*d
    need(max(B, 2*h) <= defect <= den, "triangle pair bound")
    need(37500*den*(right-left) >= right*defect, "reciprocal margin")
    need(50*den*(5*d*d-4*len(q)) >= d*d*defect, "clique margin")
    return left == right


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x -= y


def maximal(adjacency, roots, excluded=0, chosen=()):
    if not roots and not excluded:
        yield chosen
        return
    pivot = next(bits(roots | excluded))
    for j in bits(roots & ~adjacency[pivot]):
        yield from maximal(adjacency, roots & adjacency[j], excluded & adjacency[j], chosen+(j,))
        roots ^= 1 << j
        excluded |= 1 << j


def graph_tests(full):
    total = graphs = tight = 0
    for n in range(2, 7 if full else 6):
        for mask in range(1, ALL[n]+1):
            ids = list(bits(mask))
            edges = [PAIRS[n][i] for i in ids]
            d = max(map(len, neighbourhoods(n, edges)))
            adj = [sum(1 << j for j, u in enumerate(ids) if i != u and mask & JOIN[i][u])
                   for i in ids]
            graphs += 1
            for selected in maximal(adj, (1 << len(ids))-1):
                total += 1
                if finite_bound(edges, selected, d):
                    tight += 1
                    need(d == 2 and len(selected) == 5, "small equality")
    need((graphs, total, tight) == ((33861, 49829, 84) if full else (1094, 1287, 12)),
         "small graphs")
    for a in (1, 2, 3, 5):
        base = [(a*i+x, a*((i+1) % 5)+y)
                for i in range(5) for x in range(a) for y in range(a)]
        n = 5*a
        need(finite_bound(base, range(len(base)), 2*a), "sharp example")
        need(not finite_bound(base, range(len(base)-1), 2*a), "missing edge")
        # Add one all-red triangle and the blue edges needed for linkage.
        red = base + [(0, n), (a, n)]
        graph = red + [(3*a+x, n) for x in range(a)]
        need(not finite_bound(graph, range(len(red)), 2*a+1), "red triangle perturbation")
        if a >= 3:
            red = base + [(i, n+i) for i in range(3)]
            graph = red + [(n+i, n+j) for i, j in PAIRS[3]]
            graph += [(n+i, 2*a+j) for i in range(3) for j in range(a)]
            need(not finite_bound(graph, range(len(red)), 2*a+3), "blue triangle perturbation")


def parameters(reserve=2**14, activation=2**15, opening=8192, menu=8):
    need(BETA == F(1, 2) and PALETTE == F(5, 4), "target")
    need(BETA*F(1, 12000*PALETTE**2) == F(1, 37500) < F(1, 200), "margin factor")
    need(all(0 < end <= 1250 and slope >= 0 for _, _, slope, end, _ in INTERVALS),
         "centre upper bound")
    need(reserve >= 2**14 and reserve % 16 == 0, "reserve")
    need(8*1024 <= opening < reserve, "opening")
    need(F(1, 1024)+F(48, reserve**2) < F(1, 32), "marginal squares")
    need(F(1, 4)+F(2, 1024)+F(1, 32) < 1, "two paths")
    need(F(72, reserve**2)+F(1, 16) <= F(1, 8), "conditional tail")
    need(2*opening*1024 <= reserve**2, "endpoints")
    need(menu == 8, "menu")
    lam = F(6*menu, activation)
    need(lam < F(1, 512), "conflict estimate")
    need(16*lam * F(1, 1-8*lam) < F(1, 16), "forest estimate")
    need(F(reserve**2, 3*activation*64) >= F(128, 3) > 40, "round probability")
    need(12*2**36 < 2**40 and 4*(16+2) <= 16**2, "local lemma")
    need(F(8, 16**11)+F(1, 16**17)+F(16, 16**3) < 1, "dependencies")
    need(F(1, 32)-F(1, 128) >= F(1, 64), "upper tail")
    need(F(1, 8)-F(1, 16) >= F(1, 16), "decrease")
    branches = set()
    for d in (2**i+j for i in range(1, 100) for j in (-1, 0, 1)):
        D, K = 2*d*d, (5*d*d+3)//4
        ell, root = (D-1).bit_length(), 1+math.isqrt(D-1)
        s = reserve*ell*root
        need(4*(K-1) < 5*d*d <= 4*K and (root-1)**2 < D <= root**2 and
             2**(ell-1) < D <= 2**ell, "rounding")
        branches.add(K+2*s < D)
        if K+2*s >= D:
            continue
        T = (2*D*ell+s-1)//s
        need(T <= s and (T-1)*s < 2*D*ell <= T*s <= 3*D*ell, "length")
        need(4*(2*K-D+1) >= D and 2*K+s < 2*D, "branching")
        need(16*ell*64*T < s and 8*T*T*16 <= D, "test rejection")
        need(3*s >= 128*64*activation*T*ell, "activation")
    need(len(branches) == 2, "both colouring regimes")


def digest(data):
    need(sha256(data).hexdigest() == DIGEST, "digest")


def negative_tests(data, sections, table, labels, face, samples, rules):
    """Each rejection must occur for its stated reason, with digest checks bypassed for edits."""
    passed = []
    def reject(why, call):
        try:
            call()
        except ValueError as e:
            need(str(e) == why, "unexpected error in control")
            passed.append(why)
            return
        raise ValueError("accepted mutation")
    reject("digest", lambda: digest(data+b" "))
    reject("graph", lambda: check_pattern(4, 1, 1))
    reject("red mask", lambda: check_pattern(3, 3, 4))
    reject("unlinked red edges", lambda: check_pattern(5, 275, 272))
    reject("growth vertex", lambda: rules[0](3, 7, 7, 3))
    reject("pair order", lambda: rules[1](5, 275, 1))
    reject("root colours", lambda: accumulate_square(Counter(), ["2", "1", "3.3.1", "3.2.1"], 1))
    reject("square sign", lambda: accumulate_square(Counter(), ["2", "1", "3.1.1"], -1))
    reject("square dimensions", lambda: accumulate_square(Counter(), ["3", "2", "31.1.1"], 1))
    reject("interval coverage", lambda: check_ranges(INTERVALS[1:]))
    reject("upper endpoint", lambda: check_ranges(INTERVALS[:-1]))
    reject("triangle factor", lambda: check_ranges([(500, 1250, 200, 500, 1100)]))
    reject("positive centre", lambda: check_ranges([(500, 1250, 1000, 750, 500)]))
    reject("nonintegral coefficient", lambda: integer(F(5, 4)))
    reject("regularity", lambda: MapProbe(3, [(0, 1)], [0], labels, samples))
    reject("not a strong clique", lambda: finite_bound([(0, 1), (2, 3)], [0, 1], 1))
    cycle = cycle_edges(5)
    reject("degree bound", lambda: finite_bound(cycle, range(5), 1))
    reject("reciprocal violation", lambda: finite_bound(cycle, range(5), 2, F(1249, 1000)))
    reject("reciprocal violation", lambda: finite_bound(cycle, range(5), 2, offset=1))
    reject("reserve", lambda: parameters(reserve=2**13))
    reject("opening", lambda: parameters(opening=4096))
    reject("menu", lambda: parameters(menu=7))
    reject("conflict estimate", lambda: parameters(activation=128))
    reject("round probability", lambda: parameters(activation=2**16))

    unit, _, rows = sections[0]
    def run(records, scale0=unit):
        verify_section(table, labels, face, samples, rules, (scale0, (), records))
    bad = rows[0].copy()
    bad[1] = str(int(bad[1])+1)
    reject("negative coefficient", lambda: run([bad]+rows[1:]))
    fourth = [i for i, r in enumerate(rows) if r[0] == "S"][3]
    reject("negative coefficient", lambda: run(rows[:fourth]+rows[fourth+1:]))
    reject("negative coefficient", lambda: run(rows, unit-2))
    reject("bound row", lambda: run([["B", "1", "0"]]))
    reject("interval row", lambda: run([["L", "1", "2", "1", "1"]]))
    reject("wrong zero set", lambda: residual([1]*len(labels), face, True))
    # Re-expand P4 with one of its four polynomial bounds removed, then
    # with each family of one-sided interval inequalities removed.
    u, par, records = sections[-1]
    def omit(predicate):
        kept = [row for row in records if not predicate(row)]
        need(len(kept) < len(records), "empty mutation")
        reject("negative coefficient", lambda: verify_section(
            table, labels, face, samples, rules, (u, par, kept)))
    for j in range(4):
        omit(lambda row: row[0] == "B" and int(row[2]) == j)
    for kind in ("L", "U"):
        omit(lambda row: row[0] == kind)
    need(len(passed) >= 15, "control count")
    return len(passed)


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"), feature_version=(3, 9))
    allowed = {"argparse", "ast", "collections", "fractions", "functools", "hashlib",
               "itertools", "json", "math", "os", "pathlib"}
    counts = [0, 0, 0, 0]
    for node in ast.walk(tree):
        counts[0] += isinstance(node, ast.Assert)
        counts[1] += isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        counts[2] += isinstance(node, ast.Div)
        if isinstance(node, ast.Import):
            counts[3] += sum(x.name not in allowed for x in node.names)
        if isinstance(node, ast.ImportFrom):
            counts[3] += bool(node.level) or node.module not in allowed
        if isinstance(node, ast.Name):
            counts[3] += node.id in {"eval", "exec", "__import__"}
        if isinstance(node, ast.Attribute):
            counts[3] += node.attr in {"eval", "exec", "__import__"}
    need(counts == [0, 0, 0, 0], "source audit")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="full")
    full = parser.parse_args().mode == "full"
    counts = audit()
    raw = Path(__file__).with_name("certificate.txt").read_bytes()
    digest(raw)
    sections = parse(raw)
    parameters()
    table, labels = catalog()
    face = pentagon(table)
    samples = moments(table)
    rules = linear_records(table)
    tests = direct_tests(full, labels, samples, rules)
    summary = [verify_section(table, labels, face, samples, rules, row, tests) for row in sections]
    need(summary[0]["counts"] == {"D": 3585, "S": 644}, "base record counts")
    for i in range(1, 5):
        need(summary[i]["counts"] == {"D": 3585, "S": 644 if i == 4 else 665,
                                     "L": 48 if i == 4 else 53, "U": 53, "B": 4},
             "interval record counts")
    expected = (10303793, 5245888, 607775, 86643, 280213)
    need(tuple(row["margin_floor_1e9"] for row in summary) == expected, "margins")
    graph_tests(full)
    controls = negative_tests(raw, sections, table, labels, face, samples, rules)
    print(json.dumps(dict(ast=counts, b=str(BETA), c=str(PALETTE), sha256=DIGEST,
                          symbols=len(labels), sections=summary, negative_controls=controls),
                     sort_keys=True))
    print("PASS")


if __name__ == "__main__":
    main()
