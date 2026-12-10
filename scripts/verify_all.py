#!/usr/bin/env python3
"""Exact certificates and finite consistency checks for strong edge coloring."""

import argparse
import itertools
import json
import math
import random
import tempfile
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

ROWS = {
    "I": ("1.332875", "5/4", "2.6745", "2.43", "2.59", ".55", ".052",
          "1.16", ".42", ".10", "1.21"),
    "I_tuned": ("1.332838", "5/4", "2.67509", "2.42", "2.596", ".542",
                ".055", "1.176", ".38", ".09", "1.23"),
    "II": ("1.333167", "2607/1987", "2.6695", "2.58", "2.64", ".515",
           ".018", "1.28", ".47", ".033", "1.30"),
}


def hall_certificate(row):
    c, omega, L, x1, x0, K, cap, R, a, j, J = map(F, row)
    s = F(13, 20)
    rs, r0, A = 1/s, 2/s-1, s/(1-s)
    dr = r0-rs
    E = L-2*c
    transfer = c*(F(3, 2)-s*s/L) - (2-s*s/2)
    assert 0 < E and transfer > 0 and c < F("1.333168")
    assert 0 < rs < r0 and (1+r0)*(1-s) < c
    assert r0*(2*c-2)/4 > L/2-1
    assert 1 < c < 2 < x1 < x0 and L*(1-s) < 2 and L*L/8 < F(".90")
    intercept = A*r0 + r0*rs/dr
    assert (x0+1+A+r0/dr)*r0 <= 2*intercept
    assert (x0+1+A)*rs >= 2*A*r0
    assert (1+A)*rs-A*r0 == (1-s)*rs > 0

    def coarse(x):
        return x*r0/(x+2)

    for y, target in ((2, x1), (x1, x0)):
        assert coarse(y) > 1 and 2*c-E/(coarse(y)-1) >= target
    assert 2*x0*x0-10*L*E > 0
    assert L*L/(2*x0*x0-10*L*E) < K < 1

    def H(p):
        v = rs+dr*p
        den = (x0+1+A)*v-A*r0+r0*p
        assert den > 0
        return x0*v*v/den

    assert H(1) == coarse(x0) > 1
    assert E/min(H(1)-1, 1-K) < cap
    assert 0 < a < 1 < R and 2*a < R
    AP = (1-a)**2/(4*a*(R-2*a))
    BS = 1/(2*a*(R-2*a))+1/(4*(R-1))
    lmax = cap**2/(2*(R-1))
    assert 0 < j < J and c-lmax-R-cap > j
    for n in (j, J):
        assert n*(c-lmax-n) > 2*cap
    V, W, dest = 2/J-F(1, 4), 2/J-AP, c-L/4-omega/2
    assert min(V, W, dest, BS) > 0
    z = E/(1-K)
    t_gap = dest-(V+K/4)*z-BS*z*z
    assert t_gap > 0
    worst = None
    for i in range(2000):
        left, right = F(i, 2000), F(i+1, 2000)
        h = H(right)
        assert H(left) >= h > 1
        y = E/(h-1)
        upper = max(0, V-h/4-W*left)*y+BS*y*y
        gap = dest-upper
        assert gap > 0
        if worst is None or gap < worst[0]:
            worst = (gap, i)
    return {"coefficient": str(c), "clique_input": str(omega), "intervals": 2000,
            "transfer_slack": str(transfer), "origin_slack": str(dest),
            "t_vertex_slack": str(t_gap), "minimum_rho_interval_slack": str(worst[0]),
            "minimum_hall_slack": str(min(dest, t_gap, worst[0])),
            "worst_interval_index": worst[1]}


def credit_checks():
    s = F(13, 20)
    r0, rs = 2/s-1, 1/s
    # After multiplying by (1-w), the square-root identity reduces to
    # an affine identity whose constant term is r0-rs on both sides.
    assert rs-1/s**2 == -(r0-rs)/s
    for i in range(1, 131):
        w = F(i, 200)
        f = (1-w/s)**2/(1-w)
        r = (1-f)/w
        assert r >= rs and f == ((r-rs)/(r0-rs))**2*(1-w)
        assert (1-w)*(r0-r) == (1/s-1)**2*w
        assert w*r >= s/(1-s)*(r0-r)
    # z = exp(v/(2k)).  The hyperbolic-sine inequality is equivalent
    # to z^k-z^(-k) >= k(z-z^(-1)); no transcendental rounding is used.
    for k in (1, 2, 3, 5, 10, 50, 500):
        # Clear the denominator and expand at z=1. Nonnegative integer
        # coefficients certify the entire half-line z >= 1 for this k.
        for i in range(2*k+1):
            coefficient = choose(2*k, i)-int(i == 0)
            coefficient -= k*(choose(k+1, i)-choose(k-1, i))
            assert coefficient >= 0
        for z in (F(1), F(1001, 1000), F(11, 10), F(3, 2), F(2)):
            assert z**k-z**(-k) >= k*(z-1/z)
            if z > 1:
                assert k*(z*z-1)/(z**(2*k)-1) <= z**(1-k)
    s, c, A = F(9, 20), F(21, 16), F(5, 16)
    integral = 1-(2/s-1)*A/2+((1-s)/s)**2*(A*A/3+A**3/4+A**4/(5*(1-A)))
    assert integral == F(23034737, 43794432) < F(263, 500)
    surplus = c*(3-s*s*F(263, 500))-(4-s*s)
    assert surplus == F(637, 3200000)
    return {"diffuse_coefficient": str(c), "integral_upper": str(integral),
            "diffuse_doubled_transfer_slack": str(surplus),
            "square_root_identity_cases": 130, "hyperbolic_sine_cases": 35}


def rank_check():
    """Enumerate feasible counts of live private and shared neighbors."""
    cases = 0
    for degree in range(1, 9):
        for shared in range(degree):
            size = 2*degree-shared
            for live_shared in range(shared+1):
                # The opposite endpoint is live in each private part.
                for lx, ly in itertools.product(range(1, degree-shared+1), repeat=2):
                    live = lx+ly+live_shared
                    gone = size-live
                    dx, dy = lx+live_shared, ly+live_shared
                    for s in (F(9, 20), F(13, 20)):
                        cut = int(s*degree)
                        credit = sum(F(sum(2*degree-max(cut, gone+i-1)
                                           for i in range(1, a+1)), a*live)
                                     for a in (dx, dy))
                        u = F(gone, degree)
                        f = (1-u/s)**2/(1-u) if u < s else F(0)
                        assert credit >= F(3, 2)-s*s*f/2
                        cases += 1
    return cases


def dyadic_profiles():
    records = []
    for N in range(1, 13):
        reach = {}
        for q in range(1, N+1):
            row = [F(1)]
            for i in range(q):
                z = 1-F(i, q)
                row.append(row[-1]*z/(z+F(3, 2**i)))
            reach[q] = row+[F(0)]*(N+1-q)
        weights = {}
        for j in range(N, 0, -1):
            tail = sum(w*reach[q][j] for q, w in weights.items())
            weights[j] = (F(1, 4**j)-tail)/reach[j][j]
        assert sum(weights.values()) == 1 and min(weights.values()) >= 0
        for j in range(N+1):
            assert sum(w*reach[q][j] for q, w in weights.items()) == F(1, 4**j)
        stops = [sum(w*(reach[q][j]-reach[q][j+1]) for q, w in weights.items())
                 for j in range(N+1)]
        assert stops == [F(3, 4**(j+1)) for j in range(N)]+[F(1, 4**N)]
        sizes = [F(2, 2**j) for j in range(N+1)]
        points = {F(0), F(2), F(3)}
        for a in sizes:
            points.update((2-a, 2-a/2))
        for v in points:
            total = sum(w*(2/a)*min(1, max(0, v-2+a)/(a/2))
                        for w, a in zip(stops, sizes))
            assert total <= F(3, 4)*min(v, 2)+F(1, 2**N)
        records.append({"depth": N, "weights": [str(weights[q]) for q in sorted(weights)],
                        "breakpoints": len(points)})
    return records


def graph(n, pairs):
    adj = [set() for _ in range(n)]
    for u, v in pairs:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    return adj


def edges(g):
    return [(u, v) for u, row in enumerate(g) for v in sorted(row) if u < v]


def cycle(n):
    return graph(n, ((i, (i+1) % n) for i in range(n)))


def bipartite(a):
    return graph(2*a, itertools.product(range(a), range(a, 2*a)))


def prism(s):
    pairs = [(i, i+s) for i in range(s)]
    for i, j in combinations(range(s), 2):
        pairs.extend(((i, j), (i+s, j+s)))
    return graph(2*s, pairs)


def blowup(g, k):
    return graph(len(g)*k, ((u*k+i, v*k+j) for u, v in edges(g)
                            for i in range(k) for j in range(k)))


def popcount(bits):
    return bin(bits).count("1")


def mask(indices):
    return sum(1 << i for i in indices)


def conflict_rows(g):
    ordered = edges(g)
    incident = [0]*len(g)
    for i, (u, v) in enumerate(ordered):
        incident[u] |= 1 << i
        incident[v] |= 1 << i
    rows = []
    for i, (u, v) in enumerate(ordered):
        neighborhood = 0
        for b in g[u] | g[v]:
            neighborhood |= incident[b]
        rows.append(neighborhood ^ (1 << i))
    return ordered, rows


def indices(bits):
    while bits:
        first = bits & -bits
        yield first.bit_length()-1
        bits ^= first


def pack_check(rows):
    left = (1 << len(rows))-1
    singles, pairs = [], []
    while left:
        u = (left & -left).bit_length()-1
        left ^= 1 << u
        available = left & ~rows[u]
        if available:
            v = (available & -available).bit_length()-1
            left ^= 1 << v
            pairs.append((u, v))
        else:
            singles.append(u)
    assert all(rows[u] & (1 << v) for u, v in combinations(singles, 2))
    assert all(not (rows[u] & (1 << v)) for u, v in pairs)
    assert len(singles)+len(pairs) == F(len(rows)+len(singles), 2)


def blow_check(g, k):
    base, base_rows = conflict_rows(g)
    lifted, rows = conflict_rows(blowup(g, k))
    index = {e: i for i, e in enumerate(base)}
    fibers = [0]*len(base)
    for i, (x, y) in enumerate(lifted):
        fibers[index[x//k, y//k]] |= 1 << i
    for i, fiber in enumerate(fibers):
        assert popcount(fiber) == k*k
        expected = fiber
        for j in indices(base_rows[i]):
            expected |= fibers[j]
        assert all(rows[z] == expected ^ (1 << z) for z in indices(fiber))
    pack_check(rows)
    return lifted, rows


def dyadic_component(q, degree):
    """Use the zero label for the distinguished endpoint on each side."""
    assert degree % (1 << q) == 0 and 2*degree % (3*q) == 0
    h = 2*degree//(3*q)
    D = degree-1
    pairs = [(0, 1)]
    first_outside = 2*degree
    residual = []
    for side in range(2):
        for j in range(1, degree):
            u = 2+side*D+j-1
            label = j % (1 << q)
            pairs.append((side, u))
            for i in range(q):
                if label & (1 << i):
                    pairs.extend((u, first_outside+i*h+k) for k in range(h))
            residual.append((D-h*popcount(label), u))
    # Havel--Hakimi realizes the residual sequence certified by Erdos--Gallai.
    while residual:
        residual.sort(reverse=True)
        count, u = residual.pop(0)
        if count == 0:
            assert all(r == 0 for r, _ in residual)
            break
        assert 0 < count <= len(residual) and residual[count-1][0] > 0
        for i in range(count):
            r, v = residual[i]
            pairs.append((u, v))
            residual[i] = (r-1, v)
    g = graph(first_outside+q*h, pairs)
    assert all(len(row) == degree for row in g)
    B = g[0] | g[1]
    assert len(B) == 2*degree
    Z = set(range(len(g)))-B
    assert all(g[z] <= B for z in Z)
    assert F(len(B), degree)+F(sum(len(g[z] & B) for z in Z), degree**2) == F(8, 3)
    for j in range(q+1):
        for hit in combinations(range(q), j):
            removed = set().union(*(g[first_outside+i*h] for i in hit))
            assert len(B-removed) == 2*degree//2**j
            assert len(g[0]-removed) == len(g[1]-removed) == degree//2**j
    return g


def family_checks():
    for k in (1, 2, 3):
        _, rows = blow_check(cycle(5), k)
        assert all(popcount(row) == 5*k*k-1 for row in rows)
    for a in (1, 2, 5):
        _, rows = blow_check(bipartite(a), 2)
        assert len(rows) == 4*a*a and all(popcount(row) == len(rows)-1 for row in rows)
    for s in range(2, 7):
        for k in (1, 2):
            ordered, rows = blow_check(prism(s), k)
            if s < 4:
                assert all(popcount(row) == len(rows)-1 for row in rows)
                continue
            index = {e: i for i, e in enumerate(ordered)}
            clique = []
            partners = set()
            for z, (x, y) in enumerate(ordered):
                i, j = x//k, y//k
                if i >= s:
                    continue
                clique.append(z)
                if j >= s:
                    assert popcount(rows[z]) == len(rows)-1
                    continue
                shift = 2 if j-i in (1, s-1) else 1
                u = (s+(i+shift) % s)*k+x % k
                v = (s+(j+shift) % s)*k+y % k
                w = index[tuple(sorted((u, v)))]
                assert w not in partners and not (rows[z] & (1 << w))
                partners.add(w)
            assert len(clique)+len(partners) == len(rows)
            assert all(rows[u] & (1 << v) for u, v in combinations(clique, 2))
            assert F(len(clique), (s*k)**2) == F(s+1, 2*s)
    a, b = (dyadic_component(i, 12) for i in (1, 2))
    mix = graph(len(a)+len(b), edges(a)+[(u+len(a), v+len(a)) for u, v in edges(b)])
    lifted, _ = blow_check(mix, 2)
    cutoffs = [F(159, 50)-omega for omega in (F(5, 4), F(2607, 1987))]
    assert all((c+o)/2 == F("1.59") < F("1.5924")
               for c, o in zip(cutoffs, (F(5, 4), F(2607, 1987))))
    return {"prism_orders": list(range(2, 7)), "component_list_cutoffs": list(map(str, cutoffs)),
            "dyadic_test_degree": 12, "dyadic_blowup_edges": len(lifted), "dyadic_M": "8/3"}

def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def race_check():
    B, D = set(range(3)), set(range(3, 6))
    neighborhoods = [{3, 4}, {4}, {3, 5}]
    subsets = [set(a) for j in range(4) for a in combinations(range(3), j)]
    profile = [F((-2)**i, i+1) for i in range(4)]
    differences = [sum((-1)**(j-i)*choose(j, i)*profile[i] for i in range(j+1))
                   for j in range(4)]
    for m in range(7):
        counts = [0]*len(subsets)
        histogram = Counter()
        for pi in itertools.permutations(range(6)):
            used = set(itertools.takewhile(D.__contains__, pi[:m]))
            hit = {b for b in B if neighborhoods[b] & used}
            histogram[len(B-hit)] += 1
            for i, a in enumerate(subsets):
                counts[i] += bool(hit & a)
        moment_value = F(0)
        for a, observed in zip(subsets, counts):
            d = len(set().union(*(neighborhoods[b] for b in a)))
            h = F(d, 3+d)*(1-F(choose(3-d, m), choose(6, m)))
            assert F(observed, 720) == h
            moment_value += differences[len(a)]*(1-h)
        assert moment_value == sum(profile[u]*w for u, w in histogram.items())/720
    R = sum(map(len, neighborhoods))
    assert sum(F(len(a), 3+len(a)) for a in neighborhoods) <= F(3*R, 9+R)
    return {"orders": 720, "truncations": 7, "subsets": 8}


def pivot_check(g, B, D):
    hit = Counter()
    total = 0
    for pi in itertools.permutations(range(len(g))):
        total += 1
        pivots = set()
        for z in itertools.takewhile(lambda v: v not in B, pi):
            if not (g[z] & pivots):
                pivots.add(z)
        for b in B:
            hit[b] += bool(g[b] & pivots & D)
    for b in B:
        A = g[b] & D
        low = sum(F(1, len(B | A | g[z])) for z in A)
        assert F(hit[b], total) >= low >= F(len(A), len(B)+len(A)+max(map(len, g)))
    return total


def witness_check(g, edge):
    B = g[edge[0]] | g[edge[1]]
    O = set(range(len(g)))-B
    competitors = [(b, z, (g[b] | g[z]) & O) for b in B for z in g[b] & O]
    checked = 0
    for pi in itertools.permutations(range(len(g))):
        pos = {v: i for i, v in enumerate(pi)}
        cutoff = min(pos[b] for b in B)
        witnessed = set()
        for b, z, race in competitors:
            if pos[z] < cutoff and all(pos[z] <= pos[w] for w in race):
                assert b not in witnessed
                witnessed.add(b)
        removed = set()
        for v in pi:
            if v in removed:
                continue
            if v in B:
                assert witnessed <= removed & B
                break
            removed.update(g[v] | {v})
        else:
            raise AssertionError("a root endpoint must survive until a pivot in B")
        checked += 1
    return checked


def polar(p):
    def norm(x):
        inverse = pow(next(a for a in x if a % p), -1, p)
        return tuple(a*inverse % p for a in x)

    points = sorted({norm(x) for x in itertools.product(range(p), repeat=4) if any(x)})
    index = {x: i for i, x in enumerate(points)}
    q, d = (p+1)*(p*p+1), p+1
    assert len(points) == q
    lines = set()
    for i, j in combinations(range(q), 2):
        x, y = points[i], points[j]
        if (x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]) % p == 0:
            line = {j}
            for t in range(p):
                line.add(index[norm(tuple(a+t*b for a, b in zip(x, y)))])
            lines.add(tuple(sorted(line)))
    lines = sorted(lines)
    assert len(lines) == q and all(len(line) == d for line in lines)
    inc = [{j for j, line in enumerate(lines) if i in line} for i in range(q)]
    adjacent = [{j for j in range(q) if i != j and inc[i] & inc[j]} for i in range(q)]
    assert all(len(row) == d for row in inc)
    assert all(len(row) == p*d for row in adjacent)
    for i, j in combinations(range(q), 2):
        ij = inc[i] & inc[j]
        assert len(ij) == int(j in adjacent[i])
        common = adjacent[i] & adjacent[j]
        assert len(common) == (p-1 if ij else p+1)
        if ij:
            # Every collinear triangle lies on this single line.
            assert common <= set(lines[next(iter(ij))])
    roots = (p-1, -p-1)
    assert all(a*a+2*a == p*p-1 for a in roots)
    assert [d+a for a in roots] == [2*p, 0]
    # Trace and dimension uniquely give positive multiplicities off constants.
    mult = F(-p*d-(q-1)*roots[1], roots[0]-roots[1])
    assert mult.denominator == 1 and 0 < mult < q-1
    result = {"points": q, "lines": q, "degree": d, "common_neighbors": [p-1, p+1],
              "nonconstant_eigenvalues": list(roots),
              "multiplicities": [int(mult), q-1-int(mult)], "second_singular_value_squared": 2*p}
    if p == 2:
        N = q+1
        g = graph(2*N, ((i, N+j) for i in range(N) for j in range(N)
                        if i >= q or j >= q or j not in inc[i]))
        ordered, rows = conflict_rows(g)
        full = (1 << len(rows))-1
        comp = [full ^ row ^ (1 << i) for i, row in enumerate(rows)]
        assert len(rows) == N*N-d*q and max(map(len, g)) == N
        assert any(comp)
        for u, (x, y) in enumerate(ordered):
            if x >= q or y-N >= q:
                assert comp[u] == 0
            assert all(not (comp[u] & comp[v]) for v in indices(comp[u]))
        pack_check(rows)
        v, inner = N*N-q*q, q*q-d*q
        assert v+F(inner, 2) == F(len(rows)+v, 2)
        result.update(corner_alpha=2, universal_outside=v, corner_edges=inner,
                      dual_lower=str(v+F(inner, 2)))
    return result


def petersen():
    pairs = [(i, (i+1) % 5) for i in range(5)]
    pairs += [(5+i, 5+(i+2) % 5) for i in range(5)]
    return graph(10, pairs+[(i, i+5) for i in range(5)])


def cliques(rows):
    """Enumerate nonempty cliques once, with increasing vertex indices."""
    def extend(prefix, eligible):
        while eligible:
            bit = eligible & -eligible
            eligible ^= bit
            clique = prefix | bit
            yield clique
            yield from extend(clique, eligible & rows[bit.bit_length()-1])
    return extend(0, (1 << len(rows))-1)


def fractional_certificate(g):
    _, rows = conflict_rows(g)
    full = (1 << len(rows))-1
    compatible = [full ^ row ^ (1 << i) for i, row in enumerate(rows)]
    sets = list(cliques(compatible))
    alpha = max(popcount(a) for a in sets)
    largest = [a for a in sets if popcount(a) == alpha]
    counts = [sum((a >> i) & 1 for a in largest) for i in range(len(rows))]
    assert min(counts) == max(counts) > 0
    primal_weight, dual_weight = F(1, counts[0]), F(1, alpha)
    assert all(n*primal_weight >= 1 for n in counts)
    assert all(popcount(a)*dual_weight <= 1 for a in sets)
    value = len(largest)*primal_weight
    assert value == len(rows)*dual_weight
    return {"value": str(value), "alpha": alpha, "maximum_sets": len(largest),
            "primal_weight": str(primal_weight), "dual_weight": str(dual_weight)}


def forest(g, rng, cutoff=1.0, check=False):
    clocks = [rng.random() for _ in g]
    covered, previous_leaves, selected = set(), set(), []
    for x in sorted(range(len(g)), key=clocks.__getitem__):
        if clocks[x] > cutoff:
            break
        if x in covered:
            continue
        leaves = sorted(g[x]-covered)
        rng.shuffle(leaves)
        for i, y in enumerate(leaves):
            if check:
                extra = len(previous_leaves & (g[y]-g[x]-{x}))
                expected = len(g[x])-len(leaves)+i+extra
                B = g[x] | g[y]
                actual = sum(u in B or v in B for u, v in selected)
                assert expected == actual <= len(B & covered)+i
            selected.append((x, y))
        covered.update(leaves)
        covered.add(x)
        previous_leaves.update(leaves)
    return len(selected)


def random_regular(rng, n=300):
    # The starting circulant is 5-regular. Every accepted switch preserves degrees.
    pairs = [(i, (i+j) % n) for i in range(n) for j in (1, 2)]
    pairs.extend((i, i+n//2) for i in range(n//2))
    g = graph(n, pairs)
    for _ in range(12*n):
        i, j = rng.sample(range(len(pairs)), 2)
        a, b = pairs[i]
        c, d = pairs[j]
        if rng.getrandbits(1):
            c, d = d, c
        if len({a, b, c, d}) != 4 or c in g[a] or d in g[b]:
            continue
        for x, y in ((a, b), (c, d)):
            g[x].remove(y)
            g[y].remove(x)
        for x, y in ((a, c), (b, d)):
            g[x].add(y)
            g[y].add(x)
        pairs[i], pairs[j] = (a, c), (b, d)
    assert all(len(row) == 5 for row in g)
    return g


def projective_plane_3():
    p = 3
    pts = [(1, a, b) for a, b in itertools.product(range(p), repeat=2)]
    pts += [(0, 1, a) for a in range(p)]+[(0, 0, 1)]
    return graph(26, ((i, 13+j) for i, x in enumerate(pts) for j, y in enumerate(pts)
                      if sum(a*b for a, b in zip(x, y)) % p == 0))


def slot_check(g):
    ordered = [(u, v) for u, row in enumerate(g) for v in sorted(row)]
    compatible = [0]*len(ordered)
    for i, (x, y) in enumerate(ordered):
        B = g[x] | g[y]
        assert not (g[x] & g[y])
        compatible[i] = mask(j for j, (u, v) in enumerate(ordered)
                             if i != j and (u == x or (u not in B and v not in B)))
    full = (1 << len(g))-1
    nonadj = [full ^ (1 << u) ^ mask(row) for u, row in enumerate(g)]
    alpha = max(popcount(c) for c in cliques(nonadj))
    maximum = max(popcount(c) for c in cliques(compatible))
    assert maximum <= alpha
    return [maximum, alpha]


def batch_check():
    lists = [mask(a) for a in combinations(range(10), 5)]
    full = (1 << 10)-1
    for palette in range(full+1):
        assert any((s & palette) == 0 or (s & (full ^ palette)) == 0 for s in lists)
    return full+1


def sampling(seed):
    rng = random.Random(seed)
    five = blowup(cycle(5), 4)
    hosts = (five, bipartite(8), graph(9, combinations(range(9), 2)), petersen(),
             projective_plane_3(), random_regular(rng), dyadic_component(2, 12))
    sizes = [forest(g, rng, check=True) for g in hosts]
    prefix = [forest(g, rng, cutoff=0.18, check=True) for g in hosts]
    assert sizes[:3] == [12, 8, 8]
    trials = 4096
    empirical = F(sum(forest(five, rng, 0.18) for _ in range(trials)), trials)
    a = (1-F(9, 50))**4
    expected = 4*(3-F(5, 3)*a*a-F(4, 3)*a**5)
    assert abs(empirical-expected) < F(2, 3)
    m = 20
    missing = F(sum(m-len({rng.randrange(m) for _ in range(m)}) for _ in range(trials)), trials)
    expectation = m*F(m-1, m)**m
    assert abs(missing-expectation) < F(2, 3)
    return {"seed": seed, "trials_per_mean": trials, "full_forest_sizes": sizes,
            "prefix_forest_sizes": prefix, "five_cycle_mean": str(empirical),
            "five_cycle_expectation": str(expected), "one_round_uncovered_mean": str(missing),
            "one_round_uncovered_expectation": str(expectation)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=17, help="seed for finite sampling checks")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    exact = {"hall": {name: hall_certificate(row) for name, row in ROWS.items()},
             "credits": credit_checks(), "mixtures": dyadic_profiles(), "race": race_check(),
             "conditional_rank_cases": rank_check(),
             "pivot_orders": [pivot_check(cycle(5), {0, 1}, {2, 3, 4}),
                              pivot_check(prism(3), {1, 4}, {0, 2, 5})],
             "witness_orders": {f"C{n}": witness_check(cycle(n), (0, 1)) for n in range(4, 8)},
             "families": family_checks(), "polar": {str(p): polar(p) for p in (2, 3)},
             "batch_partitions": batch_check(), "fractional": {}, "compatible_slots": {}}
    exact["witness_orders"]["K3,3"] = witness_check(bipartite(3), (0, 3))
    for name, base in (("C5", cycle(5)), ("Petersen", petersen())):
        original = fractional_certificate(base)
        lifted = fractional_certificate(blowup(base, 2))
        assert F(lifted["value"]) == 4*F(original["value"])
        exact["fractional"][name] = {"base": original, "double": lifted}
    # The generalized Petersen graph G(10,2) is the dodecahedral graph.
    dodeca = graph(20, [(i, (i+1) % 10) for i in range(10)]
                   + [(i, i+10) for i in range(10)]
                   + [(10+i, 10+(i+2) % 10) for i in range(10)])
    for name, g in (("Petersen", petersen()), ("dodecahedral", dodeca), ("C5[I2]", blowup(cycle(5), 2))):
        exact["compatible_slots"][name] = slot_check(g)
    summary = {"exact": exact, "sampling": sampling(args.seed)}
    output = Path(__file__).resolve().parents[1]/"verification_summary.json"
    staged = tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=output.parent,
                                         prefix=".verification-", delete=False)
    staged_path = Path(staged.name)
    try:
        with staged:
            json.dump(summary, staged, indent=2, sort_keys=True)
            staged.write("\n")
        staged_path.replace(output)
    finally:
        staged_path.unlink(missing_ok=True)
    print(f"All checks passed (seed {args.seed}). Wrote {output.name}.")


if __name__ == "__main__":
    main()

