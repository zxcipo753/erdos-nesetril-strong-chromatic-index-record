"""Exact arithmetic and finite graph certificates for the large degree proof.

This program uses no data files. Numerical margins are checked after dividing
by the indicated power of the degree bound, or coefficient by coefficient.
"""
from fractions import Fraction as F
from itertools import combinations, product


N0 = 10**1000
ALPHA = F(1, 10**120)
Z = F(1, 10**24)
BETA = F(1, 10**18)
TAU = F(1, 10**6)
DEPTH = 10**250
THETA = F(1, 10**126)
HALF = F(1, 2)
BASE = F(5, 4)
LOSS = F(17, 25)
FORCE = F(11, 20)


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def palette(n):
    return n*n + (n//2)**2


def extract_bounds(alpha=ALPHA, z=Z, beta=BETA):
    need(0 < 37500*alpha < z**4, "defect from reciprocal slack")
    need(BASE*(alpha + 20*z**4) < z**3, "clique size from blue incidence")
    need(2*z**3 + 2*BASE*z**2 <= 5*z**2, "high degree set lower bound")
    need(2*BASE <= (2*BASE + 5*z**2)*(1-z**2), "high degree set upper bound")
    need(2*BASE*z**2 + BASE*z**3 < 4*z**2, "edge cleanup")
    need(5*z**2 + 8*z <= 10*z and z**2 + 9*z <= 10*z, "vertex cleanup")
    lower = 2*BASE-10*z
    upper = 2*BASE+10*z
    need(3*(1-10*z)-3*z > upper, "triangle exclusion")
    need(1-30*z > 0 and 2*(10*z+F(1, 1-30*z)) < lower,
         "bipartite side capacities")
    need(2*upper < 6*(1-10*z), "odd girth bound")
    need(2*upper-5*(1-10*z) <= 70*z, "cycle coverage")
    need(5*80*z*HALF == 200*z and HALF-200*z > 20*z, "cycle replacement")
    need(250*z <= beta, "complete core sizes")


def island_bounds(beta=BETA, tau=TAU, force=FORCE, loss=LOSS):
    need(3*(HALF-beta-tau) > 1 and HALF-beta-tau > F(49, 100),
         "full parts and degree")
    need(5*(HALF+beta) < 3 and 7*(1-2*beta-2*tau) >= 6, "new vertex budget")
    need(5*(HALF+8*beta) < 3 and HALF-8*beta > F(49, 100),
         "enlarged part sizes")
    need(2*tau+7*beta <= 3*tau and 21*tau <= 1, "missing incidences")
    need(16*beta+3*tau <= 4*tau and 3*16+2 <= 50, "extra incidences")
    need(HALF-beta-3*tau-4*tau-14*beta > F(48, 100), "flank candidates")
    need(F(48, 100) > F(1, 8)+2*beta, "greedy flank mates")
    need(N0 >= 72 and 7*F(1, 8) <= 1, "pair rounding and upper budget")
    need(54*tau*100 < 1, "matching saves against collisions")
    need(16*beta <= F(tau, 8), "exceptional endpoint charge")
    need(force > 0 and 4*force*F(49, 100) > 1, "forced crossing quadratic")
    need(tau-F(tau, 4) >= F(tau, 2) and HALF-beta-2*F(tau, 4) >= F(tau, 2),
         "two surviving opposite subsets")
    need((tau*HALF)**2*HALF == F(tau**2, 8) and 8*beta*HALF >= 4*beta,
         "protected link averaging")
    need(F(1, 2*N0) <= beta, "odd palette floor")
    need(1+16*tau+59*beta < BASE-beta, "distinct extra and pair colors")
    need(BASE-beta-beta-8*tau-50*beta > F(6, 5) > 7*beta, "old edge in Hall set")
    need(5*(HALF+8*beta)**2 <= BASE+50*beta, "ordinary edge ceiling")
    need(50+1+1+54 <= 110 and 110+2 <= 112, "Hall omission estimate")
    need(112*beta < min(F(tau**2, 8), F(1, 10**6)), "protected old link survives")
    need(3*(HALF-beta-F(1, 1000)) > F(149, 100), "three reached parts")
    need(loss*149 >= 100 and loss >= max(force, HALF), "joint reach charge")


def parity_bounds(beta=BETA, force=FORCE, loss=LOSS):
    need(F(49, 100)*5 > 2, "signed negative indices")
    need(HALF+8*beta <= F(501, 1000) and 2+80*beta <= 3, "signed incidence upper")
    need(HALF-20*beta >= F(499, 1000) and F(5, 2)+200*beta-1 < 2,
         "signed slack lower")
    need(loss*501 <= 341 and 3*loss+4 <= 7, "blocked colors upper")
    need(499-341 == 158 and 100-9 >= 90, "matching reserve")
    need(5*158 > 500 and 90*F(1, 10) > HALF, "large odd cases")
    need(3*F(158, 1000)-HALF+F(9, 10)*F(1, 9) > 0, "three units with a hole")
    need(HALF+8*beta+F(2, 10) < F(149, 100) and F(2, 10) < F(49, 100),
         "one-unit reaches")
    need(2+4 <= 1+100, "one-unit marks")
    need(3*501 == 1503 and 3*499-500 == 997 and force*1503 < 997,
         "three units without exterior blocker")
    need(loss*F(3, 2)-1 < HALF-F(1, 2*N0) and force*F(3, 2) <= 1,
         "three-unit saturated support")


def walk_bounds(n=N0, alpha=ALPHA, t=DEPTH, theta=THETA, act=None):
    d = 2*n*n
    k = alpha*d//200
    p = F(1, 10**5*t) if act is None else act
    rho = 1-alpha*HALF
    need(alpha*d >= 400 and k >= F(alpha*d, 400), "reserve rounding")
    # Replace k by its real upper bound so the comparison persists for larger n.
    need(n+5*F(alpha*d, 200)+t <= F(alpha*d, 16), "frozen list loss")
    need(3*k < n*n and 2*palette(n) >= 5*n*n*HALF-n, "main palette sizes")
    need(1-alpha <= rho*(1-alpha*F(1, 4)) and 1-alpha*F(1, 4) >= F(4, 5),
         "clique contraction")
    need(t >= 1 and (2*t+1) < 10*t and 50*t*t <= d*theta, "opening marginals")
    need(rho*(1+alpha*HALF) <= 1 and (1+t*alpha*HALF)*theta > 1,
         "arrival tail")
    need(theta*128*400 <= alpha, "endpoint load")
    need(0 < p < 1 and p*(t+1)+5*p*t <= 7*p*t < F(1, 512),
         "proposal conflicts")
    lam = F(1, 512)
    need(8*lam < 1 and 16*lam*16 <= 1-8*lam, "forest exponential moment")
    need(F(1, 4)*HALF-F(1, 16) >= F(1, 16), "forest tail")
    need(HALF*F(1, 16)-F(1, 128) >= F(1, 64), "endpoint tail")
    need(HALF*F(1, 8) >= F(1, 64) and HALF*F(1, 16) >= F(1, 64),
         "start tails")
    need(2*(2*t+2) == 4*t+4 and 8*t+20 < F(p*alpha*n, 25600),
         "local dependency margin")
    need(HALF*F(1, 4)-F(1, 16) >= F(1, 16) and HALF+p*F(1, 16) < 1,
         "round contraction")


def sizes(n):
    a = n//2
    return a, a, n-a, n-a, a


def deficits(n, ns):
    return tuple(n-ns[i-1]-ns[(i+1) % 5] for i in range(5))


def edge_count(ns):
    return sum(ns[i]*ns[i-1] for i in range(5))


def invert(n, ds):
    s = sum(ds)
    need((n-s) % 2 == 0, "deficit parity")
    return tuple((n-s)//2+ds[i-2]+ds[(i+2) % 5] for i in range(5))


def arithmetic_sweeps():
    signed = 0
    for n in (20, 21):
        for xs in product(range(-3, 4), repeat=5):
            ns = tuple(n//2+x for x in xs)
            ds = deficits(n, ns)
            s = sum(ds)
            h = tuple(2*u-n for u in ns)
            need(invert(n, ds) == ns and sum(h) == -s, "inverse size identity")
            need(max(map(abs, h)) <= sum(map(abs, ds)), "signed deviation norm")
            need(4*edge_count(ns) == 5*n*n-2*n*s+edge_count(h),
                 "link count identity")
            need(sum(2*u*v for u, v in zip(ns, ds)) == n*s+sum(u*v for u, v in zip(h, ds)),
                 "incidence identity")
            signed += 1
    profiles = 0
    for n in (5, 7, 11, 101, N0+1):
        a = n//2
        for ds in product(range(4), repeat=5):
            if sum(ds) not in (1, 3):
                continue
            ns = invert(n, ds)
            need(deficits(n, ns) == ds and min(ns) >= 1, "odd profile")
            gap = palette(n)-edge_count(ns)
            cap = sum(u*v for u, v in zip(ns, ds))
            if sum(ds) == 1:
                need(gap == 0 and cap == a, "one unit equality")
            elif all(ds[i]+ds[i-1] for i in range(5)):
                need(gap == n and cap == 3*a+1 and max(ds) == 1, "cover profile")
                need(all(ds[i] == 0 or min(ds[i-1], ds[(i+1) % 5]) == 0
                         for i in range(5)), "zero neighbor in cover")
                need(all(ns[i] == a for i in range(5) if ds[i] == 0), "zero part sizes")
            else:
                need(gap >= n-2, "three units link count")
            profiles += 1
    need((signed, profiles) == (33614, 200), "arithmetic sweep sizes")
    print("Signed size identities", signed, "odd profiles", profiles)


def edge(x, y):
    return (x, y) if x < y else (y, x)


def parts(ns, start=0):
    result = []
    for size in ns:
        result.append(tuple(range(start, start+size)))
        start += size
    return tuple(result)


def vertices(c):
    return {x for group in c for x in group}


def links(c):
    return {edge(x, y) for i in range(5) for x in c[i] for y in c[i-1]}


def neighborhoods(g):
    adj = {}
    for x, y in g:
        need(x < y, "loop or noncanonical edge")
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    return adj


def conflict(adj, e, f):
    x, y = e
    u, v = f
    # The two endpoints of e belong to the union of their open neighborhoods.
    return u in adj[x] or v in adj[x] or u in adj[y] or v in adj[y]


def audit_coloring(n, g, colors, complete=True):
    adj = neighborhoods(g)
    need(all(len(s) <= n for s in adj.values()), "maximum degree")
    need(set(colors) <= g, "painted nonedge")
    if complete:
        need(len(colors) == len(g), "unpainted edge")
    groups = {}
    for e, color in colors.items():
        need(0 <= color < palette(n), "palette violation")
        groups.setdefault(color, []).append(e)
    # Independent of the neighborhood predicate used during construction.
    for group in groups.values():
        for e, f in combinations(group, 2):
            need(not set(e).intersection(f), "equal colors meet")
            need(all(edge(x, y) not in g for x in e for y in f), "equal colors see a link")
    return len(groups)


def check_clique(g, subset):
    adj = neighborhoods(g)
    need(set(subset) <= g, "clique uses nonedge")
    need(all(conflict(adj, e, f) for e, f in combinations(subset, 2)), "nonclique")


def reciprocal(n, g, subset):
    check_clique(g, subset)
    adj = neighborhoods(g)
    red = neighborhoods(subset)
    q = len(subset)
    b = sum(len(s)*(n-len(s)) for s in red.values())
    t6 = 2*sum(len(red[x] & red[y]) for x, y in subset)
    delta = F(b+t6, 2*q*n)
    phi = F(0)
    blue = 0
    for e in subset:
        closed = sum(conflict(adj, e, f) for f in g)
        blue += closed-q
        phi += F(2, 5*n*n-2*closed)
    need(blue <= 2*n*b and phi <= F(2*q, 5*n*n-2*q)+F(8*b, n**3),
         "blue incidence comparison")
    need(phi <= 1-F(delta, 37500) and F(q, n*n) <= BASE-F(delta, 200),
         "sample reciprocal stability")
    return phi, delta


def check_pairs(g, ordinary, pairs):
    used = set()
    for e, f in pairs:
        need(e in ordinary and f in ordinary, "pair outside ordinary edges")
        need(e not in used and f not in used, "reused flanking edge")
        need(set(e).isdisjoint(f), "pair shares endpoint")
        need(not any(edge(x, y) in g for x in e for y in f), "pair has cross edge")
        used.update((e, f))
    return used


def check_hole_matching(holes, chosen):
    endpoints = set()
    for e in chosen:
        need(e in holes, "matched present edge")
        need(endpoints.isdisjoint(e), "matched holes intersect")
        endpoints.update(e)
    need(all(not endpoints.isdisjoint(e) for e in holes), "hole matching not maximal")
    return endpoints


def flanking_pairs(g, c):
    ordinary = links(c) & g
    holes = links(c)-ordinary
    chosen = []
    endpoints = set()
    for e in sorted(holes):
        if endpoints.isdisjoint(e):
            chosen.append(e)
            endpoints.update(e)
    need(endpoints == check_hole_matching(holes, chosen), "matched endpoint set")
    pairs = []
    for x, y in chosen:
        if not any(x in c[i] and y in c[(i+1) % 5] for i in range(5)):
            x, y = y, x
        i = next(j for j in range(5) if x in c[j])
        need(y in c[(i+1) % 5], "orientation of missing link")
        right = [b for b in c[(i+2) % 5] if b not in endpoints
                 and edge(y, b) in g and edge(x, b) not in g]
        for a in c[i-1]:
            if a in endpoints or edge(x, a) not in g or edge(y, a) in g:
                continue
            # Use every available mate in the small examples.
            for b in right:
                if edge(a, b) not in g:
                    pairs.append((edge(x, a), edge(y, b)))
                    right.remove(b)
                    break
    check_pairs(g, ordinary, pairs)
    return pairs, len(chosen)


def representatives(rows):
    """Find distinct representatives by alternating paths."""
    owner = {}

    def search(e, seen):
        for j in sorted(rows[e]):
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or search(owner[j], seen):
                owner[j] = e
                return True
        return False

    for e in sorted(rows, key=lambda f: (len(rows[f]), f)):
        need(search(e, set()), "Hall obstruction")
    result = {e: j for j, e in owner.items()}
    need(set(result) == set(rows) and all(j in rows[e] for e, j in result.items()),
         "matching output")
    return result


def exterior_of(g, c):
    inside = vertices(c)
    return {e for e in g if inside.isdisjoint(e)}


def completed(n, g, c, frozen, pairs):
    """Freeze the exterior, then color extras, pairs, and ordinary singletons."""
    need(set(frozen) == exterior_of(g, c), "wrong frozen domain")
    audit_coloring(n, g, frozen, False)
    adj = neighborhoods(g)
    ordinary = links(c) & g
    used = check_pairs(g, ordinary, pairs)
    colors = dict(frozen)
    paint = set(range(palette(n)))
    bans = {e: {j for f, j in frozen.items() if conflict(adj, e, f)}
            for e in g-set(frozen)}
    extra = g-set(frozen)-ordinary
    assigned = set()
    for e in sorted(extra):
        allowed = paint-bans[e]-assigned
        need(allowed, "extra edge list empty")
        i = next(i for i in range(5) if any(v in c[i] for v in e))
        old = [edge(a, b) for a in c[i-2] for b in c[(i+2) % 5]
               if edge(a, b) in ordinary and not conflict(adj, e, edge(a, b))]
        good = [j for j in sorted(allowed) if 2*sum(j not in bans[f] for f in old) >= len(old)]
        need(good, "opposite link protection")
        j = good[0]
        colors[e] = j
        assigned.add(j)
    pair_colors = set()
    for e, f in pairs:
        options = paint-assigned-bans[e]-bans[f]
        need(options, "pair list empty")
        j = min(options)
        colors[e] = colors[f] = j
        pair_colors.add(j)
        assigned.add(j)
    rows = {}
    for e in ordinary-used:
        rows[e] = paint-pair_colors-bans[e]-{colors[f] for f in extra if conflict(adj, e, f)}
    colors.update(representatives(rows))
    need(all(colors[e] == j for e, j in frozen.items()), "frozen color moved")
    audit_coloring(n, g, colors)
    return colors


def star(g, v, leaves, first_color=0):
    result = {}
    for i, u in enumerate(leaves):
        e = edge(v, u)
        need(e not in g, "duplicate star edge")
        g.add(e)
        result[e] = first_color+i
    return result


def baseline_and_holes(n):
    c = parts(sizes(n))
    g = links(c)
    k = palette(n)
    need(len(g) == k == (5*n*n-(n % 2)*(2*n-1))//4 <= 5*n*n//4,
         "attaining edge count")
    need(audit_coloring(n, g, completed(n, g, c, {}, [])) == k, "attaining palette")
    phi, delta = reciprocal(n, g, g)
    need((phi == 1) == (n % 2 == 0) and (delta == 0) == (n % 2 == 0),
         "sharp clique parity")
    bip = {edge(x, y) for x in range(n) for y in range(n, 2*n)}
    need(reciprocal(n, bip, bip) == (F(2, 3), 0), "defect alone is insufficient")
    count = 0
    savings = 0
    for i in range(5):
        for x, y in product(c[i], c[(i+1) % 5]):
            h = g-{edge(x, y)}
            left = {edge(x, a) for a in c[i-1]}
            right = {edge(y, b) for b in c[(i+2) % 5]}
            adj = neighborhoods(h)
            nonconflicts = sum(not conflict(adj, e, f) for e, f in combinations(h, 2))
            need(nonconflicts == len(left)*len(right), "single deletion pair count")
            pairs, r = flanking_pairs(h, c)
            shorter = min((left, right), key=len)
            need(r == 1 and len(pairs) == len(shorter), "single deletion saving")
            colors = completed(n, h, c, {}, pairs)
            lower = h-shorter
            check_clique(h, lower)
            need(len(set(colors.values())) == len(lower), "single deletion optimality")
            count += 1
            savings += len(pairs)
    need(count == k, "single deletion coverage")
    return count, savings


def perturbations(n):
    c = parts(sizes(n))
    base = links(c)
    k = palette(n)
    a = n//2
    examples = []
    x, y = c[0][0], c[1][0]

    def test(name, g, frozen, matching, minimum, excess=True):
        pairs, r = flanking_pairs(g, c)
        need(r == matching and len(pairs) >= minimum, name+" packing")
        if excess:
            need(len(g) > k, name+" edge excess")
        out = completed(n, g, c, frozen, pairs)
        need(len(set(out.values())) <= k, name+" color count")
        examples.append((name, len(pairs)))
        return out

    # Two missing links share their middle endpoint. Refill that endpoint.
    for j, name in ((0, "within"), (2, "chord")):
        other = c[j][1]
        g = base-{edge(x, y), edge(other, y)}
        g.update((edge(x, other), edge(y, 100), edge(y, 101)))
        test(name, g, {}, 1, a-1)
    # A center touching both ends of a missing link, with an exterior star.
    g = base-{edge(x, y)}
    g.update((edge(x, 100), edge(y, 100)))
    frozen = star(g, 100, range(101, 101+n-2))
    test("outside center", g, frozen, 1, a)
    # One true triangle in the perturbation.
    g = base-{edge(x, y), edge(c[0][1], c[1][1])}
    g.update((edge(x, 100), edge(c[1][1], 100), edge(y, 101)))
    test("triangle", g, {}, 2, 2*a)
    # Many holes at one vertex. The opposite flanks still supply a matching.
    g = base-{edge(x, v) for v in c[1]}
    g.update(edge(x, 100+i) for i in range(a))
    g.update(edge(v, 200+i) for i, v in enumerate(c[1]))
    test("colliding holes", g, {}, 1, a)
    # One outside vertex splits its degree between the core and private leaves.
    g = base-{edge(u, v) for u, v in zip(c[0], c[1])}
    g.update(edge(u, 100) for u in c[0])
    frozen = star(g, 100, range(101, 101+n-a))
    test("split vertex", g, frozen, a, a*a)
    # First finish the second island, then reinsert the first.
    c2 = parts(sizes(n), 50)
    u, v = c2[0][0], c2[1][0]
    second = links(c2)-{edge(u, v)}
    frozen = completed(n, second, c2, {}, flanking_pairs(second, c2)[0])
    g = (base-{edge(x, y)}) | second
    g.add(edge(x, u))
    test("bridge", g, frozen, 1, a)
    g.add(edge(y, v))
    test("two bridges", g, frozen, 1, a)
    if n % 2:
        # No slack on the ordinary clique even with a spare stub at every A0 vertex.
        g = base | {edge(x, c[0][1])}
        out = test("odd internal", g, {}, 0, 0)
        need(len(set(out.values())) == k, "odd internal exact reuse")
        g = set(base)
        frozen = {}
        for i, t in enumerate(c[0]):
            center = 100+i*20
            g.add(edge(t, center))
            frozen.update(star(g, center, range(center+1, center+n)))
        out = test("odd exterior", g, frozen, 0, 0)
        need(len(set(out.values())) == k, "odd exterior exact reuse")
        g2 = links(c2)
        frozen = completed(n, g2, c2, {}, [])
        out = test("odd tight bridge", base | g2 | {edge(x, u)}, frozen, 0, 0)
        need(len(set(out.values())) == k, "odd tight bridge exact reuse")
    return examples


def check_frozen_clique(n, g, q, frozen):
    audit_coloring(n, g, frozen, False)
    check_clique(g, q)
    need(set(frozen).isdisjoint(q), "target is frozen")
    adj = neighborhoods(g)
    blocked = set.intersection(*({j for f, j in frozen.items() if conflict(adj, e, f)}
                                 for e in q))
    need(palette(n)-len(blocked) >= len(q), "frozen clique loses too many colors")


def island_first(n):
    a = n//2
    k = palette(n)
    xy = edge(0, 1)
    g = {xy}
    frozen = {}
    bridge = (list(range(n-1)), list(range(n-1, 2*n-2)))
    rest = list(range(2*n-2, k))
    cut = k//2-(n-1)
    targets = (bridge[1]+rest[:cut], bridge[0]+rest[cut:])
    cases = []
    for s in (0, 1):
        seq = targets[s]
        need(n-1 <= len(seq) <= (n-1)**2, "attachment star coverage")
        for j in range(n-1):
            c = parts((a-1, a, a, a, a), 100*(1+j+s*(n-1)))
            e = links(c)
            u = c[1][0]
            b = edge(s, u)
            local = sorted(f for f in e if u in f)
            need(len(e) == k-n and len(local) == n-1, "shrunken copy")
            colors = {f: seq[(j*(n-1)+i) % len(seq)] for i, f in enumerate(local)}
            unused = set(range(k))-set(bridge[s])-set(colors.values())
            colors.update(zip(sorted(e-set(local)), sorted(unused)))
            colors[b] = bridge[s][j]
            frozen.update(colors)
            g.update(colors)
            cases.append((c, e | {b}))
    need(set(frozen) == g-{xy}, "first-order domain")
    audit_coloring(n, g, frozen, False)
    # Verify a complete coloring by the reverse order on exactly the same graph.
    stage = {xy}
    valid = {xy: 0}
    for c, add in cases:
        stage = stage | add
        valid = completed(n, stage, c, valid, [])
    need(stage == g, "reverse construction domain")
    audit_coloring(n, g, valid)
    return n, g, {xy}, frozen


def boundary_first(n):
    a = n//2
    c = parts((a, a+1, a, a, a))
    q = links(c)
    g = set(q)
    exterior = {}
    boundary = {}
    index = 0
    for i in (1, 3, 4):
        for j, u in enumerate(c[i]):
            center = 100+20*index
            index += 1
            g.add(edge(u, center))
            boundary[edge(u, center)] = n-1+j+(a+1 if i == 3 else 0)
            exterior.update(star(g, center, range(center+1, center+n)))
    frozen = dict(exterior)
    frozen.update(boundary)
    need(set(frozen) == g-q and len(q) == palette(n)-n, "second-order domain")
    audit_coloring(n, g, frozen, False)
    valid = completed(n, g, c, exterior, [])
    audit_coloring(n, g, valid)
    # Direct K-1 construction in the order comparison. Each opposite link
    # has a private set of edges paired to the crossings of one part.
    direct = dict(exterior)
    color = n-1
    for i in (1, 3, 4):
        mates = [edge(x, y) for x in c[i-2] for y in c[(i+2) % 5]]
        crossing = [e for e in sorted(boundary) if e[0] in c[i]]
        need(len(mates) >= len(crossing) == len(c[i]), "direct opposite capacity")
        for e, f in zip(crossing, mates):
            direct[e] = direct[f] = color
            color += 1
    for f in sorted(q-set(direct)):
        direct[f] = color
        color += 1
    need(audit_coloring(n, g, direct) == palette(n)-1, "direct boundary repair")
    return n, g, q, frozen


def check_crossing(n, adj_counts, full):
    total = sum(adj_counts)
    need(total <= n, "exterior over capacity")
    need(all(adj_counts[i]*100 >= 49*n for i in full), "spurious full part")
    need(all((i+2) % 5 not in full for i in full), "unabsorbed full pair")
    forced = sum(adj_counts[i] for i in range(5) if
                 (i+2) % 5 in full or (i-2) % 5 in full)
    need(forced <= max(0, total-F(49*n, 100)), "forced count")
    need(n*forced <= FORCE*total*total, "forced quadratic")
    need(n*forced+LOSS*total*(n-total) <= LOSS*total*n, "coupled charge")


def local_sweeps():
    count = 0
    for row in product((0, 1, 10, 25, 40, 49, 50), repeat=5):
        if sum(row) > 100:
            continue
        for flags in product(*[(0, 1) if v >= 49 else (0,) for v in row]):
            full = {i for i, x in enumerate(flags) if x}
            if all((i+2) % 5 not in full for i in full):
                check_crossing(100, row, full)
                count += 1
    covers = 0
    for bits in product((0, 1), repeat=5):
        if all(bits[i] or bits[i-1] for i in range(5)):
            need(sum(bits) >= 3, "cover lower bound")
            covers += 1
    need(covers == 11, "five-cycle covers")
    print("Exterior incidence profiles", count, "cycle covers", covers)


def negative_controls():
    passed = []

    def reject(label, expected, fn, *args, **kwargs):
        try:
            fn(*args, **kwargs)
        except RuntimeError as exc:
            need(str(exc) == expected, label+" wrong rejection "+str(exc))
            passed.append(label)
            print("REJECT", label, "-", expected)
            return
        raise RuntimeError("accepted "+label)

    reject("excessive clique threshold", "defect from reciprocal slack",
           extract_bounds, alpha=F(1, 10**98))
    reject("too tight a core", "complete core sizes", extract_bounds, beta=Z)
    reject("unprotected large omitted set", "protected old link survives",
           island_bounds, beta=F(1, 10**14))
    reject("undercharged dense outside vertex", "forced crossing quadratic",
           island_bounds, force=HALF)
    reject("cheap exterior exposure", "joint reach charge", island_bounds, loss=F(2, 3))
    reject("excess loss in odd cases", "blocked colors upper", parity_bounds, loss=F(7, 10))
    reject("too short a walk", "arrival tail", walk_bounds, t=10**100)
    reject("overactive proposals", "proposal conflicts", walk_bounds, act=F(1, DEPTH))
    reject("late opening", "endpoint load", walk_bounds, theta=ALPHA)
    reject("unaffordable frozen palette", "frozen list loss", walk_bounds, n=10**160)
    reject("incorrect total parity", "deficit parity", invert, 7, (0, 0, 0, 0, 0))
    reject("double full outside", "unabsorbed full pair", check_crossing,
           100, (50, 0, 50, 0, 0), {0, 2})
    reject("false full flag", "spurious full part", check_crossing,
           100, (48, 0, 0, 0, 0), {0})
    reject("excess exterior incidence", "exterior over capacity", check_crossing,
           100, (50, 50, 1, 0, 0), set())
    for n in (5, 7):
        a = n//2
        wrong = links(parts((a, a, a+1, a, a+1)))
        reject("separated large parts "+str(n), "maximum degree", audit_coloring,
               n, wrong, {}, False)
    c = parts(sizes(6))
    g = links(c)
    x, y, a, b = c[0][0], c[1][0], c[4][0], c[2][0]
    middle = edge(x, y)
    h = g-{middle}
    e, f = edge(a, x), edge(y, b)
    j = edge(c[4][1], x)
    reject("missing assignment", "unpainted edge", audit_coloring, 6, h, {})
    reject("phantom assignment", "painted nonedge", audit_coloring, 6, h, {middle: 1}, False)
    reject("one color past K", "palette violation", audit_coloring, 6, h, {e: palette(6)}, False)
    reject("repeat on star", "equal colors meet", audit_coloring, 6, h, {e: 1, j: 1}, False)
    reject("repeat over restored link", "equal colors see a link", audit_coloring,
           6, g, {e: 1, f: 1}, False)
    reject("spurious clique lower bound", "nonclique", check_clique, h, {e, f})
    reject("bridge in ordinary pair", "pair outside ordinary edges", check_pairs,
           h | {edge(x, 99)}, h, [(edge(x, 99), f)])
    reject("flank duplication", "reused flanking edge", check_pairs, h, h, [(e, f), (j, f)])
    reject("incident flanks", "pair shares endpoint", check_pairs, h, h, [(e, j)])
    for tag, chord in (("middle", middle), ("left chord", edge(a, y)),
                       ("right chord", edge(x, b)), ("outer chord", edge(a, b))):
        reject(tag, "pair has cross edge", check_pairs, h | {chord}, h, [(e, f)])
    reject("imaginary hole", "matched present edge", check_hole_matching, {middle}, [e])
    reject("center collision", "matched holes intersect", check_hole_matching,
           {e, middle}, [e, middle])
    reject("uncovered second defect", "hole matching not maximal", check_hole_matching,
           {e, f}, [e])
    reject("crossing prematurely frozen", "wrong frozen domain", completed,
           6, h | {edge(x, 99)}, c, {edge(x, 99): 0}, [])
    reject("three rows two colors", "Hall obstruction", representatives,
           {1: {1, 2}, 2: {1, 2}, 3: {1, 2}, 4: {3, 4}})
    for n in (6, 8):
        args = island_first(n)
        reject("islands first "+str(n), "frozen clique loses too many colors",
               check_frozen_clique, *args)
    for n in (5, 7):
        args = boundary_first(n)
        reject("boundary first "+str(n), "frozen clique loses too many colors",
               check_frozen_clique, *args)
    need(len(passed) == len(set(passed)) and len(passed) >= 20, "negative controls")
    print("Named rejections", len(passed))


def main():
    extract_bounds()
    island_bounds()
    parity_bounds()
    walk_bounds()
    print("Exact constant checks passed at degree threshold 10^1000")
    arithmetic_sweeps()
    local_sweeps()
    totals = [0, 0, 0, 0]
    for n in range(4, 9):
        count, savings = baseline_and_holes(n)
        cases = perturbations(n)
        pairs = sum(p for _, p in cases)
        for i, value in enumerate((count, savings, len(cases), pairs)):
            totals[i] += value
        print("Degree", n, "palette", palette(n), "optimal single deletions", count,
              "savings", savings, "other completions", len(cases), "pairs", pairs)
    print("Totals", *totals)
    need(totals == [232, 727, 46, 151], "fixture coverage")
    negative_controls()
    print("PASS")


if __name__ == "__main__":
    main()
