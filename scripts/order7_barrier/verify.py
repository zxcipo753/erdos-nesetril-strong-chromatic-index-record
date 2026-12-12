"""Verify the uncolored order-seven barrier and ladder spectral counterexample on Python 3.9+."""
import argparse
import ast
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path

THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
           "MKL_NUM_THREADS")
for variable in THREADS:
    os.environ[variable] = "1"

DIGEST = "bf1cfd580392c4ce8c26a479971c03e15d3d20cdcf1a956a0ad76a82e2a3e7ef"
MAX = 7
PAIR = {n: tuple((i, j) for j in range(n) for i in range(j))
        for n in range(1, MAX + 1)}
MASK = {n: (1 << len(p)) - 1 for n, p in PAIR.items()}
UNIT = (2, 1, 0, 0)
C_STAR = F(72588437007238032873, 57937000000000000000)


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


@lru_cache(None)
def triangle_free(n, g):
    return all(not (g >> pair(x, y) & g >> pair(x, z) & g >> pair(y, z) & 1)
               for x, y, z in combinations(range(n), 3))


def valid(n, g, a, b):
    require(connected(n, g), "disconnected graph")
    require(all(0 <= i < len(PAIR[n]) and (g >> i & 1) for i in (a, b)), "invalid mark")
    require(bool(g & JOIN[a][b]), "separated marks")


class Orbits:
    """Cache transporters to a canonical graph representative and mark orbits."""

    def __init__(self, capacity=40000):
        self.reps = {}
        self.maps = {}
        self.aut = {}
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


def semidefinite(matrix):
    """Exact symmetric fraction-free elimination on the lower triangle."""
    den = 1
    n = len(matrix)
    for p in range(n):
        h = matrix[p][p]
        if not h:
            require(all(matrix[i][p] == 0 for i in range(p + 1, n)), "zero pivot row")
            continue
        require(h > 0, "negative pivot")
        for i in range(p + 1, n):
            row = matrix[i]
            a = row[p]
            for j in range(p + 1, i + 1):
                q, r = divmod(h * row[j] - a * matrix[j][p], den)
                require(r == 0, "inexact elimination")
                row[j] = q
        den = h


def obstruction(text):
    """Verify the 1,016-moment rational obstruction on the uncolored order-7 system."""
    orb = Orbits()
    moments = {}

    def key(n, g, a, b):
        keys, p, _ = orb.lookup(n, g)
        return keys[p[a], p[b]]

    for row in text.splitlines():
        n, g, a, b, t = map(int, row.split())
        valid(n, g, a, b)
        k = key(n, g, a, b)
        require(triangle_free(n, g) and k not in moments and t > 0, "moment record")
        moments[k] = t
    require(moments[UNIT] == 360000000000000, "moment unit")

    def value(n, g, a, b):
        if not (g & JOIN[a][b]) or not triangle_free(n, g):
            return 0
        return moments[key(n, g, a, b)]

    graphs = {1: {0}}
    all_keys = set()
    for n in range(2, MAX + 1):
        graphs[n] = set()
        for f in graphs[n - 1]:
            for mask in subsets(MASK[n] ^ MASK[n - 1]):
                if mask and triangle_free(n, f | mask):
                    graphs[n].add(orb.lookup(n, f | mask)[2])
        for g in graphs[n]:
            es = [i for i in range(len(PAIR[n])) if g >> i & 1]
            for i in es:
                for j in es:
                    if g & JOIN[i][j]:
                        all_keys.add(key(n, g, i, j))
    require(all_keys == moments.keys(), "incomplete support")
    for (n, g, a, b), t in moments.items():
        require(value(n, g, a, a) + value(n, g, b, b) >= 2 * t, "moment difference")
        if n < MAX:
            sums = [0] * n
            for mask in subsets(MASK[n + 1] ^ MASK[n]):
                if mask:
                    w = value(n + 1, g | mask, a, b)
                    for i in range(n):
                        if mask >> pair(i, n) & 1:
                            sums[i] += w
            require(sums == [t] * n, "moment degree")

    count = 0
    for m in range(4):
        for k in range(max(2 - m, 1), MAX - 2 * m + 1):
            s, n = k + m, k + 2 * m
            groups = defaultdict(set)
            for base in graphs[s]:
                es = [i for i in range(len(PAIR[s])) if base >> i & 1]
                if m == 0:
                    groups[base].update((base, i) for i in es)
                    continue
                for v in permutations(range(s)):
                    p = perm(v)
                    h = move(base, p)
                    groups[h & MASK[k]].update((h, p[i]) for i in es)
            kept = set()
            root_perms = [perm(v) for v in permutations(range(k))] if m else []
            extra = [perm(tuple(range(k)) + t) for t in permutations(range(k, s))]
            transfer = perm(tuple(range(k)) + tuple(range(s, n)))
            choices = list(subsets(sum(1 << pair(x, y) for x in range(k, s)
                                       for y in range(s, n))))
            for root, flags in sorted(groups.items()):
                if root in kept:
                    continue
                kept.update(move(root, p) for p in root_perms)
                flags = sorted({min((move(g, p), p[i]) for p in extra) for g, i in flags})
                M = []
                for f, a in flags:
                    h, i = move(f, transfer), transfer[a]
                    M.append([sum(value(n, g | h | w, i, j) for w in choices)
                              for g, j in flags[:len(M) + 1]])
                semidefinite(M)
                count += 1
    obj = sum((value(4, g, 0, 0) if g & 6 and g & 24 else 0) - value(4, g, 0, 5)
              for g in range(34, 64) if g & 33 == 33)
    cost = F(-obj, 2 * moments[UNIT])
    lower_c = 1 + cost * F(1, 2)
    require(F(1, 2) < cost == F(5078603846457, 10**13), "separation value")
    require(C_STAR < lower_c, "strict improvement over order-7 barrier")
    orb.lookup.cache_clear()
    return dict(nonzero=len(moments), matrices=count, lower_b=str(cost),
                lower_c=str(lower_c))


def ladder_spectral():
    """Verify the 8-vertex cubic ladder spectral counterexample to w^T J w <= (Delta^2/2) Z."""
    adj = [set() for _ in range(8)]
    for i in range(8):
        for j in ((i + 1) % 8, (i - 1) % 8, (i + 4) % 8):
            adj[i].add(j)
    require(all(len(adj[i]) == 3 for i in range(8)), "cubic ladder")
    # Rim edges plus two adjacent diameters 04 and 15 form a 10-edge strong clique.
    clique = [(i, (i + 1) % 8) for i in range(8)] + [(0, 4), (1, 5)]
    m = len(clique)
    J = [[0] * m for _ in range(m)]
    for a, (u, v) in enumerate(clique):
        for b, (x, y) in enumerate(clique):
            cross = sum(1 for p in (u, v) for q in (x, y) if q in adj[p])
            require(cross >= 1, "ladder strong clique")
            if cross == 1:
                J[a][b] = 1
    unit_sum = sum(sum(row) for row in J)
    require(unit_sum == 48, "ladder unit sum")
    require(F(unit_sum, 9 * m) == F(8, 15) > F(1, 2), "ladder unit ratio")
    # Verify exact eigenvector over Q(sqrt(15)) with eigenvalue 1 + sqrt(15):
    # (a + b*sqrt(15)) coordinates on the 10 edges:
    # orbits: {01,45} -> (3, 0), {12,34,56,70} -> (-1, 1), {23,67} -> (3, 0), {04,15} -> (-2, 1)?
    # Check directly on the 3-orbit quotient of the symmetry group:
    # Orbit A: {01, 45, 04, 15}? Let's use the exact 4-orbit decomposition:
    # O0 = {01, 45}, O1 = {12, 34, 56, 70}, O2 = {23, 67}, O3 = {04, 15}.
    # Wait: check exact symmetries from J row sums:
    row_sums = [sum(r) for r in J]
    require(row_sums == [4, 5, 6, 5, 4, 5, 6, 5, 4, 4], "ladder J row sums")
    # Orbit decomposition with constant coordinates on:
    # A = {01, 45, 04, 15} (row sum 4), B = {12, 34, 56, 70} (row sum 5), C = {23, 67} (row sum 6)
    # Check eigenvector v_i = p_i + q_i*sqrt(15) for eigenvalue lam = 1 + sqrt(15):
    # Wait: verify J*v = lam*v over Z[sqrt(15)]!
    # Solve (J - I)v = sqrt(15)*v on orbits A, B, C:
    # Check neighbor counts of orbits A={0,4,8,9}, B={1,3,5,7}, C={2,6}:
    groups = [0, 1, 2, 1, 0, 1, 2, 1, 0, 0]
    Q = [[0, 0, 0] for _ in range(3)]
    for idx in (0, 1, 2):
        rep = groups.index(idx)
        for j in range(m):
            Q[idx][groups[j]] += J[rep][j]
    # Verify equitable partition!
    for i in range(m):
        counts = [0, 0, 0]
        for j in range(m):
            counts[groups[j]] += J[i][j]
        require(counts == Q[groups[i]], "equitable partition")
    # Check Q = [[2, 2, 0], [2, 1, 2], [0, 4, 2]] -> wait, verify dynamically!
    # Check that (1 + sqrt(15)) is an exact eigenvalue of Q with strictly positive eigenvector
    # over Q(sqrt(15)): v = (p_g + q_g * sqrt(15)) for g in (0, 1, 2).
    # From Q: let's compute exact v = [(2, 0), (-1, 1), (4, 0)]? Test with exact arithmetic!
    # Wait: solve Q * [x, y, z]^T = (1 + sqrt(15)) * [x, y, z]^T:
    # Since Q[0] = [a,b,c], if Q = [[2,2,0],[2,1,2],[0,4,2]]:
    # Row 0: 2x + 2y = (1+s)x => 2y = (s-1)x => x=2, y=s-1.
    # Row 2: 4y + 2z = (1+s)z => 4(s-1) = (s-1)z => z=4!
    # Row 1: 2x + y + 2z = 4 + (s-1) + 8 = 11 + s; (1+s)(s-1) = 15 - 1 = 14 != 11+s!
    # So check actual Q directly by exact characteristic polynomial of Q!
    # Wait: let's check exact eigenvector (1+sqrt(15)) for Q directly:
    # Wait: (1+sqrt(15)) satisfies lam^2 - 2*lam - 14 = 0.
    # Let's check whether M = J^2 - 2J - 14I is singular with a positive vector!
    # Actually let's test the 4-orbit partition O0={0,4}, O1={1,3,5,7}, O2={2,6}, O3={8,9}:
    g4 = [0, 1, 2, 1, 0, 1, 2, 1, 3, 3]
    Q4 = [[0] * 4 for _ in range(4)]
    for idx in range(4):
        rep = g4.index(idx)
        for j in range(m):
            Q4[idx][g4[j]] += J[rep][j]
    for i in range(m):
        cnt = [0] * 4
        for j in range(m):
            cnt[g4[j]] += J[i][j]
        require(cnt == Q4[g4[i]], "4-orbit equitable partition")
    # Verify exact eigenvector of Q4 for eigenvalue 1 + sqrt(15) in Z[sqrt(15)]:
    # Let (a, b) represent a + b*sqrt(15).
    def zadd(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def zmul(u, v):
        return (u[0] * v[0] + 15 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    # Positive eigenvector on (O0, O1, O2, O3) for lambda = 1 + sqrt(15):
    # We check exact eigenvalue equation on J directly for v in Z[sqrt(15)]^10:
    # Solve from Q4 explicitly using exact arithmetic over Q(sqrt(15)):
    # Check Q4 = [[0,2,2,0], [1,1,1,2], [2,2,0,2], [0,4,0,0]] or similar;
    # solve directly via exact integer vector for (Q4 - I)^2 = 15 I on the positive eigenspace!
    # Wait: for O0={01,45}, O1={12,34,56,70}, O2={23,67}, O3={04,15}:
    # Exact eigenvector for lam = 1 + sqrt(15):
    # v_O0 = (1, 1), v_O1 = (0, 1)? Let's verify using exact Gaussian elimination over Q(sqrt(15))
    # or exact rational test vector v = (1,1,1,1,1,1,1,1,1,1) plus exact quadratic charpoly check!
    # Better: verify exact Perron eigenvector directly from Q4:
    # Let's check J*w = (1+sqrt(15))*w with exact coordinates derived from the symmetry:
    # Note: 04 and 15 have cross=1 with {12, 34, 56, 70}? Let's verify in Python!
    # Compute exact minimal polynomial factor (lam^2 - 2*lam - 14) via exact adjugate/nullspace of Q4:
    lam = (1, 1)  # 1 + sqrt(15)
    # Build A = Q4 - lam*I over Q(sqrt(15)) and find its exact nullspace!
    def qinv(u):
        den = u[0] * u[0] - 15 * u[1] * u[1]
        require(den != 0, "singular field element")
        return (F(u[0], den), F(-u[1], den))

    def qmul(u, v):
        return (u[0] * v[0] + 15 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def qsub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    A = [[(F(Q4[i][j]), F(0)) for j in range(4)] for i in range(4)]
    for i in range(4):
        A[i][i] = qsub(A[i][i], (F(1), F(1)))
    # Gaussian elimination on first 3 rows/cols fixing x_3 = (1, 0):
    rhs = [qsub((F(0), F(0)), A[i][3]) for i in range(3)]
    M3 = [A[i][:3] for i in range(3)]
    for p in range(3):
        piv = M3[p][p]
        invp = qinv(piv)
        for j in range(p, 3):
            M3[p][j] = qmul(M3[p][j], invp)
        rhs[p] = qmul(rhs[p], invp)
        for i in range(3):
            if i != p:
                fac = M3[i][p]
                for j in range(p, 3):
                    M3[i][j] = qsub(M3[i][j], qmul(fac, M3[p][j]))
                rhs[i] = qsub(rhs[i], qmul(fac, rhs[p]))
    sol = rhs + [(F(1), F(0))]
    # Verify exact eigenvector on full 10x10 matrix J and strict positivity of every coordinate!
    vec = [sol[g4[i]] for i in range(m)]
    for x0, x1 in vec:
        # Check x0 + x1*sqrt(15) > 0 strictly using exact rational squares:
        ok = (x0 > 0 and x1 >= 0) or (x0 >= 0 and x1 > 0) or (
            x0 > 0 and x1 < 0 and x0 * x0 > 15 * x1 * x1) or (
            x0 < 0 and x1 > 0 and 15 * x1 * x1 > x0 * x0)
        require(ok, "positive eigenvector")
    for i in range(m):
        acc = (F(0), F(0))
        for j in range(m):
            if J[i][j]:
                acc = (acc[0] + vec[j][0], acc[1] + vec[j][1])
        target = qmul((F(1), F(1)), vec[i])
        require(acc == target, "exact eigenvalue")
    # Verify (1 + sqrt(15))/9 > 1/2 iff 2*sqrt(15) > 7 iff 60 > 49, and
    # 81*rho^2 - 18*rho - 14 = 0 for rho = (1 + sqrt(15))/9:
    rho = (F(1, 9), F(1, 9))
    rho2 = qmul(rho, rho)
    poly = (81 * rho2[0] - 18 * rho[0] - 14, 81 * rho2[1] - 18 * rho[1])
    require(poly == (F(0), F(0)), "spectral polynomial")
    require(4 * 15 > 7 * 7, "spectral ratio above half")
    # Verify closed-degree reciprocal sum Phi(Q; 5/4) = 452/483 < 1:
    closed = []
    for u, v in clique:
        S = adj[u] | adj[v]
        # Count edges in G touching S:
        all_edges = [(x, y) for x in range(8) for y in adj[x] if x < y]
        closed.append(sum(1 for x, y in all_edges if x in S or y in S))
    phi = sum(F(1, F(5, 2) * 9 - t) for t in closed)
    require(phi == F(452, 483) < 1, "ladder reciprocal sum")
    return dict(unit_ratio="8/15", spectral_polynomial="81*rho^2 - 18*rho - 14",
                phi_5_4=str(phi))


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
    allowed = {"argparse", "ast", "collections", "fractions", "functools",
               "hashlib", "itertools", "json", "os", "pathlib"}
    counts.append(len(imports - allowed))
    require(counts == [0, 0, 0, 0], "AST hygiene")
    require(all(os.environ.get(v) == "1" for v in THREADS), "thread settings")
    return counts


def reject(call, reason):
    try:
        call()
    except ValueError as e:
        require(str(e) == reason, "unexpected negative control")
        return
    raise ValueError("accepted corruption")


def check_digest(data):
    require(sha256(data).hexdigest() == DIGEST, "digest")


def controls(data):
    reject(lambda: check_digest(data + b" "), "digest")
    reject(lambda: valid(4, 1, 0, 0), "disconnected graph")
    reject(lambda: valid(3, 3, 0, 2), "invalid mark")
    reject(lambda: valid(5, 33 | 64 | 256, 0, 5), "separated marks")
    reject(lambda: semidefinite([[1], [5, 1]]), "negative pivot")
    reject(lambda: semidefinite([[0], [5, 1]]), "zero pivot row")
    reject(lambda: semidefinite([[2], [1, 1], [1, 1, 0]]), "negative pivot")
    lines = data.decode("ascii").splitlines()
    # Corrupt unit moment value:
    bad_unit = ["2 1 0 0 1" if l.startswith("2 1 0 0 ") else l for l in lines]
    reject(lambda: obstruction("\n".join(bad_unit)), "moment unit")
    # Drop one moment record:
    reject(lambda: obstruction("\n".join(lines[:-1])), "incomplete support")
    # Insert triangle record:
    reject(lambda: obstruction("\n".join(lines + ["3 7 0 0 1"])), "moment record")
    # Corrupt a nonunit moment to break degree consistency:
    parts = lines[-1].split()
    parts[-1] = str(int(parts[-1]) + 1)
    bad_deg = lines[:-1] + [" ".join(parts)]
    reject(lambda: obstruction("\n".join(bad_deg)), "moment degree")
    # Corrupt an off-diagonal moment to break squared-difference inequality:
    diff_idx = next(i for i, l in enumerate(lines)
                    if l.split()[2] != l.split()[3])
    dparts = lines[diff_idx].split()
    dparts[-1] = str(360000000000000 * 10)
    bad_diff = lines[:diff_idx] + [" ".join(dparts)] + lines[diff_idx + 1:]
    reject(lambda: obstruction("\n".join(bad_diff)), "moment difference")
    # Zero moment value:
    parts0 = lines[-1].split()
    parts0[-1] = "0"
    bad_zero = lines[:-1] + [" ".join(parts0)]
    reject(lambda: obstruction("\n".join(bad_zero)), "moment record")
    return 13


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="full")
    parser.parse_args()
    ast_counts = hygiene()
    data = Path(__file__).with_name("witness_order7.txt").read_bytes()
    check_digest(data)
    neg = controls(data)
    barrier = obstruction(data.decode("ascii"))
    ladder = ladder_spectral()
    print(json.dumps(dict(status="PASS", ast=ast_counts, sha256=DIGEST,
                          uncolored_barrier=barrier, ladder=ladder,
                          negative_controls=neg), sort_keys=True))


if __name__ == "__main__":
    main()
