# The asymptotic Erdős–Nešetřil conjecture: exact 5Δ²/4 strong clique reciprocal inequality, rigidity, and induced five-cycles

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · December 12, 2026

[Release 3.1.0](https://github.com/zxcipo753/erdos-nesetril-strong-chromatic-index-record/releases/tag/v3.1.0) · [Zenodo concept DOI 10.5281/zenodo.25033813](https://doi.org/10.5281/zenodo.25033813) · [Manuscript source](erdos_nesetril_strong_chromatic_index_record.tex) · [Citation](CITATION.cff)

Every finite simple graph of maximum degree at most $\Delta\ge 1$ admits a strong edge coloring with at most

$$
\frac54\Delta^2+O(\Delta\log(2\Delta))
$$

colors, uniformly in the number of vertices. This proves the asymptotic Erdős–Nešetřil conjecture. Balanced independent blow-ups of a five-cycle show that $5/4$ is sharp. The exact finite coloring conjecture remains open.

## The reciprocal inequality

Write $H=L(G)^2$ and $d_e=\deg_H(e)$. A strong clique $Q$ is a set of pairwise conflicting edges of $G$. Theorem 1 gives

$$
\Phi(Q;5/4)=\sum_{e\in Q}\frac{1}{(5/2)\Delta^2-d_e-1}\le1,
\qquad |Q|\le\left\lfloor\frac54\Delta^2\right\rfloor.
$$

Equality in the first inequality or at the unrounded size $5\Delta^2/4$ holds precisely when $Q$ is the entire edge set of a component obtained from a five-cycle by replacing each vertex by $\Delta/2$ independent vertices and each link by a complete bipartite graph.

For $q=|Q|>0$, let $r_v$ count edges of $Q$ incident with $v$ and let $T_3$ count triangles with all three edges in $Q$. The quantitative bounds are

$$
\delta_Q=\frac{\sum_v r_v(\Delta-r_v)+6T_3}{2q\Delta},
\qquad
\frac{q}{\Delta^2}\le\frac54-\frac{\delta_Q}{200},
\qquad
\Phi(Q;5/4)\le1-\frac{\delta_Q}{37500}.
$$

Each denominator reflects the individual conflict degree. This information controls how many paths can move an uncolored vertex to the same destination. The proof derives the reciprocal bound from two moments of local counts on a uniformly chosen clique edge.

## Coloring and induced five-cycles

Let $D=2\Delta^2$, $\ell=\lceil\log_2 D\rceil$, $s=2^{14}\ell\lceil\sqrt D\rceil$, $B_A=As$, $m=|E(G)|$ and $t_A(m)=\max\{B_A,4\lceil\log_2\max(2,m)\rceil\}$. Both bounds in each row may also be capped at $D$.

| Graph class | $K$ | Ordinary strong coloring | Strong list coloring |
| --- | --- | --- | --- |
| All simple graphs | $\lceil 5\Delta^2/4\rceil$ | $K+2s$ | $K+B_4+8t_4(m)$ |
| No induced five-cycle | $\lceil 1.2216587065\Delta^2\rceil$ | $K+2B_5$ | $K+B_5+8t_5(m)$ |

The list estimates in both rows have the indicated leading coefficients whenever $\log(2+|V(G)|)=o(\Delta^2)$. In the second row the strong clique number is at most $\lfloor1.2216587065\Delta^2\rfloor$. If a set of edges of maximum degree $r$ meets every induced five-cycle, the coloring bounds of that row hold with

$$
K=\left\lceil\min\left\{1.2216587065\Delta^2+\frac{35}{4}r\Delta,\,
1.224223409\Delta^2+\frac{31}{5}r\Delta\right\}\right\rceil.
$$

The coefficient before rounding is below $5/4$ for $r\le\Delta/241$.

## Reproducing the finite calculations

Use Python 3.9 or later from the repository root. Only the standard library is required.

```sh
python3 -I -B -W error scripts/verify_all.py --mode fast
python3 -I -B -W error scripts/verify_all.py --mode full
```

Each module also runs independently with the same mode options. Both modes check all five integer identities in Section 4 and both weighted inequalities in Section 6.

- [Exact reciprocal bound](scripts/exact_5over4/verify.py) expands the [integer certificate](scripts/exact_5over4/certificate.txt) over 23,790 colored patterns, checking all 118,950 coefficients, the zero sets and the positive margins. Full mode additionally tests 49,829 maximal strong cliques in 33,861 labeled graphs on two through six vertices with at least one edge. There are 84 reciprocal equalities. This module has 36 negative controls.
- [Induced five-cycles](scripts/induced_c5/verify.py) contains the two marked tables and accounts for the entire negative coefficient mass in each. Full mode repeats the expansions using ordered flag pairs and a second labeling procedure. This module has 27 negative controls.
- The [driver](scripts/verify_all.py) runs all 63 negative controls through the two modules. For each of the three files the syntax tree counts are `0/0/0/0` for assertions, floating-point or complex literals, true divisions, and disallowed imports or dynamic execution. The two modes produce the same JSON summary.

The graph sweeps test examples. The manuscript proves the counting rules, moment estimates from the certified inequalities, regular completion, rigidity, and ordinary and list coloring arguments. There is no proof-assistant formalization.

| File or output | SHA-256 |
| --- | --- |
| `scripts/exact_5over4/certificate.txt` (21,648 lines, 2,142,417 bytes) | `32f5c388348a51e155c7335f5f029e8b75148d87fc55ffbbfb7e7f34151c5954` |
| `scripts/exact_5over4/verify.py` | `cd985221bbb828d7aa54ded6088936de3b8294583603d25b0646615a6d191091` |
| `scripts/induced_c5/verify.py` | `bc36f3ef9382df189893673d6abebbd4023b33ac9b9a80102b8864d83ec9e3b5` |
| Unified JSON standard output in either mode | `02173b076a9b616d18d6b6eb114ddc10800d684c7d8bc76028f23c0ab28a885e` |

## Citation and license

Please cite Qian Peng and Peiwei Wu, *The asymptotic Erdős–Nešetřil conjecture: exact 5Δ²/4 strong clique reciprocal inequality, rigidity, and induced five-cycles*, preprint, 2026. The Zenodo concept DOI covers all releases. The manuscript and accompanying materials are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
