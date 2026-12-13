# The Erdős–Nešetřil conjecture for large maximum degree: exact parity-sharp strong edge coloring, reciprocal strong clique inequality, and induced five-cycles

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · December 13, 2026

[Release 4.2.0](https://github.com/zxcipo753/erdos-nesetril-strong-chromatic-index-record/releases/tag/v4.2.0) · [Zenodo concept DOI 10.5281/zenodo.25033813](https://doi.org/10.5281/zenodo.25033813) · [Manuscript source](erdos_nesetril_strong_chromatic_index_record.tex) · [Citation](CITATION.cff)

> **Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS):** Complete end-to-end formalization of **Theorem 2** (exact $5\Delta^2/4$ reciprocal strong clique inequality, quantitative stability, weighted form, and balanced $C_5$-blow-up rigidity) and **Theorem 4(a)–(b)** (weighted induced five-cycle inequalities, induced-$C_5$-free reciprocal/clique bound $1.2216587065$, and induced-$C_5$-cover reciprocal bound) in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`192` files, `66,435` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `4` universe-polymorphic main theorems + `4` native Mathlib `rfl` Spec-Gates, independently verified across `lake --wfail build ErdosNesetril`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and Rust `nanoda_bin` checking `35,648` declarations with `0` errors).

For every integer $\Delta\ge 10^{1000}$ and every finite simple graph $G$ of maximum degree at most $\Delta$, Theorem 1 proves

$$
\chi'_s(G)\le \Delta^2+\lfloor\Delta/2\rfloor^2
           \le \lfloor 5\Delta^2/4\rfloor ,
$$

uniformly in $|V(G)|$. This proves the parity-sensitive Erdős–Nešetřil strong edge coloring conjecture in the form stated by Faudree, Gyárfás, Schelp and Tuza for all sufficiently large maximum degrees. The first bound is attained for **both parities**. Replace the vertices of a five-cycle by independent sets and its links by complete bipartite graphs. For $\Delta=2a$ use five parts of size $a$. For $\Delta=2a+1$ use cyclic sizes $(a,a,a+1,a+1,a)$. All edges conflict pairwise, giving $5a^2$ and $5a^2+4a+1$ colors, respectively. The threshold is sufficient and has not been optimized.

Section 8 removes an enlarged five-part core whenever a strong clique has reciprocal sum close to one. A fixed gap in that sum on the residual graph allows recoloring along paths of bounded length using the Lovász local lemma. In reverse order, every coloring of the induced exterior extends over the removed core and its crossing edges. Missing links supply induced pairs of edges that can share colors. Hall's criterion reduces the remaining assignments to counting colors blocked on an entire set of edges. The proof couples the inward and outward degrees of each exterior vertex and treats the two tight odd-degree cases by exact counts.

For **every** $\Delta\ge1$ the ordinary and list bounds have leading term $5\Delta^2/4$ with respective errors $O(\Delta\log(2\Delta))$ and $O(\Delta\log(2\Delta)+\log(2+|V(G)|))$. The ordinary error is uniform in graph order. The exact reciprocal inequality gives quantitative stability and rigidity. In graphs without induced five-cycles the quadratic coefficient for clique size and both coloring bounds drops to $1.2216587065$.

Independently of this work, Abhishek Methuku announced a proof and Lean 4 formalization of the parity-sensitive large-$\Delta$ Erdős–Nešetřil conjecture for simple graphs ([`methuku-git-hub/erdos-nesetril-lean`](https://github.com/methuku-git-hub/erdos-nesetril-lean), December 10, 2026); our proof was developed completely independently within the unified reciprocal, list, and induced five-cycle framework above.

## The reciprocal inequality

Write $H=L(G)^2$ and $d_e=\deg_H(e)$. A strong clique $Q$ is a set of pairwise conflicting edges of $G$. Theorem 2 gives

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

## Explicit bounds for all degrees and induced five-cycles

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

The [driver](scripts/verify_all.py) runs three standalone modules. Both modes check all five integer identities in Section 4 and both weighted inequalities in Section 6. The first two modules accept the same mode options as the driver. The third runs the same checks in both modes and takes no mode argument.

- [Exact reciprocal bound](scripts/exact_5over4/verify.py) expands the [integer certificate](scripts/exact_5over4/certificate.txt) over 23,790 colored patterns, checking all 118,950 coefficients, the zero sets and the positive margins. Full mode additionally tests 49,829 maximal strong cliques in 33,861 labeled graphs on two through six vertices with at least one edge. There are 84 reciprocal equalities. This module has 36 negative controls.
- [Induced five-cycles](scripts/induced_c5/verify.py) contains the two marked tables and accounts for the entire negative coefficient mass in each. Full mode repeats the expansions using ordered flag pairs and a second labeling procedure. This module has 27 negative controls.
- [Exact coloring for large degree](scripts/exact_large_delta/verify.py) uses no data files. It checks the normalized constant comparisons with integers and rationals at the threshold $10^{1000}$, along with 33,614 signed size tuples, 200 small-deficit profiles, 7,988 exterior incidence profiles and all 11 vertex covers of the five-cycle. Across degree bounds 4–8 it checks 232 single-edge deletions with 727 pairs, proving optimality for each by a matching strong-clique lower bound. It checks feasible colorings for 46 further perturbations with 151 preselected pairs. Four precoloring-order witnesses have both a failed frozen extension and a successful reverse coloring. This module has 38 named negative controls.

The driver runs **101 negative controls** ($36+27+38$). For each of the four scripts the abstract syntax tree counts are `0/0/0/0` for assertions, floating-point or complex literals, true divisions, and disallowed imports or dynamic execution. The unified JSON output is identical in fast and full modes, with and without `-O`.

The coefficient comparisons in Sections 4 and 6 are finite proof steps. The large-degree module checks arithmetic and individual constructions. The probabilistic coloring transfer of Section 7 and the core-removal and matching arguments of Section 8 (Theorems 1 and 3 and the coloring inequalities of Theorem 4(b)) are proved in the manuscript text. The graph sweeps do not prove the universal theorem by enumeration.

## Lean 4 formalization and quadruple-kernel verification

The complete proof of **Theorem 2** (Sections 2–5) together with **Theorem 4(a)** and the reciprocal and clique bounds of **Theorem 4(b)** (Section 6) is formalized end-to-end in Lean 4.35.0 with Mathlib under [`lean/`](lean/) (`192` `.lean` files, `66,435` lines). The root entry module [`lean/ErdosNesetril.lean`](lean/ErdosNesetril.lean) exports 8 declarations — 4 universe-polymorphic theorems (`V : Type u`) and 4 matching definitional `rfl` specification gates tied directly to raw Mathlib `SimpleGraph`:

| Manuscript result | Exported theorem | Definitional `rfl` Spec-Gate |
| --- | --- | --- |
| Theorem 2 (Sections 2–5) | `ErdosNesetril.erdos_nesetril_exact_reciprocal` | `ErdosNesetril.spec_gate_rfl_exact_reciprocal` |
| Theorem 4(a) (Section 6) | `ErdosNesetril.erdos_nesetril_induced_c5_weighted` | `ErdosNesetril.spec_gate_rfl_induced_c5_weighted` |
| Theorem 4(b), induced-$C_5$-free | `ErdosNesetril.erdos_nesetril_induced_c5_free` | `ErdosNesetril.spec_gate_rfl_induced_c5_free` |
| Theorem 4(b), induced-$C_5$ cover | `ErdosNesetril.erdos_nesetril_induced_c5_cover` | `ErdosNesetril.spec_gate_rfl_induced_c5_cover` |

All 8 declarations passed four independent typecheckers with `0 sorry`, `0` custom axioms, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`cd lean && lake --wfail build ErdosNesetril`) — `0` errors, `0` warnings ([`lean/build_r8.log`](lean/build_r8.log), [`lean/axioms_report.txt`](lean/axioms_report.txt)).
2. **`leanchecker --from-export`** — `Lean default kernel accepts the solution` ([`lean/leanchecker_report.txt`](lean/leanchecker_report.txt)).
3. **`leanchecker-paranoid --from-export`** — `Lean default kernel accepts the solution` ([`lean/leanchecker_paranoid_report.txt`](lean/leanchecker_paranoid_report.txt)).
4. **Rust `nanoda_bin`** ([`lean/nanoda.json`](lean/nanoda.json)) — `Checked 35648 declarations with no errors` ([`lean/nanoda_report.txt`](lean/nanoda_report.txt)).

The compressed proof export archive `erdos_nesetril_export.ndjson.gz` (57,125,989 bytes, SHA-256 `11912457d8740086c27feb83c59ecce10ce83743c1fd7e26089e99510caf6085`) is distributed as a release asset on GitHub and Zenodo.

| File or output | SHA-256 |
| --- | --- |
| `scripts/exact_5over4/certificate.txt` (21,648 lines, 2,142,417 bytes) | `32f5c388348a51e155c7335f5f029e8b75148d87fc55ffbbfb7e7f34151c5954` |
| `scripts/exact_5over4/verify.py` | `cd985221bbb828d7aa54ded6088936de3b8294583603d25b0646615a6d191091` |
| `scripts/induced_c5/verify.py` | `bc36f3ef9382df189893673d6abebbd4023b33ac9b9a80102b8864d83ec9e3b5` |
| `scripts/exact_large_delta/verify.py` | `5bcf9ba4faf87a626541151a5c7ea51eac3427bf6921c29453bd72fbb426b3cf` |
| Large-degree module, standalone standard output | `9a6538d44a35bccecfe4fcb8464fb80ed06f56996a4551dc63bd218cd9c33a01` |
| `scripts/verify_all.py` | `29519fe34bc4e5ee58d0e7aa206e88af36a9b0e74c03b93a53b15a3b4c445a41` |
| Unified JSON standard output in both modes | `d161849dc4fecd3879b449a146263a29721f099455ade1d55a23ea2ffd0d82d9` |

## Citation and license

Please cite Qian Peng and Peiwei Wu, *The Erdős–Nešetřil conjecture for large maximum degree: exact parity-sharp strong edge coloring, reciprocal strong clique inequality, and induced five-cycles*, preprint, 2026. The Zenodo concept DOI covers all releases. The manuscript and accompanying materials are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
