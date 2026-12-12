# Strong edge coloring near 5Δ²/4: a general 1.2529Δ² bound, exact 5/4 for sparse-triangle graphs, and 1.2217Δ² without induced five-cycles

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · 2026-12-12 · Version 2.0.0

[Preprint](erdos_nesetril_strong_chromatic_index_record.pdf) · [LaTeX source](erdos_nesetril_strong_chromatic_index_record.tex) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25033813) · [Citation metadata](CITATION.cff)

## Results

For a finite simple graph of maximum degree Δ, let H = L(G)² and let dₑ be the degree of e in H. For every clique Q of H the paper proves

$$
\Phi(Q;c_*)=\sum_{e\in Q}\frac{1}{2c_*\Delta^2-d_e-1}\le 1,
\qquad c_*=\frac{72588437007238032873}{57937000000000000000}\approx1.2528856690411660.
$$

The strong clique number is at most $\lfloor c_*\Delta^2\rfloor$. The ordinary strong coloring bound adds O(Δ log(2Δ)) to the quadratic term. The list bound adds a further O(log(2 + |V(G)|)), giving the same leading coefficient when log(2 + |V(G)|) = o(Δ²).

| Hypothesis | Quadratic term |
| --- | --- |
| General | $c_*\Delta^2$ |
| At most k triangles per edge | $\min\{c_*\Delta^2,5\Delta^2/4+128k\Delta\}$ |
| Triangle-free or satisfying the mixed five-cycle tests | $5\Delta^2/4$ |
| No induced five-cycle | $1.2216587065\Delta^2$ |

- **Triangle defects.** Color Q red. If every triangle contains at most one red edge, the reciprocal inequality holds at 5/4 with equality precisely on a complete balanced five-cycle blow-up component. For q red edges and h pairs of red edges on triangles, the local coefficient is 5/4 + 128h/(qΔ). A red-blue boundary count of at least 10⁸h suffices for 5/4. The ordinary leading constant is sharp for k = o(Δ).
- **Induced pentagons.** A reciprocal violation at 5/4 requires more than (25776591/1400000000)Δ⁵/25 induced five-cycles containing disjoint edges of Q. Sparse incidence and a dense complete-link condition can be used on different cliques. If an edge set of maximum degree r meets all induced five-cycles, the coloring coefficient is at most min{1.2216587065 + 35r/(4Δ), 1.224223409 + 31r/(5Δ)}, below 5/4 for r ≤ Δ/241.
- **Lists.** With $D=2\Delta^2$, $s=2^{14}\lceil\log_2 D\rceil\lceil\sqrt D\rceil$, $K=\lceil c\Delta^2\rceil$, $B=As$ and $t=\max\{B,4\lceil\log_2\max(2,|E(G)|)\rceil\}$, the list bound is $\min\{D,K+B+8t\}$. Use A = 4 in the first three rows and A = 5 in the last. The ordinary bounds are capped at D and use K + 2s or K + 10s, respectively. Local partitions and four-cycle-rich graphs with an orientable sparse remainder give order-independent list estimates.
- **Obstructions.** The uncolored order-seven relaxation has coefficient at least 1.25393019232285. The cubic Möbius ladder on eight vertices is minimal in order and maximum degree for failure of the path-matrix half bound. Its unit ratio is 8/15 and its spectral ratio is (1 + √15)/9. All unequal complete independent blow-ups still satisfy the 5/4 reciprocal test. Directed capacities on a two-core family succeed at K = 308n where even K = 308n + n/8 fails for two-rate transitions with arbitrary potentials and independent-set weights at every finite depth.

The universal 5/4 inequality and the general Erdős–Nešetřil conjecture remain open in this work.

## Reproduce the finite checks

Use Python 3.9 or newer from the repository root with the release data in place. All five scripts use only the standard library.

```sh
python3 -I -B -W error scripts/verify_all.py --mode fast
python3 -I -B -W error scripts/verify_all.py --mode full
```

Run the modules separately with the following commands. Each also accepts `--mode fast`.

```sh
python3 -I -B -W error scripts/general_and_triangles/verify.py --mode full
python3 -I -B -W error scripts/induced_c5/verify.py --mode full
python3 -I -B -W error scripts/list_and_ladder/verify.py --mode full
python3 -I -B -W error scripts/order7_barrier/verify.py --mode full
```

Both modes check the exact coefficients, rational moments, positive semidefiniteness, small-host minimality and sextic majorization. The 93 negative controls split as 26 + 27 + 27 + 13 in module order. For each script the counts of assertions, float literals, true divisions and nonstandard imports are 0/0/0/0. The general graph reductions, equality arguments, moving-hole proof and probabilistic estimates are proved in the manuscript.

| SHA-256 input | Digest |
| --- | --- |
| `scripts/general_and_triangles/certificate.txt` | `2bef77916aa03049e1293469b2c226744feca58791b32eef6797afeb90a6614e` |
| `scripts/order7_barrier/witness_order7.txt` | `bf1cfd580392c4ce8c26a479971c03e15d3d20cdcf1a956a0ad76a82e2a3e7ef` |
| Unified JSON stdout, either mode | `8512253da362c378c9ca23fa0623df7c8230208ca74cd7eafa6d55e54fdb4100` |

## Build

```sh
tectonic -X compile --keep-logs erdos_nesetril_strong_chromatic_index_record.tex
```

## Citation and license

Please cite Qian Peng and Peiwei Wu, *Strong edge coloring near 5Δ²/4: a general 1.2529Δ² bound, exact 5/4 for sparse-triangle graphs, and 1.2217Δ² without induced five-cycles*, preprint, 2026. The [concept DOI](https://doi.org/10.5281/zenodo.25033813) covers all releases. The manuscript and accompanying materials are licensed under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
