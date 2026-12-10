# Boundary variance and upper bounds for the strong chromatic index

**Qian Peng** (corresponding author, qianpeng@student.unimelb.edu.au) and **Peiwei Wu**. December 10, 2026. Version 1.0.0.

The paper studies finite simple graphs of maximum degree Δ. It improves the coefficient in Wang’s general strong edge-coloring bound using the variance of a local detector and a count of forbidden colors across an edge cut. [Read the preprint](erdos_nesetril_strong_chromatic_index_record.pdf) · [LaTeX source](erdos_nesetril_strong_chromatic_index_record.tex) · [Wang’s Theorem 1.2](https://arxiv.org/html/2612.02357v1)

| Strong-clique input | General strong-coloring coefficient |
| --- | ---: |
| 5/4, conditional on Lu, Qiao, Ying and Song | 1.332875 |
| 5/4, tuned parameters under the same hypothesis | 1.332838 |
| 2607/1987, Kumar, Mohar and Pragada | 1.333167 |

For each coefficient c the ordinary bound is ⌊cΔ²⌋ for sufficiently large Δ. The fractional bound is cΔ² for every Δ ≥ 1. The comparison coefficient in Wang’s theorem is 1.333168, with the 2607/1987 clique input. [Lu–Qiao–Ying–Song](https://arxiv.org/abs/2611.38638v1) · [Kumar–Mohar–Pragada](https://arxiv.org/abs/2607.02698v1)

The other main results give a 21/16 bound on the diffuse edge subgraph, an exact 4/3 obstruction to reweighting the star forests, asymptotic sharpness of complement matching on strong conflict graphs, and invariance of fixed-order rooted neighborhood densities under a vanishing strong-clique fraction. The 1.59 list coefficient requires an explicit upper bound on the edge count of every component.

## Verify

Use Python 3.10 or newer. All verifier imports belong to the standard library. From the extracted release directory, run either seed.

```sh
python3 -B -W error scripts/verify_all.py --seed 17
python3 -B -W error scripts/verify_all.py --seed 913
```

Each run replaces `verification_summary.json`. Its `exact` object contains rational certificates, interval slacks and finite enumeration results. The `sampling` object records the seed and empirical checks. The distributed summary uses the default seed, 17. The manuscript contains the probabilistic and asymptotic proofs.

## Build

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic -X compile --keep-logs erdos_nesetril_strong_chromatic_index_record.tex
```

The two figures are embedded TikZ drawings. From the extracted directory, `shasum -a 256 -c SHA256SUMS.txt` checks its contents. From the repository root, `shasum -a 256 -c release/SHA256SUMS.txt` checks the release files and archive.

## Citation and license

Citation metadata are in [CITATION.cff](CITATION.cff). The manuscript and accompanying material are licensed under [Creative Commons Attribution 4.0 International](LICENSE). [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

