# Chapter 8 · NP and Computational Intractability

There are two levels of results. `Classes` proves implications for an abstract computation model. The other modules prove concrete decision equivalences and witness transformations. Connecting every encoding to polynomial-time machine implementations remains open in this project. Questions (8.11), (8.25) and (8.27) are propositions only.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 8. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Classes.lean](Classes.lean) | 8.1–8.2, 8.9–8.14, 8.25–8.27 | Oracle and many-one reductions, verification, closure and complement results. Cook–Levin uses explicit compiler and simulation hypotheses. |
| [GraphReductions.lean](GraphReductions.lean) | 8.3–8.7, 8.16, 8.28 | Independent set, vertex cover, indexed set cover and set packing. Packing assumes loopless edges. Also covers the coalition reduction. |
| [SatGadgets.lean](SatGadgets.lean) | 8.8, 8.15, 8.21–8.22 | Clause choices, gate constraints and padding to triples, bipartiteness, and a three-coloring gadget. |
| [HamiltonianGadget.lean](HamiltonianGadget.lean) | 8.17 | Satisfiability iff the constructed directed graph admits a spanning cycle, via a successor permutation and clause detours. The variable set is nonempty. |
| [Tours.lean](Tours.lean) | 8.18–8.19 | Directed cycle to asymmetric traveling salesman with costs 1 and 2, and cycle to path by splitting the anchor vertex. |
| [ThreeMatching.lean](ThreeMatching.lean) | 8.20 | Satisfying assignments and 3D matching witnesses in both directions for nonempty variable and clause ranges. |
| [Numerical.lean](Numerical.lean) | 8.23–8.24 | Carry-free encoding of exact 3D matching as subset sum, then scheduling with a fixed blocking job. |
| [NumericalChain.lean](NumericalChain.lean) | 8.20, 8.23–8.24 | End-to-end reduction from 3-SAT through 3D matching and subset sum to a scheduling instance. The size estimate uses a noncomputable finite enumeration. |
| [Seminar.lean](Seminar.lean) | Solved Exercise 2 | Verifier, sample, and reductions from 3-SAT and vertex cover, including the empty-pool case. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterEight
lake env python3 scripts/check_proofs.py 8
```
