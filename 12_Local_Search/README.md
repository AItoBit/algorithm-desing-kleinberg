# Chapter 12 · Local Search

`maxcut_half` and `labeling_two` compare local solutions with arbitrary competitors. For (12.2) the module establishes detailed balance and stationarity under symmetric proposals. Convergence of empirical frequencies is outside the proof.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 12. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [LocalSearch.lean](LocalSearch.lean) | 12.1–12.12 | Neighborhood size, Metropolis balance, Hopfield stabilization and flip bounds, MaxCut, binary cut representations, expansion moves and labeling guarantees. |
| [CostSharing.lean](CostSharing.lean) | 12.13–12.17 | Direct-route example, exact potential identity for unilateral deviations, termination of strict improvements, reachable Nash equilibrium and harmonic price of stability for nonnegative rational costs. |
| [LocalCenters.lean](LocalCenters.lean) | Solved Exercise 1 | Finite improvement bound and a family of rectangles whose local radius exceeds every fixed multiple of the optimum. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterTwelve
lake env python3 scripts/check_proofs.py 12
```
