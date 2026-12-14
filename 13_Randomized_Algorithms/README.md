# Chapter 13 · Randomized Algorithms

`Chernoff` derives finite product bounds from the exponential moment. `BallsBins` and `PacketRouting` derive the required indicator laws from their random experiments. `Probability` also treats infinite streams. Some textbook statements need boundary conditions, which are highlighted below.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 13. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Probability.lean](Probability.lean) | 13.1–13.3, 13.7–13.13, 13.49–13.51 | Exponential limits, contention, union bounds, geometric waits, linearity, harmonic estimates, and product measures. Guessing and coupon collector results assume the indicated marginal and phase laws. |
| [Contraction.lean](Contraction.lean) | 13.4–13.6 | Reduction to fixed-terminal cuts, uniform edge contraction and the minimum-cut count for a positive minimum cut. Disconnected graphs with cut value zero need separate treatment. |
| [RandomSatHash.lean](RandomSatHash.lean) | 13.14–13.16, 13.22–13.25 | Exact 7/8 average and retry analysis, uniform and linear hashing. A self-collision adds a term in (13.23). A two-key counterexample refutes the unrestricted bound. |
| [Selection.lean](Selection.lean) | 13.17–13.21 | Arbitrary-pivot order statistics, expected linear selection bound and balanced Quicksort cost trees. |
| [QuickLaw.lean](QuickLaw.lean) | 13.19–13.21 | Uniform rank averaging. With five keys only one rank passes the literal quarter test. The uniform bound of five expected attempts preserves the asymptotic estimate. |
| [RandomClosest.lean](RandomClosest.lean) | 13.26–13.33 | Grid packing, collision assumptions, correctness and exact counting over permutations to bound rebuilds and average dictionary charges. |
| [Marking.lean](Marking.lean) | 13.34–13.41 | LRU, marking phases, window lower bounds and competitive charges under the stated phase certificates. |
| [MarkingLaw.lean](MarkingLaw.lean) | 13.40–13.41 | Uniform eviction symmetry and stale-item probabilities, expected phase bound and comparison using first-occurrence lists and offline windows. |
| [Chernoff.lean](Chernoff.lean) | 13.42–13.48 | Strict upper and lower tails, unit-mean and logarithmic-mean corollaries and union estimates. |
| [BallsBins.lean](BallsBins.lean) | 13.45–13.46 | Uniform assignment functions, joint load bounds at the implicit threshold γ log γ = log n and for at least 16n log n jobs. |
| [PacketRouting.lean](PacketRouting.lean) | 13.47–13.48 | Random offsets, simple routes, per-block slots, no collisions, rounded schedule length and a polynomial tail bound. |
| [RandomExercises.lean](RandomExercises.lean) | Solved Exercises 1–2 | Random domination by sampling with replacement in a regular graph, plus a bit-flip involution giving the expected number of satisfied parity equations. |
| [Threshold.lean](Threshold.lean) | 13.45 | Existence of γ, two-sided bounds by log n / log log n up to a factor of two, and an explicit simultaneous load bound. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterThirteen
lake env python3 scripts/check_proofs.py 13
```
