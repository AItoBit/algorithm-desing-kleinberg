# Chapter 11 · Approximation Algorithms

A correction to (11.24) matters for the guarantee. On one edge with both vertex weights equal to 1, the vector (½, ½) is LP-optimal at cost 1. Rounding both entries up costs 2. `sharp_example` checks this example and `rounding` proves the corrected bound 2·LP.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 11. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Balancing.lean](Balancing.lean) | 11.1–11.5 | List scheduling and sorted scheduling for integral durations, including the 2 and 3/2 approximation factors. |
| [Centers.lean](Centers.lean) | 11.6–11.8 | Double-radius coverage, packing lower bound and farthest-first 2-approximation. |
| [GreedyCover.lean](GreedyCover.lean) | 11.9–11.12 | Existence of a greedy run on a finite coverable instance, first-cover charges and harmonic ratios for set and vertex cover. |
| [CoverBounds.lean](CoverBounds.lean) | 11.13–11.15, 11.21–11.25 | Dual price certificates, binary formulation, relaxation and rounding under a supplied fractional optimum. |
| [PathPricing.lean](PathPricing.lean) | 11.16–11.20 | Short paths, price increases, capacity and approximation ratios for runs satisfying the stated selection and stopping conditions. |
| [Rounding.lean](Rounding.lean) | 11.26–11.33 | Generalized balancing with positive rational durations. Given an LP optimum, support minimization and Hall's condition give integral rounding. No LP runtime analysis. |
| [ApproxKnapsack.lean](ApproxKnapsack.lean) | 11.34–11.41 | Rational rounding, scaled objective, value-indexed tables, and the interval conflict bound. |
| [ApproxRecovery.lean](ApproxRecovery.lean) | 11.34–11.41 | Solution recovery, a 1 + 1/k bound with positive k and a feasible maximum-value item of positive value, and shortest-interval-first 2-approximation. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterEleven
lake env python3 scripts/check_proofs.py 11
```
