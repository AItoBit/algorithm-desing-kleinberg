# Chapter 6 · Dynamic Programming

The core table implementations retain solutions as shared lists. Runtime lemmas count table entries, relaxations or modeled operations. Individual proofs state the required input preparation and invariants.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 6. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [DynamicPrograms.lean](DynamicPrograms.lean) | 6.1–6.12, 6.37 | Weighted scheduling with precomputed predecessor indices, segmentation with supplied costs, subset sum and 0–1 knapsack. The segmentation model allows singleton blocks. |
| [IntervalPairs.lean](IntervalPairs.lean) | 6.13 | Optimal noncrossing matching recurrence with arbitrary base compatibility and at least four intervening positions. |
| [Alignment.lean](Alignment.lean) | 6.14–6.21 | Natural-number alignment costs, forward and reverse recurrences, rolling columns, optimal Hirschberg split and work bound. |
| [BellmanFord.lean](BellmanFord.lean) | 6.22–6.36 | Real-cost walks with infinity for unreachable states, in-place relaxation, stabilization and negative cycles. Pointer and dormant-label results depend on the indicated local invariants. |
| [Billboard.lean](Billboard.lean) | Solved Exercise 1 | Sorted highway sites, strict five-mile exclusion, computed predecessors, optimality and the numerical example. |
| [Hirschberg.lean](Hirschberg.lean) | 6.16–6.21 | Executable midpoint search and optimal trace reconstruction for arbitrary input lengths. Resource bounds concern the recurrences in Alignment. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterSix
lake env python3 scripts/check_proofs.py 6
```
