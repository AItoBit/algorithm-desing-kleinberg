# Chapter 9 · PSPACE A Class of Problems beyond NP

`PlanSearch` runs the midpoint search with a counter. It avoids keeping an exponential list of states. `Space` reuses the abstract complexity model from Chapter 8. The cell counts refer to the specified stack models.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 9. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Space.lean](Space.lean) | 9.1–9.5, 9.9–9.11 | Exhaustive certificate search, alternating games, minimax and the weighted facility-location reduction. The PSPACE-completeness transfer assumes machine and encoding laws and the cited hardness of QSAT. |
| [Planning.lean](Planning.lean) | 9.6–9.8 | Binary counter with exact shortest length 2ⁿ − 1, finite-state upper bound, and reachability by repeated halving. The base case accepts equal states so that the empty plan is valid. |
| [PlanSearch.lean](PlanSearch.lean) | 9.7–9.8 | Bit-vector operators, arbitrary length budget, counter-based enumeration, unbounded reachability decision and a quadratic bound in the frame model. |
| [GridWalks.lean](GridWalks.lean) | Solved Exercise 1 | Exact count for self-avoiding lattice walks, bounds 2ᵏ to 4ᵏ for k moves, and a direction-stack space budget. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterNine
lake env python3 scripts/check_proofs.py 9
```
