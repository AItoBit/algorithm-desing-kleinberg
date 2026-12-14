# Chapter 5 · Divide and Conquer

`sortAndCount_spec` and `multiply_correct` link computed answers to their mathematical definitions. The recurrence results track comparisons or arithmetic operations and do not estimate hardware time.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 5. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Recurrences.lean](Recurrences.lean) | 5.1–5.6, 5.13, 5.16 | Exact-halving recurrences, rounded mergesort, Karatsuba multiplication with carry bounds, peak search and a stock-trading application. |
| [Inversions.lean](Inversions.lean) | 5.7 | Merge, sorting, strict inversion count with repeated keys and a comparison bound. |
| [ClosestPair.lean](ClosestPair.lean) | 5.8–5.12 | Real planar points and squared distances. Strip packing gives a seven-position bound. Correctness uses valid recursive runs and the work estimate uses the stated recurrence. |
| [FFT.lean](FFT.lean) | 5.14–5.15 | Even–odd decomposition, DFT orthogonality, interpolation, padded array multiplication and a field-operation bound. Arithmetic is exact. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterFive
lake env python3 scripts/check_proofs.py 5
```
