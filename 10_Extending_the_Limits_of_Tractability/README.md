# Chapter 10 · Extending the Limits of Tractability

The branching algorithm reuses the Chapter 8 vertex-cover predicate. Decomposition theorems use finite bags built by growth steps. The separation oracle and its resource charge are explicit parameters.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 10. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [CoverSearch.lean](CoverSearch.lean) | 10.1–10.4 | Degree tests, vertex-cover branching, Boolean decision algorithm and proof of correctness. A separate work recurrence charges the sparse edge bound per node after preprocessing. |
| [Forests.lean](Forests.lean) | 10.5–10.12 | Forests via hereditary leaf removal, greedy selection including isolated vertices, weighted tree DP, path coloring with frontier states and permutation budgets. |
| [TreeDecomposition.lean](TreeDecomposition.lean) | 10.13–10.21 | Separators, width and bag-count bounds, independent-set recurrence, linked sets and the alternative of a width-below-4w decomposition or an obstruction to width below w. The singleton tree has width zero. |
| [Forcing.lean](Forcing.lean) | 10.22–10.23 | Clause forcing, bounded branching and search-tree call counts. The clause characterization excludes tautological clauses. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterTen
lake env python3 scripts/check_proofs.py 10
```
