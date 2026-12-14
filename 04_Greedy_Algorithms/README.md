# Chapter 4 · Greedy Algorithms

For the exchange arguments, start with `cut`, `cycle` and `membership` in SpanningTree. The proofs use edge identifiers so that parallel edges can be distinguished.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 4. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Scheduling.lean](Scheduling.lean) | 4.1–4.6 | Earliest-finish selection, stays-ahead proof, depth lower bound and optimal room assignment by direct search. |
| [Lateness.lean](Lateness.lean) | 4.7–4.10, 4.40 | Earliest-deadline exchange with idle time and minimum hiking stops for feasible routes. |
| [Caching.lean](Caching.lean) | 4.11–4.13 | Reduction of schedules with prefetches, exchange and optimality of the executable farthest-in-future policy. |
| [Dijkstra.lean](Dijkstra.lean) | 4.14–4.15, 4.22 | Shortest paths for nonnegative edge lengths, key updates and operation counts under a priority-queue budget. |
| [SpanningTree.lean](SpanningTree.lean) | 4.16–4.21, 4.41 | Positive-cost network design. Correctness of Kruskal, rooted Prim and reverse-delete for distinct weights, plus membership by cheaper-edge reachability. |
| [UnionFind.lean](UnionFind.lean) | 4.23–4.25 | Union by size, relabeling charges, pointer depth and Kruskal's cost estimate under explicit sorting and operation budgets. |
| [Clustering.lean](Clustering.lean) | 4.26 | Kruskal stopped at k clusters maximizes spacing, including tied distances. |
| [Huffman.lean](Huffman.lean) | 4.27–4.33 | Unique decoding, pruning, deepest siblings, contraction and optimality for all legal tie choices. The selection process is an inductive relation. |
| [Arborescence.lean](Arborescence.lean) | 4.34–4.39, Exercise 32 | Cycle contraction, expansion, existence of a run, optimum branching and a factor-two variant. |
| [Licenses.lean](Licenses.lean) | Solved Exercise 2 | Optimal purchase order, adjacent exchange and removal of idle months. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterFour
lake env python3 scripts/check_proofs.py 4
```
