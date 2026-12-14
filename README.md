# Algorithm Design in Lean 4

Lean 4 formalizations of selected algorithms, proofs, and exercises from *Algorithm Design* by Jon Kleinberg and Éva Tardos.

**13 chapters** · **83 Lean modules** · **1,450 named theorems and lemmas**

You can run an algorithm, inspect its specification, and follow the proof that connects the two. For a first example, try counting inversions with merge sort. For a longer proof, follow [max-flow/min-cut](07_Network_Flow/Flow.lean) into [edge-disjoint paths](07_Network_Flow/DisjointPaths.lean).

## Quick start

Install Git and [elan](https://github.com/leanprover/elan). The project pins [Lean 4.24.0](lean-toolchain) and [Mathlib 4.24.0](lakefile.toml).

```sh
git clone https://github.com/AItoBit/algorithm-desing-kleinberg.git
cd algorithm-desing-kleinberg
lake exe cache get
lake build
```

To build just the chapter used in the example, run `lake build ChapterFive` in place of `lake build`. The [Lake configuration](lakefile.toml) lists all chapter targets.

## Try a verified algorithm

An inversion is a pair of positions where the earlier value is strictly larger. In `[3, 1, 2, 1]`, the 3 contributes three inversions and the 2 contributes one. The equal 1s contribute none.

Run this example from the repository root in a Bash-compatible shell.

```sh
lake env lean --stdin <<'LEAN'
import Inversions
open Kleinberg.DivideConquer.Inversions

#eval (sortAndCount [3, 1, 2, 1]).sorted
#eval (sortAndCount [3, 1, 2, 1]).count
#check sortAndCount_spec
LEAN
```

The first two lines of output are `[1, 1, 2, 3]` and `4`. The [proof of `sortAndCount_spec`](05_Divide_and_Conquer/Inversions.lean) covers every finite list over a linear order. It proves that the output is a sorted permutation, the count is exact, and the algorithm uses at most $n\lceil\log_2 n\rceil$ comparisons for $n>0$.

## Chapter index

Chapters 4–13 include guides that map modules to numbered results in the book and explain the assumptions behind each proof.

| Chapter | Topics | Modules | Named proofs |
| --- | --- | ---: | ---: |
| [01 · Introduction](01_Introduction_Some_Representative_Problems) | Stable matching, deferred acceptance, scheduling | 1 | 100 |
| [02 · Basics of Algorithm Analysis](02_Basics_of_Algorithm_Analysis) | Asymptotic growth, operation counts, heaps | 7 | 175 |
| [03 · Graphs](03_Graphs) | Trees, BFS, DFS, topological ordering | 7 | 220 |
| [04 · Greedy Algorithms](04_Greedy_Algorithms) | Scheduling, caching, Dijkstra, spanning trees, Huffman coding | 10 | 188 |
| [05 · Divide and Conquer](05_Divide_and_Conquer) | Recurrences, inversions, closest pair, Karatsuba, FFT | 4 | 45 |
| [06 · Dynamic Programming](06_Dynamic_Programming) | Knapsack, sequence alignment, Hirschberg, Bellman–Ford | 6 | 97 |
| [07 · Network Flow](07_Network_Flow) | Max-flow/min-cut, matching, disjoint paths, circulation | 7 | 112 |
| [08 · NP and Computational Intractability](08_NP_and_Computational_Intractability) | Certificates, 3-SAT, Hamiltonian cycles, reductions | 9 | 96 |
| [09 · PSPACE](09_PSPACE_A_Class_of_Problems_beyond_NP) | Quantified formulas, games, planning, space bounds | 4 | 54 |
| [10 · Extending the Limits of Tractability](10_Extending_the_Limits_of_Tractability) | Parameterized vertex cover, tree DP, tree decompositions | 4 | 75 |
| [11 · Approximation Algorithms](11_Approximation_Algorithms) | Set cover, LP rounding, load balancing, knapsack | 8 | 73 |
| [12 · Local Search](12_Local_Search) | Hopfield networks, MaxCut, labeling, cost-sharing games | 3 | 45 |
| [13 · Randomized Algorithms](13_Randomized_Algorithms) | Random contraction, hashing, caching, Chernoff bounds | 13 | 170 |

## Verification

After `lake build`, use Python 3 to run the [proof audit](scripts/check_proofs.py). Pass all chapter numbers explicitly to check the entire project.

```sh
lake env python3 scripts/check_proofs.py 1 2 3 4 5 6 7 8 9 10 11 12 13
```

For a single chapter, use `lake env python3 scripts/check_proofs.py 5`. With no arguments the script checks Chapters 4–13.

The audit runs Lean's `#print axioms` on named theorems and lemmas, including private helpers. It checks that every query returns a result and allows only `propext`, `Classical.choice`, and `Quot.sound`. The counts above include helper lemmas and exclude anonymous examples.

## Scope

The project covers selected results and exercises in each chapter. Some proofs analyze executable Lean functions. Others reason about all runs satisfying a mathematical specification. Complexity bounds use the operation counts and machine assumptions stated in each module.

For example, [NumericalChain.lean](08_NP_and_Computational_Intractability/NumericalChain.lean) proves an equivalence from 3-SAT to scheduling and bounds the size of the construction. Its finite enumeration is noncomputable. [Classes.lean](08_NP_and_Computational_Intractability/Classes.lean) states P versus NP as an open question.
