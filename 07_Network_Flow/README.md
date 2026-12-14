# Chapter 7 · Network Flow

Start with `max_flow_min_cut` in Flow. All networks in this construction use integral capacities. The matching, path and circulation modules develop separate applications of flow and cut certificates.

The numbers refer to Kleinberg and Tardos, *Algorithm Design*, Chapter 7. Each row describes the scope of the formal proofs. Exercise coverage is selective.

| Lean module | Source | Results and assumptions |
| --- | --- | --- |
| [Flow.lean](Flow.lean) | 7.1–7.14, 7.68 | Residual augmentations, conservation, cut identities, bounded integral runs, terminal optimality, max-flow/min-cut and a one-unit perturbation. |
| [Scaling.lean](Scaling.lean) | 7.15–7.33 | Scaling cut and phase estimates, preflow labels, excess reachability and event counts. Bounds for push–relabel assume stated update and trace laws. |
| [Matching.lean](Matching.lean) | 7.34–7.40 | Bipartite matching as integral matrix flow, extraction, size equivalence, Hall's condition and scan estimates. |
| [DisjointPaths.lean](DisjointPaths.lean) | 7.41–7.48 | Unit-flow decomposition, cancellation and directed and undirected edge versions of Menger's theorem. |
| [Circulation.lean](Circulation.lean) | 7.49–7.52 | Balance, auxiliary source and sink, cut criterion and removal of lower bounds. |
| [FlowModels.lean](FlowModels.lean) | 7.53–7.60, 7.69 | Survey and doctor assignments, airline links, segmentation, project closure and baseball elimination under nonnegative win allowances. |
| [MinCostMatching.lean](MinCostMatching.lean) | 7.61–7.67 | Alternating exchanges, negative cycles, reduced costs, compatible prices and equilibrium. Completed-run analysis assumes the distance updates in the model. |

## Verification

Run these commands from the repository root with the pinned Lean and Mathlib 4.24.0 toolchain. The [audit](../scripts/check_proofs.py) checks named theorems and lemmas, including private declarations, using `#print axioms`.

```sh
lake build ChapterSeven
lake env python3 scripts/check_proofs.py 7
```
