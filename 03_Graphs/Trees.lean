import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Kleinberg & Tardos, §3.1. Trees

The vertex set is finite and nonempty. Writing the equation as m + 1 = n
avoids any ambiguity about subtraction when using natural numbers.
-/

namespace Kleinberg.Trees

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem unique_paths (h : G.IsTree) (u v : V) :
    ∃! p : G.Walk u v, p.IsPath := h.existsUnique_path u v

variable [Finite V]

/-- (3.1) -/
theorem tree_edge_count (h : G.IsTree) :
    Nat.card G.edgeSet + 1 = Nat.card V := (isTree_iff_connected_and_card.mp h).2

/-- A minimal connected extension of a forest is a spanning tree.
Indeed, each edge on a hypothetical cycle could be deleted, so minimality
would put the entire cycle inside the original forest. -/
theorem extend_forest [Nonempty V] (hG : G.IsAcyclic) :
    ∃ T : SimpleGraph V, G ≤ T ∧ T.IsTree := by
  classical
  let S := {T : SimpleGraph V | G ≤ T ∧ T.Connected}
  have top : (⊤ : SimpleGraph V) ∈ S := ⟨le_top, connected_top⟩
  obtain ⟨T, _, hT⟩ := S.toFinite.exists_le_minimal top
  obtain ⟨inc, conn⟩ := hT.prop
  refine ⟨T, inc, conn, ?_⟩
  intro u w hw
  have edges : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      by_contra absent
      have nb : ¬ T.IsBridge s(x,y) := fun b =>
        (isBridge_iff_mem_and_forall_cycle_notMem.mp b).2 w hw he
      have small : G ≤ T.deleteEdges {s(x,y)} := by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨inc hab, ?_⟩
        intro eq
        have : s(a,b) = s(x,y) := eq
        exact absent (this ▸ (show s(a,b) ∈ G.edgeSet from hab))
      have back := hT.le_of_le (y := T.deleteEdges {s(x,y)})
        ⟨small, conn.connected_delete_edge_of_not_isBridge nb⟩ (T.deleteEdges_le _)
      have adj : T.Adj x y := w.edges_subset_edgeSet he
      exact (deleteEdges_adj.mp (back adj)).2 rfl
  exact hG _ (hw.transfer edges)

/-- (3.2) In the acyclic case the count forces the extension to add zero edges. -/
theorem connected_of_acyclic_count [Nonempty V] (hG : G.IsAcyclic)
    (count : Nat.card G.edgeSet + 1 = Nat.card V) : G.Connected := by
  classical
  obtain ⟨T, inc, tree⟩ := extend_forest hG
  have eq : G = T := by
    by_contra ne
    have lt : G.edgeSet ⊂ T.edgeSet := edgeSet_ssubset_edgeSet.mpr (lt_of_le_of_ne inc ne)
    have less : Nat.card G.edgeSet < Nat.card T.edgeSet := by
      simpa only [Nat.card_coe_set_eq] using Set.ncard_lt_ncard lt (Set.toFinite _)
    have := tree_edge_count tree
    omega
  exact eq.symm ▸ tree.isConnected

/-- (3.2) All three implications of the two-out-of-three criterion. -/
theorem two_out_of_three [Nonempty V] (G : SimpleGraph V) :
    (G.Connected → G.IsAcyclic → Nat.card G.edgeSet + 1 = Nat.card V) ∧
    (G.Connected → Nat.card G.edgeSet + 1 = Nat.card V → G.IsAcyclic) ∧
    (G.IsAcyclic → Nat.card G.edgeSet + 1 = Nat.card V → G.Connected) :=
  ⟨fun hc ha => tree_edge_count ⟨hc, ha⟩,
   fun hc he => (isTree_iff_connected_and_card.mpr ⟨hc, he⟩).IsAcyclic,
   connected_of_acyclic_count⟩

end Kleinberg.Trees

