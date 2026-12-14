import Mathlib.Tactic

/-! # §§8.1 and 8.4. Graph reductions

Decision equivalences are proved on finite instances. Vertices index the
sets even when distinct vertices happen to induce identical incidence sets.
No cost model for input encodings is implicit in these equivalences.
-/

namespace Kleinberg.Reductions
open Finset
variable {V : Type} [DecidableEq V] (G : Finset (V × V))

def Cover (S : Finset V) := ∀ e ∈ G, e.1 ∈ S ∨ e.2 ∈ S
def Independent (S : Finset V) := ∀ e ∈ G, ¬ (e.1 ∈ S ∧ e.2 ∈ S)
def HasCover (k : ℕ) := ∃ S, S.card ≤ k ∧ Cover G S
def HasIndependent (k : ℕ) := ∃ S, k ≤ S.card ∧ Independent G S

section Complement
variable [Fintype V]

/-- (8.3) The complement of an independent set is a vertex cover. -/
theorem complement (S : Finset V) : Independent G S ↔ Cover G Sᶜ := by
  simp only [Independent, Cover, mem_compl]
  grind

/-- (8.4) Thresholds beyond the vertex count require a separate rejection. -/
theorem independent_to_cover (k : ℕ) :
    HasIndependent G k ↔ k ≤ Fintype.card V ∧ HasCover G (Fintype.card V - k) := by
  constructor
  · rintro ⟨S,hs,hi⟩
    exact ⟨hs.trans (card_le_univ _),Sᶜ,by rw [card_compl]; omega,(complement G S).mp hi⟩
  · rintro ⟨h, S,hs,hc⟩
    exact ⟨Sᶜ,by rw [card_compl]; omega,(complement G _).mpr (by simpa)⟩

/-- (8.5) Reverse reduction, including a budget above the number of vertices. -/
theorem cover_to_independent (k : ℕ) :
    HasCover G k ↔ HasIndependent G (Fintype.card V - k) := by
  constructor
  · rintro ⟨S,hs,hc⟩
    exact ⟨Sᶜ,by rw [card_compl]; omega,(complement G _).mpr (by simpa)⟩
  · rintro ⟨S,hs,hi⟩
    exact ⟨Sᶜ,by rw [card_compl]; omega,(complement G S).mp hi⟩
end Complement

def incident (x : V) := G.filter (fun e => e.1 = x ∨ e.2 = x)

theorem covered_iff (S : Finset V) : Cover G S ↔ S.biUnion (incident G) = G := by
  constructor
  · intro h
    ext e
    simp only [mem_biUnion,incident,mem_filter]
    constructor
    · rintro ⟨_,_,he,_⟩
      exact he
    · intro he
      rcases h e he with a|b
      · exact ⟨_,a,he,.inl rfl⟩
      · exact ⟨_,b,he,.inr rfl⟩
  · intro h e he
    rw [← h] at he
    obtain ⟨x,hx,hmem⟩ := mem_biUnion.mp he
    rcases (mem_filter.mp hmem).2 with eq|eq
    · exact .inl (eq.symm ▸ hx)
    · exact .inr (eq.symm ▸ hx)

/-- (8.6) The universe is the finite edge set. -/
theorem vertex_to_set_cover (k : ℕ) : HasCover G k ↔
    ∃ S : Finset V, S.card ≤ k ∧ S.biUnion (incident G) = G := by
  simp_rw [HasCover,covered_iff]

/-- (8.7) Looplessness is essential for the packing reduction. -/
theorem packing (simple : ∀ e ∈ G, e.1 ≠ e.2) (S : Finset V) :
    Independent G S ↔ (S : Set V).PairwiseDisjoint (incident G) := by
  constructor
  · intro hi x hx y hy ne
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨eg,a⟩ := mem_filter.mp he
    have b := (mem_filter.mp hf).2
    have h := hi e eg
    change x ∈ S at hx
    change y ∈ S at hy
    grind
  · intro hd e he both
    exact disjoint_left.mp (hd both.1 both.2 (simple e he))
      (mem_filter.mpr ⟨he,.inl rfl⟩) (mem_filter.mpr ⟨he,.inr rfl⟩)

theorem independent_to_packing (simple : ∀ e ∈ G, e.1 ≠ e.2) (k : ℕ) :
    HasIndependent G k ↔ ∃ S : Finset V, k ≤ S.card ∧
      (S : Set V).PairwiseDisjoint (incident G) := by
  simp_rw [HasIndependent,packing G simple]

/-- (8.28) One access event per edge. Each event has exactly its endpoints
as eligible witnesses, and a single user can witness many events. -/
theorem coalition (k : ℕ) : HasCover G k ↔
    ∃ users : Finset V, users.card ≤ k ∧ ∀ t ∈ G, ∃ u ∈ users, t ∈ incident G u := by
  unfold HasCover
  refine exists_congr fun S => and_congr_right fun _ => ?_
  constructor
  · intro hc t ht
    rcases hc t ht with h|h
    · exact ⟨_,h,mem_filter.mpr ⟨ht,.inl rfl⟩⟩
    · exact ⟨_,h,mem_filter.mpr ⟨ht,.inr rfl⟩⟩
  · intro h t ht
    obtain ⟨u,hu,he⟩ := h t ht
    rcases (mem_filter.mp he).2 with eq|eq
    · exact .inl (eq.symm ▸ hu)
    · exact .inr (eq.symm ▸ hu)

end Kleinberg.Reductions
