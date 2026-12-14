import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

/-!
# Chapter 6, §6.5. Noncrossing matching on intervals

Use an arbitrary compatibility relation and a gap of four intervening
positions. The optimization domain below is the full finite family of
matchings. The recurrence is derived from this specification.
-/

namespace Kleinberg.DynamicProgramming.IntervalPairs

open Finset
open scoped Classical
noncomputable section

abbrev Arc := ℕ × ℕ
abbrev Family := Finset Arc

/-- Two distinct pairs must be strictly disjoint or strictly nested. This
simultaneously excludes shared endpoints and interleaving endpoints. -/
def Apart (a b : Arc) : Prop :=
  a.2 < b.1 ∨ b.2 < a.1 ∨ (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2)

variable (C : ℕ → ℕ → Prop) {i j t : ℕ} {S L R : Family}

structure Valid (i j : ℕ) (S : Family) : Prop where
  inside : ∀ a ∈ S, i ≤ a.1 ∧ a.1 + 4 < a.2 ∧ a.2 ≤ j ∧ C a.1 a.2
  separate : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Apart a b

def choices (i j : ℕ) : Finset Family :=
  ((range (j+1) ×ˢ range (j+1)).powerset).filter (Valid C i j)

theorem choices_iff : S ∈ choices C i j ↔ Valid C i j S := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
  intro a ha
  obtain ⟨_, gap, hi, _⟩ := h.inside a ha
  exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩

def opt (i j : ℕ) := (choices C i j).sup Finset.card

theorem attained (i j : ℕ) : ∃ S, Valid C i j S ∧ opt C i j = S.card := by
  have empty : Valid C i j ∅ := ⟨by simp, by simp⟩
  obtain ⟨S, h, eq⟩ := (choices C i j).exists_mem_eq_sup
    ⟨∅, (choices_iff C).mpr empty⟩ Finset.card
  exact ⟨S, (choices_iff C).mp h, eq⟩

theorem bound (h : Valid C i j S) : S.card ≤ opt C i j :=
  le_sup (f := Finset.card) ((choices_iff C).mpr h)

theorem initial (short : j ≤ i + 4) : opt C i j = 0 := by
  obtain ⟨S, h, eq⟩ := attained C i j
  rw [eq, card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨lo, gap, hi, _⟩ := h.inside a ha
  omega

private theorem combine (hi : 1 ≤ i) (lo : i ≤ t) (gap : t + 4 < j) (ok : C t j)
    (left : Valid C i (t-1) L) (right : Valid C (t+1) (j-1) R) :
    Valid C i j (insert (t,j) (L ∪ R)) ∧
      (insert (t,j) (L ∪ R)).card = 1 + L.card + R.card := by
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,g,h,_⟩ := left.inside a ha
    obtain ⟨l,_⟩ := right.inside a hb
    omega
  have fresh : (t,j) ∉ L ∪ R := by
    intro h
    rcases mem_union.mp h with l | r
    · have h' : j ≤ t-1 := (left.inside _ l).2.2.1; omega
    · have h' : t+1 ≤ t := (right.inside _ r).1; omega
  refine ⟨⟨?_, ?_⟩, by rw [card_insert_of_notMem fresh, card_union_of_disjoint dis]; omega⟩
  · intro a ha
    rcases mem_insert.mp ha with e | h
    · subst a; exact ⟨lo, gap, le_rfl, ok⟩
    rcases mem_union.mp h with l | r
    · obtain ⟨u,v,w,d⟩ := left.inside _ l
      exact ⟨u,v,by omega,d⟩
    · obtain ⟨u,v,w,d⟩ := right.inside _ r
      exact ⟨by omega,v,by omega,d⟩
  · intro a ha b hb ne
    have parts (z : Arc) (hz : z ∈ insert (t,j) (L ∪ R)) :
        (z.1 = t ∧ z.2 = j) ∨ (z ∈ L ∧ z.2 < t) ∨ (z ∈ R ∧ t < z.1 ∧ z.2 < j) := by
      rcases mem_insert.mp hz with e | h
      · exact Or.inl (by simp [e])
      rcases mem_union.mp h with l | r
      · have := (left.inside _ l).2.2.1; exact Or.inr (Or.inl ⟨l, by omega⟩)
      · obtain ⟨u,_,v,_⟩ := right.inside _ r; exact Or.inr (Or.inr ⟨r, by omega, by omega⟩)
    rcases parts a ha with a₀ | ⟨al,al'⟩ | ⟨ar,ar'⟩ <;>
      rcases parts b hb with b₀ | ⟨bl,bl'⟩ | ⟨br,br'⟩
    · exact False.elim (ne (Prod.ext (by omega) (by omega)))
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · exact left.separate _ al _ bl ne
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · exact right.separate _ ar _ br ne

private theorem split_bound (h : Valid C i j S) (pair : (t,j) ∈ S) :
    S.card ≤ 1 + opt C i (t-1) + opt C (t+1) (j-1) := by
  let L := S.filter fun a => a.2 < t
  let R := S.filter fun a => t < a.1 ∧ a.2 < j
  have l : Valid C i (t-1) L := by
    refine ⟨?_, fun _ ha _ hb => h.separate _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1⟩
    intro a ha
    obtain ⟨ha,lt⟩ := mem_filter.mp ha
    obtain ⟨u,v,_,d⟩ := h.inside a ha
    exact ⟨u,v,by omega,d⟩
  have r : Valid C (t+1) (j-1) R := by
    refine ⟨?_, fun _ ha _ hb => h.separate _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1⟩
    intro a ha
    obtain ⟨ha,lt⟩ := mem_filter.mp ha
    obtain ⟨_,v,_,d⟩ := h.inside a ha
    exact ⟨by omega,v,by omega,d⟩
  have cover : S.erase (t,j) ⊆ L ∪ R := by
    intro a ha
    obtain ⟨ne, mem⟩ := mem_erase.mp ha
    have sep := h.separate _ mem _ pair ne
    obtain ⟨_,gap,hi,_⟩ := h.inside _ mem
    simp only [Apart] at sep
    simp only [L, R, mem_union, mem_filter, mem, true_and]
    omega
  have := card_le_card cover
  have := card_union_le L R
  have := card_erase_add_one pair
  have := bound C l
  have := bound C r
  omega

def partners (i j : ℕ) : Finset ℕ :=
  (range j).filter fun t => i ≤ t ∧ t + 4 < j ∧ C t j

/-- (6.13) The final index is free or it belongs to a unique arc (t,j),
leaving two independent subintervals. A maximum over no partners is zero. -/
theorem recurrence (hi : 1 ≤ i) :
    opt C i j = max (opt C i (j-1)) ((partners C i j).sup fun t =>
      1 + opt C i (t-1) + opt C (t+1) (j-1)) := by
  apply le_antisymm
  · obtain ⟨S, h, eq⟩ := attained C i j
    rw [eq]
    by_cases used : ∃ t, (t,j) ∈ S
    · obtain ⟨t, ht⟩ := used
      obtain ⟨lo,gap,_,ok⟩ := h.inside _ ht
      have mem : t ∈ partners C i j := mem_filter.mpr
        ⟨mem_range.mpr (by simp at gap; omega), lo, gap, ok⟩
      exact le_max_of_le_right (le_trans (split_bound C h ht) (le_sup
        (f := fun t => 1 + opt C i (t-1) + opt C (t+1) (j-1)) mem))
    apply le_max_of_le_left
    apply bound C
    refine ⟨?_, h.separate⟩
    rintro ⟨a,b⟩ hab
    obtain ⟨l,g,u,d⟩ := h.inside _ hab
    have ne : b ≠ j := by intro e; subst b; exact used ⟨a, hab⟩
    simp only at l g u d ⊢
    exact ⟨l, g, by omega, d⟩
  · apply max_le
    · obtain ⟨S,h,eq⟩ := attained C i (j-1)
      rw [eq]
      apply bound C
      refine ⟨?_, h.separate⟩
      intro a ha
      obtain ⟨l,g,u,d⟩ := h.inside _ ha
      exact ⟨l,g,by omega,d⟩
    · apply Finset.sup_le
      intro t ht
      obtain ⟨_,lo,gap,ok⟩ := mem_filter.mp ht
      obtain ⟨L,l,el⟩ := attained C i (t-1)
      obtain ⟨R,r,er⟩ := attained C (t+1) (j-1)
      obtain ⟨v,card⟩ := combine C hi lo gap ok l r
      rw [el, er, ← card]
      exact bound C v

end
end Kleinberg.DynamicProgramming.IntervalPairs
