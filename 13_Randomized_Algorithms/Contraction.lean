import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Cast

/-!
# Chapter 13, §13.2. Global minimum cuts

A vertex partition into supernodes is given by its label map. Edge IDs
are retained throughout, so uniform choices include parallel edges with
their original multiplicities. A cut is represented by its side containing
a fixed vertex. The counting bound requires positive minimum cut size.
-/

namespace Kleinberg.Contraction

open Finset

structure Graph (V E : Type) where
  left : E → V
  right : E → V

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E)

def edges (A : Finset V) : Finset E :=
  univ.filter fun e => ¬(G.left e ∈ A ↔ G.right e ∈ A)

def Proper (A : Finset V) : Prop := A.Nonempty ∧ ∃ x, x ∉ A

def Best (A : Finset V) : Prop :=
  Proper A ∧ ∀ B, Proper B → (edges G A).card ≤ (edges G B).card

def arcs (A : Finset V) :=
  ∑ e, ((if G.left e ∈ A ∧ G.right e ∉ A then 1 else 0) +
        (if G.right e ∈ A ∧ G.left e ∉ A then 1 else 0) : ℕ)

omit [Fintype V] [DecidableEq E] in
theorem bidirected (A : Finset V) : arcs G A = (edges G A).card := by
  unfold arcs edges
  simp only [Finset.card_filter]
  apply sum_congr rfl
  intro e _
  split_ifs <;> grind

omit [DecidableEq E] in
/-- (13.4) The best of the n − 1 fixed-source minimum-cut answers is global. -/
theorem fixed_source (s : V) (answers : V → Finset V)
    (cuts : ∀ t, t ≠ s → s ∈ answers t ∧ t ∉ answers t)
    (minimum : ∀ t, t ≠ s → ∀ A, s ∈ A → t ∉ A → arcs G (answers t) ≤ arcs G A)
    (u : V) (ne : u ≠ s)
    (best : ∀ t, t ≠ s → arcs G (answers u) ≤ arcs G (answers t)) :
    Best G (answers u) := by
  refine ⟨⟨⟨s, (cuts u ne).1⟩, u, (cuts u ne).2⟩, ?_⟩
  rintro B ⟨⟨v,hv⟩, t, ht⟩
  have aux (A : Finset V) (x : V) (hs : s ∈ A) (hx : x ∉ A) :
      (edges G (answers u)).card ≤ (edges G A).card := by
    have neq : x ≠ s := fun h => hx (h.symm ▸ hs)
    rw [← bidirected, ← bidirected]
    exact (best x neq).trans (minimum x neq A hs hx)
  by_cases h : s ∈ B
  · exact aux B t h ht
  · have eq : edges G Bᶜ = edges G B := by
      ext e
      simp only [edges, mem_filter, mem_compl]
      tauto
    rw [← eq]
    exact aux Bᶜ v (mem_compl.mpr h) (fun h => mem_compl.mp h hv)

def labels (p : V → V) := univ.image p

def live (p : V → V) := univ.filter fun e => p (G.left e) ≠ p (G.right e)

def merge (p : V → V) (e : E) (x : V) :=
  if p x = p (G.left e) then p (G.right e) else p x

def Safe (p : V → V) (A : Finset V) : Prop :=
  ∀ x y, p x = p y → (x ∈ A ↔ y ∈ A)

def output (s : V) (p : V → V) := univ.filter fun x => p x = p s

variable {G} {p : V → V} {A : Finset V} {e : E} {s : V}

omit [DecidableEq E] in
theorem merge_card (he : e ∈ live G p) :
    (labels (merge G p e)).card + 1 = (labels p).card := by
  have ne := (mem_filter.mp he).2
  have eq : labels (merge G p e) = (labels p).erase (p (G.left e)) := by
    ext x
    simp only [labels, mem_erase, mem_image, mem_univ, true_and, merge]
    constructor
    · rintro ⟨y, rfl⟩
      split
      · exact ⟨Ne.symm ne, _, rfl⟩
      · exact ⟨by assumption, _, rfl⟩
    · rintro ⟨h, y, rfl⟩
      exact ⟨y, if_neg h⟩
  rw [eq]
  exact card_erase_add_one (mem_image_of_mem _ (mem_univ _))

omit [Fintype V] [DecidableEq E] in
theorem safe_merge (h : Safe p A) (avoid : e ∉ edges G A) : Safe (merge G p e) A := by
  have same : G.left e ∈ A ↔ G.right e ∈ A := by simpa [edges] using avoid
  intro x y he
  unfold merge at he
  split_ifs at he with hx hy hz
  · exact (h _ _ hx).trans (h _ _ hy).symm
  · exact (h _ _ hx).trans (same.trans (h _ _ he))
  · exact (h _ _ he).trans (same.symm.trans (h _ _ hz).symm)
  · exact h _ _ he

omit [Fintype V] [DecidableEq E] in
theorem safe_subset (h : Safe p A) : edges G A ⊆ live G p := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, fun eq => (mem_filter.mp he).2 (h _ _ eq)⟩

private theorem terminal (hs : s ∈ A) (proper : Proper A) (safe : Safe p A)
    (two : (labels p).card = 2) : output s p = A := by
  obtain ⟨t, ht⟩ := proper.2
  have ne : p s ≠ p t := fun h => ht ((safe _ _ h).mp hs)
  have both : ({p s, p t} : Finset V) ⊆ labels p :=
    insert_subset (mem_image_of_mem _ (mem_univ _))
      (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _)))
  have eq := eq_of_subset_of_card_le both (by simp [ne, two])
  ext x
  simp only [output, mem_filter, mem_univ, true_and]
  refine ⟨fun h => (safe _ _ h).mpr hs, ?_⟩
  intro hx
  have mem : p x ∈ labels p := mem_image_of_mem _ (mem_univ _)
  rw [← eq, mem_insert, mem_singleton] at mem
  exact mem.resolve_right fun he => ht ((safe _ _ he).mp hx)

omit [DecidableEq E] in
/-- Every active supernode defines a cut of the original graph. -/
private theorem degree_bound (best : Best G A) (many : 1 < (labels p).card) :
    (labels p).card * (edges G A).card ≤ 2 * (live G p).card := by
  let block (a : V) := univ.filter fun x => p x = a
  have proper (a) (ha : a ∈ labels p) : Proper (block a) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp many
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    refine ⟨⟨x, by simp [block]⟩, ?_⟩
    by_cases h : p i = p x
    · exact ⟨j, by simp [block, show p j ≠ p x from fun e => ne (h.trans e.symm)]⟩
    · exact ⟨i, by simp [block, h]⟩
  calc
    _ = ∑ _a ∈ labels p, (edges G A).card := by simp
    _ ≤ ∑ a ∈ labels p, (edges G (block a)).card :=
      sum_le_sum fun a ha => best.2 _ (proper _ ha)
    _ = ∑ e, (if p (G.left e) ≠ p (G.right e) then 2 else 0) := by
      simp only [edges, Finset.card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases h : p (G.left e) = p (G.right e)
      · simp [block, h]
      have hit (x) : p x ∈ labels p := mem_image_of_mem _ (mem_univ _)
      have each (a : V) :
          (if ¬(G.left e ∈ block a ↔ G.right e ∈ block a) then 1 else 0 : ℕ) =
          (if p (G.left e) = a then 1 else 0) + (if p (G.right e) = a then 1 else 0) := by
        simp only [block, mem_filter, mem_univ, true_and]
        split_ifs <;> grind
      simp_rw [each, sum_add_distrib]
      simp [hit, h]
    _ = _ := by
      unfold live
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

noncomputable def probability (G : Graph V E) (s : V) :
    ℕ → (V → V) → Finset V → ℚ
  | 0, p, A => if output s p = A then 1 else 0
  | n+1, p, A =>
    (∑ e ∈ live G p, probability G s n (merge G p e) A) / (live G p).card

omit [DecidableEq E] in
theorem nonnegative (n : ℕ) : 0 ≤ probability G s n p A := by
  induction n generalizing p with
  | zero => simp [probability]; split <;> norm_num
  | succ n ih =>
    rw [probability]
    exact div_nonneg (sum_nonneg (fun e _ => ih)) (by positivity)

omit [DecidableEq E] in
theorem total_mass (n : ℕ) (family : Finset (Finset V)) :
    ∑ A ∈ family, probability G s n p A ≤ 1 := by
  induction n generalizing p with
  | zero => simp [probability]; split <;> norm_num
  | succ n ih =>
    simp only [probability, ← sum_div]
    rw [sum_comm]
    by_cases h : (live G p).card = 0
    · simp [h]
    apply (div_le_iff₀ (by positivity : 0 < ((live G p).card : ℚ))).mpr
    simpa using sum_le_sum (s := live G p) (fun e _ => ih (p := merge G p e))

private theorem survival (n m k : ℕ) (pos : 0 < m) (bound : (n+3)*k ≤ 2*m) :
    1 / ((n+3).choose 2 : ℚ) ≤
    ((m : ℚ) - k) * (1 / ((n+2).choose 2 : ℚ)) / m := by
  have h : ((n:ℚ)+3) * k ≤ 2*m := by exact_mod_cast bound
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  rw [show (n:ℚ)+3-1 = n+2 by ring, show (n:ℚ)+2-1 = n+1 by ring]
  field_simp
  nlinarith

/-- At each safe stage, at most 2/(n+3) of the live edges cross the target. -/
theorem conditional_bound (best : Best G A) (pos : 0 < (edges G A).card)
    (hs : s ∈ A) (safe : Safe p A) (n : ℕ) (count : (labels p).card = n+2) :
    1 / ((n+2).choose 2 : ℚ) ≤ probability G s n p A := by
  induction n generalizing p with
  | zero =>
    rw [probability, terminal hs best.1 safe count, if_pos rfl]
    norm_num
  | succ n ih =>
    have sub := safe_subset (G := G) safe
    have nonempty := pos.trans_le (card_le_card sub)
    have bound := degree_bound best (p := p) (by omega)
    rw [count] at bound
    rw [probability]
    apply (survival n _ _ nonempty bound).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    have sz : (((live G p \ edges G A).card : ℕ) : ℚ) =
        (live G p).card - ((edges G A).card : ℚ) := by
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    rw [← sz, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun e _ _ => nonnegative _))
    intro e he
    obtain ⟨hl, ha⟩ := mem_sdiff.mp he
    exact ih (safe_merge safe ha) (by have := merge_card hl; omega)

omit [Fintype V] [DecidableEq V] in
private theorem initial_safe (A : Finset V) : Safe id A := by
  intro x y he
  simp at he
  rw [he]

/-- (13.5) Probability of returning any one prescribed positive minimum cut. -/
theorem karger (best : Best G A) (pos : 0 < (edges G A).card) (hs : s ∈ A)
    (hn : 2 ≤ Fintype.card V) :
    1 / ((Fintype.card V).choose 2 : ℚ) ≤
      probability G s (Fintype.card V - 2) id A := by
  have h := conditional_bound best pos hs (initial_safe A) (Fintype.card V - 2)
    (by simp [labels, Nat.sub_add_cancel hn])
  rwa [Nat.sub_add_cancel hn] at h

/-- (13.6) Any family of distinct minimum cuts, oriented at s. Positive
minimum size is essential because disconnected graphs can have exponentially
many zero cuts. -/
theorem count_minimum_cuts (G : Graph V E) (s : V) (hn : 2 ≤ Fintype.card V)
    (family : Finset (Finset V))
    (ok : ∀ A ∈ family, Best G A ∧ 0 < (edges G A).card ∧ s ∈ A) :
    family.card ≤ (Fintype.card V).choose 2 := by
  have h := sum_le_sum (s := family) (fun A ha =>
    karger (ok A ha).1 (ok A ha).2.1 (ok A ha).2.2 hn)
  have bound := h.trans (total_mass _ _)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at bound
  have pos : 0 < ((Fintype.card V).choose 2 : ℚ) := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_iff₀ pos, one_mul] at bound
  exact_mod_cast bound

end Kleinberg.Contraction

