import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! # §7.5. Matching and unit-capacity flow

The middle-edge variables are a matrix. Conservation forces the source-arc
and sink-arc values to equal the row and column sums. We keep those sums
explicit in the capacity constraints.
-/

namespace Kleinberg.Bipartite
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

structure UnitFlow (adj : X → Finset Y) (f : X → Y → ℕ) : Prop where
  allowed : ∀ x y, f x y ≠ 0 → y ∈ adj x
  cap : ∀ x y, f x y ≤ 1
  row : ∀ x, ∑ y, f x y ≤ 1
  col : ∀ y, ∑ x, f x y ≤ 1

structure Matching (adj : X → Finset Y) (M : Finset (X × Y)) : Prop where
  allowed : ∀ x y, (x,y) ∈ M → y ∈ adj x
  left : ∀ x y z, (x,y) ∈ M → (x,z) ∈ M → y = z
  right : ∀ x y z, (x,z) ∈ M → (y,z) ∈ M → x = y

def value (f : X → Y → ℕ) := ∑ x, ∑ y, f x y
def support (f : X → Y → ℕ) := univ.filter fun p : X × Y => f p.1 p.2 = 1
def indicator (M : Finset (X × Y)) (x : X) (y : Y) : ℕ := if (x,y) ∈ M then 1 else 0

variable {adj : X → Finset Y} {f : X → Y → ℕ} {M : Finset (X × Y)}

omit [DecidableEq X] [DecidableEq Y] in
theorem support_card (hf : UnitFlow adj f) : (support f).card = value f := by
  rw [support, card_filter, Fintype.sum_prod_type, value]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have := hf.cap x y
  split <;> simp_all
  omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem single {g : X → ℕ} (h : ∑ x, g x ≤ 1) {x y : X}
    (hx : g x = 1) (hy : g y = 1) : x = y := by
  classical
  by_contra ne
  have b : ∑ i ∈ ({x,y} : Finset X), g i ≤ ∑ i, g i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simp [ne, hx, hy] at b
  omega

omit [DecidableEq X] [DecidableEq Y] in
/-- (7.34)–(7.36) Unit flow selects a matching of the same size. -/
theorem extract (hf : UnitFlow adj f) : Matching adj (support f) ∧ (support f).card = value f := by
  refine ⟨⟨?_, ?_, ?_⟩, support_card hf⟩
  · intro x y h
    simp [support] at h
    exact hf.allowed x y (by omega)
  · intro x y z hy hz
    simp [support] at hy hz
    exact single (hf.row x) hy hz
  · intro x y z hx hy
    simp [support] at hx hy
    exact single (g := fun w => f w z) (hf.col z) hx hy

theorem embed (h : Matching adj M) : UnitFlow adj (indicator M) ∧ value (indicator M) = M.card := by
  have hf : UnitFlow adj (indicator M) := by
    constructor
    · intro x y hxy
      exact h.allowed x y (by simpa [indicator] using hxy)
    · intro x y
      unfold indicator
      split <;> omega
    · intro x
      simp only [indicator, sum_boole, Nat.cast_id]
      exact card_le_one.mpr fun y hy z hz => h.left x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
    · intro y
      simp only [indicator, sum_boole, Nat.cast_id]
      exact card_le_one.mpr fun x hx z hz => h.right x z y (mem_filter.mp hx).2 (mem_filter.mp hz).2
  have eq : support (indicator M) = M := by ext ⟨x,y⟩; simp [support, indicator]
  exact ⟨hf, (support_card hf).symm.trans (congrArg Finset.card eq)⟩

/-- (7.37) The two optimization problems have the same attainable values. -/
theorem equivalent_sizes (adj : X → Finset Y) (k : ℕ) :
    (∃ M, Matching adj M ∧ M.card = k) ↔ ∃ f, UnitFlow adj f ∧ value f = k := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact ⟨_, embed h⟩
  · rintro ⟨f, h, rfl⟩
    exact ⟨_, extract h⟩

theorem maximum_of_maximum (hf : UnitFlow adj f)
    (best : ∀ g, UnitFlow adj g → value g ≤ value f) :
    Matching adj (support f) ∧ ∀ M, Matching adj M → M.card ≤ (support f).card := by
  refine ⟨(extract hf).1, ?_⟩
  intro M h
  rw [support_card hf, ← (embed h).2]
  exact best _ (embed h).1

omit [DecidableEq X] [DecidableEq Y] in
theorem source_bound (hf : UnitFlow adj f) : value f ≤ Fintype.card X := by
  simpa [value] using sum_le_sum (s := (univ : Finset X)) (fun x _ => hf.row x)

/-- (7.38) At most n unit augmentations, each scanning m + 2n edges. -/
theorem matching_work (m n a : ℕ) (sparse : n ≤ 2*m) (augmentations : a ≤ n) :
    (m + 2*n)*a ≤ 5*m*n := Nat.mul_le_mul (by omega) augmentations

def Perfect (adj : X → Finset Y) :=
  ∃ p : X → Y, Function.Bijective p ∧ ∀ x, p x ∈ adj x

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem hall_necessary (h : Perfect adj) (A : Finset X) : A.card ≤ (A.biUnion adj).card := by
  obtain ⟨p,hp,e⟩ := h
  rw [← card_image_of_injective A hp.1]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_biUnion.mpr ⟨x,hx,e x⟩

omit [DecidableEq X] in
/-- (7.39)–(7.40) Hall's theorem and its obstruction certificate. -/
theorem hall (adj : X → Finset Y) (same : Fintype.card X = Fintype.card Y) :
    Perfect adj ↔ ∀ A : Finset X, A.card ≤ (A.biUnion adj).card := by
  refine ⟨hall_necessary, ?_⟩
  intro h
  obtain ⟨p,inj,ok⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adj).mp h
  exact ⟨p, (Fintype.bijective_iff_injective_and_card p).mpr ⟨inj,same⟩, ok⟩

omit [DecidableEq X] in
theorem hall_certificate (adj : X → Finset Y) (same : Fintype.card X = Fintype.card Y) :
    Perfect adj ∨ ∃ A : Finset X, (A.biUnion adj).card < A.card := by
  rw [hall adj same]
  exact or_iff_not_imp_left.mpr fun h => by push_neg at h; exact h

end Kleinberg.Bipartite
