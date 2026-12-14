import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Kleinberg & Tardos, §11.2. Center selection -/

namespace Kleinberg.Approx.Centers

variable {V : Type*} [DecidableEq V] {d : V → V → ℝ} {S C O : Finset V} {r : ℝ}

/-- The two-hop triangle bound allows competing centers outside the sites. -/
def Triangle (d : V → V → ℝ) : Prop :=
  ∀ x y c, d x y ≤ d x c + d y c

def Covers (d : V → V → ℝ) (S C : Finset V) (r : ℝ) :=
  ∀ x ∈ S, ∃ c ∈ C, d x c ≤ r

def Outside (d : V → V → ℝ) (C : Finset V) (r : ℝ) (x : V) :=
  ∀ c ∈ C, r < d x c

/-- Each new center must be outside every previously chosen ball. -/
inductive Net (d : V → V → ℝ) (S : Finset V) (r : ℝ) : Finset V → Prop where
  | start : Net d S r ∅
  | add {C x} (prev : Net d S r C) (site : x ∈ S) (far : Outside d C (2*r) x) :
      Net d S r (insert x C)

theorem Net.sites (h : Net d S r C) : C ⊆ S := by
  induction h with
  | start => simp
  | add _ site _ ih => exact Finset.insert_subset site ih

theorem Net.separated (h : Net d S r C) :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*r < d x y ∨ 2*r < d y x := by
  induction h with
  | start => simp
  | add _ _ far ih =>
    intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with rfl | oldx
    · exact .inl (far _ ((Finset.mem_insert.mp hy).resolve_left (Ne.symm ne)))
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact .inr (far _ oldx)
    · exact ih _ oldx _ hy ne

/- (11.6) The stopping condition gives the claimed double radius. -/
omit [DecidableEq V] in
theorem double_cover (done : ¬ ∃ x ∈ S, Outside d C (2*r) x) : Covers d S C (2*r) := by
  intro x hx
  by_contra! h
  exact done ⟨x,hx,h⟩

/-- Every pair of selected sites must map to different competing centers. -/
theorem Net.packing (h : Net d S r C) (tri : Triangle d) (opt : Covers d S O r) :
    C.card ≤ O.card := by
  have assign (x : C) : ∃ c : O, d x c ≤ r := by
    obtain ⟨c,hc,le⟩ := opt x (h.sites x.property)
    exact ⟨⟨c,hc⟩,le⟩
  let f : C → O := fun x => (assign x).choose
  have close (x : C) : d x (f x) ≤ r := (assign x).choose_spec
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    have xy : (x : V) ≠ y := fun e => ne (Subtype.ext e)
    have a := close x
    rw [eq] at a
    have b := close y
    rcases h.separated _ x.property _ y.property xy with far | far
    · linarith [tri x y (f y)]
    · linarith [tri y x (f y)]
  simpa using Fintype.card_le_of_injective f inj

/-- (11.7) Exceeding the budget certifies infeasibility at radius r. -/
theorem too_many (h : Net d S r C) (tri : Triangle d) {k : ℕ}
    (over : k < C.card) (small : O.card ≤ k) : ¬ Covers d S O r :=
  fun opt => (Nat.not_lt_of_ge ((h.packing tri opt).trans small)) over

/-- Farthest-first traversal. The universal threshold formulation also
allows an arbitrary first center when the chosen set is empty. -/
inductive Farthest (d : V → V → ℝ) (S : Finset V) : ℕ → Finset V → Prop where
  | start : Farthest d S 0 ∅
  | add {k C x} (prev : Farthest d S k C) (site : x ∈ S) (fresh : x ∉ C)
      (maximal : ∀ y ∈ S, ∀ t, Outside d C t y → Outside d C t x) :
      Farthest d S (k+1) (insert x C)

variable {k : ℕ}

theorem Farthest.size (run : Farthest d S k C) : C.card = k := by
  induction run with
  | start => rfl
  | add _ _ fresh _ ih => rw [Finset.card_insert_of_notMem fresh, ih]

theorem Farthest.prefix_net (run : Farthest d S k C) {y : V} (hy : y ∈ S)
    (miss : Outside d C (2*r) y) : Net d S r C := by
  induction run with
  | start => exact .start
  | add _ site _ best ih =>
    have prev := fun c hc => miss c (Finset.mem_insert_of_mem hc)
    exact .add (ih prev) site (best y hy _ prev)

/-- (11.8) A site left uncovered at twice the competing radius would give
k+1 packed points, contradicting the preceding injection. -/
theorem farthest_two_approx (run : Farthest d S k C) (tri : Triangle d)
    (self : ∀ x, d x x = 0) (nonneg : 0 ≤ r) (small : O.card ≤ k)
    (opt : Covers d S O r) : C.card = k ∧ Covers d S C (2*r) := by
  refine ⟨run.size,double_cover ?_⟩
  rintro ⟨x,hx,miss⟩
  have fresh : x ∉ C := fun h => by linarith [miss x h,self x]
  have pack := (Net.add (run.prefix_net hx miss) hx miss).packing tri opt
  rw [Finset.card_insert_of_notMem fresh,run.size] at pack
  omega

end Kleinberg.Approx.Centers
