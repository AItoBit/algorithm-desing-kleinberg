import Mathlib.Tactic

/-!
# Chapter 8, §8.8. Numerical reductions

These are correctness proofs of the instance transformations. The machine
model and NP-completeness of the source problem are separate obligations.
-/
namespace Kleinberg.Numerical
open Finset

def pack (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * pack B n (fun i => f (i+1))

theorem pack_bound (B n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < B) :
    pack B n f < B^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have step := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
    have le := Nat.mul_le_mul_left B step
    rw [pow_succ', pack]
    rw [Nat.mul_succ] at le
    have := h 0 (by omega)
    omega

theorem digits (B n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B) :
    pack B n f = pack B n g ↔ ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack]
    have tail := ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))
    constructor
    · intro eq
      have lo := hf 0 (by omega)
      have hi := hg 0 (by omega)
      have hd := congrArg (· % B) eq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt hi] at hd
      rw [hd] at eq
      have rest := tail.mp (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel eq))
      rintro (_|i) h
      · exact hd
      · exact rest i (by omega)
    · intro eq
      rw [eq 0 (by omega), tail.mpr (fun i hi => eq (i+1) (by omega))]

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem pack_sum (B n : ℕ) (f : I → ℕ → ℕ) (S : Finset I) :
    ∑ t ∈ S, pack B n (f t) = pack B n (fun i => ∑ t ∈ S, f t i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, sum_add_distrib, ← mul_sum]
    rw [ih (fun t i => f t (i+1))]

def SubsetSum (w : I → ℕ) (W : ℕ) := ∃ S : Finset I, (∑ i ∈ S, w i) = W

structure Triple (n : ℕ) where
  x : Fin n
  y : Fin n
  z : Fin n

def bit {n} (t : Triple n) (i : ℕ) :=
  if i = t.x.val ∨ i = n + t.y.val ∨ i = 2*n + t.z.val then 1 else 0

/-- Each column in the three disjoint coordinate blocks is covered exactly once. -/
def Perfect {n} (t : I → Triple n) (S : Finset I) :=
  ∀ i < 3*n, (∑ j ∈ S, bit (t j) i) = 1

/-- (8.23) The extra digit of headroom prevents all carries. The base is
at least two even for an empty triple family. -/
theorem matching_iff {n} (t : I → Triple n) :
    let B := max 2 (Fintype.card I + 1)
    (∃ S, Perfect t S) ↔
      SubsetSum (fun j => pack B (3*n) (bit (t j))) (pack B (3*n) (fun _ => 1)) := by
  intro B
  unfold SubsetSum
  apply exists_congr
  intro S
  rw [pack_sum _ _ (fun j => bit (t j))]
  have lo : 2 ≤ B := le_max_left _ _
  apply Iff.symm
  apply digits <;> intro i hi
  · have le : (∑ j ∈ S, bit (t j) i) ≤ ∑ _ ∈ S, (1:ℕ) :=
      sum_le_sum fun j _ => by unfold bit; split <;> omega
    simp at le
    have := card_le_univ S
    unfold B
    omega
  · omega

/-- A chronological execution of the ordinary jobs between two time bounds,
allowing arbitrary idle gaps. -/
def Fits (w : I → ℕ) : ℕ → ℕ → List I → Prop
  | s, e, [] => s ≤ e
  | s, e, i :: xs => ∃ t, s ≤ t ∧ Fits w (t + w i) e xs

omit [Fintype I] in
theorem fits_iff (w : I → ℕ) (s e : ℕ) (xs : List I) :
    Fits w s e xs ↔ s + (xs.map w).sum ≤ e := by
  induction xs generalizing s with
  | nil => simp [Fits]
  | cons i xs ih =>
    simp only [Fits, ih, List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨t,h,l⟩
      omega
    · intro le
      exact ⟨s,le_rfl,by omega⟩

/-- Single machine, common ordinary release/deadline. One extra unit job
has window [W,W+1] and necessarily occupies the entire window. -/
def Schedulable [DecidableEq I] (w : I → ℕ) (W deadline : ℕ) :=
  ∃ left right : List I, (left ++ right).Perm (univ.toList) ∧
    Fits w 0 W left ∧ Fits w (W+1) deadline right

/-- (8.24) Oversized targets are rejected in a preliminary check. -/
theorem schedule_iff [DecidableEq I] (w : I → ℕ) (W : ℕ) :
    SubsetSum w W ↔ W ≤ (∑ i, w i) ∧ Schedulable w W ((∑ i, w i) + 1) := by
  constructor
  · rintro ⟨S, h⟩
    have total := sum_add_sum_compl S w
    refine ⟨by omega, S.toList, Sᶜ.toList, ?_, ?_, ?_⟩
    · apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _,
        by simp; grind⟩) (nodup_toList _)
      simp
    · rw [fits_iff, Finset.sum_map_toList]
      linarith
    · rw [fits_iff, Finset.sum_map_toList]
      linarith
  · rintro ⟨_,xs,ys,perm,left,right⟩
    have total := (perm.map w).sum_eq
    rw [List.map_append, List.sum_append, Finset.sum_map_toList] at total
    rw [fits_iff] at left right
    have nd := (List.nodup_append.mp (perm.nodup_iff.mpr (nodup_toList _))).1
    exact ⟨xs.toFinset, by rw [List.sum_toFinset _ nd]; linarith⟩

end Kleinberg.Numerical
