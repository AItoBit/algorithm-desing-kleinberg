import DynamicPrograms
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Prod.Lex

/-! # Chapter 6, solved exercise 1. Highway billboards

Coordinates are in nondecreasing order. A solution lists sites from east
to west. The interval of a site at x is [x, x+5], a common translation
of the textbook intervals. The endpoint tag excludes touching intervals.
-/

namespace Kleinberg.Dynamic.Billboard

variable {T V : Type} [LinearOrder T] [Add T] [OfNat T 5]

/-- Search earlier positions from east to west. Return a prefix size. -/
def cutoff (x : ℕ → T) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if x j + 5 < x i then j+1 else cutoff x i j

theorem bound (x : ℕ → T) (i n : ℕ) : cutoff x i n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cutoff]
    split <;> omega

/-- The direct predecessor search is quadratic overall, a polynomial
implementation that avoids any assumption about precomputed cutoffs. -/
def comparisons (x : ℕ → T) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if x j + 5 < x i then 1 else comparisons x i j + 1

def preprocessing (x : ℕ → T) : ℕ → ℕ
  | 0 => 0
  | n+1 => preprocessing x n + comparisons x n n

theorem search_cost (x : ℕ → T) (i n : ℕ) : comparisons x i n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [comparisons]
    split <;> omega

theorem quadratic (x : ℕ → T) (n : ℕ) : preprocessing x n ≤ n*n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [preprocessing, Nat.succ_mul, Nat.mul_succ]
    have := search_cost x n n
    omega

variable {x : ℕ → T} [AddRightMono T] (sorted : Monotone x)

theorem cutoff_spec (h : Monotone x) (i j n : ℕ) :
    j < cutoff x i n ↔ j < n ∧ x j + 5 < x i := by
  induction n with
  | zero => simp [cutoff]
  | succ n ih =>
    rw [cutoff]
    split
    · rename_i far
      exact ⟨fun lt => ⟨lt,lt_of_le_of_lt (add_le_add_right (h (Nat.le_of_lt_succ lt)) _) far⟩,
        fun a => a.1⟩
    · rename_i close
      rw [ih]
      exact ⟨fun a => ⟨by omega,a.2⟩,fun a => ⟨by
        have ne : j ≠ n := fun e => close (e ▸ a.2)
        omega,a.2⟩⟩

/-- Linear-order endpoint refinement. Equality at five miles puts the
finish tag after the start tag and therefore excludes the pair. -/
def intervals (sorted : Monotone x) (revenue : ℕ → V) : Weighted.Input (Lex (T × Bool)) V where
  start i := toLex (x i,false)
  finish i := toLex (x i + 5,true)
  value := revenue
  p i := cutoff x i i
  bound i := bound x i i
  cutoff i j := by
    simpa [Prod.Lex.toLex_le_toLex,not_le_of_gt Bool.false_lt_true] using cutoff_spec sorted i j i

def Placement (x : ℕ → T) (n : ℕ) (xs : List ℕ) :=
  (∀ i ∈ xs, i < n) ∧ xs.Pairwise (fun i j => j < i ∧ x j + 5 < x i)

variable (revenue : ℕ → V)

theorem compatible (n : ℕ) (xs : List ℕ) :
    Weighted.Valid (intervals sorted revenue) n xs ↔ Placement x n xs := by
  simp [Weighted.Valid,intervals,Prod.Lex.toLex_le_toLex,not_le_of_gt Bool.false_lt_true,Placement]

variable [AddCommMonoid V]

theorem total (xs : List ℕ) :
    Weighted.score (intervals sorted revenue) xs = (xs.map revenue).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [Weighted.score,ih,List.map_cons,List.sum_cons]; rfl

variable [LinearOrder V]

def solve (sorted : Monotone x) (revenue : ℕ → V) (n : ℕ) :=
  Weighted.solve (intervals sorted revenue) n

variable [IsOrderedAddMonoid V]

theorem optimal (n : ℕ) :
    let out := solve sorted revenue n
    Placement x n out.2 ∧ (out.2.map revenue).sum = out.1 ∧
      ∀ xs, Placement x n xs → (xs.map revenue).sum ≤ out.1 := by
  obtain ⟨valid,eq,best⟩ := Weighted.correct (intervals sorted revenue) n
  exact ⟨(compatible sorted revenue _ _).mp valid,(total sorted revenue _).symm.trans eq,
    fun xs hx => (total sorted revenue xs).symm.le.trans
      (best xs ((compatible sorted revenue _ _).mpr hx))⟩

theorem recurrence (i : ℕ) :
    (solve sorted revenue (i+1)).1 =
      max (revenue i + (solve sorted revenue (cutoff x i i)).1) (solve sorted revenue i).1 :=
  Weighted.bellman (intervals sorted revenue) i

def sites (i : ℕ) := if i = 0 then 6 else if i = 1 then 7 else if i = 2 then 12 else 14

theorem sites_sorted : Monotone sites := by
  intro i j ij
  unfold sites
  split_ifs <;> omega

def income (i : ℕ) := if i = 0 then 5 else if i = 1 then 6 else if i = 2 then 5 else 1

/-- Revenue 10, recovered at mile markers 12 and 6. -/
theorem example_solution : solve sites_sorted income 4 = (10,[2,0]) := by decide

end Kleinberg.Dynamic.Billboard
