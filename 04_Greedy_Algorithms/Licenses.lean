import Mathlib.Tactic

/-! Chapter 4, Solved Exercise 2. A license bought in month t costs
100 r^t. We allow ties and idle months. Month one matches the book's example. -/

namespace Kleinberg.Greedy.Licenses
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def cost : ℕ → List R → R
  | _, [] => 0
  | t, x :: xs => 100*x^t + cost (t+1) xs

def plan (xs : List R) : List R := xs.mergeSort (fun a b => decide (a ≥ b))

def Growing (xs : List R) := ∀ x ∈ xs, 1 < x

/-- At most one purchase per month. -/
inductive Schedule : ℕ → List R → R → Prop where
  | done {t} : Schedule t [] 0
  | buy {t x xs p} : Schedule (t+1) xs p → Schedule t (x::xs) (100*x^t+p)
  | wait {t xs p} : Schedule (t+1) xs p → Schedule t xs p

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem consecutive (t : ℕ) (xs : List R) : Schedule t xs (cost t xs) := by
  induction xs generalizing t with
  | nil => exact .done
  | cons _ _ ih => exact .buy (ih _)

theorem no_delay (t : ℕ) (xs : List R) (h : Growing xs) : cost t xs ≤ cost (t+1) xs := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [cost,cost]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (h a (by simp)).le (Nat.le_succ _)) (by norm_num))
      (ih _ (fun x hx => h _ (.tail _ hx)))

theorem no_idle {t : ℕ} {xs : List R} {p : R} (s : Schedule t xs p) (h : Growing xs) :
    cost t xs ≤ p := by
  induction s with
  | done => exact le_rfl
  | buy _ ih => exact add_le_add le_rfl (ih (fun _ hx => h _ (.tail _ hx)))
  | wait _ ih => exact (no_delay _ _ h).trans (ih h)

/-- The price increment between adjacent months is strictly larger for
the license with the greater growth factor. -/
theorem exchange (t : ℕ) {x y : R} (hx : 1 < x) (hxy : x < y) :
    100*y^t + 100*x^(t+1) < 100*x^t + 100*y^(t+1) := by
  have pos : 0 < x := by linarith
  have b : x^t*(x-1) < y^t*(y-1) :=
    calc x^t*(x-1) < x^t*(y-1) :=
          mul_lt_mul_of_pos_left (by linarith) (pow_pos pos _)
         _ ≤ y^t*(y-1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le hxy.le _) (by linarith)
  rw [pow_succ,pow_succ]
  linarith

private theorem insert_bound (t : ℕ) {x : R} (hx : 1 < x) (xs : List R) :
    cost t (List.orderedInsert (· ≥ ·) x xs) ≤ cost t (x :: xs) := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.orderedInsert]
    split
    · exact le_rfl
    rename_i less
    have swap := exchange t hx (lt_of_not_ge less)
    have tail := ih (t+1)
    simp only [cost] at tail ⊢
    linarith

private theorem sort_bound (t : ℕ) (xs : List R) (h : Growing xs) :
    cost t (xs.insertionSort (· ≥ ·)) ≤ cost t xs := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons a xs ih =>
    refine (insert_bound t (h _ (.head _)) (xs.insertionSort (· ≥ ·))).trans ?_
    exact add_le_add le_rfl (ih _ (fun _ hx => h _ (.tail _ hx)))

/-- Merge-sort gives a feasible descending order of minimum total cost
among all permutations and every possible placement of idle months. -/
theorem optimal (t : ℕ) (xs : List R) (h : Growing xs) :
    (plan xs).Perm xs ∧ (plan xs).Sorted (· ≥ ·) ∧ Schedule t (plan xs) (cost t (plan xs)) ∧
    ∀ ys p, ys.Perm xs → Schedule t ys p → cost t (plan xs) ≤ p := by
  have perm : (plan xs).Perm xs := List.mergeSort_perm _ _
  have ordered : (plan xs).Sorted (· ≥ ·) := List.sorted_mergeSort' (· ≥ ·) xs
  refine ⟨perm, ordered, consecutive _ _, ?_⟩
  intro ys p hy s
  have good : Growing ys := fun _ h' => h _ (hy.mem_iff.mp h')
  have eq := List.eq_of_perm_of_sorted
    ((perm.trans hy.symm).trans (List.perm_insertionSort (· ≥ ·) ys).symm)
    ordered (List.sorted_insertionSort _ _)
  rw [eq]
  exact (sort_bound t ys good).trans (no_idle s good)

example : cost 1 ([2,3,4] : List ℚ) = 7500 ∧
    cost 1 (plan ([2,3,4] : List ℚ)) = 2100 := by
  have h : plan ([2,3,4] : List ℚ) = [4,3,2] := by
    unfold plan
    rw [List.mergeSort_eq_insertionSort (· ≥ ·)]
    norm_num [List.insertionSort, List.orderedInsert]
  rw [h]
  norm_num [cost]

end Kleinberg.Greedy.Licenses
