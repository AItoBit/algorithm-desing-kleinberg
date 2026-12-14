import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

/-! # §5.3. Counting inversions during merge sort -/
namespace Kleinberg.DivideConquer.Inversions

variable {α : Type} [LinearOrder α]

/-- Every position contributes the number of smaller entries strictly to its right. -/
def inversions : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (· < x) + inversions xs

def cross : List α → List α → ℕ
  | [], _ => 0
  | x :: xs, ys => ys.countP (· < x) + cross xs ys

theorem split_count (xs ys : List α) :
    inversions (xs ++ ys) = inversions xs + inversions ys + cross xs ys := by
  induction xs with
  | nil => simp [cross, inversions]
  | cons x xs ih =>
    rw [List.cons_append, inversions, List.countP_append, ih, inversions, cross]
    omega

theorem cross_perm {xs xs' ys ys' : List α} (ha : xs.Perm xs') (hb : ys.Perm ys') :
    cross xs ys = cross xs' ys' := by
  induction ha with
  | nil => rfl
  | cons x _ ih => rw [cross, cross, ih, hb.countP_eq]
  | swap x y l =>
    simp only [cross]
    have same : cross l ys = cross l ys' := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [cross, cross, ih, hb.countP_eq]
    rw [same, hb.countP_eq, hb.countP_eq]
    omega
  | trans p q hp hq =>
    have same : ∀ l : List α, cross l ys = cross l ys' := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [cross, cross, ih, hb.countP_eq]
    exact hp.trans ((same _).symm.trans hq)

private theorem right_cons (xs ys : List α) (y : α) :
    cross xs (y :: ys) = xs.countP (y < ·) + cross xs ys := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    rw [cross, cross, List.countP_cons, List.countP_cons, ih]
    omega

structure Result (α : Type) where
  sorted : List α
  count : ℕ
  comparisons : ℕ

/-- Store the remaining left length explicitly, avoiding a length scan at every pop. -/
def mergeCount (left : ℕ) (xs ys : List α) : Result α :=
  match xs, ys with
  | [], bs => ⟨bs, 0, 0⟩
  | as, [] => ⟨as, 0, 0⟩
  | a :: as, b :: bs =>
    if a ≤ b then
      let r := mergeCount (left - 1) as (b :: bs)
      ⟨a :: r.sorted, r.count, r.comparisons + 1⟩
    else
      let r := mergeCount left (a :: as) bs
      ⟨b :: r.sorted, left + r.count, r.comparisons + 1⟩
termination_by xs.length + ys.length

theorem mergeCount_spec (xs ys : List α) (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    let r := mergeCount xs.length xs ys
    r.sorted = xs.merge ys (· ≤ ·) ∧ r.count = cross xs ys ∧
    r.comparisons ≤ xs.length + ys.length := by
  induction xs, ys using List.merge.induct (fun (a b : α) => decide (a ≤ b)) with
  | case1 bs => simp [mergeCount, cross]
  | case2 xs ne =>
    have zero : ∀ l : List α, cross l [] = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp [cross, ih]
    cases xs <;> simp [mergeCount, zero]
  | case3 a as b bs h ih =>
    simp only [decide_eq_true_eq] at h
    have no : (b :: bs).countP (· < a) = 0 := by
      apply List.countP_eq_zero.mpr
      intro z hz
      have hb : b ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp hy).1 _ hz
      simpa using not_lt_of_ge (h.trans hb)
    obtain ⟨eq, cnt, bound⟩ := ih (List.pairwise_cons.mp hx).2 hy
    simp only [mergeCount, if_pos h, List.length_cons, Nat.add_sub_cancel,
      List.cons_merge_cons, decide_eq_true_eq, eq, cnt, cross, no, Nat.zero_add]
    simp only [List.length_cons] at bound
    exact ⟨trivial, trivial, by omega⟩
  | case4 a as b bs h ih =>
    simp only [decide_eq_true_eq] at h
    have all : (a :: as).countP (b < ·) = (a :: as).length := by
      apply List.countP_eq_length.mpr
      intro z hz
      have ha : a ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp hx).1 _ hz
      exact decide_eq_true (lt_of_lt_of_le (lt_of_not_ge h) ha)
    obtain ⟨eq, cnt, bound⟩ := ih hx (List.pairwise_cons.mp hy).2
    rw [mergeCount, if_neg h, List.cons_merge_cons, if_neg (by simpa using h), right_cons, all]
    exact ⟨congrArg (b :: ·) eq, congrArg (_ + ·) cnt, by
      simp only [List.length_cons] at bound ⊢
      omega⟩

/-- The depth budget halves the input until each piece has at most one element. -/
def divide : ℕ → List α → Result α
  | 0, xs => ⟨xs, 0, 0⟩
  | d+1, xs =>
    let k := xs.length / 2
    let a := divide d (xs.take k)
    let b := divide d (xs.drop k)
    let m := mergeCount k a.sorted b.sorted
    ⟨m.sorted, a.count + b.count + m.count, a.comparisons + b.comparisons + m.comparisons⟩

theorem divide_spec (d : ℕ) (xs : List α) (size : xs.length ≤ 2^d) :
    let r := divide d xs
    r.sorted.Perm xs ∧ r.sorted.Pairwise (· ≤ ·) ∧ r.count = inversions xs ∧
      r.comparisons ≤ xs.length * d := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [] => simp [divide, inversions]
    | [a] => simp [divide, inversions]
    | a :: b :: xs => simp only [List.length_cons, Nat.pow_zero] at size; omega
  | succ d ih =>
    let k := xs.length / 2
    let l := xs.take k
    let r := xs.drop k
    have left : l.length = k := by simp [l, Nat.min_eq_left (show k ≤ xs.length by unfold k; omega)]
    have right : r.length = xs.length - k := List.length_drop
    have sum : l.length + r.length = xs.length := by unfold k at *; omega
    rw [Nat.pow_succ] at size
    obtain ⟨pl, sl, cl, wl⟩ := ih l (by unfold k at *; omega)
    obtain ⟨pr, sr, cr, wr⟩ := ih r (by unfold k at *; omega)
    have merged := mergeCount_spec _ _ sl sr
    rw [pl.length_eq, left] at merged
    obtain ⟨eq, cnt, bound⟩ := merged
    let cmp := fun a b : α => decide (a ≤ b)
    have sorted := List.sorted_merge (le := cmp)
      (by simp [cmp]; exact fun a b c => le_trans)
      (by simp [cmp]; exact le_total) _ _ (by simpa [cmp] using sl) (by simpa [cmp] using sr)
    have split : l ++ r = xs := List.take_append_drop _ _
    simp only [divide]
    rw [eq, cnt, cl, cr, cross_perm pl pr]
    refine ⟨(List.merge_perm_append _).trans ((pl.append pr).trans (List.Perm.of_eq split)),
      by simpa [cmp] using sorted, ?_, ?_⟩
    · exact (split_count l r).symm.trans (congrArg inversions split)
    · rw [pr.length_eq] at bound
      change (divide d l).comparisons + (divide d r).comparisons +
        (mergeCount k (divide d l).sorted (divide d r).sorted).comparisons ≤ _
      have total : l.length * d + r.length * d = xs.length * d := by rw [← Nat.add_mul, sum]
      rw [Nat.mul_succ]
      omega

def sortAndCount (xs : List α) := divide (Nat.clog 2 xs.length) xs

/-- (5.7) Includes repeated keys and the empty list. The work bound counts comparisons. -/
theorem sortAndCount_spec (xs : List α) :
    let r := sortAndCount xs
    r.sorted.Perm xs ∧ r.sorted.Pairwise (· ≤ ·) ∧ r.count = inversions xs ∧
      r.comparisons ≤ xs.length * Nat.clog 2 xs.length :=
  divide_spec _ _ (Nat.le_pow_clog (by decide) _)

end Kleinberg.DivideConquer.Inversions
