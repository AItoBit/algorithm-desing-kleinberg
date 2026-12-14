import Mathlib.Tactic

/-! # Chapter 11, §11.8. Scaling and value-indexed knapsack -/
namespace Kleinberg.Scaling
variable {I : Type}

def scaled (b v : ℚ) := ⌈v/b⌉₊
def rounded (b v : ℚ) := b * scaled b v

/-- (11.34) Round upward, losing at most one unit of granularity. -/
theorem pointwise {b v : ℚ} (hb : 0 < b) (hv : 0 ≤ v) :
    v ≤ rounded b v ∧ rounded b v ≤ v + b := by
  have lower := (div_le_iff₀ hb).mp (Nat.le_ceil (v/b))
  have upper := Nat.ceil_lt_add_one (div_nonneg hv hb.le)
  unfold rounded scaled
  constructor
  · linarith
  · have le := mul_lt_mul_of_pos_right upper hb
    rw [add_mul, div_mul_cancel₀ _ hb.ne'] at le
    linarith

def value (v : I → ℚ) (xs : List I) := (xs.map v).sum
def total (v : I → ℕ) (xs : List I) := (xs.map v).sum

theorem scaling (v : I → ℚ) (b : ℚ) (xs : List I) :
    value (rounded b ∘ v) xs = b * total (scaled b ∘ v) xs := by
  induction xs with
  | nil => simp [value,total]
  | cons i xs ih =>
    change rounded b (v i) + value (rounded b ∘ v) xs =
      b * ((scaled b (v i) + total (scaled b ∘ v) xs : ℕ) : ℚ)
    rw [ih, Nat.cast_add, mul_add]
    rfl

/-- (11.35) The ordering of all feasible values is preserved by rescaling. -/
theorem same_order (v : I → ℚ) {b : ℚ} (hb : 0 < b) (xs ys : List I) :
    value (rounded b ∘ v) xs ≤ value (rounded b ∘ v) ys ↔
    total (scaled b ∘ v) xs ≤ total (scaled b ∘ v) ys := by
  rw [scaling, scaling, mul_le_mul_iff_right₀ hb]
  exact_mod_cast Iff.rfl

theorem error (v : I → ℚ) (hv : ∀ i, 0 ≤ v i) {b : ℚ} (hb : 0 < b) (xs : List I) :
    value v xs ≤ value (rounded b ∘ v) xs ∧
    value (rounded b ∘ v) xs ≤ value v xs + xs.length * b := by
  induction xs with
  | nil => simp [value]
  | cons i xs ih =>
    have h := pointwise hb (hv i)
    simp only [value,List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons,
      Nat.cast_add,Nat.cast_one] at *
    constructor <;> linarith

/-- (11.37) With b = peak/(2nk), k = 1/ε, every scaled entry is at
most 2nk. This retains the factor two in the definition of b. -/
theorem scaled_bound (n k : ℕ) {peak b u : ℚ} (hb : 0 < b)
    (step : peak = 2 * n * k * b) (le : u ≤ peak) : scaled b u ≤ 2*n*k := by
  unfold scaled
  rw [Nat.ceil_le, div_le_iff₀ hb]
  push_cast
  exact le.trans_eq step

/-- (11.36), (11.38) Compare a feasible optimum of the scaled instance
with every feasible solution. The most valuable individual item must fit. -/
theorem approximation (w : I → ℕ) (v : I → ℚ) (W : ℕ) (xs out : List I)
    (hv : ∀ i, 0 ≤ v i) (peak : I) (mem : peak ∈ xs) (fits : w peak ≤ W)
    {b ε : ℚ} (hb : 0 < b) (eps : 0 < ε) (small : ε ≤ 1)
    (step : 2 * xs.length * b = ε * v peak)
    (feasible : out.Sublist xs ∧ total w out ≤ W)
    (best : ∀ ys, ys.Sublist xs → total w ys ≤ W →
      total (scaled b ∘ v) ys ≤ total (scaled b ∘ v) out) :
    total w out ≤ W ∧ ∀ ys, ys.Sublist xs → total w ys ≤ W →
      value v ys ≤ (1+ε) * value v out := by
  have len : (out.length : ℚ) ≤ xs.length := by exact_mod_cast feasible.1.length_le
  have gap (ys) (sub : ys.Sublist xs) (ok : total w ys ≤ W) :
      value v ys ≤ value v out + xs.length * b := by
    have le := (same_order v hb ys out).mpr (best ys sub ok)
    linarith [(error v hv hb ys).1, (error v hv hb out).2, mul_le_mul_of_nonneg_right len hb.le]
  have peakValue := gap [peak] (List.singleton_sublist.mpr mem) (by simpa [total] using fits)
  simp [value] at peakValue
  have peakBound : v peak ≤ 2 * value v out := by
    unfold value
    linarith [mul_le_mul_of_nonneg_right small (hv peak)]
  exact ⟨feasible.2, fun ys sub ok => by
    linarith [gap ys sub ok, mul_le_mul_of_nonneg_left peakBound eps.le]⟩

variable (w v : I → ℕ) (P : ℕ)

/-- (11.39) Value-indexed recurrence with P as an infeasible sentinel.
A budget below P is queried. This handles impossible targets uniformly. -/
def minimum : List I → ℕ → ℕ
  | [], r => if r = 0 then 0 else P
  | i :: xs, r => min (minimum xs r) (w i + minimum xs (r - v i))

/-- The minimum weight is at most W iff an actual subsequence achieves
the target without exceeding W. -/
theorem minimum_iff (xs : List I) (r W : ℕ) (h : W < P) :
    minimum w v P xs r ≤ W ↔
      ∃ ys, ys.Sublist xs ∧ total w ys ≤ W ∧ r ≤ total v ys := by
  induction xs generalizing r W with
  | nil =>
    by_cases z : r = 0 <;> simp [minimum,total,z,Nat.not_le.mpr h]
  | cons i xs ih =>
    rw [minimum, min_le_iff]
    constructor
    · rintro (skip|take)
      · obtain ⟨ys,s,c,b⟩ := (ih r W h).mp skip
        exact ⟨ys,s.cons _,c,b⟩
      · obtain ⟨ys,s,c,b⟩ := (ih (r-v i) (W-w i) (by omega)).mp (by omega)
        exact ⟨i::ys,s.cons₂ _,show w i + total w ys ≤ W by omega,
          show r ≤ v i + total v ys by omega⟩
    · rintro ⟨ys,s,c,b⟩
      rcases List.sublist_cons_iff.mp s with sub | ⟨zs,rfl,sub⟩
      · exact Or.inl ((ih r W h).mpr ⟨ys,sub,c,b⟩)
      · change w i + total w zs ≤ W at c
        change r ≤ v i + total v zs at b
        have := (ih (r - v i) (W - w i) (by omega)).mpr ⟨zs,sub,by omega,by omega⟩
        omega

def row (R : ℕ) : List I → Array ℕ
  | [] => (Array.range (R+1)).map fun r => if r = 0 then 0 else P
  | i :: xs =>
    let prev := row R xs
    (Array.range (R+1)).map fun r => min (prev[r]?.getD P) (w i + prev[r - v i]?.getD P)

/-- (11.40) All R+1 entries of each row are correct. -/
theorem row_spec (R : ℕ) (xs : List I) (r : ℕ) (hr : r ≤ R) :
    (row w v P R xs)[r]?.getD P = minimum w v P xs r := by
  induction xs generalizing r with
  | nil => simp [row, minimum, Nat.lt_succ_of_le hr]
  | cons i xs ih =>
    simp only [row,Array.getElem?_map,Array.getElem?_range,if_pos (Nat.lt_succ_of_le hr),
      Option.map_some,Option.getD_some,minimum,ih r hr,ih (r - v i) (by omega)]

theorem dimension (n k R : ℕ) (h : R ≤ n * (2*n*k)) :
    n * (R+1) ≤ 2*n^3*k + n := by
  calc
    _ ≤ n * (n * (2*n*k)+1) := Nat.mul_le_mul_left n (by omega)
    _ = _ := by ring

end Kleinberg.Scaling

namespace Kleinberg.ShortestFirst
/-- (11.41) Three consecutive disjoint intervals meeting one selected interval
force the middle one to be strictly shorter. Hence at most two currently
available disjoint intervals can be removed by a shortest choice. -/
theorem conflict_bound (s f : ℚ) (xs : List (ℚ × ℚ))
    (ordered : xs.Pairwise (fun i j => i.2 ≤ j.1))
    (overlap : ∀ i ∈ xs, s < i.2 ∧ i.1 < f)
    (shortest : ∀ i ∈ xs, f-s ≤ i.2-i.1) : xs.length ≤ 2 := by
  match xs with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: rest =>
    have ab := (List.pairwise_cons.mp ordered).1 b List.mem_cons_self
    have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).1 c List.mem_cons_self
    have l := (overlap a (by simp)).1
    have r := (overlap c (by simp)).2
    linarith [shortest b (by simp)]

end Kleinberg.ShortestFirst
