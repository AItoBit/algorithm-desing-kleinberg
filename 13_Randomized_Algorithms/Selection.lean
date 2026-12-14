import Mathlib.Tactic

/-! Chapter 13, §13.5. Selection, uniform pivots and balanced recursion.
Ranks are zero based, in increasing order as in the actual pseudocode.
Using the order dual implements selection of the kth largest. -/

namespace Kleinberg.Randomized.Selection
open Finset
variable {α : Type} [LinearOrder α]

def low (s : Finset α) (p : α) := s.filter (· < p)
def high (s : Finset α) (p : α) := s.filter (p < ·)

private theorem split_count {s : Finset α} {p : α} (hp : p ∈ s) :
    (low s p).card + (high s p).card + 1 = s.card := by
  have eq : low s p ∪ high s p = s.erase p := by
    ext x
    simp only [low,high,mem_union,mem_filter,mem_erase]
    rw [← and_or_left,← ne_iff_lt_or_gt,and_comm]
  have d : Disjoint (low s p) (high s p) := by
    simp only [disjoint_left,low,high,mem_filter]
    exact fun _ h h' => lt_asymm h.2 h'.2
  rw [← card_union_of_disjoint d,eq,card_erase_add_one hp]

private theorem rank_right {s : Finset α} {p x : α} (hp : p ∈ s) (h : p < x) :
    (low s x).card = (low s p).card + 1 + (low (high s p) x).card := by
  have eq : low s x = insert p (low s p) ∪ low (high s p) x := by
    ext y
    simp only [low,high,mem_union,mem_filter,mem_insert]
    constructor
    · rintro ⟨hy,hyx⟩
      rcases lt_trichotomy y p with a | a | a
      · exact .inl (.inr ⟨hy,a⟩)
      · exact .inl (.inl a)
      · exact .inr ⟨⟨hy,a⟩,hyx⟩
    rintro ((rfl | ⟨hy,a⟩) | ⟨⟨hy,_⟩,hyx⟩)
    · exact ⟨hp,h⟩
    · exact ⟨hy,lt_trans a h⟩
    · exact ⟨hy,hyx⟩
  have d : Disjoint (insert p (low s p)) (low (high s p) x) := by
    simp only [disjoint_left,low,high,mem_insert,mem_filter]
    rintro y (rfl | ⟨_,a⟩) ⟨⟨_,b⟩,_⟩
    · exact lt_irrefl _ b
    · exact lt_asymm a b
  rw [eq,card_union_of_disjoint d,card_insert_of_notMem (by simp [low])]

/-- (13.17) A total, certified selector for any choice of pivot. -/
def select (pick : ∀ s : Finset α, s.Nonempty → ↥s) (s : Finset α) (k : ℕ)
    (hk : k < s.card) : {x // x ∈ s ∧ (low s x).card = k} := by
  let p := pick s (card_pos.mp (by omega))
  have hs := split_count p.property
  by_cases h : k = (low s p.val).card
  · exact ⟨p.val,p.property,h.symm⟩
  by_cases hl : k < (low s p.val).card
  · let r := select pick (low s p.val) k hl
    have hr := mem_filter.mp r.property.1
    have eq : low s r.val = low (low s p.val) r.val := by
      ext y
      simp only [low,mem_filter]
      exact ⟨fun ⟨a,b⟩ => ⟨⟨a,lt_trans b hr.2⟩,b⟩,fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩⟩
    exact ⟨r.val,hr.1,by rw [eq,r.property.2]⟩
  let r := select pick (high s p.val) (k - (low s p.val).card - 1) (by omega)
  have hr := mem_filter.mp r.property.1
  exact ⟨r.val,hr.1,by rw [rank_right p.property hr.2,r.property.2]; omega⟩
termination_by s.card
decreasing_by all_goals dsimp [p] at hs; omega

/-- Only one of the two parts can be followed by selection. -/
def larger (n i : ℕ) := max i (n - 1 - i)
def mass (n : ℕ) := ∑ i ∈ range n, larger n i

theorem mass_step (n : ℕ) : mass (n+2) = mass n + n + 2 * (n+1) := by
  unfold mass
  rw [sum_range_succ,sum_range_succ']
  have eq : ∑ i ∈ range n, larger (n+2) (i+1) = ∑ i ∈ range n, (larger n i + 1) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold larger
    omega
  rw [eq,sum_add_distrib]
  simp [larger]
  omega

/-- For a uniform pivot, the expected larger side has size at most 3n/4.
This avoids any rounding convention for quartiles. -/
theorem mass_bound (n : ℕ) : 4 * mass n ≤ 3 * n ^ 2 := by
  match n with
  | 0 => decide
  | 1 => decide
  | m+2 =>
    rw [mass_step]
    nlinarith [mass_bound m]

/-- (13.18) The uniform-pivot recurrence, with work charged by the input
size. The expected cost can depend on both rank and size. -/
theorem expected_select (c : ℚ) (hc : 0 ≤ c) (E : ℕ → ℕ → ℚ)
    (base : ∀ k, E 0 k ≤ 0)
    (step : ∀ n k, 0 < n → ∃ size rank : ℕ → ℕ,
      (∀ i < n, size i ≤ larger n i) ∧
      (n : ℚ) * E n k ≤ c * n ^ 2 + ∑ i ∈ range n, E (size i) (rank i))
    (n k : ℕ) : E n k ≤ 4 * c * n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using base k
    obtain ⟨size,rank,hs,he⟩ := step n k (by omega)
    have bound : ∑ i ∈ range n, E (size i) (rank i) ≤ 4 * c * mass n := by
      unfold mass
      rw [Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      have hi' := hs i h
      have small : size i < n := by unfold larger at hi'; omega
      exact (ih _ small _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi') (by positivity))
    have m : (4 : ℚ) * mass n ≤ 3 * (n : ℚ) ^ 2 := by exact_mod_cast mass_bound n
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < n by positivity)
    linarith [mul_le_mul_of_nonneg_left m hc]

/-- (13.19) First-step expectation for independent retries with success
probability p. Both successful and unsuccessful partitions are charged. -/
theorem expected_partition {cost p c : ℚ} {n : ℕ} (p_good : 1/2 ≤ p)
    (retry : cost ≤ c * n + (1 - p) * cost) (nn : 0 ≤ cost) :
    cost ≤ 2 * c * n := by
  nlinarith

/-- (13.20) Disjoint subproblems of a single type consume at most n items. -/
theorem type_count {ι : Type} (s : Finset ι) (size : ι → ℕ) (n j : ℕ) (hn : 0 < n)
    (disjoint : ∑ i ∈ s, size i ≤ n)
    (lower : ∀ i ∈ s, n * 3^(j+1) ≤ size i * 4^(j+1)) :
    s.card * 3^(j+1) ≤ 4^(j+1) := by
  have b := sum_le_sum lower
  rw [← sum_mul,← sum_mul,sum_const,smul_eq_mul] at b
  apply Nat.le_of_mul_le_mul_left _ hn
  calc n * (s.card * 3^(j+1))  = s.card * n * 3^(j+1) := by ring
       _ ≤ _ := b.trans (Nat.mul_le_mul_right _ disjoint)

/-- Balanced recursion tree for modified Quicksort. The local expected cost
is conditional on this subproblem, with the cost of retries included. -/
inductive Balanced (c : ℚ) : ℕ → ℚ → Prop where
  | base {n : ℕ} {cost : ℚ} : n ≤ 3 → cost ≤ 2*c*n → Balanced c n cost
  | branch {n a b : ℕ} {localCost x y : ℚ} :
      a+b+1 = n → 4*a ≤ 3*n → 4*b ≤ 3*n → localCost ≤ 2*c*n →
      Balanced c a x → Balanced c b y → Balanced c n (localCost+x+y)

private theorem depth_bound {c cost : ℚ} {n : ℕ} (hc : 0 ≤ c) (t : Balanced c n cost)
    (d : ℕ) (h : n * 3^d < 4^d) : cost ≤ 2*c*n*(d+1) := by
  induction t generalizing d with
  | @base n cost _ hcost => exact hcost.trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ 2*c*n) (Nat.cast_nonneg (α := ℚ) d)])
  | @branch n a b localCost x y sum a4 b4 loc _ _ l r =>
    cases d with
    | zero => simp at h; omega
    | succ d =>
      have smaller (m : ℕ) (hm : 4*m ≤ 3*n) : m*3^d < 4^d := by
        rw [pow_succ,pow_succ] at h
        nlinarith [Nat.mul_le_mul_right (3^d) hm]
      have left := l d (smaller a a4)
      have right := r d (smaller b b4)
      subst n
      push_cast at *
      linarith [mul_nonneg hc (Nat.cast_nonneg (α := ℚ) d)]

/-- (13.21) Every three balanced levels reduce the maximum size at least
twofold. This gives an explicit O(n log n) upper bound. -/
theorem expected_quicksort {c cost : ℚ} {n : ℕ} (hc : 0 ≤ c) (t : Balanced c n cost) :
    cost ≤ 2*c*n*((3 * (Nat.log 2 n + 1) : ℕ) + 1) := by
  apply depth_bound hc t
  let d := Nat.log 2 n + 1
  have small : n < 2 ^ d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  calc n * 3^(3*d) < 2^d * 3^(3*d) := by gcongr
       _ ≤ 4^(3*d) := by
         rw [pow_mul,pow_mul,← mul_pow]
         exact Nat.pow_le_pow_left (by decide) _

end Kleinberg.Randomized.Selection
