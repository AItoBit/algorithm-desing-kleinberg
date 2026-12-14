import Selection

/-! Chapter 13 §13.5. Exact rounding for Modified Quicksort.
The literal quarter tests require both sides to have at least ⌈n/4⌉
elements. For five inputs only the median passes. A universal retry bound
of five (rather than two) suffices for the stated asymptotic result. -/

namespace Kleinberg.Randomized.Selection
open Finset

/-- Zero-based ranks accepted by the printed predicate. -/
def central (n : ℕ) := Ico ((n+3)/4) (n - (n+3)/4)

theorem central_spec {n i : ℕ} : i ∈ central n ↔
    i < n ∧ n ≤ 4*i ∧ n ≤ 4*(n-1-i) := by
  rw [central,mem_Ico]
  omega

theorem central_count (n : ℕ) (h : 3 < n) : n ≤ 5 * (central n).card := by
  rw [central,Nat.card_Ico]
  omega

def attempts (n : ℕ) : ℚ := n / ((central n).card : ℚ)

theorem five : central 5 = {2} ∧ attempts 5 = 5 := by
  have eq : central 5 = {2} := by
    ext i
    rw [central_spec,mem_singleton]
    omega
  exact ⟨eq,by norm_num [attempts,eq]⟩

private theorem central_pos {n : ℕ} (h : 3 < n) : 0 < (central n).card := by
  have := central_count n h
  omega

theorem attempts_bound {n : ℕ} (h : 3 < n) : attempts n ≤ 5 := by
  have := central_pos h
  rw [attempts,div_le_iff₀ (by positivity)]
  exact_mod_cast central_count n h

/-- Expected cost when each partition costs c n and small inputs cost c n.
Independently retrying each failed draw gives n/g attempts for g good ranks.
Each successful rank has probability 1/g conditional on success. -/
def expected (c : ℚ) (n : ℕ) : ℚ :=
  if n ≤ 3 then c*n
  else c*n*attempts n +
    (∑ i ∈ (central n).attach,
      (expected c i.val + expected c (n - 1 - i.val))) / (central n).card
termination_by n
decreasing_by all_goals have := central_spec.mp i.property; omega

/-- First-step equation with all n equally likely draws. Bad pivots
return to the same subproblem. No rounded success probability is used. -/
theorem first_draw (c : ℚ) (n : ℕ) (h : 3 < n) :
    n * expected c n = c * n ^ 2 +
      ((n : ℚ) - (central n).card) * expected c n +
      ∑ i ∈ (central n).attach, (expected c i.val + expected c (n-1-i.val)) := by
  have pos := central_pos h
  have nz : ((central n).card : ℚ) ≠ 0 := by positivity
  have he := expected.eq_1 c n
  rw [if_neg h.not_ge,attempts] at he
  field_simp at he
  linarith

/-- The expected cost is at most that of some balanced tree charged at
five attempts per internal vertex. This replaces each conditional average
by one of its largest summands. -/
theorem dominated (c : ℚ) (hc : 0 ≤ c) (n : ℕ) :
    ∃ B, Balanced (5/2*c) n B ∧ expected c n ≤ B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [expected]
    split
    · rename_i h
      exact ⟨c*n,.base h (by nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℚ) n)]),le_rfl⟩
    rename_i h
    have big : 3 < n := by omega
    have pos := central_pos big
    let F (i : ↥(central n)) := expected c i.val + expected c (n-1-i.val)
    obtain ⟨p,_,maximal⟩ := exists_max_image (central n).attach F
      (attach_nonempty_iff.mpr (card_pos.mp pos))
    have sumBound := sum_le_card_nsmul _ _ _ maximal
    rw [card_attach,nsmul_eq_mul] at sumBound
    have avg := (div_le_iff₀' (by positivity : 0 < ((central n).card : ℚ))).mpr sumBound
    obtain ⟨inside,left,right⟩ := central_spec.mp p.property
    obtain ⟨x,hx,bx⟩ := ih p.val inside
    obtain ⟨y,hy,by'⟩ := ih (n-1-p.val) (by omega)
    refine ⟨5*c*n+x+y,.branch (by omega) (by omega) (by omega) (by linarith) hx hy,?_⟩
    have localBound := mul_le_mul_of_nonneg_left (attempts_bound big)
      (by positivity : 0 ≤ c*n)
    unfold F at avg
    linarith

theorem uniform_quicksort (c : ℚ) (hc : 0 ≤ c) (n : ℕ) :
    expected c n ≤ 5*c*n*((3 * (Nat.log 2 n + 1) : ℕ) + 1) := by
  obtain ⟨B,h,b⟩ := dominated c hc n
  apply b.trans
  have t := expected_quicksort (by positivity : 0 ≤ 5/2*c) h
  rwa [show (2 : ℚ) * (5 / 2 * c) = 5*c by ring] at t

end Kleinberg.Randomized.Selection
