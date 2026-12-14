import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chapter 2. Exercises 1 and 2

Use base two for the exact logarithmic costs. For the one-hour calculation,
the boundary inequalities for real logarithms use rational Taylor bounds.
-/

namespace Kleinberg.Budgets

open Real

/-! ## Exercise 1. Exact changes under doubling and adding one -/

theorem quadratic_change (n : ℕ) :
    (2 * n)^2 = 4 * n^2 ∧ (n + 1)^2 = n^2 + 2*n + 1 := by
  constructor <;> ring

theorem cubic_change (n : ℕ) :
    (2 * n)^3 = 8 * n^3 ∧ (n + 1)^3 = n^3 + 3*n^2 + 3*n + 1 := by
  constructor <;> ring

theorem scaled_quadratic_change (n : ℕ) :
    100 * (2 * n)^2 = 4 * (100 * n^2) ∧
    100 * (n + 1)^2 = 100 * n^2 + 200*n + 100 := by
  constructor <;> ring

noncomputable def logCost (n : ℕ) : ℝ := n * logb 2 n

theorem log_change {n : ℕ} (hn : 0 < n) :
    logCost (2 * n) = 2 * logCost n + 2 * n ∧
    logCost (n + 1) = logCost n + logb 2 (n + 1) +
      n * logb 2 (((n : ℝ) + 1) / n) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have two : logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simp only [logCost, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.logb_mul (by norm_num) pn.ne', two, Real.logb_div (by linarith) pn.ne']
  constructor <;> ring

theorem exponential_change (n : ℕ) :
    (2 : ℕ)^(2 * n) = (2^n) * 2^n ∧ (2 : ℕ)^(n + 1) = 2 * 2^n := by
  rw [two_mul, pow_add, pow_succ, Nat.mul_comm _ 2]
  exact ⟨rfl, rfl⟩

/-! ## Exercise 2. Largest inputs at 10¹⁰ operations per second for an hour -/

def budget : ℕ := 3600 * 10^10

/-- Checking adjacent inputs suffices for any nondecreasing running time. -/
private theorem threshold {α : Type} [LinearOrder α] {cost : ℕ → α} {limit : α}
    {k : ℕ} (mono : Monotone cost) (fits : cost k ≤ limit)
    (fails : limit < cost (k + 1)) (n : ℕ) : cost n ≤ limit ↔ n ≤ k := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun lt => (lt_of_lt_of_le fails (mono lt)).not_ge h
  · exact fun h => (mono h).trans fits

theorem quadratic_threshold (n : ℕ) : n^2 ≤ budget ↔ n ≤ 6000000 :=
  threshold (cost := fun t => t^2) (fun _ _ h => Nat.pow_le_pow_left h _)
    (by decide) (by decide) n

theorem cubic_threshold (n : ℕ) : n^3 ≤ budget ↔ n ≤ 33019 :=
  threshold (cost := fun t => t^3) (fun _ _ h => Nat.pow_le_pow_left h _)
    (by decide) (by decide) n

theorem scaled_quadratic_threshold (n : ℕ) : 100 * n^2 ≤ budget ↔ n ≤ 600000 :=
  threshold (cost := fun t => 100 * t^2)
    (fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    (by decide) (by decide) n

theorem exponential_threshold (n : ℕ) : 2^n ≤ budget ↔ n ≤ 45 :=
  threshold (cost := fun t => 2^t) (fun _ _ h => Nat.pow_le_pow_right (by decide) h)
    (by decide) (by decide) n

theorem double_exponential_threshold (n : ℕ) : 2^(2^n) ≤ budget ↔ n ≤ 5 := by
  rw [exponential_threshold]
  exact threshold (cost := fun t => 2^t) (fun _ _ h => Nat.pow_le_pow_right (by decide) h)
    (by decide) (by decide) n

private theorem logCost_mono : Monotone logCost := by
  intro m n h
  have le : (m : ℝ) ≤ n := by exact_mod_cast h
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n; exact le_rfl
    have one : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    simpa [logCost] using mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) one)
  have one : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  exact mul_le_mul le (Real.logb_le_logb_of_le (by norm_num) (by linarith) le)
    (Real.logb_nonneg (by norm_num) one) (Nat.cast_nonneg _)

set_option maxHeartbeats 3000000 in
/-- The series for log(1 − x) at x = 1/2 controls the denominator. -/
private theorem log_two_bounds :
    0.69314718055990 < log 2 ∧ log 2 < 0.69314718055999 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/2 : ℝ)| < 1 by norm_num) 46
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv] at h
  simp_rw [Finset.sum_range_succ] at h
  norm_num at h
  constructor <;> linarith [abs_le.mp h]

set_option maxHeartbeats 3000000 in
private theorem reduced_log_bounds :
    -0.193232821584 < log 906316482853 - 40 * log 2 ∧
    log 906316482853 - 40 * log 2 < -0.193232821583 := by
  have h := abs_log_sub_add_sum_range_le
    (show |(1 - 906316482853 / 2^40 : ℝ)| < 1 by norm_num) 18
  rw [sub_sub_cancel, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  simp_rw [Finset.sum_range_succ] at h
  norm_num at h
  constructor <;> linarith [abs_le.mp h]


/-- Scale by 2⁴⁰ to bring the argument close to one. The lower bound at
the accepted input also bounds the logarithm at the next input. -/
theorem logarithmic_threshold (n : ℕ) :
    logCost n ≤ (budget : ℝ) ↔ n ≤ 906316482853 := by
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have two := log_two_bounds
  have reduced := reduced_log_bounds
  refine threshold logCost_mono ?_ ?_ n
  · norm_num [logCost, budget, Real.logb, ← mul_div_assoc]
    apply (div_le_iff₀ pos).mpr
    linarith
  · norm_num [logCost, budget, Real.logb, ← mul_div_assoc]
    apply (lt_div_iff₀ pos).mpr
    have next : log 906316482853 ≤ log 906316482854 :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith

end Kleinberg.Budgets
