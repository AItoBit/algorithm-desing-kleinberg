import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic

open Filter Asymptotics Topology
open scoped Real

/-!
# Kleinberg & Tardos, Chapter 2, §§2.1–2.2

Inputs are natural sizes. Running times take real values. The Big O and
Theta relations below are Mathlib's at the filter `atTop`. For nonnegative
times this gives precisely the textbook definition. Logarithms in the
exercises have base two.
-/

namespace Kleinberg.Growth

noncomputable section

abbrev Time := ℕ → ℝ
variable {f g h : Time}

def PolynomialTime (f : Time) : Prop :=
  ∃ d : ℕ, f =O[atTop] fun n : ℕ => (n : ℝ) ^ d

def Omega (f g : Time) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * g n ≤ f n

theorem upper_iff (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    f =O[atTop] g ↔ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, f n ≤ c * g n := by
  simp only [isBigO_iff', eventually_atTop, Real.norm_eq_abs, abs_of_nonneg (hf _),
    abs_of_nonneg (hg _)]

/-- Solved exercise 2, including the converse. -/
theorem upper_iff_lower (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    f =O[atTop] g ↔ Omega g f := by
  rw [upper_iff hf hg]
  constructor
  · rintro ⟨c, hc, N, hN⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, N, fun n hn => (inv_mul_le_iff₀ hc).mpr (hN n hn)⟩
  · rintro ⟨c, hc, N, hN⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, N, fun n hn => (le_inv_mul_iff₀ hc).mpr (hN n hn)⟩

/-- (2.1) A strictly positive limit makes each ratio eventually well-defined. -/
theorem theta_of_ratio {c : ℝ} (hc : 0 < c) (hlim : Tendsto (f / g) atTop (𝓝 c)) :
    f =Θ[atTop] g := by
  have nz := hlim.eventually_ne hc.ne'
  constructor
  · refine isBigO_of_div_tendsto_nhds ?_ c hlim
    filter_upwards [nz] with n hn he
    simp [he] at hn
  · have inv : Tendsto (g / f) atTop (𝓝 c⁻¹) := by
      simpa only [Pi.div_apply, inv_div, Pi.div_def] using hlim.inv₀ hc.ne'
    refine isBigO_of_div_tendsto_nhds ?_ _ inv
    filter_upwards [nz] with n hn he
    simp [he] at hn

/-- (2.2a) -/
theorem upper_trans (a : f =O[atTop] g) (b : g =O[atTop] h) :
    f =O[atTop] h := a.trans b

/-- (2.2b) -/
theorem lower_trans (a : Omega f g) (b : Omega g h) : Omega f h := by
  obtain ⟨c, hc, m, hm⟩ := a
  obtain ⟨d, hd, n, hn⟩ := b
  refine ⟨c*d, mul_pos hc hd, max m n, ?_⟩
  intro k hk
  obtain ⟨a, b⟩ := max_le_iff.mp hk
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hn k b) hc.le).trans (hm k a)

/-- (2.3) -/
theorem tight_trans (a : f =Θ[atTop] g) (b : g =Θ[atTop] h) :
    f =Θ[atTop] h := a.trans b

/-- (2.4) -/
theorem upper_add (a : f =O[atTop] h) (b : g =O[atTop] h) :
    (f + g) =O[atTop] h := a.add b

/-- (2.5) The number of terms is independent of the input. -/
theorem upper_sum {ι : Type*} (s : Finset ι) (terms : ι → Time)
    (bounds : ∀ i ∈ s, terms i =O[atTop] h) :
    (fun n => ∑ i ∈ s, terms i n) =O[atTop] h := IsBigO.sum bounds

/-- (2.6) -/
theorem slower_part (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (bound : g =O[atTop] f) : (f + g) =Θ[atTop] f := by
  refine ⟨(isBigO_refl f atTop).add bound, isBigO_of_le _ ?_⟩
  intro n
  simp [Real.norm_eq_abs, abs_of_nonneg (hf n), abs_of_nonneg (add_nonneg (hf n) (hg n)), hg]

/-- (2.7) Includes the lower bound. Lower coefficients may be negative. -/
theorem polynomial_theta (P : Polynomial ℝ) (hp : 0 < P.leadingCoeff) :
    (fun n : ℕ => P.eval (n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ P.natDegree := by
  have ne : P ≠ 0 := by intro e; simp [e] at hp
  have degree : P.degree = (Polynomial.X ^ P.natDegree : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree ne]
  have h := (P.div_tendsto_leadingCoeff_div_of_degree_eq _ degree).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply theta_of_ratio hp
  simpa [Function.comp_def, Pi.div_def] using h

/-- (2.8) In fact the logarithm is little o of every positive real power. -/
theorem log_power {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    (fun n : ℕ => Real.logb b n) =o[atTop] fun n => (n : ℝ) ^ x := by
  have h := ((isLittleO_log_rpow_atTop hx).const_mul_left (Real.log b)⁻¹).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have _ := Real.log_pos hb
  simpa [Function.comp_def, Real.logb, div_eq_mul_inv, mul_comm] using h

theorem change_base {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (fun n : ℕ => Real.logb a n) =Θ[atTop] fun n => Real.logb b n := by
  have h := (isTheta_refl (fun n : ℕ => Real.logb b n) atTop)
  have he : (fun n : ℕ => Real.logb a n) =
      fun n : ℕ => (Real.log b / Real.log a) * Real.logb b n := by
    ext n
    unfold Real.logb
    have := (Real.log_pos hb).ne'
    field_simp
  rw [he]
  exact ⟨h.1.const_mul_left _, h.2.const_mul_right (div_ne_zero (Real.log_pos hb).ne'
    (Real.log_pos ha).ne')⟩

/-- (2.9) Works for every real exponent, in particular d > 0. -/
theorem power_exp {r : ℝ} (hr : 1 < r) (d : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ d) =o[atTop] fun n => r ^ n := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop d (Real.log_pos hr)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, mul_comm (Real.log r), Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < r)] using h

theorem different_exponentials {r s : ℝ} (hs : 1 < s) (h : s < r) :
    ¬ ((fun n : ℕ => r ^ n) =O[atTop] fun n => s ^ n) :=
  (isLittleO_pow_pow_of_lt_left (by linarith : 0 ≤ s) h).not_isBigO
    (Eventually.frequently (Eventually.of_forall fun _ => pow_ne_zero _ (by linarith)))

def lg (n : ℕ) := Real.logb 2 n

theorem n_log_n_poly : PolynomialTime (fun n : ℕ => (n : ℝ) * lg n) := by
  have h : lg =O[atTop] fun n : ℕ => (n : ℝ) := by
    simpa [lg] using (log_power (b := 2) (x := 1) (by norm_num) (by norm_num)).isBigO
  refine ⟨2, ?_⟩
  simpa [sq] using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul h

end
end Kleinberg.Growth



open Filter Asymptotics Topology

namespace Kleinberg.Growth

noncomputable section

/-! ### §2.1. Search versus a polynomial upper bound -/

theorem possible_perfect_matchings (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  simp [Fintype.card_perm]

theorem doubled_bound (c : ℝ) (d n : ℕ) :
    c * (2 * (n : ℝ)) ^ d = 2 ^ d * (c * (n : ℝ) ^ d) := by
  rw [mul_pow]
  ring

theorem exp_not_polynomial {r : ℝ} (hr : 1 < r) :
    ¬ PolynomialTime (fun n => r ^ n) := by
  rintro ⟨d, bound⟩
  apply (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d hr).not_isBigO _ bound
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact pow_ne_zero _ (by positivity)

/-! ### Solved exercise 1. The intermediate growth rate -/

def middle (n : ℕ) := (2 : ℝ) ^ Real.sqrt (lg n)

theorem log_le_middle : lg =O[atTop] middle := by
  have t : Tendsto lg atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
    (Real.log 2)⁻¹
  apply IsBigO.of_bound'
  filter_upwards [t.eventually (eventually_gt_atTop 1),
    t.eventually (h.bound (by norm_num : (0 : ℝ) < 1))] with n hn bound
  have pos : 0 < lg n := by linarith
  have cmp : Real.logb 2 (lg n) ≤ Real.sqrt (lg n) := by
    rw [Real.sqrt_eq_rpow, Real.logb, div_eq_inv_mul]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ lg n ^ ((1 : ℝ) / 2))] at bound
    exact (le_abs_self _).trans bound
  simp only [Real.norm_eq_abs, middle, abs_of_pos pos, abs_of_pos (by positivity :
    0 < (2 : ℝ) ^ Real.sqrt (lg n))]
  exact (Real.logb_le_iff_le_rpow (by norm_num) pos).mp cmp

theorem middle_le_cuberoot :
    middle =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1:ℝ)/3) := by
  have t : Tendsto lg atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound'
  filter_upwards [t.eventually (eventually_ge_atTop 9), eventually_gt_atTop 0] with n hn npos
  have h : Real.sqrt (lg n) ≤ (1/3 : ℝ) * lg n := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith
  simp only [middle, Real.norm_eq_abs, abs_of_pos (by positivity :
      0 < (2 : ℝ) ^ Real.sqrt (lg n)), abs_of_pos (by positivity :
      0 < (n : ℝ) ^ ((1:ℝ)/3))]
  apply (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  exact h

theorem solved_order :
    lg =O[atTop] middle ∧
    middle =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1:ℝ)/3)) ∧
    (fun n : ℕ => (n : ℝ) ^ ((1:ℝ)/3)) =O[atTop] (fun n => (10 : ℝ) ^ n) ∧
    (fun n : ℕ => (10 : ℝ) ^ n) =O[atTop] (fun n => (n : ℝ) ^ n) := by
  refine ⟨log_le_middle, middle_le_cuberoot, (power_exp (by norm_num) _).isBigO, ?_⟩
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop 10] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 10) n),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) n)]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) _

/-! ### Exercise 5. Counterexamples use positive inputs to logarithms. -/

theorem log_counterexample :
    (fun _ : ℕ => (2 : ℝ)) =O[atTop] (fun _ => (1 : ℝ)) ∧
    ¬ ((fun _ : ℕ => Real.logb 2 2) =O[atTop] fun _ => Real.logb 2 1) := by
  constructor
  · exact isBigO_of_le' (c := 2) _ (by intro n; norm_num)
  · intro h
    obtain ⟨c, hc⟩ := isBigO_iff.mp h
    obtain ⟨n, hn⟩ := hc.exists
    norm_num at hn

theorem exp_counterexample :
    (fun n : ℕ => 2 * (n : ℝ)) =O[atTop] (fun n => (n : ℝ)) ∧
    ¬ ((fun n : ℕ => (2 : ℝ) ^ (2*n)) =O[atTop] fun n => (2 : ℝ) ^ n) := by
  refine ⟨(isBigO_refl _ _).const_mul_left 2, ?_⟩
  simp only [pow_mul]
  exact different_exponentials (by norm_num) (by norm_num)

theorem square_preserves {f g : Time} (h : f =O[atTop] g) :
    (fun n => f n ^ 2) =O[atTop] fun n => g n ^ 2 := h.pow 2

end
end Kleinberg.Growth



open Filter Asymptotics
open scoped Real

namespace Kleinberg.Growth

noncomputable section

/-! ### Exercises 3 and 4 (pp. 67–68)

Each theorem gives the Big O relation for every consecutive pair in the
specified order. As in the chapter, unmarked logarithms are binary.
-/

private theorem bounded_by_next {a b : Time}
    (h : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ b n) : a =O[atTop] b := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [h] with n hn
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg hn.1,
    abs_of_nonneg (hn.1.trans hn.2)] using hn.2

private theorem log_lower_bound (k : ℕ) {n : ℕ} (h : 2^k ≤ n) : (k : ℝ) ≤ lg n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) h
  rw [lg, Real.le_logb_iff_rpow_le (by norm_num) hn, Real.rpow_natCast]
  exact_mod_cast h

/-- Exercise 3, in ascending order f₂, f₃, f₆, f₁, f₄, f₅. -/
theorem exercise_three :
    let f₁ : Time := fun n => (n : ℝ) ^ (5/2 : ℝ)
    let f₂ : Time := fun n => √(2 * (n : ℝ))
    let f₃ : Time := fun n => n + 10
    let f₄ : Time := fun n => 10 ^ n
    let f₅ : Time := fun n => 100 ^ n
    let f₆ : Time := fun n => (n : ℝ)^2 * lg n
    (f₂ =O[atTop] f₃) ∧ (f₃ =O[atTop] f₆) ∧ (f₆ =O[atTop] f₁) ∧
    (f₁ =O[atTop] f₄) ∧ (f₄ =O[atTop] f₅) := by
  dsimp only
  refine ⟨bounded_by_next ?_, bounded_by_next ?_, ?_,
    (power_exp (r := 10) (by norm_num) _).isBigO,
    (isLittleO_pow_pow_of_lt_left (by norm_num : (0 : ℝ) ≤ 10)
      (by norm_num : (10 : ℝ) < 100)).isBigO⟩
  · filter_upwards with n
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩⟩
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have big : 10 ≤ (n : ℝ) := by exact_mod_cast hn
    have hl : 1 ≤ lg n := by simpa using log_lower_bound 1 (n := n) (by omega)
    exact ⟨by positivity, (show (n : ℝ) + 10 ≤ (n : ℝ)^2 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) hl)⟩
  · have h := (isBigO_refl (fun n : ℕ => (n : ℝ)^2) atTop).mul
      (log_power (b := 2) (x := 1/2) (by norm_num) (by norm_num)).isBigO
    have eq (n : ℕ) : (n : ℝ) ^ (5/2 : ℝ) = (n : ℝ)^2 * (n : ℝ)^(1/2 : ℝ) := by
      rw [show (5/2 : ℝ) = ((2 : ℕ) : ℝ) + 1/2 by norm_num,
        Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
        Real.rpow_natCast]
    simpa only [lg, eq] using h

private theorem log_squared_le : ∀ᶠ n in atTop, (lg n)^2 ≤ (n : ℝ) := by
  have h := (log_power (b := 2) (x := 1/2) (by norm_num) (by norm_num)).bound one_pos
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  simpa only [sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using
    pow_le_pow_left₀ (abs_nonneg _) hn 2

/-- Exercise 4, in ascending order g₁, g₃, g₄, g₅, g₂, g₇, g₆. -/
theorem exercise_four :
    let g₁ : Time := fun n => (2 : ℝ) ^ √(lg n)
    let g₂ : Time := fun n => 2 ^ n
    let g₃ : Time := fun n => n * (lg n)^3
    let g₄ : Time := fun n => (n : ℝ) ^ (4/3 : ℝ)
    let g₅ : Time := fun n => (n : ℝ) ^ lg n
    let g₆ : Time := fun n => 2 ^ (2^n : ℕ)
    let g₇ : Time := fun n => 2 ^ (n^2 : ℕ)
    (g₁ =O[atTop] g₃) ∧ (g₃ =O[atTop] g₄) ∧ (g₄ =O[atTop] g₅) ∧
    (g₅ =O[atTop] g₂) ∧ (g₂ =O[atTop] g₇) ∧ (g₇ =O[atTop] g₆) := by
  dsimp only
  refine ⟨bounded_by_next ?_, ?_, bounded_by_next ?_,
    bounded_by_next ?_, bounded_by_next ?_, bounded_by_next ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 1 ≤ lg n := by simpa using log_lower_bound 1 (n := n) hn
    have hr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (2 : ℝ) ^ lg n :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
      _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hr
      _ ≤ _ := le_mul_of_one_le_right hr.le (one_le_pow₀ hl)
  · have h := (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul
      ((log_power (b := 2) (x := 1/9) (by norm_num) (by norm_num)).isBigO.pow 3)
    have eq (n : ℕ) : (n : ℝ) ^ (4/3 : ℝ) =
        (n : ℝ) * ((n : ℝ)^(1/9 : ℝ))^3 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
        show (4/3 : ℝ) = 1 + (1/9 : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
        Real.rpow_one]
    simpa only [lg, eq] using h
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hl : 2 ≤ lg n := by simpa using log_lower_bound 2 (n := n) hn
    exact ⟨by positivity, Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)⟩
  · filter_upwards [log_squared_le, eventually_gt_atTop 0] with n hl hn
    have hr : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    calc
      _ = ((2 : ℝ) ^ lg n) ^ lg n := by
        rw [show (2 : ℝ) ^ lg n = n from Real.rpow_logb (by norm_num) (by norm_num) hr]
      _ = (2 : ℝ) ^ ((lg n)^2) := by rw [← Real.rpow_mul (by norm_num), sq]
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hl
      _ = _ := Real.rpow_natCast _ _
  · filter_upwards with n
    exact ⟨by positivity, pow_le_pow_right₀ (by norm_num) (by nlinarith)⟩
  · have h := (power_exp (r := 2) (by norm_num) 2).bound one_pos
    filter_upwards [h] with n hn
    have hn' : (n : ℝ)^2 ≤ (2 : ℝ)^n := by
      simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (n : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n), one_mul] using hn
    exact ⟨by positivity, pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hn')⟩

end
end Kleinberg.Growth


