import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic

/-! # Chapter 13. Contention, expectations and independent trials

The probability statements use genuine probability measures. Process and
coupon estimates take the one-trial law, or its independent repetition law,
as a hypothesis. No independence across different processes is required. -/

namespace Kleinberg.Randomized

noncomputable section
open MeasureTheory Filter Asymptotics Topology
open scoped Real

def q (n : ℕ) : ℝ := 1 - 1 / n

lemma qpos {n : ℕ} (hn : 2 ≤ n) : 0 < q n := by
  have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  unfold q
  exact sub_pos.mpr (div_lt_self zero_lt_one h)

lemma qnext (n : ℕ) : q (n+1) = (n:ℝ) / (n+1) := by
  unfold q
  push_cast
  field_simp
  ring

/-- (13.1a) Bernoulli's inequality on the ratio of successive bases. -/
theorem increasing (n : ℕ) (hn : 2 ≤ n) : q n ^ n ≤ q (n+1) ^ (n+1) := by
  have h := qpos hn
  have k := qpos (show 2 ≤ n+1 by omega)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have ratio : (q (n+1))⁻¹ ≤ 1 + n * (q (n+1) / q n - 1) := by
    rw [qnext]
    have eq : q n = ((n:ℝ)-1) / n := by unfold q; field_simp
    rw [eq]
    have hp : (0:ℝ) < n-1 := by linarith
    field_simp
    linarith
  have bern := one_add_mul_sub_le_pow (a := q (n+1) / q n) (by linarith [div_pos k h]) n
  have e := ratio.trans bern
  rw [div_pow, le_div_iff₀ (by positivity), inv_mul_le_iff₀ k] at e
  rw [pow_succ, mul_comm]
  exact e

/-- (13.1b) Reverse the ratio. -/
theorem decreasing (n : ℕ) (hn : 2 ≤ n) : q (n+1) ^ n ≤ q n ^ (n-1) := by
  have h := qpos hn
  have k := qpos (show 2 ≤ n+1 by omega)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have ratio : q n = 1 + n * (q n / q (n+1) - 1) := by
    rw [qnext]; unfold q; field_simp; ring
  have bern := one_add_mul_sub_le_pow (a := q n / q (n+1)) (by linarith [div_pos h k]) n
  rw [← ratio, div_pow, le_div_iff₀ (by positivity)] at bern
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact bern

theorem initial : q 2 ^ 2 = 1/4 ∧ q 2 ^ (2-1) = 1/2 := by norm_num [q]

theorem bracket (n : ℕ) (hn : 2 ≤ n) :
    q n ^ n ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ q n ^ (n-1) := by
  have h := qpos hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  constructor
  · have hb : q n ≤ Real.exp (-1 / n) := by
      unfold q
      rw [neg_div]
      linarith [Real.add_one_le_exp (-(1 / n))]
    have eq : (n:ℝ) * (-1 / n) = -1 := by field_simp
    exact (pow_le_pow_left₀ h.le hb n).trans_eq (by rw [← Real.exp_nat_mul, eq])
  · have inv : (q n)⁻¹ = 1 / ((n:ℝ)-1) + 1 := by
      have eq : q n = ((n:ℝ)-1) / n := by unfold q; field_simp
      rw [eq]
      have hp : (0:ℝ) < n-1 := by linarith
      field_simp
      ring
    have e := pow_le_pow_left₀ (inv_pos.mpr h).le
      (inv.trans_le (Real.add_one_le_exp _)) (n-1)
    have eq : ((n-1:ℕ):ℝ) * (1 / ((n:ℝ)-1)) = 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have hp : (0:ℝ) < n-1 := by linarith
      field_simp
    rw [← Real.exp_nat_mul, eq,inv_pow] at e
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mp e

theorem limits :
    Tendsto (fun n => q n ^ n) atTop (𝓝 (Real.exp (-1))) ∧
    Tendsto (fun n => q n ^ (n-1)) atTop (𝓝 (Real.exp (-1))) := by
  have tq : Tendsto q atTop (𝓝 1) := by
    unfold q
    simpa [one_div] using
      (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  constructor
  · have tl : Tendsto (fun n => Real.exp (-1) * q n) atTop (𝓝 (Real.exp (-1))) :=
      by simpa using tq.const_mul (Real.exp (-1))
    refine tl.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      simpa only [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)] using
        mul_le_mul_of_nonneg_right (bracket n hn).2 (qpos hn).le
    · filter_upwards [eventually_ge_atTop 2] with n hn using (bracket n hn).1
  · have tu : Tendsto (fun n => Real.exp (-1) / q n) atTop (𝓝 (Real.exp (-1))) :=
      by simpa using (tendsto_const_nhds (x := Real.exp (-1))).div tq one_ne_zero
    refine tendsto_const_nhds.squeeze' tu ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn using (bracket n hn).2
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [le_div_iff₀ (qpos hn), ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact (bracket n hn).1



/-- A fixed process accesses independently with probability 1/n and the
other n-1 processes are all silent. -/
def success (n : ℕ) := (1 / (n:ℝ)) * q n ^ (n-1)

theorem success_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 / (Real.exp 1 * n) ≤ success n ∧ success n ≤ 1 / (2 * n) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have upper : q n ^ (n-1) ≤ 1/2 := by
    induction n, hn using Nat.le_induction with
    | base => exact initial.2.le
    | succ n hn ih => simpa using (decreasing n hn).trans (ih (by exact_mod_cast hn))
  unfold success
  rw [mul_comm (Real.exp 1), ← div_div, mul_comm (2:ℝ), ← div_div]
  constructor
  · rw [div_eq_mul_inv]
    have := (bracket n hn).2
    rw [Real.exp_neg] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · rw [div_eq_mul_inv _ (2:ℝ), ← one_div (2:ℝ)]
    exact mul_le_mul_of_nonneg_left upper (by positivity)

section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- (13.49) -/
theorem disjoint_union (E : ι → Set Ω) (m : ∀ i, MeasurableSet (E i))
    (h : Pairwise (fun i j => Disjoint (E i) (E j))) :
    μ.real (⋃ i, E i) = ∑ i, μ.real (E i) := measureReal_iUnion_fintype h m

omit [IsProbabilityMeasure μ] in
/-- (13.2), (13.50) -/
theorem union_bound (E : ι → Set Ω) :
    μ.real (⋃ i, E i) ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _

/-- Failure in t independent rounds. -/
theorem misses (n t : ℕ) (hn : 2 ≤ n)
    (ht : 2 * (Real.exp 1 * n) * Real.log n ≤ t) :
    (1 - success n) ^ t ≤ 1 / (n:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := success_bounds n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hp : success n ≤ 1 := hu.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have h : 1 - success n ≤ Real.exp (-success n) := by
    linarith [Real.add_one_le_exp (-success n)]
  have he : 2 * Real.log n ≤ t * success n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ Real.exp (-success n) ^ t := pow_le_pow_left₀ (by linarith) h t
    _ ≤ Real.exp (-(Real.log n + Real.log n)) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
    _ = _ := by rw [Real.exp_neg, Real.exp_add, Real.exp_log (by linarith), one_div,pow_two]

/-- (13.3) For the given independent-round law for each process, the
probability of universal success is at least 1-1/n. The stated lower
bound on t includes rounding up the book's suggested number of rounds. -/
theorem all_access (n t : ℕ) (hn : 2 ≤ n) (ht : 2 * (Real.exp 1 * n) * Real.log n ≤ t)
    (failed : Fin n → Set Ω) (meas : ∀ i, MeasurableSet (failed i))
    (law : ∀ i, μ.real (failed i) = (1 - success n)^t) :
    1 - 1/(n:ℝ) ≤ μ.real (⋃ i, failed i)ᶜ := by
  rw [measureReal_compl (MeasurableSet.iUnion meas), Measure.real_def μ Set.univ, measure_univ, ENNReal.toReal_one]
  apply sub_le_sub_left
  apply (union_bound μ failed).trans
  calc
    _ ≤ ∑ _i : Fin n, 1/(n:ℝ)^2 := Finset.sum_le_sum (fun i _ => (law i).trans_le (misses n t hn ht))
    _ = _ := by
      have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
      simp
      field_simp

end



/-- (13.7) Geometric waiting time counts the first successful trial.
The summand with index j corresponds to j failures followed by success. -/
theorem first_success (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
    HasSum (fun j : ℕ => ((j:ℝ)+1) * ((1-p)^j*p)) (1/p) := by
  have hn : ‖1-p‖ < 1 := by rw [Real.norm_eq_abs,abs_lt]; constructor <;> linarith
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one (show 0 ≤ 1-p by linarith) (by linarith))).mul_right p
  convert h using 1
  · ext n; ring
  · rw [sub_sub_cancel]; field_simp; ring

def H (n : ℕ) := ∑ i ∈ Finset.range n, 1 / ((i:ℝ)+1)

/-- Difference of neighboring logarithms squeezed between reciprocal endpoints. -/
lemma log_increment (x : ℝ) (hx : 0 < x) :
    1/(x+1) < Real.log (x+1) - Real.log x ∧ Real.log (x+1) - Real.log x < 1/x := by
  have h : 0 < x+1 := by linarith
  constructor
  · have l := Real.log_lt_sub_one_of_pos (div_pos hx h)
      (by rw [Ne, div_eq_iff h.ne']; linarith)
    rw [Real.log_div hx.ne' h.ne'] at l
    have eq : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
    linarith
  · have l := Real.log_lt_sub_one_of_pos (div_pos h hx)
      (by rw [Ne, div_eq_iff hx.ne']; linarith)
    rw [Real.log_div h.ne' hx.ne'] at l
    have eq : (x+1)/x - 1 = 1/x := by field_simp; ring
    linarith

/-- (13.10) The upper inequality becomes equality at n = 1. -/
theorem harmonic_bounds (n : ℕ) (hn : 2 ≤ n) :
    Real.log (n+1) < H n ∧ H n < 1 + Real.log n := by
  have lower : ∀ i, Real.log ((i:ℕ)+1) ≤ H i := by
    intro i
    induction i with
    | zero => simp [H]
    | succ i ih =>
      have l := (log_increment ((i:ℝ)+1) (by positivity)).2
      unfold H at *
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have upper : ∀ i : ℕ, 1 ≤ i → H i ≤ 1 + Real.log i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simp [H]
    | succ i hi ih =>
      have l := (log_increment i (by positivity)).1
      unfold H at *
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  cases n with
  | zero => omega
  | succ i =>
    have u := upper i (by omega)
    have l := lower i
    have h := (log_increment ((i:ℝ)+1) (by positivity)).2
    have k := (log_increment i (by exact_mod_cast (show 0 < i by omega))).1
    unfold H at *
    rw [Finset.sum_range_succ]
    push_cast
    constructor <;> linarith

theorem harmonic_theta : H =Θ[atTop] (fun n : ℕ => Real.log n) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have both : ∀ᶠ n : ℕ in atTop, Real.log n ≤ H n ∧ H n ≤ 2 * Real.log n := by
    filter_upwards [hlog,eventually_ge_atTop 2] with n hl hn
    obtain ⟨l,u⟩ := harmonic_bounds n hn
    have lt : Real.log n < Real.log (n+1) := Real.log_lt_log (by positivity) (by linarith)
    constructor <;> linarith
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [both,hlog] with n h l
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log n by linarith),
      abs_of_nonneg (show 0 ≤ H n by linarith [h.1])] using h.2
  · apply IsBigO.of_bound 1
    filter_upwards [both,hlog] with n h l
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log n by linarith),
      abs_of_nonneg (show 0 ≤ H n by linarith [h.1])] using h.1



theorem reverse_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((n:ℝ)-i) = H n := by
  unfold H
  rw [← Finset.sum_range_reflect _ n]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  ring

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- (13.8) -/
theorem linearity (X Y : Ω → ℝ) (hx : Integrable X μ) (hy : Integrable Y μ) :
    (∫ ω, X ω + Y ω ∂μ) = (∫ ω, X ω ∂μ) + (∫ ω, Y ω ∂μ) := integral_add hx hy

variable [IsProbabilityMeasure μ]

theorem expected_hits (n : ℕ) (E : ℕ → Set Ω) (m : ∀ i < n, MeasurableSet (E i)) :
    (∫ ω, ∑ i ∈ Finset.range n, (E i).indicator (1 : Ω → ℝ) ω ∂μ) =
      ∑ i ∈ Finset.range n, μ.real (E i) := by
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl (fun i hi => integral_indicator_one (m i (Finset.mem_range.mp hi)))
  · intro i hi
    exact (integrable_const (1:ℝ)).indicator (m i (Finset.mem_range.mp hi))

/-- (13.9) Uniform guessing from the full deck. -/
theorem memoryless (n : ℕ) (hn : 0 < n) (E : ℕ → Set Ω) (m : ∀ i < n, MeasurableSet (E i))
    (law : ∀ i < n, μ.real (E i) = 1/n) :
    (∫ ω, ∑ i ∈ Finset.range n, (E i).indicator (1 : Ω → ℝ) ω ∂μ) = 1 := by
  rw [expected_hits μ n E m, Finset.sum_congr rfl (fun i hi => law i (Finset.mem_range.mp hi))]
  simp [hn.ne']

/-- (13.11) Uniform guessing from only the unseen cards. -/
theorem memoryful (n : ℕ) (E : ℕ → Set Ω) (m : ∀ i < n, MeasurableSet (E i))
    (law : ∀ i < n, μ.real (E i) = 1/((n:ℝ)-i)) :
    (∫ ω, ∑ i ∈ Finset.range n, (E i).indicator (1 : Ω → ℝ) ω ∂μ) = H n := by
  rw [expected_hits μ n E m, ← reverse_harmonic]
  exact Finset.sum_congr rfl (fun i hi => law i (Finset.mem_range.mp hi))

/-- The probability mass function of the number of failures before a
success. Conditional independence is needed only to supply this law. -/
def Geometric (X : Ω → ℕ) (p : ℝ) : Prop :=
  Measurable X ∧ ∀ j, μ.real {ω | X ω = j} = (1-p)^j*p

def trials (X : Ω → ℕ) (ω : Ω) : ℝ := X ω + (1:ℝ)

/-- Lift (13.7) to the integral on the original probability space,
proving integrability at the same time. -/
theorem geometric_mean (X : Ω → ℕ) (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1)
    (h : Geometric μ X p) :
    Integrable (trials X) μ ∧ (∫ ω, trials X ω ∂μ) = 1/p := by
  let s := fun i : ℕ => {ω | X ω = i}
  have me : ∀ i, MeasurableSet (s i) := fun i => h.1 (measurableSet_singleton i)
  have he : ∀ i : ℕ, Set.EqOn (trials X) (fun _ => (i:ℝ)+1) (s i) := by
    intro i ω hω
    change X ω = i at hω
    simp [trials,hω]
  have all : (⋃ i, s i) = Set.univ := by ext ω; simp [s]
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun ω hi hj =>
      ne ((show X ω = i from hi).symm.trans hj)
  have sum : HasSum (fun i => ∫ ω in s i, trials X ω ∂μ) (1/p) := by
    convert first_success p hp h1 using 1
    ext i
    rw [setIntegral_congr_fun (me i) (he i), setIntegral_const, smul_eq_mul, mul_comm]
    exact congrArg (((i:ℝ)+1) * ·) (h.2 i)
  have hi : IntegrableOn (trials X) (⋃ i, s i) μ := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro i
      exact (integrable_const ((i:ℝ)+1)).integrableOn.congr_fun (he i).symm (me i)
    · have eq : ∀ ω, ‖trials X ω‖ = trials X ω := by
        intro ω
        rw [Real.norm_eq_abs,abs_of_nonneg (by unfold trials; positivity)]
      simp only [eq]
      exact sum.summable
  have hs := (hasSum_integral_iUnion me hd hi).unique sum
  rw [all,integrableOn_univ] at hi
  rw [all,setIntegral_univ] at hs
  exact ⟨hi,hs⟩



/-- (13.12) In phase j the probability of drawing an unseen coupon is
(n-j)/n. The variable X counts repeated coupons, excluding the novel one. -/
theorem phase (n j : ℕ) (hj : j < n) (X : Ω → ℕ)
    (h : Geometric μ X (((n:ℝ)-j)/n)) :
    Integrable (trials X) μ ∧ (∫ ω, trials X ω ∂μ) = n / ((n:ℝ)-j) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : (j:ℝ) < n := by exact_mod_cast hj
  have h1 : ((n:ℝ)-j)/n ≤ 1 := by rw [div_le_iff₀ hn]; linarith [(Nat.cast_nonneg (α := ℝ) j)]
  simpa [one_div] using geometric_mean μ X _ (div_pos (sub_pos.mpr hj') hn) h1 h

/-- (13.13) No mutual independence of the phase lengths is needed. -/
theorem coupon_collector (n : ℕ) (X : ℕ → Ω → ℕ)
    (law : ∀ j < n, Geometric μ (X j) (((n:ℝ)-j)/n)) :
    (∫ ω, ∑ j ∈ Finset.range n, trials (X j) ω ∂μ) = n * H n := by
  have h := fun j hj => phase μ n j hj (X j) (law j hj)
  rw [integral_finset_sum _ (fun j hj => (h j (Finset.mem_range.mp hj)).1),
    ← reverse_harmonic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(h j (Finset.mem_range.mp hj)).2]
  ring

end

theorem coupon_theta : (fun n : ℕ => n * H n) =Θ[atTop]
    (fun n : ℕ => (n:ℝ) * Real.log n) :=
  (isTheta_refl (fun n : ℕ => (n:ℝ)) atTop).mul harmonic_theta

/-- (13.51) The sample space is the type of infinite streams. For any
finite prefix (specified by w below n), its cylinder is measurable and its
probability is the product of the symbol weights. This holds even without
a finiteness assumption on the measurable alphabet. -/
theorem infinite_streams {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] :
    ∃ μ : Measure (ℕ → A), IsProbabilityMeasure μ ∧ ∀ (n : ℕ) (w : ℕ → A),
      MeasurableSet {ω : ℕ → A | ∀ i < n, ω i = w i} ∧
      μ.real {ω : ℕ → A | ∀ i < n, ω i = w i} =
        ∏ i ∈ Finset.range n, ν.real {w i} := by
  refine ⟨Measure.infinitePi (fun _ : ℕ => ν),inferInstance,?_⟩
  intro n w
  have eq : {ω : ℕ → A | ∀ i < n, ω i = w i} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun i => {w i}) := by
    ext ω; simp [Set.mem_pi]
  rw [eq]
  constructor
  · exact MeasurableSet.pi (Set.to_countable _) (fun i _ => measurableSet_singleton _)
  · rw [Measure.real_def, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),
      ENNReal.toReal_prod]
    rfl

end
end Kleinberg.Randomized

