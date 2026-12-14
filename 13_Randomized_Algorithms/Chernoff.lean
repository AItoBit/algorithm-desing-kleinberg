import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # §§13.9–13.11. Chernoff inequalities and load tails

All bit vectors are weighted by their product mass, including probabilities
zero and one. The strict bounds come from a strict-event version of Markov's
inequality. No concentration estimate or moment bound is assumed.
-/
namespace Kleinberg.Randomized.Chernoff
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {p : I → ℝ}
def Valid (p : I → ℝ) := ∀ i, 0 ≤ p i ∧ p i ≤ 1
def bit (b : Bool) : ℝ := if b then 1 else 0
def weight (p : I → ℝ) (i : I) (b : Bool) := if b then p i else 1 - p i
def mass (p : I → ℝ) (x : I → Bool) := ∏ i, weight p i (x i)
def load (x : I → Bool) := ∑ i, bit (x i)
def prob (p : I → ℝ) (A : (I → Bool) → Prop) := ∑ x, if A x then mass p x else 0

omit [Fintype I] in
theorem weight_pos (hp : Valid p) (i : I) (b : Bool) : 0 ≤ weight p i b := by
  cases b
  · exact sub_nonneg.mpr (hp i).2
  · exact (hp i).1

theorem nonneg (hp : Valid p) (x : I → Bool) : 0 ≤ mass p x :=
  prod_nonneg fun i _ => weight_pos hp i _

theorem normalized (p : I → ℝ) : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (weight p)]
  exact prod_eq_one fun i _ => by simp [weight]

theorem moment (hp : Valid p) (t : ℝ) :
    ∑ x, mass p x * exp (t * load x) ≤ exp ((exp t - 1) * ∑ i, p i) := by
  let f (i : I) (b : Bool) := weight p i b * exp (t * bit b)
  calc _ = ∏ i, ∑ b, f i b := by
          rw [Fintype.prod_sum]
          apply sum_congr rfl
          intro x _
          simp only [f, mass,load,mul_sum,Real.exp_sum,prod_mul_distrib]
       _ ≤ ∏ i, exp ((exp t - 1) * p i) := by
          apply prod_le_prod
          · exact fun i _ => sum_nonneg fun b _ => mul_nonneg (weight_pos hp _ _) (exp_pos _).le
          · intro i _
            convert add_one_le_exp ((exp t - 1) * p i) using 1
            simp [f,weight,bit]
            ring
       _ = _ := by rw [mul_sum,Real.exp_sum]

theorem exponential_markov (hp : Valid p) {A : (I → Bool) → Prop} {a t : ℝ}
    (event : ∀ x, A x → a < t * load x) :
    prob p A < exp ((exp t - 1) * (∑ i, p i) - a) := by
  rw [Real.exp_sub,lt_div_iff₀ (exp_pos _)]
  unfold prob
  rw [sum_mul]
  apply lt_of_lt_of_le _ (moment hp t)
  have ex : ∃ x, 0 < mass p x := by
    by_contra! h
    have := sum_nonpos (s := univ) (fun x _ => h x)
    rw [normalized] at this
    norm_num at this
  obtain ⟨x,hx⟩ := ex
  apply sum_lt_sum
  · intro y _
    by_cases h : A y
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (event y h).le) (nonneg hp _)
    · rw [if_neg h, zero_mul]
      exact mul_nonneg (nonneg hp _) (exp_pos _).le
  · refine ⟨x,mem_univ _,?_⟩
    by_cases h : A x
    · rw [if_pos h]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (event x h)) hx
    · rw [if_neg h,zero_mul]
      exact mul_pos hx (exp_pos _)

/-- (13.42) Logarithmic form of the optimized upper tail. -/
theorem upper (hp : Valid p) {μ δ : ℝ} (hμ : ∑ i, p i ≤ μ) (hd : 0 < δ) :
    prob p (fun x => (1+δ)*μ < load x) < exp (μ*(δ - (1+δ)*log (1+δ))) := by
  have ht := Real.log_pos (show 1 < 1+δ by linarith)
  apply lt_of_lt_of_le (exponential_markov hp (t := log (1+δ)) (a := log (1+δ)*((1+δ)*μ))
    (fun x h => mul_lt_mul_of_pos_left h ht))
  rw [Real.exp_log (by linarith : 0 < 1+δ),exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hμ hd.le]

theorem exp_negative {δ : ℝ} (hd : 0 ≤ δ) : exp (-δ) ≤ 1 - δ + δ^2/2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hn : 0 ≤ 1 - δ + δ^2/2 := by nlinarith [sq_nonneg (δ-1)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hd) hn,
    sq_nonneg (δ^2)]

/-- (13.43) Lower tail, including an arbitrary lower estimate of the mean. -/
theorem lower (hp : Valid p) {μ δ : ℝ} (hμ : μ ≤ ∑ i, p i) (hd : 0 < δ) (hd' : δ < 1) :
    prob p (fun x => load x < (1-δ)*μ) < exp (-(μ*δ^2)/2) := by
  apply lt_of_lt_of_le (exponential_markov hp (t := -δ) (a := -δ*((1-δ)*μ))
    (fun x h => mul_lt_mul_of_neg_left h (by linarith)))
  rw [exp_le_exp]
  have hs : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => (hp i).1
  have ha : -δ + δ^2/2 ≤ 0 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (exp_negative hd.le) hs, mul_le_mul_of_nonpos_left hμ ha]

/-- (13.44) A single bin of mean load one. -/
theorem one_bin (hp : Valid p) (hμ : ∑ i, p i = 1) {c : ℝ} (hc : 1 < c) :
    prob p (fun x => c < load x) < exp (c-1) / c ^ c := by
  have h := upper hp hμ.le (show 0 < c-1 by linarith)
  rw [show 1 + (c-1) = c by ring,mul_one,one_mul,mul_comm c (log c)] at h
  rwa [Real.rpow_def_of_pos (by linarith : 0 < c),← Real.exp_sub]

/-- The expected value of the count under this particular distribution. -/
theorem expectation (p : I → ℝ) :
    ∑ x, mass p x * load x = ∑ i, p i := by
  simp only [load,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let f (j : I) (b : Bool) := weight p j b * (if j = i then bit b else 1)
  calc _ = ∏ j, ∑ b, f j b := by
          rw [Fintype.prod_sum]
          apply sum_congr rfl
          intro x _
          simp only [mass, f,prod_mul_distrib]
          simp
       _ = p i := by
          rw [prod_eq_single i]
          · simp [f,weight,bit]
          · intro j _ hj
            simp [f,hj,weight]
          · simp

theorem exp_inv_square {n : ℝ} (hn : 0 < n) :
    exp (-(2*log n)) = 1/n^2 := by
  rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hn,sq,one_div]

/-- (13.45) The threshold eγ with γ log γ = log n gives per-bin risk < n⁻². -/
theorem sparse_bin (hp : Valid p) (hμ : ∑ i, p i = 1) {n γ : ℝ}
    (hn : 0 < n) (hg : 1 ≤ γ) (eq : γ * log γ = log n) :
    prob p (fun x => exp 1 * γ < load x) < 1 / n^2 := by
  have he : 2 < exp 1 := by linarith [exp_one_gt_d9]
  have hc : 1 < exp 1 * γ := by nlinarith
  apply lt_of_lt_of_le (one_bin hp hμ hc)
  rw [Real.rpow_def_of_pos (by linarith : 0 < exp 1 * γ),←Real.exp_sub,
      ←exp_inv_square hn,exp_le_exp,Real.log_mul (exp_pos _).ne' (by linarith),Real.log_exp,←eq]
  have hg' := Real.log_nonneg hg
  linarith [mul_nonneg (sub_nonneg.mpr he.le) (mul_nonneg (by linarith : 0 ≤ γ) hg')]

/-- (13.46) Mean 16 log n gives the two per-processor error bounds. -/
theorem dense_bin (hp : Valid p) {n : ℝ} (hn : 1 ≤ n) (hμ : ∑ i, p i = 16*log n) :
    prob p (fun x => 32*log n < load x) < 1/n^2 ∧
    prob p (fun x => load x < 8*log n) < 1/n^2 := by
  rw [← exp_inv_square (show 0 < n by linarith)]
  constructor
  · have h := upper hp hμ.le (show (0:ℝ) < 1 by norm_num)
    rw [show (1+1:ℝ) = 2 by norm_num,show 2*(16*log n) = 32*log n by ring] at h
    apply lt_of_lt_of_le h
    rw [exp_le_exp]
    nlinarith [Real.log_nonneg hn,log_two_gt_d9]
  · have h := lower hp hμ.ge (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [show (1-1/2)*(16*log n) = 8*log n by ring,
        show -(16*log n*(1/2)^2)/2 = -(2*log n) by ring] at h
    exact h

/-- Aggregate marginal bounds even when the loads of different bins are dependent. -/
theorem aggregate {Ω J : Type} [Fintype Ω] [Fintype J] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (A : J → Ω → Prop) (b : ℝ)
    (h : ∀ j, (∑ x, if A j x then w x else 0) ≤ b) :
    (∑ x, if ∃ j, A j x then w x else 0) ≤ Fintype.card J * b := by
  calc _ ≤ ∑ x, ∑ j, if A j x then w x else 0 := by
          apply sum_le_sum
          intro x _
          have pos (j : J) (_ : j ∈ univ) : 0 ≤ if A j x then w x else 0 := by
            split <;> simp [hw]
          split
          · rename_i hex
            obtain ⟨j,hj⟩ := hex
            simpa [hj] using single_le_sum (f := fun i => if A i x then w x else 0)
              pos (mem_univ j)
          · exact sum_nonneg pos
       _ ≤ _ := by
          rw [sum_comm]
          simpa using sum_le_sum (s := univ) (fun j _ => h j)

/-- (13.47) If every packet starts in one of r blocks, takes at most d
hops, and gets a slot below b in each block, its last slot meets the deadline. -/
theorem duration {r d b start hop slot : ℕ} (a : start < r) (h : hop < d) (s : slot < b) :
    (start + hop)*b + slot < b*(r+d) := by
  have := Nat.mul_le_mul_right b (show start + hop + 1 ≤ r + d by omega)
  rw [Nat.add_mul,one_mul,mul_comm (r+d)] at this
  omega

/-- (13.48) The edge/block count has mean at most μ. The coefficient is
strictly positive so a logarithmic μ gives a polynomially small tail. -/
theorem packet (hp : Valid p) {μ : ℝ} (hμ : ∑ i, p i ≤ μ) :
    0 < 3*log 3 - 2 ∧
    prob p (fun x => 3*μ < load x) < exp (-((3*log 3 - 2)*μ)) := by
  constructor
  · have : 1 < log 3 := by
      rw [← exp_lt_exp,exp_log (by norm_num : (0:ℝ) < 3)]
      linarith [exp_one_lt_d9]
    linarith
  · have h := upper hp hμ (show (0:ℝ) < 2 by norm_num)
    rw [show (1+2:ℝ) = 3 by norm_num,show μ*(2-3*log 3) = -((3*log 3-2)*μ) by ring] at h
    exact h

theorem packet_duration {b r c d L : ℝ} (h : b*r = 3*c) (hb : b ≤ L) (hd : 0 ≤ d) :
    b*(r+d) ≤ 3*c + d*L := by nlinarith

end
end Kleinberg.Randomized.Chernoff
