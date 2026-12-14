import Chernoff

/-! # §13.10. Simultaneous load bounds

Every function from the jobs to the processors receives equal mass. For a
fixed processor we derive the product law of its hit indicators by summing
over each fiber. The final union bounds need no independence across bins.
-/
namespace Kleinberg.Randomized.BallsBins
open Finset Real Chernoff
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]

def rate (J : Type) [Fintype J] : ℝ := 1 / Fintype.card J
def hits (j : J) (x : I → J) (i : I) := decide (x i = j)
def uniform (_ : I → J) : ℝ := ∏ _i : I, rate J

theorem rate_pos (J : Type) [Fintype J] [Nonempty J] : 0 < rate J := by
  unfold rate
  positivity

theorem rate_sum (J : Type) [Fintype J] [Nonempty J] : ∑ _j : J, rate J = 1 := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by positivity
  simp [rate,hn]

theorem valid (I J : Type) [Fintype J] [Nonempty J] :
    Valid (fun _ : I => rate J) := by
  intro i
  exact ⟨(rate_pos J).le,div_le_self (by norm_num) (by exact_mod_cast Fintype.card_pos)⟩

theorem uniform_mass : ∑ x : I → J, uniform x = 1 := by
  unfold uniform
  rw [← Fintype.prod_sum (fun (_ : I) (_ : J) => rate J)]
  exact prod_eq_one fun _ _ => rate_sum J

theorem fiber (j : J) (y : I → Bool) :
    ∑ x : I → J, (if hits j x = y then uniform x else 0) =
    mass (fun _ => rate J) y := by
  let f (i : I) (a : J) := if decide (a = j) = y i then rate J else 0
  calc _ = ∏ i, ∑ a, f i a := by
          rw [Fintype.prod_sum]
          apply sum_congr rfl
          intro x _
          by_cases h : hits j x = y
          · rw [if_pos h]
            exact prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
          · rw [if_neg h]
            have hx : ∃ i, hits j x i ≠ y i := Function.ne_iff.mp h
            obtain ⟨i,hi⟩ := hx
            exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
       _ = _ := by
          apply prod_congr rfl
          intro i _
          cases hi : y i with
          | true => simp [f, hi, weight]
          | false =>
            have eq : ∑ a : J, (if a = j then 0 else rate J) + rate J = 1 := by
              calc _ = (∑ a : J, if a = j then 0 else rate J) +
                       (∑ a : J, if a = j then rate J else 0) := by simp
                   _ = ∑ _a : J, rate J := by
                     rw [← sum_add_distrib]
                     apply sum_congr rfl
                     intro a _
                     by_cases h : a = j <;> simp [h]
                   _ = 1 := rate_sum J
            simp [f, hi, weight]
            linarith

theorem law (j : J) (A : (I → Bool) → Prop) :
    ∑ x, (if A (hits j x) then uniform x else 0) = prob (fun _ => rate J) A := by
  unfold prob
  simp_rw [← fiber j]
  calc _ = ∑ x : I → J, ∑ y : I → Bool,
           if A y then (if hits j x = y then uniform x else 0) else 0 := by
          apply sum_congr rfl
          intro x _
          rw [← sum_filter]
          simp
       _ = _ := by
         rw [sum_comm]
         apply sum_congr rfl
         intro y _
         by_cases h : A y <;> simp [h]

theorem balanced {p : I → ℝ} (hp : Valid p) {n μ : ℝ} (hn : 1 ≤ n)
    (avg : ∑ i, p i = μ) (many : 16*log n ≤ μ) :
    prob p (fun y => 2*μ < load y) ≤ 1/n^2 ∧
    prob p (fun y => load y < μ/2) ≤ 1/n^2 := by
  rw [←exp_inv_square (show 0 < n by linarith)]
  have hm : 0 ≤ μ := by linarith [Real.log_nonneg hn]
  constructor
  · have h := upper hp avg.le (show (0:ℝ) < 1 by norm_num)
    rw [show (1+1:ℝ) = 2 by norm_num] at h
    apply h.le.trans
    rw [exp_le_exp]
    nlinarith [log_two_gt_d9]
  · have h := lower hp avg.ge (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [show (1-1/2)*μ = μ/2 by ring] at h
    apply h.le.trans
    rw [exp_le_exp]
    linarith

/-- (13.45) Equal numbers of jobs and processors. The probability that
any processor exceeds eγ is at most 1/n for γ log γ = log n. -/
theorem sparse (eq : Fintype.card I = Fintype.card J) {γ : ℝ} (hg : 1 ≤ γ)
    (he : γ * log γ = log (Fintype.card J)) :
    (∑ x : I → J, if ∃ j, exp 1 * γ < load (hits j x) then uniform x else 0) ≤ rate J := by
  have hn : (0:ℝ) < Fintype.card J := by positivity
  have avg : ∑ _ : I, rate J = 1 := by simpa [eq] using rate_sum J
  have h := aggregate (uniform (I := I) (J := J))
    (fun _ => prod_nonneg fun _ _ => (rate_pos J).le)
    (fun j x => exp 1 * γ < load (hits j x)) (1 / (Fintype.card J : ℝ)^2) (fun j =>
      (law j (fun y : I → Bool => exp 1 * γ < load y)).le.trans
        (sparse_bin (valid I J) avg hn hg he).le)
  apply h.trans
  unfold rate
  exact le_of_eq (by field_simp)

/-- (13.46) At least 16 n log n jobs. For arbitrary integral job counts
the probability of a load outside [μ/2, 2μ] is at most 2/n. -/
theorem dense (μ : ℝ) (avg : (Fintype.card I : ℝ) / Fintype.card J = μ)
    (many : 16*log (Fintype.card J) ≤ μ) :
    (∑ x : I → J, if ∃ j, 2*μ < load (hits j x) ∨ load (hits j x) < μ/2
      then uniform x else 0) ≤ 2 * rate J := by
  have hn : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hm : ∑ _ : I, rate J = μ := by simpa [rate,div_eq_mul_inv] using avg
  obtain ⟨up,lo⟩ := balanced (valid I J) hn hm many
  have hw (x : I → J) : 0 ≤ uniform x := prod_nonneg fun _ _ => (rate_pos J).le
  let A (j : J) (x : I → J) := 2*μ < load (hits j x) ∨ load (hits j x) < μ/2
  have bound (j : J) : (∑ x, if A j x then uniform x else 0) ≤
      1 / (Fintype.card J : ℝ)^2 + 1 / (Fintype.card J : ℝ)^2 := by
    refine le_trans ?_ (add_le_add
      ((law j (fun y : I → Bool => 2*μ < load y)).le.trans up)
      ((law j (fun y : I → Bool => load y < μ/2)).le.trans lo))
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    simp only [A]
    have := hw x
    split_ifs <;> grind
  have ha := aggregate uniform hw A (1 / (Fintype.card J : ℝ)^2 + 1 / (Fintype.card J : ℝ)^2)
    (fun j => by
      convert bound j using 1
      apply sum_congr rfl
      intro x _
      exact congrArg (fun d => @ite ℝ (A j x) d (uniform x) 0) (Subsingleton.elim _ _))
  have hn' : 0 < (Fintype.card J : ℝ) := by positivity
  have eq : (Fintype.card J : ℝ) *
      (1 / (Fintype.card J : ℝ)^2 + 1 / (Fintype.card J : ℝ)^2) = 2 * rate J := by
    unfold rate
    field_simp
    ring
  rw [eq] at ha
  convert ha using 1
  apply sum_congr rfl
  intro x _
  exact congrArg (fun d => @ite ℝ (∃ j, A j x) d (uniform x) 0) (Subsingleton.elim _ _)

end
end Kleinberg.Randomized.BallsBins
