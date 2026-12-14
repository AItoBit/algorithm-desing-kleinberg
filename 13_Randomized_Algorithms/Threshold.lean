import BallsBins

/-! # §13.10. Inverting the implicit load threshold for large n

With L = log n, the equation γ log γ = L has a solution between
L / log L and twice that quantity. We also obtain a bound directly in n.
-/

namespace Kleinberg.Randomized.BallsBins
open Real Finset Chernoff
open scoped Classical

theorem threshold {L : ℝ} (h : exp 1 ≤ L) :
    ∃ γ : ℝ, 1 ≤ γ ∧ γ * log γ = L ∧ L / log L ≤ γ ∧ γ ≤ 2 * (L / log L) := by
  have he : 1 < exp 1 := by linarith [exp_one_gt_d9]
  have hl : 1 ≤ log L := by rwa [←exp_le_exp, exp_log (by linarith : 0 < L)]
  have hc : ContinuousOn (fun x : ℝ => x * log x) (Set.Icc (exp 1) L) := by
    refine continuousOn_id.mul (continuousOn_id.log ?_)
    exact fun x hx => ne_of_gt ((exp_pos 1).trans_le hx.1)
  have brackets : L ∈ Set.Icc (exp 1 * log (exp 1)) (L * log L) := by
    rw [log_exp,mul_one]
    exact ⟨h,by nlinarith⟩
  obtain ⟨γ,hg,eq⟩ := intermediate_value_Icc h hc brackets
  have heg : exp 1 ≤ γ := hg.1
  have gp : 0 < γ := by linarith
  have large : 1 ≤ log γ := by rwa [←exp_le_exp,exp_log gp]
  have lgp : 0 < log γ := by linarith
  refine ⟨γ,by linarith,eq,?_,?_⟩
  · rw [div_le_iff₀ (by linarith : 0 < log L)]
    exact eq.ge.trans (mul_le_mul_of_nonneg_left (log_le_log gp hg.2) gp.le)
  · rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < log L)]
    rw [←eq,log_mul gp.ne' lgp.ne']
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos lgp) gp.le]

/-- (13.45) An explicit bound without the implicit parameter γ. -/
theorem logarithmic {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (eq : Fintype.card I = Fintype.card J) (large : exp 1 ≤ log (Fintype.card J)) :
    let L := Real.log (Fintype.card J)
    (∑ x : I → J, if ∃ j, exp 1 * (2 * (L / log L)) < load (hits j x)
      then uniform x else 0) ≤ rate J := by
  obtain ⟨γ, hg, he, _,hb⟩ := threshold large
  refine le_trans ?_ (sparse eq hg he)
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    exact le_of_eq (if_pos ⟨j,lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (exp_pos _).le) hj⟩).symm
  · split
    · exact prod_nonneg fun _ _ => (rate_pos J).le
    · exact le_rfl

end Kleinberg.Randomized.BallsBins
