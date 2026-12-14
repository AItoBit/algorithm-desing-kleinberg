import GraphReductions

/-! # §§11.4 and 11.6. Weighted vertex cover

The dual certificate is independent of the order in which prices were
raised. Half-threshold rounding needs a factor of two. A one-edge witness
below rules out the stronger displayed inequality in (11.24).
-/
namespace Kleinberg.Approx.CoverBounds
open Finset Kleinberg.Reductions
variable {V : Type} [DecidableEq V] {G : Finset (V × V)}
  {w : V → ℝ} {p : V × V → ℝ} {S T : Finset V}

def charge (p : V × V → ℝ) (v : V) (e : V × V) :=
  if v = e.1 ∨ v = e.2 then p e else 0
def paid (G : Finset (V × V)) (p : V × V → ℝ) (v : V) := ∑ e ∈ G, charge p v e

theorem single_edge (hn : ∀ e ∈ G, 0 ≤ p e) (h : Cover G T)
    (e : V × V) (he : e ∈ G) : p e ≤ ∑ v ∈ T, charge p v e := by
  have hex : ∃ v ∈ T, v = e.1 ∨ v = e.2 := by
    rcases h e he with a|b
    · exact ⟨_,a,.inl rfl⟩
    · exact ⟨_,b,.inr rfl⟩
  obtain ⟨v,hv,eq⟩ := hex
  calc p e = charge p v e := (if_pos eq).symm
       _ ≤ _ := single_le_sum (f := fun u => charge p u e)
         (fun u _ => by simp only [charge]; split <;> simp [hn e he]) hv

/-- (11.13) Every cover pays for every edge at least once. -/
theorem dual_bound (hn : ∀ e ∈ G, 0 ≤ p e) (fair : ∀ v, paid G p v ≤ w v)
    (h : Cover G T) : ∑ e ∈ G, p e ≤ ∑ v ∈ T, w v := by
  calc ∑ e ∈ G, p e ≤ ∑ e ∈ G, ∑ v ∈ T, charge p v e := sum_le_sum (single_edge hn h)
       _ = ∑ v ∈ T, paid G p v := sum_comm
       _ ≤ _ := sum_le_sum fun v _ => fair v

theorem at_most_twice (S : Finset V) (p : V × V → ℝ) (e : V × V) (hn : 0 ≤ p e) :
    ∑ v ∈ S, charge p v e ≤ 2*p e := by
  calc ∑ v ∈ S, charge p v e ≤
        ∑ v ∈ S, ((if v = e.1 then p e else 0) + (if v = e.2 then p e else 0)) := by
          apply sum_le_sum
          intro v _
          unfold charge
          split_ifs <;> grind
       _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq',sum_ite_eq']
          split_ifs <;> linarith

/-- (11.14) Each endpoint can spend an edge price at most once. -/
theorem tight_bound (hn : ∀ e ∈ G, 0 ≤ p e)
    (tight : ∀ v ∈ S, paid G p v = w v) :
    ∑ v ∈ S, w v ≤ 2 * ∑ e ∈ G, p e := by
  calc ∑ v ∈ S, w v = ∑ v ∈ S, ∑ e ∈ G, charge p v e :=
         sum_congr rfl fun v hv => (tight v hv).symm
       _ = ∑ e ∈ G, ∑ v ∈ S, charge p v e := sum_comm
       _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun e he => at_most_twice S p e (hn e he)

/-- (11.15) Terminal pricing certificate. Every edge has a tight endpoint. -/
theorem pricing (hn : ∀ e ∈ G, 0 ≤ p e) (fair : ∀ v, paid G p v ≤ w v)
    (tight : ∀ v ∈ S, paid G p v = w v)
    (stop : ∀ e ∈ G, e.1 ∉ S → e.2 ∈ S) (h : Cover G T) :
    Cover G S ∧ ∑ v ∈ S, w v ≤ 2 * ∑ v ∈ T, w v := by
  refine ⟨fun e he => or_iff_not_imp_left.mpr (stop e he),?_⟩
  exact (tight_bound hn tight).trans (mul_le_mul_of_nonneg_left (dual_bound hn fair h) (by norm_num))

section Linear
variable [Fintype V] {x : V → ℝ}

def Feasible (G : Finset (V × V)) (x : V → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ e ∈ G, 1 ≤ x e.1 + x e.2
def bits (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0
noncomputable def lp (w x : V → ℝ) := ∑ v, w v * x v
def Optimal (G : Finset (V × V)) (w x : V → ℝ) :=
  Feasible G x ∧ ∀ y, Feasible G y → lp w x ≤ lp w y
noncomputable def rounded (x : V → ℝ) := univ.filter fun v => 1 ≤ 2 * x v

omit [Fintype V] in
/-- (11.21–22) The binary vector encodes exactly the covers. -/
theorem integral : Cover G S ↔ Feasible G (bits S) := by
  constructor
  · intro h
    constructor
    · intro v
      unfold bits
      split <;> norm_num
    · intro e he
      have := h e he
      unfold bits
      split_ifs <;> grind
  · intro h e he
    have := h.2 e he
    unfold bits at this
    split_ifs at this <;> grind

/-- (11.23) Lower bound from the LP relaxation. -/
theorem relaxation (opt : Optimal G w x) (h : Cover G T) :
    lp w x ≤ ∑ v ∈ T, w v := by
  have := opt.2 _ (integral.mp h)
  simpa [lp,bits,mul_ite,←sum_filter] using this

omit [DecidableEq V] in
/-- (11.24) Corrected rounding bound, valid for any feasible fractional vector. -/
theorem rounding (hn : ∀ v, 0 ≤ w v) (h : Feasible G x) :
    Cover G (rounded x) ∧ ∑ v ∈ rounded x, w v ≤ 2 * lp w x := by
  constructor
  · intro e he
    simp only [rounded,mem_filter,mem_univ,true_and]
    by_contra! hf
    linarith [h.2 e he]
  · unfold rounded lp
    rw [sum_filter,mul_sum]
    apply sum_le_sum
    intro v _
    split
    · rename_i h1
      nlinarith [mul_le_mul_of_nonneg_left h1 (hn v)]
    · exact mul_nonneg (by norm_num) (mul_nonneg (hn v) (h.1 v).1)

/-- (11.25) Compare with an arbitrary integral cover. -/
theorem factor_two (hn : ∀ v, 0 ≤ w v) (opt : Optimal G w x) (hc : Cover G T) :
    ∑ v ∈ rounded x, w v ≤ 2 * ∑ v ∈ T, w v :=
  (rounding hn opt.1).2.trans (mul_le_mul_of_nonneg_left (relaxation opt hc) (by norm_num))

/-- Both coordinates 1/2 give an LP optimum of 1, but rounding costs 2. -/
theorem sharp_example :
    let G : Finset (Bool × Bool) := {(false,true)}
    let w : Bool → ℝ := fun _ => 1
    let x : Bool → ℝ := fun _ => 1/2
    Optimal G w x ∧ lp w x = 1 ∧ ∑ v ∈ rounded x, w v = 2 := by
  dsimp
  refine ⟨⟨by norm_num [Feasible],?_⟩,by norm_num [lp],by norm_num [rounded]⟩
  intro y hy
  have := hy.2 (false,true) (by simp)
  norm_num [lp] at *
  linarith

end Linear
end Kleinberg.Approx.CoverBounds
