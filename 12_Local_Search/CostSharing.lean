import Mathlib.Tactic

/-! # Chapter 12, §12.7. Equal cost sharing and best responses

Each feasible path is represented by its set of edges. The legal predicate
may encode arbitrary finite path families. The potential proof works for
any unilateral strict improvement, even if it is not the best response.
-/
namespace Kleinberg.CostSharing
open Finset

/-- (12.13) In Figure 12.10, S is the set using the common outer edge.
Agent i (numbered from zero) pays 1/(i+1) on its private edge. -/
theorem unique_direct (k : ℕ) {ε : ℚ} (pos : 0 < ε) (S : Finset ℕ) (sub : S ⊆ range k) :
    (∀ i < k, if i ∈ S then (1+ε) / S.card ≤ 1 / (i+1 : ℚ)
      else 1 / (i+1 : ℚ) ≤ (1+ε) / (S.card+1 : ℚ)) ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hn
    have ne := nonempty_iff_ne_empty.mpr hn
    let i := S.max' ne
    have hi : i ∈ S := max'_mem _ _
    have bound : S.card ≤ i+1 := by
      have inc : S ⊆ range (i+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hj))
      simpa using card_le_card inc
    have lt : 0 < S.card := card_pos.mpr ne
    specialize h i (mem_range.mp (sub hi))
    rw [if_pos hi, div_le_div_iff₀ (by positivity) (by positivity)] at h
    have le : (S.card : ℚ) ≤ i+1 := by exact_mod_cast bound
    nlinarith [mul_pos pos (show 0 < (i+1 : ℚ) by positivity)]
  · rintro rfl i _
    simp only [notMem_empty, if_false, card_empty, Nat.cast_zero, zero_add, div_one]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg pos.le (Nat.cast_nonneg (α := ℚ) i)]

def H : ℕ → ℚ
  | 0 => 0
  | n+1 => H n + 1 / (n+1 : ℚ)

theorem monotone : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [H]
  exact le_add_of_nonneg_right (by positivity)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] [DecidableEq I]

abbrev Profile (I E : Type) := I → Finset E

def users (p : Profile I E) (e : E) := ∑ i, if e ∈ p i then 1 else 0
def payment (c : E → ℚ) (p : Profile I E) (i : I) :=
  ∑ e, if e ∈ p i then c e / users p e else 0
def social (c : E → ℚ) (p : Profile I E) :=
  ∑ e, if users p e = 0 then 0 else c e
def potential (c : E → ℚ) (p : Profile I E) :=
  ∑ e, c e * H (users p e)

variable (c : E → ℚ)

omit [DecidableEq I] in
theorem cost_sum (p : Profile I E) : ∑ i, payment c p i = social c p := by
  unfold payment social
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have eq : (∑ i, if e ∈ p i then c e / users p e else 0) =
      (users p e : ℚ) * (c e / users p e) := by
    conv_rhs => lhs; unfold users
    rw [← sum_filter]
    simp
  rw [eq]
  by_cases z : users p e = 0
  · simp [z]
  · rw [if_neg z]
    have nz : (users p e : ℚ) ≠ 0 := by exact_mod_cast z
    field_simp

def Unilateral (p q : Profile I E) (i : I) := ∀ j, j ≠ i → p j = q j

omit [Fintype E] in
private theorem remove_one (p : Profile I E) (i : I) (e : E) :
    users p e = (if e ∈ p i then 1 else 0) +
      ∑ j ∈ univ.erase i, if e ∈ p j then 1 else 0 :=
  (add_sum_erase _ (fun j => if e ∈ p j then (1:ℕ) else 0) (mem_univ i)).symm

/-- Exact unilateral potential identity. All edges used by others
contribute the same baseline to each side. -/
theorem exact_potential {p q : Profile I E} (i : I) (u : Unilateral p q i) :
    potential c q - potential c p = payment c q i - payment c p i := by
  unfold potential payment
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  have same : (∑ j ∈ univ.erase i, if e ∈ q j then (1:ℕ) else 0) =
      ∑ j ∈ univ.erase i, if e ∈ p j then 1 else 0 := by
    apply sum_congr rfl
    intro j hj
    rw [u j (mem_erase.mp hj).1]
  rw [remove_one q i e,remove_one p i e,same]
  generalize (∑ j ∈ univ.erase i, if e ∈ p j then (1:ℕ) else 0) = n
  by_cases hp : e ∈ p i <;> by_cases hq : e ∈ q i <;>
    simp [hp,hq, Nat.add_comm 1, H, div_eq_mul_inv] <;> ring

def Better (p q : Profile I E) :=
  ∃ i, Unilateral p q i ∧ payment c q i < payment c p i

/-- (12.14) -/
theorem decrease {p q : Profile I E} (h : Better c p q) :
    potential c q < potential c p := by
  obtain ⟨i,u,lt⟩ := h
  linarith [exact_potential c i u]

def rank (p : Profile I E) :=
  (univ.filter (fun q : Profile I E => potential c q < potential c p)).card

theorem rank_decreases {p q : Profile I E} (h : Better c p q) : rank c q < rank c p := by
  have lt := decrease c h
  apply card_lt_card
  have sub : (univ.filter (fun r : Profile I E => potential c r < potential c q)) ⊆
      (univ.filter (fun r : Profile I E => potential c r < potential c p)) := by
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hr).2 lt⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨q,mem_filter.mpr ⟨mem_univ _,lt⟩,by simp⟩

variable (legal : Profile I E → Prop)
def Move (p q : Profile I E) := legal q ∧ Better c p q
def Nash (p : Profile I E) := legal p ∧ ∀ q, ¬ Move c legal p q

/-- (12.15) Every legal improvement sequence terminates. -/
theorem termination : WellFounded (fun q p => Move c legal p q) := by
  apply Subrelation.wf _ (measure (rank c)).wf
  exact fun h => rank_decreases c h.2

theorem converge (p : Profile I E) (hp : legal p) :
    ∃ q, Relation.ReflTransGen (Move c legal) p q ∧ Nash c legal q ∧
      potential c q ≤ potential c p := by
  induction p using (termination c legal).induction with
  | h p ih =>
    by_cases stop : ∀ q, ¬ Move c legal p q
    · exact ⟨p,.refl,⟨hp,stop⟩,le_rfl⟩
    push_neg at stop
    obtain ⟨q,hq⟩ := stop
    obtain ⟨r,path,stable,le⟩ := ih q hq hq.1
    exact ⟨r,path.head hq,stable,le_trans le (decrease c hq.2).le⟩

omit [DecidableEq I] in
/-- (12.16) -/
theorem sandwich (nn : ∀ e, 0 ≤ c e) (p : Profile I E) :
    social c p ≤ potential c p ∧ potential c p ≤ H (Fintype.card I) * social c p := by
  have bound (e : E) : users p e ≤ Fintype.card I := by
    simp [users]
    exact card_le_univ _
  unfold social potential
  rw [mul_sum]
  constructor
  · apply sum_le_sum
    intro e _
    by_cases z : users p e = 0
    · simp [z,H]
    · have le : (1:ℚ) ≤ H (users p e) := by
        simpa [H] using monotone (show 1 ≤ users p e by omega)
      rw [if_neg z]
      exact le_mul_of_one_le_right (nn e) le
  · apply sum_le_sum
    intro e _
    by_cases z : users p e = 0
    · simp [z,H]
    · rw [if_neg z,mul_comm (H _)]
      exact mul_le_mul_of_nonneg_left (monotone (bound e)) (nn e)

/-- (12.17) Starting from any benchmark, including a social optimum. -/
theorem price_of_stability (nn : ∀ e, 0 ≤ c e) (p : Profile I E) (hp : legal p) :
    ∃ q, Nash c legal q ∧ social c q ≤ H (Fintype.card I) * social c p := by
  obtain ⟨q,_,stable,le⟩ := converge c legal p hp
  exact ⟨q,stable,(sandwich c nn q).1.trans (le.trans (sandwich c nn p).2)⟩

end Kleinberg.CostSharing
