import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Kleinberg & Tardos, §11.5. Disjoint paths and capacity pricing

Each feasible path is identified with its finite set of edges for charging.
The terminal-pair index distinguishes demands. Analysis stops at the first
instant with no short path left. The final greedy solution may contain more
paths. Capacity one specializes to ordinary edge-disjoint greedy selection.
-/

namespace Kleinberg.Approx.PathPricing

variable {E I : Type*} [Fintype E] [DecidableEq E] [DecidableEq I]
  {β : ℝ} {c n : ℕ} {L : E → ℝ} {O G : Finset I} {P : I → Finset E}

def length (L : E → ℝ) (path : Finset E) :=
  ∑ e, if e ∈ path then L e else 0

def raisePrice (β : ℝ) (L : E → ℝ) (path : Finset E) (e : E) :=
  if e ∈ path then β * L e else L e

/-- Only the short prefix is charged. -/
inductive Prefix (β : ℝ) (c : ℕ) : ℕ → (E → ℝ) → Prop where
  | start : Prefix β c 0 (fun _ => 1)
  | choose {n L path} (prev : Prefix β c n L) (short : length L path < β^c) :
      Prefix β c (n+1) (raisePrice β L path)

theorem Prefix.positive (run : Prefix β c n L) (hb : 1 ≤ β) : ∀ e, 0 ≤ L e := by
  induction run with
  | start => exact fun _ => zero_le_one
  | choose _ _ ih =>
    intro e
    unfold raisePrice
    split
    · exact mul_nonneg (by linarith) (ih e)
    · exact ih e

/-- (11.17) A missed feasible route is either unavailable through a
saturated edge, whose price is β^c, or was compared at the stopping point. -/
theorem missed_long (nn : ∀ e, 0 ≤ L e) (path : Finset E)
    (stop : (∀ e ∈ path, L e < β^c) → β^c ≤ length L path) :
    β^c ≤ length L path := by
  by_cases avail : ∀ e ∈ path, L e < β^c
  · exact stop avail
  push_neg at avail
  obtain ⟨e,he,bound⟩ := avail
  apply bound.trans
  have one := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => if a ∈ path then L a else 0)
    (fun a _ => by by_cases h : a ∈ path <;> simp [h, nn a]) (Finset.mem_univ e)
  simpa [length,he] using one

theorem increase (β : ℝ) (L : E → ℝ) (path : Finset E) :
    (∑ e, raisePrice β L path e) = (∑ e, L e) + (β - 1) * length L path := by
  unfold length
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold raisePrice
  split <;> ring

/-- (11.18) General potential bound, specializing to β³ for c = 2. -/
theorem Prefix.budget (run : Prefix β c n L) (hb : 1 ≤ β) :
    (∑ e, L e) ≤ β^(c+1) * n + Fintype.card E := by
  induction run with
  | start => simp
  | @choose n L path _ short ih =>
    rw [increase]
    have pos : 0 ≤ β := by linarith
    have le : (β-1)*length L path ≤ β^(c+1) := by
      calc
        _ ≤ (β-1)*β^c := mul_le_mul_of_nonneg_left short.le (by linarith)
        _ ≤ β*β^c := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg pos _)
        _ = _ := (pow_succ' _ _).symm
    push_cast
    linarith

def Capacity (c : ℕ) (O : Finset I) (P : I → Finset E) : Prop :=
  ∀ e, (O.filter fun i => e ∈ P i).card ≤ c

/- Double-count the charges, once by route and once by edge. -/
omit [DecidableEq I] in
theorem total_charge (cap : Capacity c O P) (nn : ∀ e, 0 ≤ L e) :
    (∑ i ∈ O, length L (P i)) ≤ c * ∑ e, L e := by
  unfold length
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap e)) (nn e)

/-- (11.20) Write β^(c+1) = m to avoid any rounding of the real root.
The competing solution is arbitrary, so the bound applies to the optimum. -/
theorem approximation (run : Prefix β c n L) (hb : 1 ≤ β)
    (root : β^(c+1) = Fintype.card E) (cap : Capacity c O P)
    (prefixSize : n ≤ G.card) (nonempty : 1 ≤ G.card)
    (stop : ∀ i ∈ O \ G, (∀ e ∈ P i, L e < β^c) → β^c ≤ length L (P i)) :
    (O.card : ℝ) ≤ (2*c*β + 1) * G.card := by
  have nn := run.positive hb
  have missCap : Capacity c (O \ G) P := by
    intro e
    apply le_trans _ (cap e)
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have miss : β^c * (O \ G).card ≤ c * ∑ e, L e := by
    calc
      _ = ∑ _i ∈ O \ G, β^c := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i ∈ O \ G, length L (P i) :=
        Finset.sum_le_sum fun i hi => missed_long nn _ (stop i hi)
      _ ≤ _ := total_charge missCap nn
  have hβ : 0 < β := by linarith
  have budget := run.budget hb
  rw [← root] at budget
  have sub : (n : ℝ) ≤ G.card := Nat.cast_le.mpr prefixSize
  have one : (1 : ℝ) ≤ G.card := by exact_mod_cast nonempty
  have total : (∑ e, L e) ≤ β^(c+1) * (G.card + (G.card : ℝ)) := by
    apply budget.trans
    have pos := pow_nonneg hβ.le (c+1)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left sub pos)
      (by simpa using mul_le_mul_of_nonneg_left one pos)
  have missing : ((O \ G).card : ℝ) ≤ 2*c*β*G.card := by
    apply le_of_mul_le_mul_left _ (pow_pos hβ c)
    calc
      _ ≤ _ := miss
      _ ≤ (c : ℝ) * (β^(c+1) * (G.card + (G.card : ℝ))) :=
        mul_le_mul_of_nonneg_left total (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have card : (O.card : ℝ) ≤ (O \ G).card + (G.card : ℝ) := by
    have h : O ⊆ (O \ G) ∪ G := by intro i hi; simp; tauto
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  linarith

/-- (11.16) At unit capacity a used edge is saturated immediately. Every
available path uses only unit-price edges, hence shortest means fewest edges. -/
theorem disjoint (run : Prefix β 1 n L) (hb : 1 ≤ β)
    (root : β^2 = Fintype.card E) (cap : Capacity 1 O P)
    (size : n ≤ G.card) (nonempty : 1 ≤ G.card)
    (stop : ∀ i ∈ O \ G, (∀ e ∈ P i, L e < β) → β ≤ length L (P i)) :
    (O.card : ℝ) ≤ (2*β + 1) * G.card := by
  simpa using approximation run hb root cap size nonempty (by simpa using stop)

/-- (11.19) With capacity two take β³ = m. -/
theorem capacity_two (run : Prefix β 2 n L) (hb : 1 ≤ β)
    (root : β^3 = Fintype.card E) (cap : Capacity 2 O P)
    (size : n ≤ G.card) (nonempty : 1 ≤ G.card)
    (stop : ∀ i ∈ O \ G, (∀ e ∈ P i, L e < β^2) → β^2 ≤ length L (P i)) :
    (O.card : ℝ) ≤ (4*β + 1) * G.card := by
  have h := approximation run hb root cap size nonempty stop
  norm_num at h
  exact h

end Kleinberg.Approx.PathPricing
