import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 13. Random assignment and universal hashing

Finite uniform probabilities are stated as exact counts with denominators
cleared. In (13.23) self-collisions require a separate term.
-/
namespace Kleinberg.Randomized

open Finset

namespace MaxSat

variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

structure Clause (V : Type) where
  x : V
  y : V
  z : V
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  a : Bool
  b : Bool
  c : Bool

abbrev Assignment (V : Type) := V → Bool

def flipAt (x : V) : Equiv.Perm (Assignment V) where
  toFun v i := if i = x then !v i else v i
  invFun v i := if i = x then !v i else v i
  left_inv v := by funext i; by_cases eq : i = x <;> simp [eq]
  right_inv v := by funext i; by_cases eq : i = x <;> simp [eq]

private theorem half (x : V) (b : Bool) (g : Assignment V → ℕ)
    (ind : ∀ v, g (flipAt x v) = g v) :
    2 * (∑ v : Assignment V, if v x = b then 0 else g v) = ∑ v, g v := by
  let f := fun v : Assignment V => if v x = b then 0 else g v
  change 2 * ∑ v, f v = _
  rw [two_mul, ← Equiv.sum_comp (flipAt x) f]
  conv => lhs; rhs; rw [Equiv.sum_comp (flipAt x) f]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have e : flipAt x v x = !v x := by simp [flipAt]
  unfold f
  rw [ind, e]
  cases v x <;> cases b <;> simp

def hit (d : Clause V) (v : Assignment V) : ℕ :=
  if v d.x = d.a ∨ v d.y = d.b ∨ v d.z = d.c then 1 else 0

theorem clause_count (d : Clause V) : 8 * (∑ v, hit d v) = 7 * Fintype.card (Assignment V) := by
  let z := fun v : Assignment V => if v d.z = d.c then 0 else (1 : ℕ)
  let yz := fun v : Assignment V => if v d.y = d.b then 0 else z v
  let miss := fun v : Assignment V => if v d.x = d.a then 0 else yz v
  have h₁ : 2 * (∑ v, z v) = Fintype.card (Assignment V) := by
    simpa [z] using half d.z d.c (fun _ => 1) (fun _ => rfl)
  have h₂ : 2 * (∑ v, yz v) = ∑ v, z v :=
    half d.y d.b z (by intro v; simp [z, flipAt, d.yz.symm])
  have h₃ : 2 * (∑ v, miss v) = ∑ v, yz v :=
    half d.x d.a yz (by intro v; simp [yz, z, flipAt, d.xy.symm, d.xz.symm])
  have total : (∑ v, hit d v) + (∑ v, miss v) = Fintype.card (Assignment V) := by
    rw [← sum_add_distrib]
    have both (v : Assignment V) : hit d v + miss v = 1 := by
      unfold hit miss yz z
      split_ifs <;> grind
    simp [both]
  omega

def score (F : Fin k → Clause V) (v : Assignment V) := ∑ i, hit (F i) v

omit [DecidableEq V] [Fintype V] in
theorem score_bound (F : Fin k → Clause V) (v : Assignment V) : score F v ≤ k := by
  have le : score F v ≤ ∑ _i : Fin k, 1 :=
    sum_le_sum (fun i _ => by unfold hit; split <;> decide)
  simpa using le

/-- (13.14) The exact expectation is 7k/8. No independence of different
clauses is used. -/
theorem expectation (F : Fin k → Clause V) :
    8 * (∑ v, score F v) = Fintype.card (Assignment V) * (7 * k) := by
  unfold score
  rw [sum_comm, mul_sum]
  simp only [clause_count, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem approximation (F : Fin k → Clause V) (u : Assignment V) :
    Fintype.card (Assignment V) * (7 * score F u) ≤ 8 * ∑ v, score F v := by
  rw [expectation]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (score_bound _ _))

def good (F : Fin k → Clause V) := univ.filter (fun v => 7 * k ≤ 8 * score F v)

/-- Integrality gives success probability at least 1/(k+1). -/
theorem success_count (F : Fin k → Clause V) :
    Fintype.card (Assignment V) ≤ (k + 1) * (good F).card := by
  have le : (∑ v, (8 * score F v + 1)) ≤
      ∑ v : Assignment V, (7*k + if 7*k ≤ 8 * score F v then k+1 else 0) := by
    apply sum_le_sum
    intro v _
    have := score_bound F v
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, expectation, ← sum_filter] at le
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at le
  unfold good
  rw [Nat.mul_comm (k+1)]
  omega

/-- (13.15) Includes the empty formula. -/
theorem exists_good (F : Fin k → Clause V) : ∃ v, 7*k ≤ 8 * score F v := by
  have le := success_count F
  have h : 0 < (good F).card := by
    by_contra! no
    rw [show (good F).card = 0 by omega, mul_zero] at le
    exact (Fintype.card_pos (α := Assignment V)).not_ge le
  obtain ⟨v,hv⟩ := card_pos.mp h
  exact ⟨v, (mem_filter.mp hv).2⟩

theorem seven_clauses (F : Fin k → Clause V) (few : k ≤ 7) : ∃ v, score F v = k := by
  obtain ⟨v,h⟩ := exists_good F
  exact ⟨v, by have := score_bound F v; omega⟩

/-- (13.16) Independent retries have tail (1-p)^t. The tail sum, hence
the expected number of trials, is at most k+1, including k=0. -/
theorem expected_trials (F : Fin k → Clause V) :
    let p : ℝ := ((good F).card : ℝ) / Fintype.card (Assignment V)
    HasSum (fun t : ℕ => (1-p)^t) p⁻¹ ∧ p⁻¹ ≤ k + 1 := by
  let N : ℝ := Fintype.card (Assignment V)
  let G : ℝ := (good F).card
  have npos : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have upper : G ≤ N := by unfold G N; exact_mod_cast card_le_univ (good F)
  have lower : N ≤ (k + 1 : ℝ) * G := by unfold N G; exact_mod_cast success_count F
  have gpos : 0 < G := by
    by_contra! le
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ k+1 by positivity) le
    linarith
  have pp := div_pos gpos npos
  have pu := (div_le_one npos).mpr upper
  constructor
  · simpa only [sub_sub_cancel] using
      hasSum_geometric_of_lt_one (sub_nonneg.mpr pu) (sub_lt_self 1 pp)
  · change (G/N)⁻¹ ≤ _
    rw [inv_div]
    exact (div_le_iff₀ gpos).mpr lower

end MaxSat

namespace Hashing

variable {U B H : Type} [DecidableEq B] [Fintype B] [Fintype H]

def collisions (hash : H → U → B) (x y : U) : ℕ :=
  ∑ h : H, if hash h x = hash h y then 1 else 0

def Universal (hash : H → U → B) : Prop :=
  ∀ x y, x ≠ y → Fintype.card B * collisions hash x y ≤ Fintype.card H

private theorem equal_fibers (g : H → B) (a : B)
    (sym : ∀ b : B, ∃ e : Equiv.Perm H, ∀ h, g (e h) = a ↔ g h = b) :
    Fintype.card B * (∑ h, if g h = a then 1 else 0 : ℕ) = Fintype.card H := by
  calc
    _ = ∑ b : B, ∑ h, if g h = b then 1 else 0 := by
      rw [← smul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro b _
      obtain ⟨e, he⟩ := sym b
      rw [← Equiv.sum_comp e (fun h => if g h = a then (1:ℕ) else 0)]
      simp [he]
    _ = _ := by rw [sum_comm]; simp

/-- (13.22) The full family of functions, sampled uniformly. -/
theorem uniform [Fintype U] [DecidableEq U] {x y : U} (ne : x ≠ y) :
    Fintype.card B * collisions (fun h : U → B => h) x y = Fintype.card (U → B) := by
  let e (b : B) : Equiv.Perm (U → B) :=
    let swap := fun h : U → B => fun i => if i = x then Equiv.swap (h y) b (h x) else h i
    have inv : Function.Involutive swap := by
      intro h
      funext i
      by_cases eq : i = x <;> simp [swap, eq, ne.symm]
    ⟨swap, swap, inv, inv⟩
  unfold collisions
  calc
    _ = ∑ b : B, ∑ h : U → B, if h x = b then 1 else 0 := by
      rw [← smul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro b _
      rw [← Equiv.sum_comp (e b) (fun h => if h x = h y then (1:ℕ) else 0)]
      simp [e, ne.symm, Equiv.swap_apply_eq_iff]
    _ = _ := by rw [sum_comm]; simp

def load (hash : H → U → B) (S : Finset U) (x : U) (h : H) :=
  ∑ y ∈ S, if hash h x = hash h y then (1 : ℕ) else 0

/-- (13.23) Corrected for collisions with *other* items. -/
theorem expected_load [Nonempty B] (hash : H → U → B) (univHash : Universal hash)
    (S : Finset U) (x : U) (size : S.card ≤ Fintype.card B) (outside : x ∉ S) :
    (∑ h, load hash S x h) ≤ Fintype.card H := by
  unfold load
  rw [sum_comm]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := B))
  rw [mul_sum]
  calc
    _ ≤ ∑ _y ∈ S, Fintype.card H := by
      apply sum_le_sum
      intro y hy
      exact univHash x y (fun eq => outside (eq.symm ▸ hy))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card H) size

theorem including_self [Nonempty B] [DecidableEq U] (hash : H → U → B) (u : Universal hash)
    (S : Finset U) (x : U) (size : S.card ≤ Fintype.card B) :
    (∑ h, load hash S x h) ≤ 2 * Fintype.card H := by
  by_cases hx : x ∈ S
  · have le := expected_load hash u (S.erase x) x (card_erase_le.trans size) (notMem_erase _ _)
    have eq (h : H) : load hash S x h = load hash (S.erase x) x h + 1 := by
      unfold load
      rw [← sum_erase_add _ _ hx]
      simp
    simp_rw [eq]
    rw [sum_add_distrib]
    simp
    omega
  · have := expected_load hash u S x size hx
    omega

/-- Two keys, two buckets, all four functions. Counting the query key
itself gives expectation 6/4, refuting the literal unrestricted bound. -/
theorem self_counterexample :
    Universal (fun h : Bool → Bool => h) ∧
    Fintype.card (Bool → Bool) < ∑ h, load (fun h : Bool → Bool => h) univ false h := by
  refine ⟨fun _ _ ne => (uniform ne).le, ?_⟩
  have eq : (∑ h : Bool → Bool, load (fun g : Bool → Bool => g) univ false h) =
      Fintype.card (Bool → Bool) + collisions (fun h : Bool → Bool => h) false true := by
    unfold load collisions
    rw [sum_comm, Fintype.sum_bool, Nat.add_comm]
    simp
  rw [eq]
  have h := uniform (B := Bool) (show false ≠ true by decide)
  simp at h ⊢
  omega

variable {p r : ℕ} [Fact p.Prime]

/-- (13.24) Cancellation in the prime residue field. -/
theorem cancellation (a b z : ZMod p) (hz : z ≠ 0) (eq : a * z = b * z) : a = b :=
  mul_right_cancel₀ hz eq

def linear (a x : Fin r → ZMod p) := ∑ i, a i * x i

/-- (13.25) Translation of the differing coordinate bijects every fiber
of the hash difference with the zero fiber. -/
theorem linear_exact {x y : Fin r → ZMod p} (ne : x ≠ y) :
    Fintype.card (ZMod p) * collisions linear x y = Fintype.card (Fin r → ZMod p) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let g := fun a => linear a x - linear a y
  have nz : x j - y j ≠ 0 := sub_ne_zero.mpr hj
  have count : collisions linear x y = ∑ a, if g a = 0 then (1:ℕ) else 0 := by
    simp [collisions, g, sub_eq_zero]
  rw [count]
  apply equal_fibers
  intro b
  let shift := fun i => if j = i then -b / (x j - y j) else 0
  refine ⟨Equiv.addRight shift, fun a => ?_⟩
  have add (u : Fin r → ZMod p) : linear (a + shift) u = linear a u + (-b / (x j - y j)) * u j := by
    simp [linear, Pi.add_apply, add_mul, sum_add_distrib, shift, ite_mul]
  change linear (a + shift) x - linear (a + shift) y = 0 ↔ linear a x - linear a y = b
  rw [add, add, add_sub_add_comm, ← mul_sub, div_mul_cancel₀ _ nz, ← sub_eq_add_neg, sub_eq_zero]

theorem linear_universal : Universal (linear (r := r) (p := p)) :=
  fun _ _ ne => (linear_exact ne).le

end Hashing
end Kleinberg.Randomized
