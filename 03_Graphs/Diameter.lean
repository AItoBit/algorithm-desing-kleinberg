import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Chapter 3, Exercise 8. Diameter versus average distance

Take a clique of k² + 1 vertices at level zero and one vertex at each
level 1 through k. Join distinct vertices at distance at most one in
level. The diameter grows at least as k, yet the average distance stays
bounded by eight.
-/

namespace Kleinberg.Diameter

open Finset SimpleGraph

variable {V : Type} [Fintype V]

noncomputable def diameter (G : SimpleGraph V) : ℕ :=
  univ.sup fun x => univ.sup (G.dist x)

noncomputable def total (G : SimpleGraph V) : ℕ := ∑ x, ∑ y, G.dist x y

/-- Summing ordered pairs counts each unordered pair twice, with a zero
diagonal. The denominator is twice the number of unordered pairs. -/
noncomputable def average (G : SimpleGraph V) : ℚ :=
  (total G : ℚ) / (Fintype.card V * ((Fintype.card V : ℚ) - 1))

abbrev Vertex (k : ℕ) := Fin (k*k+1) ⊕ Fin k

variable {k : ℕ}

def height : Vertex k → ℕ
  | .inl _ => 0
  | .inr j => j.val + 1

def hub (k : ℕ) : Vertex k := .inl 0

def network (k : ℕ) : SimpleGraph (Vertex k) where
  Adj x y := x ≠ y ∧ height x ≤ height y + 1 ∧ height y ≤ height x + 1
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := h.1 rfl

private theorem tail_path (j : ℕ) (hj : j < k) :
    ∃ p : (network k).Walk (.inr ⟨j, hj⟩) (hub k), p.length ≤ j + 1 := by
  induction j with
  | zero =>
    have e : (network k).Adj (.inr ⟨0, hj⟩) (hub k) := by
      simp [network, height, hub]
    exact ⟨.cons e .nil, by simp⟩
  | succ j ih =>
    have h : j < k := by omega
    obtain ⟨p, hp⟩ := ih h
    have e : (network k).Adj (.inr ⟨j+1, hj⟩) (.inr ⟨j, h⟩) := by
      simp [network, height, Fin.ext_iff]
    exact ⟨.cons e p, by rw [Walk.length_cons]; omega⟩

private theorem to_hub (v : Vertex k) :
    ∃ p : (network k).Walk v (hub k), p.length ≤ height v + 1 := by
  cases v with
  | inl i =>
    by_cases h : (Sum.inl i : Vertex k) = hub k
    · rw [h]
      exact ⟨.nil, by simp⟩
    · have e : (network k).Adj (.inl i) (hub k) :=
        ⟨h, by simp [height, hub], by simp [height, hub]⟩
      exact ⟨.cons e .nil, by simp [height]⟩
  | inr j =>
    obtain ⟨p, hp⟩ := tail_path j.val j.isLt
    exact ⟨p, Nat.le_succ_of_le hp⟩

theorem connected (k : ℕ) : (network k).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨hub k, ?_⟩
  intro v
  obtain ⟨p, _⟩ := to_hub v
  exact p.reverse.reachable

private theorem level_bound {x y : Vertex k} (p : (network k).Walk x y) :
    height x ≤ p.length + height y := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    have step := e.2.1
    rw [Walk.length_cons]
    omega

theorem long_diameter (hk : 0 < k) : k ≤ diameter (network k) := by
  let z : Vertex k := .inr ⟨k-1, by omega⟩
  obtain ⟨p, hp⟩ := (connected k).exists_walk_length_eq_dist z (hub k)
  have lower := level_bound p
  simp only [hp, z, hub, height, Nat.add_zero] at lower
  apply le_trans (b := (network k).dist z (hub k))
  · simpa [z, hub, Nat.sub_add_cancel hk] using lower
  · exact (le_sup (f := (network k).dist z) (mem_univ (hub k))).trans
      (le_sup (f := fun x => univ.sup ((network k).dist x)) (mem_univ z))

private theorem sum_heights (k : ℕ) :
    ∑ x : Vertex k, (height x + 1) ≤ 2 * Fintype.card (Vertex k) := by
  have b : ∑ j : Fin k, (j.val + 1) ≤ k*k := by
    simpa using sum_le_card_nsmul (univ : Finset (Fin k))
      (fun j => j.val + 1) k (fun j _ => j.isLt)
  rw [sum_add_distrib, Fintype.sum_sum_type]
  simp [Vertex, height]
  omega

private theorem dist_bound (x y : Vertex k) :
    (network k).dist x y ≤ (height x + 1) + (height y + 1) := by
  obtain ⟨p, hp⟩ := to_hub x
  obtain ⟨q, hq⟩ := to_hub y
  have h := dist_le (p.append q.reverse)
  rw [Walk.length_append, Walk.length_reverse] at h
  exact h.trans (Nat.add_le_add hp hq)

theorem total_bound (k : ℕ) :
    total (network k) ≤ 4 * (Fintype.card (Vertex k))^2 := by
  let n := Fintype.card (Vertex k)
  let r (x : Vertex k) := height x + 1
  calc
    total (network k) ≤ ∑ x, ∑ y, (r x + r y) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => dist_bound x y
    _ = n * (∑ x, r x) + n * (∑ x, r x) := by
      simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, n]
    _ ≤ n * (2*n) + n * (2*n) := Nat.add_le_add
      (Nat.mul_le_mul_left n (sum_heights k)) (Nat.mul_le_mul_left n (sum_heights k))
    _ = _ := by unfold n; ring

theorem average_bounds (hk : 0 < k) :
    0 < average (network k) ∧ average (network k) ≤ 8 := by
  let z : Vertex k := .inr ⟨0, hk⟩
  have pos : 0 < total (network k) := by
    have d := (connected k).pos_dist_of_ne (show z ≠ hub k from by simp [z, hub])
    have row : (network k).dist z (hub k) ≤ ∑ y, (network k).dist z y :=
      single_le_sum (f := (network k).dist z) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact (d.trans_le row).trans_le (single_le_sum
      (f := fun x => ∑ y, (network k).dist x y) (fun _ _ => Nat.zero_le _) (mem_univ z))
  have card : 2 ≤ Fintype.card (Vertex k) := by
    simp only [Vertex, Fintype.card_sum, Fintype.card_fin]
    omega
  have n : (2 : ℚ) ≤ Fintype.card (Vertex k) := by exact_mod_cast card
  have denom : 0 < (Fintype.card (Vertex k) : ℚ) * (Fintype.card (Vertex k) - 1) := by
    have h : (0 : ℚ) < Fintype.card (Vertex k) - 1 := by linarith
    positivity
  unfold average
  constructor
  · exact div_pos (by exact_mod_cast pos) denom
  · apply (div_le_iff₀ denom).mpr
    have upper : (total (network k) : ℚ) ≤ 4 * (Fintype.card (Vertex k) : ℚ)^2 := by
      exact_mod_cast total_bound k
    nlinarith

/-- Exercise 8. For any proposed universal bound, the member at k = 8c + 1
is a finite connected graph with a strictly larger diameter-to-mean ratio. -/
theorem unbounded_ratio (c : ℕ) :
    ∃ G : SimpleGraph (Vertex (8*c+1)),
      G.Connected ∧ 0 < average G ∧ (c : ℚ) < (diameter G : ℚ) / average G := by
  let k := 8*c+1
  have hk : 0 < k := by unfold k; omega
  obtain ⟨pos, upper⟩ := average_bounds hk
  refine ⟨network k, connected k, pos, (lt_div_iff₀ pos).mpr ?_⟩
  have lower : (8 : ℚ) * c + 1 ≤ diameter (network k) := by
    exact_mod_cast long_diameter hk
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg c))
    (by linarith)

end Kleinberg.Diameter

