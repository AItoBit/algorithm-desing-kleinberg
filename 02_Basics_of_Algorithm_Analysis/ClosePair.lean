import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! ### §2.4. Closest pair in the real plane

The ordered-pair version of the two loops on pp. 51–52 keeps both the
winning indices and their distance. Distinct indices may denote coincident
points. Costs count distance evaluations in the chapter's unit-cost model.
-/

namespace Kleinberg.Closest

variable {α β : Type} [LinearOrder β]

/-- Retain a minimizing input, its cached score and the number of score calls.
The comparison uses the cached value and hence makes no further score calls. -/
def scan (score : α → β) : List α → Option (α × β) × ℕ
  | [] => (none, 0)
  | a :: xs =>
    let tail := scan score xs
    let value := score a
    let best := match tail.1 with
      | none => some (a, value)
      | some (b, old) => if value ≤ old then some (a, value) else some (b, old)
    (best, tail.2 + 1)

theorem scan_cost (score : α → β) (xs : List α) : (scan score xs).2 = xs.length := by
  induction xs <;> simp_all [scan]

theorem scan_spec (score : α → β) (xs : List α) :
    match (scan score xs).1 with
    | none => xs = []
    | some (a, d) => a ∈ xs ∧ d = score a ∧ ∀ z ∈ xs, d ≤ score z := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [scan]
    cases h : (scan score xs).1 with
    | none =>
      rw [h] at ih
      change xs = [] at ih
      simp [ih]
    | some p =>
      obtain ⟨b,old⟩ := p
      rw [h] at ih
      obtain ⟨hb,rfl,hmin⟩ := ih
      by_cases small : score a ≤ score b
      · simp only [small, if_true]
        refine ⟨List.mem_cons_self, trivial, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact le_rfl
        · exact small.trans (hmin z hm)
      · simp only [small, if_false]
        refine ⟨List.mem_cons_of_mem _ hb, trivial, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact le_of_not_ge small
        · exact hmin z hm

def candidates (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).erase i).map (i, ·)

variable {n : ℕ}

theorem mem_candidates (i j : Fin n) : (i,j) ∈ candidates n ↔ i ≠ j := by
  simp [candidates, (List.nodup_finRange n).erase_eq_filter, ne_comm]

theorem candidate_count (n : ℕ) : (candidates n).length = n * (n - 1) := by
  simp only [candidates, List.length_flatMap, List.length_map,
    List.length_erase_of_mem (List.mem_finRange _), List.length_finRange,
    List.map_const', List.sum_replicate_nat]

noncomputable section

abbrev Plane := ℝ × ℝ

def separation (p q : Plane) : ℝ := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

def closestPair (p : Fin n → Plane) : Option ((Fin n × Fin n) × ℝ) × ℕ :=
  scan (fun ij => separation (p ij.1) (p ij.2)) (candidates n)

theorem quadratic_distance_calls (p : Fin n → Plane) :
    (closestPair p).2 = n * (n - 1) ∧ (closestPair p).2 ≤ n^2 := by
  rw [closestPair, scan_cost, candidate_count, pow_two]
  exact ⟨rfl, Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩

theorem closestPair_correct (p : Fin n → Plane) (hn : 2 ≤ n) :
    ∃ i j : Fin n, i ≠ j ∧ (closestPair p).1 = some ((i,j), separation (p i) (p j)) ∧
      ∀ a b : Fin n, a ≠ b → separation (p i) (p j) ≤ separation (p a) (p b) := by
  have spec := scan_spec (fun ij => separation (p ij.1) (p ij.2)) (candidates n)
  unfold closestPair
  cases h : (scan (fun ij => separation (p ij.1) (p ij.2)) (candidates n)).1 with
  | none =>
    rw [h] at spec
    change candidates n = [] at spec
    have pos : 0 < (candidates n).length := by
      rw [candidate_count]
      exact Nat.mul_pos (by omega) (by omega)
    simp [spec] at pos
  | some result =>
    obtain ⟨⟨i,j⟩,d⟩ := result
    rw [h] at spec
    obtain ⟨pair,rfl,hmin⟩ := spec
    exact ⟨i,j, (mem_candidates i j).mp pair, rfl,
      fun a b ne => hmin (a,b) ((mem_candidates _ _).mpr ne)⟩

theorem closestPair_small (p : Fin n → Plane) (hn : n < 2) :
    closestPair p = (none,0) := by
  have empty : candidates n = [] := by
    rw [← List.length_eq_zero_iff, candidate_count, show n - 1 = 0 by omega, Nat.mul_zero]
  rw [closestPair, empty, scan]

end
end Kleinberg.Closest


