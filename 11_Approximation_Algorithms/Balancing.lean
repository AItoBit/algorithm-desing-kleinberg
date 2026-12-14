import Mathlib.Tactic

/-! # Chapter 11, §11.1. Greedy load balancing for integral durations -/
namespace Kleinberg.Balancing
open Finset
variable {M : Type} [DecidableEq M] [Fintype M]

def addJob (l : M → ℕ) (i : M) (x : ℕ) (j : M) :=
  if j = i then l i + x else l j

/-- Lists are processed from right to left. The optional greedy constraint
allows arbitrary tie breaking. -/
inductive Run (greedy : Bool) : List ℕ → (M → ℕ) → Prop
  | start : Run greedy [] (fun _ => 0)
  | step {xs l} (x : ℕ) (i : M) : Run greedy xs l →
      (greedy = true → ∀ j, l i ≤ l j) → Run greedy (x :: xs) (addJob l i x)

theorem exists_greedy [Nonempty M] (xs : List ℕ) : ∃ l : M → ℕ, Run true xs l := by
  induction xs with
  | nil => exact ⟨_, .start⟩
  | cons x xs ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨i,_,best⟩ := exists_min_image univ l univ_nonempty
    exact ⟨_, .step x i h fun _ j => best j (mem_univ _)⟩

variable {xs : List ℕ} {l : M → ℕ} {g : Bool}

theorem update_sum (f : ℕ → ℕ) (x : ℕ) (i : M) :
    (∑ j, f (addJob l i x j)) + f (l i) = (∑ j, f (l j)) + f (l i + x) := by
  have eq (a : ℕ) : ∑ j : M, (if j = i then a else 0) = a := by simp
  rw [← eq (f (l i)), ← eq (f (l i + x)), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h, addJob, add_comm]

theorem total (r : Run g xs l) : ∑ i, l i = xs.sum := by
  induction r with
  | start => simp
  | @step xs l x i _ _ ih =>
    have eq := update_sum (l := l) (fun n => n) x i
    simp only [List.sum_cons] at *
    omega

omit [Fintype M] in
theorem earlier {x T : ℕ} {i : M} (h : ∀ j, addJob l i x j ≤ T) :
    (∀ j, l j ≤ T) ∧ l i + x ≤ T := by
  have hi := h i
  simp [addJob] at hi
  refine ⟨fun j => ?_,hi⟩
  by_cases e : j = i
  · subst j; omega
  · simpa [addJob,e] using h j

/-- (11.1), (11.2) Lower bounds on any makespan. -/
theorem lower (r : Run g xs l) {T : ℕ} (h : ∀ j, l j ≤ T) :
    xs.sum ≤ Fintype.card M * T ∧ ∀ x ∈ xs, x ≤ T := by
  constructor
  · rw [← total r]
    simpa using sum_le_sum (s := univ) (f := l) (g := fun _ => T) (fun i _ => h i)
  · induction r with
    | start => simp
    | step x i _ _ ih =>
      obtain ⟨b,t⟩ := earlier h
      exact List.forall_mem_cons.mpr ⟨by omega, ih b⟩

def large (T x : ℕ) := if T < 2*x then 1 else 0

/-- A machine cannot contain two jobs each longer than half the makespan. -/
theorem large_count (r : Run g xs l) {T : ℕ} (h : ∀ j, l j ≤ T) :
    (xs.map (large T)).sum ≤ ∑ j, large T (l j) := by
  induction r with
  | start => simp
  | @step xs l x i _ _ ih =>
    obtain ⟨b,t⟩ := earlier h
    specialize ih b
    have eq := update_sum (l := l) (large T) x i
    have localBound : large T x + large T (l i) ≤ large T (l i + x) := by
      unfold large
      split_ifs <;> omega
    rw [List.map_cons, List.sum_cons]
    omega

theorem large_bound (r : Run g xs l) {T : ℕ} (h : ∀ j, l j ≤ T) :
    (xs.map (large T)).sum ≤ Fintype.card M := by
  apply le_trans (large_count r h)
  simpa using sum_le_sum (s := univ) (f := fun i => large T (l i)) (g := fun _ => 1)
    (fun i _ => by simp only [large]; split <;> omega)

/-- (11.4) When more than m jobs have size at least x, T is at least 2x. -/
theorem twice_le {T x m : ℕ} (count : (xs.map (large T)).sum ≤ m)
    (many : m < xs.length) (sizes : ∀ y ∈ xs, x ≤ y) : 2*x ≤ T := by
  by_contra! h
  have eq : xs.map (large T) = xs.map (fun _ => 1) := by
    apply List.map_congr_left
    intro y hy
    have := sizes y hy
    exact if_pos (by omega)
  rw [eq] at count
  simp at count
  omega

theorem occupied (r : Run g xs l) : (∑ i, large 0 (l i)) ≤ xs.length := by
  induction r with
  | start => simp [large]
  | @step xs l x i _ _ ih =>
    have eq := update_sum (l := l) (large 0) x i
    have le : large 0 (l i + x) ≤ 1 := by unfold large; split <;> omega
    rw [List.length_cons]
    omega

theorem minimum_bound (r : Run g xs l) (i : M) (best : ∀ j, l i ≤ l j)
    {T : ℕ} (sum : xs.sum ≤ Fintype.card M * T) :
    l i ≤ T ∧ (0 < l i → Fintype.card M ≤ xs.length) := by
  constructor
  · have le := sum_le_sum (s := univ) (f := fun _ => l i) (g := l) (fun j _ => best j)
    rw [total r] at le
    simp at le
    exact Nat.le_of_mul_le_mul_left (le.trans sum) (Fintype.card_pos_iff.mpr ⟨i⟩)
  · intro pos
    have h := occupied r
    have eq (j : M) : large 0 (l j) = 1 := if_pos (by have := best j; omega)
    simpa [eq] using h

/-- (11.3) Comparison with any feasible assignment, in any job order. -/
theorem greedy_bound (r : Run true xs l) {T : ℕ}
    (sum : xs.sum ≤ Fintype.card M * T) (jobs : ∀ x ∈ xs, x ≤ T) :
    ∀ j, l j ≤ 2*T := by
  induction r with
  | start => simp
  | @step xs l x i prev best ih =>
    rw [List.sum_cons] at sum
    have bound : xs.sum ≤ Fintype.card M * T := by omega
    have le := (minimum_bound prev i (best rfl) bound).1
    obtain ⟨small, rem⟩ := List.forall_mem_cons.mp jobs
    intro j
    specialize ih bound rem j
    unfold addJob
    split <;> omega

/-- (11.5) Processing the longest jobs first gives the 3/2 bound. -/
theorem sorted_bound (r : Run true xs l) {T : ℕ}
    (sum : xs.sum ≤ Fintype.card M * T) (jobs : ∀ x ∈ xs, x ≤ T)
    (count : (xs.map (large T)).sum ≤ Fintype.card M) (order : xs.Pairwise (· ≤ ·)) :
    ∀ j, 2 * l j ≤ 3*T := by
  induction r with
  | start => simp
  | @step xs l x i prev best ih =>
    rw [List.sum_cons] at sum
    have bound : xs.sum ≤ Fintype.card M * T := by omega
    obtain ⟨le,positive⟩ := minimum_bound prev i (best rfl) bound
    obtain ⟨small, rem⟩ := List.forall_mem_cons.mp jobs
    obtain ⟨sizes, tail⟩ := List.pairwise_cons.mp order
    intro j
    have hcount := count
    rw [List.map_cons, List.sum_cons] at hcount
    specialize ih bound rem (by omega) tail j
    unfold addJob
    split
    · by_cases pos : 0 < l i
      · have largeEnough := twice_le (x := x) count
          (Nat.lt_succ_of_le (positive pos)) (List.forall_mem_cons.mpr ⟨le_rfl,sizes⟩)
        omega
      · omega
    · exact ih

theorem approximation {q : M → ℕ} (r : Run true xs l) (other : Run false xs q)
    {T : ℕ} (h : ∀ i, q i ≤ T) :
    (∀ j, l j ≤ 2*T) ∧ (xs.Pairwise (· ≤ ·) → ∀ j, 2*l j ≤ 3*T) :=
  ⟨greedy_bound r (lower other h).1 (lower other h).2,
    sorted_bound r (lower other h).1 (lower other h).2 (large_bound other h)⟩

end Kleinberg.Balancing
