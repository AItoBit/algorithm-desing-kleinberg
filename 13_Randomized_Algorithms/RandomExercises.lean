import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Chapter 13. Solved exercises

Uniform probability is computed directly by finite counting. In Exercise 1
the outcomes are sequences of k draws with replacement, as in the solution.
For Exercise 2 the outcomes are all bit assignments, including assignments
to unused variables. -/

namespace Kleinberg.Randomized.Exercises

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A graph represented by its closed neighborhoods. -/
structure Regular (V : Type) [DecidableEq V] (d : ℕ) where
  N : V → Finset V
  self : ∀ v, v ∈ N v
  symm : ∀ v w, w ∈ N v → v ∈ N w
  degree : ∀ v, (N v).card = d+1

variable {d k : ℕ} (G : Regular V d)

def dominates (S : Finset V) := ∀ v, ∃ w ∈ S, w ∈ G.N v

/-- Each selected vertex can dominate at most d+1 vertices. -/
theorem lower_bound (S : Finset V) (dom : dominates G S) :
    Fintype.card V ≤ S.card * (d+1) := by
  have eq : S.biUnion G.N = univ := by
    ext v
    obtain ⟨w,hw,hv⟩ := dom v
    exact iff_of_true (mem_biUnion.mpr ⟨w,hw,G.symm _ _ hv⟩) (mem_univ _)
  rw [← card_univ, ← eq]
  exact card_biUnion_le_card_mul S G.N _ fun v _ => (G.degree v).le

def chosen (x : Fin k → V) : Finset V := univ.image x

omit [Fintype V] in
theorem size (x : Fin k → V) : (chosen x).card ≤ k :=
  card_image_le.trans (by simp)

def bad (k : ℕ) (v : V) : Finset (Fin k → V) :=
  univ.filter (fun x => ∀ i, x i ∉ G.N v)

/-- Exact counting proves the independent failure probability without
assuming independence between the events for distinct vertices. -/
theorem bad_card (k : ℕ) (v : V) :
    (bad G k v).card = (Fintype.card V - (d+1)) ^ k := by
  let f := fun (_ : Fin k) (w : V) => if w ∉ G.N v then 1 else (0:ℕ)
  have e := Fintype.prod_sum f
  have h : (univ.filter (fun w => w ∉ G.N v)) = (G.N v)ᶜ := by ext; simp
  simp only [f, prod_boole, sum_boole, h, card_compl, G.degree] at e
  simpa [bad] using e.symm

def failures (k : ℕ) : Finset (Fin k → V) := univ.biUnion (bad G k)

theorem failures_iff (x : Fin k → V) :
    x ∈ failures G k ↔ ¬dominates G (chosen x) := by
  simp [failures,bad,dominates,chosen]

theorem union_estimate (k : ℕ) :
    (failures G k).card ≤ Fintype.card V * (Fintype.card V - (d+1)) ^ k := by
  rw [← card_univ]
  exact card_biUnion_le_card_mul univ (bad G k) _ fun v _ => (bad_card G k v).le

noncomputable def probability (k : ℕ) : ℝ :=
  ((failures G k)ᶜ.card : ℝ) / Fintype.card (Fin k → V)

/-- The single-vertex failure bound for c = 2. -/
theorem exp_bound (n d k : ℕ) (hn : 0 < n) (hd : d+1 ≤ n)
    (hk : 2 * n * Real.log n / (d+1) ≤ k) :
    (((n:ℝ)-(d+1)) / n)^k ≤ 1 / (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : (d:ℝ)+1 ≤ n := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)] at hk
  let p := ((d:ℝ)+1)/n
  have step : ((n:ℝ)-(d+1)) / n ≤ Real.exp (-p) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold p
    field_simp
    linarith
  calc
    _ ≤ Real.exp (-p)^k := pow_le_pow_left₀ (div_nonneg (by linarith) hn'.le) step k
    _ ≤ Real.exp (-(Real.log n + Real.log n)) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      unfold p
      field_simp
      linarith
    _ = _ := by rw [Real.exp_neg,Real.exp_add,Real.exp_log hn',one_div,pow_two]

/-- Solved Exercise 1. A uniform sequence of k independent choices gives
a dominating set of at most k distinct vertices with probability ≥ 1-1/n. -/
theorem dominating_set [Nonempty V] (k : ℕ)
    (hk : 2 * Fintype.card V * Real.log (Fintype.card V) / (d+1) ≤ k) :
    1 - 1/(Fintype.card V:ℝ) ≤ probability G k := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : d+1 ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [← G.degree v]
    exact card_le_univ _
  have bound := exp_bound n d k hn hd hk
  have u : ((failures G k).card : ℝ) ≤ (n:ℝ) * ((n:ℝ)-(d+1))^k := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr (union_estimate G k)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hd,Nat.cast_add,Nat.cast_one] at hu
    exact hu
  have ht := card_le_univ (failures G k)
  unfold probability
  rw [card_compl, Nat.cast_sub ht, Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]
  change 1 - 1 / (n:ℝ) ≤ ((n:ℝ)^k - (failures G k).card) / (n:ℝ)^k
  rw [sub_div,div_self (by positivity)]
  apply sub_le_sub_left
  calc
    _ ≤ (n:ℝ) * (((n:ℝ)-(d+1))/n)^k := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right u (by positivity)
    _ ≤ (n:ℝ) * (1/(n:ℝ)^2) := mul_le_mul_of_nonneg_left bound hn'.le
    _ = _ := by field_simp

theorem rounded [Nonempty V] : 1 - 1/(Fintype.card V:ℝ) ≤
    probability G ⌈2 * Fintype.card V * Real.log (Fintype.card V) / (d+1)⌉₊ :=
  dominating_set G _ (Nat.le_ceil _)



/-! ## Solved Exercise 2

A finite set records the distinct variables in each row. This excludes
double occurrences, which cancel modulo two. Empty rows are excluded
because the parity of such a row is constant. Rows may be repeated. -/

structure Row (V : Type) where
  vars : Finset V
  someVar : vars.Nonempty
  rhs : Bool

def hit (r : Row V) (x : V → Bool) : ℕ :=
  if (∑ i ∈ r.vars, (x i).toNat) % 2 = r.rhs.toNat then 1 else 0

def toggle (v : V) (x : V → Bool) (i : V) := if i = v then !(x i) else x i

omit [Fintype V] in
theorem toggle_twice (v : V) : Function.Involutive (toggle v) := by
  intro x
  ext i
  by_cases e : i = v <;> simp [toggle,e]

omit [Fintype V] in
theorem paired (r : Row V) (x : V → Bool) (v : V) (hv : v ∈ r.vars) :
    hit r x + hit r (toggle v x) = 1 := by
  have rest : (∑ i ∈ r.vars.erase v, (toggle v x i).toNat) =
      ∑ i ∈ r.vars.erase v, (x i).toNat := by
    exact sum_congr rfl fun i hi => by simp [toggle,(mem_erase.mp hi).1]
  unfold hit
  rw [← add_sum_erase _ (fun i => (x i).toNat) hv,
    ← add_sum_erase _ (fun i => (toggle v x i).toNat) hv,rest]
  simp only [toggle, if_true]
  cases x v <;> cases r.rhs <;> simp only [Bool.not_true, Bool.not_false,
    Bool.toNat_true,Bool.toNat_false] <;> split_ifs <;> omega

/-- Exactly half of all assignments satisfy each nonempty equation. -/
theorem balanced (r : Row V) :
    2 * (∑ x : V → Bool, hit r x) = Fintype.card (V → Bool) := by
  obtain ⟨v,hv⟩ := r.someVar
  let e := Function.Involutive.toPerm _ (toggle_twice v)
  calc
    _ = ∑ x, (hit r x + hit r (e x)) := by
      rw [sum_add_distrib,Equiv.sum_comp, two_mul]
    _ = ∑ _x : V → Bool, (1:ℕ) := sum_congr rfl (fun x _ => paired r x v hv)
    _ = _ := by simp

variable {R : Type} [Fintype R]

def score (rows : R → Row V) (x : V → Bool) : ℕ := ∑ r, hit (rows r) x

noncomputable def mean (rows : R → Row V) : ℝ :=
  (∑ x : V → Bool, (score rows x : ℝ)) / Fintype.card (V → Bool)

theorem exact_mean (rows : R → Row V) :
    mean rows = Fintype.card R / (2:ℝ) := by
  classical
  have eq : 2 * (∑ x : V → Bool, score rows x) =
      Fintype.card R * Fintype.card (V → Bool) := by
    unfold score
    rw [sum_comm, mul_sum]
    simp [balanced]
  have pos : (0:ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [div_eq_div_iff pos.ne' (by norm_num),mul_comm]
  exact_mod_cast eq

/-- Both (a) and (b). The comparison holds for every assignment, so in
particular for an optimal assignment. -/
theorem half_opt (rows : R → Row V) (x : V → Bool) : (score rows x : ℝ) / 2 ≤ mean rows := by
  have bound : score rows x ≤ ∑ _r : R, (1:ℕ) := by
    exact sum_le_sum (fun i _ => by unfold hit; split <;> omega)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at bound
  rw [exact_mean]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by norm_num)

def pairRow (u v : V) (b : Bool) : Row V := ⟨{u,v},⟨u,by simp⟩,b⟩

omit [Fintype V] in
theorem two_variables (u v : V) (hne : u ≠ v) (b : Bool) (x : V → Bool) :
    hit (pairRow u v b) x = 1 ↔ ((x u).toNat + (x v).toNat) % 2 = b.toNat := by
  simp [hit,pairRow,hne]

end Kleinberg.Randomized.Exercises


