import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! # Kleinberg & Tardos, §13.7. Randomized closest pair

The cells are half-open in the entire real plane, so no boundary convention
on the unit square is needed. Distances are compared by their squares.
Finite expectations are stated after multiplication by the sample count.
-/

namespace Kleinberg.Randomized.Closest

noncomputable section

abbrev Point := ℝ × ℝ
abbrev Pair := Point × Point
abbrev Cell := ℤ × ℤ

def sq (p q : Point) := (p.1-q.1)^2 + (p.2-q.2)^2
def cost (e : Pair) := sq e.1 e.2
def grid (δ : ℝ) (p : Point) : Cell := (⌊p.1 / (δ/2)⌋, ⌊p.2 / (δ/2)⌋)
def slots (c : Cell) :=
  Finset.Icc (c.1-2) (c.1+2) ×ˢ Finset.Icc (c.2-2) (c.2+2)

variable {p q : Point} {δ : ℝ} {a b : Pair} {P : Finset Point}

theorem slots_card (c : Cell) : (slots c).card = 25 := by
  rw [slots, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have size (i : ℤ) : (i+2+1-(i-2)).toNat = 5 := by omega
  rw [size,size]

private theorem coord (x : ℝ) (pos : 0 < δ) :
    (⌊x / (δ/2)⌋ : ℝ) * (δ/2) ≤ x ∧ x < ((⌊x / (δ/2)⌋ : ℝ) + 1) * (δ/2) :=
  ⟨(le_div_iff₀ (by linarith : 0 < δ/2)).mp (Int.floor_le _),
   (div_lt_iff₀ (by linarith : 0 < δ/2)).mp (Int.lt_floor_add_one _)⟩

private theorem coord_same (x y : ℝ) (pos : 0 < δ)
    (same : ⌊x / (δ/2)⌋ = ⌊y / (δ/2)⌋) : (x-y)^2 ≤ (δ/2)^2 := by
  have hx := coord x pos
  rw [same] at hx
  have hy := coord y pos
  have u : 0 ≤ δ/2 - (x-y) := by linarith
  have v : 0 ≤ δ/2 + (x-y) := by linarith
  nlinarith [mul_nonneg u v]

/-- (13.26) Each cell contains at most one point of a δ-separated prefix. -/
theorem same_cell (pos : 0 < δ) (same : grid δ p = grid δ q) : sq p q < δ^2 := by
  unfold sq
  nlinarith [coord_same p.1 q.1 pos (congrArg Prod.fst same),
    coord_same p.2 q.2 pos (congrArg Prod.snd same)]

private theorem coord_close (x y : ℝ) (pos : 0 < δ)
    (near : (x-y)^2 < δ^2) : ⌊x / (δ/2)⌋ ≤ ⌊y / (δ/2)⌋ + 2 := by
  by_contra! h
  have gap : ⌊y / (δ/2)⌋ + 3 ≤ ⌊x / (δ/2)⌋ := by omega
  have gap' : (⌊y / (δ/2)⌋ : ℝ) + 3 ≤ (⌊x / (δ/2)⌋ : ℝ) := by exact_mod_cast gap
  have far : δ ≤ x-y := by
    linarith [mul_le_mul_of_nonneg_right gap' pos.le, (coord x pos).1, (coord y pos).2]
  nlinarith

/-- (13.27) The five-by-five search contains every strict improvement. -/
theorem nearby (pos : 0 < δ) (near : sq p q < δ^2) : grid δ q ∈ slots (grid δ p) := by
  unfold sq at near
  have one (x y : ℝ) (h : (x-y)^2 < δ^2) :
      ⌊x / (δ/2)⌋ - 2 ≤ ⌊y / (δ/2)⌋ ∧ ⌊y / (δ/2)⌋ ≤ ⌊x / (δ/2)⌋ + 2 :=
    ⟨by have := coord_close x y pos h; omega, coord_close y x pos (by nlinarith)⟩
  simp only [grid, slots, Finset.mem_product, Finset.mem_Icc]
  exact ⟨one _ _ (by linarith [sq_nonneg (p.2-q.2)]),
         one _ _ (by linarith [sq_nonneg (p.1-q.1)])⟩

def Best (P : Finset Point) (a : Pair) :=
  a.1 ∈ P ∧ a.2 ∈ P ∧ a.1 ≠ a.2 ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → cost a ≤ sq x y

def neighbors (δ : ℝ) (P : Finset Point) (p : Point) :=
  P.filter fun q => grid δ q ∈ slots (grid δ p)

theorem at_most_25 (best : Best P a) (pos : 0 < δ) (radius : δ^2 = cost a) (p : Point) :
    (neighbors δ P p).card ≤ 25 := by
  rw [← slots_card (grid δ p)]
  refine Finset.card_le_card_of_injOn (grid δ) (fun _ hx => (Finset.mem_filter.mp hx).2) ?_
  intro x hx y hy same
  by_contra ne
  have lower := best.2.2.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ne
  exact not_lt_of_ge (radius.le.trans lower) (same_cell pos same)

def candidates (δ : ℝ) (P : Finset Point) (p : Point) (a : Pair) :=
  insert a ((neighbors δ P p).image fun q => (p,q))

def Scan (δ : ℝ) (P : Finset Point) (p : Point) (a b : Pair) :=
  b ∈ candidates δ P p a ∧ ∀ e ∈ candidates δ P p a, cost b ≤ cost e

theorem scan_exists (δ : ℝ) (P : Finset Point) (p : Point) (a : Pair) :
    ∃ b, Scan δ P p a b :=
  Finset.exists_min_image _ cost ⟨a,Finset.mem_insert_self _ _⟩

theorem update (best : Best P a) (pos : 0 < δ) (radius : δ^2 = cost a)
    (fresh : p ∉ P) (scan : Scan δ P p a b) : Best (insert p P) b := by
  have old := scan.2 a (Finset.mem_insert_self _ _)
  have improve (q : Point) (hq : q ∈ P) : cost b ≤ sq p q := by
    by_cases close : sq p q < δ^2
    · exact scan.2 (p,q) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,nearby pos close⟩,rfl⟩))
    · exact old.trans (radius ▸ le_of_not_gt close)
  have valid : b.1 ∈ insert p P ∧ b.2 ∈ insert p P ∧ b.1 ≠ b.2 := by
    rcases Finset.mem_insert.mp scan.1 with h | h
    · subst b
      exact ⟨Finset.mem_insert_of_mem best.1, Finset.mem_insert_of_mem best.2.1, best.2.2.1⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    have mem := (Finset.mem_filter.mp hq).1
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem mem, fun e => fresh ((show q = p from e.symm) ▸ mem)⟩
  refine ⟨valid.1,valid.2.1,valid.2.2,?_⟩
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with rfl | oldx
  · exact improve y ((Finset.mem_insert.mp hy).resolve_left (Ne.symm ne))
  rcases Finset.mem_insert.mp hy with rfl | hy
  · rw [show sq x y = sq y x by unfold sq; ring]
    exact improve x oldx
  · exact old.trans (best.2.2.2 x oldx y hy ne)

/-- Prefix traces start with two distinct points. Costs count distance
computations, lookups, and dictionary initializations respectively. -/
inductive Run : Finset Point → Pair → ℕ → ℕ → ℕ → Prop where
  | start {x y} (ne : x ≠ y) : Run {x,y} (x,y) 1 0 1
  | step {P p a b δ d l m} (prev : Run P a d l m) (fresh : p ∉ P)
      (pos : 0 < δ) (radius : δ^2 = cost a) (scan : Scan δ P p a b) :
      Run (insert p P) b (d + (neighbors δ P p).card) (l + (slots (grid δ p)).card)
        (m + if cost b < cost a then 1 else 0)

/-- (13.28) Correctness and deterministic work at every prefix. -/
theorem Run.correct {d l m : ℕ} (run : Run P a d l m) :
    Best P a ∧ d ≤ 25*P.card ∧ l ≤ 25*P.card ∧ m ≤ P.card := by
  induction run with
  | @start x y ne =>
    have card : ({x,y} : Finset Point).card = 2 := by simp [ne]
    refine ⟨⟨by simp,by simp,ne,?_⟩,by omega,by omega,by omega⟩
    intro u hu v hv uv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact (uv rfl).elim | exact le_rfl | (unfold cost sq; simp; linarith)
  | @step _ p _ _ _ _ _ _ _ fresh pos radius scan ih =>
    refine ⟨update ih.1 pos radius fresh scan,?_⟩
    rw [Finset.card_insert_of_notMem fresh,slots_card]
    have := at_most_25 ih.1 pos radius p
    split <;> omega

/-- Deleting a critical point breaks all minimizing pairs, even with ties. -/
def Critical (P : Finset Point) (p : Point) :=
  ∃ a, Best P a ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → x ≠ p → y ≠ p → cost a < sq x y

theorem critical_iff (fresh : p ∉ P) (before : Best P a) (after : Best (insert p P) b) :
    Critical (insert p P) p ↔ cost b < cost a := by
  constructor
  · rintro ⟨e,he,h⟩
    exact lt_of_le_of_lt (after.2.2.2 _ he.1 _ he.2.1 he.2.2.1)
      (h _ (Finset.mem_insert_of_mem before.1) _ (Finset.mem_insert_of_mem before.2.1)
        before.2.2.1 (fun eq => fresh (eq ▸ before.1)) (fun eq => fresh (eq ▸ before.2.1)))
  · intro lt
    refine ⟨b,after,?_⟩
    intro x hx y hy ne nx ny
    exact lt_of_lt_of_le lt (before.2.2.2 _ ((Finset.mem_insert.mp hx).resolve_left nx)
      _ ((Finset.mem_insert.mp hy).resolve_left ny) ne)

theorem endpoint (best : Best P a) (crit : Critical P p) : p = a.1 ∨ p = a.2 := by
  obtain ⟨b,hb,h⟩ := crit
  by_contra! hne
  exact not_lt_of_ge (best.2.2.2 _ hb.1 _ hb.2.1 hb.2.2.1)
    (h _ best.1 _ best.2.1 best.2.2.1 (Ne.symm hne.1) (Ne.symm hne.2))

abbrev Orders (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ} (f : Fin n → Point)

def seen (σ : Orders n) (i : Fin n) :=
  (Finset.Iic i).image fun j => f (σ j)

open scoped Classical in
def flag (σ : Orders n) (i j : Fin n) : ℕ :=
  if 2 ≤ i.val ∧ Critical (seen f σ i) (f (σ j)) then 1 else 0

/-- At most two positions in any given prefix can trigger a rebuild if
placed last. The first two points only initialize the grid. -/
theorem critical_positions (inj : Function.Injective f) (σ : Orders n) (i : Fin n) :
    ∑ j ∈ Finset.Iic i, flag f σ i j ≤ 2 := by
  classical
  unfold flag
  rw [← Finset.card_filter]
  let S := (Finset.Iic i).filter fun j => 2 ≤ i.val ∧ Critical (seen f σ i) (f (σ j))
  change S.card ≤ 2
  by_cases zero : S.card = 0
  · omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨a,best,_⟩ := (Finset.mem_filter.mp hj).2.2
  have bound : S.card ≤ ({a.1,a.2} : Finset Point).card := by
    refine Finset.card_le_card_of_injOn (fun t => f (σ t)) ?_
      (fun _ _ _ _ e => σ.injective (inj e))
    intro t ht
    simpa using endpoint best (Finset.mem_filter.mp ht).2.2
  exact bound.trans ((Finset.card_insert_le _ _).trans (by simp))

def exchange (i j : Fin n) : Orders n ≃ Orders n where
  toFun := fun σ => (Equiv.swap i j).trans σ
  invFun := fun σ => (Equiv.swap i j).trans σ
  left_inv := by intro σ; ext x; simp
  right_inv := by intro σ; ext x; simp

theorem seen_exchange (σ : Orders n) (i j : Fin n) (hj : j ≤ i) :
    seen f (exchange i j σ) i = seen f σ i := by
  have stays (k : Fin n) (hk : k ∈ Finset.Iic i) : Equiv.swap i j k ∈ Finset.Iic i := by
    by_cases ki : k = i
    · simpa [ki] using hj
    by_cases kj : k = j
    · simp [kj]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    exact hk
  ext x
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,stays k hk,rfl⟩
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,stays k hk,by simp [exchange]⟩

theorem equal_chance (i j : Fin n) (hj : j ≤ i) :
    (∑ σ : Orders n, flag f σ i i) = ∑ σ : Orders n, flag f σ i j := by
  rw [← (exchange i j).sum_comp (fun σ => flag f σ i i)]
  apply Finset.sum_congr rfl
  intro σ _
  unfold flag
  rw [seen_exchange f σ i j hj]
  have e : exchange i j σ i = σ j := congrArg σ (Equiv.swap_apply_left i j)
  rw [e]

/-- (13.30) Exact counting over all permutations. The prefix has i.val+1
members, giving probability at most 2/(i.val+1) with zero-based indexing. -/
theorem backward (inj : Function.Injective f) (i : Fin n) :
    (i.val+1) * (∑ σ : Orders n, flag f σ i i) ≤ Fintype.card (Orders n) * 2 := by
  calc
    _ = ∑ _j ∈ Finset.Iic i, ∑ σ : Orders n, flag f σ i i := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Fin.card_Iic]
    _ = ∑ j ∈ Finset.Iic i, ∑ σ : Orders n, flag f σ i j :=
      Finset.sum_congr rfl (fun j hj => equal_chance f i j (Finset.mem_Iic.mp hj))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa using Finset.sum_le_card_nsmul Finset.univ
        (fun σ => ∑ j ∈ Finset.Iic i, flag f σ i j) 2 (fun σ _ => critical_positions f inj σ i)

/-- Charge one insertion per arrival and one full rebuild if required.
For a rebuild that replaces the regular insertion this is an upper bound. -/
def inserts (σ : Orders n) := ∑ i : Fin n, (1 + (i.val+1) * flag f σ i i)

/-- (13.29) Split the insertion charge into arrivals and rebuilding. -/
theorem insert_count (σ : Orders n) :
    inserts f σ = n + ∑ i : Fin n, (i.val+1) * flag f σ i i := by
  simp [inserts,Finset.sum_add_distrib]

/-- (13.31) The uniform mean of the insertion charge is at most 3n. -/
theorem linear_inserts (inj : Function.Injective f) :
    (∑ σ : Orders n, inserts f σ) ≤ Fintype.card (Orders n) * (3*n) := by
  unfold inserts
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin n, Fintype.card (Orders n) * 3 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        smul_eq_mul, Finset.card_univ]
      have := backward f inj i
      omega
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring

section Hashing

variable {H B : Type*} [Fintype H] [DecidableEq B]

/-- A seed encodes all hash choices. Each query in the schedule for a fixed
permutation must use a universal hash, with no independence needed between
different queries. Unused lookup slots can have an empty table. -/
structure Lookup (n : ℕ) (H B : Type*) [Fintype H] [DecidableEq B] where
  table : Finset Cell
  key : Cell
  hash : H → Cell → B
  size : table.card ≤ n
  universal : ∀ x y, x ≠ y →
    n * (∑ h : H, if hash h x = hash h y then 1 else 0) ≤ Fintype.card H

def visits (q : Lookup n H B) (h : H) :=
  ∑ x ∈ q.table, if q.hash h x = q.hash h q.key then 1 else 0

/-- (13.23) applied to a single lookup. Charge the sought key once,
then bound the expected number of other collisions by one. -/
theorem one_lookup (q : Lookup n H B) (pos : 0 < n) :
    (∑ h, visits q h) ≤ Fintype.card H * 2 := by
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold visits
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ q.table, (Fintype.card H + if x = q.key then n * Fintype.card H else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases eq : x = q.key
      · simp [eq]
      · simpa [eq] using q.universal x q.key eq
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq']
      have := Nat.mul_le_mul_right (Fintype.card H) q.size
      split <;> nlinarith

abbrev Schedule (n : ℕ) (H B : Type*) [Fintype H] [DecidableEq B] :=
  Orders n → Fin n × Fin 25 → Lookup n H B

def inspections (Q : Schedule n H B) (σ : Orders n) (h : H) :=
  ∑ t, visits (Q σ t) h

/-- (13.32) First average the hash choices with the order fixed. -/
theorem fixed_order (Q : Schedule n H B) (σ : Orders n) :
    (∑ h, inspections Q σ h) ≤ Fintype.card H * (50*n) := by
  unfold inspections
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _t : Fin n × Fin 25, Fintype.card H * 2 := by
      apply Finset.sum_le_sum
      intro t _
      exact one_lookup _ (Nat.zero_lt_of_lt t.1.isLt)
    _ = _ := by
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      ring

theorem linear_inspections (Q : Schedule n H B) :
    (∑ σ : Orders n, ∑ h, inspections Q σ h) ≤
      Fintype.card (Orders n) * Fintype.card H * (50*n) := by
  rw [Nat.mul_assoc]
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun σ => ∑ h, inspections Q σ h) (Fintype.card H * (50*n))
    (fun σ _ => fixed_order Q σ)

/-- (13.33) One hash per lookup or insertion. Additional charges allow one
unit per arrival and dictionary creation, 25 distance computations per
point, all insertions and every inspection including collisions. -/
theorem expected_work (Q : Schedule n H B) (inj : Function.Injective f) :
    (∑ σ : Orders n, (25*n + inserts f σ)) ≤ Fintype.card (Orders n) * (28*n) ∧
    (∑ σ : Orders n, ∑ h : H, (27*n + inserts f σ + inspections Q σ h)) ≤
      Fintype.card (Orders n) * Fintype.card H * (80*n) := by
  have ins := linear_inserts f inj
  constructor
  · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    nlinarith
  · simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Finset.mul_sum]
    nlinarith [Nat.mul_le_mul_left (Fintype.card H) ins, linear_inspections Q]

end Hashing
end
end Kleinberg.Randomized.Closest
