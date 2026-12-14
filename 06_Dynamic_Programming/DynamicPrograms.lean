import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Order.Group.Basic

/-!
# Chapter 6, §§6.1–6.4 and solved exercise 1

Table entries carry a solution as a persistent list, sharing its tail with a
previous entry. Thus recording a decision uses at most one new list cell.
The operation counts below count DP entries and traceback decisions.
-/
namespace Kleinberg.Dynamic

/-- Fill one new array entry per step. The callback can read all older entries. -/
def table {α : Type} (base : α) (step : Nat → (Nat → α) → α) : Nat → Array α
  | 0 => #[base]
  | n + 1 =>
    let a := table base step n
    a.push (step n fun j => a[j]?.getD base)

theorem table_size {α : Type} (base : α) (step : Nat → (Nat → α) → α) (n : Nat) :
    (table base step n).size = n + 1 := by
  induction n <;> simp [table, *]

/-- Induction rule for proving that every stored answer meets its specification. -/
theorem table_spec {α : Type} (base : α) (step : Nat → (Nat → α) → α)
    (P : Nat → α → Prop) (h0 : P 0 base)
    (hs : ∀ i m, (∀ j, j ≤ i → P j (m j)) → P (i+1) (step i m))
    (n j : Nat) (hj : j ≤ n) : P j ((table base step n)[j]?.getD base) := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact h0
  | succ n ih =>
    rw [table, Array.getElem?_push, table_size]
    split
    · rename_i h
      subst j
      exact hs _ _ ih
    · exact ih j (by omega)

variable {V : Type} [LinearOrder V] [AddCommMonoid V] [IsOrderedAddMonoid V]

namespace Weighted

/-- Zero-based jobs in nondecreasing finish order. The precomputed predecessor
p i is the number of earlier jobs finishing by the start of job i. -/
structure Input (T V : Type) [LinearOrder T] where
  start : Nat → T
  finish : Nat → T
  value : Nat → V
  p : Nat → Nat
  bound : ∀ i, p i ≤ i
  cutoff : ∀ i j, j < p i ↔ j < i ∧ finish j ≤ start i

variable {T : Type} [LinearOrder T] (A : Input T V)

/-- Jobs are listed in reverse chronological order. -/
def Valid (n : Nat) (xs : List Nat) :=
  (∀ i ∈ xs, i < n) ∧ xs.Pairwise (fun i j => j < i ∧ A.finish j ≤ A.start i)

def score : List Nat → V
  | [] => 0
  | x :: xs => A.value x + score xs

omit [IsOrderedAddMonoid V] [LinearOrder V] [AddCommMonoid V] in
theorem take_iff (i : Nat) (xs : List Nat) :
    Valid A (i+1) (i :: xs) ↔ Valid A (A.p i) xs := by
  simp only [Valid, List.pairwise_cons]
  refine ⟨fun h => ⟨fun j hj => (A.cutoff i j).mpr (h.2.1 j hj), h.2.2⟩,
    fun h => ⟨?_, fun j hj => (A.cutoff i j).mp (h.1 j hj), h.2⟩⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | m
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt ((A.cutoff i j).mp (h.1 j m)).1

omit [IsOrderedAddMonoid V] [LinearOrder V] [AddCommMonoid V] in
theorem skip_or_take (i : Nat) (xs : List Nat) (h : Valid A (i+1) xs) :
    Valid A i xs ∨ ∃ ys, xs = i :: ys ∧ Valid A (A.p i) ys := by
  cases xs with
  | nil => exact Or.inl ⟨by simp, List.Pairwise.nil⟩
  | cons j ys =>
    by_cases eq : j = i
    · subst j
      exact Or.inr ⟨_, rfl, (take_iff A _ _).mp h⟩
    have le := h.1 j List.mem_cons_self
    refine Or.inl ⟨?_, h.2⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | m
    · omega
    · have lt := (List.pairwise_cons.mp h.2).1 k m
      omega

def Best (n : Nat) (r : V × List Nat) :=
  Valid A n r.2 ∧ score A r.2 = r.1 ∧ ∀ xs, Valid A n xs → score A xs ≤ r.1

def step (i : Nat) (m : Nat → V × List Nat) :=
  let b := A.value i + (m (A.p i)).1
  if (m i).1 ≤ b then (b, i :: (m (A.p i)).2) else m i

def solve (n : Nat) := (table (0, []) (step A) n)[n]?.getD (0, [])

omit [IsOrderedAddMonoid V] in
theorem recurrence (i : Nat) (m : Nat → V × List Nat) :
    (step A i m).1 = max (A.value i + (m (A.p i)).1) (m i).1 := by
  simp only [step]
  split
  · rename_i h
    exact (max_eq_left h).symm
  · rename_i h
    exact (max_eq_right (le_of_not_ge h)).symm

/-- (6.1), (6.3)–(6.5) Iterative evaluation and recovery of an optimal schedule. -/
theorem correct (n : Nat) : Best A n (solve A n) := by
  apply table_spec _ _ (Best A) _ _ _ _ le_rfl
  · refine ⟨⟨by simp, List.Pairwise.nil⟩, rfl, ?_⟩
    intro xs hx
    cases xs with
    | nil => exact le_rfl
    | cons i xs => exact False.elim (Nat.not_lt_zero _ (hx.1 _ List.mem_cons_self))
  · intro i m ih
    obtain ⟨vs, es, bs⟩ := ih i le_rfl
    obtain ⟨vt, et, bt⟩ := ih (A.p i) (A.bound i)
    refine ⟨?_, ?_, ?_⟩
    · simp only [step]
      split
      · exact (take_iff A i _).mpr vt
      · exact ⟨fun j hj => Nat.lt_succ_of_lt (vs.1 _ hj), vs.2⟩
    · simp only [step]
      split
      · exact congrArg (A.value i + ·) et
      · exact es
    · intro xs hx
      rw [recurrence]
      rcases skip_or_take A i xs hx with h | ⟨ys, rfl, h⟩
      · exact le_trans (bs _ h) (le_max_right _ _)
      · exact le_trans (add_le_add_left (bt _ h) _) (le_max_left _ _)

/-- (6.1) As an equality about optimal values, independent of the stored trace. -/
theorem bellman (i : Nat) :
    (solve A (i+1)).1 = max (A.value i + (solve A (A.p i)).1) (solve A i).1 := by
  obtain ⟨vs, es, bs⟩ := correct A i
  obtain ⟨vt, et, bt⟩ := correct A (A.p i)
  obtain ⟨vo, eo, bo⟩ := correct A (i+1)
  apply le_antisymm
  · rw [← eo]
    rcases skip_or_take A i _ vo with h | ⟨ys, eq, h⟩
    · exact le_trans (bs _ h) (le_max_right _ _)
    · rw [eq, score]
      exact le_trans (add_le_add_left (bt _ h) _) (le_max_left _ _)
  · apply max_le
    · rw [← et]
      exact bo _ ((take_iff A i _).mpr vt)
    · rw [← es]
      exact bo _ ⟨fun j hj => Nat.lt_succ_of_lt (vs.1 j hj), vs.2⟩

/-- (6.2) Ties suffice for membership in some optimal schedule. -/
theorem member_iff (i : Nat) :
    (∃ xs, Valid A (i+1) xs ∧ i ∈ xs ∧ score A xs = (solve A (i+1)).1) ↔
      (solve A i).1 ≤ A.value i + (solve A (A.p i)).1 := by
  obtain ⟨vt, et, bt⟩ := correct A (A.p i)
  rw [bellman]
  constructor
  · rintro ⟨xs, valid, mem, eq⟩
    rcases skip_or_take A i _ valid with h | ⟨ys, rfl, h⟩
    · exact False.elim (Nat.lt_irrefl _ (h.1 _ mem))
    · apply le_trans (le_max_right _ _)
      rw [← eq, score]
      exact add_le_add_left (bt _ h) _
  · intro h
    refine ⟨_, (take_iff A i _).mpr vt, List.mem_cons_self, ?_⟩
    rw [score, et, max_eq_left h]

end Weighted


namespace Segments

/- A list of boundaries in decreasing order. Every block [i,j) is nonempty.
For least squares use c i j = error i j + C. For (6.37) use the minimum
alignment cost of [i,j) with a single dictionary entry. In both applications
the block-cost table is supplied as input. -/
variable (c : Nat → Nat → V)

def Partition : Nat → List Nat → Prop
  | j, [] => j = 0
  | j, i :: xs => i < j ∧ Partition i xs

def cost : Nat → List Nat → V
  | _, [] => 0
  | j, i :: xs => c i j + cost i xs

def Best (j : Nat) (r : V × List Nat) :=
  Partition j r.2 ∧ cost c j r.2 = r.1 ∧ ∀ xs, Partition j xs → r.1 ≤ cost c j xs

def lastStart (j : Nat) (m : Nat → V × List Nat) :=
  ((List.range (j+1)).argmin (fun i => c i (j+1) + (m i).1)).getD 0

def step (j : Nat) (m : Nat → V × List Nat) :=
  let i := lastStart c j m
  (c i (j+1) + (m i).1, i :: (m i).2)

def solve (n : Nat) := (table (0, []) (step c) n)[n]?.getD (0, [])

omit [IsOrderedAddMonoid V] in
theorem minimum (j : Nat) (m : Nat → V × List Nat) :
    let i := lastStart c j m
    i ≤ j ∧ ∀ k, k ≤ j → c i (j+1) + (m i).1 ≤ c k (j+1) + (m k).1 := by
  unfold lastStart
  cases eq : (List.range (j+1)).argmin (fun i => c i (j+1) + (m i).1) with
  | none => have := List.argmin_eq_none.mp eq; simp at this
  | some i =>
    have h := Option.mem_def.mpr eq
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp (List.argmin_mem h)),
      fun _ hk => List.le_of_mem_argmin (List.mem_range.mpr (Nat.lt_succ_of_le hk)) h⟩

theorem correct (n : Nat) : Best c n (solve c n) := by
  apply table_spec _ _ (Best c) _ _ _ _ le_rfl
  · refine ⟨rfl, rfl, ?_⟩
    intro xs hx
    cases xs with
    | nil => exact le_rfl
    | cons i xs => exact False.elim (Nat.not_lt_zero i hx.1)
  · intro j m ih
    obtain ⟨le, minimal⟩ := minimum c j m
    obtain ⟨valid, eq, _⟩ := ih _ le
    refine ⟨⟨Nat.lt_succ_of_le le, valid⟩, congrArg (_ + ·) eq, ?_⟩
    intro xs hx
    cases xs with
    | nil => simp [Partition] at hx
    | cons k ys =>
      have bound := Nat.le_of_lt_succ hx.1
      exact le_trans (minimal k bound) (add_le_add_left ((ih k bound).2.2 _ hx.2) _)

/-- (6.6), (6.7), (6.37) Each candidate bounds the optimum. Equality holds
exactly for the boundaries occurring last in some optimal partition. -/
theorem bellman (j i : Nat) (lt : i < j) :
    (solve c j).1 ≤ c i j + (solve c i).1 ∧
    ((solve c j).1 = c i j + (solve c i).1 ↔
      ∃ xs, Partition j (i :: xs) ∧ cost c j (i :: xs) = (solve c j).1) := by
  obtain ⟨vi, ei, bi⟩ := correct c i
  have le := (correct c j).2.2 (i :: _) ⟨lt, vi⟩
  rw [cost, ei] at le
  refine ⟨le, fun h => ⟨_, ⟨lt, vi⟩, ?_⟩, ?_⟩
  · rw [cost, ei, h]
  · rintro ⟨xs, valid, eq⟩
    apply le_antisymm le
    rw [← eq, cost]
    exact add_le_add_left (bi _ valid.2) _

theorem attained (j : Nat) : ∃ i, i < j+1 ∧
    (solve c (j+1)).1 = c i (j+1) + (solve c i).1 := by
  obtain ⟨v,e,_⟩ := correct c (j+1)
  cases eq : (solve c (j+1)).2 with
  | nil => simp [eq, Partition] at v
  | cons i xs =>
    rw [eq] at v e
    exact ⟨i, v.1, (bellman c _ _ v.1).2.mpr ⟨xs,v,e⟩⟩

end Segments


namespace Knapsack

variable {I : Type} (w v : I → Nat)

/-- Items are distinguished by position. Subsequences encode 0–1 choices. -/
def total (f : I → Nat) (xs : List I) := (xs.map f).sum

def Best (xs : List I) (b : Nat) (r : Nat × List I) :=
  r.2.Sublist xs ∧ total w r.2 ≤ b ∧ total v r.2 = r.1 ∧
  ∀ ys, ys.Sublist xs → total w ys ≤ b → total v ys ≤ r.1

def choice (i : I) (b : Nat) (m : Nat → Nat × List I) :=
  if w i ≤ b ∧ (m b).1 ≤ v i + (m (b - w i)).1 then
    (v i + (m (b - w i)).1, i :: (m (b - w i)).2)
  else m b

/-- (6.11), with (6.8) obtained by setting v = w. -/
theorem recurrence (i : I) (b : Nat) (m : Nat → Nat × List I) :
    (choice w v i b m).1 = if b < w i then (m b).1
      else max (m b).1 (v i + (m (b - w i)).1) := by
  unfold choice
  simp only [Nat.max_def]
  split_ifs <;> omega

theorem step_best (xs : List I) (i : I) (b : Nat) (m : Nat → Nat × List I)
    (ih : ∀ k, k ≤ b → Best w v xs k (m k)) : Best w v (i :: xs) b (choice w v i b m) := by
  obtain ⟨vs, ws, es, bs⟩ := ih b le_rfl
  obtain ⟨vt, wt, et, bt⟩ := ih (b - w i) (Nat.sub_le _ _)
  have above : ∀ ys, ys.Sublist (i :: xs) → total w ys ≤ b →
      total v ys ≤ (choice w v i b m).1 := by
    intro ys sub cost
    rw [recurrence]
    rcases List.sublist_cons_iff.mp sub with s | ⟨zs, rfl, s⟩
    · have h := bs ys s cost
      split <;> omega
    · change w i + total w zs ≤ b at cost
      change v i + total v zs ≤ _
      have h := bt zs s (by omega)
      split <;> omega
  unfold choice at *
  split <;> rename_i h
  · exact ⟨vt.cons₂ _, show w i + total w _ ≤ b by omega, congrArg (v i + ·) et, by
      simpa only [if_pos h] using above⟩
  · exact ⟨vs.cons _, ws, es, by simpa only [if_neg h] using above⟩

/-- Only one previous row is needed. A cell stores a value and a shared
backpointer list, so no search is needed when tracing the chosen items. -/
def row (W : Nat) : List I → Array (Nat × List I)
  | [] => Array.replicate (W+1) (0, [])
  | i :: xs =>
    let prev := row W xs
    (Array.range (W+1)).map fun b => choice w v i b fun k => prev[k]?.getD (0, [])

def solve (W : Nat) (xs : List I) := (row w v W xs)[W]?.getD (0, [])

theorem row_best (W : Nat) (xs : List I) (b : Nat) (hb : b ≤ W) :
    Best w v xs b ((row w v W xs)[b]?.getD (0, [])) := by
  induction xs generalizing b with
  | nil =>
    simp [row, Nat.lt_succ_of_le hb, Best, total]
  | cons i xs ih =>
    simp only [row, Array.getElem?_map, Array.getElem?_range, if_pos (Nat.lt_succ_of_le hb)]
    exact step_best w v xs i b _ fun k hk => ih k (le_trans hk hb)

/-- (6.12) Exact knapsack solution. -/
theorem correct (W : Nat) (xs : List I) : Best w v xs W (solve w v W xs) :=
  row_best w v W xs W le_rfl

/-- (6.9), (6.10) The recovered subset maximizes total weight subject to the budget. -/
theorem subset_sum (W : Nat) (xs : List I) :
    Best w w xs W (solve w w W xs) ∧ (solve w w W xs).2.length ≤ xs.length :=
  ⟨correct w w W xs, (correct w w W xs).1.length_le⟩

def updates (W : Nat) : List I → Nat
  | [] => 0
  | _ :: xs => (Array.range (W+1)).size + updates W xs

theorem update_count (W : Nat) (xs : List I) :
    updates W xs = xs.length * (W+1) := by
  induction xs with
  | nil => simp [updates]
  | cons i xs ih => simp [updates, ih, Nat.succ_mul, Nat.add_comm]

end Knapsack
end Kleinberg.Dynamic
