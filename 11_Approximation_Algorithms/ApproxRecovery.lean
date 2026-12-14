import ApproxKnapsack

/-! # Chapter 11. Recovering a scaled-optimal subset and proving the approximation

The table stores a weight and a persistent list of selected items per cell.
A chosen target is the largest affordable one. This connects the executable
algorithm with the value-indexed recurrence and the rounding theorem.
-/
namespace Kleinberg.Scaling
variable {I : Type} (w v : I → ℕ) (W R : ℕ)

def chooseItem (i : I) (skip take : ℕ × List I) :=
  if skip.1 ≤ w i + take.1 then skip else (w i + take.1, i :: take.2)

def traces : List I → Array (ℕ × List I)
  | [] => (Array.range (R+1)).map fun r => (if r = 0 then 0 else W+1, [])
  | i :: xs =>
    let prev := traces xs
    (Array.range (R+1)).map fun r => chooseItem w i
      (prev[r]?.getD (W+1,[])) (prev[r - v i]?.getD (W+1,[]))

def cell (xs : List I) (r : ℕ) := (traces w v W R xs)[r]?.getD (W+1,[])

theorem trace_correct (xs : List I) (r : ℕ) (hr : r ≤ R) :
    let a := cell w v W R xs r
    a.1 = minimum w v (W+1) xs r ∧
    (a.1 ≤ W → a.2.Sublist xs ∧ total w a.2 = a.1 ∧ r ≤ total v a.2) := by
  induction xs generalizing r with
  | nil =>
    by_cases zero : r = 0 <;>
      simp [cell, traces, minimum, Nat.lt_succ_of_le hr, zero, total]
  | cons i xs ih =>
    let s := cell w v W R xs r
    let t := cell w v W R xs (r-v i)
    have step : cell w v W R (i :: xs) r = chooseItem w i s t := by
      simp only [cell,traces,Array.getElem?_map,Array.getElem?_range,
        if_pos (Nat.lt_succ_of_le hr),Option.map_some,Option.getD_some]
      rfl
    obtain ⟨eqs,vs⟩ := ih r hr
    obtain ⟨eqt,vt⟩ := ih (r-v i) (by omega)
    rw [step, minimum, ← eqs, ← eqt]
    by_cases skip : s.1 ≤ w i + t.1
    · rw [chooseItem,if_pos skip,min_eq_left skip]
      refine ⟨rfl,fun le => ?_⟩
      obtain ⟨sub,wt,val⟩ := vs le
      exact ⟨sub.cons i,wt,val⟩
    · rw [chooseItem,if_neg skip,min_eq_right (le_of_not_ge skip)]
      refine ⟨rfl,fun le => ?_⟩
      change w i + t.1 ≤ W at le
      obtain ⟨sub,wt,val⟩ := vt (show t.1 ≤ W by omega)
      exact ⟨sub.cons₂ i,congrArg (w i + ·) wt, show r ≤ v i + total v t.2 by
        change r - v i ≤ total v t.2 at val
        omega⟩

/-- The scan captures the completed table once. -/
def recover (xs : List I) :=
  let a := traces w v W R xs
  let possible := (List.range (R+1)).filter fun r => decide ((a[r]?.getD (W+1,[])).1 ≤ W)
  let r := (possible.argmax id).getD 0
  (a[r]?.getD (W+1,[])).2

theorem feasible_iff (xs : List I) (r : ℕ) (hr : r ≤ R) :
    (cell w v W R xs r).1 ≤ W ↔
      ∃ ys, ys.Sublist xs ∧ total w ys ≤ W ∧ r ≤ total v ys := by
  rw [(trace_correct w v W R xs r hr).1]
  exact minimum_iff w v _ xs r W (Nat.lt_succ_self _)

theorem recovery (xs : List I) (cap : ∀ ys, ys.Sublist xs → total v ys ≤ R) :
    let out := recover w v W R xs
    (out.Sublist xs ∧ total w out ≤ W) ∧
      ∀ ys, ys.Sublist xs → total w ys ≤ W → total v ys ≤ total v out := by
  let possible := (List.range (R+1)).filter fun r => decide ((cell w v W R xs r).1 ≤ W)
  have mem (r) : r ∈ possible ↔ r ≤ R ∧ (cell w v W R xs r).1 ≤ W := by
    simp [possible, Nat.lt_succ_iff]
  have zero : 0 ∈ possible := (mem 0).mpr ⟨Nat.zero_le _,
    (feasible_iff w v W R xs _ (Nat.zero_le _)).mpr ⟨[],by simp, Nat.zero_le _,Nat.zero_le _⟩⟩
  let r := (possible.argmax id).getD 0
  have hr : r ∈ possible.argmax id := by
    unfold r
    cases eq : possible.argmax id with
    | none =>
      rw [List.argmax_eq_none.mp eq] at zero
      contradiction
    | some a => rfl
  obtain ⟨bound,le⟩ := (mem r).mp (List.argmax_mem hr)
  obtain ⟨sub,wt,val⟩ := (trace_correct w v W R xs r bound).2 le
  refine ⟨⟨sub,wt.trans_le le⟩,fun ys hs hw => ?_⟩
  have ok := (feasible_iff w v W R xs _ (cap ys hs)).mpr ⟨ys,hs,hw,le_rfl⟩
  have h := List.le_of_mem_argmax ((mem _).mpr ⟨cap ys hs,ok⟩) hr
  exact le_trans h val

theorem total_le (ys : List I) (b : ℕ) (ub : ∀ i ∈ ys, v i ≤ b) :
    total v ys ≤ ys.length * b := by
  induction ys with
  | nil => simp [total]
  | cons i ys ih =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp ub
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact add_le_add small (ih rest)

/-- End-to-end bound with k = 1/ε, b = peak/(2nk), and R = 2n²k.
A zero-valued instance needs no scaling. Every feasible subset has value zero. -/
theorem knapsack (u : I → ℚ) (xs : List I) (k : ℕ) (hk : 0 < k)
    (nn : ∀ i, 0 ≤ u i) (peak : I) (mem : peak ∈ xs) (pos : 0 < u peak)
    (upper : ∀ i ∈ xs, u i ≤ u peak) (fits : w peak ≤ W) :
    let b := u peak / (2 * xs.length * k : ℚ)
    let out := recover w (scaled b ∘ u) W (xs.length * (2 * xs.length * k)) xs
    (out.Sublist xs ∧ total w out ≤ W) ∧
      ∀ ys, ys.Sublist xs → total w ys ≤ W → value u ys ≤ (1 + 1/(k:ℚ)) * value u out := by
  intro b out
  have len := List.length_pos_of_mem mem
  have hb : 0 < b := by unfold b; positivity
  have step : u peak = 2 * xs.length * k * b := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
  have cap (ys : List I) (hs : ys.Sublist xs) :
      total (scaled b ∘ u) ys ≤ xs.length * (2 * xs.length * k) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hs.length_le)
    exact total_le _ _ _ (fun i hi => scaled_bound _ _ hb step (upper i (hs.subset hi)))
  obtain ⟨valid,best⟩ := recovery w _ W _ xs cap
  have small : 1 / (k:ℚ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hk
  have eq : 2 * xs.length * b = (1/(k:ℚ)) * u peak := by
    conv_rhs => rhs; rw [step]
    field_simp
  exact ⟨valid,(approximation w u W xs out nn peak mem fits hb
    (by positivity : 0 < 1 / (k:ℚ)) small eq valid best).2⟩

end Kleinberg.Scaling

namespace Kleinberg.ShortestFirst
abbrev Interval := ℚ × ℚ

def clash (p q : Interval) := decide (p.1 < q.2 ∧ q.1 < p.2)
def survivors (p : Interval) (xs : List Interval) := xs.filter fun x => !(clash p x)

def select : ℕ → List Interval → List Interval
  | 0, _ => []
  | n+1, xs =>
    match xs.argmin (fun p => p.2 - p.1) with
    | none => []
    | some p => p :: select n (survivors p xs)

theorem split_length (p : Interval) (xs : List Interval) :
    (survivors p xs).length + (xs.filter (clash p)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold survivors at *
    cases e : clash p x <;> simp [e] <;> omega

/-- Each iteration charges at most two surviving competing intervals to
its chosen interval. A competing list can be any chronological schedule. -/
theorem select_spec (n : ℕ) (xs : List Interval) (budget : xs.length ≤ n)
    (pos : ∀ p ∈ xs, p.1 < p.2) :
    select n xs ⊆ xs ∧ (select n xs).Pairwise (fun p q => clash p q = false) ∧
    ∀ ys, ys ⊆ xs → ys.Pairwise (fun i j => i.2 ≤ j.1) →
      ys.length ≤ 2 * (select n xs).length := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = [] := by simpa using budget
    simp [eq,select]
  | succ n ih =>
    rw [select]
    cases eq : xs.argmin (fun p => p.2 - p.1) with
    | none => simp [List.argmin_eq_none.mp eq]
    | some p =>
      have mem := List.argmin_mem (Option.mem_def.mpr eq)
      have h : p ∈ xs.filter (clash p) :=
        List.mem_filter.mpr ⟨mem,decide_eq_true ⟨pos p mem,pos p mem⟩⟩
      have count := split_length p xs
      have one := List.length_pos_of_mem h
      obtain ⟨sub,valid,compare⟩ := ih (survivors p xs) (by omega)
        (fun q hq => pos q (List.mem_filter.mp hq).1)
      change p :: select n (survivors p xs) ⊆ xs ∧ _
      refine ⟨List.cons_subset.mpr ⟨mem,fun q hq => (List.mem_filter.mp (sub hq)).1⟩,
        List.pairwise_cons.mpr ⟨fun q hq => ?_,valid⟩,fun ys hs order => ?_⟩
      · simpa using (List.mem_filter.mp (sub hq)).2
      · have bound := conflict_bound p.1 p.2 (ys.filter (clash p))
          (order.sublist (List.filter_sublist)) (fun q hq => of_decide_eq_true
            (List.mem_filter.mp hq).2) (fun q hq =>
              List.le_of_mem_argmin (hs (List.mem_filter.mp hq).1) (Option.mem_def.mpr eq))
        have le := compare (survivors p ys) (fun q hq =>
          List.mem_filter.mpr ⟨hs (List.mem_filter.mp hq).1,(List.mem_filter.mp hq).2⟩)
          (order.sublist List.filter_sublist)
        have split := split_length p ys
        change ys.length ≤ 2 * (p :: select n (survivors p xs)).length
        rw [List.length_cons]
        omega

theorem two_approximation (xs ys : List Interval) (pos : ∀ p ∈ xs, p.1 < p.2)
    (sub : ys ⊆ xs) (order : ys.Pairwise (fun i j => i.2 ≤ j.1)) :
    ys.length ≤ 2 * (select xs.length xs).length :=
  (select_spec xs.length xs le_rfl pos).2.2 ys sub order

end Kleinberg.ShortestFirst
