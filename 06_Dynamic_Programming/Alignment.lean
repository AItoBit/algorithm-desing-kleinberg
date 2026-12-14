import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §§6.6–6.7. Alignment and Hirschberg's splitting rule

A grid path consumes the next symbol of X, of Y, or of both. Its steps are
exactly the columns of a gapped alignment, excluding gap-gap columns.
The alignment costs are nonnegative integers. Zero gap cost is also allowed.
-/

namespace Kleinberg.Alignment

/-- (6.14)–(6.15) In an order-preserving partial matching, the last positions
cannot both be covered by distinct pairs. -/
theorem last_positions {m n : ℕ} (M : ℕ → ℕ → Prop)
    (bounds : ∀ i j, M i j → i ≤ m ∧ j ≤ n)
    (ordered : ∀ i j i' j', M i j → M i' j' → i < i' → j < j') :
    M m n ∨ (∀ j, ¬ M m j) ∨ (∀ i, ¬ M i n) := by
  by_cases pair : M m n
  · exact .inl pair
  by_cases row : ∃ j, M m j
  · obtain ⟨j,hj⟩ := row
    right; right
    intro i hi
    have bi := bounds _ _ hi
    have bj := bounds _ _ hj
    have ne : i ≠ m := fun e => pair (e ▸ hi)
    have := ordered _ _ _ _ hi hj (by omega)
    omega
  · exact .inr (.inl (fun j h => row ⟨j,h⟩))

variable {α : Type} (gap : ℕ) (cost : α → α → ℕ)

inductive Path : List α → List α → ℕ → Prop
  | empty : Path [] [] 0
  | down {x xs ys d} : Path xs ys d → Path (x :: xs) ys (gap + d)
  | right {y xs ys d} : Path xs ys d → Path xs (y :: ys) (gap + d)
  | diagonal {x y xs ys d} : Path xs ys d → Path (x :: xs) (y :: ys) (cost x y + d)

/-- (6.18) Backward recurrence on the remaining suffixes. -/
def opt : List α → List α → ℕ
  | [], ys => ys.length * gap
  | x :: xs, [] => (xs.length + 1) * gap
  | x :: xs, y :: ys =>
    min (cost x y + opt xs ys)
      (min (gap + opt xs (y :: ys)) (gap + opt (x :: xs) ys))
termination_by xs ys => xs.length + ys.length

variable {xs ys us vs : List α} {d e : ℕ}

theorem gap_left (ys : List α) : Path gap cost [] ys (ys.length * gap) := by
  induction ys with
  | nil => simp; exact .empty
  | cons y ys ih => rw [List.length_cons, Nat.succ_mul, Nat.add_comm]; exact .right ih

theorem gap_right (xs : List α) : Path gap cost xs [] (xs.length * gap) := by
  induction xs with
  | nil => simp; exact .empty
  | cons x xs ih => rw [List.length_cons, Nat.succ_mul, Nat.add_comm]; exact .down ih

private theorem choose {P : ℕ → Prop} {a b} (ha : P a) (hb : P b) :
    P (min a b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; exact ha
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hb

theorem attained (xs ys : List α) : Path gap cost xs ys (opt gap cost xs ys) := by
  induction xs, ys using opt.induct with
  | case1 ys => rw [opt]; exact gap_left _ _ _
  | case2 x xs => rw [opt]; exact gap_right _ _ _
  | case3 x xs y ys diag down right =>
    rw [opt]
    exact choose (.diagonal diag) (choose (.down down) (.right right))

theorem lower (h : Path gap cost xs ys d) : opt gap cost xs ys ≤ d := by
  induction h with
  | empty => simp [opt]
  | @down x xs ys d _ ih =>
    cases ys with
    | nil =>
      have base : opt gap cost xs [] = xs.length * gap := by cases xs <;> simp [opt]
      rw [base] at ih
      rw [opt, Nat.add_mul, Nat.one_mul]
      omega
    | cons y ys => rw [opt]; omega
  | @right y xs ys d _ ih =>
    cases xs with
    | nil => rw [opt] at ih; rw [opt, List.length_cons, Nat.succ_mul]; omega
    | cons x xs => rw [opt]; omega
  | diagonal _ ih => rw [opt]; omega

/-- (6.17) The recurrence computes the shortest grid path cost. -/
theorem shortest (xs ys : List α) :
    Path gap cost xs ys (opt gap cost xs ys) ∧
    ∀ d, Path gap cost xs ys d → opt gap cost xs ys ≤ d :=
  ⟨attained _ _ _ _, fun _ h => lower _ _ h⟩

theorem append (a : Path gap cost xs ys d) (b : Path gap cost us vs e) :
    Path gap cost (xs ++ us) (ys ++ vs) (d + e) := by
  induction a with
  | empty => simpa
  | down _ ih => rw [Nat.add_assoc]; exact .down ih
  | right _ ih => rw [Nat.add_assoc]; exact .right ih
  | diagonal _ ih => rw [Nat.add_assoc]; exact .diagonal ih

theorem reverse_path (a : Path gap cost xs ys d) :
    Path gap cost xs.reverse ys.reverse d := by
  induction a with
  | empty => exact .empty
  | @down x xs ys d _ ih =>
    simpa [Nat.add_comm] using append gap cost ih (gap_right gap cost [x])
  | @right y xs ys d _ ih =>
    simpa [Nat.add_comm] using append gap cost ih (gap_left gap cost [y])
  | @diagonal x y xs ys d _ ih =>
    have step : Path gap cost [x] [y] (cost x y + 0) := .diagonal .empty
    simpa [Nat.add_comm] using append gap cost ih step

theorem reverse_opt (xs ys : List α) :
    opt gap cost xs.reverse ys.reverse = opt gap cost xs ys := by
  apply Nat.le_antisymm
  · exact lower _ _ (reverse_path _ _ (attained _ _ _ _))
  · simpa using lower gap cost (reverse_path _ _ (attained gap cost xs.reverse ys.reverse))

/-- (6.16) Forward recurrence and the diagonal optimality test. -/
theorem last_recurrence (x y : α) (xs ys : List α) :
    opt gap cost (xs ++ [x]) (ys ++ [y]) =
      min (cost x y + opt gap cost xs ys)
        (min (gap + opt gap cost xs (ys ++ [y]))
             (gap + opt gap cost (xs ++ [x]) ys)) := by
  rw [← reverse_opt, ← reverse_opt gap cost xs ys, ← reverse_opt gap cost xs (ys ++ [y]),
    ← reverse_opt gap cost (xs ++ [x]) ys]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]
  rw [opt]

theorem diagonal_optimal (x y : α) (xs ys : List α) :
    (∃ d, Path gap cost xs ys d ∧ cost x y + d = opt gap cost (xs ++ [x]) (ys ++ [y])) ↔
      cost x y + opt gap cost xs ys = opt gap cost (xs ++ [x]) (ys ++ [y]) := by
  constructor
  · rintro ⟨d,h,he⟩
    have := lower _ _ h
    have := last_recurrence gap cost x y xs ys
    omega
  · exact fun h => ⟨_, attained _ _ _ _, h⟩

/-! ## Rolling columns

Each column stores costs for all suffixes of X, in order, at one suffix of Y.
The transition retains one old column and constructs one new column.
-/

def column : List α → List α → List ℕ
  | [], ys => [opt gap cost [] ys]
  | x :: xs, ys => opt gap cost (x :: xs) ys :: column xs ys

theorem column_length (xs ys : List α) :
    (column gap cost xs ys).length = xs.length + 1 := by
  induction xs <;> simp_all [column]

theorem column_head (xs ys : List α) :
    (column gap cost xs ys).headD 0 = opt gap cost xs ys := by
  cases xs <;> rfl

def advance (y : α) : List α → List ℕ → List ℕ
  | [], old => [gap + old.headD 0]
  | x :: xs, old =>
    let next := advance y xs old.tail
    min (cost x y + old.tail.headD 0)
      (min (gap + next.headD 0) (gap + old.headD 0)) :: next

theorem advance_correct (xs ys : List α) (y : α) :
    advance gap cost y xs (column gap cost xs ys) = column gap cost xs (y :: ys) := by
  induction xs with
  | nil => simp [column, advance, opt, Nat.succ_mul, Nat.add_comm]
  | cons x xs ih =>
    rw [column, column, advance]
    simp only [List.tail_cons, List.headD_cons, ih, column_head]
    rw [opt]

def rolling (xs : List α) : List α → List ℕ
  | [] => column gap cost xs []
  | y :: ys => advance gap cost y xs (rolling xs ys)

theorem rolling_correct (xs ys : List α) :
    rolling gap cost xs ys = column gap cost xs ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [rolling, ih, advance_correct]

theorem rolling_optimum (xs ys : List α) :
    (rolling gap cost xs ys).headD 0 = opt gap cost xs ys ∧
    (rolling gap cost xs ys).length = xs.length + 1 := by
  rw [rolling_correct]
  exact ⟨column_head _ _ _ _, column_length _ _ _ _⟩

/-- A path through a specified vertex is a pair of contiguous subpaths. -/
def Through (xs ys us vs : List α) (d : ℕ) :=
  ∃ a b, Path gap cost xs ys a ∧ Path gap cost us vs b ∧ d = a+b

theorem through_cost (xs ys us vs : List α) :
    let best := opt gap cost xs ys + opt gap cost us vs
    Through gap cost xs ys us vs best ∧ ∀ d, Through gap cost xs ys us vs d → best ≤ d := by
  refine ⟨⟨_, _, attained _ _ _ _, attained _ _ _ _, rfl⟩, ?_⟩
  rintro d ⟨a,b,left,right,rfl⟩
  exact Nat.add_le_add (lower _ _ left) (lower _ _ right)

/-- Every monotone corner-to-corner path visits every column. -/
theorem crosses (p : Path gap cost xs ys d) (cut : ys = us ++ vs) :
    ∃ a b, xs = a ++ b ∧ Through gap cost a us b vs d := by
  induction p generalizing us with
  | empty =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp cut.symm
    exact ⟨[], [], rfl, 0, 0, .empty, .empty, rfl⟩
  | @down x xs ys d _ ih =>
    obtain ⟨a,b,eq,l,r,pl,pr,h⟩ := ih cut
    exact ⟨x :: a,b, by simp [eq], _, _, .down pl, pr, by omega⟩
  | @right y xs ys d tail ih =>
    cases us with
    | nil =>
      simp only [List.nil_append] at cut
      subst vs
      exact ⟨[], xs, rfl, 0, _, .empty, .right tail, by omega⟩
    | cons z zs =>
      obtain ⟨rfl, eq⟩ := List.cons.inj cut
      obtain ⟨a,b,h,l,r,pl,pr,e⟩ := ih eq
      exact ⟨a,b,h, _, _, .right pl, pr, by omega⟩
  | @diagonal x y xs ys d tail ih =>
    cases us with
    | nil =>
      simp only [List.nil_append] at cut
      subst vs
      exact ⟨[], x :: xs, rfl, 0, _, .empty, .diagonal tail, by omega⟩
    | cons z zs =>
      obtain ⟨rfl, eq⟩ := List.cons.inj cut
      obtain ⟨a,b,h,l,r,pl,pr,e⟩ := ih eq
      exact ⟨x :: a,b, by simp [h], _, _, .diagonal pl, pr, by omega⟩

/-- (6.19)–(6.20) Hirschberg's rule. Every minimizer gives an optimal split. -/
theorem hirschberg (a b u v : List α)
    (minimizes : ∀ l r, a ++ b = l ++ r →
      opt gap cost a u + opt gap cost b v ≤ opt gap cost l u + opt gap cost r v) :
    Through gap cost a u b v (opt gap cost (a ++ b) (u ++ v)) := by
  obtain ⟨l,r,h,w⟩ := crosses _ _ (attained gap cost (a ++ b) (u ++ v)) rfl
    (us := u) (vs := v)
  have lo := Nat.le_trans (minimizes l r h) ((through_cost _ _ _ _ _ _).2 _ w)
  have hi := lower gap cost (append _ _ (attained gap cost a u) (attained gap cost b v))
  exact ⟨_, _, attained _ _ _ _, attained _ _ _ _, Nat.le_antisymm hi lo⟩

/-- (6.21) A rounded split may cost up to two thirds of the parent area.
The linear term pays for one-dimensional base cases, including empty inputs. -/
theorem hirschberg_work (T : ℕ → ℕ → ℕ) (c : ℕ)
    (base : ∀ m n, n ≤ 1 → T m n ≤ c * (m+n))
    (step : ∀ m n, 2 ≤ n → ∃ q ≤ m,
      T m n ≤ c*m*n + T q (n/2) + T (m-q) (n-n/2))
    (m n : ℕ) : T m n ≤ 3*c*m*n + c*(m+n) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases small : n ≤ 1
    · exact Nat.le_trans (base m n small) (Nat.le_add_left _ _)
    obtain ⟨q,hq,work⟩ := step m n (by omega)
    have left := ih (n/2) (by omega) q
    have right := ih (n-n/2) (by omega) (m-q)
    have cap : 3*(n - n/2) ≤ 2*n := by omega
    have cmp : n/2 ≤ n - n/2 := by omega
    have area := Nat.mul_le_mul_left (c*m) cap
    have larger := Nat.mul_le_mul_left (3*c*q) cmp
    have sum : q + (m-q) = m := by omega
    have rows : n/2 + (n-n/2) = n := by omega
    have eq1 := congrArg (fun z => 3*c*z*(n-n/2)) sum
    have eq2 := congrArg (fun z => c*z) sum
    have eq3 := congrArg (fun z => c*z) rows
    dsimp at eq1 eq2 eq3
    linarith

end Kleinberg.Alignment
