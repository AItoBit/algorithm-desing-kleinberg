import Alignment

/-! Chapter 6, §6.7. Executable path reconstruction by Hirschberg splitting.
The forward costs are obtained by running the same column algorithm on
reversed inputs. The backward costs use the ordinary suffix column. -/

namespace Kleinberg.Alignment
variable {α : Type} (gap : ℕ) (cost : α → α → ℕ)

/-- Build the empty-side boundary in one pass. -/
def seed : ℕ → List ℕ
  | 0 => [0]
  | i+1 => (i+1)*gap :: seed i

private theorem seed_spec (xs : List α) :
    seed gap xs.length = column gap cost xs [] := by
  induction xs with
  | nil => simp [seed,column,opt]
  | cons x xs ih => simp [seed,column,opt,ih]

/-- Iterative column update. The input is consumed in reverse order. -/
def cols (xs ys : List α) :=
  ys.reverse.foldl (fun old y => advance gap cost y xs old) (seed gap xs.length)

theorem cols_spec (xs ys : List α) : cols gap cost xs ys = rolling gap cost xs ys := by
  induction ys with
  | nil => exact seed_spec _ _ _
  | cons y ys ih =>
    unfold cols at *
    rw [List.reverse_cons,List.foldl_append,ih]
    rfl

private theorem lookup (xs ys : List α) (i : ℕ) (h : i ≤ xs.length) :
    (rolling gap cost xs ys)[i]? = some (opt gap cost (xs.drop i) ys) := by
  rw [rolling_correct]
  induction xs generalizing i with
  | nil => simp at h; simp [h,column]
  | cons x xs ih =>
    cases i with
    | zero => simp [column]
    | succ i =>
      simp only [List.length_cons] at h
      simpa only [column,List.getElem?_cons_succ,List.drop_succ_cons] using ih i (by omega)

def scores (xs u v : List α) : ℕ → ℕ :=
  let fw := (cols gap cost xs.reverse u.reverse).toArray
  let bw := (cols gap cost xs v).toArray
  let m := xs.length
  fun i => fw[m-i]?.getD 0 + bw[i]?.getD 0

theorem scores_spec (xs u v : List α) (i : ℕ) (h : i ≤ xs.length) :
    scores gap cost xs u v i =
      opt gap cost (xs.take i) u + opt gap cost (xs.drop i) v := by
  unfold scores
  simp only [cols_spec,List.getElem?_toArray,lookup gap cost xs v i h,
    lookup gap cost xs.reverse u.reverse (xs.length-i) (by simp),
    ← List.reverse_take,reverse_opt,Option.getD_some]

/-- Search indices 0 through n, keeping the earliest minimum. -/
def argmin (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := argmin f n
    if f (n+1) < f j then n+1 else j

theorem argmin_spec (f : ℕ → ℕ) (n : ℕ) :
    argmin f n ≤ n ∧ ∀ i ≤ n, f (argmin f n) ≤ f i := by
  induction n with
  | zero =>
    rw [argmin]
    exact ⟨le_rfl,fun i hi => by rw [show i = 0 by omega]⟩
  | succ n ih =>
    rw [argmin]
    have e (i) (hi : i ≤ n+1) : i = n+1 ∨ f (argmin f n) ≤ f i := by
      by_cases h : i = n+1
      · exact .inl h
      exact .inr (ih.2 _ (by omega))
    split
    · refine ⟨le_rfl,fun i hi => ?_⟩
      rcases e i hi with rfl | h <;> omega
    refine ⟨by omega,fun i hi => ?_⟩
    rcases e i hi with rfl | h <;> omega

/-- An executable split coordinate, using two arrays of m+1 costs. -/
def midpoint (xs u v : List α) := argmin (scores gap cost xs u v) xs.length

theorem midpoint_spec (xs u v : List α) :
    let i := midpoint gap cost xs u v
    opt gap cost xs (u ++ v) =
      opt gap cost (xs.take i) u + opt gap cost (xs.drop i) v := by
  simp only [midpoint]
  let i := argmin (scores gap cost xs u v) xs.length
  obtain ⟨hi,best⟩ := argmin_spec (scores gap cost xs u v) xs.length
  rw [← scores_spec _ _ _ _ _ _ hi]
  obtain ⟨l,r,eq,h⟩ := crosses gap cost (attained gap cost xs (u ++ v)) rfl (us := u) (vs := v)
  have hl : l.length ≤ xs.length := by rw [eq,List.length_append]; omega
  have b := best _ hl
  rw [scores_spec _ _ _ _ _ _ hl] at b
  rw [show xs.take l.length = l by rw [eq,List.take_left],
    show xs.drop l.length = r by rw [eq,List.drop_left]] at b
  apply Nat.le_antisymm
  · rw [scores_spec _ _ _ _ _ _ hi]
    have a := lower gap cost (append gap cost (attained gap cost (xs.take i) u)
      (attained gap cost (xs.drop i) v))
    rw [List.take_append_drop] at a
    exact a
  exact b.trans ((through_cost _ _ _ _ _ _).2 _ h)

inductive Move where
  | down | right | diagonal
  deriving Repr, DecidableEq

/-- A trace consumes the entire input, with no gap-gap columns. -/
inductive Trace : List α → List α → List Move → ℕ → Prop where
  | empty : Trace [] [] [] 0
  | down {x xs ys d p} : Trace xs ys p d → Trace (x::xs) ys (.down::p) (gap+d)
  | right {y xs ys d p} : Trace xs ys p d → Trace xs (y::ys) (.right::p) (gap+d)
  | diagonal {x y xs ys d p} : Trace xs ys p d →
      Trace (x::xs) (y::ys) (.diagonal::p) (cost x y+d)

theorem trace_append {xs ys us vs : List α} {p q : List Move} {a b : ℕ}
    (h : Trace gap cost xs ys p a) (g : Trace gap cost us vs q b) :
    Trace gap cost (xs++us) (ys++vs) (p++q) (a+b) := by
  induction h with
  | empty => simpa
  | down _ ih => rw [Nat.add_assoc]; exact .down ih
  | right _ ih => rw [Nat.add_assoc]; exact .right ih
  | diagonal _ ih => rw [Nat.add_assoc]; exact .diagonal ih

theorem vertical (xs : List α) :
    Trace gap cost xs [] (List.replicate xs.length .down) (xs.length*gap) := by
  induction xs with
  | nil => simp; exact .empty
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,Nat.succ_mul,Nat.add_comm]
    exact .down ih

/-- One-column base case. Comparing the one possible diagonal at each
row against skipping the row also allows an all-gap alignment. -/
def single (y : α) : List α → (List Move × ℕ) × List Move × ℕ
  | [] => (([.right],gap), [], 0)
  | x :: xs =>
    let tail := single y xs
    let best := if cost x y + tail.2.2 ≤ gap+tail.1.2 then
      (.diagonal :: tail.2.1, cost x y + tail.2.2)
    else (.down :: tail.1.1,gap+tail.1.2)
    (best, .down :: tail.2.1, gap + tail.2.2)

private theorem omitted (y : α) (xs : List α) :
    (single gap cost y xs).2 = (List.replicate xs.length .down, xs.length*gap) := by
  induction xs with
  | nil => simp [single]
  | cons x xs ih =>
    simp only [single,ih,List.length_cons,List.replicate_succ,Nat.succ_mul,Nat.add_comm]

def one (y : α) (xs : List α) := (single gap cost y xs).1

private theorem one_cons (x y : α) (xs : List α) :
    one gap cost y (x::xs) =
    if cost x y + xs.length*gap ≤ gap+(one gap cost y xs).2 then
      (.diagonal :: List.replicate xs.length .down, cost x y + xs.length*gap)
    else (.down :: (one gap cost y xs).1,gap+(one gap cost y xs).2) := by
  simp only [one,single,omitted]

private theorem zero_col (xs : List α) : opt gap cost xs [] = xs.length*gap := by
  cases xs <;> simp [opt]

theorem one_spec (xs : List α) (y : α) :
    Trace gap cost xs [y] (one gap cost y xs).1 (one gap cost y xs).2 ∧
    (one gap cost y xs).2 = opt gap cost xs [y] := by
  induction xs with
  | nil =>
    simp [one,single,opt]
    simpa using Trace.right (y := y) (Trace.empty (α := α) (gap := gap) (cost := cost))
  | cons x xs ih =>
    have bound := lower gap cost (Path.right (y := y) (gap_right gap cost xs))
    rw [one_cons,opt,zero_col,zero_col,List.length_cons,Nat.succ_mul]
    split
    · exact ⟨.diagonal (vertical _ _ _),by omega⟩
    exact ⟨.down ih.1,by omega⟩

def recover (xs ys : List α) : List Move :=
  match ys with
  | [] => List.replicate xs.length .down
  | [y] => (one gap cost y xs).1
  | y :: z :: zs =>
    let all := y :: z :: zs
    let m := all.length / 2
    let u := all.take m
    let v := all.drop m
    let i := midpoint gap cost xs u v
    recover (xs.take i) u ++ recover (xs.drop i) v
termination_by ys.length
decreasing_by all_goals simp only [List.length_take,List.length_drop,List.length_cons]; omega

theorem recover_spec (xs ys : List α) :
    Trace gap cost xs ys (recover gap cost xs ys) (opt gap cost xs ys) := by
  induction xs, ys using recover.induct gap cost with
  | case1 xs => rw [recover,zero_col]; exact vertical _ _ _
  | case2 xs y =>
    rw [recover,← (one_spec gap cost xs y).2]
    exact (one_spec gap cost xs y).1
  | case3 xs y z zs ys m u v i left right =>
    have h := trace_append _ _ left right
    dsimp only [u,v] at h
    have e := midpoint_spec gap cost xs (ys.take m) (ys.drop m)
    simp only [List.take_append_drop] at h e
    rw [recover]
    change Trace gap cost xs ys _ (opt gap cost xs ys)
    rw [e]
    exact h

end Kleinberg.Alignment
