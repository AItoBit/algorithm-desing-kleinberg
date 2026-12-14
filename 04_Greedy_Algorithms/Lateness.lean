import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Order.Group.Basic

/-! # Chapter 4, §4.2. Minimizing maximum lateness -/

namespace Kleinberg.Greedy

variable {I T : Type} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]

structure Jobs (I T : Type) [AddCommGroup T] [LinearOrder T] where
  duration : I → T
  due : I → T
  nonneg : ∀ i, 0 ≤ duration i

namespace Jobs
variable (J : Jobs I T)

/-- Pairs record the job and its actual start. Idle time is permitted. -/
def Feasible : T → List (I × T) → Prop
  | _, [] => True
  | s, (i,t) :: rest => s ≤ t ∧ Feasible (t + J.duration i) rest

def tardiness : List (I × T) → T
  | [] => 0
  | (i,t) :: rest => max (t + J.duration i - J.due i) (tardiness rest)

def pack : T → List I → List (I × T)
  | _, [] => []
  | s, i :: rest => (i,s) :: pack (s + J.duration i) rest

def loss : T → List I → T
  | _, [] => 0
  | s, i :: rest => max (s + J.duration i - J.due i) (loss (s + J.duration i) rest)

omit [IsOrderedAddMonoid T] in
theorem pack_spec (s : T) (xs : List I) :
    J.Feasible s (J.pack s xs) ∧ (J.pack s xs).map Prod.fst = xs ∧
    J.tardiness (J.pack s xs) = J.loss s xs := by
  induction xs generalizing s with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons i xs ih =>
    obtain ⟨h, p, e⟩ := ih (s + J.duration i)
    simp [pack, Feasible, loss, tardiness, h, p, e]

/-- Removing idle time never increases maximum lateness. -/
theorem compress (s : T) (slots : List (I × T)) (h : J.Feasible s slots) :
    J.loss s (slots.map Prod.fst) ≤ J.tardiness slots := by
  induction slots generalizing s with
  | nil => exact le_rfl
  | cons p slots ih =>
    rcases p with ⟨x, t⟩
    rw [Feasible] at h
    have le := add_le_add_right h.1 (J.duration x)
    refine max_le_max (sub_le_sub_right ?_ _) ?_
    · exact le
    · apply ih
      cases slots with
      | nil => trivial
      | cons p tail =>
        rcases p with ⟨y, u⟩
        exact ⟨le_trans le h.2.1, h.2.2⟩

def Ordered (xs : List I) := xs.Pairwise (fun i j => J.due i ≤ J.due j)

/-- Exchange step, including the case of equal deadlines. -/
theorem exchange (s : T) (x y : I) (rest : List I) (le : J.due x ≤ J.due y) :
    J.loss s (x :: y :: rest) ≤ J.loss s (y :: x :: rest) := by
  simp only [loss, add_right_comm s (J.duration y) (J.duration x)]
  apply le_trans _ (le_max_right _ _)
  apply max_le
  · exact le_trans (sub_le_sub_right (le_add_of_nonneg_right (J.nonneg y)) _) (le_max_left _ _)
  · exact max_le_max (sub_le_sub_left le _) le_rfl

theorem move_front (s : T) (x : I) (pre post : List I)
    (earliest : ∀ y ∈ pre, J.due x ≤ J.due y) :
    J.loss s (x :: (pre ++ post)) ≤ J.loss s (pre ++ x :: post) := by
  induction pre generalizing s with
  | nil => exact le_rfl
  | cons y ys ih =>
    apply le_trans (J.exchange s x y (ys ++ post) (earliest y List.mem_cons_self))
    exact max_le_max le_rfl (ih _ fun z hz => earliest z (List.mem_cons_of_mem _ hz))

theorem sorted_best (s : T) (xs ys : List I) (ordered : J.Ordered xs) (perm : xs.Perm ys) :
    J.loss s xs ≤ J.loss s ys := by
  induction xs generalizing s ys with
  | nil => rw [perm.symm.eq_nil]
  | cons x xs ih =>
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (perm.subset List.mem_cons_self)
    have rest := (perm.trans List.perm_middle).cons_inv
    obtain ⟨earliest, tail⟩ := List.pairwise_cons.mp ordered
    apply le_trans _ (J.move_front s x pre post fun y hy =>
      earliest y (rest.symm.subset (List.mem_append_left _ hy)))
    exact max_le_max le_rfl (ih _ _ tail rest)

/-- (4.8) Tie-breaking has no effect on the objective. -/
theorem ties (s : T) (xs ys : List I) (hx : J.Ordered xs) (hy : J.Ordered ys)
    (perm : xs.Perm ys) : J.loss s xs = J.loss s ys :=
  le_antisymm (J.sorted_best s xs ys hx perm) (J.sorted_best s ys xs hy perm.symm)

def byDeadline (xs : List I) := xs.mergeSort fun x y => decide (J.due x ≤ J.due y)

def Optimal (s : T) (xs : List I) (out : List (I × T)) :=
  J.Feasible s out ∧ (out.map Prod.fst).Perm xs ∧
  ∀ slots, J.Feasible s slots → (slots.map Prod.fst).Perm xs →
    J.tardiness out ≤ J.tardiness slots

/-- (4.10) The earliest-deadline-first algorithm beats every feasible schedule. -/
theorem optimal (s : T) (xs : List I) :
    J.Ordered (J.byDeadline xs) ∧ J.Optimal s xs (J.pack s (J.byDeadline xs)) := by
  have perm : (J.byDeadline xs).Perm xs := List.mergeSort_perm _ _
  have ordered : J.Ordered (J.byDeadline xs) := by
    have h := List.sorted_mergeSort (le := fun x y => decide (J.due x ≤ J.due y))
      (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
      (fun x y => by simpa using le_total (J.due x) (J.due y)) xs
    simpa only [Ordered, byDeadline, decide_eq_true_eq] using h
  obtain ⟨valid, ids, cost⟩ := J.pack_spec s (J.byDeadline xs)
  refine ⟨ordered, valid, ids.symm ▸ perm, ?_⟩
  intro slots feasible hp
  rw [cost]
  exact le_trans (J.sorted_best s _ _ ordered (perm.trans hp.symm)) (J.compress s slots feasible)

/-- (4.7), (4.9) There is an optimal schedule with no idle time and no inversions. -/
theorem exists_packed (s : T) (xs : List I) :
    ∃ ys, J.Ordered ys ∧ J.Optimal s xs (J.pack s ys) :=
  ⟨_, J.optimal s xs⟩

end Jobs


/-! ## Solved exercise 1. Hiking with a daily distance limit -/
namespace Hiking

variable (d goal : T) (water : List T)

def Valid : T → List T → Prop
  | p, [] => goal ≤ p + d
  | p, x :: xs => x ∈ water ∧ p < x ∧ x < goal ∧ x ≤ p + d ∧ Valid x xs

def eligible (p x : T) := decide (p < x ∧ x < goal ∧ x ≤ p + d)

def stops : Nat → T → List T
  | 0, _ => []
  | n + 1, p =>
    if goal ≤ p + d then []
    else
      let x := (water.filter (eligible d goal p)).argmax id |>.getD p
      x :: stops n x

private theorem next_stop (b p : T) (xs : List T) (h : Valid d goal water b xs)
    (ahead : b ≤ p) (short : ¬ goal ≤ p + d) :
    ∃ x ∈ water, eligible d goal p x = true := by
  induction xs generalizing b with
  | nil => exact False.elim (short (le_trans h (add_le_add_right ahead _)))
  | cons x xs ih =>
    rw [Valid] at h
    rcases le_or_gt x p with le | lt
    · exact ih x h.2.2.2.2 le
    · exact ⟨x, h.1, decide_eq_true ⟨lt, h.2.2.1, le_trans h.2.2.2.1
        (add_le_add_right ahead _)⟩⟩

/-- Each greedy stop has a corresponding earlier or equal competing stop. -/
def Ahead : List T → List T → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => y ≤ x ∧ Ahead xs ys

theorem comparison (b p : T) (xs : List T) (h : Valid d goal water b xs)
    (ahead : b ≤ p) (n : Nat) (fuel : xs.length ≤ n) :
    Valid d goal water p (stops d goal water n p) ∧ Ahead (stops d goal water n p) xs := by
  induction xs generalizing b p n with
  | nil =>
    have done : goal ≤ p + d := le_trans h (add_le_add_right ahead _)
    cases n <;> simp [stops, done, Valid, Ahead]
  | cons y ys ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      rw [stops]
      split
      · rename_i done
        exact ⟨done, trivial⟩
      · rename_i short
        obtain ⟨z, mz, hz⟩ := next_stop d goal water b p (y :: ys) h ahead short
        rw [Valid] at h
        cases eq : (water.filter (eligible d goal p)).argmax id with
        | none =>
          have m := List.mem_filter.mpr (show z ∈ water ∧ eligible d goal p z = true from ⟨mz,hz⟩)
          rw [List.argmax_eq_none.mp eq] at m
          exact False.elim (List.not_mem_nil m)
        | some x =>
          have mem := List.argmax_mem (Option.mem_def.mpr eq)
          obtain ⟨mx, hx⟩ := List.mem_filter.mp mem
          have ok : p < x ∧ x < goal ∧ x ≤ p + d := of_decide_eq_true hx
          have le : y ≤ x := by
            rcases le_or_gt y p with l | g
            · exact le_trans l ok.1.le
            · exact List.le_of_mem_argmax (List.mem_filter.mpr ⟨h.1, decide_eq_true ⟨g, h.2.2.1,
                le_trans h.2.2.2.1 (add_le_add_right ahead _)⟩⟩) (Option.mem_def.mpr eq)
          obtain ⟨v,a⟩ := ih y x h.2.2.2.2 le n (Nat.le_of_succ_le_succ fuel)
          exact ⟨⟨mx,ok.1,ok.2.1,ok.2.2,v⟩,le,a⟩

omit [IsOrderedAddMonoid T] in
private theorem valid_order (b : T) (xs : List T) (h : Valid d goal water b xs) :
    xs ⊆ water ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, b < x := by
  induction xs generalizing b with
  | nil => simp
  | cons y ys ih =>
    rw [Valid] at h
    obtain ⟨sub, order, lower⟩ := ih y h.2.2.2.2
    exact ⟨List.cons_subset.mpr ⟨h.1, sub⟩, List.pairwise_cons.mpr ⟨lower,order⟩, by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact h.2.1
      · exact lt_trans h.2.1 (lower x m)⟩

/-- (4.40) Staying ahead and using the fewest overnight stops. -/
theorem optimal (xs : List T) (h : Valid d goal water 0 xs) :
    let route := stops d goal water water.length 0
    Valid d goal water 0 route ∧ Ahead route xs ∧ route.length ≤ xs.length := by
  obtain ⟨sub, order, _⟩ := valid_order d goal water 0 xs h
  have cmp := comparison d goal water 0 0 xs h le_rfl water.length
    (order.nodup.subperm sub).length_le
  refine ⟨cmp.1, cmp.2, ?_⟩
  have aux : ∀ a b : List T, Ahead a b → a.length ≤ b.length := by
    intro a b ha
    induction a generalizing b with
    | nil => simp
    | cons x xs ih =>
      cases b with
      | nil => exact False.elim ha
      | cons y ys => exact Nat.succ_le_succ (ih _ ha.2)
  exact aux _ _ cmp.2

end Hiking
end Kleinberg.Greedy
