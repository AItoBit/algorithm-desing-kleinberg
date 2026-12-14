import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Order.Group.Basic

/-!
# Chapter 4, §4.1. Interval scheduling and partitioning

Requests have arbitrary identifiers. The time axis can be any linear order.
A request occupies its half-open interval, so touching endpoints are allowed.
-/

namespace Kleinberg.Greedy

variable {I T : Type} [LinearOrder T]

structure Intervals (I T : Type) [LinearOrder T] where
  start : I → T
  finish : I → T
  positive : ∀ i, start i < finish i

namespace Intervals

variable (A : Intervals I T)

def Compatible (i j : I) := A.finish i ≤ A.start j ∨ A.finish j ≤ A.start i

def ByTime (xs : List I) := xs.Pairwise (fun i j => A.finish i ≤ A.start j)

def byFinish (xs : List I) := xs.mergeSort fun i j => decide (A.finish i ≤ A.finish j)

theorem byFinish_perm (xs : List I) : (A.byFinish xs).Perm xs :=
  List.mergeSort_perm _ _

theorem byFinish_sorted (xs : List I) :
    (A.byFinish xs).Pairwise (fun i j => A.finish i ≤ A.finish j) := by
  have h := List.sorted_mergeSort (le := fun i j => decide (A.finish i ≤ A.finish j))
    (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (fun i j => by simpa using le_total (A.finish i) (A.finish j)) xs
  simpa only [byFinish, decide_eq_true_eq] using h

theorem ordered_competitor {xs : List I} (h : xs.Pairwise A.Compatible) :
    A.ByTime (A.byFinish xs) := by
  have compatible := (A.byFinish_perm xs).symm.pairwise h (fun h => Or.symm h)
  apply (compatible.and (A.byFinish_sorted xs)).imp
  rintro i j ⟨le | le, sorted⟩
  · exact le
  · exact False.elim ((not_lt_of_ge (le_trans sorted le)) (A.positive i))

def ready (bound : Option T) (x : I) :=
  match bound with
  | none => true
  | some t => decide (t ≤ A.start x)

/-- One scan after sorting. The parameter records the finish of the last choice. -/
def scan : Option T → List I → List I
  | _, [] => []
  | bound, x :: xs =>
    if A.ready bound x then x :: scan (some (A.finish x)) xs else scan bound xs

def schedule (xs : List I) := A.scan none (A.byFinish xs)

private theorem scan_spec (xs : List I) (b : Option T) :
    A.scan b xs ⊆ xs ∧ A.ByTime (A.scan b xs) ∧
    ∀ x ∈ A.scan b xs, A.ready b x = true := by
  induction xs generalizing b with
  | nil => simp [scan, ByTime]
  | cons x xs ih =>
    rw [scan]
    split
    · rename_i take
      obtain ⟨sub, sorted, ready⟩ := ih (some (A.finish x))
      refine ⟨List.cons_subset_cons _ sub, List.pairwise_cons.mpr ⟨?_, sorted⟩, ?_⟩
      · intro y hy
        exact of_decide_eq_true (ready y hy)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · exact take
        have le : A.finish x ≤ A.start y := of_decide_eq_true (ready y m)
        cases b with
        | none => rfl
        | some t =>
          have lb : t ≤ A.start x := of_decide_eq_true take
          exact decide_eq_true (le_trans lb (le_trans (A.positive x).le le))
    · obtain ⟨sub, sorted, ready⟩ := ih b
      exact ⟨fun _ h => List.mem_cons_of_mem _ (sub h), sorted, ready⟩

/-- (4.1) All accepted requests are available and mutually compatible. -/
theorem schedule_compatible (xs : List I) :
    A.schedule xs ⊆ xs ∧ (A.schedule xs).Pairwise A.Compatible := by
  obtain ⟨sub, sorted, _⟩ := A.scan_spec (A.byFinish xs) none
  exact ⟨fun _ h => (A.byFinish_perm xs).subset (sub h), sorted.imp (fun h => Or.inl h)⟩

/-- The first list supplies a choice at least as early at each position
of the second. The first list is allowed to continue afterwards. -/
def Ahead : List I → List I → Prop
  | _, [] => True
  | [], _ :: _ => False
  | x :: xs, y :: ys => A.finish x ≤ A.finish y ∧ Ahead xs ys

private theorem scan_ahead (xs : List I) (b : Option T)
    (sorted : xs.Pairwise (fun i j => A.finish i ≤ A.finish j)) (other : List I)
    (sub : other ⊆ xs) (order : A.ByTime other)
    (fit : ∀ i ∈ other, A.ready b i = true) : A.Ahead (A.scan b xs) other := by
  induction xs generalizing b other with
  | nil =>
    cases other with
    | nil => exact trivial
    | cons => exact False.elim (List.not_mem_nil (sub List.mem_cons_self))
  | cons x xs ih =>
    obtain ⟨minimum, tail⟩ := List.pairwise_cons.mp sorted
    rw [scan]
    split
    · cases other with
      | nil => exact trivial
      | cons y ys =>
        have le : A.finish x ≤ A.finish y := by
          rcases List.mem_cons.mp (sub List.mem_cons_self) with eq | mem
          · rw [eq]
          · exact minimum y mem
        obtain ⟨after, rest⟩ := List.pairwise_cons.mp order
        refine ⟨le, ih _ tail ys ?_ rest ?_⟩
        · intro z hz
          have ne : z ≠ x := by
            intro eq
            subst z
            exact not_lt_of_ge (le_trans le (after _ hz)) (A.positive x)
          exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ hz))).resolve_left ne
        · intro z hz
          exact decide_eq_true (le_trans le (after z hz))
    · rename_i skip
      apply ih b tail other _ order fit
      intro z hz
      rcases List.mem_cons.mp (sub hz) with rfl | m
      · exact False.elim (skip (fit _ hz))
      · exact m

theorem stays_ahead (xs other : List I) (sub : other ⊆ xs) (order : A.ByTime other) :
    A.Ahead (A.schedule xs) other :=
  A.scan_ahead _ none (A.byFinish_sorted xs) other
    (fun _ h => (A.byFinish_perm xs).symm.subset (sub h)) order (fun _ _ => rfl)

theorem Ahead.length {xs ys : List I} (h : A.Ahead xs ys) : ys.length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs => exact Nat.succ_le_succ (ih h.2)

/-- (4.2) The r-th greedy finish is no later than its counterpart in any
chronologically ordered feasible schedule. Indices start at zero. -/
theorem finish_le (xs other : List I) (sub : other ⊆ xs) (order : A.ByTime other)
    (r : Nat) (hr : r < other.length) :
    ∃ h : r < (A.schedule xs).length, A.finish (A.schedule xs)[r] ≤ A.finish other[r] := by
  have ahead := A.stays_ahead xs other sub order
  generalize A.schedule xs = chosen at *
  induction r generalizing chosen other with
  | zero =>
    cases other with
    | nil => simp at hr
    | cons y ys =>
      cases chosen with
      | nil => exact False.elim ahead
      | cons x zs => exact ⟨Nat.zero_lt_succ _, ahead.1⟩
  | succ r ih =>
    cases other with
    | nil => simp at hr
    | cons y ys =>
      cases chosen with
      | nil => exact False.elim ahead
      | cons x zs =>
        obtain ⟨i, le⟩ := ih ys (fun _ h => sub (List.mem_cons_of_mem _ h))
          (List.pairwise_cons.mp order).2 (Nat.lt_of_succ_lt_succ hr) zs ahead.2
        exact ⟨Nat.succ_lt_succ i, le⟩

/-- (4.3) Maximum cardinality, allowing the competing list in any order. -/
theorem schedule_optimal (xs other : List I) (sub : other ⊆ xs)
    (compatible : other.Pairwise A.Compatible) : other.length ≤ (A.schedule xs).length := by
  have perm := A.byFinish_perm other
  rw [← perm.length_eq]
  exact Ahead.length A (A.stays_ahead xs _ (fun _ h => sub (perm.subset h))
    (A.ordered_competitor compatible))


/-! ## Partitioning -/
def active (t : T) (x : I) := decide (A.start x ≤ t ∧ t < A.finish x)
def loadAt (xs : List I) (t : T) := xs.countP (A.active t)
def depth (xs : List I) := (xs.map (fun x => A.loadAt xs (A.start x))).max?.getD 0

/-- It suffices to inspect start times, including ties. -/
theorem depth_le_iff (xs : List I) (d : Nat) :
    A.depth xs ≤ d ↔ ∀ t, A.loadAt xs t ≤ d := by
  have starts : A.depth xs ≤ d ↔ ∀ i ∈ xs, A.loadAt xs (A.start i) ≤ d := by
    unfold depth
    cases eq : (xs.map fun x => A.loadAt xs (A.start x)).max? with
    | none =>
      have := List.max?_eq_none_iff.mp eq
      simp at this
      simp [this]
    | some n =>
      obtain ⟨mem, bound⟩ := List.max?_eq_some_iff.mp eq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact ⟨fun h i hi => le_trans (bound _ (List.mem_map.mpr ⟨i, hi, rfl⟩)) h,
        fun h => h x hx⟩
  rw [starts]
  refine ⟨fun h t => ?_, fun h i _ => h (A.start i)⟩
  cases eq : (xs.filter (A.active t)).argmax A.start with
  | none => simp [loadAt, List.countP_eq_length_filter, List.argmax_eq_none.mp eq]
  | some i =>
    have mi := List.mem_filter.mp (List.argmax_mem (Option.mem_def.mpr eq))
    have ht : A.start i ≤ t ∧ t < A.finish i := of_decide_eq_true mi.2
    apply le_trans _ (h i mi.1)
    apply List.countP_mono_left
    intro x hx ax
    have act : A.start x ≤ t ∧ t < A.finish x := of_decide_eq_true ax
    exact decide_eq_true ⟨List.le_of_mem_argmax (List.mem_filter.mpr ⟨hx, ax⟩)
      (Option.mem_def.mpr eq), lt_of_le_of_lt ht.1 act.2⟩

def busy (ys : List (I × Nat)) (t : T) :=
  (ys.filter ((A.active t) ∘ Prod.fst)).map Prod.snd

theorem busy_length (ys : List (I × Nat)) (t : T) :
    (A.busy ys t).length = A.loadAt (ys.map Prod.fst) t := by
  simp only [busy, loadAt, List.countP_eq_length_filter, List.filter_map, List.length_map]

def Allocation (xs : List I) (ys : List (I × Nat)) (d : Nat) :=
  (ys.map Prod.fst).Perm xs ∧ (∀ p ∈ ys, p.2 < d) ∧ ∀ t, (A.busy ys t).Nodup

/-- (4.4) Every feasible allocation needs at least the depth in rooms. -/
theorem lower_bound {xs : List I} {ys : List (I × Nat)} {d : Nat}
    (h : A.Allocation xs ys d) : A.depth xs ≤ d := by
  apply (A.depth_le_iff xs d).mpr
  intro t
  have sub : A.busy ys t ⊆ List.range d := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (h.2.1 p (List.mem_filter.mp hp).1)
  have bound := ((h.2.2 t).subperm sub).length_le
  rw [busy_length, List.length_range, loadAt, h.1.countP_eq] at bound
  exact bound

def free (d : Nat) (used : List Nat) :=
  ((List.range d).find? fun k => decide (k ∉ used)).getD d

theorem free_spec (d : Nat) (used : List Nat) (h : used.length < d) :
    free d used < d ∧ free d used ∉ used := by
  unfold free
  cases eq : (List.range d).find? fun k => decide (k ∉ used) with
  | none =>
    have sub : List.range d ⊆ used := by
      intro k hk
      by_contra hn
      exact List.find?_eq_none.mp eq k hk (decide_eq_true hn)
    have le := (List.nodup_range.subperm sub).length_le
    rw [List.length_range] at le
    exact False.elim (Nat.not_le.mpr h le)
  | some k =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some eq),
      by simpa using List.find?_some eq⟩

/-- Process the earliest starts first, by recursing into the tail. -/
def assign (d : Nat) : List I → List (I × Nat)
  | [] => []
  | x :: xs =>
    let ys := assign d xs
    (x, free d (A.busy ys (A.start x))) :: ys

theorem assign_ids (d : Nat) (xs : List I) : (A.assign d xs).map Prod.fst = xs := by
  induction xs <;> simp_all [assign]

private theorem assign_spec (d : Nat) (xs : List I)
    (sorted : xs.Pairwise (fun i j => A.start j ≤ A.start i))
    (bound : ∀ t, A.loadAt xs t ≤ d) : A.Allocation xs (A.assign d xs) d := by
  induction xs with
  | nil => simp [Allocation, assign, busy]
  | cons x xs ih =>
    obtain ⟨earlier, order⟩ := List.pairwise_cons.mp sorted
    have tail := ih order fun t => by
      specialize bound t
      simp only [loadAt, List.countP_cons] at *
      split at bound <;> omega
    let ys := A.assign d xs
    let k := free d (A.busy ys (A.start x))
    have count : (A.busy ys (A.start x)).length < d := by
      have ax : A.active (A.start x) x = true := decide_eq_true ⟨le_rfl, A.positive x⟩
      specialize bound (A.start x)
      simp [loadAt, ax] at bound
      rw [busy_length, show ys.map Prod.fst = xs from A.assign_ids _ _]
      exact bound
    have fresh := free_spec _ _ count
    refine ⟨by rw [assign_ids], ?_, ?_⟩
    · intro p hp
      change p ∈ (x,k) :: ys at hp
      rcases List.mem_cons.mp hp with rfl | m
      · exact fresh.1
      · exact tail.2.1 p m
    · intro t
      change (A.busy ((x,k) :: ys) t).Nodup
      by_cases ax : A.active t x = true
      · have ht : A.start x ≤ t ∧ t < A.finish x := of_decide_eq_true ax
        rw [show A.busy ((x,k) :: ys) t = k :: A.busy ys t by simp [busy, ax]]
        refine List.nodup_cons.mpr ⟨?_, tail.2.2 t⟩
        intro hk
        obtain ⟨p, hp, eq⟩ := List.mem_map.mp hk
        obtain ⟨m, act⟩ := List.mem_filter.mp hp
        have hact : A.start p.1 ≤ t ∧ t < A.finish p.1 := of_decide_eq_true act
        have mem : p.1 ∈ xs := tail.1.subset (List.mem_map.mpr ⟨p, m, rfl⟩)
        apply fresh.2
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨m,
          decide_eq_true ⟨earlier _ mem, lt_of_le_of_lt ht.1 hact.2⟩⟩, eq⟩
      · rw [show A.busy ((x,k) :: ys) t = A.busy ys t by simp [busy, ax]]
        exact tail.2.2 t

def reverseStarts (xs : List I) := xs.mergeSort fun i j => decide (A.start j ≤ A.start i)
def partition (xs : List I) := A.assign (A.depth xs) (A.reverseStarts xs)

/-- (4.5) No request is dropped or assigned to an occupied room. -/
theorem partition_valid (xs : List I) : A.Allocation xs (A.partition xs) (A.depth xs) := by
  have perm : (A.reverseStarts xs).Perm xs := List.mergeSort_perm _ _
  have order := List.sorted_mergeSort (le := fun i j => decide (A.start j ≤ A.start i))
    (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true b) (of_decide_eq_true a)))
    (fun i j => by simpa using le_total (A.start j) (A.start i)) xs
  have valid := A.assign_spec (A.depth xs) (A.reverseStarts xs)
    (by simpa only [reverseStarts, decide_eq_true_eq] using order) fun t => by
      unfold loadAt
      rw [perm.countP_eq]
      exact (A.depth_le_iff xs _).mp le_rfl t
  exact ⟨valid.1.trans perm, valid.2⟩

/-- (4.6) The number of rooms is optimal. -/
theorem partition_optimal (xs : List I) :
    A.Allocation xs (A.partition xs) (A.depth xs) ∧
    ∀ ys d, A.Allocation xs ys d → A.depth xs ≤ d :=
  ⟨A.partition_valid xs, fun _ _ h => A.lower_bound h⟩

end Intervals
end Kleinberg.Greedy
