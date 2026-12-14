import Std

/-! ## §§3.2–3.3. Depth-first trees and adjacency-list operation counts

The edge list stores one pair per undirected edge. A vertex has one entry in
the universe. Lists of unmarked vertices specify the contents of the mark
array. Counts use the textbook RAM model, with unit-cost mark tests, updates
and queue/stack operations. They do not measure Lean list lookup or erasure.
-/

namespace Kleinberg.Traversal

variable {V : Type} [DecidableEq V]

/-- Build one row of the undirected adjacency list. -/
def row : List (V × V) → V → List V
  | [], _ => []
  | (x, y) :: es, u =>
    (if u = x then [y] else []) ++ (if u = y then [x] else []) ++ row es u

theorem row_symmetric (es : List (V × V)) (u v : V) :
    v ∈ row es u ↔ u ∈ row es v := by
  induction es with
  | nil => simp [row]
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    simp only [row, List.mem_append, ih]
    split <;> split <;> split <;> split <;> simp_all <;> grind

/-- Count a charge `c x` once for each occurrence of `x` in the list. -/
def charge (c : V → Nat) (xs : List V) := (xs.map c).sum

omit [DecidableEq V] in
private theorem charge_cons (c : V → Nat) (x : V) (xs : List V) :
    charge c (x :: xs) = c x + charge c xs := by simp [charge]

omit [DecidableEq V] in
private theorem charge_append (c : V → Nat) (xs ys : List V) :
    charge c (xs ++ ys) = charge c xs + charge c ys := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih => simp only [List.cons_append, charge_cons, ih, Nat.add_assoc]

omit [DecidableEq V] in
private theorem charge_add (c d : V → Nat) (xs : List V) :
    charge (fun v => c v + d v) xs = charge c xs + charge d xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [charge_cons, ih]
    omega

omit [DecidableEq V] in
private theorem charge_const (k : Nat) (xs : List V) :
    charge (fun _ => k) xs = xs.length * k := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    simp only [charge_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem charge_erase (c : V → Nat) (u : V) {xs : List V} (h : u ∈ xs) :
    charge c xs = c u + charge c (xs.erase u) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = u
    · subst x
      simp only [charge_cons, List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using e), charge_cons, charge_cons]
      have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      omega

private theorem single_incidence (x : V) {xs : List V} (nd : xs.Nodup) (hx : x ∈ xs) :
    charge (fun u => if u = x then 1 else 0) xs = 1 := by
  rw [charge_erase _ x hx]
  have zero : charge (fun u => if u = x then 1 else 0) (xs.erase x) =
      charge (fun _ => 0) (xs.erase x) := by
    unfold charge
    congr 1
    exact List.map_congr_left fun u hu => if_neg (nd.mem_erase_iff.mp hu).1
  rw [zero, charge_const]
  simp

def degree (adj : V → List V) (u : V) := (adj u).length

def EndsIn (es : List (V × V)) (vertices : List V) : Prop :=
  ∀ e ∈ es, e.1 ∈ vertices ∧ e.2 ∈ vertices

/-- (3.9) The two endpoint contributions are counted separately for each edge. -/
theorem degree_sum {vertices : List V} (nd : vertices.Nodup) (es : List (V × V))
    (ok : EndsIn es vertices) : charge (degree (row es)) vertices = 2 * es.length := by
  induction es with
  | nil =>
    have zero : degree (row ([] : List (V × V))) = fun _ => 0 := rfl
    simp [zero, charge_const]
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    obtain ⟨hx, hy⟩ := ok (x, y) (by simp)
    have h := ih (fun p hp => ok p (List.mem_cons_of_mem _ hp))
    have step : degree (row ((x, y) :: es)) =
        fun u => ((if u = x then 1 else 0) + (if u = y then 1 else 0)) +
          degree (row es) u := by
      funext u
      simp only [degree, row, List.length_append]
      split <;> split <;> rfl
    rw [step, charge_add, charge_add, single_incidence x nd hx, single_incidence y nd hy, h]
    simp only [List.length_cons]
    omega

/-- (3.10) Count matrix cells, list headers and adjacency entries. -/
theorem storage {vertices : List V} (nd : vertices.Nodup) (es : List (V × V))
    (ok : EndsIn es vertices) :
    charge (fun _ => vertices.length) vertices = vertices.length ^ 2 ∧
    vertices.length + charge (degree (row es)) vertices ≤ 2 * (vertices.length + es.length) := by
  rw [charge_const, degree_sum nd es ok, Nat.pow_two]
  exact ⟨rfl, by omega⟩

/-! ### Queue traversal -/

/-- Scan one adjacency list. A newly queued vertex is marked immediately. -/
def discover : List V → List V → List V × List V
  | [], unseen => ([], unseen)
  | v :: vs, unseen =>
    if v ∈ unseen then
      let next := discover vs (unseen.erase v)
      (v :: next.1, next.2)
    else discover vs unseen

private theorem discover_charge (c : V → Nat) (vs unseen : List V) :
    charge c (discover vs unseen).1 + charge c (discover vs unseen).2 = charge c unseen := by
  induction vs generalizing unseen with
  | nil => simp [discover, charge]
  | cons v vs ih =>
    simp only [discover]
    split
    · next h =>
      rw [charge_cons, Nat.add_assoc, ih]
      exact (charge_erase c v h).symm
    · exact ih _

/-- A FIFO execution. The fuel runs out only if an attempted pop has no budget. -/
def bfs (adj : V → List V) : Nat → List V → List V → Option (List V)
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | k + 1, u :: q, unseen =>
    let next := discover (adj u) unseen
    (bfs adj k (q ++ next.1) next.2).map (u :: ·)

private theorem bfs_charge (adj : V → List V) (k : Nat) (q unseen : List V)
    (fuel : q.length + unseen.length ≤ k) :
    ∃ out, bfs adj k q unseen = some out ∧
      charge (degree adj) out ≤ charge (degree adj) q + charge (degree adj) unseen ∧
      out.length ≤ q.length + unseen.length := by
  induction k generalizing q unseen with
  | zero =>
    cases q with
    | nil => exact ⟨[], rfl, Nat.zero_le _, Nat.zero_le _⟩
    | cons => simp at fuel
  | succ k ih =>
    cases q with
    | nil => exact ⟨[], rfl, Nat.zero_le _, Nat.zero_le _⟩
    | cons u q =>
      have len := discover_charge (fun _ => 1) (adj u) unseen
      simp only [charge_const, Nat.mul_one] at len
      have mass := discover_charge (degree adj) (adj u) unseen
      obtain ⟨out, run, bound, size⟩ := ih (q ++ (discover (adj u) unseen).1)
        (discover (adj u) unseen).2 (by
          simp only [List.length_cons, List.length_append] at *
          omega)
      refine ⟨u :: out, by simp only [bfs, run, Option.map_some], ?_, ?_⟩
      · rw [charge_append] at bound
        rw [charge_cons, charge_cons]
        omega
      · rw [List.length_append] at size
        simp only [List.length_cons]
        omega

/-- (3.11) The completed queue run takes at most n dequeues and scans at most
2m list entries. The n array initializations and one enqueue per dequeue give
a linear bound on the total charges. -/
theorem bfs_linear {vertices : List V} (nd : vertices.Nodup) (es : List (V × V))
    (ok : EndsIn es vertices) {root : V} (hr : root ∈ vertices) :
    ∃ out, bfs (row es) vertices.length [root] (vertices.erase root) = some out ∧
      out.length ≤ vertices.length ∧ charge (degree (row es)) out ≤ 2 * es.length ∧
      vertices.length + 2 * out.length + charge (degree (row es)) out ≤
        3 * (vertices.length + es.length) := by
  have len := List.length_erase_of_mem hr
  have pos := List.length_pos_of_mem hr
  obtain ⟨out, run, bound, size⟩ := bfs_charge (row es) vertices.length [root]
    (vertices.erase root) (by simp; omega)
  have hand := degree_sum nd es ok
  rw [charge_erase _ _ hr] at hand
  simp only [charge_cons, List.length_cons, List.length_nil] at bound size
  have zero : charge (degree (row es)) [] = 0 := rfl
  exact ⟨out, run, by omega, by omega, by omega⟩

/-! ### Recursive DFS and its stack implementation -/

/-- `parents` links the immediate parent to its own ancestors, up to the root.
A child reuses the same immutable tail. -/
structure Visit (V : Type) where
  node : V
  parents : List V
  deriving DecidableEq, Repr

def Visit.child (x : Visit V) (v : V) : Visit V := ⟨v, x.node :: x.parents⟩

/-- Recursive calls take the adjacency list in reverse order, as in (3.12). -/
def children (adj : V → List V) (x : Visit V) := (adj x.node).reverse.map x.child

/-- Big-step semantics for a list of recursive requests. The two premises of
`visit` run an entire subtree, then resume the caller. The final index counts
all requests tested, including previously explored vertices. -/
inductive Calls (adj : V → List V) :
    List V → List (Visit V) → List V → List (Visit V) → Nat → Prop where
  | done {s} : Calls adj s [] s [] 0
  | skip {x : Visit V} {s xs t out k}
      (marked : x.node ∉ s) (rest : Calls adj s xs t out k) :
      Calls adj s (x :: xs) t out (k + 1)
  | visit {x : Visit V} {s xs mid t left right a b}
      (fresh : x.node ∈ s)
      (subtree : Calls adj (s.erase x.node) (children adj x) mid left a)
      (rest : Calls adj mid xs t right b) :
      Calls adj s (x :: xs) t (x :: (left ++ right)) (a + b + 1)

variable {adj : V → List V} {s t : List V} {tasks out : List (Visit V)} {k : Nat}

/-- Every first visit spends one degree of potential on its new stack entries. -/
theorem Calls.account (h : Calls adj s tasks t out k) :
    k + charge (degree adj) t = tasks.length + charge (degree adj) s := by
  induction h with
  | done => simp
  | skip _ _ ih => simp only [List.length_cons]; omega
  | @visit x s xs mid t left right a b hx sub rest ih₁ ih₂ =>
    rw [charge_erase _ _ hx]
    simp only [children, List.length_map, List.length_reverse] at ih₁
    simp only [List.length_cons, degree] at *
    omega

theorem calls_terminate (adj : V → List V) (s : List V) (tasks : List (Visit V)) :
    ∃ t out k, Calls adj s tasks t out k := by
  suffices ∀ fuel, tasks.length + charge (degree adj) s ≤ fuel →
      ∃ t out k, Calls adj s tasks t out k from this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing tasks s with
  | zero =>
    intro h
    cases tasks with
    | nil => exact ⟨_, _, _, .done⟩
    | cons => simp at h
  | succ fuel ih =>
    intro h
    cases tasks with
    | nil => exact ⟨_, _, _, .done⟩
    | cons x xs =>
      simp only [List.length_cons] at h
      by_cases fresh : x.node ∈ s
      · rw [charge_erase _ _ fresh] at h
        have len : (children adj x).length = degree adj x.node := by
          simp [children, degree]
        obtain ⟨mid, left, a, sub⟩ := ih (s.erase x.node) (children adj x) (by omega)
        have balance := sub.account
        obtain ⟨t, right, b, rest⟩ := ih mid xs (by omega)
        exact ⟨_, _, _, .visit fresh sub rest⟩
      · obtain ⟨t, out, k, rest⟩ := ih s xs (by omega)
        exact ⟨_, _, _, .skip fresh rest⟩

/-- Push the neighbors one at a time in the original adjacency-list order. -/
def pushAll (x : Visit V) (neighbors : List V) (stack : List (Visit V)) :=
  neighbors.foldl (fun pending v => x.child v :: pending) stack

omit [DecidableEq V] in
private theorem push_order (x : Visit V) (neighbors : List V) (stack : List (Visit V)) :
    pushAll x neighbors stack = neighbors.reverse.map x.child ++ stack := by
  unfold pushAll
  induction neighbors generalizing stack with
  | nil => rfl
  | cons v vs ih => simp [ih]

def stackDFS (adj : V → List V) : Nat → List (Visit V) → List V → Option (List (Visit V))
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | fuel + 1, x :: stack, unseen =>
    if x.node ∈ unseen then
      (stackDFS adj fuel (pushAll x (adj x.node) stack) (unseen.erase x.node)).map (x :: ·)
    else stackDFS adj fuel stack unseen

/-- (3.12) Stack simulation with an arbitrary continuation. This identifies
the complete discovery order and the parent chain of every discovered vertex. -/
theorem Calls.simulate (h : Calls adj s tasks t out k) (tail : List (Visit V)) (fuel : Nat) :
    stackDFS adj (fuel + k) (tasks ++ tail) s =
      (stackDFS adj fuel tail t).map (fun more => out ++ more) := by
  induction h generalizing tail fuel with
  | done =>
    simp only [Nat.add_zero, List.nil_append]
    cases stackDFS adj fuel tail _ <;> rfl
  | skip marked rest ih =>
    rw [← Nat.add_assoc, List.cons_append, stackDFS, if_neg marked, ih]
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    have count : fuel + (a + b + 1) = ((fuel + b) + a) + 1 := by omega
    rw [count, List.cons_append, stackDFS, if_pos fresh, push_order]
    change (stackDFS adj (fuel + b + a) (children adj x ++ (xs ++ tail))
      (s.erase x.node)).map (x :: ·) = _
    rw [ih₁, ih₂]
    cases stackDFS adj fuel tail t <;> simp

theorem Calls.stack_order (h : Calls adj s tasks t out k) :
    stackDFS adj k tasks s = some out := by
  have sim := h.simulate [] 0
  simpa [stackDFS] using sim

/-- (3.13) Every pop pays for a matching push. Include the initial root push,
even for an isolated root. Each non-root push scans one adjacency entry. -/
theorem dfs_linear {vertices : List V} (nd : vertices.Nodup) (es : List (V × V))
    (ok : EndsIn es vertices) {root : V} (hr : root ∈ vertices) :
    ∃ t out pops, Calls (row es) vertices [⟨root, []⟩] t out pops ∧
      stackDFS (row es) pops [⟨root, []⟩] vertices = some out ∧
      pops ≤ 1 + 2 * es.length ∧
      vertices.length + 3 * pops ≤ 6 * (vertices.length + es.length) := by
  obtain ⟨t, visits, pops, h⟩ := calls_terminate (row es) vertices [⟨root, []⟩]
  have bill := h.account
  rw [degree_sum nd es ok] at bill
  simp only [List.length_cons, List.length_nil] at bill
  have := List.length_pos_of_mem hr
  exact ⟨_, _, _, h, h.stack_order, by omega, by omega⟩

/-! ### Parent chains and non-tree edges -/

theorem Calls.remaining (h : Calls adj s tasks t out k) : t.Sublist s := by
  induction h with
  | done => exact List.Sublist.refl _
  | skip _ _ ih => exact ih
  | visit _ _ _ ih₁ ih₂ => exact ih₂.trans (ih₁.trans List.erase_sublist)

theorem Calls.entered (h : Calls adj s tasks t out k) :
    ∀ x ∈ out, x.node ∈ s := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih
  | visit fresh sub rest ih₁ ih₂ =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fresh
    rcases List.mem_append.mp hx with h₁ | h₂
    · exact List.mem_of_mem_erase (ih₁ x h₁)
    · exact List.mem_of_mem_erase (sub.remaining.subset (ih₂ x h₂))

theorem Calls.processed (h : Calls adj s tasks t out k) (nd : s.Nodup) :
    ∀ x ∈ tasks, x.node ∉ t := by
  induction h with
  | done => simp
  | skip marked rest ih =>
    intro x hx hv
    rcases List.mem_cons.mp hx with rfl | hx
    · exact marked (rest.remaining.subset hv)
    · exact ih nd x hx hv
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    intro y hy hv
    rcases List.mem_cons.mp hy with rfl | hy
    · exact nd.not_mem_erase (sub.remaining.subset (rest.remaining.subset hv))
    · exact ih₂ (sub.remaining.nodup (nd.erase _)) y hy hv

theorem Calls.closed (h : Calls adj s tasks t out k) (nd : s.Nodup) :
    ∀ x ∈ out, ∀ v ∈ adj x.node, v ∉ t := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih nd
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    intro y hy v hv ht
    rcases List.mem_cons.mp hy with eq | hy
    · subst y
      have child : x.child v ∈ children adj x :=
        List.mem_map.mpr ⟨v, List.mem_reverse.mpr hv, rfl⟩
      exact sub.processed (nd.erase _) _ child (rest.remaining.subset ht)
    rcases List.mem_append.mp hy with h₁ | h₂
    · exact ih₁ (nd.erase _) y h₁ v hv (rest.remaining.subset ht)
    · exact ih₂ (sub.remaining.nodup (nd.erase _)) y h₂ v hv ht

private theorem Calls.inherit_parent (h : Calls adj s tasks t out k) {u : V}
    (initial : ∀ x ∈ tasks, u ∈ x.parents) :
    ∀ x ∈ out, u ∈ x.parents := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih fun x hx => initial x (List.mem_cons_of_mem _ hx)
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    have hx := initial x (by simp)
    intro y hy
    rcases List.mem_cons.mp hy with eq | hy
    · exact eq.symm ▸ hx
    rcases List.mem_append.mp hy with h₁ | h₂
    · apply ih₁ _ y h₁
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      exact List.mem_cons_of_mem _ hx
    · exact ih₂ (fun z hz => initial z (List.mem_cons_of_mem _ hz)) y h₂

/-- (3.6) Every new mark made while scanning the recursive children of u
belongs to a strict descendant of u in the DFS tree. -/
theorem descendants (x : Visit V) (h : Calls adj s (children adj x) t out k) :
    ∀ y ∈ out, x.node ∈ y.parents := by
  apply h.inherit_parent
  intro c hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
  exact List.mem_cons_self

/-- The later endpoint of any edge from an earlier vertex is its descendant.
After a subtree returns there is no edge from it to a still-unmarked sibling. -/
theorem Calls.forward_edge (h : Calls adj s tasks t out k) (nd : s.Nodup) :
    out.Pairwise (fun x y => y.node ∈ adj x.node → x.node ∈ y.parents) := by
  induction h with
  | done => exact .nil
  | skip _ _ ih => exact ih nd
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    have nd' := nd.erase x.node
    have ndMid := sub.remaining.nodup nd'
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, ih₁ nd', ih₂ ndMid, ?_⟩
    · intro y hy adjacent
      rcases List.mem_append.mp hy with h₁ | h₂
      · exact descendants x sub y h₁
      · have child : x.child y.node ∈ children adj x :=
          List.mem_map.mpr ⟨_, List.mem_reverse.mpr adjacent, rfl⟩
        exact False.elim (sub.processed nd' _ child (rest.entered y h₂))
    · intro y hy z hz adjacent
      exact False.elim (sub.closed nd' y hy z.node adjacent (rest.entered z hz))

/-- (3.7) This covers all edges between distinct vertices, including non-tree edges. -/
theorem Calls.ancestor (h : Calls adj s tasks t out k) (nd : s.Nodup)
    (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v) {x y : Visit V} (hx : x ∈ out) (hy : y ∈ out)
    (ne : x.node ≠ y.node) (edge : y.node ∈ adj x.node) :
    x.node ∈ y.parents ∨ y.node ∈ x.parents := by
  let R (p q : Visit V) := p.node ≠ q.node → q.node ∈ adj p.node →
    p.node ∈ q.parents ∨ q.node ∈ p.parents
  have fwd := h.forward_edge nd
  have ab : out.Pairwise R := fwd.imp fun h _ e => .inl (h e)
  have ba : out.Pairwise (flip R) :=
    fwd.imp fun h _ e => .inr (h ((symm _ _).mp e))
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ h => (h rfl).elim) ab ba hx hy ne edge

/-! ### Exercise 2. Return one undirected cycle, including on disconnected input -/

def Walk (adj : V → List V) : V → List V → Prop
  | _, [] => True
  | x, y :: ys => y ∈ adj x ∧ Walk adj y ys

/-- The starting point is implicit at the end of the circuit. -/
def Cycle (adj : V → List V) (x : V) (ys : List V) : Prop :=
  2 ≤ ys.length ∧ (x :: ys).Nodup ∧ Walk adj x (ys ++ [x])

private def Ready (adj : V → List V) (s : List V) (x : Visit V) : Prop :=
  Walk adj x.node x.parents ∧ x.parents.Nodup ∧ ∀ v ∈ x.parents, v ∉ s

private theorem Calls.paths (h : Calls adj s tasks t out k) (nd : s.Nodup)
    (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v) (init : ∀ x ∈ tasks, Ready adj s x) :
    ∀ x ∈ out, Walk adj x.node x.parents ∧ (x.node :: x.parents).Nodup := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih nd fun x hx => init _ (List.mem_cons_of_mem _ hx)
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    obtain ⟨path, distinct, marked⟩ := init x (by simp)
    have ndx := List.nodup_cons.mpr (And.intro (fun h => marked x.node h fresh) distinct)
    intro y hy
    rcases List.mem_cons.mp hy with eq | hy
    · subst y
      exact ⟨path, ndx⟩
    rcases List.mem_append.mp hy with hy | hy
    · apply ih₁ (nd.erase _) _ y hy
      intro c hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      refine ⟨⟨(symm _ _).mp (List.mem_reverse.mp hv), path⟩, ndx, ?_⟩
      intro u hu h
      rcases List.mem_cons.mp hu with eq | mem
      · subst u
        exact nd.not_mem_erase h
      · exact marked u mem (List.mem_of_mem_erase h)
    · apply ih₂ (sub.remaining.nodup (nd.erase _)) _ y hy
      intro z hz
      obtain ⟨hz₁, hz₂, hz₃⟩ := init z (List.mem_cons_of_mem _ hz)
      exact ⟨hz₁, hz₂, fun u hu hm => hz₃ u hu (List.mem_of_mem_erase (sub.remaining.subset hm))⟩

private theorem Calls.cover (h : Calls adj s tasks t out k) {u : V} (hu : u ∈ s)
    (marked : u ∉ t) : ∃ x ∈ out, x.node = u := by
  induction h with
  | done => exact (marked hu).elim
  | skip _ _ ih => exact ih hu marked
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    by_cases e : u = x.node
    · exact ⟨x, by simp, e.symm⟩
    by_cases hm : u ∈ mid
    · obtain ⟨y, hy, he⟩ := ih₂ hm marked
      exact ⟨y, List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hy)), he⟩
    · obtain ⟨y, hy, he⟩ := ih₁ ((List.mem_erase_of_ne e).mpr hu) hm
      exact ⟨y, List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hy)), he⟩

private theorem Calls.bill (h : Calls adj s tasks t out k) (c : V → Nat) :
    charge (fun x => c x.node) out + charge c t = charge c s := by
  induction h with
  | done => exact Nat.zero_add _
  | skip _ _ ih => exact ih
  | visit fresh _ _ ih₁ ih₂ =>
    rw [charge_cons, charge_append, charge_erase _ _ fresh]
    omega

/-- Follow parent pointers up to and including the selected ancestor. -/
def through (v : V) : List V → List V
  | [] => []
  | u :: us => if u = v then [u] else u :: through v us

private theorem through_sublist (v : V) (xs : List V) : (through v xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons u us ih =>
    rw [through]
    split
    · exact List.singleton_sublist.mpr List.mem_cons_self
    · exact ih.cons₂ _

private theorem back_walk {v r x : V} {xs : List V} (hv : v ∈ xs)
    (path : Walk adj x xs) (back : r ∈ adj v) :
    Walk adj x (through v xs ++ [r]) := by
  induction xs generalizing x with
  | nil => simp at hv
  | cons u us ih =>
    rw [through]
    split
    · next e =>
      subst u
      exact ⟨path.1, back, trivial⟩
    · next ne =>
      exact ⟨path.1, ih ((List.mem_cons.mp hv).resolve_left (Ne.symm ne)) path.2⟩

/-- Specify a back edge by looking for an ancestor other than the parent.
The equivalent marked scan below implements this test. -/
def backEdge (adj : V → List V) : List (Visit V) → Option (Visit V × V)
  | [] => none
  | x :: xs =>
    match (adj x.node).find? (fun v => decide (v ∈ x.parents.tail)) with
    | some v => some (x, v)
    | none => backEdge adj xs

private theorem back_spec {x : Visit V} {v : V} (h : backEdge adj out = some (x, v)) :
    x ∈ out ∧ v ∈ adj x.node ∧ v ∈ x.parents.tail := by
  induction out with
  | nil => simp [backEdge] at h
  | cons y ys ih =>
    rw [backEdge] at h
    split at h
    · next z hz =>
      cases h
      exact ⟨List.mem_cons_self, List.mem_of_find?_eq_some hz, by simpa using List.find?_some hz⟩
    · obtain ⟨mem, h₁, h₂⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ mem, h₁, h₂⟩

private theorem no_back (h : backEdge adj out = none) :
    ∀ x ∈ out, ∀ v ∈ adj x.node, v ∉ x.parents.tail := by
  induction out with
  | nil => simp
  | cons y ys ih =>
    rw [backEdge] at h
    split at h
    · contradiction
    · next hz =>
      intro x hx v hv
      rcases List.mem_cons.mp hx with eq | hx
      · subst x
        simpa using List.find?_eq_none.mp hz v hv
      · exact ih h _ hx _ hv

def roots (vs : List V) : List (Visit V) := vs.map (fun v => ⟨v, []⟩)

def extractCycle (adj : V → List V) (out : List (Visit V)) : Option (V × List V) :=
  (backEdge adj out).map fun (x, v) => (x.node, through v x.parents)

theorem cycle_sound (nd : s.Nodup) (h : Calls adj s (roots s) t out k)
    (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v) {r : V} {ys : List V}
    (found : extractCycle adj out = some (r, ys)) : Cycle adj r ys := by
  have ready : ∀ x ∈ roots s, Ready adj s x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    simp [Ready, Walk]
  unfold extractCycle at found
  cases b : backEdge adj out with
  | none => simp [b] at found
  | some p =>
    rcases p with ⟨x, v⟩
    rw [b] at found
    cases found
    obtain ⟨hx, adjacent, hv⟩ := back_spec b
    obtain ⟨path, distinct⟩ := h.paths nd symm ready x hx
    refine ⟨?_, distinct.sublist ((through_sublist v x.parents).cons₂ _),
      back_walk (List.mem_of_mem_tail hv) path ((symm _ _).mp adjacent)⟩
    cases hp : x.parents with
    | nil => simp [hp] at hv
    | cons u us =>
      rw [hp, List.tail_cons] at hv
      rw [hp] at distinct
      have ne : u ≠ v := by
        intro e
        exact (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (e.symm ▸ hv)
      rw [through, if_neg ne]
      cases us with
      | nil => simp at hv
      | cons a as => rw [through]; split <;> simp

/- The last visited member of a set has every earlier neighboring member
on its parent chain. -/
omit [DecidableEq V] in
private theorem last_member {C : List V} (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v)
    (pair : out.Pairwise (fun x y => y.node ∈ adj x.node → x.node ∈ y.parents))
    (someC : ∃ x ∈ out, x.node ∈ C) :
    ∃ x ∈ out, x.node ∈ C ∧
      ∀ y ∈ out, y.node ∈ C → y.node ≠ x.node → y.node ∈ adj x.node → y.node ∈ x.parents := by
  induction out with
  | nil => simp at someC
  | cons x xs ih =>
    obtain ⟨first, others⟩ := List.pairwise_cons.mp pair
    by_cases later : ∃ y ∈ xs, y.node ∈ C
    · obtain ⟨z, hz, hzC, all⟩ := ih others later
      refine ⟨z, List.mem_cons_of_mem _ hz, hzC, ?_⟩
      intro y hy hc ne e
      rcases List.mem_cons.mp hy with rfl | hy
      · exact first z hz ((symm _ _).mp e)
      · exact all y hy hc ne e
    · obtain ⟨z, hz, hzC⟩ := someC
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨z, List.mem_cons_self, hzC, ?_⟩
        intro y hy hc ne _
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (ne rfl).elim
        · exact (later ⟨y, hy, hc⟩).elim
      · exact (later ⟨z, hz, hzC⟩).elim

omit [DecidableEq V] in
private theorem closing_edge {r p : V} {xs : List V} (hn : xs ≠ [])
    (walk : Walk adj p (xs ++ [r])) : r ∈ adj (xs.getLast hn) := by
  induction xs generalizing p with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact walk.2.1
    | cons y ys =>
      rw [List.getLast_cons (by simp)]
      exact ih (by simp) walk.2

private def TwoNeighbors (adj : V → List V) (C : List V) (x : V) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ∈ adj x ∧ b ∈ adj x

omit [DecidableEq V] in
private theorem internal_neighbors {C : List V} {r p : V} {xs : List V}
    (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v) (hr : r ∈ C) (hp : p ∈ C)
    (sub : xs ⊆ C) (nd : (p :: xs).Nodup) (avoid : r ∉ xs)
    (enough : xs.length = 1 → p ≠ r) (walk : Walk adj p (xs ++ [r])) :
    ∀ x ∈ xs, TwoNeighbors adj C x := by
  induction xs generalizing p with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    have py : p ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have ry : r ≠ y := fun e => avoid (by simp [e])
    have back := (symm _ _).mp walk.1
    rcases List.mem_cons.mp hx with e | hx
    · subst x
      cases ys with
      | nil => exact ⟨p, hp, r, hr, enough rfl, py, ry, back, walk.2.1⟩
      | cons z zs =>
        have pz : p ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have yz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
        exact ⟨p, hp, z, sub (by simp), pz, py, Ne.symm yz, back, walk.2.1⟩
    · exact ih (sub List.mem_cons_self) (fun _ h => sub (List.mem_cons_of_mem _ h))
        (List.nodup_cons.mp nd).2 (fun h => avoid (List.mem_cons_of_mem _ h))
        (fun _ => Ne.symm ry) walk.2 x hx

omit [DecidableEq V] in
private theorem cycle_neighbors {r : V} {xs : List V} (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v)
    (cyc : Cycle adj r xs) : ∀ x ∈ r :: xs, TwoNeighbors adj (r :: xs) x := by
  obtain ⟨enough, nd, walk⟩ := cyc
  intro x hx
  rcases List.mem_cons.mp hx with eq | hx
  · subst x
    cases xs with
    | nil => simp at enough
    | cons y ys =>
      have nonempty : ys ≠ [] := by intro e; simp [e] at enough
      let z := ys.getLast nonempty
      have zmem : z ∈ ys := List.getLast_mem nonempty
      have ry : r ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      have rz : r ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [e, zmem])
      have yz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (e.symm ▸ zmem)
      exact ⟨y, by simp, z, by simp [zmem], yz, Ne.symm ry, Ne.symm rz,
        walk.1, (symm _ _).mp (closing_edge nonempty walk.2)⟩
  · exact internal_neighbors symm List.mem_cons_self List.mem_cons_self
      (fun _ h => List.mem_cons_of_mem _ h) nd (List.nodup_cons.mp nd).1
      (by omega) walk x hx

theorem cycle_complete (nd : s.Nodup) (h : Calls adj s (roots s) t out k)
    (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v) {r : V} {ys : List V}
    (cyc : Cycle adj r ys) (sub : r :: ys ⊆ s) : extractCycle adj out ≠ none := by
  have covers : ∀ v ∈ r :: ys, ∃ x ∈ out, x.node = v := by
    intro v hv
    have initial : (⟨v, []⟩ : Visit V) ∈ roots s := List.mem_map.mpr ⟨v, sub hv, rfl⟩
    exact h.cover (sub hv) (h.processed nd _ initial)
  obtain ⟨first, hf, he⟩ := covers r List.mem_cons_self
  obtain ⟨x, hx, hc, last⟩ := last_member (C := r :: ys) symm (h.forward_edge nd)
    ⟨first, hf, by simp [he]⟩
  obtain ⟨a, ha, b, hb, ne, ax, bx, ea, eb⟩ := cycle_neighbors symm cyc _ hc
  obtain ⟨p, hp, rfl⟩ := covers a ha
  obtain ⟨q, hq, rfl⟩ := covers b hb
  have ap := last p hp ha ax ea
  have bp := last q hq hb bx eb
  intro none
  have no : backEdge adj out = Option.none := by simpa [extractCycle] using none
  have an := no_back no x hx _ ea
  have bn := no_back no x hx _ eb
  cases e : x.parents <;> simp [e] at ap bp an bn <;> grind

/- The simple specification `backEdge` above mentions a parent-chain membership
test. The implementation uses one visited bit per vertex and the immediate
parent instead. Its scan follows the discovery order, so a marked neighbor is
an ancestor. Only the single returned cycle needs a walk up the parent links. -/
def scanMarked (adj : V → List V) : List V → List (Visit V) → Option (Visit V × V)
  | _, [] => none
  | seen, x :: xs =>
    match (adj x.node).find? (fun v => decide (v ∈ seen ∧ x.parents.head? ≠ some v)) with
    | some v => some (x, v)
    | none => scanMarked adj (x.node :: seen) xs

private def Earlier : List V → List (Visit V) → Prop
  | _, [] => True
  | seen, x :: xs => (∀ v ∈ x.parents, v ∈ seen) ∧ Earlier (x.node :: seen) xs

omit [DecidableEq V] in
private theorem earlier_append {seen : List V} {xs ys : List (Visit V)} (hx : Earlier seen xs)
    (hy : ∀ more, seen ⊆ more → Earlier more ys) : Earlier seen (xs ++ ys) := by
  induction xs generalizing seen with
  | nil => exact hy _ (fun _ h => h)
  | cons x xs ih =>
    exact ⟨hx.1, ih hx.2 (fun more sub => hy more (fun _ h => sub (List.mem_cons_of_mem _ h)))⟩

private theorem Calls.earlier (h : Calls adj s tasks t out k) {seen : List V}
    (init : ∀ x ∈ tasks, x.parents ⊆ seen) : Earlier seen out := by
  induction h generalizing seen with
  | done => exact trivial
  | skip _ _ ih => exact ih fun x hx => init _ (List.mem_cons_of_mem _ hx)
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    have head := init x List.mem_cons_self
    refine ⟨fun _ h => head h, earlier_append (ih₁ ?_) ?_⟩
    · intro y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact List.cons_subset_cons _ head
    · intro more ext
      apply ih₂
      intro z hz _ hv
      exact ext (List.mem_cons_of_mem _ (init z (List.mem_cons_of_mem _ hz) hv))

omit [DecidableEq V] in
private theorem find_same {f g : V → Bool} (vs : List V) (eq : ∀ v ∈ vs, f v = g v) :
    vs.find? f = vs.find? g := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.find?_cons, eq x List.mem_cons_self,
      ih (fun v hv => eq _ (List.mem_cons_of_mem _ hv))]

private theorem scan_correct (seen : List V) (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v)
    (initial : ∀ x ∈ out, ∀ v ∈ seen, v ∈ adj x.node → v ∈ x.parents)
    (pair : out.Pairwise (fun x y => y.node ∈ adj x.node → x.node ∈ y.parents))
    (distinct : ∀ x ∈ out, x.parents.Nodup) (before : Earlier seen out) :
    scanMarked adj seen out = backEdge adj out := by
  induction out generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first, others⟩ := List.pairwise_cons.mp pair
    have head : ∀ v ∈ adj x.node,
        decide (v ∈ seen ∧ x.parents.head? ≠ some v) = decide (v ∈ x.parents.tail) := by
      intro v edge
      have iff₁ : v ∈ seen ↔ v ∈ x.parents :=
        ⟨fun h => initial x List.mem_cons_self v h edge, before.1 v⟩
      have nd := distinct x List.mem_cons_self
      have iff₂ : (v ∈ seen ∧ x.parents.head? ≠ some v) ↔ v ∈ x.parents.tail := by
        rw [iff₁]
        cases e : x.parents with
        | nil => simp
        | cons p ps =>
          rw [e] at nd
          have := (List.nodup_cons.mp nd).1
          simp
          grind
      simp only [iff₂]
    have tail : scanMarked adj (x.node :: seen) xs = backEdge adj xs := by
      refine ih _ ?_ others (fun z hz => distinct z (List.mem_cons_of_mem _ hz)) before.2
      intro z hz v hv edge
      rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact first z hz ((symm _ _).mp edge)
      · exact initial z (List.mem_cons_of_mem _ hz) v hv edge
    rw [scanMarked, backEdge, find_same (adj x.node) head, tail]

private theorem forest_scan (nd : s.Nodup) (h : Calls adj s (roots s) t out k)
    (symm : ∀ u v, v ∈ adj u ↔ u ∈ adj v) :
    scanMarked adj [] out = backEdge adj out := by
  have ready : ∀ x ∈ roots s, Ready adj s x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    simp [Ready, Walk]
  refine scan_correct _ symm (by simp) (h.forward_edge nd)
    (fun x hx => (List.nodup_cons.mp (h.paths nd symm ready x hx).2).2) (h.earlier ?_)
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  simp

private theorem Calls.depth (h : Calls adj s tasks t out k) {n : Nat}
    (init : ∀ x ∈ tasks, x.parents.length + s.length ≤ n) :
    ∀ x ∈ out, x.parents.length + 1 ≤ n := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih fun x hx => init _ (List.mem_cons_of_mem _ hx)
  | @visit x s xs mid t left right a b fresh sub rest ih₁ ih₂ =>
    have root := init x List.mem_cons_self
    have pos := List.length_pos_of_mem fresh
    have count := List.length_erase_of_mem fresh
    intro y hy
    rcases List.mem_cons.mp hy with eq | hy
    · subst y
      omega
    rcases List.mem_append.mp hy with h₁ | h₂
    · apply ih₁ _ y h₁
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      simp only [Visit.child, List.length_cons]
      omega
    · apply ih₂ _ y h₂
      intro z hz
      have := init z (List.mem_cons_of_mem _ hz)
      have := sub.remaining.length_le
      omega

/-- At most n parent links are needed to extract the one reported cycle. -/
theorem cycle_length (h : Calls adj s (roots s) t out k) {r : V} {ys : List V}
    (found : extractCycle adj out = some (r, ys)) : ys.length + 1 ≤ s.length := by
  unfold extractCycle at found
  cases b : backEdge adj out with
  | none => simp [b] at found
  | some p =>
    rcases p with ⟨x, v⟩
    rw [b] at found
    cases found
    have hx := (back_spec b).1
    have bound := h.depth (n := s.length) (by
      intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      simp) x hx
    exact Nat.le_trans (Nat.add_le_add_right (through_sublist v x.parents).length_le 1) bound

/-- All components are processed in one initial stack. On success the result
contains a starting vertex and the rest of a simple cycle, in traversal order. -/
def detectCycle (adj : V → List V) (vs : List V) : Option (V × List V) :=
  let fuel := vs.length + charge (degree adj) vs
  (stackDFS adj fuel (roots vs) vs).bind fun visits =>
    (scanMarked adj [] visits).map fun (x, v) => (x.node, through v x.parents)

theorem cycle_detector {vs : List V} (nd : vs.Nodup) (es : List (V × V))
    (ok : EndsIn es vs) :
    (∀ x ys, detectCycle (row es) vs = some (x, ys) →
      Cycle (row es) x ys ∧ ys.length + 1 ≤ vs.length) ∧
    (∀ x ys, Cycle (row es) x ys → x :: ys ⊆ vs → detectCycle (row es) vs ≠ none) ∧
    ∃ out, stackDFS (row es) (vs.length + 2 * es.length) (roots vs) vs = some out ∧
      out.length = vs.length ∧ charge (fun x => degree (row es) x.node) out = 2 * es.length := by
  obtain ⟨t, out, k, h⟩ := calls_terminate (row es) vs (roots vs)
  have empty : t = [] := by
    cases t with
    | nil => rfl
    | cons u us =>
      have u₀ := h.remaining.subset List.mem_cons_self
      have root : (⟨u, []⟩ : Visit V) ∈ roots vs := List.mem_map.mpr ⟨u, u₀, rfl⟩
      exact (h.processed nd _ root List.mem_cons_self).elim
  subst t
  have cost := h.account
  have bill := h.bill (degree (row es))
  have zero : charge (degree (row es)) [] = 0 := rfl
  simp only [zero, Nat.add_zero, roots, List.length_map, degree_sum nd es ok] at cost bill
  have size := h.bill (fun _ => 1)
  simp only [charge_const, Nat.mul_one, List.length_nil, Nat.add_zero] at size
  have run := h.stack_order
  rw [cost] at run
  simp only [detectCycle, degree_sum nd es ok, run, Option.bind_some, forest_scan nd h (row_symmetric es)]
  exact ⟨fun _ _ found => ⟨cycle_sound nd h (row_symmetric es) found, cycle_length h found⟩,
    fun _ _ => cycle_complete nd h (row_symmetric es), out, rfl, size, bill⟩

end Kleinberg.Traversal
