import Directed

/-! # Chapter 3. Exercises on graphs

The small diagrams are checked by exhaustive permutation enumeration. For
the larger problems we prove reductions to reachability, two-coloring and
strict precedence constraints, with size bounds on the representations.
-/

namespace Kleinberg.GraphExercises

variable {V : Type}

/-! ## Solved Exercise 1 and Exercise 1. Topological order counts -/

namespace Orders

def insertions (v : V) : List V → List (List V)
  | [] => [[v]]
  | x :: xs => (v :: x :: xs) :: (insertions v xs).map (x :: ·)

private theorem insertion_perm {v : V} {s t : List V} (h : s ∈ insertions v t) :
    s.Perm (v :: t) := by
  induction t generalizing s with
  | nil => simp [insertions] at h; exact h ▸ List.Perm.refl _
  | cons x xs ih =>
    simp only [insertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨l, hl, rfl⟩
    · exact .refl _
    · exact ((ih hl).cons x).trans (.swap _ _ _)

private theorem insert_at (v : V) (s t : List V) :
    s ++ v :: t ∈ insertions v (s ++ t) := by
  induction s with
  | nil => cases t <;> simp [insertions]
  | cons x xs ih =>
    simp only [List.cons_append, insertions]
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

def arrangements : List V → List (List V)
  | [] => [[]]
  | x :: xs => (arrangements xs).flatMap (insertions x)

theorem mem_arrangements {s xs : List V} : s ∈ arrangements xs ↔ s.Perm xs := by
  induction xs generalizing s with
  | nil => simp [arrangements, List.perm_nil]
  | cons x xs ih =>
    rw [arrangements, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, h⟩
      exact (insertion_perm h).trans ((ih.mp ht).cons x)
    · intro h
      have hx := h.mem_iff.mpr (List.mem_cons_self (a := x) (l := xs))
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hx
      exact ⟨l ++ r, ih.mpr (List.perm_middle.symm.trans h).cons_inv, insert_at x l r⟩

def orders [DecidableEq V] (vs : List V) (es : List (V × V)) :=
  (arrangements vs).filter fun s => es.all fun e => s.idxOf e.1 < s.idxOf e.2

theorem mem_orders [DecidableEq V] {vs s : List V} {es : List (V × V)} :
    s ∈ orders vs es ↔ s.Perm vs ∧ ∀ e ∈ es, s.idxOf e.1 < s.idxOf e.2 := by
  simp [orders, List.all_eq_true, mem_arrangements]

/-- Node numbers 0,1,… denote a,b,… in the respective figures. -/
def fig39 := orders [0,1,2,3,4] [(0,1),(0,2),(1,4),(2,3),(3,4)]
def fig310 := orders [0,1,2,3,4,5] [(0,1),(0,3),(1,2),(2,5),(3,4),(4,5)]

theorem figure39_count : fig39.Nodup ∧ fig39.length = 3 := by decide +kernel
theorem figure310_count : fig310.Nodup ∧ fig310.length = 6 := by decide +kernel

end Orders

/-! ## Solved Exercise 2. Two robots moving one at a time -/

/-- Reflexive transitive closure by extending a walk at its end. -/
inductive Reach (E : V → V → Prop) (s : V) : V → Prop
  | here : Reach E s s
  | step {u v} : Reach E s u → E u v → Reach E s v

theorem Reach.trans {E : V → V → Prop} {s u v : V}
    (h : Reach E s u) (k : Reach E u v) : Reach E s v := by
  induction k with
  | here => exact h
  | step _ edge ih => exact .step ih edge

namespace Robots

variable (E : V → V → Prop) (r : Nat)

/-- A walk of length at most the specified radius, allowing a shorter walk. -/
def Near : Nat → V → V → Prop
  | 0, x, y => x = y
  | n+1, x, y => x = y ∨ ∃ z, E x z ∧ Near n z y

def Safe (p : V × V) := ¬ Near E r p.1 p.2

inductive Schedule (a b : V) : V → V → Prop
  | start : Safe E r (a,b) → Schedule a b a b
  | left {x y z} : Schedule a b x y → E x z → Safe E r (z,y) → Schedule a b z y
  | right {x y z} : Schedule a b x y → E y z → Safe E r (x,z) → Schedule a b x z

def Move (p q : V × V) : Prop :=
  Safe E r p ∧ Safe E r q ∧
    ((E p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ E p.2 q.2))

theorem schedule_iff {a b c d : V} (initial : Safe E r (a,b)) :
    Schedule E r a b c d ↔ Reach (Move E r) (a,b) (c,d) := by
  have forward : ∀ {x y}, Schedule E r a b x y →
      Reach (Move E r) (a,b) (x,y) ∧ Safe E r (x,y) := by
    intro x y plan
    induction plan with
    | start h => exact ⟨.here, h⟩
    | left _ e h ih => exact ⟨.step ih.1 ⟨ih.2, h, .inl ⟨e, rfl⟩⟩, h⟩
    | right _ e h ih => exact ⟨.step ih.1 ⟨ih.2, h, .inr ⟨rfl, e⟩⟩, h⟩
  have backward : ∀ {p}, Reach (Move E r) (a,b) p → Schedule E r a b p.1 p.2 := by
    intro p walk
    induction walk with
    | here => exact .start initial
    | @step u v _ h ih =>
      obtain ⟨x,y⟩ := u
      obtain ⟨z,w⟩ := v
      change Schedule E r a b z w
      rcases h with ⟨_, safe, ⟨e, eq⟩ | ⟨eq, e⟩⟩
      · change y = w at eq
        subst w
        exact .left ih e safe
      · change x = z at eq
        subst z
        exact .right ih e safe
  exact ⟨fun h => (forward h).1, fun h => backward h⟩

def configurations (vs : List V) := vs.flatMap fun x => vs.map (x, ·)

def candidates (vs : List V) (p : V × V) := vs.map (·, p.2) ++ vs.map (p.1, ·)

theorem configuration_count (vs : List V) :
    (configurations vs).length = vs.length * vs.length := by
  suffices ∀ xs : List V, (xs.flatMap fun x => vs.map (x, ·)).length =
      xs.length * vs.length from this vs
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem candidates_complete (vs : List V) (all : ∀ v, v ∈ vs) {p q : V × V}
    (h : Move E r p q) : q ∈ candidates vs p := by
  obtain ⟨x,y⟩ := q
  apply List.mem_append.mpr
  rcases h.2.2 with ⟨_,e⟩ | ⟨e,_⟩
  · exact .inl (List.mem_map.mpr ⟨x, all x, Prod.ext rfl e⟩)
  · exact .inr (List.mem_map.mpr ⟨y, all y, Prod.ext e rfl⟩)

theorem move_checks (vs : List V) :
    ((configurations vs).flatMap (candidates vs)).length = 2 * vs.length ^ 3 := by
  have count (ps : List (V × V)) :
      (ps.flatMap (candidates vs)).length = ps.length * (vs.length + vs.length) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
        Nat.add_comm]
      simp [candidates]
  rw [count, configuration_count, ← Nat.two_mul, Nat.mul_left_comm, Nat.pow_succ,
    Nat.pow_two]

end Robots

/-! ## Exercise 4. Same/different judgments reduce to two-coloring

Make one extra vertex for the complement of each specimen. A “same” judgment
connects a vertex to the complement of its counterpart. A “different” judgment
connects the original vertices. Ambiguous pairs supply no constraint.
-/

namespace Species

structure Judgment (V : Type) where
  left : V
  right : V
  different : Bool

def Consistent (js : List (Judgment V)) :=
  ∃ color : V → Bool, ∀ j ∈ js, (color j.left != color j.right) = j.different

def constraint (j : Judgment V) : (V × Bool) × (V × Bool) :=
  ((j.left, false), (j.right, !j.different))

def edges (vs : List V) (js : List (Judgment V)) :=
  vs.map (fun v => ((v, false), (v, true))) ++ js.map constraint

def Colorable (es : List (V × V)) :=
  ∃ color : V → Bool, ∀ e ∈ es, color e.1 ≠ color e.2

theorem edges_count (vs : List V) (js : List (Judgment V)) :
    (edges vs js).length = vs.length + js.length := by simp [edges]

private theorem constraint_iff (a b d : Bool) :
    (a != b) = d ↔ a ≠ (b ^^ !d) := by cases a <;> cases b <;> cases d <;> decide

theorem consistent_iff (vs : List V) (all : ∀ v, v ∈ vs) (js : List (Judgment V)) :
    Consistent js ↔ Colorable (edges vs js) := by
  constructor
  · rintro ⟨color, ok⟩
    refine ⟨fun p => color p.1 ^^ p.2, ?_⟩
    intro e he
    simp only [edges, List.mem_append, List.mem_map] at he
    rcases he with ⟨v, _, rfl⟩ | ⟨j, hj, rfl⟩
    · change (color v ^^ false) ≠ (color v ^^ true)
      cases color v <;> decide
    · simpa [constraint] using (constraint_iff _ _ _).mp (ok j hj)
  · rintro ⟨color, ok⟩
    have complement (v : V) (t : Bool) : color (v,t) = (color (v,false) ^^ t) := by
      have h := ok ((v,false),(v,true))
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v, all v, rfl⟩)))
      change color (v,false) ≠ color (v,true) at h
      cases t
      · simp
      · cases h₁ : color (v,false) <;> cases h₂ : color (v,true) <;> simp_all
    refine ⟨fun v => color (v,false), ?_⟩
    intro j hj
    have h := ok (constraint j) (List.mem_append.mpr (.inr (List.mem_map_of_mem hj)))
    change color (j.left,false) ≠ color (j.right,!j.different) at h
    rw [complement j.right] at h
    exact (constraint_iff _ _ _).mpr h

end Species

/-! ## Exercise 5. Binary trees, including nodes with one child -/

inductive BinaryTree where
  | leaf
  | unary (child : BinaryTree)
  | fork (left right : BinaryTree)

namespace BinaryTree

def leaves : BinaryTree → Nat
  | .leaf => 1
  | .unary t => leaves t
  | .fork l r => leaves l + leaves r

def forks : BinaryTree → Nat
  | .leaf => 0
  | .unary t => forks t
  | .fork l r => forks l + forks r + 1

theorem leaves_eq_forks_add_one (t : BinaryTree) : t.leaves = t.forks + 1 := by
  induction t with
  | leaf => rfl
  | unary t ih => exact ih
  | fork l r hl hr => simp only [leaves, forks, hl, hr]; omega

end BinaryTree

/-! ## Exercise 6. A common BFS and DFS tree contains every edge

The DFS property compares the endpoints of every edge by ancestry. The BFS
property limits the difference of their levels to one.
-/

namespace CommonTree

inductive Descends (child : V → V → Prop) (a : V) : V → Prop
  | immediate {b} : child a b → Descends child a b
  | more {b c} : Descends child a b → child b c → Descends child a c

variable {child : V → V → Prop} {depth : V → Nat}

theorem direct_or_deep (level : ∀ a b, child a b → depth b = depth a + 1)
    {a b} (h : Descends child a b) :
    depth b = depth a + 1 ∧ child a b ∨ depth a + 2 ≤ depth b := by
  induction h with
  | immediate e => exact .inl ⟨level _ _ e, e⟩
  | more _ e ih =>
    have step := level _ _ e
    right
    omega

theorem graph_eq_tree (edge : V → V → Prop)
    (level : ∀ a b, child a b → depth b = depth a + 1)
    (subgraph : ∀ a b, child a b → edge a b ∧ edge b a)
    (dfs : ∀ a b, edge a b → Descends child a b ∨ Descends child b a)
    (bfs : ∀ a b, edge a b → depth a ≤ depth b + 1 ∧ depth b ≤ depth a + 1)
    (a b : V) : edge a b ↔ child a b ∨ child b a := by
  constructor
  · intro h
    have limits := bfs a b h
    rcases dfs a b h with down | up
    · left
      rcases direct_or_deep level down with ⟨_, e⟩ | deep
      · exact e
      · omega
    · right
      rcases direct_or_deep level up with ⟨_, e⟩ | deep
      · exact e
      · omega
  · rintro (e | e)
    · exact (subgraph _ _ e).1
    · exact (subgraph _ _ e).2

end CommonTree

/-! ## Exercise 7. Minimum degree at least half the population

For a nonedge uv, both neighborhoods omit u. If they were disjoint they
would contain at most n − 1 vertices between them, a contradiction.
-/

namespace Density

private theorem count_disjoint (p q : V → Bool) (vs : List V)
    (h : ∀ i, p i = true → q i ≠ true) :
    vs.countP p + vs.countP q ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons i vs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    by_cases pi : p i = true
    · rw [if_pos pi, if_neg (h i pi)]
      omega
    · rw [if_neg pi]
      split <;> omega

private theorem count_disjoint_missing (p q : V → Bool) (vs : List V)
    (h : ∀ i, p i = true → q i ≠ true) {u : V} (hu : u ∈ vs)
    (hp : p u = false) (hq : q u = false) :
    vs.countP p + vs.countP q < vs.length := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu
  simp only [List.countP_append, List.countP_cons, hp, hq, Bool.false_eq_true,
    ↓reduceIte, List.length_append, List.length_cons]
  have := count_disjoint p q a h
  have := count_disjoint p q b h
  omega

theorem adjacent_or_common (vs : List V) (all : ∀ v, v ∈ vs)
    (adj : V → V → Bool) (symm : ∀ i j, adj i j = adj j i)
    (simple : ∀ v, adj v v = false)
    (dense : ∀ v, vs.length ≤ 2 * vs.countP (adj v)) (u v : V) :
    adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true := by
  cases e : adj u v with
  | true => exact .inl rfl
  | false =>
    right
    apply Classical.byContradiction
    intro nope
    have disjoint (w : V) (h : adj u w = true) (k : adj v w = true) :=
      nope ⟨w, h, (symm w v).trans k⟩
    have small := count_disjoint_missing _ _ vs disjoint (all u) (simple u) ((symm v u).trans e)
    have := dense u
    have := dense v
    omega

theorem connected_even (vs : List V) (all : ∀ v, v ∈ vs) (k : Nat)
    (even : vs.length = 2 * k)
    (adj : V → V → Bool) (symm : ∀ i j, adj i j = adj j i)
    (simple : ∀ v, adj v v = false) (half : ∀ v, k ≤ vs.countP (adj v))
    (u v : V) : Reach (fun a b => adj a b = true) u v := by
  have dense (x) : vs.length ≤ 2 * vs.countP (adj x) := by have := half x; omega
  rcases adjacent_or_common vs all adj symm simple dense u v with edge | ⟨w, e, f⟩
  · exact .step .here edge
  · exact .step (.step .here e) f

end Density

/-! ## Exercise 11. Temporal reachability

Restrict the sorted input to the query window. At a shared timestamp, all
contacts are bidirectional. Only *consecutive* times need a waiting arc.
-/

namespace Temporal

abbrev Trace (V : Type) := List (V × V × Nat)

def Contact (log : Trace V) (u v : V) (t : Nat) :=
  (u,v,t) ∈ log ∨ (v,u,t) ∈ log

inductive Journey (log : Trace V) (s : V × Nat) : V × Nat → Prop
  | start : Journey log s s
  | hop {p : V × Nat} {b t} : Journey log s p → p.2 ≤ t →
      Contact log p.1 b t → Journey log s (b,t)

/-- Record each endpoint of each contact, plus the two query endpoints. -/
def stamps (s z : V × Nat) (log : Trace V) : List (V × Nat) :=
  s :: (log.flatMap fun (u,v,t) => [(u,t), (v,t)]) ++ [z]

theorem stamp_count (s z : V × Nat) (log : Trace V) :
    (stamps s z log).length = 2 * log.length + 2 := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    simp only [stamps, List.length_cons, List.length_nil, List.length_append, List.flatMap_cons] at ih ⊢
    omega

def consecutive : List Nat → List (Nat × Nat)
  | [] | [_] => []
  | a :: b :: more => (a,b) :: consecutive (b :: more)

theorem wait_count (ts : List Nat) : (consecutive ts).length ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases ts with
    | nil => simp [consecutive]
    | cons u more => exact Nat.succ_le_succ ih

private theorem forward_time {ts : List Nat} (sorted : ts.Pairwise (· ≤ ·))
    {a b} (e : (a,b) ∈ consecutive ts) : a ≤ b := by
  induction ts with
  | nil => simp [consecutive] at e
  | cons t ts ih =>
    cases ts with
    | nil => simp [consecutive] at e
    | cons u rest =>
      rw [consecutive, List.mem_cons] at e
      rcases e with eq | e
      · cases eq; exact (List.pairwise_cons.mp sorted).1 b (by simp)
      · exact ih (List.pairwise_cons.mp sorted).2 e

private theorem walk_forward (u : V) (arc : V × Nat → V × Nat → Prop) (ts : List Nat)
    (sorted : ts.Pairwise (· ≤ ·))
    (link : ∀ a b, (a,b) ∈ consecutive ts → arc (u,a) (u,b)) {x y}
    (hx : x ∈ ts) (hy : y ∈ ts) (le : x ≤ y) : Reach arc (u,x) (u,y) := by
  induction ts generalizing x y with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨minimum, order⟩ := List.pairwise_cons.mp sorted
    have tail (a b) (h : (a,b) ∈ consecutive ts) : arc (u,a) (u,b) := by
      cases ts with
      | nil => simp [consecutive] at h
      | cons a rest => exact link _ _ (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hy with rfl | hyTail
    · have eq : x = y := by
        rcases List.mem_cons.mp hx with e | e
        · exact e
        · exact Nat.le_antisymm le (minimum _ e)
      subst x
      exact .here
    rcases List.mem_cons.mp hx with rfl | hx
    · cases ts with
      | nil => contradiction
      | cons a rest =>
        have h : a ≤ y := by
          rcases List.mem_cons.mp hyTail with rfl | h
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp order).1 _ h
        exact Reach.trans (.step .here (link _ a (by simp [consecutive])))
          (ih order tail (by simp) hyTail h)
    · exact ih order tail hx hyTail le

variable [DecidableEq V]

def timeline (events : List (V × Nat)) (u : V) :=
  (events.filter fun e => e.1 == u).map Prod.snd

theorem on_timeline (events : List (V × Nat)) (u : V) (t : Nat) :
    t ∈ timeline events u ↔ (u,t) ∈ events := by
  simp [timeline, List.mem_map, List.mem_filter]

def Sorted (events : List (V × Nat)) := events.Pairwise (fun i j => i.2 ≤ j.2)

theorem sorted_timeline {events : List (V × Nat)} (h : Sorted events) (u : V) :
    (timeline events u).Pairwise (· ≤ ·) :=
  List.pairwise_map.mpr (List.Pairwise.filter _ h)

inductive Arc (log : Trace V) (events : List (V × Nat)) : V × Nat → V × Nat → Prop
  | wait {u a b} : (a,b) ∈ consecutive (timeline events u) → Arc log events (u,a) (u,b)
  | exchange {u v t} : Contact log u v t → Arc log events (u,t) (v,t)

theorem temporal_iff (log : Trace V) (s z : V × Nat) (sorted : Sorted (stamps s z log)) :
    (∃ t, t ≤ z.2 ∧ Journey log s (z.1,t)) ↔ Reach (Arc log (stamps s z log)) s z := by
  let events := stamps s z log
  have wait (u : V) (x y : Nat) (hx : (u,x) ∈ events) (hy : (u,y) ∈ events)
      (le : x ≤ y) : Reach (Arc log events) (u,x) (u,y) :=
    walk_forward u _ _ (sorted_timeline sorted u) (fun _ _ h => .wait h)
      ((on_timeline _ _ _).mpr hx) ((on_timeline _ _ _).mpr hy) le
  have present {u v : V} {t : Nat} (h : Contact log u v t) :
      (u,t) ∈ events ∧ (v,t) ∈ events := by
    rcases h with h | h <;> constructor <;>
      exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_, h, by simp⟩)))
  have forward {p} (h : Journey log s p) : Reach (Arc log events) s p ∧ p ∈ events := by
    induction h with
    | start => exact ⟨.here, by simp [events, stamps]⟩
    | @hop p b t _ le c ih =>
      have ends := present c
      exact ⟨.step (ih.1.trans (wait p.1 p.2 t ih.2 ends.1 le)) (.exchange c), ends.2⟩
  have backward {p} (h : Reach (Arc log events) s p) :
      ∃ t, t ≤ p.2 ∧ Journey log s (p.1,t) := by
    induction h with
    | here => exact ⟨s.2, Nat.le_refl _, .start⟩
    | step _ edge ih =>
      rcases ih with ⟨t, le, path⟩
      cases edge with
      | @wait u a b e =>
        exact ⟨t, Nat.le_trans le (forward_time (sorted_timeline sorted u) e), path⟩
      | exchange c => exact ⟨_, Nat.le_refl _, .hop path le c⟩
  refine ⟨?_, backward⟩
  rintro ⟨t, le, h⟩
  obtain ⟨path, ht⟩ := forward h
  exact path.trans (wait z.1 t z.2 ht (by simp [events, stamps]) le)

/-- The first printed example needs two successive contacts at the same time. -/
theorem simultaneous_example :
    Journey [(1,2,4), (2,4,8), (3,4,8)] (1,2) (3,8) := by
  apply Journey.hop (p := (4,8)) _ (by decide) (by simp [Contact])
  apply Journey.hop (p := (2,4)) _ (by decide) (by simp [Contact])
  exact .hop .start (by decide) (by simp [Contact])

theorem reversed_times_example (t : Nat) :
    ¬ Journey [(2,3,8), (1,4,12), (1,2,14)] (1,2) (3,t) := by
  suffices ∀ p : Nat × Nat, Journey [(2,3,8), (1,4,12), (1,2,14)] (1,2) p →
      p.1 = 1 ∨ p.1 = 4 ∨ p.1 = 2 ∧ p.2 = 14 by
    intro h
    simpa using this _ h
  intro p h
  induction h with
  | start => exact .inl rfl
  | hop _ time edge ih =>
    simp only [Contact, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at edge
    simp only
    grind

end Temporal

/-! ## Exercise 12. Oral histories reduce to a DAG on birth and death events -/

namespace History

inductive Fact (V : Type) where
  | before (i j : V)
  | overlap (i j : V)

/-- We use strict precedence for 'before' and positive duration for overlap. -/
def TrueAt (birth death : V → Nat) : Fact V → Prop
  | .before i j => death i < birth j
  | .overlap i j => birth i < death j ∧ birth j < death i

def Fits (facts : List (Fact V)) (birth death : V → Nat) :=
  (∀ i, birth i < death i) ∧ ∀ f ∈ facts, TrueAt birth death f

/-- False denotes birth and true denotes death. -/
abbrev Event (V : Type) := V × Bool

def constraints : Fact V → List (Event V × Event V)
  | .before i j => [((i,true),(j,false))]
  | .overlap i j => [((i,false),(j,true)), ((j,false),(i,true))]

def edges (people : List V) (facts : List (Fact V)) :=
  people.map (fun v => ((v,false),(v,true))) ++ facts.flatMap constraints

theorem edge_bound (people : List V) (facts : List (Fact V)) :
    (edges people facts).length ≤ people.length + 2 * facts.length := by
  induction facts with
  | nil => simp [edges]
  | cons f fs ih =>
    cases f <;>
      simp only [edges, List.length_append, List.length_map, List.flatMap_cons, constraints,
        List.length_cons, List.length_nil] at ih ⊢ <;> omega

def events (people : List V) :=
  people.map (·,false) ++ people.map (·,true)

theorem enumeration {people : List V} (ev : Directed.Enumeration people) :
    Directed.Enumeration (events people) := by
  constructor
  · rw [events, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ev.unique.imp (fun ne eq => ne (congrArg Prod.fst eq)))
    · exact List.pairwise_map.mpr (ev.unique.imp (fun ne eq => ne (congrArg Prod.fst eq)))
    · simp
  · rintro ⟨v,b⟩
    cases b <;> simp [events, ev.full]

variable [DecidableEq V]

def graph (people : List V) (facts : List (Fact V)) : Directed.Graph (Event V) :=
  fun i => ((edges people facts).filter fun e => e.1 == i).map Prod.snd

theorem edge_iff {people : List V} {facts : List (Fact V)} (i j : Event V) :
    j ∈ graph people facts i ↔ (i,j) ∈ edges people facts := by
  simp [graph]

theorem rank_iff {people : List V} (ev : Directed.Enumeration people)
    (facts : List (Fact V)) (date : Event V → Nat) :
    (∀ i j, j ∈ graph people facts i → date i < date j) ↔
      Fits facts (fun i => date (i,false)) (fun i => date (i,true)) := by
  simp only [edge_iff]
  constructor
  · intro order
    constructor
    · intro i
      exact order _ _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, ev.full _, rfl⟩)))
    · intro f hf
      have valid (x y) (h : (x,y) ∈ constraints f) :=
        order x y (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨f, hf, h⟩)))
      cases f with
      | before i j => exact valid (i,true) (j,false) (by simp [constraints])
      | overlap i j => exact ⟨valid (i,false) (j,true) (by simp [constraints]),
          valid (j,false) (i,true) (by simp [constraints])⟩
  · rintro ⟨life, valid⟩ i j h
    simp only [edges, List.mem_append, List.mem_map, List.mem_flatMap] at h
    rcases h with ⟨v, _, e⟩ | ⟨f, hf, e⟩
    · cases e
      exact life v
    · have h := valid f hf
      cases f <;> simp [constraints, TrueAt] at h e <;> grind

private def position {W : Type} [DecidableEq W] (order : List W) (x : W) :=
  order.idxOf x

/-- Return dates by taking the topological positions of the two event vertices. -/
def proposedDate (people : List V) (facts : List (Fact V)) (i : Event V) :=
  position (Directed.topSort (graph people facts) (events people)) i

theorem consistent_iff_dag {people : List V} (ev : Directed.Enumeration people)
    (facts : List (Fact V)) :
    (∃ birth death, Fits facts birth death) ↔ Directed.DAG (graph people facts) := by
  constructor
  · rintro ⟨birth, death, h⟩
    let time : Event V → Nat := fun (x,b) => if b then death x else birth x
    exact Directed.rank_implies_dag time ((rank_iff ev facts time).mpr h)
  · intro dag
    exact ⟨_, _, (rank_iff ev facts (proposedDate people facts)).mp
      (Directed.topSort_correct (enumeration ev) dag).2⟩

theorem proposed_dates_correct {people : List V} (ev : Directed.Enumeration people)
    (facts : List (Fact V)) :
    Fits facts (fun i => proposedDate people facts (i,false))
      (fun i => proposedDate people facts (i,true)) ↔ ∃ birth death, Fits facts birth death := by
  constructor
  · exact fun h => ⟨_, _, h⟩
  · intro h
    exact (rank_iff ev facts _).mp
      (Directed.topSort_correct (enumeration ev) ((consistent_iff_dag ev facts).mp h)).2

end History

end Kleinberg.GraphExercises
