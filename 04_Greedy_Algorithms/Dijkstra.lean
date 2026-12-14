import Mathlib.Data.List.MinMax
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WithBot

/-! # Kleinberg & Tardos, §4.4. Dijkstra's algorithm

Edges are directed pairs. The reference algorithm scans the whole frontier,
storing each route in reverse order. The priority-queue analysis below
accounts separately for incremental relaxation, also used in §4.5 by Prim.
All proofs work over ordered additive cost domains, including the reals.
-/

namespace Kleinberg.Greedy.Dijkstra

variable {V W : Type*} [DecidableEq V] [LinearOrder W]
  [AddCommMonoid W] [IsOrderedAddMonoid W]

/-- The competing routes may repeat vertices. The algorithm's own routes
will be proved simple. -/
inductive Route (E : List (V × V)) (w : V → V → W) (s : V) :
    V → W → List V → Prop where
  | start : Route E w s s 0 [s]
  | step {x y c p} (prev : Route E w s x c p) (edge : (x,y) ∈ E) :
      Route E w s y (c + w x y) (y :: p)

def Nonnegative (E : List (V × V)) (w : V → V → W) : Prop :=
  ∀ x y, (x,y) ∈ E → 0 ≤ w x y

def Reachable (E : List (V × V)) (w : V → V → W) (s : V) : Prop :=
  ∀ v, ∃ c p, Route E w s v c p

structure State (V W : Type*) where
  settled : List V
  dist : V → W
  path : V → List V

def initial (s : V) : State V W := ⟨[s], fun _ => 0, fun _ => [s]⟩

def price (w : V → V → W) (A : State V W) (e : V × V) :=
  A.dist e.1 + w e.1 e.2

def frontier (E : List (V × V)) (S : List V) :=
  E.filter fun e => decide (e.1 ∈ S ∧ e.2 ∉ S)

def extend (w : V → V → W) (A : State V W) (e : V × V) : State V W :=
  ⟨e.2 :: A.settled, Function.update A.dist e.2 (price w A e),
    Function.update A.path e.2 (e.2 :: A.path e.1)⟩

/-- All tie choices are permitted. -/
inductive Run (E : List (V × V)) (w : V → V → W) (s : V) : State V W → Prop where
  | start : Run E w s (initial s)
  | step {A e} (before : Run E w s A) (cross : e ∈ frontier E A.settled)
      (greedy : ∀ f ∈ frontier E A.settled, price w A e ≤ price w A f) :
      Run E w s (extend w A e)

def Shortest (E : List (V × V)) (w : V → V → W) (s : V) (A : State V W) (u : V) : Prop :=
  Route E w s u (A.dist u) (A.path u) ∧ (A.path u).Nodup ∧ A.path u ⊆ A.settled ∧
  ∀ c p, Route E w s u c p → A.dist u ≤ c

variable {E : List (V × V)} {w : V → V → W} {s u : V} {A : State V W}

theorem mem_frontier {e : V × V} {S : List V} :
    e ∈ frontier E S ↔ e ∈ E ∧ e.1 ∈ S ∧ e.2 ∉ S := by
  simp [frontier]

omit [DecidableEq V] in
theorem Route.nonnegative (nn : Nonnegative E w) {c : W} {p : List V}
    (h : Route E w s u c p) : 0 ≤ c := by
  induction h with
  | start => exact le_rfl
  | step _ edge ih => exact add_nonneg ih (nn _ _ edge)

omit [IsOrderedAddMonoid W] in
theorem Run.root (h : Run E w s A) : s ∈ A.settled := by
  induction h with
  | start => exact List.mem_cons_self
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

omit [IsOrderedAddMonoid W] in
theorem Run.nodup (h : Run E w s A) : A.settled.Nodup := by
  induction h with
  | start => exact List.nodup_singleton _
  | step _ cross _ ih => exact List.nodup_cons.mpr ⟨(mem_frontier.mp cross).2.2, ih⟩

/-- Every route ending outside the settled set crosses its boundary at a
price bounded by the cost of the whole route, even with zero-length edges. -/
theorem first_crossing (nn : Nonnegative E w) (root : s ∈ A.settled)
    (correct : ∀ x ∈ A.settled, Shortest E w s A x)
    {c : W} {p : List V} (route : Route E w s u c p) (outside : u ∉ A.settled) :
    ∃ e ∈ frontier E A.settled, price w A e ≤ c := by
  induction route with
  | start => exact (outside root).elim
  | @step x y cost path prev edge ih =>
    by_cases inside : x ∈ A.settled
    · exact ⟨(x,y), mem_frontier.mpr ⟨edge, inside, outside⟩,
        add_le_add_right ((correct x inside).2.2.2 _ _ prev) _⟩
    · obtain ⟨e, he, bound⟩ := ih inside
      exact ⟨e, he, bound.trans (le_add_of_nonneg_right (nn _ _ edge))⟩

/-- (4.14) Every settled vertex has a stored simple shortest path, at every
intermediate stage, regardless of ties. -/
theorem Run.shortest (h : Run E w s A) (nn : Nonnegative E w) :
    ∀ x ∈ A.settled, Shortest E w s A x := by
  induction h with
  | start =>
    intro x hx
    have eq : x = s := List.mem_singleton.mp hx
    subst x
    exact ⟨.start, List.nodup_singleton _, fun _ h => h, fun _ _ route => route.nonnegative nn⟩
  | @step A e before cross greedy ih =>
    obtain ⟨edge, inside, outside⟩ := mem_frontier.mp cross
    intro x hx
    rcases List.mem_cons.mp hx with eq | old
    · subst x
      obtain ⟨route, simple, sub, _⟩ := ih e.1 inside
      simp only [Shortest, extend, Function.update_self]
      refine ⟨.step route edge, List.nodup_cons.mpr ⟨fun h => outside (sub h), simple⟩,
        List.cons_subset_cons _ sub, ?_⟩
      intro c p alt
      obtain ⟨f, hf, bound⟩ := first_crossing nn before.root ih alt outside
      exact (greedy f hf).trans bound
    · have ne : x ≠ e.2 := fun eq => outside (eq ▸ old)
      obtain ⟨route, simple, sub, bound⟩ := ih x old
      simp only [Shortest, extend, Function.update_of_ne ne]
      exact ⟨route, simple, List.subset_cons_of_subset _ sub, bound⟩

def runSteps (E : List (V × V)) (w : V → V → W) : Nat → State V W → State V W
  | 0, A => A
  | n + 1, A =>
    match (frontier E A.settled).argmin (price w A) with
    | none => A
    | some e => runSteps E w n (extend w A e)

variable [Fintype V]

def dijkstra (E : List (V × V)) (w : V → V → W) (s : V) :=
  runSteps E w (Fintype.card V - 1) (initial s)

theorem runSteps_complete (nn : Nonnegative E w) (connected : Reachable E w s)
    (h : Run E w s A) (fuel : Nat) (enough : Fintype.card V ≤ A.settled.length + fuel) :
    Run E w s (runSteps E w fuel A) ∧ ∀ x, x ∈ (runSteps E w fuel A).settled := by
  induction fuel generalizing A with
  | zero =>
    refine ⟨h, fun x => ?_⟩
    by_contra miss
    change x ∉ A.settled at miss
    have longer := (List.nodup_cons.mpr ⟨miss, h.nodup⟩).length_le_card
    simp only [List.length_cons] at longer
    omega
  | succ n ih =>
    rw [runSteps]
    cases arg : (frontier E A.settled).argmin (price w A) with
    | none =>
      refine ⟨h, fun x => ?_⟩
      by_contra miss
      obtain ⟨c, p, route⟩ := connected x
      obtain ⟨e, he, _⟩ := first_crossing nn h.root (h.shortest nn) route miss
      rw [List.argmin_eq_none.mp arg] at he
      contradiction
    | some e =>
      obtain ⟨cross, greedy, _⟩ := List.argmin_eq_some_iff.mp arg
      apply ih (.step h cross greedy)
      simp only [extend, List.length_cons]
      omega

theorem dijkstra_correct (nn : Nonnegative E w) (connected : Reachable E w s) :
    Run E w s (dijkstra E w s) ∧ ∀ x, Shortest E w s (dijkstra E w s) x := by
  obtain ⟨h, all⟩ := runSteps_complete nn connected .start (Fintype.card V - 1)
    (by simp only [initial, List.length_cons, List.length_nil]; omega)
  exact ⟨h, fun x => h.shortest nn x (all x)⟩

end Kleinberg.Greedy.Dijkstra

namespace Kleinberg.Greedy.FrontierQueue

/-! ### Maintaining the keys

For Dijkstra use the score d(u) + w(u,v). For Prim use w(u,v).
A key is infinity until the vertex has an incoming edge from the explored set.
-/

variable {V W : Type*} [DecidableEq V] [LinearOrder W]

def Exact (E : List (V × V)) (S : List V) (score : V → V → W)
    (key : V → WithTop W) : Prop :=
  ∀ v ∉ S, (∀ u ∈ S, (u,v) ∈ E → key v ≤ (score u v : WithTop W)) ∧
    (key v = ⊤ ∨ ∃ u ∈ S, (u,v) ∈ E ∧ key v = (score u v : WithTop W))

def relax (E : List (V × V)) (score : V → V → W)
    (key : V → WithTop W) (x v : V) : WithTop W :=
  if (x,v) ∈ E then min (key v) (score x v : WithTop W) else key v

variable {E : List (V × V)} {S : List V} {key : V → WithTop W} {score : V → V → W}

omit [DecidableEq V] in
theorem empty_keys (E : List (V × V)) (score : V → V → W) :
    Exact E [] score (fun _ => ⊤) := by
  intro v _
  exact ⟨by simp, .inl rfl⟩

/-- Only the newly settled row needs to be scanned. Existing scores for the
old settled set are preserved, even when extending Dijkstra's distance map. -/
theorem Exact.after_insert (h : Exact E S score key) (x : V)
    (next : V → V → W) (unchanged : ∀ u ∈ S, ∀ v, next u v = score u v) :
    Exact E (x :: S) next (relax E next key x) := by
  intro v hv
  obtain ⟨bound, witness⟩ := h v (fun hv' => hv (List.mem_cons_of_mem _ hv'))
  have old : key v = ⊤ ∨ ∃ u ∈ x :: S, (u,v) ∈ E ∧ key v = (next u v : WithTop W) := by
    rcases witness with inf | ⟨u, hu, edge, he⟩
    · exact .inl inf
    · exact .inr ⟨u, List.mem_cons_of_mem _ hu, edge, by rw [unchanged u hu, he]⟩
  constructor
  · intro u hu edge
    rcases List.mem_cons.mp hu with eq | hu
    · subst u
      rw [relax, if_pos edge]
      exact min_le_right _ _
    · rw [unchanged _ hu]
      apply le_trans _ (bound u hu edge)
      unfold relax
      split
      · exact min_le_left _ _
      · exact le_rfl
  · unfold relax
    split
    · next edge =>
      rcases le_total (key v) (next x v : WithTop W) with le | le
      · rw [min_eq_left le]
        exact old
      · rw [min_eq_right le]
        exact .inr ⟨x, List.mem_cons_self, edge, rfl⟩
    · exact old

omit [DecidableEq V] in
theorem Exact.extract (h : Exact E S score key) {v : V} (out : v ∉ S)
    (least : ∀ y ∉ S, key v ≤ key y)
    (front : ∃ a ∈ S, ∃ b ∉ S, (a,b) ∈ E) :
    ∃ u ∈ S, (u,v) ∈ E ∧ key v = (score u v : WithTop W) ∧
      ∀ a ∈ S, ∀ b ∉ S, (a,b) ∈ E → score u v ≤ score a b := by
  have bound : ∀ a ∈ S, ∀ b ∉ S, (a,b) ∈ E → key v ≤ (score a b : WithTop W) :=
    fun a ha b hb edge => (least b hb).trans ((h b hb).1 a ha edge)
  rcases (h v out).2 with inf | ⟨u, hu, edge, eq⟩
  · obtain ⟨a, ha, b, hb, e⟩ := front
    have le := bound a ha b hb e
    rw [inf] at le
    exact (not_le_of_gt (WithTop.coe_lt_top _) le).elim
  · refine ⟨u, hu, edge, eq, ?_⟩
    intro a ha b hb e
    apply WithTop.coe_le_coe.mp
    rw [← eq]
    exact bound a ha b hb e

open Dijkstra in
theorem dijkstra_keys [AddCommMonoid W] {w : V → V → W} {A : State V W} {e : V × V}
    (h : Exact E A.settled (fun u v => A.dist u + w u v) key)
    (crossing : e ∈ frontier E A.settled) :
    let B := extend w A e
    Exact E B.settled (fun u v => B.dist u + w u v)
      (relax E (fun u v => B.dist u + w u v) key e.2) := by
  apply h.after_insert
  intro u hu v
  have ne : u ≠ e.2 := fun eq => (mem_frontier.mp crossing).2.2 (eq ▸ hu)
  simp only [extend, Function.update_of_ne ne]

theorem prim_keys (h : Exact E S score key) (x : V) :
    Exact E (x :: S) score (relax E score key x) :=
  h.after_insert x score (fun _ _ _ => rfl)

/-! ### Queue-operation counts

Read a settling order from right to left, as in Dijkstra.State. An undirected
edge is stored once for accounting and scanned at both endpoints. A change
can occur only at the first endpoint, when the other is still in the queue.
-/

abbrev Event (V : Type*) := V → List V → V × V → Bool

def count (E : List (V × V)) (event : Event V) : List V → Nat
  | [] => 0
  | x :: done => count E event done + (E.filter (event x done)).length

omit [DecidableEq V] in
private theorem filter_split (es : List (V × V)) (p q r : V × V → Bool)
    (hq : ∀ e, q e → p e) (hr : ∀ e, r e → p e)
    (disjoint : ∀ e, q e → ¬ r e) :
    (es.filter q).length + (es.filter r).length ≤ (es.filter p).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := hq e
    have := hr e
    have := disjoint e
    simp only [List.filter_cons]
    split <;> split <;> split <;> grind

omit [DecidableEq V] in
private theorem tickets (event : Event V) (live : List V → V × V → Bool)
    (decreasing : ∀ x S e, live (x :: S) e → live S e)
    (spend : ∀ x S e, x ∉ S → event x S e → live S e ∧ ¬ live (x :: S) e)
    (E : List (V × V)) (nd : S.Nodup) :
    count E event S + (E.filter (live S)).length ≤ E.length := by
  induction S with
  | nil => simpa [count] using List.length_filter_le (live []) E
  | cons x S ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have step := filter_split E (live S) (event x S) (live (x :: S))
      (fun e h => (spend x S e fresh h).1) (decreasing x S)
      (fun e h => (spend x S e fresh h).2)
    rw [count]
    have := ih rest
    omega

def scan (endpoint : V × V → V) : Event V := fun x _ e => decide (endpoint e = x)

def eligible (both : Bool) : Event V := fun x done e =>
  decide ((e.1 = x ∧ e.2 ∉ x :: done) ∨ (both = true ∧ e.2 = x ∧ e.1 ∉ x :: done))

theorem scans_le (E : List (V × V)) (nd : S.Nodup) (endpoint : V × V → V) :
    count E (scan endpoint) S ≤ E.length := by
  have bound := tickets (scan endpoint) (fun done e => decide (endpoint e ∉ done))
    (by simp) (by simp [scan]; grind) E nd
  omega

theorem changes_le (E : List (V × V)) (nd : S.Nodup) (both : Bool) :
    count E (eligible both) S ≤ E.length := by
  have bound := tickets (eligible both) (fun done e => decide (e.1 ∉ done ∧ e.2 ∉ done))
    (by simp; grind) (by simp [eligible]; grind) E nd
  omega

/-- (4.15) One extraction per settled vertex, at most m directed adjacency
scans, and at most m opportunities for a key decrease. -/
theorem dijkstra_budget [Fintype V] [AddCommMonoid W] {s : V} {w : V → V → W}
    {A : Dijkstra.State V W} (h : Dijkstra.Run E w s A) :
    A.settled.length ≤ Fintype.card V ∧ count E (scan Prod.fst) A.settled ≤ E.length ∧
      count E (eligible false) A.settled ≤ E.length :=
  ⟨h.nodup.length_le_card, scans_le E h.nodup _, changes_le E h.nodup false⟩

/-- (4.22) The same bounds for any Prim extraction order, counting both
adjacency-list appearances of each undirected edge. -/
theorem prim_budget [Fintype V] (E : List (V × V)) (nd : S.Nodup) :
    S.length ≤ Fintype.card V ∧
      count E (scan Prod.fst) S + count E (scan Prod.snd) S ≤ 2 * E.length ∧
      count E (eligible true) S ≤ E.length := by
  have a := scans_le E nd Prod.fst
  have b := scans_le E nd Prod.snd
  exact ⟨nd.length_le_card, by omega, changes_le E nd true⟩

end Kleinberg.Greedy.FrontierQueue
