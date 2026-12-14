import Std

/-!
# Algorithm Design (Kleinberg & Tardos), Chapter 3, §§3.5–3.6

Directed reachability, strong components and topological sorting.
The list of all vertices supplies the finite search budget. Outgoing lists
represent directed edges. A path of positive length may repeat vertices.
-/

namespace Kleinberg.Directed

abbrev Graph (V : Type) := V → List V

variable {V : Type} {G H : Graph V} {s u v w : V}

structure Enumeration (vertices : List V) : Prop where
  unique : vertices.Nodup
  full : ∀ a, a ∈ vertices

inductive Path (G : Graph V) : V → V → Prop
  | edge {u v} : v ∈ G u → Path G u v
  | extend {u v w} : Path G u v → w ∈ G v → Path G u w

theorem Path.trans (h : Path G u v) (k : Path G v w) : Path G u w := by
  induction k with
  | edge e => exact .extend h e
  | extend _ e ih => exact .extend ih e

def Reach (G : Graph V) (u v : V) : Prop := u = v ∨ Path G u v

theorem Reach.trans (h : Reach G u v) (k : Reach G v w) : Reach G u w := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  exact .inr (h.trans k)

def IsReverse (G H : Graph V) : Prop := ∀ u v, v ∈ H u ↔ u ∈ G v

theorem reverse_path (rev : IsReverse G H) (h : Path G u v) : Path H v u := by
  induction h with
  | edge e => exact .edge ((rev _ _).mpr e)
  | extend _ e ih => exact (Path.edge ((rev _ _).mpr e)).trans ih

theorem reverse_reach (rev : IsReverse G H) : Reach H u v ↔ Reach G v u := by
  constructor
  · rintro (rfl | h)
    · exact .inl rfl
    · exact .inr (reverse_path (fun i j => (rev j i).symm) h)
  · rintro (rfl | h)
    · exact .inl rfl
    · exact .inr (reverse_path rev h)

def Component (G : Graph V) (u v : V) : Prop := Reach G u v ∧ Reach G v u

def Strong (G : Graph V) : Prop := ∀ u v, Component G u v

theorem Component.symm (h : Component G u v) : Component G v u := ⟨h.2, h.1⟩

/-- (3.16) Mutual reachability is transitive. -/
theorem Component.trans (h : Component G u v) (k : Component G v w) : Component G u w :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

/-- (3.17) Strong components coincide or are disjoint. -/
theorem components_partition (G : Graph V) (s t : V) :
    Component G s = Component G t ∨ ∀ v, Component G s v → ¬Component G t v := by
  by_cases h : Component G s t
  · left
    funext v
    exact propext ⟨h.symm.trans, h.trans⟩
  · exact .inr fun _ hs ht => h (hs.trans ht.symm)

theorem two_searches (rev : IsReverse G H) (s : V) :
    Strong G ↔ ∀ v, Reach G s v ∧ Reach H s v := by
  simp only [reverse_reach rev]
  exact ⟨fun h => h s, fun h u v => (Component.symm (h u)).trans (h v)⟩

/-! ### Breadth-first search with explicit pending and processed lists -/

variable [DecidableEq V] {vertices : List V}

/-- Construct incoming adjacency lists when only outgoing lists are supplied. -/
def reverseGraph (G : Graph V) (vertices : List V) : Graph V :=
  fun u => vertices.filter fun v => decide (u ∈ G v)

theorem reverseGraph_spec (G : Graph V) (ev : Enumeration vertices) :
    IsReverse G (reverseGraph G vertices) := by
  intro i j
  simp [reverseGraph, ev.full]

private def fresh (G : Graph V) (v : V) (done pending : List V) : List V :=
  (G v).filter fun w => decide (w ∉ done ∧ w ∉ pending)

/-- Each step removes the head, then appends newly discovered neighbors. -/
def bfsLoop (G : Graph V) : Nat → List V → List V → List V
  | 0, done, _ => done
  | _ + 1, done, [] => done
  | fuel + 1, done, v :: q =>
      bfsLoop G fuel (v :: done) (q ++ fresh G v done (v :: q))

def bfs (G : Graph V) (vertices : List V) (s : V) : List V :=
  bfsLoop G vertices.length [] [s]

/-- At the queue boundary, all outgoing edges of processed vertices
have already had their endpoints discovered. -/
private structure SearchInv (G : Graph V) (s : V) (done q : List V) : Prop where
  unique : q.Nodup
  separate : ∀ x ∈ q, x ∉ done
  start : s ∈ done ∨ s ∈ q
  sound : ∀ x, x ∈ done ∨ x ∈ q → Reach G s x
  scanned : ∀ x ∈ done, ∀ y ∈ G x, y ∈ done ∨ y ∈ q

private theorem search_step (simple : ∀ v, (G v).Nodup) {done q : List V}
    (h : SearchInv G s done (v :: q)) :
    SearchInv G s (v :: done) (q ++ fresh G v done (v :: q)) := by
  let next := fresh G v done (v :: q)
  have spec (y) : y ∈ next ↔ y ∈ G v ∧ y ∉ done ∧ y ∉ v :: q := by
    simp only [next, fresh, List.mem_filter, decide_eq_true_eq]
  have keep (y) (hy : y ∈ done ∨ y ∈ v :: q) :
      y ∈ v :: done ∨ y ∈ q ++ next := by
    simp only [List.mem_append, List.mem_cons] at *
    grind
  have step (y) (hy : y ∈ G v) : y ∈ v :: done ∨ y ∈ q ++ next := by
    by_cases hz : y ∈ done ∨ y ∈ v :: q
    · exact keep y hz
    · exact .inr (List.mem_append.mpr (.inr ((spec y).mpr
        ⟨hy, fun a => hz (.inl a), fun b => hz (.inr b)⟩)))
  obtain ⟨hv, hq⟩ := List.nodup_cons.mp h.unique
  constructor
  · refine List.nodup_append.mpr ⟨hq, (simple v).sublist (List.filter_sublist), ?_⟩
    rintro a ha b hb rfl
    exact ((spec a).mp hb).2.2 (List.mem_cons_of_mem _ ha)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, not_or]
      exact ⟨fun e => hv (e ▸ hx), h.separate _ (List.mem_cons_of_mem _ hx)⟩
    · have h' := (spec x).mp hx
      simp only [List.mem_cons, not_or] at h' ⊢
      exact ⟨h'.2.2.1, h'.2.1⟩
  · exact keep _ h.start
  · intro x hx
    rcases hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.sound _ (.inr (by simp))
      · exact h.sound _ (.inl hx)
    · rcases List.mem_append.mp hx with hx | hx
      · exact h.sound _ (.inr (List.mem_cons_of_mem _ hx))
      · exact (h.sound v (.inr (by simp))).trans (.inr (.edge ((spec x).mp hx).1))
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact step y hy
    · exact keep y (h.scanned x hx y hy)

omit [DecidableEq V] in
private theorem search_finished {done : List V} (h : SearchInv G s done []) (v : V) :
    v ∈ done ↔ Reach G s v := by
  have start : s ∈ done := by simpa using h.start
  have step (x y) (hx : x ∈ done) (hy : y ∈ G x) : y ∈ done := by
    simpa using h.scanned x hx y hy
  refine ⟨fun hv => h.sound v (.inl hv), ?_⟩
  rintro (rfl | path)
  · exact start
  induction path with
  | edge e => exact step _ _ start e
  | extend _ e ih => exact step _ _ ih e

private theorem search_correct (simple : ∀ v, (G v).Nodup)
    (fuel : Nat) (active done q : List V)
    (hn : active.Nodup) (hs : active.length = fuel)
    (ha : ∀ x, x ∈ active ↔ x ∉ done)
    (inv : SearchInv G s done q) (w : V) :
    w ∈ bfsLoop G fuel done q ↔ Reach G s w := by
  induction fuel generalizing active done q with
  | zero =>
    cases q with
    | nil => exact search_finished inv w
    | cons v q =>
      have hv := (ha v).mpr (inv.separate _ (by simp))
      have := List.length_pos_of_mem hv
      omega
  | succ fuel ih =>
    cases q with
    | nil => exact search_finished inv w
    | cons v q =>
      have hv := (ha v).mpr (inv.separate _ (by simp))
      apply ih (active.erase v) _ _ (hn.erase v) _ _ (search_step simple inv)
      · rw [List.length_erase_of_mem hv, hs, Nat.succ_sub_one]
      · intro x
        rw [hn.mem_erase_iff, ha, List.mem_cons, not_or]

theorem bfs_correct (simple : ∀ v, (G v).Nodup) (ev : Enumeration vertices)
    (s v : V) : v ∈ bfs G vertices s ↔ Reach G s v := by
  apply search_correct simple _ vertices _ _ ev.unique rfl
  · intro x
    simp [ev.full]
  · constructor
    · simp
    · simp
    · simp
    · intro x hx
      simp at hx
      exact .inl hx.symm
    · simp

/-- The two searches may use precomputed outgoing and incoming lists. -/
def strongTest (G H : Graph V) (vertices : List V) (s : V) : Bool :=
  let forward := bfs G vertices s
  let backward := bfs H vertices s
  vertices.all fun v => forward.contains v && backward.contains v

theorem strongTest_correct (rev : IsReverse G H)
    (outgoing : ∀ v, (G v).Nodup) (incoming : ∀ v, (H v).Nodup)
    (ev : Enumeration vertices) (s : V) :
    strongTest G H vertices s = true ↔ Strong G := by
  rw [two_searches rev s]
  simp [strongTest, List.all_eq_true,
    bfs_correct outgoing ev, bfs_correct incoming ev, ev.full]

/-! ### Acyclicity and topological orderings -/

def DAG (G : Graph V) : Prop := ∀ v, ¬Path G v v

def Topological (G : Graph V) (vertices order : List V) : Prop :=
  order.Perm vertices ∧ ∀ u v, v ∈ G u → order.idxOf u < order.idxOf v

omit [DecidableEq V] in
theorem rank_implies_dag (rank : V → Nat) (h : ∀ i j, j ∈ G i → rank i < rank j) :
    DAG G := by
  have forward {x y} (p : Path G x y) : rank x < rank y := by
    induction p with
    | edge e => exact h _ _ e
    | extend _ e ih => exact Nat.lt_trans ih (h _ _ e)
  exact fun v path => Nat.lt_irrefl _ (forward path)

/-- (3.18) Every edge advances the index, and hence so does any positive path. -/
theorem topological_implies_dag {order : List V}
    (h : Topological G vertices order) : DAG G :=
  rank_implies_dag (fun v => order.idxOf v) h.2

/-- Choose a vertex minimal for positive reachability inside the active set.
The paths tested here may even pass through vertices outside the set. -/
private theorem minimal_vertex (dag : DAG G) (active : List V) (ne : active ≠ []) :
    ∃ v ∈ active, ∀ u ∈ active, ¬Path G u v := by
  induction active with
  | nil => contradiction
  | cons a xs ih =>
    by_cases hx : xs = []
    · subst xs
      exact ⟨a, by simp, by simpa using dag a⟩
    obtain ⟨v, hv, hmin⟩ := ih hx
    by_cases hp : Path G a v
    · refine ⟨a, by simp, ?_⟩
      intro u hu p
      rcases List.mem_cons.mp hu with rfl | hu
      · exact dag _ p
      · exact hmin u hu (p.trans hp)
    · refine ⟨v, List.mem_cons_of_mem _ hv, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hp
      · exact hmin u hu

/-- (3.19) Every nonempty induced subgraph of a DAG has a source. -/
theorem source_exists (dag : DAG G) (active : List V) (ne : active ≠ []) :
    ∃ v ∈ active, ∀ u ∈ active, v ∉ G u := by
  obtain ⟨v, hv, hmin⟩ := minimal_vertex dag active ne
  exact ⟨v, hv, fun u hu e => hmin u hu (.edge e)⟩

/-! ### Maintaining the zero-indegree stack

The model uses a pointwise map for the degree table. We count table operations
and vertex/edge visits, abstracting from the cost of the map representation.
The list of active vertices is a proof parameter, never scanned by the loop.
-/

structure State (V : Type) where
  degree : V → Nat
  ready : List V

private def bump (d : V → Nat) (v : V) : V → Nat :=
  fun x => if v = x then d x + 1 else d x

private theorem bump_count (targets : List V) (d : V → Nat) (w : V) :
    targets.foldl bump d w = d w + targets.count w := by
  induction targets generalizing d with
  | nil => simp
  | cons v targets ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases h : v = w
    · simp [bump, h, Nat.add_comm, Nat.add_left_comm]
    · simp [bump, h]

def initial (G : Graph V) (vertices : List V) : State V :=
  let d := (vertices.flatMap G).foldl bump (fun _ => 0)
  ⟨d, vertices.filter fun v => decide (d v = 0)⟩

/-- Deleting an edge enqueues its target precisely on the transition 1 → 0. -/
def decrement (st : State V) (v : V) : State V :=
  ⟨fun x => if v = x then st.degree x - 1 else st.degree x,
   if st.degree v = 1 then v :: st.ready else st.ready⟩

private structure Safe (st : State V) : Prop where
  unique : st.ready.Nodup
  zero : ∀ x ∈ st.ready, st.degree x = 0

private theorem safe_decrement {st : State V} (h : Safe st) (v : V) :
    Safe (decrement st v) := by
  constructor
  · simp only [decrement]
    split
    · rename_i h1
      refine List.nodup_cons.mpr ⟨?_, h.unique⟩
      intro hx
      have := h.zero _ hx
      omega
    · exact h.unique
  · intro x hx
    simp only [decrement] at hx ⊢
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp_all
      · simp [h.zero _ hx]
    · simp [h.zero _ hx]

private theorem scan_safe (targets : List V) {st : State V} (h : Safe st) :
    Safe (targets.foldl decrement st) := by
  induction targets generalizing st with
  | nil => exact h
  | cons v targets ih => exact ih (safe_decrement h v)

private theorem scan_degree (targets : List V) (st : State V) (w : V) :
    (targets.foldl decrement st).degree w = st.degree w - targets.count w := by
  induction targets generalizing st with
  | nil => simp
  | cons v targets ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases h : v = w
    · simp [decrement, h, Nat.sub_sub, Nat.add_comm]
    · simp [decrement, h]

private theorem scan_ready (targets : List V) (st : State V) (w : V) :
    w ∈ (targets.foldl decrement st).ready ↔
      w ∈ st.ready ∨ (0 < st.degree w ∧ st.degree w ≤ targets.count w) := by
  induction targets generalizing st with
  | nil => simp; omega
  | cons v targets ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases h : v = w
    · subst v
      by_cases d : st.degree w = 1
      · simp [decrement, d]
      · simp [decrement, d]
        grind
    · by_cases d : st.degree v = 1 <;> simp [decrement, h, d, Ne.symm h]

private structure Inv (G : Graph V) (active : List V) (st : State V) : Prop where
  safe : Safe st
  counts : ∀ x, st.degree x = (active.flatMap G).count x
  eligible : ∀ x, x ∈ st.ready ↔ x ∈ active ∧ st.degree x = 0
  inactive : ∀ x, x ∉ active → st.degree x = 0

private theorem initial_inv (G : Graph V) (ev : Enumeration vertices) :
    Inv G vertices (initial G vertices) := by
  constructor
  · constructor
    · exact ev.unique.sublist List.filter_sublist
    · exact fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x
    simp [initial, bump_count]
  · intro x
    simp only [initial, List.mem_filter, decide_eq_true_eq]
  · exact fun x hx => False.elim (hx (ev.full x))

private theorem pop_inv {active q : List V} {d : V → Nat}
    (hd : active.Nodup) (h : Inv G active ⟨d, v :: q⟩) :
    Inv G (active.erase v) ((G v).foldl decrement ⟨d, q⟩) := by
  obtain ⟨hv, hv0⟩ := (h.eligible v).mp (List.mem_cons_self ..)
  obtain ⟨hn, hq⟩ := List.nodup_cons.mp h.safe.unique
  have split (x : V) : d x = (G v).count x + ((active.erase v).flatMap G).count x := by
    have e := (List.Perm.flatMap_right G (List.perm_cons_erase hv)).count_eq x
    rw [List.flatMap_cons, List.count_append] at e
    exact (h.counts x).trans e
  constructor
  · exact scan_safe _ ⟨hq, fun x hx => h.safe.zero x (List.mem_cons_of_mem _ hx)⟩
  · intro x
    rw [scan_degree]
    change d x - _ = _
    rw [split, Nat.add_sub_cancel_left]
  · intro x
    rw [scan_ready, hd.mem_erase_iff, scan_degree]
    have ready := h.eligible x
    have inactive := h.inactive x
    simp only [List.mem_cons] at ready
    change x ∈ q ∨ 0 < d x ∧ d x ≤ _ ↔ (x ≠ v ∧ x ∈ active) ∧ d x - _ = 0
    by_cases eq : x = v
    · subst x
      simp [hn, show d v = 0 from hv0]
    · simp only [eq, false_or] at ready
      grind
  · intro x hx
    rw [scan_degree]
    change d x - _ = 0
    rw [hd.mem_erase_iff] at hx
    by_cases eq : x = v
    · subst x
      simp [show d v = 0 from hv0]
    · have h0 := h.inactive x (fun a => hx ⟨eq, a⟩)
      simp [show d x = 0 from h0]

/-- Return the deletion order together with the number of vertex removals
plus outgoing-edge visits. The counter is instrumentation. -/
def sortLoop (G : Graph V) : Nat → State V → List V × Nat
  | 0, _ => ([], 0)
  | _ + 1, ⟨_, []⟩ => ([], 0)
  | fuel + 1, ⟨d, v :: q⟩ =>
      let after := sortLoop G fuel ((G v).foldl decrement ⟨d, q⟩)
      (v :: after.1, 1 + (G v).length + after.2)

private theorem sort_correct (dag : DAG G) (fuel : Nat)
    (active : List V) (st : State V) (hd : active.Nodup)
    (hs : active.length = fuel) (h : Inv G active st) :
    let result := sortLoop G fuel st
    result.1.Perm active ∧
    (∀ i ∈ active, ∀ j ∈ active, j ∈ G i → result.1.idxOf i < result.1.idxOf j) ∧
    result.2 = active.length + (active.flatMap G).length := by
  induction fuel generalizing active st with
  | zero =>
    have : active = [] := List.length_eq_zero_iff.mp hs
    simp [this, sortLoop]
  | succ fuel ih =>
    obtain ⟨d, _ | ⟨v, q⟩⟩ := st
    · have hne : active ≠ [] := by intro e; simp [e] at hs
      obtain ⟨x, hx, source⟩ := source_exists dag active hne
      have zero := (h.counts x).trans (List.count_eq_zero.mpr (by
        intro he
        obtain ⟨u, hu, edge⟩ := List.mem_flatMap.mp he
        exact source u hu edge))
      exact False.elim (List.not_mem_nil ((h.eligible x).mpr ⟨hx, zero⟩))
    obtain ⟨hv, hv0⟩ := (h.eligible v).mp (List.mem_cons_self ..)
    have noIncoming : v ∉ active.flatMap G :=
      List.count_eq_zero.mp ((h.counts v).symm.trans hv0)
    have len : (active.erase v).length = fuel := by
      rw [List.length_erase_of_mem hv, hs, Nat.succ_sub_one]
    obtain ⟨perm, ordered, cost⟩ := ih _ _ (hd.erase v) len (pop_inv hd h)
    have split := List.perm_cons_erase hv
    simp only [sortLoop]
    refine ⟨(perm.cons v).trans split.symm, ?_, ?_⟩
    · intro i hi j hj edge
      have hjv : j ≠ v := by
        intro eq
        subst j
        exact noIncoming (List.mem_flatMap.mpr ⟨i, hi, edge⟩)
      have hbj : (v == j) = false := by simp [Ne.symm hjv]
      by_cases hiv : i = v
      · subst i
        simp [List.idxOf_cons, hbj]
      · have lt := ordered i (hd.mem_erase_iff.mpr ⟨hiv, hi⟩)
          j (hd.mem_erase_iff.mpr ⟨hjv, hj⟩) edge
        have hbi : (v == i) = false := by simp [Ne.symm hiv]
        simpa [List.idxOf_cons, hbi, hbj] using lt
    · have edges := (List.Perm.flatMap_right G split).length_eq
      rw [List.flatMap_cons, List.length_append] at edges
      rw [cost, edges]
      omega

def topSort (G : Graph V) (vertices : List V) : List V :=
  (sortLoop G vertices.length (initial G vertices)).1

/-- (3.20) On a DAG the algorithm emits each vertex once, in topological order. -/
theorem topSort_correct (ev : Enumeration vertices) (dag : DAG G) :
    Topological G vertices (topSort G vertices) := by
  obtain ⟨perm, ordered, _⟩ := sort_correct dag _ vertices _ ev.unique rfl (initial_inv G ev)
  exact ⟨perm, fun i j => ordered i (ev.full i) j (ev.full j)⟩

theorem dag_iff_topological (ev : Enumeration vertices) :
    DAG G ↔ ∃ order, Topological G vertices order :=
  ⟨fun h => ⟨_, topSort_correct ev h⟩, fun ⟨_, h⟩ => topological_implies_dag h⟩

theorem dag_iff_rank (ev : Enumeration vertices) :
    DAG G ↔ ∃ rank : V → Nat, ∀ i j, j ∈ G i → rank i < rank j :=
  ⟨fun h => ⟨fun i => (topSort G vertices).idxOf i, (topSort_correct ev h).2⟩,
   fun ⟨r, h⟩ => rank_implies_dag r h⟩

/-- After initialization, exactly n removals and m decrement operations.
This is the linear event count for the active-indegree implementation. -/
theorem topSort_work (ev : Enumeration vertices) (dag : DAG G) :
    (sortLoop G vertices.length (initial G vertices)).2 =
      vertices.length + (vertices.flatMap G).length :=
  (sort_correct dag _ vertices _ ev.unique rfl (initial_inv G ev)).2.2

/-! ### Exercise 3. Output a topological ordering or a simple directed cycle -/

/-- The residual graph after Kahn's algorithm stalls has no source.
Every edge into a deleted vertex runs forward, even on a cyclic input. -/
private theorem peel (fuel : Nat) (active : List V) (st : State V)
    (hd : active.Nodup) (hs : active.length = fuel) (h : Inv G active st) :
    let result := sortLoop G fuel st
    (∀ v ∈ active, v ∉ result.1 → ∃ u ∈ active, u ∉ result.1 ∧ v ∈ G u) ∧
    (∀ j ∈ active, j ∈ result.1 → ∀ i ∈ active, j ∈ G i →
      result.1.idxOf i < result.1.idxOf j) ∧
    result.2 ≤ active.length + (active.flatMap G).length := by
  induction fuel generalizing active st with
  | zero =>
    have : active = [] := List.length_eq_zero_iff.mp hs
    simp [this, sortLoop]
  | succ fuel ih =>
    obtain ⟨d, _ | ⟨v, q⟩⟩ := st
    · simp only [sortLoop]
      refine ⟨?_, fun _ _ he => False.elim (List.not_mem_nil he), Nat.zero_le _⟩
      intro j hj _
      have positive : (active.flatMap G).count j ≠ 0 := by
        intro he
        exact List.not_mem_nil ((h.eligible j).mpr ⟨hj, (h.counts j).trans he⟩)
      obtain ⟨i, hi, e⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero positive))
      exact ⟨i, hi, List.not_mem_nil, e⟩
    obtain ⟨hv, hv0⟩ := (h.eligible v).mp (List.mem_cons_self ..)
    have noIncoming : v ∉ active.flatMap G :=
      List.count_eq_zero.mp ((h.counts v).symm.trans hv0)
    have len : (active.erase v).length = fuel := by
      rw [List.length_erase_of_mem hv, hs, Nat.succ_sub_one]
    obtain ⟨residual, ordered, cost⟩ := ih _ _ (hd.erase v) len (pop_inv hd h)
    simp only [sortLoop]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj hmiss
      rw [List.mem_cons, not_or] at hmiss
      obtain ⟨i, hi, hn, e⟩ := residual j (hd.mem_erase_iff.mpr ⟨hmiss.1, hj⟩) hmiss.2
      obtain ⟨hne, ha⟩ := hd.mem_erase_iff.mp hi
      exact ⟨i, ha, fun hm => (List.mem_cons.mp hm).elim hne hn, e⟩
    · intro j hj hz i hi edge
      have hjv : j ≠ v := by
        intro eq
        subst j
        exact noIncoming (List.mem_flatMap.mpr ⟨i, hi, edge⟩)
      have hbj : (v == j) = false := by simp [Ne.symm hjv]
      by_cases hiv : i = v
      · subst i
        simp [List.idxOf_cons, hbj]
      · have lt := ordered j (hd.mem_erase_iff.mpr ⟨hjv, hj⟩)
          ((List.mem_cons.mp hz).resolve_left hjv)
          i (hd.mem_erase_iff.mpr ⟨hiv, hi⟩) edge
        have hbi : (v == i) = false := by simp [Ne.symm hiv]
        simpa [List.idxOf_cons, hbi, hbj] using lt
    · have edges := (List.Perm.flatMap_right G (List.perm_cons_erase hv)).length_eq
      rw [List.flatMap_cons, List.length_append] at edges
      omega

/-- Edges leading from the current vertex through a list of successors. -/
def Follows (G : Graph V) : V → List V → Prop
  | _, [] => True
  | u, v :: vs => v ∈ G u ∧ Follows G v vs

/-- The first vertex is implicit at the end of the cycle. -/
def Cycle (G : Graph V) (xs : List V) : Prop :=
  ∃ x tail, xs = x :: tail ∧ xs.Nodup ∧ Follows G x (tail ++ [x])

omit [DecidableEq V] in
private theorem follows_path {xs : List V} (h : Follows G u (xs ++ [v])) : Path G u v := by
  induction xs generalizing u with
  | nil => exact .edge h.1
  | cons x xs ih => exact (Path.edge h.1).trans (ih h.2)

omit [DecidableEq V] in
theorem cycle_not_dag {xs : List V} (hc : Cycle G xs) : ¬DAG G := by
  obtain ⟨x, _, _, _, h⟩ := hc
  exact fun dag => dag x (follows_path h)

private theorem follows_prefix {xs : List V} (walk : Follows G v xs) (hit : u ∈ xs) :
    Follows G v (xs.takeWhile (fun x => decide (x ≠ u)) ++ [u]) := by
  induction xs generalizing v with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = u
    · subst x
      simpa [List.takeWhile_cons, Follows] using walk.1
    · rw [List.takeWhile_cons_of_pos (by simp [h])]
      exact ⟨walk.1, ih walk.2 ((List.mem_cons.mp hit).resolve_left (Ne.symm h))⟩

private theorem close_cycle {xs : List V} (walk : Follows G u xs)
    (hit : u ∈ xs) (hd : xs.Nodup) :
    Cycle G (u :: xs.takeWhile (fun x => decide (x ≠ u))) := by
  refine ⟨u, _, rfl, List.nodup_cons.mpr ⟨?_, hd.sublist (List.takeWhile_sublist _)⟩,
    follows_prefix walk hit⟩
  intro h
  have hn := List.all_eq_true.mp List.all_takeWhile u h
  exact (of_decide_eq_true hn) rfl

private def mark (seen : V → Bool) (x : V) : V → Bool :=
  fun y => decide (y = x) || seen y

private theorem marked_iff (xs : List V) (seen : V → Bool) (v : V) :
    xs.foldl mark seen v = true ↔ v ∈ xs ∨ seen v = true := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [mark, or_comm, or_left_comm, or_assoc]

/-- Follow one active predecessor at a time until the first repeat.
A step is charged for its vertex and at most its entire incoming list. -/
private def follow (H : Graph V) (active : V → Bool) :
    Nat → V → List V → (V → Bool) → List V × Nat
  | 0, _, _, _ => ([], 0)
  | fuel + 1, v, tail, seen =>
      let u := ((H v).find? active).getD v
      let seen' := mark seen v
      let now := 1 + (H v).length
      if seen' u then (u :: (v :: tail).takeWhile (fun x => decide (x ≠ u)), now)
      else
        let result := follow H active fuel u (v :: tail) seen'
        (result.1, now + result.2)

private theorem follow_correct (rev : IsReverse G H) (active : V → Bool)
    (pred : ∀ v, active v = true → ∃ u ∈ H v, active u = true)
    (fuel : Nat) (todo : List V) (v : V) (tail : List V) (seen : V → Bool)
    (ht : todo.Nodup) (hs : todo.length = fuel) (ha : active v = true)
    (rest : ∀ x, x ∈ todo ↔ x ∉ tail) (cache : ∀ x, seen x = true ↔ x ∈ tail)
    (hd : (v :: tail).Nodup) (walk : Follows G v tail) :
    let result := follow H active fuel v tail seen
    Cycle G result.1 ∧ result.2 ≤ todo.length + (todo.flatMap H).length := by
  induction fuel generalizing todo v tail seen with
  | zero =>
    have hv := (rest v).mpr (List.nodup_cons.mp hd).1
    have := List.length_pos_of_mem hv
    omega
  | succ fuel ih =>
    have hv := (rest v).mpr (List.nodup_cons.mp hd).1
    have len : (todo.erase v).length = fuel := by
      rw [List.length_erase_of_mem hv, hs, Nat.succ_sub_one]
    have edges := (List.Perm.flatMap_right H (List.perm_cons_erase hv)).length_eq
    rw [List.flatMap_cons, List.length_append] at edges
    cases hf : (H v).find? active with
    | none =>
      obtain ⟨u, hu, ha'⟩ := pred _ ha
      exact False.elim ((List.find?_eq_none.mp hf) _ hu ha')
    | some u =>
      have e : v ∈ G u := (rev v u).mp (List.mem_of_find?_eq_some hf)
      have walk' : Follows G u (v :: tail) := ⟨e, walk⟩
      have cache' (x : V) : mark seen v x = true ↔ x ∈ v :: tail := by
        simp [mark, cache]
      simp only [follow, hf, Option.getD_some]
      split
      · rename_i hit
        exact ⟨close_cycle walk' ((cache' u).mp hit) hd, by omega⟩
      · rename_i missed
        have rest' (x : V) : x ∈ todo.erase v ↔ x ∉ v :: tail := by
          rw [ht.mem_erase_iff, rest, List.mem_cons, not_or]
        have fresh : u ∉ v :: tail := fun h => missed ((cache' u).mpr h)
        obtain ⟨cycle, cost⟩ := ih _ _ _ _ (ht.erase v) len (List.find?_some hf)
          rest' cache' (List.nodup_cons.mpr ⟨fresh, hd⟩) walk'
        exact ⟨cycle, by omega⟩

/-- Left result = order. Right result = cycle in forward edge order.
Use the incoming lists H alongside the outgoing lists G, as in §3.5.
The charge counts the two traversals after initialization, with the
membership table and start-vertex scan accounted for separately. -/
def orderOrCycle (G H : Graph V) (vertices : List V) : (List V ⊕ List V) × Nat :=
  let sorted := sortLoop G vertices.length (initial G vertices)
  let marked := sorted.1.foldl mark (fun _ => false)
  let active := fun v => !(marked v)
  match vertices.find? active with
  | none => (.inl sorted.1, sorted.2)
  | some start =>
    let found := follow H active vertices.length start [] (fun _ => false)
    (.inr found.1, sorted.2 + found.2)

/-- A full certificate for Exercise 3, with at most n+m outgoing and
n+m incoming vertex/edge charges when given both adjacency lists. -/
theorem orderOrCycle_correct (rev : IsReverse G H) (ev : Enumeration vertices) :
    let result := orderOrCycle G H vertices
    (match result.1 with
     | .inl order => Topological G vertices order ∧ DAG G
     | .inr cycle => Cycle G cycle ∧ ¬DAG G) ∧
    result.2 ≤ (vertices.length + (vertices.flatMap G).length) +
      (vertices.length + (vertices.flatMap H).length) := by
  let sorted := sortLoop G vertices.length (initial G vertices)
  let active := fun x => !(sorted.1.foldl mark (fun _ => false) x)
  have spec (x : V) : active x = true ↔ x ∉ sorted.1 := by
    simp [active, ← Bool.not_eq_true, marked_iff]
  obtain ⟨residual, ordered, cost⟩ := peel _ vertices _ ev.unique rfl (initial_inv G ev)
  have cost' : sorted.2 ≤ vertices.length + (vertices.flatMap G).length := cost
  dsimp only [orderOrCycle]
  cases hf : vertices.find? active with
  | none =>
    have all (v) : v ∈ sorted.1 := by
      apply Classical.byContradiction
      intro hv
      exact List.find?_eq_none.mp hf _ (ev.full v) ((spec v).mpr hv)
    have dag := rank_implies_dag (G := G) (fun x => sorted.1.idxOf x)
      (fun i j => ordered j (ev.full j) (all j) i (ev.full i))
    exact ⟨⟨topSort_correct ev dag, dag⟩, Nat.le_add_right_of_le cost'⟩
  | some v =>
    have pred (x) (hx : active x = true) : ∃ y ∈ H x, active y = true := by
      obtain ⟨y, _, hy, e⟩ := residual x (ev.full x) ((spec x).mp hx)
      exact ⟨y, (rev x y).mpr e, (spec y).mpr hy⟩
    obtain ⟨cycle, bound⟩ := follow_correct rev active pred _ vertices v [] (fun _ => false)
      ev.unique rfl (List.find?_some hf) (by simp [ev.full]) (by simp) (by simp) trivial
    exact ⟨⟨cycle, cycle_not_dag cycle⟩, Nat.add_le_add cost' bound⟩

private theorem emitted_length (G : Graph V) (fuel : Nat) (st : State V) :
    (sortLoop G fuel st).1.length ≤ fuel := by
  induction fuel generalizing st with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    obtain ⟨d, _ | ⟨v,q⟩⟩ := st
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih ((G v).foldl decrement ⟨d, q⟩))

/-- The mask-building pass visits at most n emitted vertices.
Together with the initial degree pass and the scan for a residual
vertex, all auxiliary passes have linear graph-event budgets. -/
theorem topSort_length_le (G : Graph V) (vertices : List V) :
    (topSort G vertices).length ≤ vertices.length :=
  emitted_length G _ _


end Kleinberg.Directed
