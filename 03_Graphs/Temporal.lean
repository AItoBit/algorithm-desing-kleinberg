import GraphExercises
import Breadth

/-!
### Executable reductions for the two robots, butterfly species and temporal paths

The size proofs count vertices, contact arcs and waiting arcs. The executable
lists are reference implementations. A linear RAM implementation buckets
the sorted events by participant in one pass and uses adjacency lists.
-/
namespace Kleinberg.GraphExercises

variable {V : Type} [DecidableEq V]

private def unique : List V → List V
  | [] => []
  | v :: vs => if v ∈ vs then unique vs else v :: unique vs

private theorem mem_unique {v : V} {vs : List V} : v ∈ unique vs ↔ v ∈ vs := by
  induction vs with
  | nil => simp [unique]
  | cons a vs ih =>
    rw [unique]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun eq => eq ▸ h) id⟩
    · simp [ih]

private theorem unique_nodup (vs : List V) : (unique vs).Nodup := by
  induction vs with
  | nil => simp [unique]
  | cons a vs ih =>
    rw [unique]
    split <;> simp_all [mem_unique]

private def finiteBFS (vs : List V) (edge : V → V → Bool) (x y : {u // u ∈ vs}) : Bool :=
  let nodes := unique vs.attach
  let adj := fun u : {u // u ∈ vs} => nodes.filter fun v => edge u.val v.val
  decide (y ∈ Directed.bfs adj nodes x)

private theorem finiteBFS_iff (vs : List V) (edge : V → V → Bool) (E : V → V → Prop)
    (spec : ∀ a b, edge a b = true ↔ E a b) (closed : ∀ a b, E a b → b ∈ vs)
    (x y : {u // u ∈ vs}) :
    finiteBFS vs edge x y = true ↔ Reach E x.val y.val := by
  let nodes := unique vs.attach
  let adj := fun u : {u // u ∈ vs} => nodes.filter fun v => edge u.val v.val
  have ev : Directed.Enumeration nodes :=
    ⟨unique_nodup _, fun v => mem_unique.mpr (List.mem_attach _ v)⟩
  have mem (u v) : v ∈ adj u ↔ E u.val v.val := by
    simp [adj, ev.full, spec]
  have noDup (u) : (adj u).Nodup := ev.unique.sublist List.filter_sublist
  change decide (y ∈ Directed.bfs adj nodes x) = true ↔ _
  rw [decide_eq_true_eq, Directed.bfs_correct noDup ev]
  constructor
  · rintro (eq | path)
    · subst y
      exact .here
    · have toReach : ∀ {a b}, Directed.Path adj a b → Reach E a.val b.val := by
        intro a b p
        induction p with
        | edge e => exact .step .here ((mem _ _).mp e)
        | extend _ e ih => exact .step ih ((mem _ _).mp e)
      exact toReach path
  · intro p
    have lift : ∀ {z}, Reach E x.val z → ∃ hz : z ∈ vs, Directed.Reach adj x ⟨z, hz⟩ := by
      intro z h
      induction h with
      | here => exact ⟨x.property, Or.inl rfl⟩
      | @step a b _ e ih =>
        obtain ⟨ha, pa⟩ := ih
        have hb := closed a b e
        exact ⟨hb, pa.trans (.inr (.edge ((mem ⟨a, ha⟩ ⟨b, hb⟩).mpr e)))⟩
    obtain ⟨_, result⟩ := lift p
    exact result

namespace Temporal

def window (s z : V × Nat) (log : Trace V) : Trace V :=
  log.filter fun e => decide (s.2 ≤ e.2.2 ∧ e.2.2 ≤ z.2)

variable {s z p : V × Nat} {log : Trace V}

omit [DecidableEq V] in
theorem contact_window {u v : V} {t : Nat} :
    Contact (window s z log) u v t ↔ Contact log u v t ∧ s.2 ≤ t ∧ t ≤ z.2 := by
  simp only [Contact, window, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun a => ⟨Or.inl a.1, a.2⟩) (fun b => ⟨Or.inr b.1, b.2⟩),
    fun ⟨h, r⟩ => h.elim (fun a => Or.inl ⟨a,r⟩) (fun b => Or.inr ⟨b,r⟩)⟩

omit [DecidableEq V] in
theorem Journey.after_start (h : Journey log s p) : s.2 ≤ p.2 := by
  induction h with
  | start => exact Nat.le_refl _
  | hop _ le _ ih => exact Nat.le_trans ih le

omit [DecidableEq V] in
theorem journey_window (last : p.2 ≤ z.2) :
    Journey (window s z log) s p ↔ Journey log s p := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | hop _ le c ih => exact .hop (ih (Nat.le_trans le last)) le (contact_window.mp c).1
  · intro h
    induction h with
    | start => exact .start
    | hop prev le c ih =>
      exact .hop (ih (Nat.le_trans le last)) le
        (contact_window.mpr ⟨c, Nat.le_trans prev.after_start le, last⟩)

def Chronological (log : Trace V) := log.Pairwise (fun i j => i.2.2 ≤ j.2.2)

omit [DecidableEq V] in
theorem window_sorted (ordered : Chronological log) (le : s.2 ≤ z.2) :
    Sorted (stamps s z (window s z log)) := by
  let ends := fun e : V × V × Nat => [(e.1,e.2.2), (e.2.1,e.2.2)]
  have dates (e : V × V × Nat) (p : V × Nat) (h : p ∈ ends e) : p.2 = e.2.2 := by
    rcases List.mem_cons.mp h with eq | tail
    · rw [eq]
    · exact congrArg Prod.snd (List.eq_of_mem_singleton tail)
  have interval (p : V × Nat) (hp : p ∈ (window s z log).flatMap ends) :
      s.2 ≤ p.2 ∧ p.2 ≤ z.2 := by
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hp
    rw [dates e p hm]
    exact of_decide_eq_true (List.mem_filter.mp he).2
  change (s :: ((window s z log).flatMap ends ++ [z])).Pairwise (fun a b => a.2 ≤ b.2)
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with body | tail
    · exact (interval _ body).1
    · exact List.eq_of_mem_singleton tail ▸ le
  · rw [List.pairwise_flatMap]
    refine ⟨fun e _ => by simp [ends], ?_⟩
    have hw : Chronological (window s z log) := List.Pairwise.filter _ ordered
    apply List.Pairwise.imp _ hw
    intro a b h x hx y hy
    rw [dates a x hx, dates b y hy]
    exact h
  · intro a ha b hb
    rw [List.eq_of_mem_singleton hb]
    exact (interval a ha).2

/-- Raw input may contain events on either side of the query. The two
endpoints are inclusive, so simultaneous contacts remain available. -/
theorem raw_iff (ordered : Chronological log) (le : s.2 ≤ z.2) :
    (∃ t, t ≤ z.2 ∧ Journey log s (z.1,t)) ↔
      Reach (Arc (window s z log) (stamps s z (window s z log))) s z := by
  rw [← temporal_iff _ _ _ (window_sorted ordered le)]
  exact ⟨fun ⟨t, h, p⟩ => ⟨t, h, (journey_window h).mpr p⟩,
    fun ⟨t, h, p⟩ => ⟨t, h, (journey_window h).mp p⟩⟩


abbrev Link (V : Type) := (V × Nat) × (V × Nat)

def waits (people : List V) (events : List (V × Nat)) : List (Link V) :=
  people.flatMap fun u =>
    (consecutive (timeline events u)).map fun times => ((u,times.1),(u,times.2))

def exchanges (log : Trace V) : List (Link V) :=
  log.flatMap fun (u,v,t) => [((u,t),(v,t)), ((v,t),(u,t))]

def links (log : Trace V) (events : List (V × Nat)) : List (Link V) :=
  waits (unique (events.map Prod.fst)) events ++ exchanges log

private theorem timeline_step (people : List V) (events : List (V × Nat)) (p : V × Nat) :
    (people.flatMap (timeline (p :: events))).length =
      (people.flatMap (timeline events)).length + people.count p.1 := by
  induction people with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.flatMap_cons,
      List.length_append, List.length_append, ih, List.count_cons]
    by_cases h : p.1 = u
    · simp [timeline, h]
      omega
    · simp [timeline, h, Ne.symm h, Nat.add_assoc]

theorem total_timeline {people : List V} (nd : people.Nodup) (events : List (V × Nat)) :
    (people.flatMap (timeline events)).length ≤ events.length := by
  induction events with
  | nil =>
    have he : (people.flatMap (timeline [])).length = 0 := by
      clear nd
      induction people with
      | nil => rfl
      | cons u us ih => rw [List.flatMap_cons, List.length_append, ih]; rfl
    exact Nat.le_of_eq he
  | cons p events ih =>
    rw [timeline_step, List.length_cons]
    exact Nat.add_le_add ih (List.nodup_iff_count.mp nd _)

private theorem waits_bound (people : List V) (events : List (V × Nat)) :
    (waits people events).length ≤ (people.flatMap (timeline events)).length := by
  unfold waits
  induction people with
  | nil => simp
  | cons u us ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map]
    exact Nat.add_le_add (wait_count _) ih

omit [DecidableEq V] in
theorem exchange_count (log : Trace V) : (exchanges log).length = 2 * log.length := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons, Nat.mul_succ, ← ih]
    simp [exchanges, Nat.add_comm]
    omega

/-- At most 2m+2 vertex records, 2m contact arcs, and 2m+2 waiting arcs.
The bounds count duplicates as well, including tied timestamps. -/
theorem timeline_graph_size (s z : V × Nat) (log : Trace V) :
    let pruned := window s z log
    let events := stamps s z pruned
    events.length ≤ 2 * log.length + 2 ∧
      (links pruned events).length ≤ 4 * log.length + 2 := by
  let pruned := window s z log
  let events := stamps s z pruned
  have length : pruned.length ≤ log.length := List.length_filter_le _ _
  have bound : events.length = 2 * pruned.length + 2 := stamp_count _ _ _
  have delay := Nat.le_trans (waits_bound _ events)
    (total_timeline (unique_nodup (events.map Prod.fst)) events)
  change events.length ≤ _ ∧ (links pruned events).length ≤ _
  rw [links, List.length_append, exchange_count]
  omega

omit [DecidableEq V] in
private theorem consecutive_ends {a b : Nat} {ts : List Nat} (h : (a,b) ∈ consecutive ts) :
    a ∈ ts ∧ b ∈ ts := by
  induction ts with
  | nil => simp [consecutive] at h
  | cons t ts ih =>
    cases ts with
    | nil => simp [consecutive] at h
    | cons u us =>
      rw [consecutive, List.mem_cons] at h
      rcases h with eq | tail
      · cases eq
        simp
      · exact ⟨List.mem_cons_of_mem _ (ih tail).1, List.mem_cons_of_mem _ (ih tail).2⟩

theorem mem_links (log : Trace V) (events : List (V × Nat)) (a b : V × Nat) :
    (a,b) ∈ links log events ↔ Arc log events a b := by
  unfold links
  rw [List.mem_append]
  constructor
  · rintro (delay | meet)
    · obtain ⟨u, _, mem⟩ := List.mem_flatMap.mp delay
      obtain ⟨⟨t,t'⟩, h, eq⟩ := List.mem_map.mp mem
      cases eq
      exact .wait h
    · obtain ⟨⟨u,v,t⟩, h, mem⟩ := List.mem_flatMap.mp meet
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with eq | eq
      · cases eq
        exact .exchange (Or.inl h)
      · cases eq
        exact .exchange (Or.inr h)
  · intro step
    cases step with
    | @wait u x y h =>
      have first := (on_timeline events u x).mp (consecutive_ends h).1
      have person : u ∈ unique (events.map Prod.fst) :=
        mem_unique.mpr (List.mem_map.mpr ⟨_, first, rfl⟩)
      exact Or.inl (List.mem_flatMap.mpr ⟨u, person, List.mem_map.mpr ⟨_, h, rfl⟩⟩)
    | exchange meet =>
      right
      rcases meet with h | h <;> exact List.mem_flatMap.mpr ⟨_, h, by simp⟩

theorem arc_target (log : Trace V) (s z a b : V × Nat)
    (h : Arc log (stamps s z log) a b) : b ∈ stamps s z log := by
  cases h with
  | wait h => exact (on_timeline _ _ _).mp (consecutive_ends h).2
  | exchange meet =>
    rcases meet with h | h <;>
      exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_, h, by simp⟩)))

def query (log : Trace V) (s z : V × Nat) : Bool :=
  let pruned := window s z log
  let events := stamps s z pruned
  let graph := links pruned events
  decide (s.2 ≤ z.2) && finiteBFS events (fun a b => decide ((a,b) ∈ graph))
    ⟨s, by simp [events, stamps]⟩ ⟨z, by simp [events, stamps]⟩

/-- Exercise 11. The executable query handles the raw sorted trace, including
events outside the query interval and queries ending before they start. -/
theorem query_correct (ordered : Chronological log) (s z : V × Nat) :
    query log s z = true ↔ ∃ t, t ≤ z.2 ∧ Journey log s (z.1,t) := by
  simp only [query, Bool.and_eq_true, decide_eq_true_eq]
  rw [finiteBFS_iff _ _ _ (fun a b => decide_eq_true_iff.trans
    (mem_links _ _ a b)) (arc_target _ _ _)]
  constructor
  · rintro ⟨le, path⟩
    exact (raw_iff ordered le).mpr path
  · rintro ⟨t, h, p⟩
    have le := Nat.le_trans p.after_start h
    exact ⟨le, (raw_iff ordered le).mp ⟨t,h,p⟩⟩

theorem printed_query :
    query [(1,2,4), (2,4,8), (3,4,8), (1,4,12)] (1,2) (3,8) = true := by decide

end Temporal


namespace Robots

def adjacent (G : Breadth.Graph V) (x y : V) := y ∈ G.nb x

theorem near_iff_seen (G : Breadth.Graph V) (r : Nat) (x y : V) :
    Near (adjacent G) r x y ↔ Breadth.seen G y r x = true := by
  induction r generalizing x with
  | zero => simp [Near, Breadth.seen]
  | succ r ih =>
    rw [Near, Breadth.seen, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (eq | ⟨z, e, near⟩)
      · subst x
        exact Or.inl (Breadth.seen_iff.mpr ⟨[], .start, Nat.zero_le _⟩)
      · exact Or.inr ⟨z, e, (ih z).mp near⟩
    · rintro (already | ⟨z, e, found⟩)
      · obtain ⟨xs, w, len⟩ := Breadth.seen_iff.mp already
        cases w with
        | start => exact Or.inl rfl
        | step q e =>
          exact Or.inr ⟨_, G.symm e, (ih _).mpr
            (Breadth.seen_iff.mpr ⟨_, q, Nat.le_trans (Nat.le_succ _) len⟩)⟩
      · exact Or.inr ⟨z, e, (ih z).mpr found⟩

private def safeTest (G : Breadth.Graph V) (r : Nat) (p : V × V) :=
  !Breadth.seen G p.2 r p.1

private theorem safeTest_spec (G : Breadth.Graph V) (r : Nat) (p : V × V) :
    safeTest G r p = true ↔ Safe (adjacent G) r p := by
  simp [safeTest, Safe, near_iff_seen]

private def moveTest (G : Breadth.Graph V) (r : Nat) (p q : V × V) : Bool :=
  safeTest G r p && safeTest G r q &&
    decide ((q.1 ∈ G.nb p.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ q.2 ∈ G.nb p.2))

private theorem moveTest_spec (G : Breadth.Graph V) (r : Nat) (p q : V × V) :
    moveTest G r p q = true ↔ Move (adjacent G) r p q := by
  simp only [moveTest, Bool.and_eq_true, safeTest_spec, decide_eq_true_eq,
    Move, adjacent, and_assoc]

omit [DecidableEq V] in
private theorem listed (G : Breadth.Graph V) (p : V × V) :
    p ∈ configurations G.vertices :=
  List.mem_flatMap.mpr ⟨p.1, G.complete _, List.mem_map.mpr ⟨p.2, G.complete _, rfl⟩⟩

def feasible (G : Breadth.Graph V) (r : Nat) (a b c d : V) : Bool :=
  safeTest G r (a,b) && finiteBFS (configurations G.vertices) (moveTest G r)
    ⟨(a,b), listed G _⟩ ⟨(c,d), listed G _⟩

/-- Solved Exercise 2. Run BFS on pairs of positions. The initial check
also rejects an unsafe pair of stationary robots. -/
theorem feasible_correct (G : Breadth.Graph V) (r : Nat) (a b c d : V) :
    feasible G r a b c d = true ↔ Schedule (adjacent G) r a b c d := by
  rw [feasible, Bool.and_eq_true, safeTest_spec,
    finiteBFS_iff _ _ _ (moveTest_spec G r) (fun _ q _ => listed G q)]
  constructor
  · rintro ⟨safe, reach⟩
    exact (schedule_iff _ r safe).mpr reach
  · intro plan
    have initial : Safe (adjacent G) r (a,b) := by
      induction plan with
      | start safe => exact safe
      | left _ _ _ ih | right _ _ _ ih => exact ih
    exact ⟨initial, (schedule_iff _ _ initial).mp plan⟩

end Robots


namespace Species

variable {vs : List V}

private def row (vs : List V) (es : List (V × V)) (x : V) :=
  vs.filter fun y => decide (x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es))

private theorem mem_row (ev : Directed.Enumeration vs) (es : List (V × V)) (x y : V) :
    y ∈ row vs es x ↔ x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es) := by
  simp [row, ev.full]

private def graph (ev : Directed.Enumeration vs) (es : List (V × V)) : Breadth.Graph V where
  vertices := vs
  complete := ev.full
  unique := ev.unique
  nb := row vs es
  simple _ := ev.unique.sublist List.filter_sublist
  symm := by
    intro x y h
    obtain ⟨ne, adjacent⟩ := (mem_row ev es x y).mp h
    exact (mem_row ev es y x).mpr ⟨Ne.symm ne, adjacent.symm⟩
  loopless := by
    intro x mem
    exact ((mem_row ev es x x).mp mem).1 rfl

/-- A loop makes a coloring impossible. Test those separately before
constructing the simple undirected graph. -/
private def colorTest (ev : Directed.Enumeration vs) (es : List (V × V)) : Bool :=
  es.all (fun e => decide (e.1 ≠ e.2)) && Breadth.testBipartite (graph ev es)

private theorem colorTest_correct (ev : Directed.Enumeration vs) (es : List (V × V)) :
    colorTest ev es = true ↔ Colorable es := by
  simp only [colorTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Breadth.testBipartite_correct]
  constructor
  · rintro ⟨ne, color, proper⟩
    refine ⟨color, ?_⟩
    intro e mem
    exact proper e.1 e.2 ((mem_row ev es _ _).mpr ⟨ne e mem, Or.inl mem⟩)
  · rintro ⟨color, ok⟩
    refine ⟨fun e mem eq => ok e mem (congrArg color eq), color, ?_⟩
    intro x y e
    rcases ((mem_row ev es _ _).mp e).2 with xy | yx
    · exact ok (x,y) xy
    · exact Ne.symm (ok (y,x) yx)

/-- Use the two copies of each vertex already enumerated for Exercise 12. -/
def test (ev : Directed.Enumeration vs) (js : List (Judgment V)) : Bool :=
  colorTest (History.enumeration ev) (edges vs js)

theorem test_correct (ev : Directed.Enumeration vs) (js : List (Judgment V)) :
    test ev js = true ↔ Consistent js := by
  rw [test, colorTest_correct, consistent_iff vs ev.full]

end Species
end Kleinberg.GraphExercises

