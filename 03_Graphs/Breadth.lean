import Std

/-! ## Sections 3.2 and 3.4. Breadth-first search and bipartiteness -/
namespace Kleinberg.Breadth

variable {V : Type}

/-- Finite simple undirected graph represented by adjacency lists. -/
structure Graph (V : Type) where
  vertices : List V
  complete : ∀ x, x ∈ vertices
  unique : vertices.Nodup
  nb : V → List V
  simple : ∀ x, (nb x).Nodup
  symm : ∀ {x y}, y ∈ nb x → x ∈ nb y
  loopless : ∀ x, x ∉ nb x

/-- A walk's list contains the vertices before each step in reverse order.
Its length is the number of edges. The final vertex is a separate index. -/
inductive Walk (G : Graph V) (s : V) : List V → V → Prop where
  | start : Walk G s [] s
  | step {xs x y} : Walk G s xs x → y ∈ G.nb x → Walk G s (x :: xs) y

variable {G : Graph V} {s t x y : V} {xs ys : List V} {i j k : Nat}

theorem Walk.join (p : Walk G s xs x) (q : Walk G x ys t) :
    Walk G s (ys ++ xs) t := by
  induction q with
  | start => exact p
  | step _ e ih => exact .step ih e

theorem Walk.reverse (p : Walk G s xs t) :
    ∃ ys, Walk G t ys s ∧ ys.length = xs.length := by
  induction p with
  | start => exact ⟨[], .start, rfl⟩
  | step _ e ih =>
    obtain ⟨ys, q, eq⟩ := ih
    exact ⟨_, (Walk.step .start (G.symm e)).join q, by simp [eq]⟩

/-- Splitting at one occurrence and rejoining lets us remove a detour. -/
theorem Walk.split {a b : List V} (p : Walk G s (a ++ x :: b) t) :
    Walk G s b x ∧ Walk G x (a ++ [x]) t := by
  induction a generalizing t with
  | nil =>
    cases p with
    | step q e => exact ⟨q, .step .start e⟩
  | cons _ _ ih =>
    cases p with
    | step q e =>
      obtain ⟨u, v⟩ := ih q
      exact ⟨u, .step v e⟩

def Reach (G : Graph V) (s t : V) : Prop := ∃ xs, Walk G s xs t

theorem Reach.refl (G : Graph V) (s : V) : Reach G s s := ⟨[], .start⟩

theorem Reach.trans (p : Reach G s x) (q : Reach G x t) : Reach G s t := by
  obtain ⟨_, a⟩ := p
  obtain ⟨_, b⟩ := q
  exact ⟨_, a.join b⟩

theorem Reach.symm (p : Reach G s t) : Reach G t s := by
  obtain ⟨_, a⟩ := p
  obtain ⟨_, b, _⟩ := a.reverse
  exact ⟨_, b⟩

/-- (3.8) Components coincide or are disjoint. -/
theorem components (G : Graph V) (s t : V) :
    (∀ v, Reach G s v ↔ Reach G t v) ∨ (∀ v, Reach G s v → ¬ Reach G t v) := by
  by_cases h : Reach G s t
  · exact Or.inl fun _ => ⟨h.symm.trans, h.trans⟩
  · exact Or.inr fun _ a b => h (a.trans b.symm)

/-- The general exploration rule can take any edge out of the known region. -/
inductive Growth (G : Graph V) (s : V) : (V → Prop) → Prop where
  | start : Growth G s (fun v => v = s)
  | add {R u v} : Growth G s R → R u → v ∈ G.nb u → ¬ R v →
      Growth G s (fun w => R w ∨ w = v)

theorem Growth.invariant {R : V → Prop} (run : Growth G s R) :
    R s ∧ ∀ v, R v → Reach G s v := by
  induction run with
  | start =>
    exact ⟨rfl, fun v h => h.symm ▸ Reach.refl G s⟩
  | add _ hu edge _ ih =>
    refine ⟨Or.inl ih.1, ?_⟩
    rintro v (hv | rfl)
    · exact ih.2 v hv
    · obtain ⟨_, p⟩ := ih.2 _ hu
      exact ⟨_, .step p edge⟩

/-- (3.5) No outgoing edges means the component is complete. -/
theorem growth_correct {R : V → Prop} (run : Growth G s R)
    (halt : ∀ u v, R u → v ∈ G.nb u → R v) (t : V) : R t ↔ Reach G s t := by
  refine ⟨run.invariant.2 t, ?_⟩
  rintro ⟨_, walk⟩
  induction walk with
  | start => exact run.invariant.1
  | step _ edge ih => exact halt _ _ ih edge

/-- Distance is characterized by attainment and a universal lower bound. -/
def Distance (G : Graph V) (s t : V) (k : Nat) : Prop :=
  (∃ xs, Walk G s xs t ∧ xs.length = k) ∧ ∀ ys, Walk G s ys t → k ≤ ys.length

theorem shortest_simple (w : Walk G s xs t) (minim : ∀ ys, Walk G s ys t → xs.length ≤ ys.length) :
    (t :: xs).Nodup := by
  induction w with
  | start => simp
  | @step xs v u p e ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro h
      obtain ⟨a, b, eq⟩ := List.mem_iff_append.mp h
      have q := Walk.step p e
      rw [eq] at q
      have le := minim _ q.split.1
      rw [eq, List.length_append, List.length_cons] at le
      omega
    · intro ys q
      exact Nat.le_of_succ_le_succ (minim _ (.step q e))

variable [DecidableEq V]

/-- Wave expansion. The next visited set is the old set plus its neighbors. -/
def seen (G : Graph V) (s : V) : Nat → V → Bool
  | 0, v => decide (v = s)
  | k + 1, v => seen G s k v || (G.nb v).any (seen G s k)

def Layer (G : Graph V) (s : V) (k : Nat) (v : V) : Prop :=
  seen G s k v = true ∧ ∀ i, i < k → seen G s i v ≠ true

theorem seen_iff : seen G s k t = true ↔ ∃ xs, Walk G s xs t ∧ xs.length ≤ k := by
  induction k generalizing t with
  | zero =>
    simp only [seen, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨[], .start, Nat.le_refl _⟩
    · rintro ⟨xs, p, bound⟩
      cases p with
      | start => rfl
      | step => simp at bound
  | succ k ih =>
    rw [seen, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (old | ⟨u, e, present⟩)
      · obtain ⟨xs, p, le⟩ := ih.mp old
        exact ⟨xs, p, Nat.le_succ_of_le le⟩
      · obtain ⟨xs, p, le⟩ := ih.mp present
        exact ⟨_, .step p (G.symm e), Nat.succ_le_succ le⟩
    · rintro ⟨_, p, le⟩
      cases p with
      | start => exact Or.inl (ih.mpr ⟨[], .start, Nat.zero_le _⟩)
      | step q e =>
        exact Or.inr ⟨_, G.symm e, ih.mpr ⟨_, q, Nat.le_of_succ_le_succ le⟩⟩

/-- (3.3) First discovery is equivalent to exact shortest-path distance. -/
theorem layer_iff : Layer G s k t ↔ Distance G s t k := by
  constructor
  · rintro ⟨visited, fresh⟩
    have low : ∀ ys, Walk G s ys t → k ≤ ys.length := by
      intro ys w
      exact Nat.le_of_not_gt fun lt => fresh _ lt (seen_iff.mpr ⟨ys, w, Nat.le_refl _⟩)
    obtain ⟨xs, w, high⟩ := seen_iff.mp visited
    exact ⟨⟨xs, w, Nat.le_antisymm high (low _ w)⟩, low⟩
  · rintro ⟨⟨xs, w, eq⟩, low⟩
    refine ⟨seen_iff.mpr ⟨_, w, Nat.le_of_eq eq⟩, ?_⟩
    intro i lt found
    obtain ⟨ys, q, len⟩ := seen_iff.mp found
    exact Nat.not_le_of_lt lt (Nat.le_trans (low _ q) len)

theorem seen_layer (h : seen G s k t = true) : ∃ i, i ≤ k ∧ Layer G s i t := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ i, i < k ∧ seen G s i t = true
    · obtain ⟨i, lt, old⟩ := earlier
      obtain ⟨j, le, present⟩ := ih i lt old
      exact ⟨j, Nat.le_trans le (Nat.le_of_lt lt), present⟩
    · exact ⟨k, Nat.le_refl _, h, fun i lt old => earlier ⟨i, lt, old⟩⟩

/-- (3.3) The union of the layers is exactly the component of the root. -/
theorem reach_iff_layer : Reach G s t ↔ ∃ k, Layer G s k t := by
  constructor
  · rintro ⟨xs, p⟩
    obtain ⟨k, _, h⟩ := seen_layer (seen_iff.mpr ⟨xs, p, Nat.le_refl _⟩)
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    obtain ⟨xs, p, _⟩ := (layer_iff.mp h).1
    exact ⟨xs, p⟩

theorem layer_unique (a : Layer G s i t) (b : Layer G s j t) : i = j :=
  Nat.le_antisymm (Nat.le_of_not_gt fun lt => a.2 _ lt b.1)
    (Nat.le_of_not_gt fun lt => b.2 _ lt a.1)

theorem layer_zero (G : Graph V) (s : V) : Layer G s 0 s := by
  simp [Layer, seen]

/-- Every last edge of a shortest path has its tail in the previous layer. -/
theorem previous (h : Layer G s (k + 1) t) (e : t ∈ G.nb x)
    (p : Walk G s xs x) (len : xs.length = k) : Layer G s k x := by
  refine layer_iff.mpr ⟨⟨xs, p, len⟩, fun ys q => ?_⟩
  exact Nat.le_of_succ_le_succ ((layer_iff.mp h).2 _ (.step q e))

/-- The usual BFS recurrence, with a choice of parent in the current layer. -/
theorem layer_succ : Layer G s (k + 1) t ↔
    seen G s k t = false ∧ ∃ x, Layer G s k x ∧ t ∈ G.nb x := by
  constructor
  · intro h
    obtain ⟨xs, p, len⟩ := (layer_iff.mp h).1
    refine ⟨Bool.eq_false_iff.mpr (h.2 k (Nat.lt_succ_self _)), ?_⟩
    cases p with
    | start => simp at len
    | step q e => exact ⟨_, previous h e q (Nat.succ.inj len), e⟩
  · rintro ⟨notSeen, x, hx, e⟩
    obtain ⟨xs, p, len⟩ := (layer_iff.mp hx).1
    refine layer_iff.mpr ⟨⟨_, .step p e, congrArg Nat.succ len⟩, ?_⟩
    intro ys w
    exact Nat.lt_of_not_ge fun short =>
      (Bool.eq_false_iff.mp notSeen) (seen_iff.mpr ⟨ys, w, short⟩)

/-- (3.4) Every edge in the component spans at most one layer. -/
theorem adjacent_layers (a : Layer G s i x) (b : Layer G s j y) (e : y ∈ G.nb x) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  obtain ⟨xs, p, rfl⟩ := (layer_iff.mp a).1
  obtain ⟨ys, q, rfl⟩ := (layer_iff.mp b).1
  exact ⟨(layer_iff.mp a).2 _ (.step q (G.symm e)), (layer_iff.mp b).2 _ (.step p e)⟩


/-! ### Bipartiteness -/

/-- A simple cycle with no repeated vertex other than the closing point. -/
def OddCycle (G : Graph V) : Prop :=
  ∃ x xs, Walk G x xs x ∧ xs.Nodup ∧ 3 ≤ xs.length ∧ xs.length % 2 = 1

def Proper (G : Graph V) (color : V → Bool) : Prop :=
  ∀ x y, y ∈ G.nb x → color x ≠ color y

def Bipartite (G : Graph V) : Prop := ∃ color, Proper G color

omit [DecidableEq V] in
theorem walk_parity {color : V → Bool} (proper : Proper G color) (p : Walk G s xs t) :
    (color s = color t ↔ xs.length % 2 = 0) := by
  induction p with
  | start => simp
  | @step xs u v _ e ih =>
    have ne := proper u v e
    rw [List.length_cons]
    cases hs : color s <;> cases hu : color u <;> cases hv : color v <;>
      simp [hs, hu, hv] at ne ih ⊢ <;> omega

omit [DecidableEq V] in
/-- (3.14) A proper coloring rules out odd cycles. -/
theorem no_odd_cycle (b : Bipartite G) : ¬ OddCycle G := by
  rintro ⟨x, xs, p, _, _, odd⟩
  obtain ⟨_, proper⟩ := b
  have even := (walk_parity proper p).mp rfl
  omega

private theorem repetition {xs : List V} (h : ¬ xs.Nodup) :
    ∃ (a b c : List V) (v : V), xs = a ++ v :: (b ++ v :: c) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases occurs : x ∈ xs
    · obtain ⟨b, c, rfl⟩ := List.mem_iff_append.mp occurs
      exact ⟨[], b, c, x, rfl⟩
    · obtain ⟨a, b, c, v, eq⟩ := ih fun nd => h (List.nodup_cons.mpr ⟨occurs, nd⟩)
      exact ⟨x :: a, b, c, v, by rw [eq]; rfl⟩

/-- Split at two occurrences of a repeated vertex. The two shorter closed
walks have lengths adding up to the original, so one of them is odd. -/
theorem odd_walk_cycle (p : Walk G s xs s) (odd : xs.length % 2 = 1) :
    OddCycle G := by
  generalize len : xs.length = k
  induction k using Nat.strongRecOn generalizing s xs with
  | ind k ih =>
    by_cases nd : xs.Nodup
    · refine ⟨s, xs, p, nd, ?_, odd⟩
      have ne : xs.length ≠ 1 := by
        intro one
        cases p with
        | start => simp at one
        | step q e =>
          cases q with
          | start => exact G.loopless _ e
          | step => simp at one
      omega
    · obtain ⟨a, b, c, v, rfl⟩ := repetition nd
      obtain ⟨q, r⟩ := p.split
      obtain ⟨u, w⟩ := q.split
      simp only [List.length_append, List.length_cons] at odd len
      by_cases small : (b ++ [v]).length % 2 = 1
      · exact ih _ (by simp; omega) w small rfl
      · apply ih _ _ (u.join r) _ rfl
        all_goals simp at small ⊢ <;> omega

def SameLayerEdge (G : Graph V) (s : V) : Prop :=
  ∃ k x y, Layer G s k x ∧ Layer G s k y ∧ y ∈ G.nb x

theorem cycle_of_same_layer (h : SameLayerEdge G s) : OddCycle G := by
  obtain ⟨k, x, y, a, b, e⟩ := h
  obtain ⟨xs, p, len⟩ := (layer_iff.mp a).1
  obtain ⟨ys, q, len'⟩ := (layer_iff.mp b).1
  obtain ⟨zs, r, rev⟩ := q.reverse
  exact odd_walk_cycle ((p.step e).join r) (by simp; omega)

private theorem subset_bound {xs ys : List V} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub List.mem_cons_self
    have le := ih (ys := ys.erase x) tail fun v hv =>
      (List.mem_erase_of_ne (show v ≠ x from fun eq => fresh (eq ▸ hv))).mpr
        (sub (List.mem_cons_of_mem _ hv))
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

theorem depth_bound (h : Layer G s k t) : k < G.vertices.length := by
  obtain ⟨xs, p, len⟩ := (layer_iff.mp h).1
  have nd := shortest_simple p (fun ys q => len ▸ (layer_iff.mp h).2 ys q)
  have bound := subset_bound (ys := G.vertices) nd (fun _ _ => G.complete _)
  rw [List.length_cons, len] at bound
  exact bound

def inLayer (G : Graph V) (s : V) : Nat → V → Bool
  | 0, v => seen G s 0 v
  | k + 1, v => seen G s (k + 1) v && !seen G s k v

theorem inLayer_iff : inLayer G s k t = true ↔ Layer G s k t := by
  cases k with
  | zero => simp [inLayer, Layer]
  | succ k =>
    simp only [inLayer, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h, prev⟩
      refine ⟨h, ?_⟩
      intro i lt found
      obtain ⟨xs, w, le⟩ := seen_iff.mp found
      exact (Bool.eq_false_iff.mp prev)
        (seen_iff.mpr ⟨xs, w, Nat.le_trans le (Nat.le_of_lt_succ lt)⟩)
    · exact fun h => ⟨h.1, Bool.eq_false_iff.mpr (h.2 k (Nat.lt_succ_self _))⟩

/-- Blue (true) means an odd BFS layer. -/
def blue (G : Graph V) (s v : V) : Bool :=
  (List.range G.vertices.length).any fun k => inLayer G s k v && decide (k % 2 = 1)

theorem blue_iff (h : Layer G s k t) : blue G s t = true ↔ k % 2 = 1 := by
  simp only [blue, List.any_eq_true, List.mem_range, Bool.and_eq_true, inLayer_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, hj, odd⟩
    exact layer_unique hj h ▸ odd
  · intro odd
    exact ⟨k, depth_bound h, h, odd⟩

/-- (3.15) The two branches are exclusive. A same-layer edge yields a
simple odd cycle, and otherwise coloring by BFS parity is valid. -/
theorem bfs_dichotomy (connected : ∀ t, Reach G s t) :
    (¬ SameLayerEdge G s ∧ Proper G (blue G s)) ∨
    (SameLayerEdge G s ∧ OddCycle G ∧ ¬ Bipartite G) := by
  by_cases h : SameLayerEdge G s
  · have cycle := cycle_of_same_layer h
    exact Or.inr ⟨h, cycle, fun b => no_odd_cycle b cycle⟩
  · refine Or.inl ⟨h, ?_⟩
    intro x y e same
    obtain ⟨i, a⟩ := reach_iff_layer.mp (connected x)
    obtain ⟨j, b⟩ := reach_iff_layer.mp (connected y)
    have bounds := adjacent_layers a b e
    have parity : i % 2 = 1 ↔ j % 2 = 1 := by
      rw [← blue_iff a, ← blue_iff b, same]
    have eq : i = j := by omega
    subst j
    exact h ⟨i, x, y, a, b, e⟩


/-! ### Exercise 9. A separating vertex in a singleton intermediate layer -/

theorem prior_layer (h : Layer G s k t) (le : i ≤ k) : ∃ v, Layer G s i v := by
  induction k generalizing t with
  | zero =>
    have eq : i = 0 := by omega
    exact ⟨s, eq ▸ layer_zero G s⟩
  | succ k ih =>
    by_cases eq : i = k + 1
    · exact ⟨t, eq ▸ h⟩
    · obtain ⟨_, v, hv, _⟩ := layer_succ.mp h
      exact ih hv (by omega)

def SingleLayer (G : Graph V) (s : V) (i : Nat) (v : V) : Prop :=
  Layer G s i v ∧ ∀ u, Layer G s i u → u = v

/-- If every intermediate layer has two witnesses, these and the root
give 2k + 1 distinct vertices in layers 0 through k. -/
private theorem wide_layers (h : Layer G s j t)
    (wide : ∀ i, 0 < i → i < j → ∀ v, ¬ SingleLayer G s i v)
    (lt : k < j) : ∃ xs : List V, xs.Nodup ∧ xs.length = 2 * k + 1 ∧
        ∀ x, x ∈ xs → ∃ d, d ≤ k ∧ Layer G s d x := by
  induction k with
  | zero =>
    refine ⟨[s], by simp, rfl, ?_⟩
    intro x hx
    have eq : x = s := by simpa using hx
    exact ⟨0, Nat.le_refl _, eq ▸ layer_zero G s⟩
  | succ k ih =>
    obtain ⟨xs, nd, len, mem⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := prior_layer h (Nat.le_of_lt lt)
    have other : ∃ y, Layer G s (k + 1) y ∧ y ≠ x := by
      apply Classical.byContradiction
      intro none
      exact wide _ (Nat.zero_lt_succ _) lt x
        ⟨hx, fun y hy => Classical.byContradiction fun ne => none ⟨y, hy, ne⟩⟩
    obtain ⟨y, hy, ne⟩ := other
    have fresh : ∀ v, Layer G s (k + 1) v → v ∉ xs := by
      intro v hv m
      obtain ⟨d, le, hd⟩ := mem v m
      have eq := layer_unique hv hd
      omega
    refine ⟨y :: x :: xs, ?_, by simp; omega, ?_⟩
    · simp [ne, fresh x hx, fresh y hy, nd]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | tail
      · exact ⟨_, Nat.le_refl _, hy⟩
      rcases List.mem_cons.mp tail with rfl | rest
      · exact ⟨_, Nat.le_refl _, hx⟩
      obtain ⟨d, le, hd⟩ := mem v rest
      exact ⟨d, Nat.le_succ_of_le le, hd⟩

theorem singleton_layer (dist : Distance G s t j) (far : G.vertices.length < 2 * j) :
    ∃ i v, 0 < i ∧ i < j ∧ SingleLayer G s i v := by
  apply Classical.byContradiction
  intro none
  have wide : ∀ i, 0 < i → i < j → ∀ v, ¬ SingleLayer G s i v :=
    fun i pos low v single => none ⟨i, v, pos, low, single⟩
  have h := layer_iff.mpr dist
  obtain ⟨xs, nd, len, mem⟩ := wide_layers (k := j - 1) h wide (by omega)
  have fresh : t ∉ xs := by
    intro ht
    obtain ⟨d, le, hd⟩ := mem t ht
    have eq := layer_unique hd h
    omega
  have bound := subset_bound (ys := G.vertices) (List.nodup_cons.mpr ⟨fresh, nd⟩)
    (fun _ _ => G.complete _)
  rw [List.length_cons] at bound
  omega

/-- A walk avoiding the only vertex in layer i stays strictly below i. -/
theorem below_separator {v : V} (single : SingleLayer G s i v) (pos : 0 < i)
    (p : Walk G s xs t) (avoids : v ∉ t :: xs) : ∃ d, d < i ∧ Layer G s d t := by
  induction p with
  | start => exact ⟨0, pos, layer_zero G s⟩
  | @step xs a b p e ih =>
    obtain ⟨d, lt, prev⟩ := ih fun mem => avoids (List.mem_cons_of_mem _ mem)
    obtain ⟨k, curr⟩ := reach_iff_layer.mp (show Reach G s b from ⟨_, p.step e⟩)
    have near := (adjacent_layers prev curr e).2
    have ne : k ≠ i := by
      intro eq
      subst k
      exact avoids (List.mem_cons.mpr (Or.inl (single.2 b curr).symm))
    exact ⟨k, by omega, curr⟩

/-- Deleting v removes exactly the walks containing it. The BFS algorithm
can locate v by scanning the intermediate layer lists for a singleton. -/
theorem separator (dist : Distance G s t j) (far : G.vertices.length < 2 * j) :
    ∃ v, v ≠ s ∧ v ≠ t ∧ ∀ xs, Walk G s xs t → v ∈ xs := by
  obtain ⟨i, v, pos, lt, single⟩ := singleton_layer dist far
  have h := layer_iff.mpr dist
  have ne : v ≠ t := by
    intro eq
    subst v
    exact Nat.ne_of_lt lt (layer_unique single.1 h)
  refine ⟨v, ?_, ne, ?_⟩
  · intro eq
    subst v
    exact Nat.ne_of_lt pos (layer_unique (layer_zero G s) single.1)
  · intro xs path
    apply Classical.byContradiction
    intro missing
    obtain ⟨d, low, hd⟩ := below_separator single pos path (by simp [ne, missing])
    have eq := layer_unique hd h
    omega


/-! ### Exercise 10. Count shortest paths by dynamic programming -/

/-- Predecessor lists taken from a BFS layering. -/
def parents (G : Graph V) (s : V) (k : Nat) (v : V) : List V :=
  (G.nb v).filter (inLayer G s k)

theorem mem_parents : x ∈ parents G s k t ↔ t ∈ G.nb x ∧ Layer G s k x := by
  rw [parents, List.mem_filter, inLayer_iff]
  exact and_congr ⟨G.symm, G.symm⟩ Iff.rfl

/-- Specification only. In each block, prefix each route by its last
predecessor. The numerical algorithm below never constructs these lists. -/
def routes (G : Graph V) (s : V) : Nat → V → List (List V)
  | 0, _ => [[]]
  | k + 1, t => (parents G s k t).flatMap fun x => (routes G s k x).map (x :: ·)

theorem routes_spec (h : Layer G s k t) :
    xs ∈ routes G s k t ↔ Walk G s xs t ∧ xs.length = k := by
  induction k generalizing t xs with
  | zero =>
    have eq : t = s := by simpa [Layer, seen] using h
    subst t
    cases xs with
    | nil => exact iff_of_true (by simp [routes]) ⟨.start, rfl⟩
    | cons => simp [routes]
  | succ k ih =>
    rw [routes, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hp⟩
      obtain ⟨e, layer⟩ := mem_parents.mp hx
      obtain ⟨ys, q, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w, len⟩ := (ih layer).mp q
      exact ⟨.step w e, congrArg Nat.succ len⟩
    · rintro ⟨w, len⟩
      cases w with
      | start => simp at len
      | step q e =>
        have layer := previous h e q (Nat.succ.inj len)
        exact ⟨_, mem_parents.mpr ⟨e, layer⟩,
          List.mem_map.mpr ⟨_, (ih layer).mpr ⟨q, Nat.succ.inj len⟩, rfl⟩⟩

theorem routes_nodup (G : Graph V) (s t : V) (k : Nat) : (routes G s k t).Nodup := by
  induction k generalizing t with
  | zero => simp [routes]
  | succ k ih =>
    rw [routes, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact (ih a).imp fun ne eq => ne (List.cons.inj eq).2
    · have nd : (parents G s k t).Nodup := (G.simple t).sublist List.filter_sublist
      apply nd.imp
      intro a b ne xs hx ys hy eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

/-- One table entry per vertex. Depth and the previous counts are stored
values. Only neighbors in the preceding layer contribute. -/
def countRow (G : Graph V) (depth count : V → Nat) (v : V) : Nat :=
  if depth v = 0 then 1
  else (((G.nb v).filter fun u => decide (depth u + 1 = depth v)).map count).sum

/-- Reverse BFS order for foldr. The count at the root is 1. -/
def countTable (G : Graph V) (depth : V → Nat) (order : List V) : V → Nat :=
  order.foldr (fun v count x => if x = v then countRow G depth count v else count x)
    (fun _ => 0)

def Depths (G : Graph V) (s : V) (depth : V → Nat) : Prop :=
  ∀ v k, Layer G s k v → depth v = k

theorem row_correct {depth count : V → Nat} (labels : Depths G s depth)
    (h : Layer G s k t)
    (prev : ∀ x d, Layer G s d x → d < k → count x = (routes G s d x).length) :
    countRow G depth count t = (routes G s k t).length := by
  unfold countRow
  rw [labels _ _ h]
  cases k with
  | zero => simp [routes]
  | succ k =>
    have preds : ((G.nb t).filter fun u => decide (depth u + 1 = k + 1)) = parents G s k t := by
      unfold parents
      apply List.filter_congr
      intro u edge
      obtain ⟨xs, w, _⟩ := (layer_iff.mp h).1
      obtain ⟨i, hu⟩ := reach_iff_layer.mp (show Reach G s u from ⟨_, w.step edge⟩)
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, inLayer_iff, labels _ _ hu, Nat.succ.injEq]
      exact ⟨fun eq => eq ▸ hu, fun other => layer_unique hu other⟩
    rw [if_neg (Nat.succ_ne_zero _), preds, routes, List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [List.length_map]
    exact prev x k (mem_parents.mp hx).2 (Nat.lt_succ_self _)

/-- Every computed entry counts a duplicate-free, exhaustive collection of
shortest paths. The current sublist already contains all earlier layers. -/
theorem countTable_correct {depth : V → Nat} {order : List V}
    (labels : Depths G s depth)
    (sorted : order.Pairwise (fun a b => depth b ≤ depth a))
    (prior : ∀ v, v ∈ order → ∀ u d, Layer G s d u → d < depth v → u ∈ order)
    (mem : t ∈ order) (h : Layer G s k t) :
    countTable G depth order t = (routes G s k t).length := by
  induction order generalizing t k with
  | nil => simp at mem
  | cons v rest ih =>
    obtain ⟨bound, tail⟩ := List.pairwise_cons.mp sorted
    have earlier : ∀ u d, Layer G s d u → d < depth v → u ∈ rest := by
      intro u d hu lt
      have ne : u ≠ v := by
        intro eq
        subst u
        exact Nat.ne_of_lt lt (labels _ _ hu).symm
      exact (List.mem_cons.mp (prior v List.mem_cons_self u d hu lt)).resolve_left ne
    have priorRest : ∀ w, w ∈ rest → ∀ u d, Layer G s d u → d < depth w → u ∈ rest :=
      fun w hw u d hu lt => earlier u d hu (Nat.lt_of_lt_of_le lt (bound w hw))
    by_cases eq : t = v
    · subst t
      change (if v = v then countRow G depth (countTable G depth rest) v
        else countTable G depth rest v) = _
      rw [if_pos rfl]
      apply row_correct labels h
      intro u d hu lt
      exact ih tail priorRest (earlier u d hu (by rw [labels _ _ h]; exact lt)) hu
    · have ht := (List.mem_cons.mp mem).resolve_left eq
      simpa [countTable, eq] using ih tail priorRest ht h

/-- With one entry per vertex, the table examines one adjacency list per
entry. These work units count one row update plus one test per neighbor. -/
def tableWork (G : Graph V) (order : List V) : Nat :=
  (order.map fun v => 1 + (G.nb v).length).sum

omit [DecidableEq V] in
theorem table_work (G : Graph V) (order : List V) :
    tableWork G order = order.length + (order.map fun v => (G.nb v).length).sum := by
  induction order with
  | nil => simp [tableWork]
  | cons v rest ih =>
    unfold tableWork at *
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega


/-! ### Executable layer lists and the count returned for any target -/

def layerList (G : Graph V) (s : V) (k : Nat) : List V :=
  G.vertices.filter (inLayer G s k)

theorem mem_layerList : t ∈ layerList G s k ↔ Layer G s k t := by
  simp [layerList, G.complete, inLayer_iff]

def depthOf (G : Graph V) (s t : V) : Nat :=
  ((List.range G.vertices.length).find? fun k => inLayer G s k t).getD G.vertices.length

theorem depthOf_correct (G : Graph V) (s : V) : Depths G s (depthOf G s) := by
  intro t k h
  unfold depthOf
  cases eq : (List.range G.vertices.length).find? (fun i => inLayer G s i t) with
  | none =>
    exact False.elim (List.find?_eq_none.mp eq k (List.mem_range.mpr (depth_bound h))
      (inLayer_iff.mpr h))
  | some i =>
    have hi := List.find?_some (p := fun j => inLayer G s j t) eq
    exact layer_unique (inLayer_iff.mp hi) h

def reversedBFS (G : Graph V) (s : V) : List V :=
  (List.range G.vertices.length).reverse.flatMap (layerList G s)

theorem mem_reversedBFS : t ∈ reversedBFS G s ↔ Reach G s t := by
  simp only [reversedBFS, List.mem_flatMap, List.mem_reverse, List.mem_range, mem_layerList,
    reach_iff_layer]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, depth_bound h, h⟩⟩

theorem reversedBFS_nodup (G : Graph V) (s : V) : (reversedBFS G s).Nodup := by
  rw [reversedBFS, List.Nodup, List.pairwise_flatMap, List.pairwise_reverse]
  refine ⟨fun _ _ => G.unique.sublist List.filter_sublist, ?_⟩
  apply List.pairwise_lt_range.imp
  intro i j lt x hx y hy eq
  subst y
  exact Nat.ne_of_lt lt (layer_unique (mem_layerList.mp hy) (mem_layerList.mp hx))

theorem reversedBFS_sorted (G : Graph V) (s : V) :
    (reversedBFS G s).Pairwise (fun a b => depthOf G s b ≤ depthOf G s a) := by
  rw [reversedBFS, List.pairwise_flatMap, List.pairwise_reverse]
  constructor
  · intro i _
    apply (show (layerList G s i).Nodup from G.unique.sublist List.filter_sublist).imp_of_mem
    intro x y hx hy _
    rw [depthOf_correct G s x i (mem_layerList.mp hx),
      depthOf_correct G s y i (mem_layerList.mp hy)]
    exact Nat.le_refl _
  · apply List.pairwise_lt_range.imp
    intro i j lt x hx y hy
    rw [depthOf_correct G s x j (mem_layerList.mp hx),
      depthOf_correct G s y i (mem_layerList.mp hy)]
    exact Nat.le_of_lt lt

def pathCount (G : Graph V) (s t : V) : Nat :=
  countTable G (depthOf G s) (reversedBFS G s) t

/-- The number returned is the cardinality of a duplicate-free, exhaustive
list of shortest simple paths. The list occurs only in the specification. -/
theorem pathCount_correct (dist : Distance G s t k) :
    ∃ paths : List (List V), paths.Nodup ∧ paths.length = pathCount G s t ∧
      ∀ xs, xs ∈ paths ↔ Walk G s xs t ∧ xs.length = k ∧ (t :: xs).Nodup := by
  have h := layer_iff.mpr dist
  refine ⟨routes G s k t, routes_nodup _ _ _ _, ?_, ?_⟩
  · symm
    apply countTable_correct (depthOf_correct G s) (reversedBFS_sorted G s) _
      (mem_reversedBFS.mpr (reach_iff_layer.mpr ⟨k, h⟩)) h
    exact fun _ _ _ d hd _ => mem_reversedBFS.mpr (reach_iff_layer.mpr ⟨d, hd⟩)
  · intro xs
    rw [routes_spec h]
    constructor
    · rintro ⟨w, len⟩
      exact ⟨w, len, shortest_simple w fun ys q => len ▸ dist.2 ys q⟩
    · exact fun ⟨w, len, _⟩ => ⟨w, len⟩

theorem pathCount_unreachable (none : ¬ Reach G s t) : pathCount G s t = 0 := by
  have missing : t ∉ reversedBFS G s := fun mem => none (mem_reversedBFS.mp mem)
  unfold pathCount
  generalize reversedBFS G s = order at *
  induction order with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.mem_cons, not_or] at missing
    simpa [countTable, missing.1] using ih missing.2


/-! ### Bipartiteness for arbitrary components -/

theorem final_seen : seen G s G.vertices.length t = true ↔ Reach G s t := by
  constructor
  · intro h
    obtain ⟨xs, w, _⟩ := seen_iff.mp h
    exact ⟨xs, w⟩
  · intro h
    obtain ⟨k, hk⟩ := reach_iff_layer.mp h
    obtain ⟨xs, w, len⟩ := (layer_iff.mp hk).1
    exact seen_iff.mpr ⟨xs, w, Nat.le_of_lt (by rw [len]; exact depth_bound hk)⟩

/-- Choose the same root for all vertices of the same component. -/
def root (G : Graph V) (x : V) : V :=
  (G.vertices.find? (seen G x G.vertices.length)).getD x

theorem root_reached (G : Graph V) (x : V) : Reach G (root G x) x := by
  unfold root
  cases eq : G.vertices.find? (seen G x G.vertices.length) with
  | none => exact Reach.refl _ _
  | some v => exact (final_seen.mp (List.find?_some eq)).symm

theorem same_root (h : Reach G x y) : root G x = root G y := by
  have eq : seen G x G.vertices.length = seen G y G.vertices.length := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [final_seen, final_seen]
    exact ⟨h.symm.trans, h.trans⟩
  unfold root
  rw [eq]
  cases found : G.vertices.find? (seen G y G.vertices.length) with
  | some v => rfl
  | none =>
    exact False.elim (List.find?_eq_none.mp found y (G.complete y)
      (final_seen.mpr (Reach.refl _ _)))

def componentColor (G : Graph V) (x : V) : Bool := blue G (root G x) x

theorem color_of_no_odd (none : ¬ OddCycle G) : Proper G (componentColor G) := by
  intro x y e same
  have eq := same_root (show Reach G x y from ⟨[x], .step .start e⟩)
  unfold componentColor at same
  rw [← eq] at same
  obtain ⟨i, a⟩ := reach_iff_layer.mp (root_reached G x)
  obtain ⟨j, b⟩ := reach_iff_layer.mp (root_reached G y)
  rw [← eq] at b
  have near := adjacent_layers a b e
  have parity : i % 2 = 1 ↔ j % 2 = 1 := by rw [← blue_iff a, ← blue_iff b, same]
  have sameLayer : i = j := by omega
  subst j
  exact none (cycle_of_same_layer ⟨i, x, y, a, b, e⟩)

theorem bipartite_iff : Bipartite G ↔ ¬ OddCycle G :=
  ⟨no_odd_cycle, fun h => ⟨componentColor G, color_of_no_odd h⟩⟩

def testBipartite (G : Graph V) : Bool :=
  G.vertices.all fun x => (G.nb x).all fun y => decide (componentColor G x ≠ componentColor G y)

theorem testBipartite_correct : testBipartite G = true ↔ Bipartite G := by
  simp only [testBipartite, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨_, fun x => h x (G.complete x)⟩,
    fun b x _ => color_of_no_odd (no_odd_cycle b) x⟩

end Kleinberg.Breadth



namespace Kleinberg.Breadth

variable {V : Type} [DecidableEq V] {G : Graph V} {s t : V} {j : Nat}

/-! ### Exercise 9. Extract the separator from BFS layer lists -/

/-- Inspect at most the first two cells of each layer, stopping at a
singleton. The result carries the count of layer inspections. -/
def scanLayers (layers : Nat → List V) : List Nat → Option V × Nat
  | [] => (none, 0)
  | i :: is =>
    match layers i with
    | [v] => (some v, 1)
    | _ =>
      let tail := scanLayers layers is
      (tail.1, tail.2 + 1)

omit [DecidableEq V] in
theorem scan_spec (layers : Nat → List V) (is : List Nat) :
    (scanLayers layers is).2 ≤ is.length ∧
    match (scanLayers layers is).1 with
    | none => ∀ i ∈ is, ∀ v, layers i ≠ [v]
    | some v => ∃ i ∈ is, layers i = [v] := by
  induction is with
  | nil => simp [scanLayers]
  | cons i is ih =>
    rw [scanLayers]
    split
    · rename_i v h
      exact ⟨by simp, i, by simp, h⟩
    · rename_i ne
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      have spec := ih.2
      cases h : (scanLayers layers is).1 <;> rw [h] at spec
      · intro k hk v
        rcases List.mem_cons.mp hk with rfl | m
        · exact ne v
        · exact spec k m v
      · obtain ⟨k, hk, hv⟩ := spec
        exact ⟨k, List.mem_cons_of_mem _ hk, hv⟩

private theorem singleton_list {i : Nat} {v : V} :
    SingleLayer G s i v ↔ layerList G s i = [v] := by
  constructor
  · intro h
    have nd : (layerList G s i).Nodup := G.unique.sublist List.filter_sublist
    have mem := mem_layerList.mpr h.1
    have only : ∀ a ∈ layerList G s i, a = v := fun a ha => h.2 a (mem_layerList.mp ha)
    cases e : layerList G s i with
    | nil => rw [e] at mem; contradiction
    | cons a xs =>
      rw [e] at only nd
      have ha := only a (by simp)
      subst a
      cases xs with
      | nil => rfl
      | cons b ys =>
        have hb := only b (by simp)
        exact absurd (by simp [hb] : v ∈ b :: ys) (List.nodup_cons.mp nd).1
  · intro e
    exact ⟨mem_layerList.mp (by simp [e]), fun u hu => by
      simpa [e] using mem_layerList.mpr hu⟩

/-- Given BFS layers and d(s,t), at most n extra inspections yield a
vertex other than the endpoints on every s-t path. -/
theorem find_separator (dist : Distance G s t j) (far : G.vertices.length < 2 * j) :
    let result := scanLayers (layerList G s) (List.range' 1 (j-1))
    result.2 ≤ G.vertices.length ∧
      ∃ v, result.1 = some v ∧ v ≠ s ∧ v ≠ t ∧ ∀ xs, Walk G s xs t → v ∈ xs := by
  have layer := layer_iff.mpr dist
  have bound := depth_bound layer
  have spec := scan_spec (layerList G s) (List.range' 1 (j-1))
  refine ⟨Nat.le_trans spec.1 (by simp; omega), ?_⟩
  have cert := spec.2
  cases h : (scanLayers (layerList G s) (List.range' 1 (j-1))).1 <;> rw [h] at cert
  · obtain ⟨i, v, pos, lt, single⟩ := singleton_layer dist far
    exact (cert i (List.mem_range'_1.mpr ⟨pos, by omega⟩) v (singleton_list.mp single)).elim
  · rename_i v
    obtain ⟨i, hi, eq⟩ := cert
    have single := singleton_list.mpr eq
    obtain ⟨pos, lt⟩ := List.mem_range'_1.mp hi
    have nt : v ≠ t := by
      intro e
      subst v
      have := layer_unique single.1 layer
      omega
    refine ⟨v, rfl, ?_, nt, ?_⟩
    · intro e
      subst v
      have := layer_unique single.1 (layer_zero G s)
      omega
    · intro xs path
      apply Classical.byContradiction
      intro miss
      obtain ⟨k, low, hk⟩ := below_separator single pos path (by simp [nt, miss])
      have := layer_unique hk layer
      omega

end Kleinberg.Breadth

