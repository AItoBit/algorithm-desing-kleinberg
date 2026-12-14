import Mathlib.Tactic

/-!
## §4.6. Weighted Union-Find

The array and pointer representations below run in lockstep. Each is an
extensional RAM representation. The member list of a block is specified
by its finite set and its cached length by the cardinality. Indexing and
updating one cell, looking up that length and splicing two lists are constant
cost. The array updates just the losing list. The pointer implementation
writes one parent and updates the root size. Counts and touched sets are
proof instrumentation.
-/

namespace Kleinberg.Greedy.UnionFind

variable {n : ℕ}

structure State (n : ℕ) where
  label : Fin n → Fin n
  parent : Fin n → Fin n
  moves : Fin n → ℕ
  touched : Finset (Fin n)
  writes : ℕ

def make (n : ℕ) : State n := ⟨id, id, fun _ => 0, ∅, 0⟩

def block (s : State n) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => s.label x = r

@[simp] theorem mem_block {s : State n} {r x : Fin n} :
    x ∈ block s r ↔ s.label x = r := by simp [block]

/-- Link the smaller root a to the larger root b. -/
def link (s : State n) (a b : Fin n) : State n where
  label x := if s.label x = a then b else s.label x
  parent x := if x = a then b else s.parent x
  moves x := s.moves x + if s.label x = a then 1 else 0
  touched := insert a (insert b s.touched)
  writes := s.writes + (block s a).card

/-- Precisely the two named blocks coalesce. -/
theorem link_spec (s : State n) (a b x y : Fin n) :
    (link s a b).label x = (link s a b).label y ↔
      s.label x = s.label y ∨
      (s.label x = a ∧ s.label y = b) ∨ (s.label x = b ∧ s.label y = a) := by
  simp only [link]
  grind

/-- Parent chain with exactly d nontrivial pointer hops. -/
inductive Chain (p : Fin n → Fin n) : Fin n → Fin n → ℕ → Prop where
  | root {x} : p x = x → Chain p x x 0
  | step {x r d} : p x ≠ x → Chain p (p x) r d → Chain p x r (d+1)

variable {s : State n} {a b x r : Fin n} {d k : ℕ}

theorem Chain.fixed {p : Fin n → Fin n} (c : Chain p x r d) : p r = r := by
  induction c with
  | root h => exact h
  | step _ _ ih => exact ih

theorem Chain.linked (c : Chain s.parent x r d) (ha : s.parent a = a)
    (hb : s.parent b = b) (ne : a ≠ b) :
    Chain (link s a b).parent x (if r = a then b else r)
      (d + if r = a then 1 else 0) := by
  induction c with
  | @root u h =>
    by_cases eq : u = a
    · subst u
      simp only [if_true, Nat.zero_add]
      apply Chain.step (by simp [link, ne.symm])
      rw [show (link s a b).parent a = b by simp [link]]
      exact .root (by simp [link, ne.symm, hb])
    · simp only [if_neg eq, Nat.zero_add]
      exact .root (by simp [link, eq, h])
  | @step u v m h _ ih =>
    have diff : u ≠ a := by rintro rfl; contradiction
    rw [Nat.add_right_comm m 1]
    apply Chain.step (by simp [link, diff, h])
    simpa only [link, if_neg diff] using ih

/-- The extra constant covers one final test at a root. -/
def chase (p : Fin n → Fin n) : ℕ → Fin n → Fin n × ℕ
  | 0, x => (x, 0)
  | fuel+1, x =>
    if p x = x then (x, 1)
    else
      let tail := chase p fuel (p x)
      (tail.1, tail.2 + 1)

theorem Chain.chase_spec {p : Fin n → Fin n} (c : Chain p x r d)
    (fuel : ℕ) (h : d < fuel) : chase p fuel x = (r,d+1) := by
  induction c generalizing fuel with
  | root hroot => cases fuel <;> simp_all [chase]
  | step ne _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simp [chase, ne, ih f (by omega)]

/-- Certificates for runs from singleton components after k union requests. -/
structure Valid (s : State n) (k : ℕ) : Prop where
  root : ∀ x, s.label (s.label x) = s.label x
  path : ∀ x, Chain s.parent x (s.label x) (s.moves x)
  double : ∀ x, 2 ^ s.moves x ≤ (block s (s.label x)).card
  untouched : ∀ x, x ∉ s.touched → s.label x = x ∧ s.moves x = 0
  touchedRoot : ∀ x ∈ s.touched, s.label x ∈ s.touched
  few : s.touched.card ≤ 2*k
  charge : s.writes = ∑ x, s.moves x

theorem initial : Valid (make n) 0 := by
  refine ⟨fun _ => rfl, fun _ => .root rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Finset.card_pos.mpr ⟨x, mem_block.mpr rfl⟩
  all_goals simp [make]

private theorem merged_size (s : State n) (ne : a ≠ b) :
    (block (link s a b) b).card = (block s a).card + (block s b).card := by
  have eq : block (link s a b) b = block s a ∪ block s b := by
    ext x
    simp only [mem_block, link, Finset.mem_union]
    grind
  rw [eq, Finset.card_union_of_disjoint]
  simp only [Finset.disjoint_left, mem_block]
  exact fun _ ha hb => ne (ha.symm.trans hb)

theorem Valid.merge (v : Valid s k) (ha : s.label a = a) (hb : s.label b = b)
    (ne : a ≠ b) (small : (block s a).card ≤ (block s b).card) :
    Valid (link s a b) (k+1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [link]
    have := v.root x
    grind
  · intro x
    exact (v.path x).linked (ha ▸ (v.path a).fixed) (hb ▸ (v.path b).fixed) ne
  · intro x
    have old := v.double x
    by_cases relabel : s.label x = a
    · rw [relabel] at old
      change 2 ^ (s.moves x + if s.label x = a then 1 else 0) ≤
        (block _ (if s.label x = a then b else s.label x)).card
      rw [if_pos relabel, if_pos relabel, merged_size s ne, pow_succ]
      omega
    · have sub : block s (s.label x) ⊆ block (link s a b) ((link s a b).label x) := by
        intro y hy
        exact mem_block.mpr ((link_spec s a b y x).mpr (.inl (mem_block.mp hy)))
      simpa only [link, if_neg relabel, Nat.add_zero] using old.trans (Finset.card_le_card sub)
  · intro x hx
    simp only [link, Finset.mem_insert, not_or] at hx
    obtain ⟨e,z⟩ := v.untouched x hx.2.2
    simp [link, e, z, hx.1]
  · intro x hx
    simp only [link, Finset.mem_insert] at hx ⊢
    have h := v.touchedRoot x
    grind
  · have := v.few
    have h := Finset.card_insert_le a (insert b s.touched)
    have h' := Finset.card_insert_le b s.touched
    change (insert a (insert b s.touched)).card ≤ _
    omega
  · simp only [link, Finset.sum_add_distrib, Finset.sum_boole, v.charge, block, Nat.cast_id]


/-- (4.23) Each array Find is a single lookup. The charge is independent
of the initial population. Only the at most 2k touched entries contribute. -/
theorem Valid.array_writes (v : Valid s k) : s.writes ≤ 2*k * (2*k).log2 := by
  have bound (u : Fin n) (hu : u ∈ s.touched) : s.moves u ≤ (2*k).log2 := by
    have sub : block s (s.label u) ⊆ s.touched := by
      intro y hy
      by_contra outside
      have eq := (v.untouched y outside).1
      have label := mem_block.mp hy
      exact outside ((eq.symm.trans label).symm ▸ v.touchedRoot u hu)
    have h := (v.double u).trans ((Finset.card_le_card sub).trans v.few)
    have pos := (pow_pos (by decide : 0 < (2 : ℕ)) (s.moves u)).trans_le h
    exact (Nat.le_log2 pos.ne').mpr h
  rw [v.charge, ← Finset.sum_subset (Finset.subset_univ s.touched)
    (fun x _ hx => (v.untouched x hx).2)]
  have sum := Finset.sum_le_card_nsmul s.touched s.moves (2*k).log2 bound
  simpa only [smul_eq_mul] using sum.trans (Nat.mul_le_mul_right _ v.few)

/-- Including one unit of fixed overhead per request. -/
theorem Valid.amortized (v : Valid s k) (hk : 2 ≤ k) :
    k + s.writes ≤ 5 * k * k.log2 := by
  have h := v.array_writes
  have eq : (2*k).log2 = k.log2 + 1 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, mul_comm 2,
      Nat.log_mul_base (by decide) (by omega)]
  have pos : 1 ≤ k.log2 := (Nat.le_log2 (by omega)).mpr hk
  have := Nat.mul_le_mul_left k pos
  rw [eq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at h
  rw [Nat.mul_assoc]
  omega

def find (s : State n) (u : Fin n) := chase s.parent (n.log2+1) u

/-- (4.24) The number of traversed pointers equals the number of relabelings,
and the array and pointer implementations answer every query identically. -/
theorem Valid.pointer_find (v : Valid s k) (u : Fin n) :
    (find s u).1 = s.label u ∧ (find s u).2 = s.moves u + 1 ∧
    (find s u).2 ≤ n.log2+1 := by
  have le : s.moves u ≤ n.log2 := by
    apply (Nat.le_log2 (by have := u.isLt; omega)).mpr
    exact (v.double u).trans (by simpa using (block s (s.label u)).card_le_univ)
  rw [find, (v.path u).chase_spec _ (by omega)]
  exact ⟨rfl,rfl,Nat.succ_le_succ le⟩

/-- Link by the cached sizes of the two representatives. -/
def joinRoots (s : State n) (a b : Fin n) : State n :=
  if a = b then s
  else if (block s a).card ≤ (block s b).card then link s a b
  else link s b a

theorem Valid.join (v : Valid s k) (ha : s.label a = a) (hb : s.label b = b) :
    Valid (joinRoots s a b) (k+1) := by
  unfold joinRoots
  split
  · exact { v with few := v.few.trans (by omega) }
  · rename_i ne
    split
    · exact v.merge ha hb ne ‹_›
    · exact v.merge hb ha (Ne.symm ne) (le_of_not_ge ‹_›)

/-- One edge in Kruskal's sorted stream. A successful union changes one
parent cell and the winning size. We charge a fixed unit for the compare
and possible root link in addition to the two pointer searches. -/
abbrev Edge (n : ℕ) := Fin n × Fin n

def process (s : State n) : List (Edge n) → State n × ℕ
  | [] => (s,0)
  | (x,y) :: edges =>
    let a := find s x
    let b := find s y
    let rest := process (joinRoots s a.1 b.1) edges
    (rest.1, a.2 + b.2 + 1 + rest.2)

theorem process_bound (edges : List (Edge n)) (v : Valid s k) :
    Valid (process s edges).1 (k + edges.length) ∧
    (process s edges).2 ≤ edges.length * (2*(n.log2+1)+1) := by
  induction edges generalizing s k with
  | nil => exact ⟨v, by simp [process]⟩
  | cons edge edges ih =>
    obtain ⟨x,y⟩ := edge
    have hx := v.pointer_find x
    have hy := v.pointer_find y
    have next : Valid (joinRoots s (find s x).1 (find s y).1) (k+1) := by
      rw [hx.1, hy.1]
      exact v.join (v.root x) (v.root y)
    obtain ⟨valid,cost⟩ := ih next
    simp only [process, List.length_cons]
    refine ⟨by rwa [show k + (edges.length+1) = k+1+edges.length by omega], ?_⟩
    rw [Nat.succ_mul]
    omega

/-- One initialization round per vertex, the Chapter 2 mergesort comparison
budget, and the actual cost of the sorted edge scan. -/
def kruskalCost (edges : List (Edge n)) : ℕ :=
  n + edges.length * (edges.length.log2 + 1) + (process (make n) edges).2

/-- (4.25) For a connected simple graph on at least two vertices we use
n−1 ≤ m ≤ n². The scan bound above also applies to disconnected graphs. -/
theorem kruskal_time (edges : List (Edge n)) (hn : 2 ≤ n)
    (connectedSize : n-1 ≤ edges.length) (simpleSize : edges.length ≤ n^2) :
    kruskalCost edges ≤ 11 * edges.length * n.log2 := by
  let m := edges.length
  have hm : 0 < m := by unfold m; omega
  have pos : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have sortLog : m.log2 < (n.log2+1)*2 := by
    apply (Nat.log2_lt hm.ne').mpr
    rw [pow_mul]
    exact lt_of_le_of_lt simpleSize (Nat.pow_lt_pow_left Nat.lt_log2_self (by decide))
  have scan := (process_bound edges initial).2
  have small : m ≤ m * n.log2 := Nat.le_mul_of_pos_right _ pos
  have sort := Nat.mul_le_mul_left m (show m.log2+1 ≤ 2*(n.log2+1) by omega)
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm m 2,
    Nat.mul_left_comm edges.length 2] at scan sort
  unfold kruskalCost
  rw [Nat.mul_assoc]
  rw [Nat.mul_add edges.length edges.length.log2 1, Nat.mul_one]
  unfold m at small sort
  omega

end Kleinberg.Greedy.UnionFind

