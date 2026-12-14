import Chapter01

/-! ### §2.3. Linked lists and Figure 2.1

The pointer `none` denotes the boundary. Its next field is First and its
previous field is Last. Live cells are addressed by `some i`. The two
links inside a detached cell may be reused when reinserting it.
-/

namespace Kleinberg.Linked

variable {ι : Type} [DecidableEq ι]

structure Links (ι : Type) where
  next : Option ι → Option ι
  prev : Option ι → Option ι

def write (a : Option ι → Option ι) (i x : Option ι) :=
  fun k => if k = i then x else a k

def Adjacent (s : Links ι) (a b : Option ι) :=
  s.next a = b ∧ s.prev b = a

def remove (s : Links ι) (x : ι) : Links ι :=
  let a := s.prev (some x)
  let b := s.next (some x)
  ⟨write s.next a b, write s.prev b a⟩

def insert (s : Links ι) (a b : Option ι) (x : ι) : Links ι :=
  ⟨write (write s.next a (some x)) (some x) b,
   write (write s.prev b (some x)) (some x) a⟩

theorem splice (s : Links ι) (a b : Option ι) (x : ι)
    (hx : Adjacent s a (some x)) (hy : Adjacent s (some x) b) :
    Adjacent (remove s x) a b ∧
    (∀ i, i ≠ a → (remove s x).next i = s.next i) ∧
    (∀ i, i ≠ b → (remove s x).prev i = s.prev i) := by
  simp [Adjacent, remove, write, hx.2, hy.1]
  grind

/-- Deletion followed by reinsertion recovers both pointer tables,
including First and Last when the removed node was an endpoint. -/
theorem restore (s : Links ι) (a b : Option ι) (x : ι)
    (hx : Adjacent s a (some x)) (hy : Adjacent s (some x) b) :
    insert (remove s x) a b x = s := by
  obtain ⟨next, prev⟩ := s
  simp only [Adjacent] at hx hy
  simp only [insert, remove, Links.mk.injEq]
  constructor <;> funext i <;> simp only [write] <;> grind

/-- An exact next-pointer traversal with its number of successful hops. -/
def follow (s : Links ι) : Nat → Option ι → Option ι × Nat
  | 0, pos => (pos, 0)
  | fuel + 1, pos =>
    match s.next pos with
    | none => (none, 0)
    | some x =>
      let rest := follow s fuel (some x)
      (rest.1, rest.2 + 1)

inductive Segment (s : Links ι) : Option ι → List ι → Prop
  | stop {a} : Adjacent s a none → Segment s a []
  | cons {a x xs} : Adjacent s a (some x) → Segment s (some x) xs → Segment s a (x :: xs)

omit [DecidableEq ι] in
theorem index_cost {s : Links ι} {a : Option ι} {xs : List ι}
    (chain : Segment s a xs) (i : Nat) (hi : i < xs.length) :
    follow s (i + 1) a = (xs[i]?, i + 1) := by
  induction chain generalizing i with
  | stop => simp at hi
  | @cons a x xs adj _ ih =>
    cases i with
    | zero => simp [follow, adj.1]
    | succ i =>
      have recStep := ih i (by simpa using hi)
      rw [follow, adj.1]
      simp only [recStep, List.getElem?_cons_succ]

end Kleinberg.Linked


/-! ## §2.3. Constant-cost proposals and the quadratic bound (2.10)

This is the word RAM model. Array access and single-cell writes, integer
increments, comparisons and list head operations each have unit cost.
Arrays are interpreted extensionally by their lookup functions. A write
models a store, not a chain of delayed lookups in the RAM accounting.
The history is an auxiliary certificate, never scanned by the scheduler.
-/

namespace Kleinberg.MatchingCost

variable {n : Nat}

/-- A preference row in order of decreasing preference, with its mathematical inverse. -/
structure Row (n : Nat) where
  atIndex : Fin n → Fin n
  rank : Fin n → Fin n
  index_rank : ∀ x, atIndex (rank x) = x
  rank_index : ∀ k, rank (atIndex k) = k

structure Input (n : Nat) where
  proposer : Fin n → Row n
  receiver : Fin n → Row n

def Input.profile (d : Input n) : Profile n n where
  left i j := ((d.proposer i).rank j).val
  right j i := ((d.receiver j).rank i).val
  ok _ _ := true
  strictLeft i j k h := by
    simpa only [Row.index_rank] using congrArg (d.proposer i).atIndex (Fin.ext h)
  strictRight j i k h := by
    simpa only [Row.index_rank] using congrArg (d.receiver j).atIndex (Fin.ext h)

theorem Input.complete (d : Input n) : Complete d.profile := fun _ _ => rfl

def write {α : Type} (a : Fin n → α) (i : Fin n) (x : α) : Fin n → α :=
  fun k => if k = i then x else a k

private theorem all_indices (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩

/-- Preprocess a preference row by scattering indices into a fresh array. -/
def scatter (r : Row n) : List (Fin n) → Fin n → Nat
  | [] => fun _ => 0
  | k :: ks => write (scatter r ks) (r.atIndex k) k.val

theorem scatter_spec (r : Row n) (i : Fin n) (ks : List (Fin n)) (h : r.rank i ∈ ks) :
    scatter r ks i = (r.rank i).val := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    rw [scatter, write]
    split
    · rename_i e; rw [e, r.rank_index]
    · rename_i ne
      apply ih
      rcases List.mem_cons.mp h with eq | hit
      · exact (ne (by rw [← eq, r.index_rank])).elim
      · exact hit

abbrev Ranks (n : Nat) := Fin n → Fin n → Nat

def ranking (d : Input n) : Ranks n :=
  fun j => scatter (d.receiver j) (List.finRange n)

theorem ranking_spec (d : Input n) : ranking d = d.profile.right := by
  funext j i
  exact scatter_spec _ _ _ (all_indices _)

/-- The four fields used by the loop are the free stack, Next, Current and
a constant-size cost accumulator. The reverse log supports refinement. -/
structure State (n : Nat) where
  free : List (Fin n)
  next : Fin n → Nat
  current : Fin n → Option (Fin n)
  cost : Nat
  log : History n n

def start (n : Nat) : State n where
  free := List.finRange n
  next := fun _ => 0
  current := fun _ => none
  cost := 0
  log := []

def duel (rank : Ranks n) (i j : Fin n) : Option (Fin n) → Fin n × Option (Fin n)
  | none => (i, none)
  | some k => if rank j i < rank j k then (i, some k) else (k, some i)

/-- The base charge covers the free-list test and pop, two array reads
(Next and the preferred partner), one increment, one Next write, the Current
read and write, the null test and bounds check. A contest additionally uses
two rank lookups, one comparison and a push. -/
def charge {α : Type} : Option α → Nat
  | none => 10
  | some _ => 14

def offer (rank : Ranks n) (s : State n) (i j : Fin n) (tail : List (Fin n)) : State n :=
  let old := s.current j
  let result := duel rank i j old
  { free := result.2.toList ++ tail
    next := write s.next i (s.next i + 1)
    current := write s.current j (some result.1)
    cost := s.cost + charge old
    log := (i,j) :: s.log }

variable (d : Input n)

structure Valid (s : State n) : Prop where
  run : Run d.profile s.log
  free : ∀ a, a ∈ s.free ↔ Free d.profile s.log a
  nodup : s.free.Nodup
  sent : ∀ a b, (a,b) ∈ s.log ↔ d.profile.left a b < s.next a
  current : ∀ a b, s.current b = some a ↔ Held d.profile s.log a b
  cost : s.cost ≤ 14 * s.log.length

theorem valid_start : Valid d (start n) := by
  refine ⟨.start, ?_, ?_, ?_, ?_, Nat.le_refl _⟩
  · intro a
    simp [start, all_indices, Free, Held]
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [start, List.getElem_finRange]
    exact fun eq => Nat.ne_of_lt hij (congrArg Fin.val eq)
  · simp [start]
  · simp [start, Held]

variable {d} {s : State n} {i j : Fin n} {tail : List (Fin n)}

theorem Valid.room (v : Valid d s) (head : s.free = i :: tail) : s.next i < n := by
  have fr := (v.free i).mp (by simp [head])
  obtain ⟨b, _, hab⟩ := v.run.has_untried d.complete (Nat.le_refl _) fr
  have missed := Nat.le_of_not_gt (fun h => hab ((v.sent i b).mpr h))
  exact Nat.lt_of_le_of_lt missed ((d.proposer i).rank b).isLt

theorem Valid.ready (v : Valid d s) (head : s.free = i :: tail) (hn : s.next i < n) :
    Ready d.profile s.log i ((d.proposer i).atIndex ⟨s.next i, hn⟩) := by
  have rank : d.profile.left i ((d.proposer i).atIndex ⟨s.next i, hn⟩) = s.next i := by
    simp [Input.profile, Row.rank_index]
  refine ⟨(v.free i).mp (by simp [head]), ⟨rfl, ?_⟩, ?_⟩
  · rw [v.sent, rank]; exact Nat.lt_irrefl _
  · intro k hu
    rw [rank]
    exact Nat.le_of_not_gt (fun h => hu.2 ((v.sent i k).mpr h))

private theorem away (d : Input n) (s : State n) (i j a b : Fin n) (other : b ≠ j) :
    Held d.profile ((i,j)::s.log) a b ↔ Held d.profile s.log a b := by
  simp [Held, other]


private theorem winner (v : Valid d s) (i j : Fin n) :
    Held d.profile ((i,j)::s.log) (duel (ranking d) i j (s.current j)).1 j := by
  rw [ranking_spec]
  cases old : s.current j with
  | none =>
    refine ⟨List.mem_cons_self, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with eq | proposed
    · cases eq; exact Nat.le_refl _
    · obtain ⟨l, hl⟩ := held_of_proposal d.profile proposed
      have := (v.current l j).mpr hl
      rw [old] at this
      contradiction
  | some k =>
    have prev := (v.current k j).mp old
    rw [duel]
    split
    · rename_i better
      refine ⟨List.mem_cons_self, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | sent
      · cases eq; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt better) (prev.2 _ sent)
    · rename_i worse
      refine ⟨List.mem_cons_of_mem _ prev.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | sent
      · cases eq; exact Nat.le_of_not_gt worse
      · exact prev.2 _ sent

private theorem loser_iff (v : Valid d s) (e : Ready d.profile s.log i j) (a : Fin n) :
    let result := duel (ranking d) i j (s.current j)
    a ∈ result.2.toList ↔ (a = i ∨ Held d.profile s.log a j) ∧ a ≠ result.1 := by
  rw [← v.current]
  cases old : s.current j with
  | none => simp [duel]
  | some k =>
    have ne : i ≠ k := fun he => e.1 j ((v.current i j).mp (he.symm ▸ old))
    simp only [duel]
    split <;> simp <;> grind

private theorem free_update (v : Valid d s) (head : s.free = i :: tail)
    (e : Ready d.profile s.log i j) (a : Fin n) :
    a ∈ (offer (ranking d) s i j tail).free ↔ Free d.profile ((i,j)::s.log) a := by
  let w := (duel (ranking d) i j (s.current j)).1
  have hw : Held d.profile ((i,j)::s.log) w j := winner v i j
  have side : a ∈ tail → a ≠ i ∧ Free d.profile s.log a := by
    intro ha
    have nd := v.nodup
    rw [head, List.nodup_cons] at nd
    exact ⟨fun eq => nd.1 (eq ▸ ha), (v.free a).mp (by simp [head, ha])⟩
  have noWin : a ∈ tail → a ≠ w := by
    intro ha eq
    have h : Held d.profile ((i,j)::s.log) a j := eq.symm ▸ hw
    rcases List.mem_cons.mp h.1 with h' | h'
    · cases h'; exact (side ha).1 rfl
    · exact (side ha).2 j ⟨h', fun k hk => h.2 k (List.mem_cons_of_mem _ hk)⟩
  rw [offer]
  simp only [List.mem_append, loser_iff v e a]
  constructor
  · intro hm b hb
    by_cases atJ : b = j
    · subst b
      have eq := (v.run.offer e).matching.2 _ _ _ hb hw
      rcases hm with h | h
      · exact h.2 eq
      · exact noWin h eq
    · have old := (away _ _ _ _ _ _ atJ).mp hb
      rcases hm with ⟨rfl | h, _⟩ | h
      · exact e.1 b old
      · exact atJ (v.run.matching.1 a _ _ old h)
      · exact (side h).2 b old
  · intro fr
    have neq : a ≠ w := fun eq => fr j (eq.symm ▸ hw)
    by_cases h : Free d.profile s.log a
    · have mem := (v.free _).mpr h
      rw [head, List.mem_cons] at mem
      exact mem.imp_left fun eq => ⟨Or.inl eq, neq⟩
    · obtain ⟨b,hb⟩ := Classical.byContradiction
        (fun no : ¬ ∃ b, Held d.profile s.log a b => h (fun k hk => no ⟨k,hk⟩))
      by_cases eq : b = j
      · subst b; exact .inl ⟨.inr hb, neq⟩
      · exact (fr b ((away _ _ _ _ _ _ eq).mpr hb)).elim


theorem Valid.advance (v : Valid d s) (head : s.free = i :: tail)
    (e : Ready d.profile s.log i j) (rank : d.profile.left i j = s.next i) :
    Valid d (offer (ranking d) s i j tail) := by
  refine ⟨v.run.offer e, free_update v head e, ?_, ?_, ?_, ?_⟩
  · have nd := v.nodup
    rw [head, List.nodup_cons] at nd
    let loss := (duel (ranking d) i j (s.current j)).2
    change (loss.toList ++ tail).Nodup
    cases he : loss with
    | none => exact nd.2
    | some k =>
      apply List.nodup_cons.mpr
      refine ⟨?_,nd.2⟩
      intro hk
      have hl : k ∈ loss.toList := by simp [he]
      rcases ((loser_iff v e k).mp hl).1 with eq | hold
      · exact nd.1 (eq ▸ hk)
      · exact (v.free k).mp (by rw [head]; exact List.mem_cons_of_mem _ hk) j hold
  · intro a b
    simp only [offer, List.mem_cons, Prod.mk.injEq, v.sent, write]
    by_cases ha : a = i
    · subst a
      have hiff : b = j ↔ d.profile.left i b = s.next i :=
        ⟨fun eq => eq.symm ▸ rank, fun eq => d.profile.strictLeft _ _ _ (eq.trans rank.symm)⟩
      simp only [hiff, if_true, true_and]
      omega
    · simp [ha]
  · intro a b
    simp only [offer, write]
    by_cases atJ : b = j
    · subst b
      simp only [if_true, Option.some.injEq]
      have h := winner v i j
      exact ⟨fun eq => eq ▸ h, fun ha => (v.run.offer e).matching.2 j _ _ h ha⟩
    · rw [if_neg atJ, v.current, away d s i j a b atJ]
  · simp only [offer, List.length_cons, Nat.mul_succ]
    have h : charge (s.current j) ≤ 14 := by cases s.current j <;> simp [charge]
    exact Nat.add_le_add v.cost h

/-- Each iteration removes a free head. The loser of a contest goes back
on the stack and exactly one Next entry advances, even on rejection. -/
def execute (d : Input n) (rank : Ranks n) : Nat → State n → State n
  | 0, s => s
  | fuel + 1, s =>
    match s.free with
    | [] => s
    | i :: tail =>
      if hn : s.next i < n then
        let j := (d.proposer i).atIndex ⟨s.next i, hn⟩
        execute d rank fuel (offer rank s i j tail)
      else s

private theorem finished (v : Valid d s) (empty : s.free = []) : Terminal d.profile s.log := by
  intro i j e
  have h := (v.free i).mpr e.1
  simp [empty] at h

theorem execute_spec (v : Valid d s) (fuel : Nat) (enough : n*n ≤ s.log.length + fuel) :
    let out := execute d (ranking d) fuel s
    Valid d out ∧ Terminal d.profile out.log := by
  induction fuel generalizing s with
  | zero =>
    rw [execute]
    refine ⟨v, fun i j e => ?_⟩
    have h := (v.run.offer e).bound
    simp only [List.length_cons] at h
    omega
  | succ fuel ih =>
    rw [execute]
    cases head : s.free with
    | nil => exact ⟨v, finished v head⟩
    | cons i tail =>
      have hn := v.room head
      have e := v.ready head hn
      simp only [dif_pos hn]
      apply ih (v.advance head e (by simp [Input.profile, Row.rank_index]))
      simp only [offer, List.length_cons]
      omega

def solve (d : Input n) := execute d (ranking d) (n*n) (start n)

theorem solve_spec (d : Input n) :
    Valid d (solve d) ∧ Terminal d.profile (solve d).log :=
  execute_spec (valid_start d) _ (by simp [start])

/-- The returned Current array realizes the same matching as the
Chapter 1 scheduler, although the two may select free proposers differently. -/
theorem agrees_with_reference (d : Input n) (a b : Fin n) :
    (solve d).current b = some a ↔ gs d.profile a b := by
  obtain ⟨v, done⟩ := solve_spec d
  rw [v.current, order_independent d.complete v.run done (gs_correct d.profile).1
      (gs_correct d.profile).2]
  rfl

/-- Each of the n² ranking entries takes one preference read and one
indexed write. Each participant index needs one stack push and two
initializations. Include one final loop test. -/
def totalCost (d : Input n) : Nat := 2 * n^2 + 3*n + (solve d).cost + 1

/-- (2.10) A uniform quadratic bound under the stated RAM charges.
The unabsorbed inequality also handles the empty instance. -/
theorem quadratic_cost (d : Input n) :
    totalCost d ≤ 16*n^2 + 3*n + 1 ∧ (0 < n → totalCost d ≤ 20*n^2) := by
  have v := (solve_spec d).1
  have h := Nat.le_trans v.cost (Nat.mul_le_mul_left 14 v.run.bound)
  unfold totalCost
  rw [Nat.pow_two]
  refine ⟨by omega, fun pos => ?_⟩
  have := Nat.le_mul_of_pos_right n pos
  omega

end Kleinberg.MatchingCost


