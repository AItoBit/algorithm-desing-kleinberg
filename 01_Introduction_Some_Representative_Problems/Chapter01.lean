import Std

/-!
# Algorithm Design (Kleinberg & Tardos), Chapter 1

Sections 1.1 and 1.2, solved exercises and exercises 1–8.
Lean 4.24.0, using only the standard library.
-/

namespace Kleinberg

/-- A smaller score denotes a better partner. Scores need not be consecutive.
Forbidden entries may be filled with arbitrary distinct ranks. -/
structure Profile (p q : Nat) where
  left : Fin p → Fin q → Nat
  right : Fin q → Fin p → Nat
  ok : Fin p → Fin q → Bool
  strictLeft : ∀ i j k, left i j = left i k → j = k
  strictRight : ∀ j i k, right j i = right j k → i = k

abbrev Pairs (p q : Nat) := Fin p → Fin q → Prop

variable {p q n : Nat}

def IsMatching (R : Pairs p q) : Prop :=
  (∀ i j k, R i j → R i k → j = k) ∧ (∀ j i k, R i j → R k j → i = k)

def CoversLeft (R : Pairs p q) : Prop := ∀ i, ∃ j, R i j

def CoversRight (R : Pairs p q) : Prop := ∀ j, ∃ i, R i j

def Perfect (R : Pairs p q) : Prop := IsMatching R ∧ CoversLeft R ∧ CoversRight R

def Complete (P : Profile p q) : Prop := ∀ i j, P.ok i j = true

/-- Generalized stability. Each acceptable pair must be defended by a
current partner on at least one side. This includes unmatched participants. -/
structure Stable (P : Profile p q) (R : Pairs p q) : Prop where
  matching : IsMatching R
  legal : ∀ i j, R i j → P.ok i j = true
  defend : ∀ i j, P.ok i j = true →
    (∃ k, R i k ∧ P.left i k ≤ P.left i j) ∨ (∃ k, R k j ∧ P.right j k ≤ P.right j i)

end Kleinberg

namespace Kleinberg

variable {p q n : Nat}

/-! ## §1.1. Deferred acceptance

A state is a reverse chronological list of proposals. A receiver holds
exactly its highest-ranked proposal so far. Recomputing engagements makes
the reference algorithm easy to inspect. The quadratic bound here counts
proposals, rather than the cost of the scans used by this implementation.
-/

abbrev History (p q : Nat) := List (Fin p × Fin q)

def Held (P : Profile p q) (s : History p q) : Pairs p q :=
  fun i j => (i,j) ∈ s ∧ ∀ k, (k,j) ∈ s → P.right j i ≤ P.right j k

instance (P : Profile p q) (s : History p q) (i : Fin p) (j : Fin q) :
    Decidable (Held P s i j) := by unfold Held; infer_instance

def Free (P : Profile p q) (s : History p q) (i : Fin p) : Prop :=
  ∀ j, ¬ Held P s i j

def Untried (P : Profile p q) (s : History p q) (i : Fin p) (j : Fin q) : Prop :=
  P.ok i j = true ∧ (i,j) ∉ s

def Ready (P : Profile p q) (s : History p q) (i : Fin p) (j : Fin q) : Prop :=
  Free P s i ∧ Untried P s i j ∧ ∀ k, Untried P s i k → P.left i j ≤ P.left i k

instance (P : Profile p q) (s : History p q) (i : Fin p) (j : Fin q) :
    Decidable (Ready P s i j) := by unfold Ready Free Untried; infer_instance

inductive Run (P : Profile p q) : History p q → Prop where
  | start : Run P []
  | offer {s i j} : Run P s → Ready P s i j → Run P ((i,j) :: s)

def Terminal (P : Profile p q) (s : History p q) : Prop := ∀ i j, ¬ Ready P s i j

variable {P : Profile p q} {s t : History p q} {i : Fin p} {j : Fin q}

private theorem fin_mem (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by simp⟩

private theorem shortest {A : Type} (f : A → Nat) (xs : List A) {x : A} (h : x ∈ xs) :
    ∃ a ∈ xs, ∀ b ∈ xs, f a ≤ f b := by
  have hx : f x ∈ xs.map f := List.mem_map.mpr ⟨x, h, rfl⟩
  cases hm : (xs.map f).min? with
  | none => rw [List.min?_eq_none_iff.mp hm] at hx; contradiction
  | some v =>
    obtain ⟨hv, hmin⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact ⟨a, ha, fun b hb => hmin _ (List.mem_map.mpr ⟨b, hb, rfl⟩)⟩

theorem held_of_proposal (P : Profile p q) (h : (i,j) ∈ s) :
    ∃ k, Held P s k j := by
  let xs := (List.finRange p).filter fun a => decide ((a,j) ∈ s)
  have spec : ∀ a, a ∈ xs ↔ (a,j) ∈ s := by
    intro a
    simp [xs, fin_mem]
  obtain ⟨k, hk, hbest⟩ := shortest (P.right j) xs ((spec i).mpr h)
  exact ⟨k, (spec k).mp hk, fun a ha => hbest a ((spec a).mpr ha)⟩

/-- (1.1) A receiver with a proposal stays engaged. Any change is a strict improvement. -/
theorem receiver_improves (h : Held P s i j) (later : s ⊆ t) :
    ∃ k, Held P t k j ∧ (k = i ∨ P.right j k < P.right j i) := by
  obtain ⟨k, hk⟩ := held_of_proposal P (later h.1)
  refine ⟨k, hk, ?_⟩
  rcases Nat.eq_or_lt_of_le (hk.2 i (later h.1)) with he | hl
  · exact .inl (P.strictRight _ _ _ he)
  · exact .inr hl

theorem Run.legal (r : Run P s) (h : (i,j) ∈ s) : P.ok i j = true := by
  induction r with
  | start => contradiction
  | offer _ e ih =>
    rcases List.mem_cons.mp h with he | ht
    · cases he; exact e.2.1.1
    · exact ih ht

/-- The tried part of each preference list is an initial segment. -/
theorem Run.initialSegment (r : Run P s) (h : (i,j) ∈ s) {k : Fin q}
    (hu : Untried P s i k) : P.left i j < P.left i k := by
  induction r with
  | start => contradiction
  | @offer t a b _ e ih =>
    have prev : Untried P t i k := ⟨hu.1, fun ht => hu.2 (List.mem_cons_of_mem _ ht)⟩
    rcases List.mem_cons.mp h with he | ht
    · cases he
      apply Nat.lt_of_le_of_ne (e.2.2 _ prev)
      intro eq
      have := P.strictLeft _ _ _ eq
      subst k
      exact hu.2 (by simp)
    · exact ih ht prev

/-- (1.2) Every earlier proposal from the same person was strictly preferred. -/
theorem proposal_order (r : Run P s) (e : Ready P s i j) {k : Fin q} (h : (i,k) ∈ s) :
    P.left i k < P.left i j := r.initialSegment h e.2.1

theorem Run.matching (r : Run P s) : IsMatching (Held P s) := by
  refine ⟨?_, fun j i k hi hk =>
    P.strictRight j i k (Nat.le_antisymm (hi.2 k hk.1) (hk.2 i hi.1))⟩
  induction r with
  | start => intro i j k h; exact absurd h.1 (by simp)
  | @offer t a b _ e ih =>
    have old {x y} (h : Held P ((a,b)::t) x y) (m : (x,y) ∈ t) : Held P t x y :=
      ⟨m, fun k hk => h.2 k (List.mem_cons_of_mem _ hk)⟩
    intro x y z hy hz
    rcases List.mem_cons.mp hy.1 with h | h <;> rcases List.mem_cons.mp hz.1 with g | g
    · cases h; cases g; rfl
    · cases h; exact (e.1 _ (old hz g)).elim
    · cases g; exact (e.1 _ (old hy h)).elim
    · exact ih _ _ _ (old hy h) (old hz g)

private theorem list_bound {A : Type} [DecidableEq A] {xs ys : List A}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have ha := sub (List.mem_cons_self (a := a) (l := xs))
    have step : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => fresh (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem a hb))
    have bound := ih tail step
    rw [List.length_erase_of_mem ha] at bound
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

def offers (p q : Nat) : History p q :=
  (List.finRange p).flatMap fun a => (List.finRange q).map fun b => (a,b)

theorem mem_offers (i : Fin p) (j : Fin q) : (i,j) ∈ offers p q :=
  List.mem_flatMap.mpr ⟨i, fin_mem i, List.mem_map.mpr ⟨j, fin_mem j, rfl⟩⟩

theorem length_offers (p q : Nat) : (offers p q).length = p * q := by
  have aux (xs : List (Fin p)) :
      (xs.flatMap fun a => (List.finRange q).map fun b => (a,b)).length = xs.length * q := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  exact (aux _).trans (by rw [List.length_finRange])

/-- (1.3) Uniform over all choices of free proposers, even on incomplete lists. -/
theorem Run.bound (r : Run P s) : s.length ≤ p * q := by
  have nd : s.Nodup := by
    induction r with
    | start => exact .nil
    | offer _ e ih => exact List.nodup_cons.mpr ⟨e.2.1.2, ih⟩
  rw [← length_offers]
  exact list_bound nd (fun ⦃x⦄ _ => mem_offers x.1 x.2)


/-- If every receiver is paired and one proposer is not, then q < p. -/
private theorem room {R : Pairs p q} (hm : IsMatching R) (all : CoversRight R)
    (miss : ∀ j, ¬ R i j) : q < p := by
  let f := fun j => Classical.choose (all j)
  have hf : ∀ j, R (f j) j := fun j => Classical.choose_spec (all j)
  have inj : ∀ a b, f a = f b → a = b := by
    intro a b h
    exact hm.1 _ _ _ (hf a) (h.symm ▸ hf b : R (f a) b)
  let xs := (List.finRange q).map f
  have nd : (i :: xs).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact miss j (hj ▸ hf j)
    · apply List.pairwise_iff_getElem.mpr
      intro a b ha hb hab
      simp only [xs, List.getElem_map, List.getElem_finRange]
      intro h
      have := congrArg Fin.val (inj _ _ h)
      exact Nat.ne_of_lt hab this
  have bound := list_bound (ys := List.finRange p) nd (fun ⦃x⦄ _ => fin_mem x)
  simpa [xs] using bound

/-- (1.4) With at least as many receivers as proposers, a free proposer
cannot have exhausted a complete list. -/
theorem Run.has_untried (r : Run P s) (c : Complete P) (size : p ≤ q) (h : Free P s i) :
    ∃ j, Untried P s i j := by
  apply Classical.byContradiction
  intro none
  have all : CoversRight (Held P s) := by
    intro j
    apply held_of_proposal (i := i)
    exact Classical.byContradiction fun hj => none ⟨j, c i j, hj⟩
  exact Nat.not_lt_of_ge size (room r.matching all h)

theorem Terminal.exhausted (stop : Terminal P s) (fr : Free P s i)
    (ok : P.ok i j = true) : (i,j) ∈ s := by
  apply Classical.byContradiction
  intro missed
  let xs := (List.finRange q).filter fun a => decide (P.ok i a = true ∧ (i,a) ∉ s)
  have spec : ∀ a, a ∈ xs ↔ Untried P s i a := by
    intro a
    simp [xs, fin_mem, Untried]
  obtain ⟨k, hk, hbest⟩ := shortest (P.left i) xs ((spec j).mpr ⟨ok, missed⟩)
  exact stop i k ⟨fr, (spec k).mp hk, fun a ha => hbest a ((spec a).mpr ha)⟩

theorem Run.coversLeft (r : Run P s) (stop : Terminal P s) (c : Complete P)
    (size : p ≤ q) : CoversLeft (Held P s) := by
  intro a
  apply Classical.byContradiction
  intro miss
  have fr : Free P s a := fun b hb => miss ⟨b, hb⟩
  obtain ⟨b, ok, absent⟩ := r.has_untried c size fr
  exact absent (stop.exhausted fr ok)

/-- (1.5) Every completed run on balanced, complete lists is perfect. -/
theorem Run.perfect {P : Profile n n} {s : History n n} (r : Run P s)
    (stop : Terminal P s) (c : Complete P) : Perfect (Held P s) := by
  have cover := r.coversLeft stop c (Nat.le_refl n)
  refine ⟨r.matching, cover, ?_⟩
  intro b
  apply Classical.byContradiction
  intro no
  have lt := room (R := fun j i => Held P s i j) (i := b)
    ⟨r.matching.2, r.matching.1⟩ cover (fun i hi => no ⟨i, hi⟩)
  exact Nat.lt_irrefl _ lt

/-- (1.6) and (1.9) Stability covers all four forms of blocking with
forbidden pairs. No completeness or equal-size assumption is needed here. -/
theorem Run.stable (r : Run P s) (stop : Terminal P s) : Stable P (Held P s) := by
  refine ⟨r.matching, fun _ _ h => r.legal h.1, ?_⟩
  intro a b ok
  by_cases seen : (a,b) ∈ s
  · obtain ⟨k, hk⟩ := held_of_proposal P seen
    exact .inr ⟨k, hk, hk.2 a seen⟩
  · left
    have paired : ∃ k, Held P s a k :=
      Classical.byContradiction fun no =>
        seen (stop.exhausted (fun k hk => no ⟨k, hk⟩) ok)
    obtain ⟨k, hk⟩ := paired
    exact ⟨k, hk, Nat.le_of_lt (r.initialSegment hk.1 ⟨ok, seen⟩)⟩

/-- A stable matching that pairs a proposer at receiver b keeps that
proposer engaged there in every run once the proposal has been made.
This is the induction step behind the first-rejection argument. -/
private theorem protected_pair {T : Pairs p q} (st : Stable P T) (r : Run P s)
    (bound : ∀ a b, (a,b) ∈ s → ∀ k, T a k → P.left a b ≤ P.left a k)
    (ht : T i j) (sent : (i,j) ∈ s) : Held P s i j := by
  refine ⟨sent, ?_⟩
  intro a ha
  rcases st.defend a j (r.legal ha) with ⟨k,hk,h⟩ | ⟨k,hk,h⟩
  · have eq := P.strictLeft a k j (Nat.le_antisymm h (bound a j ha k hk))
    subst k
    have same := st.matching.2 j a i hk ht
    subst a
    exact Nat.le_refl _
  · have same := st.matching.2 j k i hk ht
    subst k
    exact h

theorem Run.proposal_bound (r : Run P s) {T : Pairs p q} (st : Stable P T) :
    ∀ a b, (a,b) ∈ s → ∀ k, T a k → P.left a b ≤ P.left a k := by
  induction r with
  | start => simp
  | @offer t i j prev e ih =>
    intro a b ha k hk
    rcases List.mem_cons.mp ha with he | old
    · cases he
      by_cases sent : (i,k) ∈ t
      · exact (e.1 k (protected_pair st prev ih hk sent)).elim
      · exact e.2.2 k ⟨st.legal i k hk, sent⟩
    · exact ih a b old k hk

/-- (1.7) All proposers receive their best valid partners simultaneously. -/
theorem Run.proposer_best (r : Run P s) {T : Pairs p q} (st : Stable P T)
    (h : Held P s i j) {k : Fin q} (hk : T i k) : P.left i j ≤ P.left i k :=
  r.proposal_bound st _ _ h.1 _ hk

/-- (1.7) Schedule independence as equality of the returned relations. -/
theorem order_independent {P : Profile n n} {s t : History n n} (c : Complete P)
    (r : Run P s) (stop : Terminal P s) (r' : Run P t) (stop' : Terminal P t) :
    Held P s = Held P t := by
  have eq : ∀ a b d, Held P s a b → Held P t a d → b = d := by
    intro a b d h g
    exact P.strictLeft a b d (Nat.le_antisymm (r.proposer_best (r'.stable stop') h g)
      (r'.proposer_best (r.stable stop) g h))
  funext a b
  apply propext
  constructor
  · intro h
    obtain ⟨d, g⟩ := (r'.perfect stop' c).2.1 a
    rw [eq a b d h g]
    exact g
  · intro g
    obtain ⟨d, h⟩ := (r.perfect stop c).2.1 a
    rw [← eq a d b h g]
    exact h

/-- (1.8) A receiver can only do as well or better in another stable matching. -/
theorem Run.receiver_worst (r : Run P s) {T : Pairs p q} (st : Stable P T)
    (h : Held P s i j) {k : Fin p} (hk : T k j) : P.right j k ≤ P.right j i := by
  rcases st.defend i j (r.legal h.1) with ⟨b,hb,hb'⟩ | ⟨a,ha,ha'⟩
  · have eq := P.strictLeft _ _ _ (Nat.le_antisymm hb' (r.proposer_best st h hb))
    subst b
    have same := st.matching.2 j k i hk hb
    subst k
    exact Nat.le_refl _
  · have same := st.matching.2 j a k ha hk
    subst a
    exact ha'

/-! ### An executable scheduler with a proved fuel bound -/

def nextOffer (P : Profile p q) (s : History p q) :=
  (offers p q).find? fun e => decide (Ready P s e.1 e.2)

def runGS (P : Profile p q) : Nat → History p q → History p q
  | 0, s => s
  | fuel + 1, s =>
    match nextOffer P s with
    | none => s
    | some e => runGS P fuel (e :: s)

theorem runGS_correct (r : Run P s) (fuel : Nat) (enough : p * q ≤ s.length + fuel) :
    Run P (runGS P fuel s) ∧ Terminal P (runGS P fuel s) := by
  induction fuel generalizing s with
  | zero =>
    rw [runGS]
    refine ⟨r, fun a b e => ?_⟩
    have longer := (Run.offer r e).bound
    simp only [List.length_cons] at longer
    omega
  | succ fuel ih =>
    rw [runGS]
    cases h : nextOffer P s with
    | none =>
      refine ⟨r, fun a b e => ?_⟩
      exact List.find?_eq_none.mp h (a,b) (mem_offers a b) (decide_eq_true e)
    | some e =>
      unfold nextOffer at h
      have chosen := List.find?_some h
      have he : Ready P s e.1 e.2 := of_decide_eq_true chosen
      exact ih (.offer r he) (by simp only [List.length_cons]; omega)

def gs (P : Profile p q) : Pairs p q := Held P (runGS P (p*q) [])

instance (P : Profile p q) (i : Fin p) (j : Fin q) : Decidable (gs P i j) := by
  unfold gs
  infer_instance

theorem gs_correct (P : Profile p q) :
    Run P (runGS P (p*q) []) ∧ Terminal P (runGS P (p*q) []) :=
  runGS_correct .start _ (by simp)

theorem gs_stable (P : Profile p q) : Stable P (gs P) :=
  (gs_correct P).1.stable (gs_correct P).2

theorem gs_coversLeft (P : Profile p q) (h : Complete P) (hs : p ≤ q) : CoversLeft (gs P) :=
  (gs_correct P).1.coversLeft (gs_correct P).2 h hs

theorem gs_perfect (P : Profile n n) (h : Complete P) : Perfect (gs P) :=
  (gs_correct P).1.perfect (gs_correct P).2 h

theorem stable_exists (P : Profile n n) (h : Complete P) :
    ∃ R, Perfect R ∧ Stable P R := ⟨gs P, gs_perfect P h, gs_stable P⟩

end Kleinberg

namespace Kleinberg

variable {p q : Nat}

/-- A missing partner is worse than any allowed partner. For a matching,
the two strict conditions below cover the four possible combinations of
a single or matched proposer and a single or matched receiver. -/
def Blocks (P : Profile p q) (R : Pairs p q) (i : Fin p) (j : Fin q) : Prop :=
  P.ok i j = true ∧ (∀ k, R i k → P.left i j < P.left i k) ∧
    (∀ k, R k j → P.right j i < P.right j k)

theorem stable_iff_no_blocks (P : Profile p q) (R : Pairs p q) :
    Stable P R ↔ IsMatching R ∧ (∀ i j, R i j → P.ok i j = true) ∧
      ∀ i j, ¬ Blocks P R i j := by
  constructor
  · intro st
    refine ⟨st.matching, st.legal, ?_⟩
    rintro i j ⟨ok, l, r⟩
    rcases st.defend i j ok with ⟨k, hk, le⟩ | ⟨k, hk, le⟩
    · exact Nat.not_lt_of_ge le (l k hk)
    · exact Nat.not_lt_of_ge le (r k hk)
  · rintro ⟨hm, legal, no⟩
    refine ⟨hm, legal, ?_⟩
    intro i j ok
    apply Classical.byContradiction
    intro none
    exact no i j ⟨ok, fun k hk => Nat.lt_of_not_ge fun le => none (.inl ⟨k, hk, le⟩),
      fun k hk => Nat.lt_of_not_ge fun le => none (.inr ⟨k, hk, le⟩)⟩

/-- Solved exercise 2. Arbitrary forbidden pairs, including empty lists. -/
theorem forbidden_pairs (P : Profile p q) :
    IsMatching (gs P) ∧ (∀ i j, gs P i j → P.ok i j = true) ∧
      ∀ i j, ¬ Blocks P (gs P) i j :=
  (stable_iff_no_blocks P _).mp (gs_stable P)

end Kleinberg

/-! ## §1.2. Selection problems, their conflict graphs and exhaustive optimization

A subset is written in the order of its input list. The request indices are distinct
even when two requests have equal endpoints. Time and revenue use natural units.
-/

namespace Kleinberg.Problems

variable {V : Type} {m n : Nat}

/-- A simple undirected graph. For a finite instance the input list supplies the vertices. -/
structure Graph (V : Type) where
  adj : V → V → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

abbrev Independent (G : Graph V) (S : List V) : Prop :=
  S.Pairwise (fun i j => i ≠ j ∧ G.adj i j = false)

structure Requests (n : Nat) where
  start : Fin n → Nat
  finish : Fin n → Nat
  valid : ∀ i, start i < finish i

abbrev Compatible (I : Requests n) (S : List (Fin n)) : Prop :=
  S.Pairwise (fun i j => I.finish i ≤ I.start j ∨ I.finish j ≤ I.start i)

/-- The input edge list specifies the allowed pairs. A matching uses each endpoint at most once. -/
abbrev Matching (S : List (Fin m × Fin n)) : Prop :=
  S.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2)

def Perfect (S : List (Fin m × Fin n)) : Prop :=
  Matching S ∧ (∀ x, x ∈ S.map Prod.fst) ∧ (∀ y, y ∈ S.map Prod.snd)

/-- Enumerate every sublist, branching on exclusion or inclusion of the head. -/
def subsets : List V → List (List V)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

theorem mem_subsets {s xs : List V} : s ∈ subsets xs ↔ s.Sublist xs := by
  induction xs generalizing s with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    exact or_congr_right ⟨fun ⟨t, h, e⟩ => ⟨t, e.symm, h⟩,
      fun ⟨t, e, h⟩ => ⟨t, h, e.symm⟩⟩

theorem subsets_length (xs : List V) : (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subsets, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

def Optimal (xs : List V) (ok : List V → Prop) (score : List V → Nat) (s : List V) : Prop :=
  s.Sublist xs ∧ ok s ∧ ∀ t, t.Sublist xs → ok t → score t ≤ score s

private def best (ok : List V → Prop) [DecidablePred ok] (score : List V → Nat) :
    List (List V) → List V
  | [] => []
  | s :: more =>
    let b := best ok score more
    if ok s ∧ score b < score s then s else b

def solve (xs : List V) (ok : List V → Prop) [DecidablePred ok] (score : List V → Nat) :
    List V :=
  best ok score (subsets xs)

private theorem best_spec (xs : List V) (ok : List V → Prop) [DecidablePred ok]
    (score : List V → Nat) (empty : ok []) (choices : List (List V))
    (h : ∀ s ∈ choices, s.Sublist xs) :
    (best ok score choices).Sublist xs ∧ ok (best ok score choices) ∧
    ∀ t ∈ choices, ok t → score t ≤ score (best ok score choices) := by
  induction choices with
  | nil => exact ⟨List.nil_sublist xs, empty, by simp⟩
  | cons s more ih =>
    obtain ⟨hsub, hok, hbound⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [best]
    split
    · next take =>
        refine ⟨h s (by simp), take.1, ?_⟩
        intro t ht ht'
        rcases List.mem_cons.mp ht with rfl | hin
        · exact Nat.le_refl _
        · exact Nat.le_trans (hbound t hin ht') (Nat.le_of_lt take.2)
    · next skip =>
        refine ⟨hsub, hok, ?_⟩
        intro t ht ht'
        rcases List.mem_cons.mp ht with rfl | hin
        · exact Nat.le_of_not_gt (fun hlt => skip ⟨ht', hlt⟩)
        · exact hbound t hin ht'

/-- Correctness of exhaustive search for any of the four selection objectives. -/
theorem solve_optimal (xs : List V) (ok : List V → Prop) [DecidablePred ok]
    (score : List V → Nat) (empty : ok []) :
    Optimal xs ok score (solve xs ok score) := by
  obtain ⟨hs, ho, hb⟩ := best_spec xs ok score empty (subsets xs)
    (fun _ h => mem_subsets.mp h)
  exact ⟨hs, ho, fun t ht => hb t (mem_subsets.mpr ht)⟩

/-- Independent Set, including the empty graph. -/
theorem independent_optimum [DecidableEq V] (G : Graph V) (vertices : List V) :
    Optimal vertices (Independent G) List.length
      (solve vertices (Independent G) List.length) :=
  solve_optimal _ _ _ .nil

/-- A supplied certificate can be checked without generating candidate subsets. -/
def checkIndependent [DecidableEq V] (G : Graph V) (vertices s : List V) (k : Nat) : Bool :=
  decide (s.Sublist vertices ∧ Independent G s ∧ k ≤ s.length)

theorem checkIndependent_iff [DecidableEq V] (G : Graph V) (vertices s : List V) (k : Nat) :
    checkIndependent G vertices s k = true ↔
      s.Sublist vertices ∧ Independent G s ∧ k ≤ s.length := by
  simp [checkIndependent]

/-! ### Interval and weighted interval scheduling -/

/-- Touching endpoints are compatible. Distinct indices with overlapping interiors conflict. -/
def overlapGraph (I : Requests n) : Graph (Fin n) where
  adj i j := decide (i ≠ j ∧ I.start i < I.finish j ∧ I.start j < I.finish i)
  symm i j := by simp [ne_comm, and_comm]
  loopless i := by simp

theorem compatible_iff_independent (I : Requests n) (s : List (Fin n)) :
    Compatible I s ↔ Independent (overlapGraph I) s := by
  apply List.Pairwise.iff_of_mem
  intro i j _ _
  have := I.valid i
  simp only [overlapGraph, decide_eq_false_iff_not]
  by_cases h : i = j
  · subst j
    simp [Nat.not_le_of_lt this]
  · omega

theorem scheduling_as_independent_set (I : Requests n) (s : List (Fin n)) :
    Optimal (List.finRange n) (Compatible I) List.length s ↔
      Optimal (List.finRange n) (Independent (overlapGraph I)) List.length s := by
  simp only [Optimal, compatible_iff_independent]

def totalWeight (v : V → Nat) (s : List V) : Nat := (s.map v).sum

theorem scheduling_optimum (I : Requests n) :
    Optimal (List.finRange n) (Compatible I) List.length
      (solve (List.finRange n) (Compatible I) List.length) :=
  solve_optimal _ _ _ .nil

theorem weighted_optimum (I : Requests n) (v : Fin n → Nat) :
    Optimal (List.finRange n) (Compatible I) (totalWeight v)
      (solve (List.finRange n) (Compatible I) (totalWeight v)) :=
  solve_optimal _ _ _ .nil

theorem unit_weights (s : List V) : totalWeight (fun _ => 1) s = s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp [totalWeight] at ih ⊢
    omega

theorem unit_weight_optimal_iff (I : Requests n) (s : List (Fin n)) :
    Optimal (List.finRange n) (Compatible I) (totalWeight (fun _ => 1)) s ↔
      Optimal (List.finRange n) (Compatible I) List.length s := by
  simp only [Optimal, unit_weights]

private theorem weight_mono (v : V → Nat) {s xs : List V} (h : s.Sublist xs) :
    totalWeight v s ≤ totalWeight v xs := by
  unfold totalWeight
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | cons₂ a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem index_mem (i : Fin n) : i ∈ List.finRange n := by
  refine List.mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  rfl

/-- A request worth more than all the others combined belongs to every optimum. -/
theorem dominant_request (I : Requests n) (v : Fin n → Nat) (i : Fin n)
    (dominant : totalWeight v ((List.finRange n).erase i) < v i)
    {s : List (Fin n)} (hs : Optimal (List.finRange n) (Compatible I) (totalWeight v) s) :
    i ∈ s := by
  by_cases absent : i ∈ s
  · exact absent
  have erased := hs.1.erase i
  rw [List.erase_of_not_mem absent] at erased
  have upper := Nat.lt_of_le_of_lt (weight_mono v erased) dominant
  have lower := hs.2.2 [i] (List.singleton_sublist.mpr (index_mem i)) (by simp [Compatible])
  simp only [totalWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at lower upper
  omega

/-! ### Bipartite matching

The two sides have types `Fin m` and `Fin n`. The finite graph is the list of
permitted edges. In its conflict graph the vertices are those same edges.
-/

def edgeConflictGraph (m n : Nat) : Graph (Fin m × Fin n) where
  adj e f := decide (e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2))
  symm e f := by simp [eq_comm]
  loopless e := by simp

theorem matching_iff_independent (s : List (Fin m × Fin n)) :
    Matching s ↔ Independent (edgeConflictGraph m n) s := by
  apply List.Pairwise.iff_of_mem
  intro e f _ _
  simp only [edgeConflictGraph, decide_eq_false_iff_not]
  constructor
  · intro h
    exact ⟨fun he => h.1 (congrArg Prod.fst he),
      fun h' => h'.2.elim h.1 h.2⟩
  · intro h
    exact ⟨fun h₁ => h.2 ⟨h.1, .inl h₁⟩, fun h₂ => h.2 ⟨h.1, .inr h₂⟩⟩

theorem matching_as_independent_set (edges s : List (Fin m × Fin n)) :
    Optimal edges Matching List.length s ↔
      Optimal edges (Independent (edgeConflictGraph m n)) List.length s := by
  simp only [Optimal, matching_iff_independent]

theorem matching_optimum (edges : List (Fin m × Fin n)) :
    Optimal edges Matching List.length (solve edges Matching List.length) :=
  solve_optimal _ _ _ .nil

theorem length_le_of_subset [DecidableEq V] {s t : List V} (hs : s.Nodup)
    (sub : s ⊆ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨ha, distinct⟩ := List.nodup_cons.mp hs
    have mem : a ∈ t := sub (by simp)
    have h := ih (t := t.erase a) distinct (by
      intro b hb
      have ne : b ≠ a := by
        intro e
        exact ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

private theorem distinct_bound {s : List (Fin n)} (hs : s.Nodup) : s.length ≤ n := by
  have h := length_le_of_subset (t := List.finRange n) hs (fun i _ => index_mem i)
  simpa only [List.length_finRange] using h

private theorem distinct_full_iff {s : List (Fin n)} (hs : s.Nodup) :
    (∀ i, i ∈ s) ↔ s.length = n := by
  constructor
  · intro full
    have distinct : (List.finRange n).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      rw [List.getElem_finRange, List.getElem_finRange] at eq
      exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)
    have lower := length_le_of_subset distinct (t := s) (fun i _ => full i)
    rw [List.length_finRange] at lower
    exact Nat.le_antisymm (distinct_bound hs) lower
  · intro size i
    by_cases h : i ∈ s
    · exact h
    have huge := distinct_bound (List.nodup_cons.mpr ⟨h, hs⟩)
    simp only [List.length_cons] at huge
    omega

theorem matching_endpoints {s : List (Fin m × Fin n)} (h : Matching s) :
    (s.map Prod.fst).Nodup ∧ (s.map Prod.snd).Nodup :=
  ⟨List.pairwise_map.mpr (h.imp fun h' => h'.1),
   List.pairwise_map.mpr (h.imp fun h' => h'.2)⟩

theorem matching_size_le {s : List (Fin m × Fin n)} (h : Matching s) :
    s.length ≤ m ∧ s.length ≤ n := by
  obtain ⟨left, right⟩ := matching_endpoints h
  simpa only [List.length_map] using And.intro (distinct_bound left) (distinct_bound right)

theorem perfect_iff_size {s : List (Fin n × Fin n)} (h : Matching s) :
    Perfect s ↔ s.length = n := by
  obtain ⟨left, right⟩ := matching_endpoints h
  rw [Perfect, distinct_full_iff left, distinct_full_iff right, List.length_map, List.length_map]
  simp [h]

/-- On equal sides a perfect matching exists exactly when a maximum matching has size n. -/
theorem perfect_iff_maximum_size {edges s : List (Fin n × Fin n)}
    (hs : Optimal edges Matching List.length s) :
    (∃ t, t.Sublist edges ∧ Perfect t) ↔ s.length = n := by
  constructor
  · rintro ⟨t, hsub, ht⟩
    have h := hs.2.2 t hsub ht.1
    rw [(perfect_iff_size ht.1).mp ht] at h
    exact Nat.le_antisymm (matching_size_le hs.2.1).1 h
  · intro h
    exact ⟨s, hs.1, (perfect_iff_size hs.2.1).mpr h⟩

end Kleinberg.Problems

/-!
# Competitive Facility Location (Chapter 1, §1.2, pp. 17–18)

The board lists the currently playable zones. The score tracks only P2's
revenue. A winning strategy is a finite tree with one child per possible
opponent move and one chosen child at each of P2's turns.
-/

namespace Kleinberg.Facility

structure Game (Zone Score : Type) where
  board : List Zone
  nodup : board.Nodup
  adjacent : Zone → Zone → Bool
  symmetric : ∀ x y, adjacent x y = adjacent y x
  revenue : Zone → Score

variable {Zone Score : Type} [DecidableEq Zone] (g : Game Zone Score)

/-- Opening at one zone rules out that zone and its neighbors. -/
def after (available : List Zone) (x : Zone) : List Zone :=
  available.filter fun y => decide (x ≠ y) && !g.adjacent x y

theorem mem_after {available : List Zone} {x y : Zone} :
    y ∈ after g available x ↔ y ∈ available ∧ x ≠ y ∧ g.adjacent x y = false := by
  simp [after]

theorem after_shorter {available : List Zone} {x : Zone} (hx : x ∈ available) :
    (after g available x).length < available.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x, hx, by simp⟩

/-- A chronological sequence of openings, possibly stopping before game end. -/
def Legal (available : List Zone) : List Zone → Prop
  | [] => True
  | x :: xs => x ∈ available ∧ Legal (after g available x) xs

/-- The deletion rule captures both zoning constraints, across both players. -/
theorem legal_iff (available plays : List Zone) :
    Legal g available plays ↔
      (∀ x ∈ plays, x ∈ available) ∧
      plays.Pairwise (fun x y => x ≠ y ∧ g.adjacent x y = false) := by
  induction plays generalizing available with
  | nil => simp [Legal]
  | cons x xs ih =>
    rw [Legal, ih, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨hx, hxs, hp⟩
      exact ⟨⟨hx, fun y hy => ((mem_after g).mp (hxs y hy)).1⟩,
        fun y hy => ((mem_after g).mp (hxs y hy)).2, hp⟩
    · rintro ⟨⟨hx, hxs⟩, hxy, hp⟩
      exact ⟨hx, fun y hy => (mem_after g).mpr ⟨hxs y hy, hxy y hy⟩, hp⟩

variable [Add Score] [LE Score] (target : Score)

/-- The Boolean turn is true when P2 acts. The terminal test is made
only when neither player has a legal move. -/
inductive CanForce : Bool → List Zone → Score → Prop where
  | terminal {turn score} : target ≤ score → CanForce turn [] score
  | first {x xs score} :
      (∀ y ∈ x :: xs, CanForce true (after g (x :: xs) y) score) →
      CanForce false (x :: xs) score
  | second {available score} (x : Zone) : x ∈ available →
      CanForce false (after g available x) (score + g.revenue x) →
      CanForce true available score

theorem terminal_iff (turn : Bool) (score : Score) :
    CanForce g target turn [] score ↔ target ≤ score := by
  constructor
  · intro h
    cases h with
    | terminal ok => exact ok
    | second _ hmem _ => contradiction
  · exact CanForce.terminal

variable [DecidableLE Score]

/-- Minimax with short-circuit evaluation. One unit of fuel per remaining
zone is sufficient, since every legal move removes at least one zone. -/
def search : Nat → Bool → List Zone → Score → Bool
  | 0, _, _, score => decide (target ≤ score)
  | _ + 1, _, [], score => decide (target ≤ score)
  | n + 1, false, x :: xs, score =>
      (x :: xs).all fun y => search n true (after g (x :: xs) y) score
  | n + 1, true, x :: xs, score =>
      (x :: xs).any fun y => search n false (after g (x :: xs) y) (score + g.revenue y)

theorem search_correct (fuel : Nat) (turn : Bool) (available : List Zone) (score : Score)
    (bound : available.length ≤ fuel) :
    search g target fuel turn available score = true ↔ CanForce g target turn available score := by
  induction fuel generalizing turn available score with
  | zero =>
    have h : available = [] := by simpa using bound
    rw [h, search, decide_eq_true_eq, terminal_iff]
  | succ n ih =>
    cases available with
    | nil => rw [search, decide_eq_true_eq, terminal_iff]
    | cons x xs =>
      have smaller : ∀ y ∈ x :: xs, (after g (x :: xs) y).length ≤ n :=
        fun _ hy => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (after_shorter g hy) bound)
      cases turn with
      | false =>
        rw [search, List.all_eq_true]
        constructor
        · intro h
          exact .first fun y hy => (ih _ _ _ (smaller y hy)).mp (h y hy)
        · intro h
          cases h with
          | first h => exact fun y hy => (ih _ _ _ (smaller y hy)).mpr (h y hy)
      | true =>
        rw [search, List.any_eq_true]
        constructor
        · rintro ⟨y, hy, h⟩
          exact .second y hy ((ih _ _ _ (smaller y hy)).mp h)
        · intro h
          cases h with
          | second y hy h => exact ⟨y, hy, (ih _ _ _ (smaller y hy)).mpr h⟩

variable [OfNat Score 0]

def wins (g : Game Zone Score) (target : Score) : Bool :=
  search g target g.board.length false g.board 0

theorem wins_iff : wins g target = true ↔ CanForce g target false g.board 0 :=
  search_correct g target _ _ _ _ (Nat.le_refl _)

/-- Figure 1.7, with the ten zones numbered from 0 to 9, left to right. -/
def figure17 : Game Nat Nat where
  board := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  nodup := by decide
  adjacent i j := i + 1 == j || j + 1 == i
  symmetric i j := Bool.or_comm _ _
  revenue i := [10, 1, 5, 15, 5, 1, 5, 1, 15, 10][i]?.getD 0

theorem figure17_wins20 : CanForce figure17 20 false figure17.board 0 := by
  rw [← wins_iff]
  decide +kernel

theorem figure17_fails25 : ¬ CanForce figure17 25 false figure17.board 0 := by
  rw [← wins_iff]
  decide +kernel

end Kleinberg.Facility

/-! ## §1.2. Checking the diagrams

As in the selection problems, each subset is represented by its unique sublist
in input order. All finite enumerations below are checked by the Lean kernel.
-/

namespace Kleinberg.Figures
open Kleinberg.Problems

/-! ### Figure 1.3 and the footnote on pp. 16–17

Number the cycle clockwise from the top. In the claw, vertex 0 is the center.
-/

def cycle : Graph (Fin 4) where
  adj i j := i.val % 2 != j.val % 2
  symm := by decide
  loopless := by decide

def claw : Graph (Fin 4) where
  adj i j := (i == 0) != (j == 0)
  symm := by decide
  loopless := by decide

def TwoColored (G : Graph (Fin 4)) (color : Fin 4 → Bool) : Prop :=
  ∀ i j, G.adj i j = true → color i ≠ color j

theorem both_bipartite :
    TwoColored cycle (fun i => i.val % 2 == 0) ∧ TwoColored claw (· == 0) := by
  unfold TwoColored
  decide

/-- Opposite intervals must be disjoint, but each of the other two must
span the gap between them. The argument works on any linearly ordered time axis. -/
theorem cycle_not_interval {T : Type} [LE T] [Std.IsLinearOrder T]
    (start finish : Fin 4 → T)
    (conflict : ∀ i j, i ≠ j → (cycle.adj i j = true ↔
      ¬ (finish i ≤ start j ∨ finish j ≤ start i))) : False := by
  have separate (i j : Fin 4) (ne : i ≠ j) (h : cycle.adj i j = false) :
      finish i ≤ start j ∨ finish j ≤ start i := by
    exact Classical.byContradiction fun bad =>
      Bool.false_ne_true (h.symm.trans ((conflict i j ne).mpr bad))
  have cross (i j : Fin 4) (ne : i ≠ j) (h : cycle.adj i j = true) :
      ¬ finish i ≤ start j ∧ ¬ finish j ≤ start i :=
    not_or.mp ((conflict i j ne).mp h)
  have impossible {a b c d : T} (ab : a ≤ b) (cd : c ≤ d)
      (ad : ¬ a ≤ d) (cb : ¬ c ≤ b) : False := by
    rcases Std.le_total (a := b) (b := d) with bd | db
    · exact ad (Std.le_trans ab bd)
    · exact cb (Std.le_trans cd db)
  obtain ⟨h01, h10⟩ := cross 0 1 (by decide) rfl
  obtain ⟨h03, h30⟩ := cross 0 3 (by decide) rfl
  obtain ⟨h21, h12⟩ := cross 2 1 (by decide) rfl
  obtain ⟨h23, h32⟩ := cross 2 3 (by decide) rfl
  rcases separate 0 2 (by decide) rfl with h | h <;>
    rcases separate 1 3 (by decide) rfl with k | k
  · exact impossible h k h03 h12
  · exact impossible h k h01 h32
  · exact impossible h k h23 h10
  · exact impossible h k h21 h30

/-- Three pairwise disjoint edges cannot all meet the same edge. -/
theorem claw_not_edge_conflict {X Y : Type} (e : Fin 4 → X × Y)
    (conflict : ∀ i j, i ≠ j → (claw.adj i j = true ↔
      (e i).1 = (e j).1 ∨ (e i).2 = (e j).2)) : False := by
  have meet (j : Fin 4) (h : 0 ≠ j) :
      (e 0).1 = (e j).1 ∨ (e 0).2 = (e j).2 := by
    apply (conflict 0 j h).mp
    simp [claw, Ne.symm h]
  have apart (i j : Fin 4) (ne : i ≠ j) (h : claw.adj i j = false) :
      (e i).1 ≠ (e j).1 ∧ (e i).2 ≠ (e j).2 :=
    not_or.mp fun eq => Bool.false_ne_true (h.symm.trans ((conflict i j ne).mpr eq))
  have h12 := apart 1 2 (by decide) rfl
  have h13 := apart 1 3 (by decide) rfl
  have h23 := apart 2 3 (by decide) rfl
  have h1 := meet 1 (by decide)
  have h2 := meet 2 (by decide)
  have h3 := meet 3 (by decide)
  grind

/-- Filter all subsets of the indicated size or larger by the feasibility predicate. -/
def large {V : Type} (xs : List V) (ok : List V → Prop) [DecidablePred ok] (k : Nat) :=
  (subsets xs).filter fun s => decide (k ≤ s.length ∧ ok s)

theorem mem_large {V : Type} {xs s : List V} {ok : List V → Prop} [DecidablePred ok]
    {k : Nat} : s ∈ large xs ok k ↔ s.Sublist xs ∧ k ≤ s.length ∧ ok s := by
  simp [large, mem_subsets]

/-! ### Figure 1.4

Index bars from zero, left to right within each row, going from bottom to top.
The start and finish coordinates are ranks (1 through 22) of their endpoints
in the drawing. Strictly increasing rescaling preserves compatibility.
-/

def bars : Requests 11 where
  start := [1, 6, 12, 18, 2, 10, 14, 3, 15, 5, 16].get
  finish := [4, 11, 17, 22, 8, 13, 20, 7, 19, 9, 21].get
  valid := by decide

/-- The drawing has six optima, despite the uniqueness assertion on p. 13. -/
theorem large_schedules :
    large (List.finRange 11) (Compatible bars) 4 =
      [[0, 5, 9, 10], [0, 5, 8, 9], [0, 5, 6, 9],
       [0, 3, 5, 9], [0, 2, 3, 9], [0, 1, 2, 3]] := by
  decide +kernel

theorem schedule_bound (s : List (Fin 11)) (hs : s.Sublist (List.finRange 11))
    (ok : Compatible bars s) : s.length ≤ 4 := by
  by_cases h : 4 ≤ s.length
  · have hm := mem_large.mpr ⟨hs, h, ok⟩
    rw [large_schedules] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · omega

/-- Two distinct maximizers already suffice to refute uniqueness. -/
theorem distinct_optimal_schedules :
    ∃ a b, a ≠ b ∧ Optimal (List.finRange 11) (Compatible bars) List.length a ∧
                   Optimal (List.finRange 11) (Compatible bars) List.length b := by
  refine ⟨[0, 1, 2, 3], [0, 2, 3, 9], by decide, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, schedule_bound⟩

/-! ### Figure 1.5

The book's indices start at one. Use zero-based indices for both sides in Lean.
-/

def edges : List (Fin 5 × Fin 5) :=
  [(0,2), (1,0), (1,1), (2,1), (2,2), (2,3), (3,1), (3,2),
   (4,2), (4,3), (4,4)]

def pairing : List (Fin 5 × Fin 5) := [(0,2), (1,0), (2,3), (3,1), (4,4)]

theorem large_matchings : large edges Matching 5 = [pairing] := by
  decide +kernel

theorem unique_perfect (s : List (Fin 5 × Fin 5)) :
    s.Sublist edges ∧ Problems.Perfect s ↔ s = pairing := by
  constructor
  · rintro ⟨sub, perfect⟩
    have size : s.length = 5 := (perfect_iff_size perfect.1).mp perfect
    have hm := (mem_large (ok := Matching)).mpr ⟨sub, Nat.le_of_eq size.symm, perfect.1⟩
    simpa [large_matchings] using hm
  · rintro rfl
    unfold Problems.Perfect
    decide

/-! ### Figure 1.6. Vertices are labeled 1 through 7, as printed. -/

def sevenEdges : List (Nat × Nat) :=
  [(1,2), (1,3), (2,3), (2,4), (2,5),
   (3,6), (3,7), (4,7), (5,7), (6,7)]

def seven : Graph Nat where
  adj i j := i != j && (sevenEdges.contains (i,j) || sevenEdges.contains (j,i))
  symm := by
    intro i j
    rw [bne_comm, Bool.or_comm]
  loopless := by intro i; simp

def vertices := [1, 2, 3, 4, 5, 6, 7]

theorem large_independent_sets : large vertices (Independent seven) 4 = [[1, 4, 5, 6]] := by
  decide +kernel

theorem largest_independent_set : Optimal vertices (Independent seven) List.length [1,4,5,6] := by
  refine ⟨by decide, by decide, ?_⟩
  intro t sub ok
  by_cases h : 4 ≤ t.length
  · have hm := mem_large.mpr ⟨sub, h, ok⟩
    rw [large_independent_sets, List.mem_singleton] at hm
    exact Nat.le_of_eq (congrArg List.length hm)
  · exact Nat.le_of_lt (Nat.lt_of_not_ge h)

end Kleinberg.Figures

namespace Kleinberg.Examples

variable {p q n : Nat}

/-! ### Solved Exercise 1. Two equally large preferred groups -/

/-- Distinct recipients served by a matching need distinct proposers.
Remove the partner of the first recipient before counting the others. -/
private theorem countRecipients {R : Pairs p q} (hm : IsMatching R)
    (xs : List (Fin p)) (ys : List (Fin q)) (hd : ys.Nodup)
    (served : ∀ j ∈ ys, ∃ i ∈ xs, R i j) : ys.length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => exact Nat.zero_le _
  | cons j ys ih =>
    obtain ⟨i, hi, hij⟩ := served j (by simp)
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    have h := ih (xs.erase i) ht (by
      intro k hk
      obtain ⟨l, hl, hlk⟩ := served k (List.mem_cons_of_mem _ hk)
      have hli : l ≠ i := by
        rintro rfl
        exact hn (hm.1 l k j hlk hij ▸ hk)
      exact ⟨l, (List.mem_erase_of_ne hli).mpr hl, hlk⟩)
    rw [List.length_erase_of_mem hi] at h
    have hp := List.length_pos_of_mem hi
    simp only [List.length_cons]
    omega

/-- An outsider ranks below every member of the preferred group. -/
def PrefersGroup (rank : Fin p → Fin q → Nat) (group : List (Fin q)) : Prop :=
  ∀ i j k, j ∈ group → k ∉ group → rank i j < rank i k

/-- Solved Exercise 1, including empty and full preferred groups.
The common list length is the book's k. -/
theorem preferred_groups {P : Profile n n} {R : Pairs n n}
    (hc : Complete P) (hs : Stable P R)
    (xs ys : List (Fin n)) (hx : xs.Nodup) (hy : ys.Nodup)
    (equalSize : xs.length = ys.length)
    (hl : PrefersGroup P.left ys) (hr : PrefersGroup P.right xs) :
    ∀ i ∈ xs, ∃ j ∈ ys, R i j := by
  intro i hi
  apply Classical.byContradiction
  intro hmiss
  have bound : ys.length ≤ (xs.erase i).length := by
    apply countRecipients hs.matching _ _ hy
    intro j hj
    rcases hs.defend i j (hc i j) with ⟨k, hik, hk⟩ | ⟨k, hkj, hk⟩
    · by_cases hky : k ∈ ys
      · exact False.elim (hmiss ⟨k, hky, hik⟩)
      · exact False.elim (Nat.not_le_of_lt (hl i j k hj hky) hk)
    · have hki : k ≠ i := by
        rintro rfl
        exact hmiss ⟨j, hj, hkj⟩
      have hkx : k ∈ xs := by
        by_cases h : k ∈ xs
        · exact h
        · exact False.elim (Nat.not_le_of_lt (hr j i k hi h) hk)
      exact ⟨k, hx.mem_erase_iff.mpr ⟨hki, hkx⟩, hkj⟩
  rw [List.length_erase_of_mem hi] at bound
  have hp := List.length_pos_of_mem hi
  omega

/-! ### The two examples on pp. 4–5 and Exercises 1–2 -/

def MutualFirst (P : Profile p q) (i : Fin p) (j : Fin q) : Prop :=
  (∀ k, P.left i j ≤ P.left i k) ∧ (∀ k, P.right j i ≤ P.right j k)

/-- Exercise 2. A mutually first-ranked acceptable pair is forced. -/
theorem mutual_first_forced {P : Profile p q} {R : Pairs p q}
    (hs : Stable P R) {i : Fin p} {j : Fin q} (ok : P.ok i j = true)
    (top : MutualFirst P i j) : R i j := by
  rcases hs.defend i j ok with ⟨k, hik, hk⟩ | ⟨k, hkj, hk⟩
  · exact P.strictLeft i k j (Nat.le_antisymm hk (top.1 k)) ▸ hik
  · exact P.strictRight j k i (Nat.le_antisymm hk (top.2 k)) ▸ hkj

def agreement : Profile 2 2 where
  left _ j := j.val
  right _ i := i.val
  ok _ _ := true
  strictLeft _ _ _ := Fin.ext
  strictRight _ _ _ := Fin.ext

def clash : Profile 2 2 where
  left i j := if i = j then 0 else 1
  right j i := if i = j then 1 else 0
  ok _ _ := true
  strictLeft := by decide
  strictRight := by decide

def diagonal : Pairs 2 2 := fun i j => i = j
def crossed : Pairs 2 2 := fun i j => i ≠ j

theorem two_perfect : Perfect diagonal ∧ Perfect crossed := by
  unfold Perfect IsMatching CoversLeft CoversRight diagonal crossed
  decide

theorem agreement_stable : Stable agreement diagonal := by
  refine ⟨two_perfect.1.1, fun _ _ _ => rfl, ?_⟩
  unfold agreement diagonal
  decide

/-- In the agreement example, the top pair forces the entire matching. -/
theorem agreement_unique {R : Pairs 2 2} (hs : Stable agreement R) : R = diagonal := by
  have h00 : R 0 0 := mutual_first_forced hs rfl (by unfold MutualFirst agreement; decide)
  have h11 : R 1 1 := by
    rcases hs.defend 1 1 rfl with ⟨k, hk, _⟩ | ⟨k, hk, _⟩
    · have hn : k ≠ 0 := by
        intro h
        subst k
        exact (by decide : (1 : Fin 2) ≠ 0) (hs.matching.2 0 1 0 hk h00)
      have h : k = 1 := by omega
      exact h ▸ hk
    · have hn : k ≠ 0 := by
        intro h
        subst k
        exact (by decide : (1 : Fin 2) ≠ 0) (hs.matching.1 0 1 0 hk h00)
      have h : k = 1 := by omega
      exact h ▸ hk
  have fixed (i : Fin 2) : R i i := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact h00
    · exact h11
  funext i j
  apply propext
  exact ⟨fun h => hs.matching.1 i i j (fixed i) h, fun h => (show i = j from h) ▸ fixed i⟩

theorem clash_two_stable :
    Stable clash diagonal ∧ Stable clash crossed ∧ diagonal ≠ crossed := by
  refine ⟨⟨two_perfect.1.1, fun _ _ _ => rfl, ?_⟩,
          ⟨two_perfect.2.1, fun _ _ _ => rfl, ?_⟩, ?_⟩
  · unfold clash diagonal
    decide
  · unfold clash crossed
    decide
  · intro h
    have h00 : diagonal 0 0 := rfl
    rw [h] at h00
    exact h00 rfl

/-- Exercise 1. The second example has no mutual first choice at all. -/
theorem counterexample_mutual_first :
    Complete clash ∧ ¬ ∃ R, Perfect R ∧ Stable clash R ∧
      ∃ i j, R i j ∧ MutualFirst clash i j := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro ⟨_, _, _, i, j, _, top⟩
  have h : ∀ i j, ¬ MutualFirst clash i j := by
    unfold MutualFirst clash
    decide
  exact h i j top

/-! ### Exercise 3. Competing television networks -/

/-- Ratings identify shows because they are all distinct. A schedule is
a permutation of the ratings, given in time-slot order. -/
def wins (s t : List Nat) : Nat :=
  (s.zip t).countP fun ratings => decide (ratings.1 > ratings.2)

def StableSchedules (a b s t : List Nat) : Prop :=
  s.Perm a ∧ t.Perm b ∧
  (∀ s', s'.Perm a → wins s' t ≤ wins s t) ∧
  (∀ t', t'.Perm b → wins t' s ≤ wins t s)

private theorem two_orders {a b : Nat} {s : List Nat} (h : s.Perm [a, b]) :
    s = [a, b] ∨ s = [b, a] := by
  cases s with
  | nil => simp at h
  | cons x xs =>
    have hx : x ∈ [a, b] := h.subset (by simp)
    simp at hx
    rcases hx with rfl | rfl
    · exact Or.inl (congrArg _ h.cons_inv.eq_singleton)
    · have h' := h.trans (List.Perm.swap _ _ [])
      exact Or.inr (congrArg _ h'.cons_inv.eq_singleton)

/-- In an aligned schedule A wins twice and B can gain a slot.
In a crossed schedule A can restore alignment to win both. -/
theorem networks_counterexample :
    ([2, 4] ++ [1, 3] : List Nat).Nodup ∧
    ¬ ∃ s t, StableSchedules [2, 4] [1, 3] s t := by
  refine ⟨by decide, ?_⟩
  rintro ⟨s, t, hs, ht, optA, optB⟩
  rcases two_orders hs with rfl | rfl <;> rcases two_orders ht with rfl | rfl
  · have h := optB [3, 1] (List.Perm.swap _ _ [])
    revert h
    decide
  · have h := optA [4, 2] (List.Perm.swap _ _ [])
    revert h
    decide
  · have h := optA [2, 4] (.refl _)
    revert h
    decide
  · have h := optB [1, 3] (.refl _)
    revert h
    decide

end Kleinberg.Examples

namespace Kleinberg.Applications

variable {m n p q d : Nat}

/-! ### Exercises 4 and 5. Refining preference lists -/

/-- Break ties by participant index. All indices fit in a block of width n. -/
def refine (rank : Fin n → Nat) (i : Fin n) : Nat := rank i * n + i.val

theorem refine_lt {rank : Fin n → Nat} {i j : Fin n} (h : rank i < rank j) :
    refine rank i < refine rank j := by
  have bound := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at bound
  unfold refine
  omega

theorem refine_injective (rank : Fin n → Nat) (i j : Fin n)
    (h : refine rank i = refine rank j) : i = j := by
  rcases Nat.lt_trichotomy (rank i) (rank j) with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (refine_lt lt)) h)
  · unfold refine at h
    rw [eq] at h
    omega
  · exact False.elim ((Nat.ne_of_lt (refine_lt gt)) h.symm)

def refined (L : Fin p → Fin q → Nat) (R : Fin q → Fin p → Nat) : Profile p q where
  left i := refine (L i)
  right j := refine (R j)
  ok _ _ := true
  strictLeft i := refine_injective (L i)
  strictRight j := refine_injective (R j)

theorem noStrictBlock {L : Fin p → Fin q → Nat} {R : Fin q → Fin p → Nat}
    {M : Pairs p q} (stable : Stable (refined L R) M)
    {i k : Fin p} {j l : Fin q} (il : M i l) (kj : M k j)
    (left : L i j < L i l) (right : R j i < R j k) : False := by
  rcases stable.defend i j rfl with ⟨x, ix, hx⟩ | ⟨x, xj, hx⟩
  · have eq := stable.matching.1 i x l ix il
    subst x
    exact Nat.not_le_of_lt (refine_lt left) hx
  · have eq := stable.matching.2 j x k xj kj
    subst x
    exact Nat.not_le_of_lt (refine_lt right) hx

/-- Each position is a separate slot. A hospital's capacity is the number of
slots it owns, which may be zero. Students rank hospitals, not slots. -/
structure Hospitals (m p n : Nat) where
  owner : Fin p → Fin m
  hospitalRank : Fin m → Fin n → Nat
  studentRank : Fin n → Fin m → Nat

def Hospitals.profile (H : Hospitals m p n) : Profile p n :=
  refined (fun slot => H.hospitalRank (H.owner slot))
    (fun student slot => H.studentRank student (H.owner slot))

def Hired (H : Hospitals m p n) (M : Pairs p n) (s : Fin n) (h : Fin m) : Prop :=
  ∃ slot, H.owner slot = h ∧ M slot s

structure StablePlacement (H : Hospitals m p n) (M : Pairs p n) : Prop where
  unique : IsMatching M
  filled : CoversLeft M
  noUnassignedBlock : ∀ s t h, Hired H M s h → (∀ k, ¬ Hired H M t k) →
    ¬ H.hospitalRank h t < H.hospitalRank h s
  noTransferBlock : ∀ s t h k, Hired H M s h → Hired H M t k →
    H.hospitalRank h t < H.hospitalRank h s → ¬ H.studentRank t h < H.studentRank t k

/-- Exercise 4. Run slot-proposing deferred acceptance. The argument also
covers equality between the number of positions and the number of students. -/
theorem hospitalAssignment (H : Hospitals m p n) (enough : p ≤ n) :
    StablePlacement H (gs H.profile) := by
  have stable := gs_stable H.profile
  refine ⟨stable.matching, gs_coversLeft H.profile (fun _ _ => rfl) enough, ?_, ?_⟩
  · rintro s t _ ⟨slot, rfl, hs⟩ free pref
    rcases stable.defend slot t rfl with ⟨x, hx, rank⟩ | ⟨u, hu, _⟩
    · have eq := stable.matching.1 slot x s hx hs
      subst x
      exact Nat.not_le_of_lt (refine_lt pref) rank
    · exact free (H.owner u) ⟨u, rfl, hu⟩
  · rintro s t _ _ ⟨slot, rfl, hs⟩ ⟨other, rfl, ht⟩ pref wants
    exact noStrictBlock stable hs ht pref wants

def StrongInstability (L R : Fin n → Fin n → Nat) (M : Pairs n n) : Prop :=
  ∃ i j k l, M i l ∧ M k j ∧ L i j < L i l ∧ R j i < R j k

def WeakInstability (L R : Fin n → Fin n → Nat) (M : Pairs n n) : Prop :=
  ∃ i j k l, M i l ∧ M k j ∧
    ((L i j < L i l ∧ R j i ≤ R j k) ∨ (R j i < R j k ∧ L i j ≤ L i l))

/-- Exercise 5(a). A strict improvement survives refinement on each side. -/
theorem noStrongInstability (L R : Fin n → Fin n → Nat) :
    Perfect (gs (refined L R)) ∧ ¬ StrongInstability L R (gs (refined L R)) := by
  refine ⟨gs_perfect _ (fun _ _ => rfl), ?_⟩
  rintro ⟨i, j, k, l, il, kj, left, right⟩
  exact noStrictBlock (gs_stable (refined L R)) il kj left right

/-- Exercise 5(b). Both proposers strictly prefer receiver 0. Both receivers
are indifferent, so the proposer assigned to 1 can always weakly block. -/
theorem everyMatchingWeaklyBlocked (M : Pairs 2 2) (perfect : Perfect M) :
    WeakInstability (fun _ j => j.val) (fun _ _ => 0) M := by
  obtain ⟨i, hi⟩ := perfect.2.2 1
  obtain ⟨k, hk⟩ := perfect.2.2 0
  exact ⟨i, 0, k, 1, hi, hk, Or.inl ⟨Nat.zero_lt_one, Nat.le_refl _⟩⟩

/-! ### Exercises 6 and 7. A common ordering argument -/

/-- The rows prefer earlier points and the columns prefer later points.
Each side uses its own ordering of the crossings. -/
structure Layout (n d : Nat) where
  row : Fin n → Fin n → Fin d
  col : Fin n → Fin n → Fin d
  rowUnique : ∀ i j k, row i j = row i k → j = k
  colUnique : ∀ j i k, col j i = col j k → i = k

def Layout.profile (L : Layout n d) : Profile n n where
  left i j := (L.row i j).val
  right j i := d - (L.col j i).val
  ok _ _ := true
  strictLeft i j k h := L.rowUnique i j k (Fin.ext h)
  strictRight j i k h := L.colUnique j i k (by omega)

/-- A crossing before the row's chosen point and after the column's chosen
point would be a blocking pair unless it is the switch itself. -/
theorem exclusive {L : Layout n d} {M : Pairs n n} (stable : Stable L.profile M)
    {i j k l : Fin n} (ij : M i j) (kl : M k l)
    (before : L.row i l ≤ L.row i j) (after : L.col l k ≤ L.col l i) : i = k := by
  rcases stable.defend i l rfl with ⟨x, ix, rank⟩ | ⟨x, xl, rank⟩
  · have eq := stable.matching.1 i x j ix ij
    subst x
    change (L.row i j).val ≤ (L.row i l).val at rank
    have same := L.rowUnique i j l (by omega)
    subst j
    exact stable.matching.2 l i k ij kl
  · have eq := stable.matching.2 l x k xl kl
    subst x
    change d - (L.col l k).val ≤ d - (L.col l i).val at rank
    exact L.colUnique l i k (by omega)

/-- A ship's schedule records the unique day of each port visit.
Unused days are spent at sea. -/
structure Schedule (n d : Nat) where
  day : Fin n → Fin n → Fin d
  onePort : ∀ ship j k, day ship j = day ship k → j = k
  oneShip : ∀ port i k, day i port = day k port → i = k

def Schedule.layout (S : Schedule n d) : Layout n d :=
  ⟨S.day, fun port ship => S.day ship port, S.onePort, S.oneShip⟩

/-- On the stopping day and thereafter the ship occupies its chosen port.
Before that day every scheduled visit is retained. -/
def AtPort (S : Schedule n d) (M : Pairs n n) (i j : Fin n) (t : Fin d) : Prop :=
  ∃ dest, M i dest ∧ ((S.day i j = t ∧ t < S.day i dest) ∨ (dest = j ∧ S.day i j ≤ t))

def SafeTruncation (S : Schedule n d) (M : Pairs n n) : Prop :=
  Perfect M ∧ ∀ i k j t, AtPort S M i j t → AtPort S M k j t → i = k

/-- Exercise 6. Ships prefer earlier visits and ports prefer later arrivals. -/
theorem shippingSolution (S : Schedule n d) :
    SafeTruncation S (gs S.layout.profile) := by
  have stable := gs_stable S.layout.profile
  refine ⟨gs_perfect _ (fun _ _ => rfl), ?_⟩
  rintro i k j t ⟨a, ia, ⟨it, beforeI⟩ | ⟨rfl, stayI⟩⟩
    ⟨b, kb, ⟨kt, beforeK⟩ | ⟨rfl, stayK⟩⟩
  · exact S.oneShip j i k (it.trans kt.symm)
  · apply exclusive stable ia kb
    · change S.day i b ≤ S.day i a
      omega
    · change S.day k b ≤ S.day i b
      omega
  · symm
    apply exclusive stable kb ia
    · change S.day k a ≤ S.day k b
      omega
    · change S.day i a ≤ S.day k a
      omega
  · exact stable.matching.2 _ i k ia kb

/-- A stream goes through every box up to and including the switch on its
input, then every box from the switch onward on its output. -/
def Passes (L : Layout n d) (M : Pairs n n) (i a b : Fin n) : Prop :=
  ∃ out, M i out ∧ ((i = a ∧ L.row i b ≤ L.row i out) ∨
    (out = b ∧ L.col b i ≤ L.col b a))

def ValidSwitching (L : Layout n d) (M : Pairs n n) : Prop :=
  Perfect M ∧ ∀ i k a b, Passes L M i a b → Passes L M k a b → i = k

/-- Exercise 7. Any two routes sharing a junction have the same input. -/
theorem switchingSolution (L : Layout n d) :
    ValidSwitching L (gs L.profile) := by
  have stable := gs_stable L.profile
  refine ⟨gs_perfect _ (fun _ _ => rfl), ?_⟩
  rintro i k a b ⟨x, ix, ⟨rfl, beforeI⟩ | ⟨rfl, afterI⟩⟩
    ⟨y, ky, ⟨rfl, beforeK⟩ | ⟨rfl, afterK⟩⟩
  · rfl
  · exact exclusive stable ix ky beforeI afterK
  · exact (exclusive stable ky ix beforeK afterI).symm
  · exact stable.matching.2 _ _ _ ix ky

/-! ### The two explicit instances on pages 26–27 -/

/-- Ships, ports and days are numbered from zero. -/
def twoShips : Schedule 2 4 where
  day i j := ⟨2 * j.val + i.val, by omega⟩
  onePort := by decide
  oneShip := by decide

theorem twoShipsSafe : SafeTruncation twoShips (fun i j => i ≠ j) := by
  unfold SafeTruncation Perfect IsMatching CoversLeft CoversRight AtPort
  decide

/-- Stopping ship 0 at port 0 on day 0 always causes a collision on day 1. -/
theorem twoShipsForced (M : Pairs 2 2) (safe : SafeTruncation twoShips M) :
    M 0 1 ∧ M 1 0 := by
  have impossible : ¬ M 0 0 := by
    intro stops
    obtain ⟨j, hj⟩ := safe.1.2.1 1
    have ne : j ≠ 0 := by
      intro eq
      subst j
      exact (by decide : (0 : Fin 2) ≠ 1) (safe.1.1.2 0 0 1 stops hj)
    have one : j = 1 := by omega
    subst j
    have collision := safe.2 0 1 0 1
      ⟨0, stops, Or.inr ⟨rfl, by decide⟩⟩ ⟨1, hj, Or.inl ⟨rfl, by decide⟩⟩
    exact (by decide : (0 : Fin 2) ≠ 1) collision
  obtain ⟨j, hj⟩ := safe.1.2.1 0
  obtain ⟨i, hi⟩ := safe.1.2.2 0
  have nj : j ≠ 0 := fun e => impossible (e ▸ hj)
  have ni : i ≠ 0 := fun e => impossible (e ▸ hi)
  have ej : j = 1 := by omega
  have ei : i = 1 := by omega
  exact ⟨ej ▸ hj, ei ▸ hi⟩

/-- Figure 1.8. Both outputs meet input 1 first in zero-based indexing. -/
def twoWires : Layout 2 2 where
  row i j := if i = j then 1 else 0
  col _ i := if i = 1 then 0 else 1
  rowUnique := by decide
  colUnique := by decide

theorem twoWiresValid : ValidSwitching twoWires (fun i j => i ≠ j) := by
  unfold ValidSwitching Perfect IsMatching CoversLeft CoversRight Passes
  decide

theorem twoWiresCollision :
    Passes twoWires (fun i j => i = j) 0 0 1 ∧
    Passes twoWires (fun i j => i = j) 1 0 1 := by
  unfold Passes
  decide

end Kleinberg.Applications

namespace Kleinberg

/-! ### Exercise 8. A profitable misreport by receiver 0

Each receiver other than 0 and every proposer reports truthfully. Receiver
0 interchanges just the bottom two entries, leaving the favorite at the top.
The algorithm computes the two profiles' outcomes directly. -/

namespace Manipulation

def reports (lie : Bool) : Profile 3 3 where
  left i j := if i = 0 then ([1, 0, 2] : List Nat)[j.val]! else j.val
  right j i :=
    if j = 1 then ([1, 0, 2] : List Nat)[i.val]!
    else if j = 0 ∧ lie then ([0, 2, 1] : List Nat)[i.val]! else i.val
  ok _ _ := true
  strictLeft := by decide
  strictRight := by cases lie <;> decide

theorem swap_bottom_two :
    (reports true).left = (reports false).left ∧
    (∀ j, j ≠ 0 → ∀ i, (reports true).right j i = (reports false).right j i) ∧
    (∀ i, (reports false).right 0 i = i.val) ∧
    (reports true).right 0 0 = 0 ∧ (reports true).right 0 1 = 2 ∧
    (reports true).right 0 2 = 1 := by
  exact ⟨rfl, by decide⟩

theorem profitable :
    gs (reports false) 1 0 ∧ gs (reports true) 0 0 ∧
    (reports false).right 0 0 < (reports false).right 0 1 ∧
    (reports false).right 0 1 < (reports false).right 0 2 := by
  decide +kernel

end Manipulation
end Kleinberg
