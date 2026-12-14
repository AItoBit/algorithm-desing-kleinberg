import Mathlib.Tactic

/-!
# Kleinberg & Tardos, §4.9. Minimum-cost arborescences

Edges retain their identities when endpoints are contracted. In particular,
different original edges may become parallel. Vertex and edge sets are
finite, with no restriction on the ambient types. Costs are real numbers.
The recursive algorithm is given as a relation to allow arbitrary tie breaks.
-/

namespace Kleinberg.Greedy.Arborescence

open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

structure Graph (V E : Type) where
  nodes : Finset V
  edges : Finset E
  root : V
  src : E → V
  dst : E → V
  rooted : root ∈ nodes
  tail : ∀ e ∈ edges, src e ∈ nodes
  head : ∀ e ∈ edges, dst e ∈ nodes
  loopless : ∀ e ∈ edges, src e ≠ dst e

variable {G : Graph V E} {F T K : Finset E} {C : Finset V} {a : V}
  {c y : E → ℝ}

inductive Reach (G : Graph V E) (F : Finset E) (s : V) : V → Prop
  | start : Reach G F s s
  | step {e} : e ∈ F → Reach G F s (G.src e) → Reach G F s (G.dst e)

def Spans (G : Graph V E) (F : Finset E) : Prop :=
  ∀ v ∈ G.nodes, Reach G F G.root v

omit [DecidableEq V] [DecidableEq E] in
theorem Reach.mono {s t : V} (h : Reach G F s t) (sub : F ⊆ T) : Reach G T s t := by
  induction h with
  | start => exact .start
  | step e _ ih => exact .step (sub e) ih

omit [DecidableEq V] [DecidableEq E] in
theorem Reach.trans {s t u : V} (h : Reach G F s t) (k : Reach G F t u) :
    Reach G F s u := by
  induction k with
  | start => exact h
  | step e _ ih => exact .step e ih

/-- Root reachability implies undirected connectivity. A connected
spanning subgraph is a tree precisely when it has n − 1 edges. -/
structure Tree (G : Graph V E) (F : Finset E) : Prop where
  sub : F ⊆ G.edges
  spans : Spans G F
  size : F.card + 1 = G.nodes.card

/-- The selected incoming edges give a bijection onto all nonroots. -/
structure Parents (G : Graph V E) (F : Finset E) : Prop where
  sub : F ⊆ G.edges
  heads : F.image G.dst = G.nodes.erase G.root
  unique : Set.InjOn G.dst ↑F

omit [DecidableEq E] in
theorem Tree.parents (h : Tree G F) : Parents G F := by
  have hs : G.nodes.erase G.root ⊆ F.image G.dst := by
    intro x hx
    obtain ⟨hne, hv⟩ := mem_erase.mp hx
    have r := h.spans x hv
    cases r with
    | start => contradiction
    | step he _ => exact mem_image_of_mem _ he
  have sz := card_erase_add_one G.rooted
  have eq := h.size
  have bound : (F.image G.dst).card ≤ F.card := card_image_le
  have im := eq_of_subset_of_card_le hs (by omega)
  exact ⟨h.sub, im.symm, card_image_iff.mp (by rw [← im]; omega)⟩

omit [DecidableEq E] in
theorem Parents.size (h : Parents G F) : F.card + 1 = G.nodes.card := by
  rw [← card_image_of_injOn h.unique, h.heads, card_erase_add_one G.rooted]

omit [DecidableEq E] in
theorem Parents.incoming (h : Parents G F) {v : V} (hv : v ∈ G.nodes) (hn : v ≠ G.root) :
    ∃! e, e ∈ F ∧ G.dst e = v := by
  have him : v ∈ F.image G.dst := h.heads.symm ▸ mem_erase.mpr ⟨hn, hv⟩
  obtain ⟨e, he, rfl⟩ := mem_image.mp him
  exact ⟨e, ⟨he, rfl⟩, fun _ hf => h.unique hf.1 he hf.2⟩

omit [DecidableEq E] in
theorem Parents.not_root (h : Parents G F) {e} (he : e ∈ F) : G.dst e ≠ G.root := by
  have hs := mem_image_of_mem G.dst he
  rw [h.heads] at hs
  exact (mem_erase.mp hs).1

/-- A nonempty set in which every vertex has an internal predecessor.
Following predecessors forever in this finite set detects a directed cycle. -/
def HasPredecessors (G : Graph V E) (F : Finset E) (C : Finset V) : Prop :=
  C.Nonempty ∧ C ⊆ G.nodes ∧ ∀ v ∈ C, ∃ e ∈ F, G.dst e = v ∧ G.src e ∈ C

def Acyclic (G : Graph V E) (F : Finset E) : Prop :=
  ∀ C, ¬HasPredecessors G F C

omit [DecidableEq V] [DecidableEq E] in
private theorem enters (sp : Spans G F) (sub : C ⊆ G.nodes) (ne : C.Nonempty)
    (out : G.root ∉ C) : ∃ e ∈ F, G.dst e ∈ C ∧ G.src e ∉ C := by
  obtain ⟨v, hv⟩ := ne
  have r := sp v (sub hv)
  clear sub
  induction r with
  | start => contradiction
  | @step e he _ ih =>
    by_cases h : G.src e ∈ C
    · exact ih h
    · exact ⟨e, he, hv, h⟩

omit [DecidableEq E] in
theorem Tree.acyclic (t : Tree G F) : Acyclic G F := by
  rintro C ⟨ne, sub, pred⟩
  have out : G.root ∉ C := by
    intro h
    obtain ⟨e, he, eq, _⟩ := pred _ h
    exact t.parents.not_root he eq
  obtain ⟨e, he, hd, hs⟩ := enters t.spans sub ne out
  obtain ⟨f, hf, eq, hin⟩ := pred _ hd
  exact hs (t.parents.unique hf he eq ▸ hin)

omit [DecidableEq E] in
private theorem obstruction (h : Parents G F) (bad : ¬Spans G F) :
    ∃ C, HasPredecessors G F C := by
  classical
  unfold Spans at bad
  push_neg at bad
  obtain ⟨x, hx, hr⟩ := bad
  refine ⟨G.nodes.filter (fun v => ¬Reach G F G.root v),
    ⟨x, mem_filter.mpr ⟨hx, hr⟩⟩, filter_subset _ _, ?_⟩
  intro v hv
  obtain ⟨hn, missed⟩ := mem_filter.mp hv
  have ne : v ≠ G.root := by
    rintro rfl
    exact missed .start
  obtain ⟨e, ⟨he, rfl⟩, _⟩ := h.incoming hn ne
  exact ⟨e, he, rfl, mem_filter.mpr ⟨G.tail e (h.sub he), fun r => missed (.step he r)⟩⟩

omit [DecidableEq E] in
/-- (4.34) The root condition follows automatically from acyclicity. -/
theorem tree_iff (sub : F ⊆ G.edges) :
    Tree G F ↔ Acyclic G F ∧ ∀ v ∈ G.nodes, v ≠ G.root → ∃! e, e ∈ F ∧ G.dst e = v := by
  refine ⟨fun h => ⟨h.acyclic, fun _ => h.parents.incoming⟩, ?_⟩
  rintro ⟨ha, hp⟩
  have out (e) (he : e ∈ F) : G.dst e ≠ G.root := by
    intro eq
    refine ha G.nodes ⟨⟨_, G.rooted⟩, Subset.rfl, ?_⟩
    intro v hv
    by_cases h : v = G.root
    · exact ⟨e, he, eq.trans h.symm, G.tail e (sub he)⟩
    · obtain ⟨f, ⟨hf, ef⟩, _⟩ := hp v hv h
      exact ⟨f, hf, ef, G.tail f (sub hf)⟩
  have parents : Parents G F := by
    refine ⟨sub, ?_, ?_⟩
    · ext v
      rw [mem_image, mem_erase]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨out e he, G.head e (sub he)⟩
      · exact fun h => (hp v h.2 h.1).exists
    · intro e he f hf eq
      exact (hp _ (G.head f (sub hf)) (out f hf)).unique ⟨he, eq⟩ ⟨hf, rfl⟩
  refine ⟨sub, ?_, parents.size⟩
  by_contra bad
  obtain ⟨C, hC⟩ := obstruction parents bad
  exact ha C hC

private theorem grow (sub : F ⊆ G.edges) (sp : Spans G F)
    (X : Finset V) (S : Finset E) (sx : X ⊆ G.nodes) (rx : G.root ∈ X)
    (ss : S ⊆ F) (heads : ∀ e ∈ S, G.dst e ∈ X)
    (size : S.card + 1 = X.card) (found : ∀ v ∈ X, Reach G S G.root v) :
    ∃ T ⊆ F, Tree G T := by
  by_cases eq : X = G.nodes
  · subst X
    exact ⟨S, ss, ss.trans sub, found, size⟩
  have ne : (G.nodes \ X).Nonempty := by
    by_contra! h
    exact eq (Subset.antisymm sx (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)))
  obtain ⟨e, he, hd, ht⟩ := enters sp sdiff_subset ne
    (fun h => (mem_sdiff.mp h).2 rx)
  obtain ⟨hv, hn⟩ := mem_sdiff.mp hd
  have hs : G.src e ∈ X := by
    by_contra h
    exact ht (mem_sdiff.mpr ⟨G.tail e (sub he), h⟩)
  have fresh : e ∉ S := fun h => hn (heads e h)
  refine grow sub sp (insert (G.dst e) X) (insert e S)
    (insert_subset hv sx) (mem_insert_of_mem rx) (insert_subset he ss) ?_ ?_ ?_
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (heads _ hf)
  · rw [card_insert_of_notMem fresh, card_insert_of_notMem hn, size]
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact .step (mem_insert_self ..) ((found _ hs).mono (subset_insert ..))
    · exact (found _ hw).mono (subset_insert ..)
termination_by G.nodes.card - X.card
decreasing_by
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sx, eq⟩)
  rw [card_insert_of_notMem hn]
  omega

/-- Prune a spanning set using only edges already in it. -/
theorem prune (sub : F ⊆ G.edges) (sp : Spans G F) : ∃ T ⊆ F, Tree G T :=
  grow sub sp {G.root} ∅ (singleton_subset_iff.mpr G.rooted)
    (mem_singleton_self _) (empty_subset _) (by simp) (by simp)
    (by simpa using (Reach.start : Reach G ∅ G.root G.root))

/-- (4.35) Feasibility is exactly reachability from the distinguished root. -/
theorem feasible_iff (G : Graph V E) : (∃ T, Tree G T) ↔ Spans G G.edges := by
  constructor
  · rintro ⟨_, h⟩ v hv
    exact (h.spans _ hv).mono h.sub
  · intro sp
    obtain ⟨T, _, tree⟩ := prune Subset.rfl sp
    exact ⟨T, tree⟩

noncomputable def cost (c : E → ℝ) (F : Finset E) := ∑ e ∈ F, c e

def Nonnegative (G : Graph V E) (c : E → ℝ) : Prop := ∀ e ∈ G.edges, 0 ≤ c e

def Approx (G : Graph V E) (c : E → ℝ) (k : ℝ) (T : Finset E) : Prop :=
  Tree G T ∧ ∀ S, Tree G S → cost c T ≤ k * cost c S

def Optimal (G : Graph V E) (c : E → ℝ) (T : Finset E) := Approx G c 1 T

/-- y records minimum incoming costs, with the unused root price set to zero.
F selects one minimizing edge for each nonroot. -/
structure Cheapest (G : Graph V E) (c : E → ℝ) (F : Finset E) (y : V → ℝ) : Prop where
  parents : Parents G F
  root : y G.root = 0
  lower : ∀ e ∈ G.edges, y (G.dst e) ≤ c e
  tight : ∀ e ∈ F, c e = y (G.dst e)

variable {price : V → ℝ} {k : ℝ}

theorem cheapest_exists (feas : Spans G G.edges) (nn : Nonnegative G c) :
    ∃ F price, Cheapest G c F price := by
  classical
  obtain ⟨T, hT⟩ := (feasible_iff G).mpr feas
  let A := G.nodes.erase G.root
  have mins (v : ↥A) :
      ∃ e, e ∈ G.edges ∧ G.dst e = v.val ∧ ∀ f ∈ G.edges, G.dst f = v.val → c e ≤ c f := by
    obtain ⟨hn, hv⟩ := mem_erase.mp v.property
    obtain ⟨f, ⟨hf, eq⟩, _⟩ := hT.parents.incoming hv hn
    obtain ⟨e, he, hmin⟩ := exists_min_image (G.edges.filter (fun e => G.dst e = v.val))
      c ⟨f, mem_filter.mpr ⟨hT.sub hf, eq⟩⟩
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2,
      fun f hf eq => hmin f (mem_filter.mpr ⟨hf, eq⟩)⟩
  choose pick pickE pickV pickMin using mins
  let F := A.attach.image pick
  let y (v : V) := if h : v ∈ A then c (pick ⟨v,h⟩) else 0
  have par : Parents G F := by
    constructor
    · exact image_subset_iff.mpr fun v _ => pickE v
    · ext v
      change v ∈ F.image G.dst ↔ v ∈ A
      rw [mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨x, _, rfl⟩ := mem_image.mp he
        rw [pickV]
        exact x.property
      · exact fun h => ⟨pick ⟨v,h⟩, mem_image_of_mem _ (mem_attach _ _), pickV _⟩
    · intro e he f hf eq
      obtain ⟨x, _, rfl⟩ := mem_image.mp he
      obtain ⟨z, _, rfl⟩ := mem_image.mp hf
      rw [pickV, pickV] at eq
      exact congrArg pick (Subtype.ext eq)
  refine ⟨F, y, par, by simp [y, A], ?_, ?_⟩
  · intro e he
    unfold y
    split
    · exact pickMin _ _ he rfl
    · exact nn _ he
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    simp [y, pickV, x.property]

omit [DecidableEq E] in
theorem Parents.price_sum (h : Parents G F) (price : V → ℝ) :
    (∑ e ∈ F, price (G.dst e)) = ∑ v ∈ G.nodes.erase G.root, price v := by
  rw [← h.heads, sum_image h.unique]

omit [DecidableEq E] in
/-- (4.36) If the cheapest incoming edges already span, they are optimal. -/
theorem cheapest_optimal (ch : Cheapest G c F price) (sp : Spans G F) : Optimal G c F := by
  refine ⟨⟨ch.parents.sub, sp, ch.parents.size⟩, fun T tree => ?_⟩
  rw [one_mul]
  calc
    cost c F = ∑ e ∈ F, price (G.dst e) := sum_congr rfl ch.tight
    _ = ∑ e ∈ T, price (G.dst e) := (ch.parents.price_sum price).trans
      (tree.parents.price_sum price).symm
    _ ≤ cost c T := sum_le_sum fun e he => ch.lower e (tree.sub he)

noncomputable def reduced (G : Graph V E) (c : E → ℝ) (k : ℝ) (price : V → ℝ) :=
  fun e => max 0 (c e - k * price (G.dst e))

omit [DecidableEq E] in
theorem reduced_cost (ch : Cheapest G c F price) (t : Tree G T) :
    cost (reduced G c 1 price) T = cost c T - ∑ v ∈ G.nodes.erase G.root, price v := by
  unfold cost
  rw [← t.parents.price_sum price, ← sum_sub_distrib]
  exact sum_congr rfl fun e he => by
    simp only [reduced, one_mul, max_eq_right (sub_nonneg.mpr (ch.lower e (t.sub he)))]

omit [DecidableEq E] in
/-- (4.37) Subtracting the incoming minima preserves all optimal trees. -/
theorem optimal_iff_reduced (ch : Cheapest G c F price) :
    Optimal G c T ↔ Optimal G (reduced G c 1 price) T := by
  constructor
  · rintro ⟨h, opt⟩
    refine ⟨h, fun S hs => ?_⟩
    simpa [reduced_cost ch h, reduced_cost ch hs] using opt S hs
  · rintro ⟨h, opt⟩
    refine ⟨h, fun S hs => ?_⟩
    simpa [reduced_cost ch h, reduced_cost ch hs] using opt S hs

/-! ### Zero cycles and their contraction -/

/-- Any strongly connected zero-cost block away from the root works.
The cycle case has exactly one selected edge entering each block vertex. -/
structure Block (G : Graph V E) (c : E → ℝ) (C : Finset V) (K : Finset E) (a : V) : Prop where
  inside : C ⊆ G.nodes
  large : 1 < C.card
  rep : a ∈ C
  away : G.root ∉ C
  edges : K ⊆ G.edges
  ends : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C
  zero : ∀ e ∈ K, c e = 0
  strong : ∀ u ∈ C, ∀ v ∈ C, Reach G K u v

omit [DecidableEq E] in
theorem cycle_exists (p : Parents G F) (z : ∀ e ∈ F, c e = 0) (bad : ¬Spans G F) :
    ∃ C K a, Block G c C K a ∧ K ⊆ F ∧ K.card = C.card := by
  classical
  obtain ⟨D, hd⟩ := obstruction p bad
  let sets := G.nodes.powerset.filter (HasPredecessors G F)
  obtain ⟨C, hC, minC⟩ := exists_min_image sets Finset.card
    ⟨D, mem_filter.mpr ⟨mem_powerset.mpr hd.2.1, hd⟩⟩
  obtain ⟨⟨a, ha⟩, sub, pred⟩ := (mem_filter.mp hC).2
  obtain ⟨e, he, eq, hs⟩ := pred _ ha
  have large := one_lt_card.mpr ⟨G.src e, hs, a, ha, eq ▸ G.loopless e (p.sub he)⟩
  have away : G.root ∉ C := by
    intro hr
    obtain ⟨f, hf, ef, _⟩ := pred _ hr
    exact p.not_root hf ef
  let K := F.filter fun f => G.src f ∈ C ∧ G.dst f ∈ C
  have ks : K ⊆ F := filter_subset .. 
  have incoming (v) (hv : v ∈ C) : ∃ f ∈ K, G.dst f = v := by
    obtain ⟨f, hf, rfl, ht⟩ := pred _ hv
    exact ⟨f, mem_filter.mpr ⟨hf, ht, hv⟩, rfl⟩
  refine ⟨C, K, a, ⟨sub, large, ha, away, ks.trans p.sub, fun _ h => (mem_filter.mp h).2,
    fun _ h => z _ (ks h), ?_⟩, ks, ?_⟩
  · intro u hu v hv
    by_contra miss
    let B := C.filter fun x => ¬Reach G K u x
    have bs : B ⊆ C := filter_subset ..
    have strict : B ⊂ C := ⟨bs, fun back => (mem_filter.mp (back hu)).2 .start⟩
    refine (Nat.not_le_of_lt (card_lt_card strict)) (minC B (mem_filter.mpr
      ⟨mem_powerset.mpr (bs.trans sub), ⟨_, mem_filter.mpr ⟨hv, miss⟩⟩, bs.trans sub, ?_⟩))
    intro w hw
    obtain ⟨f, hf, rfl⟩ := incoming w (bs hw)
    exact ⟨f, ks hf, rfl, mem_filter.mpr
      ⟨(mem_filter.mp hf).2.1, fun r => (mem_filter.mp hw).2 (.step hf r)⟩⟩
  · have im : K.image G.dst = C := by
      ext v
      rw [mem_image]
      exact ⟨by rintro ⟨f, hf, rfl⟩; exact (mem_filter.mp hf).2.2, incoming _⟩
    rw [← card_image_of_injOn (show Set.InjOn G.dst ↑K from
      fun _ h _ k eq => p.unique (ks h) (ks k) eq), im]

def collapse (C : Finset V) (a v : V) := if v ∈ C then a else v

def project (G : Graph V E) (C : Finset V) (a : V) (F : Finset E) :=
  F.filter fun e => collapse C a (G.src e) ≠ collapse C a (G.dst e)

variable (b : Block G c C K a)

def contract (_b : Block G c C K a) : Graph V E where
  nodes := G.nodes.image (collapse C a)
  edges := project G C a G.edges
  root := collapse C a G.root
  src := fun e => collapse C a (G.src e)
  dst := fun e => collapse C a (G.dst e)
  rooted := mem_image_of_mem _ G.rooted
  tail e he := mem_image_of_mem _ (G.tail e (mem_filter.mp he).1)
  head e he := mem_image_of_mem _ (G.head e (mem_filter.mp he).1)
  loopless _ he := (mem_filter.mp he).2

include b

omit [DecidableEq E] in
theorem shrink : (contract b).nodes.card < G.nodes.card := by
  apply lt_of_le_of_ne card_image_le
  intro eq
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp b.large
  exact ne (card_image_iff.mp eq (b.inside hx) (b.inside hy) (by simp [collapse, hx, hy]))

omit [DecidableEq E] in
theorem project_spans (sp : Spans G F) : Spans (contract b) (project G C a F) := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  have r := sp v hv
  clear hv hx
  induction r with
  | start => exact .start
  | @step e he _ ih =>
    by_cases h : collapse C a (G.src e) = collapse C a (G.dst e)
    · exact h ▸ ih
    · exact .step (mem_filter.mpr ⟨he, h⟩) ih

omit [DecidableEq E] in
theorem project_sub (sub : F ⊆ G.edges) : project G C a F ⊆ (contract b).edges :=
  fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem expand_spans (sp : Spans (contract b) F) : Spans G (F ∪ K) := by
  have reach (x) (r : Reach (contract b) F (contract b).root x) :
      ∀ v, collapse C a v = x → Reach G (F ∪ K) G.root v := by
    induction r with
    | start =>
      intro v eq
      change collapse _ _ _ = collapse C a G.root at eq
      by_cases hv : v ∈ C
      · have : a = G.root := by simpa [collapse, hv, b.away] using eq
        exact False.elim (b.away (this ▸ b.rep))
      · have : v = G.root := by simpa [collapse, hv, b.away] using eq
        exact this.symm ▸ Reach.start
    | @step e he _ ih =>
      intro v eq
      have toHead : Reach G (F ∪ K) G.root (G.dst e) :=
        .step (mem_union_left _ he) (ih _ rfl)
      change collapse C a v = collapse C a (G.dst e) at eq
      by_cases hv : v ∈ C <;> by_cases hd : G.dst e ∈ C
      · exact toHead.trans ((b.strong _ hd _ hv).mono subset_union_right)
      · have : a = G.dst e := by simpa [collapse, hv, hd] using eq
        exact False.elim (hd (this ▸ b.rep))
      · have : v = a := by simpa [collapse, hv, hd] using eq
        exact False.elim (hv (this.symm ▸ b.rep))
      · have : v = G.dst e := by simpa [collapse, hv, hd] using eq
        exact this.symm ▸ toHead
  exact fun v hv => reach _ (sp _ (mem_image_of_mem _ hv)) v rfl

theorem lift_exists (t : Tree (contract b) T) :
    ∃ S, Tree G S ∧ T ⊆ S ∧ S ⊆ T ∪ K ∧ cost c S = cost c T := by
  have ts : T ⊆ G.edges := t.sub.trans (filter_subset ..)
  obtain ⟨S, ss, tree⟩ := prune (union_subset ts b.edges) (expand_spans b t.spans)
  obtain ⟨U, us, ut⟩ := prune (project_sub b tree.sub) (project_spans b tree.spans)
  have incl : U ⊆ T := by
    intro e he
    obtain ⟨hs, ne⟩ := mem_filter.mp (us he)
    rcases mem_union.mp (ss hs) with h | h
    · exact h
    · exact False.elim (ne (by simp [collapse, (b.ends e h).1, (b.ends e h).2]))
  have eq := eq_of_subset_of_card_le incl (by have := ut.size; have := t.size; omega)
  have sub : T ⊆ S := eq ▸ us.trans (filter_subset ..)
  refine ⟨S, tree, sub, ss, (sum_subset sub ?_).symm⟩
  exact fun e he hn => b.zero _ ((mem_union.mp (ss he)).resolve_left hn)

theorem single_entry (t : Tree (contract b) T) (sub : T ⊆ F) (ss : F ⊆ T ∪ K) :
    ∃! e, e ∈ F ∧ G.dst e ∈ C ∧ G.src e ∉ C := by
  have ha : a ∈ (contract b).nodes :=
    mem_image.mpr ⟨a, b.inside b.rep, by simp [collapse]⟩
  have ne : a ≠ (contract b).root := by
    change a ≠ collapse C a G.root
    simp [collapse, b.away, show a ≠ G.root from fun h => b.away (h ▸ b.rep)]
  obtain ⟨e, ⟨he, eq⟩, uniq⟩ := t.parents.incoming ha ne
  change collapse C a (G.dst e) = a at eq
  have hd : G.dst e ∈ C := by
    by_contra h
    have e' : G.dst e = a := by simpa [collapse, h] using eq
    exact h (e'.symm ▸ b.rep)
  have ht : G.src e ∉ C := fun h =>
    (mem_filter.mp (t.sub he)).2 (by simp [collapse, h, hd])
  refine ⟨e, ⟨sub he, hd, ht⟩, ?_⟩
  rintro f ⟨hf, dst, src⟩
  refine uniq f ⟨(mem_union.mp (ss hf)).resolve_right (fun k => src (b.ends _ k).1), ?_⟩
  exact if_pos dst

theorem lift_approx (nn : Nonnegative G c) (hk : 0 ≤ k)
    (opt : Approx (contract b) c k T)
    (tree : Tree G F) (sub : T ⊆ F) (ss : F ⊆ T ∪ K) : Approx G c k F := by
  have same : cost c T = cost c F :=
    sum_subset sub fun e he hn => b.zero _ ((mem_union.mp (ss he)).resolve_left hn)
  refine ⟨tree, fun S hS => ?_⟩
  obtain ⟨U, us, ut⟩ := prune (project_sub b hS.sub) (project_spans b hS.spans)
  have le : cost c U ≤ cost c S := sum_le_sum_of_subset_of_nonneg
    (us.trans (filter_subset ..)) (fun e he _ => nn e (hS.sub he))
  rw [← same]
  exact (opt.2 U ut).trans (mul_le_mul_of_nonneg_left le hk)

/-- (4.38) One entry suffices even for an arbitrary strongly connected
zero-cost block. No assumption on the number of entries of an input optimum. -/
theorem optimal_single_entry (nn : Nonnegative G c) (feas : Spans G G.edges) :
    ∃ T, Optimal G c T ∧ ∃! e, e ∈ T ∧ G.dst e ∈ C ∧ G.src e ∉ C := by
  classical
  obtain ⟨U, _, tree⟩ := prune (project_sub b Subset.rfl) (project_spans b feas)
  let family := (contract b).edges.powerset.filter (Tree (contract b))
  obtain ⟨T, ht, opt⟩ := exists_min_image family (cost c)
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr tree.sub, tree⟩⟩
  have t := (mem_filter.mp ht).2
  obtain ⟨S, ts, st, ss, _⟩ := lift_exists b t
  have best : Approx (contract b) c 1 T :=
    ⟨t, fun R h => by rw [one_mul]; exact opt R (mem_filter.mpr ⟨mem_powerset.mpr h.sub, h⟩)⟩
  exact ⟨S, lift_approx b nn zero_le_one best ts st ss, single_entry b t st ss⟩

omit b

/-! ### Optimality and Exercise 32

For k ≥ 1 the reduction truncates c(e) − k y(dst e) at zero. The same
factor k holds through all recursive levels, rather than multiplying.
-/

omit [DecidableEq E] in
private theorem prices_nonneg (nn : Nonnegative G c) (ch : Cheapest G c F price)
    {e} (he : e ∈ G.edges) : 0 ≤ price (G.dst e) := by
  by_cases eq : G.dst e = G.root
  · rw [eq, ch.root]
  obtain ⟨f, ⟨hf, h⟩, _⟩ := ch.parents.incoming (G.head _ he) eq
  rw [← h, ← ch.tight _ hf]
  exact nn _ (ch.parents.sub hf)

omit [DecidableEq E] in
theorem transfer (nn : Nonnegative G c) (hk : 1 ≤ k)
    (ch : Cheapest G c F price) (opt : Approx G (reduced G c k price) k T) :
    Approx G c k T := by
  let d := reduced G c k price
  let Y := ∑ v ∈ G.nodes.erase G.root, price v
  have up : cost c T ≤ cost d T + k * Y := by
    unfold Y cost
    rw [← opt.1.parents.price_sum price, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    exact sub_le_iff_le_add.mp (le_max_right ..)
  refine ⟨opt.1, fun S t => ?_⟩
  have down : cost d S ≤ cost c S - Y := by
    unfold Y cost
    rw [← t.parents.price_sum price, ← sum_sub_distrib]
    apply sum_le_sum
    intro e he
    have pos := prices_nonneg nn ch (t.sub he)
    exact max_le (sub_nonneg.mpr (ch.lower e (t.sub he)))
      (sub_le_sub_left (le_mul_of_one_le_left pos hk) _)
  have mid : cost d T ≤ k * (cost c S - Y) :=
    (opt.2 S t).trans (mul_le_mul_of_nonneg_left down (by linarith))
  linarith

omit [DecidableEq E] in
theorem zero_solution (nn : Nonnegative G c) (hk : 1 ≤ k)
    (ch : Cheapest G c F price) (t : Tree G T)
    (z : ∀ e ∈ T, reduced G c k price e = 0) : Approx G c k T := by
  refine transfer nn hk ch ⟨t, fun S _ => ?_⟩
  unfold cost
  rw [sum_eq_zero z]
  exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => le_max_left ..)

/-- An execution records the concrete zero edges, the contracted network,
the recursive answer and a pruning of its expansion. Extra zero components
may be contracted without a fresh price reduction. -/
inductive Run (k : ℝ) : Graph V E → (E → ℝ) → Finset E → Prop
  | finish {G c F price T} (ch : Cheapest G c F price) (tree : Tree G T)
      (zero : ∀ e ∈ T, reduced G c k price e = 0) : Run k G c T
  | phase {G c F price S T C K a} (ch : Cheapest G c F price)
      (block : Block G (reduced G c k price) C K a)
      (next : Run k (contract block) (reduced G c k price) S)
      (tree : Tree G T) (sub : S ⊆ T) (lift : T ⊆ S ∪ K) : Run k G c T
  | merge {G c S T C K a} (block : Block G c C K a)
      (next : Run k (contract block) c S)
      (tree : Tree G T) (sub : S ⊆ T) (lift : T ⊆ S ∪ K) : Run k G c T

theorem run_correct (nn : Nonnegative G c) (hk : 1 ≤ k) (run : Run k G c T) :
    Approx G c k T := by
  have pos : 0 ≤ k := by linarith
  induction run with
  | finish ch tree zero => exact zero_solution nn hk ch tree zero
  | phase ch block _ tree sub lift ih =>
    exact transfer nn hk ch (lift_approx block (fun _ _ => le_max_left ..) pos
      (ih fun _ _ => le_max_left ..) tree sub lift)
  | merge block _ tree sub lift ih =>
    exact lift_approx block nn pos (ih fun e h => nn e (mem_filter.mp h).1) tree sub lift

/-- Each failed cheapest-edge selection yields a zero cycle and strictly
decreases the number of vertices. Thus a complete execution exists. -/
theorem run_exists {G : Graph V E} {c : E → ℝ} (nn : Nonnegative G c) (hk : 1 ≤ k) (feas : Spans G G.edges) :
    ∃ T, Run k G c T := by
  obtain ⟨F, y, ch⟩ := cheapest_exists feas nn
  have z (e) (he : e ∈ F) : reduced G c k y e = 0 := by
    have pos := prices_nonneg nn ch (ch.parents.sub he)
    exact max_eq_left (sub_nonpos.mpr ((ch.tight e he).le.trans (le_mul_of_one_le_left pos hk)))
  by_cases sp : Spans G F
  · exact ⟨F, .finish ch ⟨ch.parents.sub, sp, ch.parents.size⟩ z⟩
  obtain ⟨C, K, a, block, _, _⟩ := cycle_exists ch.parents z sp
  have small := project_spans block feas
  obtain ⟨S, recRun⟩ := run_exists (G := contract block) (c := reduced G c k y)
    (fun _ _ => le_max_left ..) hk small
  have tree := (run_correct (fun _ _ => le_max_left ..) hk recRun).1
  obtain ⟨T, t, sub, lift, _⟩ := lift_exists block tree
  exact ⟨T, .phase ch block recRun t sub lift⟩
termination_by G.nodes.card
decreasing_by exact shrink block

/-- (4.39) Edmonds' algorithm terminates on feasible inputs and every
allowed choice of minimum edges, zero cycles and expansions is optimal. -/
theorem edmonds (nn : Nonnegative G c) (feas : Spans G G.edges) :
    (∃ T, Run 1 G c T) ∧ ∀ T, Run 1 G c T → Optimal G c T :=
  ⟨run_exists nn le_rfl feas, fun _ => run_correct nn le_rfl⟩

/-- Exercise 32(c), with arbitrary additional zero-component merges. -/
theorem factor_two (nn : Nonnegative G c) (feas : Spans G G.edges) :
    (∃ T, Run 2 G c T) ∧ ∀ T, Run 2 G c T → Approx G c 2 T :=
  ⟨run_exists nn (by norm_num) feas, fun _ => run_correct nn (by norm_num)⟩

end Kleinberg.Greedy.Arborescence

