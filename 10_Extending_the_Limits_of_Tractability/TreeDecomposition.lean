import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Chapter 10, §§10.4–10.5. Tree decompositions

Paths between bags, growth by leaf attachment, and cuts of rooted
subtrees are the three interfaces used below. Width less than w means
at most w vertices per bag. The singleton graph has width zero.
-/
namespace Kleinberg.Tractability.Decomposition

open Finset
open scoped Classical
noncomputable section

variable {V I D : Type} [DecidableEq V] {E : V → V → Prop}

/-- Only the edge coverage and coherence axioms are needed for separation.
Between u t v says the path from u to v contains t, endpoints included. -/
structure Layout (I V : Type) (E : V → V → Prop) where
  bag : I → Finset V
  between : I → I → I → Prop
  cover : ∀ x y, E x y → ∃ t, x ∈ bag t ∧ y ∈ bag t
  coherent : ∀ {i j t x}, between i t j → x ∈ bag i → x ∈ bag j → x ∈ bag t

variable (T : Layout I V E)

omit [DecidableEq V] in
/-- (10.13) Color each component of the tree minus t by a different
label and reserve none for t. A path between different colors hits t. -/
theorem remove_node (t : I) (side : I → Option D)
    (separates : ∀ a b, side a ≠ side b → T.between a t b)
    {a b : I} (diff : side a ≠ side b) {u v : V}
    (hu : u ∈ T.bag a) (hv : v ∈ T.bag b) (nu : u ∉ T.bag t) (nv : v ∉ T.bag t) :
    u ≠ v ∧ ¬ E u v := by
  constructor
  · intro eq
    subst v
    exact nu (T.coherent (separates a b diff) hu hv)
  · intro edge
    obtain ⟨z,huz,hvz⟩ := T.cover _ _ edge
    by_cases h : side a = side z
    · exact nv (T.coherent (separates b z (by grind)) hv hvz)
    · exact nu (T.coherent (separates a z h) hu huz)

/-- (10.14) Every path crossing the deleted tree edge contains both
endpoints, so the intersection alone separates the sides. -/
theorem remove_edge (x y : I) (side : I → Bool)
    (cross : ∀ a b, side a ≠ side b → T.between a x b ∧ T.between a y b)
    {a b : I} (diff : side a ≠ side b) {u v : V}
    (hu : u ∈ T.bag a) (hv : v ∈ T.bag b)
    (nu : u ∉ T.bag x ∩ T.bag y) (nv : v ∉ T.bag x ∩ T.bag y) :
    u ≠ v ∧ ¬ E u v := by
  have bridge {p q : I} {w : V} (d : side p ≠ side q) (l : w ∈ T.bag p) (r : w ∈ T.bag q) :
      w ∈ T.bag x ∩ T.bag y :=
    mem_inter.mpr ⟨T.coherent (cross p q d).1 l r, T.coherent (cross p q d).2 l r⟩
  constructor
  · intro e; subst v; exact nu (bridge diff hu hv)
  · intro edge
    obtain ⟨z,huz,hvz⟩ := T.cover _ _ edge
    by_cases h : side a = side z
    · exact nv (bridge (by grind : side b ≠ side z) hv hvz)
    · exact nu (bridge h hu huz)

/-- Construct a decomposition in parent-before-child order. A bag with
empty overlap may attach anywhere. All other overlaps must fit in a
single previous bag. The edge condition uses an undirected adjacency. -/
inductive Growth (E : V → V → Prop) (w : ℕ) : Finset V → List (Finset V) → Prop where
  | start : Growth E w ∅ []
  | add {S pieces B} : Growth E w S pieces → B.card ≤ w →
      (B ∩ S = ∅ ∨ ∃ P ∈ pieces, B ∩ S ⊆ P) →
      (∀ u ∈ B, u ∉ S → ∀ v ∈ S, E u v → v ∈ B) →
      Growth E w (S ∪ B) (B :: pieces)

variable {S B : Finset V} {pieces : List (Finset V)} {w : ℕ}

theorem Growth.cover (g : Growth E w S pieces) {x : V} (hx : x ∈ S) :
    ∃ B ∈ pieces, x ∈ B := by
  induction g with
  | start => simp at hx
  | @add U ps B _ _ _ _ ih =>
    rcases mem_union.mp hx with a | b
    · obtain ⟨P,hP,hp⟩ := ih a
      exact ⟨P, List.mem_cons_of_mem _ hP, hp⟩
    · exact ⟨B, by simp, b⟩

/-- Finite forest criterion: every nonempty induced subgraph has a vertex
of degree at most one. A connected forest is a tree. -/
def Forest (E : V → V → Prop) (S : Finset V) :=
  ∀ X ⊆ S, X.Nonempty → ∃ v ∈ X, (X.filter (fun u => u ≠ v ∧ E v u)).card ≤ 1

private theorem growth_forest (h : Growth E 2 S pieces) : Forest E S := by
  induction h with
  | start =>
    intro X sub ne
    obtain ⟨x,hx⟩ := ne
    exact False.elim (notMem_empty _ (sub hx))
  | @add U ps B g small _ edge ih =>
    intro X sub ne
    by_cases old : X ⊆ U
    · exact ih X old ne
    obtain ⟨v,hv,fresh⟩ := Finset.not_subset.mp old
    have vb := (mem_union.mp (sub hv)).resolve_left fresh
    refine ⟨v,hv,?_⟩
    have part : (X.filter fun u => u ≠ v ∧ E v u) ⊆ B.erase v := by
      intro u hu
      obtain ⟨h,neq,e⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨neq,(mem_union.mp (sub h)).elim (fun h => edge _ vb fresh _ h e) id⟩
    have := card_le_card part
    have := card_erase_add_one vb
    omega

/-- (10.15) Width at most one characterizes forests. Restricting to
connected graphs gives trees, including the one-vertex boundary case. -/
theorem width_one (E : V → V → Prop) (S : Finset V) :
    (∃ pieces, Growth E 2 S pieces) ↔ Forest E S := by
  refine ⟨fun ⟨_,g⟩ => growth_forest g, ?_⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro forest
    by_cases ne : S.Nonempty
    · obtain ⟨v,hv,leaf⟩ := forest S (Subset.rfl) ne
      let U := S.erase v
      let N := S.filter fun u => u ≠ v ∧ E v u
      have ns : N ⊆ U := by
        intro u hu
        obtain ⟨h,d,_⟩ := mem_filter.mp hu
        exact mem_erase.mpr ⟨d,h⟩
      obtain ⟨ps,g⟩ := ih U (erase_ssubset hv)
        (fun X sub => forest X (Subset.trans sub (erase_subset _ _)))
      have attach : insert v N ∩ U = ∅ ∨ ∃ P ∈ ps, insert v N ∩ U ⊆ P := by
        have sub : insert v N ∩ U ⊆ N := by
          intro u hu
          obtain ⟨l,r⟩ := mem_inter.mp hu
          exact (mem_insert.mp l).resolve_left (mem_erase.mp r).1
        by_cases nz : N.Nonempty
        · obtain ⟨u,hu⟩ := nz
          obtain ⟨P,hP,p⟩ := g.cover (ns hu)
          exact Or.inr ⟨P,hP,fun x hx => (card_le_one.mp leaf u hu x (sub hx)) ▸ p⟩
        · exact Or.inl (eq_empty_iff_forall_notMem.mpr (fun x hx => nz ⟨x,sub hx⟩))
      have grow : Growth E 2 (U ∪ insert v N) (insert v N :: ps) := by
        refine .add g ((card_insert_le _ _).trans (Nat.succ_le_succ leaf)) attach ?_
        intro u hu fresh x hx e
        have eq := (mem_insert.mp hu).resolve_right (fun m => fresh (ns m))
        subst u
        exact mem_insert_of_mem (mem_filter.mpr
          ⟨(mem_erase.mp hx).2,(mem_erase.mp hx).1,e⟩)
      have all : U ∪ insert v N = S := by
        ext u
        simp only [U, N, mem_union, mem_erase, mem_insert, mem_filter]
        grind
      rw [all] at grow
      exact ⟨_,grow⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨_,.start⟩

/-- The nonredundant growth rule demands a new vertex at each attachment.
By coherence, a bag with no new vertex is contained in its parent. -/
inductive Fresh : Finset V → List (Finset V) → Prop where
  | start : Fresh ∅ []
  | add {S ps B} : Fresh S ps → ¬ B ⊆ S → Fresh (S ∪ B) (B :: ps)

/-- (10.16) At most n pieces. -/
theorem piece_count (h : Fresh S pieces) : pieces.length ≤ S.card := by
  induction h with
  | start => simp
  | @add S ps B _ fresh ih =>
    have proper : S ⊂ S ∪ B :=
      ⟨subset_union_left, fun rev => fresh (Subset.trans subset_union_right rev)⟩
    rw [List.length_cons]
    have := card_lt_card proper
    omega

/-! ### Independent-set recurrence with a fixed parent intersection U

The child contributions are represented by their private vertices.
Adding U separately subtracts the shared weight exactly once per child.
-/

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ E x y

variable [Fintype I] (U : Finset V) (privatePart : I → Finset V)

def Feasible (E : V → V → Prop) (i : I) (A : Finset V) : Prop :=
  A ⊆ privatePart i ∧ Independent E (U ∪ A)

def Join (A : I → Finset V) := U ∪ univ.biUnion A

theorem independent_join {A : I → Finset V} (base : Independent E U)
    (cross : ∀ i j, i ≠ j → ∀ x ∈ privatePart i, ∀ y ∈ privatePart j, ¬ E x y)
    (ok : ∀ i, Feasible U privatePart E i (A i)) : Independent E (Join U A) := by
  intro x hx y hy
  rcases mem_union.mp hx with xu | xa <;> rcases mem_union.mp hy with yu | ya
  · exact base _ xu _ yu
  · obtain ⟨j,_,yj⟩ := mem_biUnion.mp ya
    exact (ok j).2 _ (mem_union_left _ xu) _ (mem_union_right _ yj)
  · obtain ⟨i,_,xi⟩ := mem_biUnion.mp xa
    exact (ok i).2 _ (mem_union_right _ xi) _ (mem_union_left _ yu)
  · obtain ⟨i,_,xi⟩ := mem_biUnion.mp xa
    obtain ⟨j,_,yj⟩ := mem_biUnion.mp ya
    by_cases d : i = j
    · subst j
      exact (ok i).2 _ (mem_union_right _ xi) _ (mem_union_right _ yj)
    exact cross i j d _ ((ok i).1 xi) _ ((ok j).1 yj)

variable (weight : V → ℕ)

def total (A : I → Finset V) := (∑ x ∈ U, weight x) + ∑ i, ∑ x ∈ A i, weight x

theorem join_weight {A : I → Finset V}
    (away : ∀ i, Disjoint U (A i))
    (different : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∑ x ∈ Join U A, weight x = total U weight A := by
  have d : Disjoint U (univ.biUnion A) := by
    refine disjoint_left.mpr ?_
    intro x hx hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (away i) hx hi
  rw [Join, sum_union d, sum_biUnion (fun i _ j _ ne => different i j ne)]
  rfl

/-- (10.17) A better private child choice would improve the global optimum. -/
theorem optimal_child [DecidableEq I] {A : I → Finset V}
    (ok : ∀ i, Feasible U privatePart E i (A i))
    (best : ∀ B, (∀ i, Feasible U privatePart E i (B i)) → total U weight B ≤ total U weight A)
    (i : I) (X : Finset V) (hx : Feasible U privatePart E i X) :
    ∑ x ∈ X, weight x ≤ ∑ x ∈ A i, weight x := by
  let B := Function.update A i X
  have good (j) : Feasible U privatePart E j (B j) := by
    by_cases e : j = i
    · simpa [B,e] using hx
    · simpa [B,e] using ok j
  have h := best B good
  unfold total at h
  rw [← sum_erase_add univ _ (mem_univ i), ← sum_erase_add univ
    (fun j => ∑ x ∈ A j, weight x) (mem_univ i)] at h
  have rest : (∑ j ∈ univ.erase i, ∑ x ∈ B j, weight x) =
      (∑ j ∈ univ.erase i, ∑ x ∈ A j, weight x) :=
    sum_congr rfl fun j hj => by simp [B,(mem_erase.mp hj).1]
  rw [rest, show B i = X by simp [B]] at h
  omega

/-- (10.18) Summing the maximizing child values gives the parent value.
Each term omits the already-counted intersection with U. -/
theorem recurrence {A : I → Finset V}
    (ok : ∀ i, Feasible U privatePart E i (A i))
    (best : ∀ i X, Feasible U privatePart E i X → (∑ x ∈ X, weight x) ≤ ∑ x ∈ A i, weight x)
    (away : ∀ i, Disjoint U (privatePart i))
    (different : ∀ i j, i ≠ j → Disjoint (privatePart i) (privatePart j)) :
    (∑ x ∈ Join U A, weight x) = total U weight A ∧
    ∀ B, (∀ i, Feasible U privatePart E i (B i)) →
      (∑ x ∈ Join U B, weight x) ≤ total U weight A := by
  have split (B) (h : ∀ i, Feasible U privatePart E i (B i)) :=
    join_weight U weight (A := B) (fun i => (away i).mono_right (h i).1)
      (fun i j ne => (different i j ne).mono (h i).1 (h j).1)
  refine ⟨split _ ok, fun B hb => ?_⟩
  rw [split _ hb]
  exact Nat.add_le_add_left (sum_le_sum (fun i _ => best i _ (hb i))) _

/-! ### Linked sets and separator certificates -/

/-- No surviving edge crosses the cut. In particular every path outside S
stays on its starting side. -/
def Cut (E : V → V → Prop) (W S : Finset V) :=
  ∀ a b, a ∉ S → b ∉ S → E a b → (a ∈ W ↔ b ∈ W)

omit [DecidableEq V] in
theorem Cut.path {W S : Finset V} (h : Cut E W S) {x y : V}
    (walk : Relation.ReflTransGen (fun a b => E a b ∧ a ∉ S ∧ b ∉ S) x y) :
    x ∈ W ↔ y ∈ W := by
  induction walk with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (h _ _ edge.2.1 edge.2.2 edge.1)

def Separable (E : V → V → Prop) (Y Z : Finset V) :=
  ∃ S W : Finset V, S.card < Y.card ∧ Cut E W S ∧ Y ⊆ W ∪ S ∧ Disjoint (Z \ S) W

def Linked (E : V → V → Prop) (X : Finset V) (k : ℕ) :=
  k ≤ X.card ∧ ∀ Y ⊆ X, ∀ Z ⊆ X, Y.card = Z.card → Y.card ≤ k → ¬ Separable E Y Z

def candidates (X : Finset V) (k : ℕ) :=
  (X.powerset ×ˢ X.powerset).filter (fun p => p.1.card = p.2.card ∧ p.1.card ≤ k)

def witnesses (X : Finset V) (k : ℕ) (oracle : Finset V → Finset V → Bool) :=
  (candidates X k).filter (fun p => oracle p.1 p.2)

variable {X Y Z W : Finset V} {k : ℕ}

omit [DecidableEq V] in
theorem pair_count (X : Finset V) (k : ℕ) : (candidates X k).card ≤ 4 ^ X.card := by
  unfold candidates
  apply (card_filter_le _ _).trans
  rw [card_product, card_powerset, ← mul_pow]
  exact le_rfl

/-- (10.19) The separation oracle can be supplied by vertex-capacitated
flow. A failed test provides both subsets and a cut witness. -/
theorem linked_test (hk : k ≤ X.card) (oracle : Finset V → Finset V → Bool)
    (correct : ∀ Y Z, oracle Y Z = true ↔ Separable E Y Z) :
    (witnesses X k oracle = ∅ ↔ Linked E X k) ∧
    (¬ Linked E X k → ∃ p ∈ witnesses X k oracle, Separable E p.1 p.2) := by
  have mem (Y Z) : (Y,Z) ∈ witnesses X k oracle ↔
      ((Y ⊆ X ∧ Z ⊆ X) ∧ Y.card = Z.card ∧ Y.card ≤ k) ∧ Separable E Y Z := by
    simp only [witnesses, candidates, mem_filter, mem_product, mem_powerset, correct]
  have iff : witnesses X k oracle = ∅ ↔ Linked E X k := by
    constructor
    · intro empty
      refine ⟨hk,fun Y y Z z h l s => ?_⟩
      have m := (mem Y Z).mpr ⟨⟨⟨y,z⟩,h,l⟩,s⟩
      simp [empty] at m
    · intro h
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨Y,Z⟩ m
      obtain ⟨⟨⟨y,z⟩,eq,l⟩,s⟩ := (mem Y Z).mp m
      exact h.2 Y y Z z eq l s
  refine ⟨iff,fun h => ?_⟩
  obtain ⟨⟨Y,Z⟩,m⟩ := nonempty_iff_ne_empty.mpr (mt iff.mp h)
  exact ⟨_,m,((mem Y Z).mp m).2⟩

omit [DecidableEq V] in
theorem oracle_work (X : Finset V) (k m : ℕ) (cost : Finset V × Finset V → ℕ)
    (unitFlow : ∀ p ∈ candidates X k, cost p ≤ k * m) :
    (∑ p ∈ candidates X k, cost p) ≤ 4 ^ X.card * k * m := by
  rw [mul_assoc]
  exact (sum_le_card_nsmul _ _ _ unitFlow).trans (by
    simp only [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (pair_count X k))

private theorem no_cut {q : ℕ} (h : Linked E X k) (small : q ≤ k)
    (cut : Cut E W S) (sep : S.card < q) (lhs : q ≤ (X ∩ W).card)
    (rhs : q ≤ (X \ W).card) : False := by
  obtain ⟨Y,y,ye⟩ := exists_subset_card_eq lhs
  obtain ⟨Z,z,ze⟩ := exists_subset_card_eq rhs
  apply h.2 Y (y.trans inter_subset_left) Z (z.trans sdiff_subset) (ye.trans ze.symm)
    (by omega)
  exact ⟨S,W,by omega,cut, (y.trans inter_subset_right).trans subset_union_left,
    disjoint_left.mpr fun _ l => (mem_sdiff.mp (z (mem_sdiff.mp l).1)).2⟩

omit [Fintype I] in
private theorem gather [DecidableEq I] (R : I → Finset V) (A : Finset I)
    (low : ∀ i ∈ A, (X ∩ R i).card < w) (big : w < (X ∩ A.biUnion R).card) :
    ∃ B ⊆ A, w < (X ∩ B.biUnion R).card ∧ (X ∩ B.biUnion R).card < 2 * w := by
  induction A using Finset.induction_on with
  | empty => simp at big
  | @insert a A _ ih =>
    by_cases large : w < (X ∩ A.biUnion R).card
    · obtain ⟨B,hb,b⟩ := ih (fun i hi => low i (mem_insert_of_mem hi)) large
      exact ⟨B,hb.trans (subset_insert _ _),b⟩
    refine ⟨_,Subset.rfl,big,?_⟩
    rw [biUnion_insert, inter_union_distrib_left]
    have := low a (mem_insert_self _ _)
    have := card_union_le (X ∩ R a) (X ∩ A.biUnion R)
    omega

/-- The properties of a rooted decomposition used by the obstruction
proof. The children have smaller rank (e.g. subtree size). The two cut
conditions express node and edge separation (10.13–14). -/
structure Rooted (I V : Type) [DecidableEq V] (E : V → V → Prop) (w : ℕ) (X : Finset V) where
  root : I
  rank : I → ℕ
  bag : I → Finset V
  region : I → Finset V
  children : I → Finset I
  all : X ⊆ region root
  small : ∀ i, (bag i).card ≤ w
  cover : ∀ i, region i ⊆ bag i ∪ (children i).biUnion region
  desc : ∀ i j, j ∈ children i → rank j < rank i
  edge : ∀ i j, j ∈ children i → ∃ S, S.card < w ∧ Cut E (region j) S
  node : ∀ i A, A ⊆ children i → Cut E (A.biUnion region) (bag i)

/-- (10.20) A linked set rules out a nonredundant rooted decomposition
of width less than w. -/
theorem obstruction (hw : 0 < w) (size : 3 * w ≤ X.card)
    (linked : Linked E X (w + 1)) (R : Rooted I V E w X) : False := by
  let heavy := univ.filter (fun i => 2 * w < (X ∩ R.region i).card)
  have ne : heavy.Nonempty := by
    refine ⟨R.root,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [inter_eq_left.mpr R.all]
    omega
  obtain ⟨i,hi,least⟩ := exists_min_image heavy R.rank ne
  have rich := (mem_filter.mp hi).2
  have low (j) (hj : j ∈ R.children i) : (X ∩ R.region j).card < w := by
    have le : (X ∩ R.region j).card ≤ 2*w := le_of_not_gt fun h =>
      (R.desc i j hj).not_ge (least j (mem_filter.mpr ⟨mem_univ j,h⟩))
    obtain ⟨S,hs,hc⟩ := R.edge i j hj
    have := card_sdiff_add_card_inter X (R.region j)
    exact lt_of_not_ge (fun h => no_cut linked (Nat.le_succ _) hc hs h (by omega))
  have big : w < (X ∩ (R.children i).biUnion R.region).card := by
    have count := card_le_card (inter_subset_inter (Subset.rfl : X ⊆ X) (R.cover i))
    rw [inter_union_distrib_left] at count
    have := count.trans (card_union_le _ _)
    have := (card_le_card (inter_subset_right (s₁ := X) (s₂ := R.bag i))).trans (R.small i)
    omega
  obtain ⟨B,hb,a,b⟩ := gather R.region _ low big
  have := card_sdiff_add_card_inter X (B.biUnion R.region)
  exact no_cut linked le_rfl (R.node i B hb) (Nat.lt_succ_of_le (R.small i)) a (by omega)

/-! ### A second obstruction proof directly for Growth

Peel the newest bag. Previously discarded regions can be merged into
one region whose external neighborhood fits in the parent. The regions
need not be disjoint. This handles redundant bags as well.
-/

theorem Growth.inside (g : Growth E w S pieces) (h : B ∈ pieces) : B ⊆ S := by
  induction g with
  | start => simp at h
  | @add U ps A _ _ _ _ ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact subset_union_right
    · exact (ih m).trans subset_union_left

def Bordered (E : V → V → Prop) (D P : Finset V) :=
  ∀ x ∈ D, ∀ y, E x y → y ∉ D → y ∈ P

omit [DecidableEq V] in
theorem Bordered.cut (sym : ∀ a b, E a b → E b a) (h : Bordered E W S) : Cut E W S := by
  intro a b na nb e
  exact ⟨fun x => by_contra (fun y => nb (h _ x _ e y)),
    fun y => by_contra (fun x => na (h _ y _ (sym _ _ e) x))⟩

private theorem border_union (D : Finset (Finset V)) (h : ∀ A ∈ D, Bordered E A S) :
    Bordered E (D.biUnion id) S := by
  intro x hx y e ny
  obtain ⟨A,m,a⟩ := mem_biUnion.mp hx
  exact h A m x a y e fun t => ny (mem_biUnion.mpr ⟨A,m,t⟩)

private theorem few_blocks (sym : ∀ a b, E a b → E b a)
    (size : 3*w ≤ X.card) (linked : Linked E X (w+1))
    (small : S.card ≤ w) (D : Finset (Finset V))
    (h : ∀ A ∈ D, Bordered E A S ∧ (X ∩ A).card < w) :
    (X ∩ D.biUnion id).card ≤ w := by
  by_contra! large
  obtain ⟨A,sub,lo,hi⟩ := gather id D (fun B m => (h B m).2) large
  have cut := (border_union A (fun B m => (h B (sub m)).1)).cut sym
  have := card_sdiff_add_card_inter X (A.biUnion id)
  exact no_cut linked le_rfl cut (Nat.lt_succ_of_le small) lo (by omega)

variable [Fintype V]

private def Peeled (E : V → V → Prop) (X : Finset V) (w : ℕ)
    (S : Finset V) (pieces : List (Finset V)) :=
  ∀ x ∉ S, ∃ D P : Finset V, x ∈ D ∧ Disjoint D S ∧ (X ∩ D).card < w ∧
    (P = ∅ ∨ P ∈ pieces) ∧ Bordered E D P

omit [Fintype V] in
private theorem promote_border {P A : Finset V} {ps : List (Finset V)}
    (attach : A ∩ S = ∅ ∨ ∃ Q ∈ ps, A ∩ S ⊆ Q)
    (border : Bordered E B P) (sub : P ⊆ A ∩ S) :
    ∃ Q, (Q = ∅ ∨ Q ∈ ps) ∧ Bordered E B Q := by
  rcases attach with z | ⟨Q,hq,s⟩
  · rw [z] at sub
    exact ⟨∅,Or.inl rfl,fun x a y e n => sub (border _ a _ e n)⟩
  · exact ⟨Q,Or.inr hq,fun x a y e n => s (sub (border _ a _ e n))⟩

private theorem peel (sym : ∀ a b, E a b → E b a) (size : 3*w ≤ X.card)
    (linked : Linked E X (w+1)) (g : Growth E w S pieces) (small : B.card ≤ w)
    (attach : B ∩ S = ∅ ∨ ∃ P ∈ pieces, B ∩ S ⊆ P)
    (edge : ∀ u ∈ B, u ∉ S → ∀ v ∈ S, E u v → v ∈ B)
    (prev : Peeled E X w (S ∪ B) (B :: pieces)) : Peeled E X w S pieces := by
  by_cases old : B ⊆ S
  · intro x nx
    obtain ⟨D,P,a,d,lo,p,h⟩ := prev x (fun m => nx ((mem_union.mp m).elim id (fun t => old t)))
    have promote : ∃ Q, (Q = ∅ ∨ Q ∈ pieces) ∧ Bordered E D Q := by
      rcases p with z | p
      · exact ⟨P,Or.inl z,h⟩
      rcases List.mem_cons.mp p with rfl | p
      · exact promote_border attach h (subset_inter Subset.rfl old)
      · exact ⟨P,Or.inr p,h⟩
    obtain ⟨Q,q⟩ := promote
    exact ⟨D,Q,a,d.mono_right subset_union_left,lo,q⟩
  let A := univ.filter (fun D : Finset V =>
    Disjoint D (S ∪ B) ∧ Bordered E D B ∧ (X ∩ D).card < w)
  let W := A.biUnion id
  have attr {D} (m : D ∈ A) := (mem_filter.mp m).2
  have few : (X ∩ W).card ≤ w :=
    few_blocks sym size linked small A (fun _ m => (attr m).2)
  have bd : Bordered E W B := border_union A (fun _ m => (attr m).2.1)
  have away : Disjoint W (S ∪ B) := by
    refine disjoint_left.mpr ?_
    intro x h
    obtain ⟨D,m,d⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (attr m).1 d
  let N := (B \ S) ∪ W
  have dis : Disjoint N S := by
    refine disjoint_left.mpr ?_
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp h).2
    · exact disjoint_left.mp (away.mono_right subset_union_left) h
  have bound : Bordered E N (B ∩ S) := by
    intro x hx y e ny
    have leave (by' : y ∈ B) : y ∈ B ∩ S := by
      exact mem_inter.mpr ⟨by',by_contra fun t => ny (mem_union_left _ (mem_sdiff.mpr ⟨by',t⟩))⟩
    rcases mem_union.mp hx with h | h
    · obtain ⟨xb,xs⟩ := mem_sdiff.mp h
      by_cases m : y ∈ S ∪ B
      · rcases mem_union.mp m with a | b
        · exact leave (edge x xb xs _ a e)
        · exact leave b
      obtain ⟨D,P,a,d,lo,p,hD⟩ := prev y m
      have xp := hD _ a x (sym _ _ e) (fun u => disjoint_left.mp d u (mem_union_right _ xb))
      rcases p with rfl | p
      · simp at xp
      rcases List.mem_cons.mp p with rfl | p
      · have mD : D ∈ A := mem_filter.mpr ⟨mem_univ _,d,hD,lo⟩
        exact (ny (mem_union_right _ (mem_biUnion.mpr ⟨D,mD,a⟩))).elim
      · exact (xs (g.inside p xp)).elim
    · exact leave (bd _ h _ e fun hy => ny (mem_union_right _ hy))
  have smallSep : (B ∩ S).card < w := by
    have strict : B ∩ S ⊂ B := ⟨inter_subset_left,fun rev => old (rev.trans inter_subset_right)⟩
    exact (card_lt_card strict).trans_le small
  have low : (X ∩ N).card < w := by
    have two : (X ∩ N).card ≤ 2*w := by
      unfold N
      rw [inter_union_distrib_left]
      have := card_union_le (X ∩ (B \ S)) (X ∩ W)
      have := (card_le_card (inter_subset_right (s₁ := X) (s₂ := B \ S))).trans
        ((card_le_card sdiff_subset).trans small)
      omega
    have := card_sdiff_add_card_inter X N
    exact lt_of_not_ge (fun h => no_cut linked (Nat.le_succ _) (bound.cut sym) smallSep h (by omega))
  intro x nx
  by_cases inN : x ∈ N
  · obtain ⟨P,p,h⟩ := promote_border attach bound Subset.rfl
    exact ⟨N,P,inN,dis,low,p,h⟩
  have outside : x ∉ S ∪ B := by
    intro m
    exact inN (mem_union_left _ (mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left nx,nx⟩))
  obtain ⟨D,P,a,d,lo,p,h⟩ := prev x outside
  refine ⟨D,P,a,d.mono_right subset_union_left,lo,?_,h⟩
  rcases p with z | p
  · exact Or.inl z
  rcases List.mem_cons.mp p with rfl | p
  · have mD : D ∈ A := mem_filter.mpr ⟨mem_univ _,d,h,lo⟩
    exact (inN (mem_union_right _ (mem_biUnion.mpr ⟨D,mD,a⟩))).elim
  · exact Or.inr p

/-- (10.20) In the same finite growth representation used for (10.15)
this needs no hypotheses on subtrees or irredundancy. -/
theorem no_narrow_growth (sym : ∀ a b, E a b → E b a) (hw : 0 < w)
    (size : 3*w ≤ X.card) (linked : Linked E X (w+1)) :
    ¬ ∃ ps, Growth E w univ ps := by
  have impossible {U ps} (g : Growth E w U ps) (p : Peeled E X w U ps) : False := by
    induction g with
    | start =>
      let A := univ.filter (fun D : Finset V => Bordered E D ∅ ∧ (X ∩ D).card < w)
      have cover : X ⊆ A.biUnion id := by
        intro x _
        obtain ⟨D,P,a,_,lo,m,h⟩ := p x (notMem_empty _)
        have eq : P = ∅ := by simpa using m
        subst P
        exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_univ _,h,lo⟩,a⟩
      have le := few_blocks sym size linked (by simp : (∅ : Finset V).card ≤ w)
        A (fun _ m => (mem_filter.mp m).2)
      rw [inter_eq_left.mpr cover] at le
      omega
    | add g small attach edge ih => exact ih (peel sym size linked g small attach edge p)
  rintro ⟨_,g⟩
  exact impossible g fun x nx => (nx (mem_univ x)).elim

/-! ### Constructing a decomposition, (10.21) -/

/-- A component cannot straddle a cut whose separator misses it. This
cut-based connectedness predicate also allows the empty set. -/
def Connected (E : V → V → Prop) (C : Finset V) :=
  ∀ W S : Finset V, Cut E W S → Disjoint C S →
    ∀ x ∈ C, ∀ y ∈ C, (x ∈ W ↔ y ∈ W)

def boundary (E : V → V → Prop) (U C : Finset V) :=
  U.filter fun y => ∃ x ∈ C, E x y

variable {C D : Finset V}

omit [Fintype V] [DecidableEq V] in
private theorem same_side (conn : Connected E C) (cut : Cut E W S)
    (miss : Disjoint C S) (y z : V) (hy : y ∈ boundary E U C)
    (hz : z ∈ boundary E U C) (ny : y ∉ S) (nz : z ∉ S) :
    y ∈ W ↔ z ∈ W := by
  obtain ⟨_,x,hx,e⟩ := mem_filter.mp hy
  obtain ⟨_,a,ha,f⟩ := mem_filter.mp hz
  exact (cut _ _ (disjoint_left.mp miss hx) ny e).symm.trans
    ((conn _ _ cut miss _ hx _ ha).trans (cut _ _ (disjoint_left.mp miss ha) nz f))

omit [Fintype V] in
private theorem separate_boundary (conn : Connected E C) (cut : Cut E W S)
    (miss : Disjoint C S) (left : Y ⊆ W ∪ S) (right : Disjoint (Z \ S) W) :
    Disjoint (boundary E U C) (Y \ S) ∨ Disjoint (boundary E U C) (Z \ S) := by
  by_cases d : Disjoint (boundary E U C) (Y \ S)
  · exact Or.inl d
  obtain ⟨y,hy,a⟩ := not_disjoint_iff.mp d
  obtain ⟨ly,ny⟩ := mem_sdiff.mp a
  refine Or.inr (disjoint_left.mpr ?_)
  intro z hz b
  exact disjoint_left.mp right b
    ((same_side U conn cut miss y z hy hz ny (mem_sdiff.mp b).2).mp
      ((mem_union.mp (left ly)).resolve_right ny))

omit [Fintype V] in
private theorem hits_component (conn : Connected E C) (cut : Cut E W S)
    (left : Y ⊆ W ∪ S) (right : Disjoint (Z \ S) W)
    (y : Y ⊆ boundary E U C) (z : Z ⊆ boundary E U C)
    (sy : S.card < Y.card) (sz : S.card < Z.card) :
    (S ∩ C).Nonempty := by
  by_contra empty
  have miss : Disjoint C S := disjoint_left.mpr fun x a b => empty ⟨x,mem_inter.mpr ⟨b,a⟩⟩
  have impossible (A : Finset V) (h : A ⊆ boundary E U C) (size : S.card < A.card)
      (d : Disjoint (boundary E U C) (A \ S)) : False := by
    have sub : A ⊆ S := by
      intro x hx
      exact by_contra fun nx => disjoint_left.mp d (h hx) (mem_sdiff.mpr ⟨hx,nx⟩)
    exact size.not_ge (card_le_card sub)
  exact (separate_boundary U conn cut miss left right).elim (impossible Y y sy) (impossible Z z sz)

omit [Fintype V] in
private theorem next_size (size : X.card ≤ 3*w) (sub : B ⊆ X ∪ (S ∩ C))
    (y : Y ⊆ X) (sy : S.card < Y.card) (d : Disjoint B (Y \ S)) :
    B.card ≤ 3*w := by
  have incl : B ⊆ (X \ Y) ∪ S := by
    intro x h
    by_cases inS : x ∈ S
    · exact mem_union_right _ inS
    have inX := (mem_union.mp (sub h)).resolve_right (fun m => inS (mem_inter.mp m).1)
    exact mem_union_left _ (mem_sdiff.mpr ⟨inX,fun m =>
      disjoint_left.mp d h (mem_sdiff.mpr ⟨m,inS⟩)⟩)
  have := (card_le_card incl).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card y
  omega

omit [Fintype V] in
/-- If the boundary is not an obstruction, a nonempty subset of at
most w new vertices suffices to keep every residual boundary small. -/
theorem choose_step (hw : 0 < w) (conn : Connected E C) (ne : C.Nonempty)
    (x : X = boundary E U C) (size : X.card ≤ 3*w)
    (ok : X.card = 3*w → ¬ Linked E X (w+1)) :
    ∃ D ⊆ C, D.Nonempty ∧ D.card ≤ w ∧
      ∀ L ⊆ C, Connected E L → Disjoint L D → (boundary E (X ∪ D) L).card ≤ 3*w := by
  by_cases full : X.card = 3*w
  · have no := ok full
    unfold Linked at no
    push Not at no
    obtain ⟨Y,y,Z,z,eq,le,S,W,sy,cut,left,right⟩ := no (by omega)
    have sz : S.card < Z.card := by omega
    have hits := hits_component U conn cut left right (x ▸ y) (x ▸ z) sy sz
    refine ⟨S ∩ C,inter_subset_right,hits,
      (card_le_card inter_subset_left).trans (by omega),?_⟩
    intro L sub cl d
    have miss : Disjoint L S :=
      disjoint_left.mpr fun _ l s => disjoint_left.mp d l (mem_inter.mpr ⟨s,sub l⟩)
    have sub' : boundary E (X ∪ (S ∩ C)) L ⊆ X ∪ (S ∩ C) := filter_subset _ _
    exact (separate_boundary _ cl cut miss left right).elim
      (next_size size sub' y sy) (next_size size sub' z sz)
  · obtain ⟨v,hv⟩ := ne
    refine ⟨{v},singleton_subset_iff.mpr hv,singleton_nonempty _,by simpa using hw,?_⟩
    intro L _ _ _
    have sub : boundary E (X ∪ {v}) L ⊆ X ∪ {v} := filter_subset _ _
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_singleton] at this
    omega

omit [Fintype V] in
private theorem connect_merge (a : Connected E C) (b : Connected E D)
    {x y : V} (hx : x ∈ C) (hy : y ∈ D) (edge : x = y ∨ E y x) : Connected E (C ∪ D) := by
  intro W S cut miss
  have c := miss.mono_left (subset_union_left (s₂ := D))
  have d := miss.mono_left (subset_union_right (s₁ := C))
  have same : y ∈ W ↔ x ∈ W := by
    rcases edge with rfl | e
    · rfl
    · exact cut _ _ (disjoint_left.mp d hy) (disjoint_left.mp c hx) e
  have all (z) (m : z ∈ C ∪ D) : z ∈ W ↔ x ∈ W :=
    (mem_union.mp m).elim (fun h => a W S cut c _ h _ hx)
      (fun h => (b W S cut d _ h _ hy).trans same)
  exact fun u hu v hv => (all u hu).trans (all v hv).symm

/-- Maximal connected component in the uncovered part. -/
private theorem maximal_component (more : U ≠ (univ : Finset V)) (E : V → V → Prop) :
    ∃ C : Finset V, Connected E C ∧ C.Nonempty ∧ Disjoint C U ∧
      ∀ L, Connected E L → Disjoint L U →
        (∃ x ∈ C, ∃ y ∈ L, x = y ∨ E y x) → L ⊆ C := by
  have missing : ¬ (univ : Finset V) ⊆ U := fun sub => more (Subset.antisymm (subset_univ _) sub)
  obtain ⟨v,_,nv⟩ := Finset.not_subset.mp missing
  let choices := univ.filter (fun C : Finset V => Connected E C ∧ C.Nonempty ∧ Disjoint C U)
  have ne : choices.Nonempty := by
    refine ⟨{v},mem_filter.mpr ⟨mem_univ _,?_,singleton_nonempty _,by simp [nv]⟩⟩
    intro W S _ _ x hx y hy
    simp only [mem_singleton] at hx hy
    rw [hx,hy]
  obtain ⟨C,m,big⟩ := exists_max_image choices card ne
  obtain ⟨c,n,d⟩ := (mem_filter.mp m).2
  refine ⟨C,c,n,d,?_⟩
  rintro L l e ⟨x,hx,y,hy,adj⟩
  have m' : C ∪ L ∈ choices := mem_filter.mpr
    ⟨mem_univ _,connect_merge c l hx hy adj,⟨x,mem_union_left _ hx⟩,disjoint_union_left.mpr ⟨d,e⟩⟩
  have eq := eq_of_subset_of_card_le subset_union_left (big _ m')
  exact fun _ h => eq.symm ▸ (mem_union_right C h)

def Invariant (E : V → V → Prop) (w : ℕ) (U : Finset V) (ps : List (Finset V)) :=
  ∀ C, Connected E C → Disjoint C U →
    (boundary E U C).card ≤ 3*w ∧
    (boundary E U C = ∅ ∨ ∃ P ∈ ps, boundary E U C ⊆ P)

omit [Fintype V] in
private theorem extend_invariant (inv : Invariant E w U pieces)
    (maxi : ∀ L, Connected E L → Disjoint L U →
        (∃ x ∈ C, ∃ y ∈ L, x = y ∨ E y x) → L ⊆ C)
    (x : X = boundary E U C) (inside : D ⊆ C)
    (step : ∀ L ⊆ C, Connected E L → Disjoint L D → (boundary E (X ∪ D) L).card ≤ 3*w) :
    Invariant E w (U ∪ (X ∪ D)) ((X ∪ D) :: pieces) := by
  intro L l d
  have du := d.mono_right subset_union_left
  have dd := d.mono_right (subset_union_right.trans subset_union_right : D ⊆ U ∪ (X ∪ D))
  by_cases hit : L ⊆ C
  · have sub : boundary E (U ∪ (X ∪ D)) L ⊆ boundary E (X ∪ D) L := by
      intro v hv
      obtain ⟨m,u,a,e⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨?_,u,a,e⟩
      rcases mem_union.mp m with old | new
      · exact mem_union_left _ (x.symm ▸ mem_filter.mpr ⟨old,u,hit a,e⟩)
      · exact new
    exact ⟨(card_le_card sub).trans (step L hit l dd),Or.inr
      ⟨_,List.mem_cons_self,sub.trans (filter_subset _ _)⟩⟩
  · have sub : boundary E (U ∪ (X ∪ D)) L ⊆ boundary E U L := by
      intro v hv
      obtain ⟨m,u,a,e⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨?_,u,a,e⟩
      rcases mem_union.mp m with old | new
      · exact old
      rcases mem_union.mp new with old | new
      · rw [x] at old
        exact (mem_filter.mp old).1
      · exact (hit (maxi L l du ⟨v,inside new,u,a,Or.inr e⟩)).elim
    obtain ⟨size,attach⟩ := inv L l du
    refine ⟨(card_le_card sub).trans size,?_⟩
    rcases attach with z | ⟨P,hP,p⟩
    · exact Or.inl (Subset.antisymm (z ▸ sub) (empty_subset _))
    · exact Or.inr ⟨P,List.mem_cons_of_mem _ hP,sub.trans p⟩

/-- The cut and path formulations of separability agree. The reverse
implication uses all vertices reachable from surviving members of Y. -/
theorem separable_iff_paths (sym : ∀ a b, E a b → E b a) :
    Separable E Y Z ↔ ∃ S : Finset V, S.card < Y.card ∧
      ∀ a ∈ Y \ S, ∀ b ∈ Z \ S,
        ¬ Relation.ReflTransGen (fun u v => E u v ∧ u ∉ S ∧ v ∉ S) a b := by
  constructor
  · rintro ⟨S,W,small,cut,left,right⟩
    refine ⟨S,small,fun a ha b hb walk => ?_⟩
    obtain ⟨ya,na⟩ := mem_sdiff.mp ha
    exact disjoint_left.mp right hb ((cut.path walk).mp ((mem_union.mp (left ya)).resolve_right na))
  · rintro ⟨S,small,stop⟩
    let W := univ.filter (fun b => ∃ a ∈ Y \ S,
      Relation.ReflTransGen (fun u v => E u v ∧ u ∉ S ∧ v ∉ S) a b)
    have extend (u v) (nu : u ∉ S) (nv : v ∉ S) (e : E u v) (h : u ∈ W) : v ∈ W := by
      obtain ⟨a,ha,walk⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,a,ha,walk.tail ⟨e,nu,nv⟩⟩
    refine ⟨S,W,small,fun u v nu nv e => ⟨extend u v nu nv e,extend v u nv nu (sym u v e)⟩,
      ?_,disjoint_left.mpr ?_⟩
    · intro a ha
      by_cases m : a ∈ S
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a,mem_sdiff.mpr ⟨ha,m⟩,.refl⟩)
    · intro b hb h
      obtain ⟨a,ha,walk⟩ := (mem_filter.mp h).2
      exact stop _ ha _ hb walk

/-- An outcome carries a small certifying set in the negative case. -/
def Outcome (E : V → V → Prop) (w : ℕ) :=
  (∃ ps, Growth E (4*w) univ ps ∧ Fresh univ ps) ∨
  (∃ X, X.card = 3*w ∧ Linked E X (w+1))

/-- Each nonterminal iteration absorbs at least one uncovered vertex.
The induction parameter bounds the number of remaining iterations. -/
theorem construct (hw : 0 < w) (fuel : ℕ) (g : Growth E (4*w) U pieces)
    (fresh : Fresh U pieces) (inv : Invariant E w U pieces)
    (left : Fintype.card V ≤ U.card + fuel) : Outcome E w := by
  induction fuel generalizing U pieces with
  | zero =>
    have eq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using left)
    subst U
    exact Or.inl ⟨_,g,fresh⟩
  | succ fuel ih =>
    by_cases done : U = univ
    · subst U
      exact Or.inl ⟨_,g,fresh⟩
    obtain ⟨C,c,ne,d,maxi⟩ := maximal_component U done E
    obtain ⟨small,attach⟩ := inv C c d
    let X := boundary E U C
    by_cases stop : X.card = 3*w ∧ Linked E X (w+1)
    · exact Or.inr ⟨X,stop⟩
    obtain ⟨D,inside,nonempty,low,step⟩ := choose_step U hw c ne (rfl : X = boundary E U C)
      small (fun h l => stop ⟨h,l⟩)
    have notSub : ¬ X ∪ D ⊆ U := by
      obtain ⟨v,hv⟩ := nonempty
      exact fun sub => disjoint_left.mp d (inside hv) (sub (mem_union_right _ hv))
    have overlap : (X ∪ D) ∩ U = X := by
      ext v
      constructor
      · intro h
        obtain ⟨m,a⟩ := mem_inter.mp h
        exact (mem_union.mp m).resolve_right (fun b => disjoint_left.mp d (inside b) a)
      · intro h
        exact mem_inter.mpr ⟨mem_union_left _ h,(mem_filter.mp h).1⟩
    have grow : Growth E (4*w) (U ∪ (X ∪ D)) ((X ∪ D) :: pieces) := by
      apply Growth.add g
      · have := card_union_le X D
        change X.card ≤ 3*w at small
        omega
      · rw [overlap]
        exact attach
      · intro u hu nu v hv e
        have m := (mem_union.mp hu).resolve_left (fun h => nu (mem_filter.mp h).1)
        exact mem_union_left _ (mem_filter.mpr ⟨hv,u,inside m,e⟩)
    refine ih _ grow (.add fresh notSub) (extend_invariant U inv maxi rfl inside step) ?_
    have lt := card_lt_card (show U ⊂ U ∪ (X ∪ D) from
      ⟨subset_union_left,fun rev => notSub (subset_union_right.trans rev)⟩)
    omega

/-- (10.21) A decomposition of width below 4w with at most n bags,
or a proof that no decomposition of width below w exists. -/
theorem decomposition_or_obstruction (sym : ∀ a b, E a b → E b a) (hw : 0 < w) :
    (∃ ps, Growth E (4*w) univ ps ∧ ps.length ≤ Fintype.card V) ∨
    ¬ (∃ ps, Growth E w univ ps) := by
  have inv : Invariant E w ∅ [] := by simp [Invariant,boundary]
  have result := construct ∅ hw (Fintype.card V) (pieces := []) .start .start inv (by simp)
  rcases result with ⟨ps,g,f⟩ | ⟨X,n,l⟩
  · exact Or.inl ⟨ps,g,by simpa using piece_count f⟩
  · exact Or.inr (no_narrow_growth sym hw n.ge l)

omit [DecidableEq V] [Fintype I] in
/-- Total flow work under the per-pair bound of (10.19). There are
at most n nonterminal iterations and all test sets have size 3w. -/
theorem construction_work (m : ℕ) (tested : Finset I) (xs : I → Finset V)
    (cost : I → Finset V × Finset V → ℕ) (iterations : tested.card ≤ Fintype.card V)
    (sizes : ∀ i ∈ tested, (xs i).card = 3*w)
    (unitFlow : ∀ i ∈ tested, ∀ p ∈ candidates (xs i) (w+1), cost i p ≤ (w+1)*m) :
    (∑ i ∈ tested, ∑ p ∈ candidates (xs i) (w+1), cost i p) ≤
      4^(3*w) * (w+1) * m * Fintype.card V := by
  have le (i) (hi : i ∈ tested) :
      (∑ p ∈ candidates (xs i) (w+1), cost i p) ≤ 4^(3*w)*(w+1)*m := by
    simpa [sizes i hi] using oracle_work (xs i) (w+1) m (cost i) (unitFlow i hi)
  apply (sum_le_card_nsmul tested _ _ le).trans
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ iterations

end
end Kleinberg.Tractability.Decomposition

namespace Kleinberg.Tractability.Decomposition.Tables
open Finset
open scoped Classical
noncomputable section

/-! ### Explicit child states for (10.17–18)

The region G is the union of a bag B with all child regions Rᵢ. The
child bag bᵢ contains every vertex shared by B and Rᵢ. A table entry
is used only at an independent state. -/
variable {V I : Type} [DecidableEq V] {E : V → V → Prop}
    {B U G R b X Y W : Finset V} (weight : V → ℕ)

def score (S : Finset V) := ∑ x ∈ S, weight x

def states (E : V → V → Prop) (G B U : Finset V) :=
  G.powerset.filter fun S => Independent E S ∧ S ∩ B = U

def value (E : V → V → Prop) (G B U : Finset V) :=
  (states E G B U).sup (score weight)

theorem mem_states : X ∈ states E G B U ↔ X ⊆ G ∧ Independent E X ∧ X ∩ B = U := by
  simp only [states,mem_filter,mem_powerset]

def compatible (E : V → V → Prop) (B U b : Finset V) :=
  b.powerset.filter fun W => Independent E W ∧ W ∩ B = U ∩ b

omit [DecidableEq V] in
theorem independent_subset (ind : Independent E X) (sub : Y ⊆ X) : Independent E Y :=
  fun _ x _ y => ind _ (sub x) _ (sub y)

private theorem child_intersection (x : X ∩ B = U)
    (shared : R ∩ B ⊆ b) (inside : b ⊆ R) : X ∩ R ∩ B = U ∩ b := by
  subst U
  ext v
  simp only [mem_inter]
  exact ⟨fun ⟨⟨a,r⟩,c⟩ => ⟨⟨a,c⟩,shared (mem_inter.mpr ⟨r,c⟩)⟩,
    fun ⟨⟨a,c⟩,d⟩ => ⟨⟨a,inside d⟩,c⟩⟩

/-- Replace a whole child solution, keeping the parent state fixed. -/
theorem exchange (x : X ∈ states E G B U) (y : Y ∈ states E R B (U ∩ b))
    (sub : R ⊆ G) (shared : R ∩ B ⊆ b) (inside : b ⊆ R)
    (cut : Cut E R (b ∩ B)) : (X \ R) ∪ Y ∈ states E G B U := by
  obtain ⟨xg,xi,xu⟩ := mem_states.mp x
  obtain ⟨yr,yi,yu⟩ := mem_states.mp y
  have far {a} (h : a ∈ X \ R) : a ∉ b ∩ B :=
    fun m => (mem_sdiff.mp h).2 (inside (mem_inter.mp m).1)
  have old {a} (h : a ∈ Y) (m : a ∈ b ∩ B) : a ∈ X := by
    have l : a ∈ Y ∩ B := mem_inter.mpr ⟨h,(mem_inter.mp m).2⟩
    rw [yu,← xu] at l
    exact (mem_inter.mp (mem_inter.mp l).1).1
  refine mem_states.mpr ⟨union_subset (sdiff_subset.trans xg) (yr.trans sub),?_,?_⟩
  · intro a ha c hc e
    rcases mem_union.mp ha with h | h <;> rcases mem_union.mp hc with d | d
    · exact xi _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp d).1 e
    · by_cases m : c ∈ b ∩ B
      · exact xi _ (mem_sdiff.mp h).1 _ (old d m) e
      · exact (mem_sdiff.mp h).2 ((cut _ _ (far h) m e).mpr (yr d))
    · by_cases m : a ∈ b ∩ B
      · exact xi _ (old h m) _ (mem_sdiff.mp d).1 e
      · exact (mem_sdiff.mp d).2 ((cut _ _ m (far d) e).mp (yr h))
    · exact yi _ h _ d e
  · have eq := child_intersection xu shared inside
    rw [union_inter_distrib_right,yu,← eq,← xu]
    ext a
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto

/-- (10.17) The actual restriction X ∩ R attains the optimal child
value subject to its prescribed intersection with the parent bag. -/
theorem child_optimum (x : X ∈ states E G B U) (opt : value weight E G B U = score weight X)
    (sub : R ⊆ G) (shared : R ∩ B ⊆ b) (inside : b ⊆ R)
    (cut : Cut E R (b ∩ B)) :
    X ∩ R ∈ states E R B (U ∩ b) ∧ value weight E R B (U ∩ b) = score weight (X ∩ R) := by
  obtain ⟨_,xi,xu⟩ := mem_states.mp x
  have m : X ∩ R ∈ states E R B (U ∩ b) :=
    mem_states.mpr ⟨inter_subset_right,independent_subset xi inter_subset_left,
      child_intersection xu shared inside⟩
  refine ⟨m,le_antisymm (Finset.sup_le ?_) (Finset.le_sup m)⟩
  intro Y hy
  have le : score weight ((X \ R) ∪ Y) ≤ value weight E G B U :=
    Finset.le_sup (exchange x hy sub shared inside cut)
  have dis : Disjoint (X \ R) Y := disjoint_sdiff.symm.mono_right (mem_states.mp hy).1
  have d : Disjoint (X \ R) (X ∩ R) := disjoint_sdiff.symm.mono_right inter_subset_right
  rw [opt,score,score,sum_union dis] at le
  have eq := sum_union (f := weight) d
  rw [sdiff_union_inter] at eq
  unfold score
  omega

/-- Maximizing over the child bag states is equivalent to directly
maximizing over independent sets in the child region. -/
theorem fold_child (ub : U ⊆ B) (shared : R ∩ B ⊆ b) :
    (compatible E B U b).sup (fun W => value weight E R b W - score weight (W ∩ U)) =
      value weight E R B (U ∩ b) - score weight (U ∩ b) := by
  have matchEq {W} (m : W ∈ compatible E B U b) : W ∩ U = U ∩ b := by
    have eq := (mem_filter.mp m).2.2
    ext x
    have iff := Finset.ext_iff.mp eq x
    simp only [mem_inter] at iff ⊢
    exact ⟨fun ⟨a,c⟩ => iff.mp ⟨a,ub c⟩,fun h => ⟨(iff.mpr h).1,h.1⟩⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro W m
    rw [matchEq m]
    refine Nat.sub_le_sub_right (Finset.sup_le ?_) _
    intro Y y
    obtain ⟨r,i,eq⟩ := mem_states.mp y
    apply Finset.le_sup
    refine mem_states.mpr ⟨r,i,?_⟩
    rw [← (mem_filter.mp m).2.2,← eq]
    ext v
    simp only [mem_inter]
    exact ⟨fun ⟨a,c⟩ => ⟨⟨a,shared (mem_inter.mpr ⟨r a,c⟩)⟩,c⟩,fun h => ⟨h.1.1,h.2⟩⟩
  · apply Nat.sub_le_iff_le_add.mpr
    apply Finset.sup_le
    intro Y y
    obtain ⟨r,i,eq⟩ := mem_states.mp y
    have m : Y ∩ b ∈ compatible E B U b := by
      refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
        independent_subset i inter_subset_left,?_⟩
      rw [inter_right_comm,eq,inter_eq_left.mpr inter_subset_right]
    have low : score weight Y ≤ value weight E R b (Y ∩ b) :=
      Finset.le_sup (mem_states.mpr ⟨r,i,rfl⟩)
    have h := Finset.le_sup (f := fun W => value weight E R b W - score weight (W ∩ U)) m
    dsimp only at h
    rw [matchEq m] at h
    exact low.trans (Nat.sub_le_iff_le_add.mp h)

variable [Fintype I]

/-- (10.18) The exact table recurrence. For each child i, take the
maximum over independent states W agreeing on the shared bag vertices.
The subtraction removes precisely the weight already charged to U. -/
theorem table_recurrence (R b : I → Finset V) (ub : U ⊆ B) (ui : Independent E U)
    (shared : ∀ i, R i ∩ B ⊆ b i) (inside : ∀ i, b i ⊆ R i)
    (cut : ∀ i, Cut E (R i) (b i ∩ B))
    (distinct : ∀ i j, i ≠ j → Disjoint (R i \ B) (R j \ B)) :
    value weight E (B ∪ univ.biUnion R) B U =
      score weight U + ∑ i, (compatible E B U (b i)).sup
        (fun W => value weight E (R i) (b i) W - score weight (W ∩ U)) := by
  let G := B ∪ univ.biUnion R
  have ne : (states E G B U).Nonempty :=
    ⟨U,mem_states.mpr ⟨ub.trans subset_union_left,ui,inter_eq_left.mpr ub⟩⟩
  obtain ⟨X,hx,opt⟩ := exists_mem_eq_sup _ ne (score weight)
  obtain ⟨xg,_,xu⟩ := mem_states.mp hx
  let A (i) := (X ∩ R i) \ B
  have decomp : X = Join U A := by
    ext x
    constructor
    · intro h
      by_cases m : x ∈ B
      · exact mem_union_left _ (xu ▸ mem_inter.mpr ⟨h,m⟩)
      obtain ⟨i,hi,a⟩ := mem_biUnion.mp ((mem_union.mp (xg h)).resolve_left m)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,a⟩,m⟩⟩)
    · intro h
      rcases mem_union.mp h with u | m
      · rw [← xu] at u
        exact (mem_inter.mp u).1
      · obtain ⟨_,_,a⟩ := mem_biUnion.mp m
        exact (mem_inter.mp (mem_sdiff.mp a).1).1
  have subA (i) : A i ⊆ R i \ B := by
    intro x h
    obtain ⟨a,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_inter.mp a).2,n⟩
  have split : score weight X = total U weight A := by
    rw [decomp]
    exact join_weight U weight (fun i => disjoint_sdiff.mono ub (subA i))
      fun i j ne => (distinct i j ne).mono (subA i) (subA j)
  change value weight E G B U = _
  rw [show value weight E G B U = score weight X from opt,split]
  apply congrArg ((score weight U) + ·)
  apply sum_congr rfl
  intro i _
  have sub : R i ⊆ G := fun _ h => mem_union_right _
    (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  obtain ⟨m,v⟩ := child_optimum weight hx opt sub (shared i) (inside i) (cut i)
  have d : Disjoint (A i) (U ∩ b i) :=
    disjoint_sdiff.symm.mono_right (inter_subset_left.trans ub)
  have eq : score weight (X ∩ R i) = score weight (A i) + score weight (U ∩ b i) := by
    unfold score
    rw [← sum_union d, ← (mem_states.mp m).2.2]
    exact congrArg (fun S => ∑ x ∈ S, weight x) (sdiff_union_inter _ _).symm
  rw [fold_child weight ub (shared i),v,eq,Nat.add_sub_cancel]
  rfl

omit [DecidableEq V] in
/-- At most n·2^(w+1) entries. -/
theorem state_count (ps : List (Finset V)) {w n : ℕ} (size : ps.length ≤ n)
    (width : ∀ B ∈ ps, B.card ≤ w+1) :
    (ps.map (fun B => B.powerset.card)).sum ≤ n * 2^(w+1) := by
  induction ps generalizing n with
  | nil => simp
  | cons B ps ih =>
    cases n with
    | zero => simp at size
    | succ n =>
      have le := ih (n := n) (by simpa using size) (fun b h => width b (List.mem_cons_of_mem _ h))
      have bound : 2^B.card ≤ 2^(w+1) := Nat.pow_le_pow_right (by decide) (width B (by simp))
      simp only [card_powerset] at le
      simp only [List.map_cons,List.sum_cons,card_powerset,Nat.succ_mul]
      omega

end
end Kleinberg.Tractability.Decomposition.Tables
