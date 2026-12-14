import Flow

/-! # §7.6. Disjoint paths and edge separators

A unit augmentation of the zero flow has only forward steps. The freshness
condition in `Aug` makes each such path simple. `Packing` records a family by
its inductive construction and its aggregate edge-use indicator.
-/

namespace Kleinberg.DisjointPaths
open Finset Kleinberg.Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {f g c : E → ℤ} {k : ℕ}

inductive Packing (G : Network V E) : ℕ → (E → ℤ) → Prop
  | empty : Packing G 0 0
  | add {k p q S} : Aug G 1 0 1 G.t S p → Packing G k q →
      (∀ e, p e = 0 ∨ q e = 0) → Packing G (k + 1) (p + q)

omit [Fintype V] [DecidableEq E] in
private theorem net_add (G : Network V E) (p q : E → ℤ) (x : V) :
    net G (p + q) x = net G p x + net G q x := by
  unfold net
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  split_ifs <;> omega

omit [Fintype V] [DecidableEq E] in
private theorem zero_value (G : Network V E) : value G 0 = 0 := by simp [value, net]

omit [Fintype V] in
/-- (7.41) Sending a unit down each path gives a feasible integral flow. -/
theorem packing_flow (p : Packing G k f) : Feasible G 1 f ∧ value G f = k := by
  induction p with
  | empty => exact ⟨zero_feasible _ _ (by simp), zero_value _⟩
  | @add k p q S aug _ disjoint ih =>
    obtain ⟨hp, vp⟩ := augment aug (zero_feasible _ _ (by simp)) (by decide)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e
      have := hp.bounds e
      have := ih.1.bounds e
      specialize disjoint e
      simp only [Pi.one_apply, Pi.add_apply] at *
      omega
    · intro v hs ht
      rw [net_add, hp.conserve v hs ht, ih.1.conserve v hs ht, add_zero]
    · rw [zero_value] at vp
      change net G _ G.s = _
      rw [net_add]
      change value G p + value G q = _
      rw [vp, ih.2]
      omega

omit [Fintype V] [Fintype E] in
private theorem enlarge {u S} (p : Aug G c 0 1 u S f) (le : c ≤ g) :
    Aug G g 0 1 u S f := by
  induction p with
  | start => exact .start
  | @forward e S f _ fresh h ih => exact .forward ih fresh (h.trans (le e))
  | backward _ _ h _ => simp at h

/-- A positive flow has a simple path using only its positive edges. -/
theorem positive_path (hf : Feasible G 1 f) (pos : 0 < value G f) :
    ∃ S p, Aug G f 0 1 G.t S p := by
  by_contra stop
  obtain ⟨ha,eq⟩ := residual_cut (zero_feasible G f (fun e => (hf.bounds e).1)) stop
  have bound := weak_duality (f := f) (c := f) ⟨fun e => ⟨(hf.bounds e).1, le_rfl⟩, hf.conserve⟩ ha
  rw [zero_value] at eq
  omega

/-- (7.42) Peel off k simple paths. Any remaining cycles may be discarded. -/
theorem decompose (hf : Feasible G 1 f) (h : (k : ℤ) ≤ value G f) :
    ∃ g, Packing G k g ∧ g ≤ f := by
  induction k generalizing f with
  | zero => exact ⟨0, .empty, fun e => (hf.bounds e).1⟩
  | succ k ih =>
    obtain ⟨S, p, path⟩ := positive_path hf (by omega)
    have unit := enlarge path (g := 1) (fun e => (hf.bounds e).2)
    obtain ⟨hp, vp⟩ := augment unit (zero_feasible _ _ (by simp)) (by decide)
    have sub := path.bounds (zero_feasible G f (fun e => (hf.bounds e).1)) (by decide)
    let r := f - p
    have split : p + r = f := add_sub_cancel _ _
    have hr : Feasible G 1 r := by
      constructor
      · intro e
        have := sub e
        have := hf.bounds e
        simp only [r, Pi.sub_apply] at *
        omega
      · intro v hs ht
        have con := hf.conserve v hs ht
        rw [← split, net_add, hp.conserve v hs ht, zero_add] at con
        exact con
    have lower : (k : ℤ) ≤ value G r := by
      have eq : value G p + value G r = value G f := (net_add G p r G.s).symm.trans
        (congrArg (fun x => value G x) split)
      rw [zero_value] at vp
      omega
    obtain ⟨q,hq,le⟩ := ih hr lower
    have disjoint (e : E) : p e = 0 ∨ q e = 0 := by
      have := (packing_flow hq).1.bounds e
      have := hp.bounds e
      have := hf.bounds e
      have small := le e
      simp only [r, Pi.sub_apply, Pi.one_apply] at *
      omega
    exact ⟨p+q, .add unit hq disjoint, (add_le_add_left le p).trans_eq split⟩

/-- (7.43) A maximum flow decides every packing threshold. -/
theorem packing_iff (best : Maximum G 1 f) :
    (∃ g, Packing G k g) ↔ (k : ℤ) ≤ value G f := by
  constructor
  · rintro ⟨g,hg⟩
    rw [← (packing_flow hg).2]
    exact best.2 _ (packing_flow hg).1
  · intro h
    obtain ⟨g,p,_⟩ := decompose best.1 h
    exact ⟨_,p⟩

/-- (7.44) At most n unit augmentations and n extractions, each costing
at most c times the edge count in the adjacency-list implementation. -/
theorem scan_bound (m n a k c : ℕ) (ha : a ≤ n) (hk : k ≤ n) :
    (a + k) * (c*m) ≤ (2*n) * (c*m) := Nat.mul_le_mul_right _ (by omega)

def boundary (G : Network V E) (A : Finset V) :=
  univ.filter fun e => G.src e ∈ A ∧ G.dst e ∉ A

omit [Fintype V] [DecidableEq E] in
theorem capacity_eq (G : Network V E) (A : Finset V) :
    capacity G 1 A = ((boundary G A).card : ℤ) := by
  simp [capacity, boundary]

def Separates (G : Network V E) (F : Finset E) :=
  ∃ A, Cut G A ∧ boundary G A ⊆ F

/-- A separator is exactly a deletion set leaving no source-to-sink path. -/
theorem separator_iff (G : Network V E) (F : Finset E) :
    Separates G F ↔ ¬ Search G (fun e => if e ∈ F then 0 else 1) 0 G.t := by
  let c : E → ℤ := fun e => if e ∈ F then 0 else 1
  have zero := zero_feasible G c (by intro e; unfold c; split <;> simp)
  constructor
  · rintro ⟨A,cut,sub⟩ ⟨S,p,path⟩
    obtain ⟨hp,eq⟩ := augment path zero (by decide)
    have bound := weak_duality hp cut
    have none : capacity G c A = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases h : G.src e ∈ A ∧ G.dst e ∉ A
      · simp [h, c, sub (mem_filter.mpr ⟨mem_univ _, h⟩)]
      · simp [h]
    rw [zero_value] at eq
    change value G p ≤ capacity G c A at bound
    omega
  · intro stop
    have cut := (residual_cut zero stop).1
    refine ⟨_, cut, ?_⟩
    intro e he
    obtain ⟨_,hs,ht⟩ := mem_filter.mp he
    rw [mem_sourceSide] at hs ht
    obtain ⟨S,p,path⟩ := hs
    by_contra free
    exact ht ⟨_,_,.forward path (fun h => ht (path.visited _ h)) (by simp [c,free])⟩

/-- (7.45) An attained maximum packing and minimum separator of equal size. -/
theorem directed_menger (G : Network V E) :
    ∃ k F, (∃ f, Packing G k f) ∧ Separates G F ∧ F.card = k ∧
      (∀ j g, Packing G j g → j ≤ k) ∧ (∀ H, Separates G H → k ≤ H.card) := by
  obtain ⟨f,A,best,cut,eq⟩ := integral_duality G 1 (by simp)
  rw [capacity_eq] at eq
  refine ⟨_,boundary G A, (packing_iff best).mpr eq.ge, ⟨A,cut.1,by exact subset_rfl⟩,
    rfl, ?_, ?_⟩
  · intro j g p
    have := (packing_iff best).mp ⟨g,p⟩
    omega
  · rintro H ⟨B,hb,sub⟩
    have le := cut.2 B hb
    rw [capacity_eq, capacity_eq] at le
    exact Nat.le_trans (by exact_mod_cast le) (card_le_card sub)

/-- The selected arcs never use both directions of an edge. -/
def Oriented (G : Network V E) (f : E → ℤ) :=
  ∀ a b, a ≠ b → G.src a = G.dst b → G.dst a = G.src b → f a = 0 ∨ f b = 0

/-- (7.46) Choose a maximum integral flow of least total load. Cancelling one
unit on two opposing arcs preserves balance and contradicts minimality. -/
theorem oriented_maximum (G : Network V E) (c : E → ℤ) (nn : ∀ e, 0 ≤ c e) :
    ∃ f, Maximum G c f ∧ Oriented G f := by
  classical
  have existsLoad : ∃ n : ℕ, ∃ f, Maximum G c f ∧ (∑ e, (f e).toNat) = n := by
    obtain ⟨f,_,best,_⟩ := integral_duality G c nn
    exact ⟨_,f,best,rfl⟩
  obtain ⟨f,best,total⟩ := Nat.find_spec existsLoad
  refine ⟨f,best,?_⟩
  intro a b ne ab ba
  by_contra! h
  let g := adjust (adjust f a (-1)) b (-1)
  have change (x : V) : net G g x = net G f x := by
    unfold g
    rw [net_adjust, net_adjust, ab, ba]
    omega
  have ha := best.1.bounds a
  have hb := best.1.bounds b
  have feasible : Feasible G c g := by
    constructor
    · intro e
      have := best.1.bounds e
      unfold g adjust
      split_ifs <;> grind
    · intro x hs ht
      rw [change, best.1.conserve x hs ht]
  have opt : Maximum G c g := ⟨feasible, fun u hu => (best.2 u hu).trans_eq (change G.s).symm⟩
  have better : ∑ e, (g e).toNat < ∑ e, (f e).toNat := by
    apply sum_lt_sum
    · intro e _
      unfold g adjust
      split_ifs <;> omega
    · refine ⟨a,mem_univ _,?_⟩
      simp [g,adjust,ne]
      omega
  have small := Nat.find_min' existsLoad ⟨g,opt,rfl⟩
  omega

def UndirectedPacking (G : Network V E) (k : ℕ) (g : E → ℤ) :=
  Packing G k g ∧ Oriented G g

/-- (7.47) Represent each undirected edge by both directed arcs. A packing
with no pair of opposite arcs gives an undirected edge-disjoint family. -/
theorem undirected_iff (best : Maximum G 1 f) :
    (∃ g, UndirectedPacking G k g) ↔ (k : ℤ) ≤ value G f := by
  constructor
  · rintro ⟨g,h,_⟩
    exact (packing_iff best).mp ⟨g,h⟩
  · intro bound
    obtain ⟨p,hp,orient⟩ := oriented_maximum G 1 (by simp)
    obtain ⟨q,hq,le⟩ := decompose hp.1 (bound.trans (hp.2 f best.1))
    refine ⟨q,hq,?_⟩
    intro a b ne ab ba
    rcases orient a b ne ab ba with h | h
    · exact .inl (le_antisymm ((le a).trans_eq h) ((packing_flow hq).1.bounds a).1)
    · exact .inr (le_antisymm ((le b).trans_eq h) ((packing_flow hq).1.bounds b).1)

/-- An undirected deletion removes both arcs. Pick either representative. -/
def UndirectedSeparator (G : Network V E) (rev : E → E) (F : Finset E) :=
  Separates G (F ∪ F.image rev)

/-- (7.48) No cut counts both orientations. Hence the number of crossing
arcs is bounded by the number of undirected edges removed. -/
theorem undirected_menger (G : Network V E) (rev : E → E)
    (rs : ∀ e, G.src (rev e) = G.dst e) (rd : ∀ e, G.dst (rev e) = G.src e) :
    ∃ k F, (∃ f, UndirectedPacking G k f) ∧ UndirectedSeparator G rev F ∧ F.card = k ∧
      (∀ j g, UndirectedPacking G j g → j ≤ k) ∧
      (∀ H, UndirectedSeparator G rev H → k ≤ H.card) := by
  obtain ⟨f,A,best,cut,eq⟩ := integral_duality G 1 (by simp)
  rw [capacity_eq] at eq
  refine ⟨_,boundary G A,(undirected_iff best).mpr eq.ge,
    ⟨A,cut.1,subset_union_left⟩,rfl,?_,?_⟩
  · intro j g p
    have := (undirected_iff best).mp ⟨g,p⟩
    omega
  · rintro H ⟨B,hb,sub⟩
    have le := cut.2 B hb
    rw [capacity_eq,capacity_eq] at le
    let choose := fun e => if e ∈ boundary G B then e else rev e
    have cover : boundary G B ⊆ H.image choose := by
      intro e he
      rcases mem_union.mp (sub he) with h | h
      · exact mem_image.mpr ⟨e,h,if_pos he⟩
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        have no : a ∉ boundary G B := by
          simp [boundary, rs, rd] at he ⊢
          exact fun _ => he.1
        exact mem_image.mpr ⟨a,ha,if_neg no⟩
    exact Nat.le_trans (by exact_mod_cast le) ((card_le_card cover).trans card_image_le)

end Kleinberg.DisjointPaths
