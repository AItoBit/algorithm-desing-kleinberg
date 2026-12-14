import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Chapter 8. SAT reductions and graph coloring

This file proves the witness equivalences for the reductions in (8.8),
(8.15) and (8.22), as well as (8.21). Size bounds refer to the explicit
gadgets. The complexity-theoretic transfer of NP-completeness depends on
a computational model and the separate Circuit SAT completeness theorem.
-/

namespace Kleinberg.Reductions.SatGadgets

open Finset
variable {V : Type} {k : ℕ}

abbrev Lit (V : Type) := V × Bool
abbrev Formula (V : Type) (k : ℕ) := Fin k → Fin 3 → Lit V

def trueAt (v : V → Bool) (x : Lit V) : Prop := v x.1 = x.2

def Sat (F : Formula V k) := ∃ v, ∀ i, ∃ j, trueAt v (F i j)

abbrev Vertex (k : ℕ) := Fin k × Fin 3

def label (F : Formula V k) (p : Vertex k) := F p.1 p.2

def edge (F : Formula V k) (p q : Vertex k) : Prop :=
  p ≠ q ∧ (p.1 = q.1 ∨ ((label F p).1 = (label F q).1 ∧ (label F p).2 ≠ (label F q).2))

theorem vertex_count (k : ℕ) : Fintype.card (Vertex k) = 3 * k := by
  simp [Vertex, Fintype.card_prod, Nat.mul_comm]

/-- (8.8) One triangle per clause and an edge for every complementary pair. -/
theorem independent_iff (F : Formula V k) :
    Sat F ↔ ∃ S : Finset (Vertex k), k ≤ S.card ∧ ∀ p ∈ S, ∀ q ∈ S, ¬edge F p q := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    choose j hj using hv
    let pick := fun i : Fin k => (i, j i)
    have inj : Function.Injective pick := fun _ _ e => congrArg Prod.fst e
    refine ⟨univ.image pick, by simp [card_image_of_injective _ inj], ?_⟩
    intro p hp q hq e
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    rcases e with ⟨ne, same | ⟨id, sign⟩⟩
    · exact ne (congrArg pick same)
    · exact sign ((hj u).symm.trans ((congrArg v id).trans (hj w)))
  · rintro ⟨S, size, ind⟩
    have cover : S.image Prod.fst = univ := by
      have inj : Set.InjOn Prod.fst (S : Set (Vertex k)) := by
        intro p hp q hq eq
        by_contra ne
        exact ind p hp q hq ⟨ne, Or.inl eq⟩
      apply eq_of_subset_of_card_le (subset_univ _)
      simpa [card_image_of_injOn inj] using size
    let v := fun z => decide (∃ p ∈ S, label F p = (z,true))
    refine ⟨v, fun i => ?_⟩
    obtain ⟨p,hp,e⟩ := mem_image.mp (show i ∈ S.image Prod.fst by rw [cover]; simp)
    subst i
    refine ⟨p.2, ?_⟩
    change v (label F p).1 = (label F p).2
    cases b : (label F p).2 with
    | true => exact decide_eq_true ⟨p, hp, Prod.ext rfl b⟩
    | false =>
      apply decide_eq_false
      rintro ⟨q,hq,t⟩
      have sign : (label F p).2 ≠ (label F q).2 := by simp [b,t]
      exact ind p hp q hq ⟨fun eq => sign (by rw [eq]), Or.inr ⟨by rw [t], sign⟩⟩

/-! ## Circuit constraints and padding (8.15) -/

inductive Gate (V : Type) where
  | neg (out x : V)
  | orGate (out x y : V)
  | andGate (out x y : V)
  | fixed (out : V) (b : Bool)

def Gate.accept (v : V → Bool) : Gate V → Prop
  | .neg z x => v z = !v x
  | .orGate z x y => v z = (v x || v y)
  | .andGate z x y => v z = (v x && v y)
  | .fixed z b => v z = b

abbrev Triple (V : Type) := Lit V × Lit V × Lit V

def clause (v : V → Bool) (c : Triple V) :=
  trueAt v c.1 ∨ trueAt v c.2.1 ∨ trueAt v c.2.2

abbrev Aug (V : Type) := V ⊕ Bool

def orig (x : Lit V) : Lit (Aug V) := (.inl x.1, x.2)
def aux (i b : Bool) : Lit (Aug V) := (.inr i, b)

/-- A fresh variable used with both signs eliminates a missing position.
Two fresh variables in all four sign patterns eliminate two missing positions. -/
def unit (x : Lit V) : List (Triple (Aug V)) :=
  [(orig x, aux false false, aux true false), (orig x, aux false false, aux true true),
   (orig x, aux false true, aux true false), (orig x, aux false true, aux true true)]

def pair (x y : Lit V) : List (Triple (Aug V)) :=
  [(orig x, orig y, aux false false), (orig x, orig y, aux false true)]

def gateCNF : Gate V → List (Triple (Aug V))
  | .fixed z b => unit (z,b)
  | .neg z x => pair (z,true) (x,true) ++ pair (z,false) (x,false)
  | .orGate z x y =>
    pair (z,true) (x,false) ++ pair (z,true) (y,false) ++
      [(orig (z,false), orig (x,true), orig (y,true))]
  | .andGate z x y =>
    pair (z,false) (x,true) ++ pair (z,false) (y,true) ++
      [(orig (z,true), orig (x,false), orig (y,false))]

theorem gate_exact (g : Gate V) (v : Aug V → Bool) :
    (∀ c ∈ gateCNF g, clause v c) ↔ g.accept (v ∘ Sum.inl) := by
  cases g <;> simp [gateCNF, Gate.accept, unit, pair, clause, trueAt, orig, aux] <;> grind

/-- Include a unit constraint requiring the output wire to be true. Input
nodes are free and constants use fixed gates. -/
def compile (gates : List (Gate V)) (output : V) :=
  unit (output,true) ++ gates.flatMap gateCNF

theorem clause_count (gates : List (Gate V)) (output : V) :
    (compile gates output).length ≤ 4 + 5 * gates.length := by
  have bound (g : Gate V) : (gateCNF g).length ≤ 5 := by cases g <;> simp [gateCNF, pair, unit]
  induction gates with
  | nil => simp [compile, unit]
  | cons g gs ih =>
    simp only [compile, List.length_append, List.flatMap_cons, List.length_cons] at ih ⊢
    have := bound g
    omega

theorem circuit_iff (gates : List (Gate V)) (output : V) :
    (∃ v : V → Bool, v output = true ∧ ∀ g ∈ gates, g.accept v) ↔
    ∃ v : Aug V → Bool, ∀ c ∈ compile gates output, clause v c := by
  have exactCNF (v : Aug V → Bool) :
      (∀ c ∈ compile gates output, clause v c) ↔
      v (.inl output) = true ∧ ∀ g ∈ gates, g.accept (v ∘ Sum.inl) := by
    rw [compile, List.forall_mem_append, List.forall_mem_flatMap]
    change (∀ c ∈ gateCNF (.fixed output true), clause v c) ∧ _ ↔ _
    simp only [gate_exact, Gate.accept, Function.comp_apply]
  constructor
  · rintro ⟨v, out, ok⟩
    exact ⟨Sum.elim v (fun _ => false), (exactCNF _).mpr ⟨out, ok⟩⟩
  · rintro ⟨v, ok⟩
    exact ⟨v ∘ Sum.inl, (exactCNF _).mp ok⟩

/-! ## Graph coloring -/

/-- (8.21) A Boolean coloring is the same as a partition into two independent sets. -/
theorem twoColor_iff (E : V → V → Prop) :
    (∃ color : V → Bool, ∀ x y, E x y → color x ≠ color y) ↔
    ∃ side : Set V, ∀ x y, E x y → ((x ∈ side ∧ y ∉ side) ∨ (x ∉ side ∧ y ∈ side)) := by
  classical
  constructor
  · rintro ⟨c,h⟩
    refine ⟨{x | c x = true}, fun x y e => ?_⟩
    have := h x y e
    simp only [Set.mem_setOf_eq]
    grind
  · rintro ⟨s,h⟩
    refine ⟨fun x => decide (x ∈ s), fun x y e => ?_⟩
    rcases h x y e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b]

abbrev Color := Fin 3

def triangle (a b c : Color) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Each existential is one new vertex in Figure 8.12. The two bottom
vertices have colors u,v; the next three have colors l,m,r. -/
def gadget (T F x y z : Color) : Prop :=
  ∃ u v l m r top : Color,
    u ≠ x ∧ u ≠ T ∧ v ≠ z ∧ v ≠ T ∧ l ≠ u ∧ l ≠ T ∧
    m ≠ T ∧ m ≠ y ∧ r ≠ v ∧ r ≠ F ∧ top ≠ l ∧ top ≠ m ∧ top ≠ r

private theorem colors_of_triangle :
    ∀ T F B a b : Color, triangle T F B → triangle a b B →
      (a = T ∧ b = F) ∨ (a = F ∧ b = T) := by
  unfold triangle
  decide +kernel

private theorem third : ∀ a b c x : Color, triangle a b c → x ≠ a → x ≠ b → x = c := by
  unfold triangle
  decide +kernel

theorem gadget_iff :
    ∀ T F B : Color, triangle T F B → ∀ x y z : Bool,
    gadget T F (if x then T else F) (if y then T else F) (if z then T else F) ↔
      x = true ∨ y = true ∨ z = true := by
  intro T F B tri x y z
  obtain ⟨tf,tb,fb⟩ := tri
  constructor
  · rintro ⟨u,v,l,m,r,top,ux,ut,vz,vt,lu,lt,mt,my,rv,rf,tl,tm,tr⟩
    by_contra! h
    obtain ⟨x₀,y₀,z₀⟩ := h
    simp [x₀,y₀,z₀] at ux my vz
    have uB := third T F B u ⟨tf,tb,fb⟩ ut ux
    have vB := third T F B v ⟨tf,tb,fb⟩ vt vz
    subst u v
    have lF := third T B F l ⟨tb,tf,fb.symm⟩ lt lu
    have mB := third T F B m ⟨tf,tb,fb⟩ mt my
    have rT := third F B T r ⟨fb,tf.symm,tb.symm⟩ rf rv
    subst l m r
    exact tm (third T F B top ⟨tf,tb,fb⟩ tr tl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨F,B,B,B,T,F,?_⟩
      cases y <;> cases z <;> grind
    · refine ⟨B,B,F,F,T,B,?_⟩
      cases x <;> cases z <;> grind
    · refine ⟨B,F,F,B,B,T,?_⟩
      cases x <;> cases y <;> grind

/-- Edge constraints of the constructed graph: one palette triangle, one
variable triangle per variable, and six auxiliary vertices per clause. -/
def ThreeColorable (F : Formula V k) : Prop :=
  ∃ T Z B : Color, triangle T Z B ∧ ∃ col : Lit V → Color,
    (∀ x, triangle (col (x,true)) (col (x,false)) B) ∧
    ∀ i, gadget T Z (col (F i 0)) (col (F i 1)) (col (F i 2))

theorem clause_three {v : V → Bool} (F : Formula V k) (i : Fin k) :
    (∃ j, trueAt v (F i j)) ↔ trueAt v (F i 0) ∨ trueAt v (F i 1) ∨ trueAt v (F i 2) := by
  simp [Fin.exists_fin_succ]

/-- (8.22) The full three-coloring construction preserves satisfiability. -/
theorem coloring_iff (F : Formula V k) : Sat F ↔ ThreeColorable F := by
  constructor
  · rintro ⟨v, ok⟩
    have tri : triangle 1 0 2 := by unfold triangle; decide
    refine ⟨1,0,2,tri, fun p => if v p.1 == p.2 then 1 else 0, ?_, ?_⟩
    · intro x
      simp only [triangle]
      cases v x <;> simp
    intro i
    apply (gadget_iff 1 0 2 tri _ _ _).mpr
    simpa [trueAt] using (clause_three F i).mp (ok i)
  · rintro ⟨T,Z,B,tri,col,vars,cs⟩
    let v := fun x => decide (col (x,true) = T)
    have translate (p : Lit V) : col p = if v p.1 == p.2 then T else Z := by
      obtain ⟨x,b⟩ := p
      have ne := tri.1
      rcases colors_of_triangle T Z B _ _ tri (vars x) with ⟨a,d⟩ | ⟨a,d⟩ <;>
        cases b <;> simp [v, a, d, ne.symm]
    refine ⟨v, fun i => (clause_three F i).mpr ?_⟩
    have gc := cs i
    rw [translate (F i 0), translate (F i 1), translate (F i 2)] at gc
    simpa [trueAt] using (gadget_iff T Z B tri _ _ _).mp gc

end Kleinberg.Reductions.SatGadgets
