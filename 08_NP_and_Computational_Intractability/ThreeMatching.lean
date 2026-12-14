import Mathlib.Tactic

/-!
# Chapter 8, (8.20). The 3-SAT to three-dimensional matching reduction

The three parts use separate copies of the same index type. The first
two copies split into variable cores and clause/cleanup slots. The last
copy consists of literal tips. A matching certificate gives the Y and Z
indices paired with each X. Both tables must be permutations.
-/

namespace Kleinberg.ThreeMatching

variable {n k : ℕ}

abbrev Variable (n : ℕ) := Fin (n+1)
abbrev Clause (k : ℕ) := Fin (k+1)
abbrev Formula (n k : ℕ) := Clause k → Fin 3 → Variable n × Bool
abbrev Index (n k : ℕ) := Variable n × Clause k × Bool

def Satisfiable (φ : Formula n k) : Prop :=
  ∃ x : Variable n → Bool, ∀ j, ∃ t, x (φ j t).1 = (φ j t).2

def Perfect {I : Type} (R : I → I → I → Prop) : Prop :=
  ∃ y z : I → I, Function.Bijective y ∧ Function.Bijective z ∧ ∀ u, R u (y u) (z u)

/-- Core choices are straight or shifted by one, cyclically. The
noncore slot numbered zero in each column is the clause slot. -/
def triples (φ : Formula n k) : Index n k → Index n k → Index n k → Prop
  | (i,j,true), y, z =>
      (y = (i,j,true) ∧ z = (i,j,true)) ∨
      (y = (i,j+1,true) ∧ z = (i,j,false))
  | (i,j,false), y, z =>
      y = (i,j,false) ∧ (i = 0 → ∃ t, z = ((φ j t).1, j, (φ j t).2))

/-- Moving a satisfying literal to position zero in its column simultaneously
assigns all leftover tips to distinct cleanup slots. -/
theorem encode (φ : Formula n k) (sat : Satisfiable φ) : Perfect (triples φ) := by
  obtain ⟨x, sat⟩ := sat
  choose t ht using sat
  let σ (j : Clause k) := Equiv.swap (0 : Variable n) (φ j (t j)).1
  let y : Index n k → Index n k
    | (i,j,true) => (i, if x i then j+1 else j, true)
    | (i,j,false) => (i,j,false)
  let z : Index n k → Index n k
    | (i,j,true) => (i,j,!x i)
    | (i,j,false) => (σ j i,j,x (σ j i))
  refine ⟨y, z, Finite.injective_iff_bijective.mp ?_, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · rintro ⟨i,j,b⟩ ⟨i',j',b'⟩ h
    cases b <;> cases b' <;> simp [y] at h ⊢
    · exact h
    · obtain ⟨rfl, e⟩ := h
      cases hxi : x i <;> simp [hxi] at e <;> simp [e]
  · rintro ⟨i,j,b⟩ ⟨i',j',b'⟩ h
    cases b <;> cases b' <;> simp only [z, Prod.mk.injEq] at h ⊢
    · obtain ⟨e, rfl, _⟩ := h
      exact ⟨(σ j).injective e, rfl, trivial⟩
    · obtain ⟨rfl, rfl, e⟩ := h
      simp at e
    · obtain ⟨rfl, rfl, e⟩ := h
      simp at e
    · exact ⟨h.1, h.2.1, trivial⟩
  · rintro ⟨i,j,b⟩
    cases b
    · refine ⟨rfl, ?_⟩
      rintro rfl
      exact ⟨t j, by simp [z, σ, ht]⟩
    · cases h : x i <;> simp [triples, y, z, h]

/-- A shifted core occupies the next Y position. Injectivity forces its
successor to shift too, which propagates all the way around the ring. -/
private theorem consistent (φ : Formula n k) (y z : Index n k → Index n k)
    (inj : Function.Injective y) (ok : ∀ u, triples φ u (y u) (z u))
    (i : Variable n) (j l : Clause k)
    (h : (z (i,j,true)).2.2 = false) : (z (i,l,true)).2.2 = false := by
  have step (a : Clause k) (ha : (z (i,a,true)).2.2 = false) :
      (z (i,a+1,true)).2.2 = false := by
    rcases ok (i,a,true) with ⟨_, e⟩ | ⟨e, _⟩
    · simp [e] at ha
    rcases ok (i,a+1,true) with ⟨e', ez⟩ | ⟨_, ez⟩
    · have eq := inj (e.trans e'.symm)
      rw [← eq]
      exact ha
    · rw [ez]
  have spread (d : Clause k) : (z (i,j+d,true)).2.2 = false := by
    induction d using Fin.induction with
    | zero => simpa using h
    | succ a ih =>
      rw [← Fin.coeSucc_eq_succ, ← add_assoc]
      exact step _ ih
  simpa using spread (l-j)

theorem decode (φ : Formula n k) (matched : Perfect (triples φ)) : Satisfiable φ := by
  obtain ⟨y, z, hy, hz, ok⟩ := matched
  have invariant (i : Variable n) (j : Clause k) :
      (z (i,j,true)).2.2 = (z (i,0,true)).2.2 := by
    have h := consistent φ y z hy.1 ok i j 0
    have h' := consistent φ y z hy.1 ok i 0 j
    cases h1 : (z (i,j,true)).2.2 <;> cases h2 : (z (i,0,true)).2.2 <;> grind
  refine ⟨fun i => !(z (i,0,true)).2.2, fun j => ?_⟩
  obtain ⟨t, ht⟩ := (ok (0,j,false)).2 rfl
  refine ⟨t, ?_⟩
  let i := (φ j t).1
  have ne : z (i,j,true) ≠ z (0,j,false) :=
    fun h => (by simp : (i,j,true) ≠ ((0 : Variable n),j,false)) (hz.1 h)
  rw [ht] at ne
  change (!(z (i,0,true)).2.2) = (φ j t).2
  rw [← invariant i j]
  rcases ok (i,j,true) with ⟨_, e⟩ | ⟨_, e⟩ <;>
    cases h : (φ j t).2 <;> simp [e, h, i] at ne ⊢

theorem reduction (φ : Formula n k) : Satisfiable φ ↔ Perfect (triples φ) :=
  ⟨encode φ, decode φ⟩

theorem part_size (n k : ℕ) : Fintype.card (Index n k) = 2 * (n+1) * (k+1) := by
  simp [Index, Variable, Clause, Fintype.card_prod]
  ring

/-- An explicit dense relation table has polynomially many entries. -/
theorem table_size (n k : ℕ) :
    Fintype.card (Index n k × Index n k × Index n k) = (2 * (n+1) * (k+1))^3 := by
  simp [Index, Variable, Clause, Fintype.card_prod]
  ring

/-- A direct verifier checks the two tables for duplicates, then checks
the chosen triple for each first coordinate. -/
def verify {I : Type} [Fintype I] [DecidableEq I] (R : I → I → I → Bool)
    (y z : I → I) : Bool :=
  decide (∀ a b, y a = y b → a = b) &&
  decide (∀ a b, z a = z b → a = b) &&
  decide (∀ a, R a (y a) (z a) = true)

theorem verifier_correct {I : Type} [Fintype I] [DecidableEq I] (R : I → I → I → Bool) :
    (∃ y z, verify R y z = true) ↔ Perfect (fun i j l => R i j l = true) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Perfect,
    ← Finite.injective_iff_bijective, Function.Injective, and_assoc]

end Kleinberg.ThreeMatching

