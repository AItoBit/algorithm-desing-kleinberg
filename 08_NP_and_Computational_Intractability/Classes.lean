import Mathlib.Tactic

/-! ## Chapter 8. Oracle reductions and polynomial certificates

The abstract machine supplies its polynomial-time predicates together
with the standard operational closure laws: inline a polynomial decider,
compose polynomial oracle machines, ignore a certificate and negate an
answer. A reduction can make adaptive calls. Its meaning here is Cook
reducibility. Many-one maps form a special case. Complexity statements
below are uniform in the machine. The circuit compilation assumptions are
isolated in Compiler, corresponding to the simulation omitted on p. 468.
-/

namespace Kleinberg.Complexity

abbrev Word := List Bool
abbrev Language := Word → Bool
abbrev Verifier := Word → Word → Bool

def complement (X : Language) : Language := fun x => !(X x)

structure Model where
  fast : Language → Prop
  verifies : Verifier → Prop
  oracle : (Language → Language) → Prop
  mapping : (Word → Word) → Prop
  identity : oracle id
  substitute : ∀ F G, oracle F → oracle G → oracle (fun X => F (G X))
  simulate : ∀ F X, oracle F → fast X → fast (F X)
  oneQuery : ∀ f, mapping f → oracle (fun X x => X (f x))
  ignore : ∀ X, fast X → verifies (fun x _ => X x)
  negate : ∀ X, fast X → fast (complement X)

variable {M : Model} {X Y Z : Language}

/-- The oracle program may query its black box more than once. -/
def Reduces (M : Model) (Y X : Language) := ∃ F, M.oracle F ∧ F X = Y

def ManyOne (M : Model) (Y X : Language) := ∃ f, M.mapping f ∧ ∀ x, Y x = X (f x)

theorem ManyOne.cook (h : ManyOne M Y X) : Reduces M Y X := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨_, M.oneQuery f hf, funext fun x => (eq x).symm⟩

theorem reflexive (M : Model) (X : Language) : Reduces M X X := ⟨_,M.identity,rfl⟩

/-- (8.1) -/
theorem Reduces.solve (h : Reduces M Y X) (p : M.fast X) : M.fast Y := by
  obtain ⟨F,hF,rfl⟩ := h
  exact M.simulate F X hF p

/-- (8.2) -/
theorem Reduces.hard (h : Reduces M Y X) (hy : ¬ M.fast Y) : ¬ M.fast X :=
  fun hx => hy (h.solve hx)

/-- (8.9) -/
theorem Reduces.trans (h : Reduces M Z Y) (g : Reduces M Y X) : Reduces M Z X := by
  obtain ⟨F,hF,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := g
  exact ⟨_,M.substitute F G hF hG, rfl⟩

/-- Nonnegative integer polynomials in the instance size. -/
inductive Bound where
  | size
  | const (k : ℕ)
  | add (p q : Bound)
  | mul (p q : Bound)

def Bound.eval : Bound → ℕ → ℕ
  | .size, n => n
  | .const k, _ => k
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

def Yes (B : Verifier) (p : Bound) (x : Word) : Prop :=
  ∃ t, t.length ≤ p.eval x.length ∧ B x t = true

def P (M : Model) : Set Language := {X | M.fast X}

def NP (M : Model) : Set Language :=
  {X | ∃ B p, M.verifies B ∧ ∀ x, X x = true ↔ Yes B p x}

def coNP (M : Model) : Set Language := {X | complement X ∈ NP M}

def Complete (M : Model) (X : Language) : Prop :=
  X ∈ NP M ∧ ∀ Y ∈ NP M, Reduces M Y X

/-- (8.10) The empty string is enough for any efficient decider. -/
theorem p_in_np (M : Model) : P M ⊆ NP M := by
  intro X hx
  refine ⟨_, .const 0, M.ignore X hx, fun x => ?_⟩
  exact ⟨fun h => ⟨[],le_rfl,h⟩, fun ⟨_,_,h⟩ => h⟩

/-- (8.11), (8.25), (8.27). Open questions, represented as propositions. -/
def PEqualsNP (M : Model) : Prop := P M = NP M
def NPEqualsCoNP (M : Model) : Prop := NP M = coNP M
def GoodCharacterizationQuestion (M : Model) : Prop := P M = NP M ∩ coNP M

/-- (8.12) -/
theorem complete_iff (hx : Complete M X) : X ∈ P M ↔ PEqualsNP M := by
  constructor
  · intro fast
    exact Set.Subset.antisymm (p_in_np M) (fun Y hy => (hx.2 Y hy).solve fast)
  · intro eq
    rw [show P M = NP M from eq]
    exact hx.1

/-- A topologically ordered circuit can use the inputs and earlier gates
by index. The latest computed gate has index zero. -/
inductive Gate where
  | fixed (b : Bool)
  | neg (i : ℕ)
  | conj (i j : ℕ)
  | disj (i j : ℕ)

def Gate.run (w : Word) : Gate → Bool
  | .fixed b => b
  | .neg i => !w[i]?.getD false
  | .conj i j => w[i]?.getD false && w[j]?.getD false
  | .disj i j => w[i]?.getD false || w[j]?.getD false

structure Circuit where
  arity : ℕ
  gates : List Gate

def Circuit.eval (C : Circuit) (w : Word) : Bool :=
  ((C.gates.foldl (fun acc g => Gate.run acc g :: acc) w).head?).getD false

abbrev Decoder := Word → Option Circuit

def circuitCheck (decode : Decoder) (x t : Word) : Bool :=
  match decode x with
  | none => false
  | some C => decide (t.length = C.arity) && C.eval t

noncomputable def circuitSAT (decode : Decoder) (x : Word) : Bool := by
  classical
  exact decide (∃ t, circuitCheck decode x t = true)

theorem sat_iff (decode : Decoder) (x : Word) :
    circuitSAT decode x = true ↔ ∃ t, circuitCheck decode x t = true := by
  classical
  simp [circuitSAT]

/-- An explicit wire encoding has polynomial input arity and a polynomial
evaluator. The machine-to-circuit simulation compiles each fixed verifier
on a fixed instance, with existentially quantified input bits representing
a padded certificate. The circuit can try all feasible lengths. -/
structure Compiler (M : Model) (decode : Decoder) where
  efficient : M.verifies (circuitCheck decode)
  size : Bound
  arity : ∀ x C, decode x = some C → C.arity ≤ size.eval x.length
  build : Verifier → Bound → Word → Word
  uniform : ∀ B p, M.verifies B → M.mapping (build B p)
  simulate : ∀ B p, M.verifies B → ∀ x, ∃ C, decode (build B p x) = some C ∧
    ∀ w, w.length = C.arity → (C.eval w = true ↔
      ∃ t, t.length ≤ p.eval x.length ∧ B x t = true ∧ w = t ++ List.replicate (C.arity - t.length) false)
  room : ∀ B p x C, decode (build B p x) = some C → p.eval x.length ≤ C.arity

/-- (8.13) Conditional on uniform circuit simulation, derive both certification
and a many-one reduction for every NP language. -/
theorem cook_levin {decode : Decoder} (compiler : Compiler M decode) :
    Complete M (circuitSAT decode) := by
  constructor
  · refine ⟨_, compiler.size, compiler.efficient, fun x => ?_⟩
    rw [sat_iff]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t,?_,ht⟩
      cases h : decode x with
      | none => simp [circuitCheck,h] at ht
      | some C =>
        simp [circuitCheck,h] at ht
        exact ht.1.trans_le (compiler.arity x C h)
    · exact fun ⟨t,_,ht⟩ => ⟨t,ht⟩
  · rintro Y ⟨B,p,hB,spec⟩
    apply ManyOne.cook
    refine ⟨_,compiler.uniform B p hB, fun x => Bool.eq_iff_iff.mpr ?_⟩
    obtain ⟨C,hC,sim⟩ := compiler.simulate B p hB x
    rw [spec x, sat_iff]
    constructor
    · rintro ⟨t,len,good⟩
      have hl := len.trans (compiler.room B p x C hC)
      let w := t ++ List.replicate (C.arity - t.length) false
      have hw : w.length = C.arity := by simp [w]; omega
      refine ⟨w, ?_⟩
      simp only [circuitCheck, hC, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw,(sim w hw).mpr ⟨t,len,good,rfl⟩⟩
    · rintro ⟨w,hw⟩
      simp [circuitCheck,hC] at hw
      obtain ⟨t,len,good,_⟩ := (sim w hw.1).mp hw.2
      exact ⟨t,len,good⟩

/-- (8.14) -/
theorem transfer (hy : Complete M Y) (hx : X ∈ NP M) (r : Reduces M Y X) : Complete M X :=
  ⟨hx,fun Z hz => (hy.2 Z hz).trans r⟩

theorem complement_iff : complement X ∈ P M ↔ X ∈ P M := by
  constructor
  · intro h
    have e : complement (complement X) = X := by ext x; simp [complement]
    exact e ▸ (show complement (complement X) ∈ P M from M.negate _ h)
  · exact M.negate _

theorem p_in_both (M : Model) : P M ⊆ NP M ∩ coNP M :=
  fun _ hx => ⟨p_in_np M hx, p_in_np M (complement_iff.mpr hx)⟩

/-- (8.26) -/
theorem separation (ne : ¬ NPEqualsCoNP M) : ¬ PEqualsNP M := by
  intro eq
  apply ne
  ext X
  change X ∈ NP M ↔ complement X ∈ NP M
  rw [← show P M = NP M from eq, complement_iff]

end Kleinberg.Complexity


