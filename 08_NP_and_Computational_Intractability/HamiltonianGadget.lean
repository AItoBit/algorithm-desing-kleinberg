import Mathlib.Tactic

/-!
# Chapter 8, (8.17). Variable rows and clause detours

This formalizes the reduction at the level of selected edge incidences.
Positions 3j and 3j + 1 in a row form the two ports for clause j.
The k + 1 intervening degree-two guard vertices encode the direction
on each side of a slot. The two endpoints are joined to successive rows
by the connections in the book. A positive occurrence may enter its
clause from the left port (true), a negative one from the right (false).
-/

namespace Kleinberg.HamiltonianGadget

variable {V : Type} [DecidableEq V] {k : ℕ}

abbrev Formula (V : Type) (k : ℕ) := Fin k → Fin 3 → V × Bool

def Sat (φ : Formula V k) : Prop := ∃ x : V → Bool, ∀ j, ∃ t, x (φ j t).1 = (φ j t).2

/-- At a guard a Hamiltonian tour must enter on one side and exit
on the other. The hypotheses here are its two neighbors, the two
admissible incidence conditions and exclusion of a two-cycle. -/
theorem guard_forced {N : Type} (prev next : N → N) (g l r : N)
    (hin : prev g = l ∨ prev g = r) (hout : next g = l ∨ next g = r)
    (noTwo : prev g ≠ next g) :
    (prev g = l ∧ next g = r) ∨ (prev g = r ∧ next g = l) := by
  grind

/-- Each slot has a left and right guard. Their directions are
independent coordinates until the degree constraints are imposed. -/
structure Plan (V : Type) (k : ℕ) where
  direction : V → Fin (k+1) → Bool
  direct : V → Fin k → Bool → Bool
  enter : Fin k → V × Bool
  leave : Fin k → V × Bool

def fromGuard (P : Plan V k) (i : V) (j : Fin k) (b : Bool) :=
  if b then P.direction i j.castSucc else !(P.direction i j.succ)

def bit (Q : Prop) [Decidable Q] : ℕ := if Q then 1 else 0

/-- Exhaustive indegree and outdegree equations at the two ports.
The clause's predecessor and successor are initially independent. -/
structure Legal (φ : Formula V k) (P : Plan V k) : Prop where
  inClause : ∀ j, ∃ t, φ j t = P.enter j
  outClause : ∀ j, ∃ t, φ j t = ((P.leave j).1, !(P.leave j).2)
  incoming : ∀ i j b,
    bit (fromGuard P i j b = true) + bit (P.direct i j (!b) = true) +
    bit (P.leave j = (i,b)) = 1
  outgoing : ∀ i j b,
    bit (fromGuard P i j b = false) + bit (P.direct i j b = true) +
    bit (P.enter j = (i,b)) = 1

variable {φ : Formula V k} {P : Plan V k}

/-- If both guards point inward, two different predecessors are
required at the same clause. Two outward guards dually require two
successors. Thus both guards face the same direction. -/
theorem aligned (ok : Legal φ P) (i : V) (j : Fin k) :
    P.direction i j.castSucc = P.direction i j.succ := by
  have a := ok.incoming i j true
  have b := ok.incoming i j false
  have d := ok.outgoing i j true
  have e := ok.outgoing i j false
  cases h : P.direction i j.castSucc <;> cases h' : P.direction i j.succ <;>
    simp [bit, fromGuard, h, h'] at a b d e ⊢ <;> grind

/-- A clause detour always returns to the opposite port of the same slot. -/
theorem return_port (ok : Legal φ P) (j : Fin k) (i : V) (b : Bool)
    (hin : P.enter j = (i,b)) :
    P.leave j = (i,!b) ∧ P.direction i j.castSucc = b := by
  have a := ok.incoming i j (!b)
  have d := ok.outgoing i j b
  have eq := aligned ok i j
  cases b <;> simp [bit, fromGuard, hin, ← eq] at a d ⊢ <;> grind

/-- Each variable row has a single traversal direction. -/
theorem direction_constant (ok : Legal φ P) (i : V) (m : Fin (k+1)) :
    P.direction i m = P.direction i 0 := by
  induction m using Fin.induction with
  | zero => rfl
  | succ j ih => exact (aligned ok i j).symm.trans ih

theorem decode (ok : Legal φ P) : Sat φ := by
  refine ⟨fun i => P.direction i 0, fun j => ?_⟩
  obtain ⟨t, ht⟩ := ok.inClause j
  refine ⟨t, ?_⟩
  rw [ht]
  exact (direction_constant ok _ j.castSucc).symm.trans
    (return_port ok j (P.enter j).1 (P.enter j).2 rfl).2

/-- Insert each clause once, at one of its true occurrences. -/
def route (φ : Formula V k) (x : V → Bool) (t : Fin k → Fin 3) : Plan V k where
  direction i _ := x i
  direct i j b := decide (x i = b ∧ (φ j (t j)).1 ≠ i)
  enter j := φ j (t j)
  leave j := ((φ j (t j)).1, !(φ j (t j)).2)

theorem encode (sat : Sat φ) : ∃ P, Legal φ P := by
  obtain ⟨x, sat⟩ := sat
  choose t ht using sat
  refine ⟨route φ x t, fun j => ⟨t j, rfl⟩, fun j => ⟨t j, by simp [route]⟩, ?_, ?_⟩
  · intro i j b
    have := ht j
    cases b <;> simp [fromGuard, route, bit] <;> grind
  · intro i j b
    have := ht j
    cases b <;> simp [fromGuard, route, bit] <;> grind

theorem incidence_equivalence (φ : Formula V k) : Sat φ ↔ ∃ P, Legal φ P :=
  ⟨encode, fun ⟨_, h⟩ => decode h⟩

/-! ### Assembling the rows

The selected chain goes from s to the first row, through successive
rows, to t and back to s. The two endpoint choices in each row are
determined by the first guard. A single orbit condition below excludes
any disjoint subtours in the incidence certificate.
-/

variable {n : ℕ}

inductive Node (n k : ℕ) where
  | start
  | finish
  | endpoint (i : Fin (n+1)) (left : Bool)
  | guard (i : Fin (n+1)) (m : Fin (k+1))
  | port (i : Fin (n+1)) (j : Fin k) (left : Bool)
  | clause (j : Fin k)
  deriving Fintype, DecidableEq

open Node
abbrev Rows (n k : ℕ) := Plan (Fin (n+1)) k

def side (j : Fin k) (b : Bool) := if b then j.castSucc else j.succ

def first (k : ℕ) (b : Bool) : Fin (k+1) := if b then 0 else Fin.last k

def entry (p : Rows n k) (i : Fin (n+1)) : Node n k :=
  endpoint i (p.direction i 0)

def exitRow (p : Rows n k) (i : Fin (n+1)) : Node n k :=
  endpoint i (!p.direction i 0)

inductive Selected (p : Rows n k) : Node n k → Node n k → Prop
  | beginRows : Selected p start (entry p 0)
  | nextRow (i : Fin n) : Selected p (exitRow p i.castSucc) (entry p i.succ)
  | endRows : Selected p (exitRow p (Fin.last n)) finish
  | close : Selected p finish start
  | beginPath (i) : Selected p (entry p i) (guard i (first k (p.direction i 0)))
  | endPath (i) : Selected p (guard i (first k (!p.direction i 0))) (exitRow p i)
  | fromSide {i j b} : fromGuard p i j b = true → Selected p (guard i (side j b)) (port i j b)
  | toSide {i j b} : fromGuard p i j b = false → Selected p (port i j b) (guard i (side j b))
  | across {i j b} : p.direct i j b = true → Selected p (port i j b) (port i j (!b))
  | enter {i j b} : p.enter j = (i,b) → Selected p (port i j b) (clause j)
  | leave {i j b} : p.leave j = (i,b) → Selected p (clause j) (port i j b)

/-- Forward reachability of every selected vertex from s, in closure form. -/
def SingleOrbit (p : Rows n k) : Prop :=
  ∀ Q : Node n k → Prop, Q start → (∀ {x y}, Selected p x y → Q x → Q y) → ∀ v, Q v

variable {p : Rows n k} {ψ : Formula (Fin (n+1)) k}

private theorem slot (ok : Legal ψ p) (Q : Node n k → Prop)
    (step : ∀ {x y}, Selected p x y → Q x → Q y)
    (i : Fin (n+1)) (j : Fin k) (b : Bool) (dir : p.direction i 0 = b)
    (beginSlot : Q (guard i (side j b))) :
    Q (port i j b) ∧ Q (port i j (!b)) ∧ Q (guard i (side j (!b))) := by
  have front : fromGuard p i j b = true := by
    unfold fromGuard
    rw [direction_constant ok i j.castSucc, direction_constant ok i j.succ, dir]
    cases b <;> rfl
  have back : fromGuard p i j (!b) = false := by
    unfold fromGuard
    rw [direction_constant ok i j.castSucc, direction_constant ok i j.succ, dir]
    cases b <;> rfl
  have h1 := step (.fromSide front) beginSlot
  have h2 : Q (port i j (!b)) := by
    by_cases h : p.direct i j b = true
    · exact step (.across h) h1
    have enter : p.enter j = (i,b) := by
      have out := ok.outgoing i j b
      simp [bit, front, h] at out
      exact out
    exact step (.leave (return_port ok j i b enter).1) (step (.enter enter) h1)
  exact ⟨h1, h2, step (.toSide back) h2⟩

private theorem row (ok : Legal ψ p) (Q : Node n k → Prop)
    (step : ∀ {x y}, Selected p x y → Q x → Q y)
    (i : Fin (n+1)) (h : Q (entry p i)) :
    Q (exitRow p i) ∧ (∀ m, Q (guard i m)) ∧ ∀ j b, Q (port i j b) := by
  have initial := step (.beginPath i) h
  have guards (m) : Q (guard i m) := by
    cases dir : p.direction i 0
    · induction m using Fin.reverseInduction with
      | last => simpa [first, dir] using initial
      | cast j ih => exact (slot ok Q step i j false dir ih).2.2
    · induction m using Fin.induction with
      | zero => simpa [first, dir] using initial
      | succ j ih => exact (slot ok Q step i j true dir ih).2.2
  refine ⟨step (.endPath i) (guards _), guards, ?_⟩
  intro j b
  obtain ⟨h1, h2, _⟩ := slot ok Q step i j _ rfl (guards _)
  cases dir : p.direction i 0 <;> cases b <;> simp [dir] at h1 h2 <;> assumption

theorem single_orbit (ok : Legal ψ p) : SingleOrbit p := by
  intro Q startQ step
  have enter (i) : Q (entry p i) := by
    induction i using Fin.induction with
    | zero => exact step .beginRows startQ
    | succ i ih => exact step (.nextRow i) (row ok Q step _ ih).1
  have full (i) := row ok Q step i (enter i)
  intro v
  cases v with
  | start => exact startQ
  | finish => exact step .endRows (full _).1
  | endpoint i b =>
    have h := enter i
    have h' := (full i).1
    unfold entry at h
    unfold exitRow at h'
    cases dir : p.direction i 0 <;> cases b <;> simp [dir] at h h' <;> assumption
  | guard i m => exact (full i).2.1 m
  | port i j b => exact (full i).2.2 j b
  | clause j => exact step (.enter (Prod.eta (p.enter j)).symm) ((full _).2.2 _ _)

/-- The selected incidences include one spanning orbit, without subtours. -/
theorem row_certificate (ψ : Formula (Fin (n+1)) k) :
    Sat ψ ↔ ∃ p, Legal ψ p ∧ SingleOrbit p := by
  constructor
  · intro h
    obtain ⟨p, ok⟩ := encode h
    exact ⟨p, ok, single_orbit ok⟩
  · exact fun ⟨_, ok, _⟩ => decode ok


/-- The selected incidences resolve into a single-valued successor map. -/
def successor (p : Rows n k) : Node n k → Node n k
  | start => entry p 0
  | finish => start
  | endpoint i b => if b = p.direction i 0 then guard i (first k b) else
      Fin.lastCases (motive := fun _ => Node n k) finish (fun j => entry p j.succ) i
  | Node.guard i m => if p.direction i 0 then
      Fin.lastCases (motive := fun _ => Node n k) (exitRow p i) (fun j => port i j true) m
    else Fin.cases (motive := fun _ => Node n k) (exitRow p i) (fun j => port i j false) m
  | port i j b => if fromGuard p i j b = false then guard i (side j b)
      else if p.direct i j b then port i j (!b) else clause j
  | clause j => port (p.leave j).1 j (p.leave j).2

theorem functional (ok : Legal ψ p) {u v} (h : Selected p u v) : successor p u = v := by
  cases h with
  | beginRows | close => rfl
  | nextRow i => simp [successor, exitRow]
  | endRows => simp [successor, exitRow]
  | beginPath i => simp [successor, entry]
  | endPath i => cases h : p.direction i 0 <;> simp [successor, first, h]
  | @fromSide i j b h =>
    unfold fromGuard at h
    rw [direction_constant ok i j.castSucc, direction_constant ok i j.succ] at h
    cases b <;> simp at h <;> simp [successor, side, h]
  | toSide h => simp [successor, h]
  | @across i j b h =>
    have q := ok.outgoing i j b
    simp [bit,h] at q
    simp [successor,h]
    grind
  | @enter i j b h =>
    have q := ok.outgoing i j b
    simp [bit,h] at q
    simp [successor]
    grind
  | leave h => simp [successor,h]

theorem spanning (ok : Legal ψ p) (u) : ∃ t : ℕ, (successor p)^[t] start = u := by
  refine single_orbit ok (fun v => ∃ t : ℕ, (successor p)^[t] start = v) ⟨0,rfl⟩ ?_ u
  rintro a b h ⟨t, ht⟩
  exact ⟨t+1, by rw [Function.iterate_succ_apply', ht, functional ok h]⟩

theorem closed (ok : Legal ψ p) : ∃ t : ℕ, 0 < t ∧ (successor p)^[t] start = start := by
  obtain ⟨t, ht⟩ := spanning ok finish
  exact ⟨t+1, Nat.succ_pos _, by rw [Function.iterate_succ_apply', ht]; rfl⟩


theorem predecessor (ok : Legal ψ p) (x) : ∃ y, Selected p y x :=
  single_orbit ok (fun u => ∃ v, Selected p v u) ⟨finish,.close⟩
    (fun {_ _} h _ => ⟨_,h⟩) x

theorem permutation (ok : Legal ψ p) : Function.Bijective (successor p) := by
  apply Finite.surjective_iff_bijective.mp
  intro u
  obtain ⟨v,h⟩ := predecessor ok u
  exact ⟨v,functional ok h⟩

theorem follows_selected (ok : Legal ψ p) (u) : Selected p u (successor p u) := by
  obtain ⟨v,h⟩ := predecessor ok (successor p u)
  have := (permutation ok).1 (functional ok h)
  exact this ▸ h


/-- The input graph has both orientations in each row, all four
junctions between adjacent rows, and exactly the literal detours. -/
inductive Arc (ψ : Formula (Fin (n+1)) k) : Node n k → Node n k → Prop
  | beginRows (b) : Arc ψ start (endpoint 0 b)
  | nextRow (i : Fin n) (b c) : Arc ψ (endpoint i.castSucc b) (endpoint i.succ c)
  | endRows (b) : Arc ψ (endpoint (Fin.last n) b) finish
  | close : Arc ψ finish start
  | beginPath (i b) : Arc ψ (endpoint i b) (guard i (first k b))
  | endPath (i b) : Arc ψ (guard i (first k b)) (endpoint i b)
  | fromSide (i j b) : Arc ψ (guard i (side j b)) (port i j b)
  | toSide (i j b) : Arc ψ (port i j b) (guard i (side j b))
  | across (i j b) : Arc ψ (port i j b) (port i j (!b))
  | enter {i j b} : (∃ t, ψ j t = (i,b)) → Arc ψ (port i j b) (clause j)
  | leave {i j b} : (∃ t, ψ j t = (i,!b)) → Arc ψ (clause j) (port i j b)

theorem selected_arc (ok : Legal ψ p) {u v} (h : Selected p u v) : Arc ψ u v := by
  cases h with
  | beginRows => exact .beginRows _
  | nextRow i => exact .nextRow i _ _
  | endRows => exact .endRows _
  | close => exact .close
  | beginPath i => exact .beginPath i _
  | endPath i => exact .endPath i _
  | fromSide _ => exact .fromSide _ _ _
  | toSide _ => exact .toSide _ _ _
  | across _ => exact .across _ _ _
  | @enter i j b h => exact .enter (by rw [← h]; exact ok.inClause j)
  | @leave i j b h => exact .leave (by simpa [h] using ok.outClause j)

def Hamiltonian (ψ : Formula (Fin (n+1)) k) : Prop :=
  ∃ f : Node n k → Node n k, Function.Bijective f ∧ (∀ v, Arc ψ v (f v)) ∧
    ∀ v, ∃ t : ℕ, f^[t] start = v

theorem sat_spanning_cycle (sat : Sat ψ) : Hamiltonian ψ := by
  obtain ⟨p, ok⟩ := encode sat
  exact ⟨successor p, permutation ok, fun u => selected_arc ok (follows_selected ok u),
    spanning ok⟩


def left (i : Fin (n+1)) (m : Fin (k+1)) : Node n k :=
  Fin.cases (motive := fun _ => Node n k) (endpoint i true) (fun j => port i j false) m

def right (i : Fin (n+1)) (m : Fin (k+1)) : Node n k :=
  Fin.lastCases (motive := fun _ => Node n k) (endpoint i false) (fun j => port i j true) m

theorem neighbors {i m v} (h : Arc ψ v (guard i m) ∨ Arc ψ (guard i m) v) :
    v = left i m ∨ v = right i m := by
  rcases h with h|h <;> cases h <;> rename_i b <;> cases b <;>
    simp [left,right,side,first]

theorem port_in {i j b v} (h : Arc ψ v (port i j b)) :
    v = guard i (side j b) ∨ v = port i j (!b) ∨ v = clause j := by
  cases h <;> simp

theorem port_out {i j b v} (h : Arc ψ (port i j b) v) :
    v = guard i (side j b) ∨ v = port i j (!b) ∨ v = clause j := by
  cases h <;> simp

theorem guard_direction (f : Node n k ≃ Node n k) (hf : ∀ v, Arc ψ v (f v))
    (span : ∀ v, ∃ t : ℕ, (⇑f)^[t] start = v) (i m) :
    let g := Node.guard i m
    (f.symm g = left i m ∧ f g = right i m) ∨
    (f.symm g = right i m ∧ f g = left i m) := by
  let g : Node n k := Node.guard i m
  have prev := hf (f.symm g)
  rw [Equiv.apply_symm_apply] at prev
  refine guard_forced f.symm f g _ _ (neighbors (.inl prev)) (neighbors (.inr (hf g))) ?_
  intro eq
  have no : start ≠ f g := by
    intro h
    have := hf g
    rw [← h] at this
    unfold g at this
    cases this
  have loop : f (f g) = g := by rw [← eq, Equiv.apply_symm_apply]
  have avoid (t : ℕ) : (⇑f)^[t] start ≠ g ∧ (⇑f)^[t] start ≠ f g := by
    induction t with
    | zero => exact ⟨by simp [g], no⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨fun h => ih.2 (f.injective (h.trans loop.symm)), fun h => ih.1 (f.injective h)⟩
  obtain ⟨t, ht⟩ := span g
  exact (avoid t).1 ht

theorem degree {i j b} {v : Node n k} (h :
    v = guard i (side j b) ∨ v = port i j (!b) ∨ v = clause j) :
    bit (v = guard i (side j b)) + bit (v = port i j (!b)) + bit (v = clause j) = 1 := by
  rcases h with rfl|rfl|rfl <;> simp [bit]


theorem left_ne_right (i : Fin (n+1)) (m : Fin (k+1)) :
    left i m ≠ right i m := by
  suffices ∀ m' : Fin (k+1), left i m ≠ right i m' by apply this
  intro m'
  cases m using Fin.cases <;> cases m' using Fin.lastCases <;> simp [left,right]

theorem clause_in {j v} (h : Arc ψ v (clause j)) :
    ∃ a : Fin (n+1) × Bool, (∃ t, ψ j t = a) ∧ v = port a.1 j a.2 := by
  cases h with
  | @enter i _ b h => exact ⟨(i,b),h,rfl⟩

theorem clause_out {j v} (h : Arc ψ (clause j) v) :
    ∃ a : Fin (n+1) × Bool, (∃ t, ψ j t = (a.1,!a.2)) ∧ v = port a.1 j a.2 := by
  cases h with
  | @leave i _ b h => exact ⟨(i,b),h,rfl⟩

theorem project (f : Node n k ≃ Node n k) (hf : ∀ v, Arc ψ v (f v))
    (span : ∀ v, ∃ t : ℕ, (⇑f)^[t] start = v) : ∃ p, Legal ψ p := by
  have prev (v) : Arc ψ (f.symm v) v := by simpa using hf (f.symm v)
  choose enter he pe using fun j => clause_in (prev (clause j))
  choose leave hl pl using fun j => clause_out (hf (clause j))
  let p : Rows n k := {
    direction := fun i m => decide (f (guard i m) = right i m)
    direct := fun i j b => decide (f (port i j b) = port i j (!b))
    enter := enter, leave := leave }
  have fromG (i j b) :
      (fromGuard p i j b = true ↔ f.symm (port i j b) = guard i (side j b)) ∧
      (fromGuard p i j b = false ↔ f (port i j b) = guard i (side j b)) := by
    have d := guard_direction f hf span i (side j b)
    have ne := left_ne_right i (side j b)
    rw [Equiv.symm_apply_eq, Equiv.apply_eq_iff_eq_symm_apply]
    have a : port i j b = (if b then right i (side j b) else left i (side j b)) := by
      cases b <;> simp [left,right,side]
    rw [a]
    cases b <;> simp [side, fromGuard, p] at d ne ⊢ <;> grind
  refine ⟨p,he,hl,?_,?_⟩
  · intro i j b
    have g := degree (port_in (prev (port i j b)))
    have a : p.leave j = (i,b) ↔ f.symm (port i j b) = clause j := by
      rw [Equiv.symm_apply_eq, pl]
      simp [p, Prod.ext_iff, eq_comm]
    have d : p.direct i j (!b) = true ↔ f.symm (port i j b) = port i j (!b) := by
      rw [Equiv.symm_apply_eq]
      simp [p, eq_comm]
    simp only [bit, (fromG i j b).1, d, a]
    exact g
  · intro i j b
    have g := degree (port_out (hf (port i j b)))
    have a : p.enter j = (i,b) ↔ f (port i j b) = clause j := by
      rw [Equiv.apply_eq_iff_eq_symm_apply, pe]
      simp [p, Prod.ext_iff, eq_comm]
    have d : p.direct i j b = true ↔ f (port i j b) = port i j (!b) := by simp [p]
    simp only [bit, (fromG i j b).2, d, a]
    exact g

theorem sat_iff_hamiltonian (ψ : Formula (Fin (n+1)) k) : Sat ψ ↔ Hamiltonian ψ := by
  refine ⟨sat_spanning_cycle, ?_⟩
  rintro ⟨f,bij,hf,span⟩
  exact (incidence_equivalence ψ).mpr (project (Equiv.ofBijective f bij) hf span)

end Kleinberg.HamiltonianGadget
