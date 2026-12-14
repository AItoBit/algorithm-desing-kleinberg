import Classes

/-! # Polynomial space, exhaustive search and alternating games

The polynomial time and oracle interfaces are those of Chapter 8. Resource
charges account for the maximum live stack, reusing each child's workspace.
This counts machine cells under an explicit per-frame bound, independently
of compiler optimizations of the Lean evaluator. -/

namespace Kleinberg.Space
open Kleinberg.Complexity

def stack (frame : ℕ) : ℕ → ℕ
  | 0 => frame
  | d+1 => frame + max (stack frame d) (stack frame d)

theorem stack_exact (frame d : ℕ) : stack frame d = (d + 1) * frame := by
  induction d with
  | zero => simp [stack]
  | succ d ih => simp [stack, ih]; ring

/-- Try every binary certificate of length at most n, including the empty
string. The accumulator is a reversed path. -/
def search (f : Word → Bool) : ℕ → Word → Bool
  | 0, w => f w
  | n+1, w => f w || search f n (false :: w) || search f n (true :: w)

theorem search_iff (f : Word → Bool) (n : ℕ) (w : Word) :
    search f n w = true ↔ ∃ t : Word, t.length ≤ n ∧ f (t ++ w) = true := by
  induction n generalizing w with
  | zero => simp [search]
  | succ n ih =>
    simp only [search, Bool.or_eq_true, ih]
    constructor
    · rintro ((h | ⟨t,hl,ht⟩) | ⟨t,hl,ht⟩)
      · exact ⟨[], Nat.zero_le _, h⟩
      · exact ⟨t ++ [false], by simpa, by simpa⟩
      · exact ⟨t ++ [true], by simpa, by simpa⟩
    · rintro ⟨t,hl,ht⟩
      induction t using List.reverseRecOn with
      | nil => exact .inl (.inl ht)
      | append_singleton t b _ =>
        simp at hl ht
        cases b
        · exact .inl (.inr ⟨t,hl,ht⟩)
        · exact .inr ⟨t,hl,ht⟩

/-- Operational assumptions. A time-t algorithm can touch at most t
work cells. The enumeration machine uses polynomial workspace per frame,
including all verifier storage. -/
structure Machine (M : Model) where
  fits : Language → (ℕ → ℕ) → Prop
  time : ∀ X, M.fast X → ∃ p : Bound, fits X p.eval
  enumerate : ∀ B, M.verifies B → ∀ p : Bound, ∃ f : Bound,
    fits (fun x => search (B x) (p.eval x.length) [])
      (fun n => stack (f.eval n) (p.eval n))
  negate : ∀ X p, fits X p → fits (complement X) p

variable {M : Model}

def PSPACE (T : Machine M) : Set Language :=
  {X | ∃ p : Bound, T.fits X p.eval}

/-- (9.1) -/
theorem p_in_space (T : Machine M) : P M ⊆ PSPACE T := fun X h => T.time X h

theorem stack_program (T : Machine M) (X : Language) (f d : Bound)
    (h : T.fits X (fun n => stack (f.eval n) (d.eval n))) : X ∈ PSPACE T := by
  refine ⟨.mul (.add d (.const 1)) f, ?_⟩
  simpa only [stack_exact, Bound.eval] using h

/-- (9.2–3) All polynomial certificate checks, including testing 3-CNF
assignments, can be searched in polynomial space. -/
theorem np_in_space (T : Machine M) : NP M ⊆ PSPACE T := by
  rintro X ⟨B,p,v,spec⟩
  obtain ⟨f,h⟩ := T.enumerate B v p
  have eq : X = fun x => search (B x) (p.eval x.length) [] := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [spec, search_iff, Yes]
  rw [eq]
  exact stack_program T _ f p h

theorem conp_in_space (T : Machine M) : coNP M ⊆ PSPACE T := by
  intro X hx
  obtain ⟨p,hp⟩ := np_in_space T (show complement X ∈ NP M from hx)
  have he : complement (complement X) = X := by ext x; simp [complement]
  exact ⟨p, he ▸ T.negate _ _ hp⟩

/-- Matrix evaluated at a complete assignment. Side true is the universal
player, who aims to falsify the matrix. -/
def quant (f : Word → Bool) : ℕ → Bool → Word → Bool
  | 0, _, w => f w
  | n+1, s, w =>
    let left := quant f n (!s) (false :: w)
    let right := quant f n (!s) (true :: w)
    if s then left && right else left || right

def strategy (f : Word → Bool) : ℕ → Bool → Word → Prop
  | 0, _, w => f w = true
  | n+1, s, w =>
    if s then ∀ b, strategy f n (!s) (b :: w)
    else ∃ b, strategy f n (!s) (b :: w)

/-- (9.10) The two problems use exactly the same instance. -/
theorem quant_iff (f : Word → Bool) (n : ℕ) (s : Bool) (w : Word) :
    quant f n s w = true ↔ strategy f n s w := by
  induction n generalizing s w with
  | zero => rfl
  | succ n ih => cases s <;> simp [quant, strategy, ih, Bool.forall_bool, Bool.exists_bool]

def CompleteSpace (T : Machine M) (X : Language) :=
  X ∈ PSPACE T ∧ ∀ Y ∈ PSPACE T, Reduces M Y X

/-- (9.4), (9.9) Membership follows from sequential depth-first evaluation.
The hardness theorem cited in the text (Stockmeyer–Meyer) is a hypothesis.
The encoding and its per-frame cost are machine parameters. -/
theorem qsat_complete (T : Machine M) (matrix : Word → Word → Bool) (vars : Word → ℕ)
    (frame depth : Bound) (Q : Language)
    (code : Q = fun x => quant (matrix x) (vars x) false [])
    (cost : T.fits (fun x => quant (matrix x) (vars x) false [])
      (fun n => stack (frame.eval n) (depth.eval n)))
    (hard : ∀ Y ∈ PSPACE T, Reduces M Y Q) : CompleteSpace T Q :=
  ⟨code.symm ▸ stack_program T _ frame depth cost, hard⟩

theorem same_instance (M : Model) (matrix : Word → Word → Bool) (vars : Word → ℕ)
    (Q C : Language) (q : ∀ x, Q x = quant (matrix x) (vars x) false [])
    (c : ∀ x, C x = true ↔ strategy (matrix x) (vars x) false []) :
    Reduces M Q C ∧ Reduces M C Q := by
  have eq : Q = C := funext fun x => Bool.eq_iff_iff.mpr (by rw [q, quant_iff, c])
  subst C
  exact ⟨reflexive M Q, reflexive M Q⟩


/-! ## Competitive Facility Location

The current player can take any available vertex, deleting its closed
neighborhood. Player two wins when their own score reaches the target.
A play needs at most one round per vertex. -/

variable {V : Type} (adj : V → V → Prop) (weight : V → ℕ)

def take (s : Set V) (x : V) := {y | y ∈ s ∧ ¬adj x y}

/-- True means player two has a forced win. -/
def win : ℕ → Bool → ℕ → Set V → Prop
  | 0, _, b, _ => b = 0
  | d+1, turn, b, s => b = 0 ∨ s.Nonempty ∧
    if turn then ∃ x ∈ s, win d false (b - weight x) (take adj s x)
    else ∀ x ∈ s, win d true b (take adj s x)

theorem met (d : ℕ) (turn : Bool) (s : Set V) : win adj weight d turn 0 s := by
  cases d
  · rfl
  · exact Or.inl rfl

/-- After picking any vertex the remaining list is strictly shorter. -/
theorem smaller [DecidableRel adj] (self : ∀ x, adj x x)
    (xs : List V) (x : V) (hx : x ∈ xs) :
    (xs.filter (fun y => decide (¬adj x y))).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x,hx,by simp [self]⟩

def play [DecidableRel adj] : ℕ → Bool → ℕ → List V → Bool
  | 0, _, b, _ => b == 0
  | d+1, turn, b, xs =>
    let next := fun x => xs.filter (fun y => decide (¬adj x y))
    b == 0 || (!xs.isEmpty &&
      if turn then xs.any fun x => play d false (b - weight x) (next x)
      else xs.all fun x => play d true b (next x))

theorem play_correct [DecidableRel adj] (d : ℕ) (turn : Bool) (b : ℕ) (xs : List V) :
    play adj weight d turn b xs = true ↔ win adj weight d turn b {x | x ∈ xs} := by
  induction d generalizing turn b xs with
  | zero => simp [play,win]
  | succ d ih =>
    have e : ({x | x ∈ xs} : Set V).Nonempty ↔ xs ≠ [] := by
      cases xs <;> simp [Set.Nonempty]
    cases turn <;> simp [play, win, e, ih, take]

/-- (9.5) With frame size including the graph, next-move iterator and score,
sequential minimax stores at most one frame per vertex plus the base case. -/
theorem facility_space (S : ℕ → ℕ) (frame : ℕ)
    (base : S 0 ≤ frame) (step : ∀ n, S (n+1) ≤ frame + S n) (n : ℕ) :
    S n ≤ (n + 1) * frame := by
  induction n with
  | zero => simpa
  | succ n ih => exact (step n).trans (by nlinarith)

section Budget
variable {slot : V → ℕ} {price : ℕ → ℕ}

theorem underfunded (same : ∀ x y, slot x = slot y → adj x y)
    (fuel : ℕ) (turn : Bool) (s : Set V) (b : ℕ) (slots : Finset ℕ)
    (hs : ∀ x ∈ s, slot x ∈ slots) (hb : ∑ i ∈ slots, price i < b) :
    ¬win adj (price ∘ slot) fuel turn b s := by
  induction fuel generalizing turn s b slots with
  | zero => simp [win]; omega
  | succ d ih =>
    intro hw
    rw [win] at hw
    rcases hw with eq | ⟨⟨x,hx⟩,h⟩
    · omega
    have step : ∀ y ∈ s, ∀ z ∈ take adj s y, slot z ∈ slots.erase (slot y) := by
      intro y _ z hz
      exact Finset.mem_erase.mpr ⟨fun he => hz.2 (same y z he.symm), hs z hz.1⟩
    cases turn with
    | false =>
      apply ih true _ b _ (step x hx) _ (h x hx)
      have := Finset.add_sum_erase slots price (hs x hx)
      omega
    | true =>
      obtain ⟨y,hy,hyw⟩ := h
      apply ih false _ _ _ (step y hy) _ hyw
      have := Finset.add_sum_erase slots price (hs y hy)
      simp only [Function.comp_apply]
      omega

end Budget

namespace Gadget

/-! A variable with index i is assigned in decreasing order. Slot numbers
0,...,k-1 are clause vertices. Slot k+i contains the two opposite literals.
Each clause records its sign at each variable, or none if absent. This
excludes tautologies. The argument works for clauses of any length. -/

abbrev Node (k : ℕ) := Sum (ℕ × Bool) (Fin k)
abbrev Formula (k : ℕ) := Fin k → ℕ → Option Bool
variable {k : ℕ} (F : Formula k)

def slot : Node k → ℕ
  | .inl (i,_) => k+i
  | .inr j => j.val

def price (k : ℕ) (i : ℕ) := if i < k then 1 else (k+2)^(i-k+1)

def edge : Node k → Node k → Prop
  | .inl (i,_), .inl (j,_) => i = j
  | .inl (i,b), .inr j | .inr j, .inl (i,b) => F j i = some b
  | .inr i, .inr j => i = j

theorem same (x y : Node k) (h : slot x = slot y) : edge F x y := by
  rcases x with (⟨x,b⟩ | x) <;> rcases y with (⟨y,c⟩ | y) <;>
    simp [slot, edge] at * <;> omega

def live (n : ℕ) (A : Set (Fin k)) : Set (Node k)
  | .inl (i,_) => i < n
  | .inr j => j ∈ A

def rem (A : Set (Fin k)) (n : ℕ) (b : Bool) := {j | j ∈ A ∧ F j n ≠ some b}

theorem remove (A : Set (Fin k)) (n : ℕ) (b : Bool) :
    take (edge F) (live (n+1) A) (.inl (n,b)) = live n (rem F A n b) := by
  ext x
  rcases x with ⟨i,a⟩ | j
  · change (i < n+1 ∧ ¬ n = i) ↔ i < n
    omega
  · rfl

def cost (k n : ℕ) := ∑ i ∈ Finset.range (k+n), price k i

@[simp] theorem high (k n : ℕ) : price k (k+n) = (k+2)^(n+1) := by
  simp [price]

theorem cost_step (k n : ℕ) : cost k (n+1) = cost k n + (k+2)^(n+1) := by
  simp [cost, ← Nat.add_assoc, Finset.sum_range_succ]

theorem smaller_slots (k n : ℕ) : cost k n + 1 < (k+2)^(n+1) := by
  induction n with
  | zero =>
    have eq : cost k 0 = ∑ _i ∈ Finset.range k, (1:ℕ) := by
      unfold cost
      apply Finset.sum_congr rfl
      intro i hi
      exact if_pos (Finset.mem_range.mp hi)
    simp [eq]
  | succ n ih =>
    rw [cost_step, pow_succ _ (n+1)]
    nlinarith

def target (k : ℕ) : ℕ → Bool → ℕ
  | 0, _ => 1
  | n+1, s => target k n (!s) + if s then (k+2)^(n+1) else 0

theorem residual (k n : ℕ) (s : Bool) : 0 < target k n s ∧ target k n s ≤ cost k n + 1 := by
  induction n generalizing s with
  | zero => simp [target]
  | succ n ih =>
    have := ih (!s)
    rw [target,cost_step]
    split <;> omega



abbrev gain (k : ℕ) := price k ∘ (slot (k := k))

/-- After a deviation either both literals survive or a clause move
can block at most one literal. -/
theorem reply {n : ℕ} {A : Set (Fin k)} {x : Node k}
    (skip : slot x ≠ k+n) :
    ∃ b, (.inl (n,b)) ∈ take (edge F) (live (n+1) A) x := by
  rcases x with ⟨i,a⟩ | j
  · exact ⟨false,Nat.lt_succ_self _,by simp [slot] at skip; exact skip⟩
  · by_cases h : F j n = some false
    · exact ⟨true,Nat.lt_succ_self _,by simp [edge,h]⟩
    · exact ⟨false,Nat.lt_succ_self _,h⟩

theorem skip_second {n : ℕ} {A : Set (Fin k)} {x : Node k} (d : ℕ)
    (hx : x ∈ live (n+1) A) (skip : slot x ≠ k+n) :
    ¬ win (edge F) (gain k) (d+1) false (target k (n+1) true - gain k x)
      (take (edge F) (live (n+1) A) x) := by
  obtain ⟨b,hb⟩ := reply F (A := A) skip
  have lower : ∀ z ∈ live (n+1) A, slot z ≠ k+n → slot z ∈ Finset.range (k+n) := by
    rintro (⟨j,a⟩ | j) hz hs
    · change j < n+1 at hz
      simp [slot] at *
      omega
    · simp [slot]; omega
  have hx' := lower x hx skip
  have eq := Finset.add_sum_erase _ (price k) hx'
  have budget := smaller_slots k n
  unfold cost at budget
  have lt : ∑ i ∈ (Finset.range (k+n)).erase (slot x), price k i <
      target k (n+1) true - gain k x := by
    simp only [target, if_true, gain, Function.comp_apply]
    omega
  rw [win]
  rintro (e | ⟨_,h⟩)
  · omega
  · apply underfunded _ (same F) d true _ _ _ _ lt (h _ hb)
    intro z hz
    refine Finset.mem_erase.mpr ⟨fun he => hz.1.2 (same F _ _ he.symm), lower z hz.1.1 ?_⟩
    exact fun he => hz.2 (same F _ _ he.symm)

theorem skip_first {n : ℕ} {A : Set (Fin k)} {x : Node k} (d : ℕ)
    (skip : slot x ≠ k+n) :
    win (edge F) (gain k) (d+1) true (target k (n+1) false)
      (take (edge F) (live (n+1) A) x) := by
  obtain ⟨b,hb⟩ := reply F (A := A) skip
  rw [win]
  refine Or.inr ⟨⟨_,hb⟩, ?_⟩
  simp only [if_true]
  refine ⟨_,hb,?_⟩
  have lt := (residual k n true).2.trans_lt (smaller_slots k n)
  simp only [target, Bool.false_eq_true, if_false, Bool.not_false, Nat.add_zero, gain,
    Function.comp_apply, slot, high, Nat.sub_eq_zero_of_le lt.le]
  exact met _ _ _ _ _

/-- Player two can force some clause to remain unsatisfied. -/
def spoil : ℕ → Bool → Set (Fin k) → Prop
  | 0, _, A => A.Nonempty
  | n+1, s, A =>
    if s then ∃ b, spoil n false (rem F A n b)
    else ∀ b, spoil n true (rem F A n b)

def lastSecond : ℕ → Bool → Prop
  | 0, s => s = true
  | n+1, s => lastSecond n (!s)

/-- (9.11) Complete strategy correspondence for the weighted graph.
The graph permits arbitrary legal moves, including out-of-order choices.
An odd number of variables leaves the final clause move to player two. -/
theorem correspondence (n : ℕ) (s : Bool) (A : Set (Fin k)) (d : ℕ)
    (enough : n < d) (turn : lastSecond n s) :
    win (edge F) (gain k) d s (target k n s) (live n A) ↔ spoil F n s A := by
  induction n generalizing s A d with
  | zero =>
    change s = true at turn
    subst s
    cases d with
    | zero => omega
    | succ d =>
      simp only [win, target, spoil, if_true, Nat.one_ne_zero, false_or]
      constructor
      · rintro ⟨⟨x,hx⟩,_⟩
        rcases x with ⟨i,b⟩ | j
        · exact False.elim ((Nat.not_lt_zero i) hx)
        · exact ⟨j,hx⟩
      · rintro ⟨j,hj⟩
        refine ⟨⟨.inr j,hj⟩,.inr j,hj,?_⟩
        simp only [gain,Function.comp_apply,slot,price,if_pos j.isLt,Nat.sub_self]
        exact met _ _ _ _ _
  | succ n ih =>
    obtain _ | _ | d := d
    · omega
    · omega
    have ne := (residual k (n+1) s).1.ne'
    have hne : (live (n+1) A).Nonempty := ⟨.inl (n,false),Nat.lt_succ_self _⟩
    rw [win,spoil, or_iff_right ne, and_iff_right hne]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      constructor
      · intro all b
        have h := all (.inl (n,b)) (Nat.lt_succ_self _)
        rw [remove] at h
        simp only [target, Bool.false_eq_true, if_false, Bool.not_false, Nat.add_zero] at h
        exact (ih true _ _ (by omega) turn).mp h
      · intro all x hx
        by_cases he : slot x = k+n
        · rcases x with ⟨i,b⟩ | j
          · simp [slot] at he
            subst i
            rw [remove]
            simp only [target, Bool.false_eq_true, if_false, Bool.not_false, Nat.add_zero]
            exact (ih true _ _ (by omega) turn).mpr (all b)
          · simp [slot] at he
            omega
        · exact skip_first F _ he
    | true =>
      simp only [if_true]
      constructor
      · rintro ⟨x,hx,hw⟩
        by_cases he : slot x = k+n
        · rcases x with ⟨i,b⟩ | j
          · simp [slot] at he
            subst i
            rw [remove] at hw
            simp only [gain, Function.comp_apply, slot, high, target, if_true,
              Bool.not_true, Nat.add_sub_cancel] at hw
            exact ⟨b,(ih false _ _ (by omega) turn).mp hw⟩
          · simp [slot] at he
            omega
        · exact False.elim (skip_second F d hx he hw)
      · rintro ⟨b,hb⟩
        refine ⟨.inl (n,b), Nat.lt_succ_self _, ?_⟩
        rw [remove]
        simp only [gain, Function.comp_apply, slot, high, target, if_true, Bool.not_true,
          Nat.add_sub_cancel]
        exact (ih false _ _ (by omega) turn).mpr hb


/-- A clause survives if none of its literals was made true. The head
of the completed assignment carries the index-zero variable. -/
def survives (j : Fin k) : ℕ → Word → Prop
  | _, [] => True
  | i, a :: w => F j i ≠ some a ∧ survives j (i+1) w

noncomputable def matrix (w : Word) : Bool := by
  classical
  exact decide (¬∃ j, survives F j 0 w)

theorem spoil_iff (n : ℕ) (s : Bool) (w : Word) :
    spoil F n s {j | survives F j n w} ↔ ¬strategy (matrix F) n s w := by
  classical
  induction n generalizing s w with
  | zero => simp [spoil, strategy, matrix, Set.Nonempty]
  | succ n ih =>
    have e : ∀ b, rem F {j | survives F j (n+1) w} n b =
        {j | survives F j n (b :: w)} := by
      intro b; ext j; simp [rem,survives,and_comm]
    cases s <;> simp [spoil,strategy,e,ih,imp_iff_not_or]

theorem reduction (n d : ℕ) (enough : n < d) (turn : lastSecond n false) :
    win (edge F) (gain k) d false (target k n false) (live n Set.univ) ↔
      quant (matrix F) n false [] = false := by
  have eq : Set.univ = {j | survives F j n []} := by ext j; simp [survives]
  rw [correspondence _ _ _ _ _ enough turn,eq,spoil_iff,←quant_iff]
  simp

end Gadget

open Gadget

/-- (9.11) Lift the game reduction to languages. The two games ask about
opposite players. Consequently the oracle response is negated. Assumptions
expose the bit encoding, its polynomial construction cost, and the space
costs of graph minimax; the hard source language is the cited result (9.9). -/
theorem facility_complete (T : Machine M) (Q G : Language)
    (hard : CompleteSpace T Q) (negative : M.oracle complement)
    (vars clauses fuel : Word → ℕ) (F : ∀ x, Formula (clauses x))
    (turn : ∀ x, lastSecond (vars x) false) (enough : ∀ x, vars x < fuel x)
    (source : ∀ x, Q x = quant (matrix (F x)) (vars x) false [])
    (build : Word → Word) (efficient : M.mapping build)
    (encoding : ∀ x, G (build x) = true ↔ win (edge (F x)) (gain (clauses x)) (fuel x)
      false (target (clauses x) (vars x) false) (live (vars x) Set.univ))
    (frame depth : Bound) (cost : T.fits G (fun n => stack (frame.eval n) (depth.eval n))) :
    CompleteSpace T G := by
  have red : Reduces M Q G := by
    refine ⟨_, M.substitute _ _ negative (M.oneQuery _ efficient), ?_⟩
    ext x
    have e := (encoding x).trans (reduction (F x) _ _ (enough x) (turn x))
    simp only [complement,source]
    revert e
    cases G (build x) <;> cases quant (matrix (F x)) (vars x) false [] <;> simp
  exact ⟨stack_program T _ frame depth cost, fun Y hY => (hard.2 Y hY).trans red⟩

end Kleinberg.Space


