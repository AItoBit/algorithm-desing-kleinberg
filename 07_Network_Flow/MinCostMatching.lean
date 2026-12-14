import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Kleinberg & Tardos, §7.13. Minimum-cost matching and prices -/

namespace Kleinberg.Flow.MinCostMatching

variable {X Y : Type*} {E : X → Y → Prop} {c : X → Y → ℝ}
  {M N : List (X × Y)} {x : X} {r : ℝ}

def Matching (M : List (X × Y)) : Prop :=
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup

def total (c : X → Y → ℝ) (M : List (X × Y)) :=
  (M.map fun e => c e.1 e.2).sum

/-- An alternating exchange starts at a free x. Each internal step takes
an occupied y, displaces its owner and continues from that newly free owner.
The final forward edge takes a free y. -/
inductive Augment (E : X → Y → Prop) (c : X → Y → ℝ) :
    X → List (X × Y) → List (X × Y) → ℝ → Prop where
  | finish {x y M} (free : x ∉ M.map Prod.fst) (vacant : y ∉ M.map Prod.snd)
      (edge : E x y) : Augment E c x M ((x,y)::M) (c x y)
  | move {x y z M rest N r} (free : x ∉ M.map Prod.fst) (edge : E x y)
      (back : M.Perm ((z,y)::rest)) (tail : Augment E c z ((x,y)::rest) N r) :
      Augment E c x M N (c x y - c z y + r)

/-- (7.61) Reversed edges carry the negative of their original cost. -/
theorem Augment.correct (aug : Augment E c x M N r) (hm : Matching M) :
    Matching N ∧ N.length = M.length + 1 ∧ total c N = total c M + r := by
  induction aug with
  | finish free vacant _ =>
    exact ⟨⟨List.nodup_cons.mpr ⟨free,hm.1⟩,List.nodup_cons.mpr ⟨vacant,hm.2⟩⟩,
      rfl, by simp [total,add_comm]⟩
  | @move x y z M rest N r free _ back _ ih =>
    have left := back.map Prod.fst
    have right := back.map Prod.snd
    have fresh := mt left.mem_iff.mpr free
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    have usable : Matching ((x,y)::rest) :=
      ⟨List.nodup_cons.mpr ⟨fresh.2,(List.nodup_cons.mp (left.nodup_iff.mp hm.1)).2⟩,
       right.nodup_iff.mp hm.2⟩
    obtain ⟨ok,len,cost⟩ := ih usable
    have old : total c M = c z y + total c rest := by
      unfold total
      rw [(back.map _).sum_eq, List.map_cons, List.sum_cons]
    refine ⟨ok,by rw [back.length_eq]; exact len,?_⟩
    rw [old, cost]
    simp only [total,List.map_cons,List.sum_cons]
    ring

/-! ### Alternating cycles and optimality

A perfect matching is an equivalence f. A directed alternating cycle sends
each displaced x to f(σ x) for a single cycle σ. Suppressing the intervening
Y nodes gives the permutation description below. Fixed points contribute zero.
-/

section Cycles

variable [Fintype X] {f : X ≃ Y}

def Allowed (E : X → Y → Prop) (f : X ≃ Y) : Prop := ∀ x, E x (f x)

def cost (c : X → Y → ℝ) (f : X ≃ Y) : ℝ := ∑ x, c x (f x)

def Minimum (E : X → Y → Prop) (c : X → Y → ℝ) (f : X ≃ Y) : Prop :=
  Allowed E f ∧ ∀ g, Allowed E g → cost c f ≤ cost c g

def change (c : X → Y → ℝ) (f : X ≃ Y) (σ : Equiv.Perm X) : ℝ :=
  ∑ x, (c x (f (σ x)) - c x (f x))

theorem change_eq (c : X → Y → ℝ) (f : X ≃ Y) (σ : Equiv.Perm X) :
    change c f σ = cost c (σ.trans f) - cost c f := by
  simp [change,cost,Finset.sum_sub_distrib]

/-- (7.62) A negative alternating cycle yields a cheaper perfect matching. -/
theorem negative_cycle {σ : Equiv.Perm X} (valid : Allowed E (σ.trans f))
    (negative : change c f σ < 0) : ¬ Minimum E c f := by
  intro optimum
  rw [change_eq] at negative
  exact not_lt_of_ge (optimum.2 _ valid) (sub_neg.mp negative)

private theorem disjoint_change (c : X → Y → ℝ) (f : X ≃ Y)
    {σ τ : Equiv.Perm X} (sep : σ.Disjoint τ) :
    change c f (σ * τ) = change c f σ + change c f τ := by
  unfold change
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases sep x with fixed | fixed
  · rw [sep.commute.eq, Equiv.Perm.mul_apply, fixed]
    simp
  · rw [Equiv.Perm.mul_apply, fixed]
    simp

/-- (7.63) Decompose any competitor into disjoint alternating cycles. -/
theorem no_negative_cycle (valid : Allowed E f)
    (none : ∀ σ : Equiv.Perm X, σ.IsCycle → Allowed E (σ.trans f) → 0 ≤ change c f σ) :
    Minimum E c f := by
  have all (π : Equiv.Perm X) : Allowed E (π.trans f) → 0 ≤ change c f π := by
    induction π using Equiv.Perm.cycle_induction_on with
    | base_one => simp [change]
    | base_cycles σ cycle => exact none σ cycle
    | induction_disjoint σ τ sep _ ih₁ ih₂ =>
      intro ok
      rw [disjoint_change c f sep]
      apply add_nonneg
      · apply ih₁
        intro x
        change E x (f (σ x))
        rcases sep x with a | b
        · rw [a]; exact valid x
        · have := ok x
          simpa only [Equiv.trans_apply,Equiv.Perm.mul_apply,b] using this
      · apply ih₂
        intro x
        change E x (f (τ x))
        rcases sep x with a | b
        · rw [sep.commute.eq] at ok
          simpa only [Equiv.trans_apply,Equiv.Perm.mul_apply,a] using ok x
        · rw [b]; exact valid x
  refine ⟨valid,fun g hg => ?_⟩
  have eq : (g.trans f.symm).trans f = g := by ext x; simp
  have bound := all (g.trans f.symm) (by rw [eq]; exact hg)
  rw [change_eq,eq] at bound
  exact sub_nonneg.mp bound

end Cycles

/-! ### Reduced costs and the price update -/

structure Prices (E : X → Y → Prop) (c : X → Y → ℝ) (M : List (X × Y))
    (p : X → ℝ) (q : Y → ℝ) : Prop where
  free : ∀ x, x ∉ M.map Prod.fst → p x = 0
  feasible : ∀ x y, E x y → q y ≤ p x + c x y
  tight : ∀ x y, (x,y) ∈ M → q y = p x + c x y

variable {p a : X → ℝ} {q b : Y → ℝ}

/-- The residual directions alternate. The two cost indices record the
original and reweighted cost along the same route. -/
inductive Route {V : Type*} (arc : V → V → Prop) (w : V → V → ℝ) (π : V → ℝ) :
    V → V → ℝ → ℝ → Prop where
  | start (x) : Route arc w π x x 0 0
  | step {x y z c r} (e : arc x y) (tail : Route arc w π y z c r) :
      Route arc w π x z (w x y + c) (π x + w x y - π y + r)

/-- (7.64) Reweighting shifts every path between fixed endpoints by the
same constant. For a free source, the endpoint reward is added back. -/
theorem Route.telescope {V : Type*} {arc : V → V → Prop} {w : V → V → ℝ} {π : V → ℝ}
    {x y : V} {c r : ℝ} (path : Route arc w π x y c r) : r = π x + c - π y := by
  induction path with
  | start => ring
  | step _ _ ih => rw [ih]; ring

theorem residual_nonnegative (h : Prices E c M p q) :
    (∀ x y, E x y → 0 ≤ p x + c x y - q y) ∧
    (∀ x y, (x,y) ∈ M → q y - c x y - p x = 0) :=
  ⟨fun x y e => sub_nonneg.mpr (h.feasible x y e), fun x y e => by rw [h.tight x y e]; ring⟩

/-- The properties of reduced shortest-path distances needed in the update.
Matched left vertices have a unique incoming matched edge. A newly selected
forward edge lies on the shortest augmenting path and is tight. -/
structure Distances (E : X → Y → Prop) (c : X → Y → ℝ) (M N : List (X × Y))
    (p : X → ℝ) (q : Y → ℝ) (a : X → ℝ) (b : Y → ℝ) : Prop where
  unassigned : ∀ x, x ∉ N.map Prod.fst → x ∉ M.map Prod.fst ∧ a x = 0
  old : ∀ x y, (x,y) ∈ M → a x = b y
  triangle : ∀ x y, E x y → (x,y) ∉ M → b y ≤ a x + (p x + c x y - q y)
  added : ∀ x y, (x,y) ∈ N → (x,y) ∉ M → b y = a x + (p x + c x y - q y)

/-- (7.65) Updating prices with finite distances preserves compatibility. -/
theorem update_prices (h : Prices E c M p q) (dist : Distances E c M N p q a b) :
    Prices E c N (fun x => p x + a x) (fun y => q y + b y) := by
  have old (x y) (e : (x,y) ∈ M) : q y + b y = p x + a x + c x y := by
    rw [dist.old _ _ e, h.tight _ _ e]
    ring
  constructor
  · intro x hx
    obtain ⟨free,zero⟩ := dist.unassigned x hx
    rw [zero,h.free x free,add_zero]
  · intro x y e
    by_cases mem : (x,y) ∈ M
    · exact (old _ _ mem).le
    · linarith [dist.triangle x y e mem]
  · intro x y e
    by_cases mem : (x,y) ∈ M
    · exact old _ _ mem
    · linarith [dist.added x y e mem]

/-- Each iteration consists of an alternating augmentation and the price
update certified by the reduced-distance relations. -/
inductive Run (E : X → Y → Prop) (c : X → Y → ℝ) :
    ℕ → List (X × Y) → (X → ℝ) → (Y → ℝ) → Prop where
  | start {q} (initial : ∀ x y, E x y → q y ≤ c x y) : Run E c 0 [] (fun _ => 0) q
  | step {n M N p q a b x r} (prev : Run E c n M p q)
      (aug : Augment E c x M N r) (dist : Distances E c M N p q a b) :
      Run E c (n+1) N (fun x => p x + a x) (fun y => q y + b y)

theorem Run.invariant {n} (run : Run E c n M p q) :
    Matching M ∧ M.length = n ∧ Prices E c M p q := by
  induction run with
  | start init =>
    exact ⟨⟨.nil,.nil⟩,rfl,⟨fun _ _ => rfl, fun x y e => by simpa using init x y e,
      fun _ _ e => nomatch e⟩⟩
  | step _ aug dist ih =>
    obtain ⟨hm,len,price⟩ := ih
    obtain ⟨hn,eq,_⟩ := aug.correct hm
    exact ⟨hn,by omega,update_prices price dist⟩

/-- (7.66) A completed run uses exactly n augmentation rounds. Compatibility
proves optimality directly by summing the dual inequalities. -/
theorem completed [Fintype X] [Fintype Y] {n} {f : X ≃ Y} (run : Run E c n M p q)
    (full : M.length = Fintype.card X) (rep : ∀ x, (x,f x) ∈ M) (valid : Allowed E f) :
    n = Fintype.card X ∧ Minimum E c f := by
  obtain ⟨_,len,h⟩ := run.invariant
  refine ⟨len.symm.trans full, valid, ?_⟩
  intro g hg
  have bound : (∑ x, (p x + c x (f x))) ≤ ∑ x, (p x + c x (g x)) := by
    calc
      _ = ∑ x, q (f x) := Finset.sum_congr rfl fun x _ => (h.tight x _ (rep x)).symm
      _ = ∑ x, q (g x) := (f.sum_comp q).trans (g.sum_comp q).symm
      _ ≤ _ := Finset.sum_le_sum fun x _ => h.feasible _ _ (hg x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at bound
  exact le_of_add_le_add_left bound

/-- (7.67) For costs equal to negative valuations, every buyer maximizes
net value at the allocated house when the house prices are −q. -/
theorem equilibrium (value : X → Y → ℝ)
    (h : Prices E (fun x y => -value x y) M p q)
    {x : X} {y : Y} (assigned : (x,y) ∈ M) (z : Y) (legal : E x z) :
    value x z - (-q z) ≤ value x y - (-q y) := by
  linarith [h.tight _ _ assigned,h.feasible _ _ legal]

end Kleinberg.Flow.MinCostMatching
