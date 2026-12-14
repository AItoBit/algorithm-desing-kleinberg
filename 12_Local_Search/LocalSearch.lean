import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Kleinberg & Tardos, Chapter 12. Local search -/

namespace Kleinberg.LocalSearch

open Finset

variable {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
  [DecidableEq V] [DecidableEq L]

def toggle (S : Finset V) (x : V) := if x ∈ S then S.erase x else insert x S

/-- (12.1) Restricting one-vertex moves to feasible covers cannot increase their count. -/
theorem neighborhood_size (S : Finset V) (feasible : Finset V → Bool) :
    ((univ.image (toggle S)).filter (fun T => feasible T)).card ≤ Fintype.card V :=
  (card_filter_le ..).trans (card_image_le.trans (card_univ.le))

section Metropolis

noncomputable def weight (energy : V → ℝ) (temperature : ℝ) (x : V) :=
  Real.exp (-energy x / temperature)

noncomputable def accept (energy : V → ℝ) (temperature : ℝ) (x y : V) :=
  min 1 (Real.exp (-(energy y - energy x) / temperature))

omit [Fintype V] [DecidableEq V] in
theorem detailed_balance (energy : V → ℝ) (temp : ℝ) (x y : V) :
    weight energy temp x * accept energy temp x y =
      weight energy temp y * accept energy temp y x := by
  unfold weight accept
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
  rw [show -energy x / temp + -(energy y - energy x) / temp = -energy y / temp by ring,
      show -energy y / temp + -(energy x - energy y) / temp = -energy x / temp by ring,
      min_comm]

/-- (12.2), stationarity step. A symmetric proposal off the diagonal
and a transition with rows summing to one preserve the Gibbs law. -/
theorem gibbs_stationary (energy : V → ℝ) (temp : ℝ)
    (proposal transition : V → V → ℝ)
    (sym : ∀ i j, proposal i j = proposal j i)
    (move : ∀ i j, i ≠ j → transition i j = proposal i j * accept energy temp i j)
    (rows : ∀ i, ∑ j, transition i j = 1) (j : V) :
    let Z := ∑ x, weight energy temp x
    ∑ i, (weight energy temp i / Z) * transition i j = weight energy temp j / Z := by
  intro Z
  calc
    _ = ∑ i, (weight energy temp j / Z) * transition j i := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = j
      · subst i; rfl
      rw [move i j h, move j i (Ne.symm h), sym i j]
      have eq := detailed_balance energy temp i j
      linear_combination (proposal j i / Z) * eq
    _ = _ := by rw [← mul_sum, rows, mul_one]

end Metropolis

structure Graph (V E : Type) where
  left : E → V
  right : E → V
  distinct : ∀ e, left e ≠ right e

def flip (s : V → Bool) (x v : V) := if x = v then !(s v) else s v

section Hopfield

/-- Absolute integer weights and desired signs encode a Hopfield network. -/
structure Hopfield (V E : Type) extends Graph V E where
  wantDifferent : E → Bool
  magnitude : E → ℕ

variable (H : Hopfield V E)

def good (s : V → Bool) (e : E) :=
  (s (H.left e) != s (H.right e)) == H.wantDifferent e

def potential (s : V → Bool) : ℤ :=
  ∑ e, if good H s e then (H.magnitude e : ℤ) else 0

def mass : ℤ := ∑ e, (H.magnitude e : ℤ)

def gain (s : V → Bool) (x : V) : ℤ :=
  ∑ e, if x = H.left e ∨ x = H.right e then
    (if good H s e then -(H.magnitude e : ℤ) else H.magnitude e) else 0

def Stable (s : V → Bool) : Prop := ∀ x, gain H s x ≤ 0

omit [Fintype V] [DecidableEq V] in
theorem potential_bounds (s : V → Bool) : 0 ≤ potential H s ∧ potential H s ≤ mass H := by
  exact ⟨sum_nonneg fun e _ => by split <;> simp,
    sum_le_sum fun e _ => by split <;> simp⟩

omit [Fintype V] in
theorem flip_identity (s : V → Bool) (x : V) :
    potential H (flip s x) = potential H s + gain H s x := by
  unfold potential gain
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have ne := H.distinct e
  unfold good flip
  by_cases hx : x = H.left e
  · subst x
    cases s (H.left e) <;> cases s (H.right e) <;> cases H.wantDifferent e <;> simp [ne]
  by_cases hy : x = H.right e
  · subst x
    cases s (H.left e) <;> cases s (H.right e) <;> cases H.wantDifferent e <;> simp [ne.symm]
  simp [hx, hy]

omit [Fintype V] in
/-- (12.4) A single-flip local maximum is exactly a stable configuration. -/
theorem stable_iff (s : V → Bool) :
    Stable H s ↔ ∀ x, potential H (flip s x) ≤ potential H s := by
  simp [Stable, flip_identity]

inductive Flips (s : V → Bool) : ℕ → (V → Bool) → Prop
  | start : Flips s 0 s
  | step {n t x} : Flips s n t → 0 < gain H t x → Flips s (n+1) (flip t x)

omit [Fintype V] in
theorem flips_bound {s t : V → Bool} {n : ℕ} (h : Flips H s n t) :
    potential H s + n ≤ potential H t ∧ (n : ℤ) ≤ mass H := by
  have lower : potential H s + n ≤ potential H t := by
    induction h with
    | start => simp
    | step _ improve ih => rw [flip_identity]; omega
  exact ⟨lower, by have := (potential_bounds H s).1; have := (potential_bounds H t).2; omega⟩

omit [Fintype V] in
/-- (12.3) Starting anywhere, unsatisfied-node flips reach stability in at most W steps. -/
theorem stabilize (s : V → Bool) :
    ∃ n t, Flips H s n t ∧ Stable H t ∧ (n : ℤ) ≤ mass H := by
  by_cases hs : Stable H s
  · exact ⟨0, s, .start, hs, (flips_bound H (.start (s := s))).2⟩
  unfold Stable at hs
  push_neg at hs
  obtain ⟨x, improve⟩ := hs
  obtain ⟨n, t, steps, stable, limit⟩ := stabilize (flip s x)
  have extend : Flips H s (n+1) t := by
    clear stable limit
    induction steps with
    | start => exact .step .start improve
    | step _ hi ih => exact .step ih hi
  exact ⟨n+1, t, extend, stable, (flips_bound H extend).2⟩
termination_by (mass H - potential H s).toNat
decreasing_by
  have h := (potential_bounds H (flip s x)).2
  rw [flip_identity] at h ⊢
  omega

end Hopfield

section MaxCut

variable (G : Graph V E) (w : E → ℝ)

noncomputable def cutEdge (s : V → Bool) (e : E) :=
  if s (G.left e) = s (G.right e) then 0 else w e

noncomputable def cut (s : V → Bool) := ∑ e, cutEdge G w s e

/-- Summing all one-vertex gains counts each edge at both ends. -/
theorem sum_flip_gains (s : V → Bool) :
    ∑ x, (cut G w (flip s x) - cut G w s) = 2 * (∑ e, w e) - 4 * cut G w s := by
  unfold cut
  simp only [← sum_sub_distrib]
  rw [sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  let d := w e - 2 * cutEdge G w s e
  have term (x : V) : cutEdge G w (flip s x) e - cutEdge G w s e =
      (if x = G.left e then d else 0) + (if x = G.right e then d else 0) := by
    have ne := G.distinct e
    unfold d cutEdge flip
    by_cases hl : x = G.left e
    · subst x
      cases s (G.left e) <;> cases s (G.right e) <;> simp [ne] <;> ring
    by_cases hr : x = G.right e
    · subst x
      cases s (G.left e) <;> cases s (G.right e) <;> simp [ne.symm] <;> ring
    simp [hl, hr]
  simp_rw [term]
  rw [sum_add_distrib]
  simp [d]
  ring

/-- (12.6) A total excess allowance of 2ε times the current cut is enough. -/
theorem near_maxcut (nonneg : ∀ e, 0 ≤ w e) (s t : V → Bool) (ε δ : ℝ)
    (budget : Fintype.card V * δ ≤ 2 * ε * cut G w s)
    (stop : ∀ x, cut G w (flip s x) - cut G w s ≤ δ) :
    cut G w t ≤ (2 + ε) * cut G w s := by
  have bound : cut G w t ≤ ∑ e, w e :=
    sum_le_sum fun e _ => by unfold cutEdge; split <;> simp [nonneg]
  have h := sum_le_sum (s := univ) (fun x _ => stop x)
  rw [sum_flip_gains, sum_const, card_univ, nsmul_eq_mul] at h
  linarith

/-- (12.5) A local maximum has at least half the value of every other cut. -/
theorem maxcut_half (nonneg : ∀ e, 0 ≤ w e) (s t : V → Bool)
    (stop : ∀ x, cut G w (flip s x) ≤ cut G w s) :
    cut G w t ≤ 2 * cut G w s := by
  simpa using near_maxcut G w nonneg s t 0 0 (by simp) (fun x => sub_nonpos.mpr (stop x))

/-- (12.7) After b batches of m improvements there have been b doublings.
Take m = ⌈n/ε⌉ and start at the first positive integral cut value. -/
theorem doubling_bound (score : ℕ → ℝ) (r W : ℝ) (m b : ℕ)
    (start : 1 ≤ score 0) (upper : ∀ i, score i ≤ W)
    (pos : 0 ≤ r) (batch : 1 ≤ (m : ℝ) * r)
    (improve : ∀ i < m*b, (1+r)*score i ≤ score (i+1)) :
    (2 : ℝ)^b ≤ W := by
  have grow (i : ℕ) (hi : i ≤ m*b) : (1+r)^i ≤ score i := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans (improve i hi)
  have two : 2 ≤ (1+r)^m := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ r by linarith) m
    linarith
  have h := grow (m*b) le_rfl
  rw [pow_mul] at h
  exact (pow_le_pow_left₀ (by norm_num) two _).trans (h.trans (upper _))

end MaxCut

section Labeling

variable (G : Graph V E) (w : E → ℝ) (cost : V → L → ℝ)

noncomputable def sep (p : ℝ) (a b : L) := if a = b then (0 : ℝ) else p

noncomputable def penalty (f : V → L) :=
  (∑ i, cost i (f i)) + ∑ e, sep (w e) (f (G.left e)) (f (G.right e))

def expand (f : V → L) (a : L) (mask : V → Bool) (i : V) :=
  if mask i then a else f i

def swapMove (f : V → L) (a b : L) (mask : V → Bool) (i : V) :=
  if f i = a ∨ f i = b then (if mask i then a else b) else f i

/-- (12.8) Freeze all vertices outside the two labels. Edges with
a frozen endpoint contribute a constant. The remaining terms are
terminal edges and undirected binary cut edges. -/
noncomputable def swapCut (f : V → L) (a b : L) (mask : V → Bool) :=
  let free := fun i => f i = a ∨ f i = b
  (∑ i, if free i then (if mask i then cost i a else cost i b) else cost i (f i)) +
  ∑ e, if free (G.left e) ∧ free (G.right e) then sep (w e) (mask (G.left e)) (mask (G.right e))
    else sep (w e) (f (G.left e)) (f (G.right e))

omit [DecidableEq V] [Fintype L] in
theorem swap_cut_exact (f : V → L) (a b : L) (ne : a ≠ b) (mask : V → Bool) :
    swapCut G w cost f a b mask = penalty G w cost (swapMove f a b mask) := by
  unfold swapCut penalty
  dsimp only
  congr 1
  · apply sum_congr rfl
    intro i _
    unfold swapMove
    split_ifs <;> rfl
  · apply sum_congr rfl
    intro e _
    unfold swapMove sep
    cases mask (G.left e) <;> cases mask (G.right e) <;> grind

/-- The extra cut node is connected to both endpoints and the source. -/
noncomputable def gadget (p : ℝ) (i j h : Bool) :=
  sep p i h + sep p j h + sep p true h

noncomputable def edgeCut (p : ℝ) (x y a : L) (i j h : Bool) :=
  if x = y ∨ x = a ∨ y = a then sep p i j else gadget p i j h

omit [Fintype L] in
private theorem gadget_exact (p : ℝ) (x y a : L) (i j : Bool)
    (hi : x = a → i = true) (hj : y = a → j = true) :
    edgeCut p x y a i j (i || j) =
    sep p (if i then a else x) (if j then a else y) := by
  unfold edgeCut gadget sep
  cases i <;> cases j <;> simp <;> grind

omit [Fintype L] in
private theorem gadget_best (p : ℝ) (hp : 0 ≤ p) (x y a : L) (i j h : Bool) :
    edgeCut p x y a i j (i || j) ≤ edgeCut p x y a i j h := by
  unfold edgeCut
  split
  · exact le_rfl
  · cases i <;> cases j <;> cases h <;> simp [gadget, sep] <;> linarith

def Legal (f : V → L) (a : L) (mask : V → Bool) := ∀ i, f i = a → mask i = true

noncomputable def expansionCut (f : V → L) (a : L) (mask : V → Bool) (aux : E → Bool) :=
  (∑ i, cost i (expand f a mask i)) +
  ∑ e, edgeCut (w e) (f (G.left e)) (f (G.right e)) a
    (mask (G.left e)) (mask (G.right e)) (aux e)

def majority (mask : V → Bool) (e : E) := mask (G.left e) || mask (G.right e)

omit [DecidableEq V] [Fintype L] in
theorem expansion_exact (f : V → L) (a : L) (mask : V → Bool) (legal : Legal f a mask) :
    expansionCut G w cost f a mask (majority G mask) = penalty G w cost (expand f a mask) := by
  unfold expansionCut penalty
  congr 1
  exact sum_congr rfl fun e _ => gadget_exact _ _ _ _ _ _ (legal _) (legal _)

omit [DecidableEq V] [Fintype L] in
/-- (12.9) Hard label constraints are represented by Legal (infinite
capacity). A minimum cut gives the best expansion, including empty moves. -/
theorem best_expansion (nonneg : ∀ e, 0 ≤ w e) (f : V → L) (a : L)
    (mask : V → Bool) (aux : E → Bool) (legal : Legal f a mask)
    (best : ∀ m h, Legal f a m →
      expansionCut G w cost f a mask aux ≤ expansionCut G w cost f a m h)
    (m : V → Bool) :
    penalty G w cost (expand f a mask) ≤ penalty G w cost (expand f a m) := by
  let m' := fun i => m i || decide (f i = a)
  have legal' : Legal f a m' := by intro i h; simp [m', h]
  have same : expand f a m = expand f a m' := by
    funext i
    by_cases h : f i = a <;> simp [expand, m', h]
  rw [same, ← expansion_exact G w cost _ _ _ legal, ← expansion_exact G w cost _ _ _ legal']
  apply le_trans _ (best m' (majority G m') legal')
  unfold expansionCut
  exact add_le_add (le_refl _) (sum_le_sum fun e _ =>
    gadget_best _ (nonneg e) _ _ _ _ _ _)

def target (g : V → L) (a : L) (i : V) := decide (g i = a)

omit [Fintype L] in
/-- (12.10) Per-edge change bound for a target-label expansion. -/
theorem edge_change (p : ℝ) (hp : 0 ≤ p) (x y u v a : L) :
    sep p (if u = a then a else x) (if v = a then a else y) - sep p x y ≤
    (if (u = a ∧ v ≠ a) ∨ (u ≠ a ∧ v = a) then p else 0) -
    (if u = a ∨ v = a then sep p x y else 0) := by
  unfold sep
  split_ifs <;> grind

private theorem edge_total (p : ℝ) (hp : 0 ≤ p) (x y u v : L) :
    (∑ a, (sep p (if u = a then a else x) (if v = a then a else y) - sep p x y)) ≤
      2 * sep p u v - sep p x y := by
  calc
    _ ≤ ∑ a : L, ((if u = a then sep p u v - sep p x y else 0) +
                  (if v = a then sep p u v else 0)) := by
      apply sum_le_sum
      intro a _
      refine (edge_change p hp x y u v a).trans ?_
      unfold sep
      split_ifs <;> grind
    _ = _ := by rw [sum_add_distrib]; simp; ring

omit [DecidableEq V] in
theorem expansion_sum (nonneg : ∀ e, 0 ≤ w e) (f g : V → L) :
    (∑ a, (penalty G w cost (expand f a (target g a)) - penalty G w cost f)) ≤
    (∑ i, cost i (g i)) + 2 * (∑ e, sep (w e) (g (G.left e)) (g (G.right e))) -
      penalty G w cost f := by
  unfold penalty
  simp only [add_sub_add_comm, ← sum_sub_distrib]
  rw [sum_add_distrib, sum_comm, sum_comm (s := (univ : Finset L))]
  rw [mul_sum]
  simp only [← sum_sub_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    simp only [expand, target, decide_eq_true_eq]
    have term (a : L) :
        cost i (if g i = a then a else f i) - cost i (f i) =
        if g i = a then cost i (g i) - cost i (f i) else 0 := by
      by_cases h : g i = a <;> simp [h]
    simp [term]
  · apply sum_le_sum
    intro e _
    simpa only [expand, target, decide_eq_true_eq] using
      edge_total _ (nonneg e) (f (G.left e)) (f (G.right e)) (g (G.left e)) (g (G.right e))

omit [DecidableEq V] in
private theorem labeling_budget (nonneg : ∀ e, 0 ≤ w e) (hw : ∀ i a, 0 ≤ cost i a)
    (f g : V → L) (δ : ℝ)
    (stop : ∀ a m, penalty G w cost f - δ ≤ penalty G w cost (expand f a m)) :
    penalty G w cost f - Fintype.card L * δ ≤ 2 * penalty G w cost g := by
  have lower := sum_le_sum (s := (univ : Finset L))
    (fun a _ => stop a (target g a))
  have upper := expansion_sum G w cost nonneg f g
  rw [sum_sub_distrib] at upper
  rw [sum_const, card_univ, nsmul_eq_mul] at lower upper
  have unary : 0 ≤ ∑ i, cost i (g i) := sum_nonneg fun i _ => hw i (g i)
  unfold penalty at *
  linarith

omit [DecidableEq V] in
/-- (12.11) Every local minimum is a factor-two approximation. -/
theorem labeling_two (nonneg : ∀ e, 0 ≤ w e) (hw : ∀ i a, 0 ≤ cost i a)
    (f g : V → L) (stop : ∀ a m, penalty G w cost f ≤ penalty G w cost (expand f a m)) :
    penalty G w cost f ≤ 2 * penalty G w cost g := by
  simpa using labeling_budget G w cost nonneg hw f g 0 (by simpa using stop)

omit [DecidableEq V] in
/-- (12.12) For larger requested tolerances, run with tolerance one.
The condition on δ holds for δ = ε Φ(f)/(3k), where k is the label count. -/
theorem labeling_approx (nonneg : ∀ e, 0 ≤ w e) (hw : ∀ i a, 0 ≤ cost i a)
    (f g : V → L) (ε δ : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (budget : 3 * Fintype.card L * δ ≤ ε * penalty G w cost f)
    (stop : ∀ a m, penalty G w cost f - δ ≤ penalty G w cost (expand f a m)) :
    penalty G w cost f ≤ (2 + ε) * penalty G w cost g := by
  have h := labeling_budget G w cost nonneg hw f g δ stop
  have pos : 0 ≤ penalty G w cost g := add_nonneg
    (sum_nonneg fun i _ => hw i _) (sum_nonneg fun e _ => by
      unfold sep; split; exact le_rfl; exact nonneg e)
  have key : (3 - ε) * penalty G w cost f ≤ 6 * penalty G w cost g := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 3 - ε by linarith)
  have slack := mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) pos
  linarith

/-- After b batches of m significant decreases the penalty has dropped
by a factor of at least 2^b. Applied until the last positive integral
penalty, this gives a logarithmic number of batches. -/
theorem halving_bound (score : ℕ → ℝ) (r : ℝ) (m b : ℕ)
    (pos : 0 ≤ r) (batch : 1 ≤ (m : ℝ)*r) (nn : ∀ i, 0 ≤ score i)
    (decrease : ∀ i < m*b, score (i+1) ≤ (1-r)*score i) :
    (2 : ℝ)^b * score (m*b) ≤ score 0 := by
  have shrink (i) (hi : i ≤ m*b) : (1+r)^i * score i ≤ score 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have aux : (1+r)*score (i+1) ≤ score i := by
        have h := mul_le_mul_of_nonneg_left (decrease i hi) (show 0 ≤ 1+r by linarith)
        linarith [mul_nonneg (sq_nonneg r) (nn i)]
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left aux (by positivity)).trans (ih (by omega))
  have two : 2 ≤ (1+r)^m := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ r by linarith) m
    linarith
  have h := shrink (m*b) le_rfl
  rw [pow_mul] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) two b) (nn _)).trans h

end Labeling

end Kleinberg.LocalSearch

