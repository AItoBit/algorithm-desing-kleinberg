import Mathlib.Tactic

/-! Chapter 10, §§10.2–10.3. Leaf exchange, weighted tree DP and interval frontiers. -/

namespace Kleinberg.Forests

open Finset
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {A S : Finset V} {v u : V}

def Independent (E : V → V → Prop) (A S : Finset V) :=
  S ⊆ A ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ E x y

def Maximum (E : V → V → Prop) (A S : Finset V) :=
  Independent E A S ∧ ∀ T, Independent E A T → T.card ≤ S.card

/-- An isolated vertex can serve as its own deletion partner. -/
structure Leaf (E : V → V → Prop) (A : Finset V) (v u : V) : Prop where
  mem : v ∈ A
  partner : v = u ∨ E v u
  unique : ∀ x ∈ A, E v x → x = u

/-- The hereditary leaf characterization of finite forests. -/
def Forest (E : V → V → Prop) (A : Finset V) :=
  ∀ B ⊆ A, B.Nonempty → ∃ v u, Leaf E B v u

inductive Greedy (E : V → V → Prop) : Finset V → Finset V → Prop where
  | empty : Greedy E ∅ ∅
  | pick {A v u S} : Leaf E A v u → Greedy E ((A.erase v).erase u) S →
      Greedy E A (insert v S)

theorem greedy_exists {A : Finset V} (h : Forest E A) : ∃ S, Greedy E A S := by
  by_cases hb : A.Nonempty
  · obtain ⟨x,y,hxy⟩ := h A (Subset.refl _) hb
    have sub : (A.erase x).erase y ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨T,ht⟩ := greedy_exists (A := (A.erase x).erase y)
      (fun B hB => h B (hB.trans sub))
    exact ⟨_, .pick hxy ht⟩
  · rw [not_nonempty_iff_eq_empty.mp hb]
    exact ⟨_, .empty⟩
termination_by A.card
decreasing_by exact lt_of_le_of_lt card_erase_le (card_lt_card (erase_ssubset hxy.mem))

private theorem leaf_step (sym : Symmetric E) (irr : Irreflexive E)
    (l : Leaf E A v u) (h : Maximum E ((A.erase v).erase u) S) :
    Maximum E A (insert v S) := by
  have sub (x) (hx : x ∈ S) : x ≠ u ∧ x ≠ v ∧ x ∈ A := by
    simpa only [mem_erase] using h.1.1 hx
  have no (x) (hx : x ∈ S) (hxv : E v x) :=
    (sub x hx).1 (l.unique _ (sub x hx).2.2 hxv)
  constructor
  · refine ⟨insert_subset l.mem (fun x hx => (sub x hx).2.2), ?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hxx <;> rcases mem_insert.mp hy with rfl | hy
    · exact irr _
    · exact no _ hy
    · exact fun he => no _ hxx (sym he)
    · exact h.1.2 _ hxx _ hy
  intro T ht
  have b := h.2 ((T.erase v).erase u) (by
    have hs : (T.erase v).erase u ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    exact ⟨erase_subset_erase _ (erase_subset_erase _ ht.1),
      fun x hx y hy => ht.2 x (hs hx) y (hs hy)⟩)
  rw [card_insert_of_notMem (fun hv => (sub _ hv).2.1 rfl)]
  by_cases hv : v ∈ T
  · have hu : u ∉ T.erase v := by
      intro hu
      rcases l.partner with e | e
      · exact (mem_erase.mp hu).1 e.symm
      · exact ht.2 _ hv _ (mem_erase.mp hu).2 e
    rw [erase_eq_of_notMem hu] at b
    exact (card_erase_add_one hv).symm.le.trans (Nat.add_le_add_right b 1)
  · rw [erase_eq_of_notMem hv] at b
    by_cases hu : u ∈ T
    · exact (card_erase_add_one hu).symm.le.trans (Nat.add_le_add_right b 1)
    rw [erase_eq_of_notMem hu] at b
    omega

/-- (10.6) Every execution, including the final isolated vertices, is optimal. -/
theorem greedy_optimal (sym : Symmetric E) (irr : Irreflexive E)
    (g : Greedy E A S) : Maximum E A S := by
  induction g with
  | empty => exact ⟨⟨Subset.refl _, by simp⟩, fun T ht => card_le_card ht.1⟩
  | pick l _ ih => exact leaf_step sym irr l ih

/-- (10.5) One can prescribe the first leaf. -/
theorem optimal_with_leaf (sym : Symmetric E) (irr : Irreflexive E)
    (h : Forest E A) (l : Leaf E A v u) : ∃ S, Maximum E A S ∧ v ∈ S := by
  have sub : (A.erase v).erase u ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨T,ht⟩ := greedy_exists (E := E) (A := (A.erase v).erase u)
    (fun B hb => h B (hb.trans sub))
  exact ⟨_, greedy_optimal sym irr (.pick l ht), mem_insert_self _ _⟩

/-- Grafting adds the right root as one more child of the left root. Every
finite rooted ordered tree is representable, with no bound on branching. -/
inductive Tree where
  | node (weight : ℕ)
  | graft (parent child : Tree)

/-- The Boolean records whether the root belongs to the independent set. -/
inductive Realized : Tree → Bool → ℕ → Prop where
  | take (w) : Realized (.node w) true w
  | skip (w) : Realized (.node w) false 0
  | join {a b x y i j} : Realized a i x → Realized b j y → (i = false ∨ j = false) →
      Realized (.graft a b) i (x + y)

/-- (10.7) Each child contributes exactly once to both entries. -/
def dp : Tree → ℕ × ℕ
  | .node w => (w, 0)
  | .graft a b =>
    let x := dp a
    let y := dp b
    (x.1 + y.2, x.2 + max y.1 y.2)

theorem attained (t : Tree) : Realized t true (dp t).1 ∧ Realized t false (dp t).2 := by
  induction t with
  | node w => exact ⟨.take w, .skip w⟩
  | graft a b ha hb =>
    refine ⟨.join ha.1 hb.2 (.inr rfl), ?_⟩
    simp only [dp]
    rcases le_total (dp b).1 (dp b).2 with h | h
    · rw [max_eq_right h]
      exact .join ha.2 hb.2 (.inl rfl)
    rw [max_eq_left h]
    exact .join ha.2 hb.1 (.inl rfl)

theorem upper {t : Tree} {i : Bool} {w : ℕ} (h : Realized t i w) :
    w ≤ if i then (dp t).1 else (dp t).2 := by
  induction h with
  | take | skip => simp [dp]
  | @join a b x y i j _ _ h ha hb =>
    cases i <;> cases j <;> simp [dp] at * <;> omega

/-- (10.8) The root optimum is attained and dominates every feasible solution. -/
theorem tree_optimum (t : Tree) :
    IsGreatest {w | ∃ i, Realized t i w} (max (dp t).1 (dp t).2) := by
  constructor
  · rcases le_total (dp t).1 (dp t).2 with h | h
    · rw [max_eq_right h]
      exact ⟨_,(attained t).2⟩
    rw [max_eq_left h]
    exact ⟨_,(attained t).1⟩
  rintro w ⟨i,hi⟩
  have := upper hi
  split at this <;> omega

def nodes : Tree → ℕ
  | .node _ => 1
  | .graft a b => nodes a + nodes b

def visits : Tree → ℕ
  | .node _ => 1
  | .graft a b => visits a + visits b + 1

theorem linear_visits (t : Tree) : visits t + 1 = 2 * nodes t := by
  induction t <;> simp only [visits, nodes]
  omega

namespace Arcs

variable {P A : Type} {k : ℕ}

def Proper (R : P → P → Prop) (f : P → Fin k) := ∀ p q, R p q → f p ≠ f q

/-- (10.9) Cutting replaces an arc by pieces. Conflict on arcs is the
image of conflict on pieces; colors must be constant on each fiber. -/
theorem cut_iff (owner : P → A) (onto : Function.Surjective owner)
    (R : P → P → Prop) (E : A → A → Prop)
    (image : ∀ a b, E a b ↔ ∃ p q, owner p = a ∧ owner q = b ∧ R p q) :
    (∃ f : A → Fin k, Proper E f) ↔
      ∃ g : P → Fin k, Proper R g ∧ ∀ p q, owner p = owner q → g p = g q := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f ∘ owner, fun p q r => h _ _ ((image _ _).mpr ⟨p,q,rfl,rfl,r⟩),
      fun _ _ e => congrArg f e⟩
  rintro ⟨g,hg,h⟩
  choose rep hr using onto
  refine ⟨g ∘ rep, fun a b he => ?_⟩
  obtain ⟨p,q,hp,hq,r⟩ := (image _ _).mp he
  simp only [Function.comp_apply, h (rep a) p ((hr a).trans hp.symm),
    h (rep b) q ((hr b).trans hq.symm)]
  exact hg p q r

variable (B : ℕ → Set P) (first : P → Fin k)
def Intervals := ∀ (i j m : ℕ), i ≤ j → j ≤ m → B i ∩ B m ⊆ B j

def Consistent (i : ℕ) (g : P → Fin k) :=
  ∃ f : P → Fin k, Set.EqOn f first (B 0) ∧ Set.EqOn f g (B i) ∧
    ∀ j ≤ i, Set.InjOn f (B j)

/-- Frontiers only inspect a color function on the indicated bag. -/
def reachable : ℕ → (P → Fin k) → Prop
  | 0, g => Set.EqOn first g (B 0) ∧ Set.InjOn g (B 0)
  | i+1, g => Set.InjOn g (B (i+1)) ∧ ∃ f, reachable i f ∧ Set.EqOn f g (B i ∩ B (i+1))

/-- (10.10) The extension rule is exact because an interval that appears at
both an earlier and the new edge must also appear at the preceding edge. -/
theorem frontier (convex : Intervals B) (i : ℕ) (g : P → Fin k) :
    reachable B first i g ↔ Consistent B first i g := by
  classical
  induction i generalizing g with
  | zero =>
    rw [reachable]
    constructor
    · rintro ⟨he,hg⟩
      exact ⟨g,he.symm,Set.eqOn_refl _ _,fun j hj => by simpa [Nat.eq_zero_of_le_zero hj]⟩
    rintro ⟨f,h0,he,h⟩
    exact ⟨h0.symm.trans he,(h 0 le_rfl).congr he⟩
  | succ i ih =>
    rw [reachable]
    constructor
    · rintro ⟨hg,x,hx,he⟩
      obtain ⟨f,h0,hf,h⟩ := (ih x).mp hx
      let F := fun p => if p ∈ B (i+1) then g p else f p
      have old (j) (hj : j ≤ i) : Set.EqOn f F (B j) := by
        intro p hp
        unfold F
        split
        · rename_i hnew
          have hm := convex j i (i+1) hj (by omega) (show p ∈ B j ∩ B (i+1) from ⟨hp,hnew⟩)
          exact (hf hm).trans (he ⟨hm,hnew⟩)
        · rfl
      have last : Set.EqOn F g (B (i+1)) := fun p hp => if_pos hp
      refine ⟨F,(old 0 (Nat.zero_le _)).symm.trans h0,last,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact hg.congr last.symm
      exact (h j (by omega)).congr (old j (by omega))
    rintro ⟨f,h0,he,h⟩
    exact ⟨(h _ le_rfl).congr he,f,(ih f).mpr
      ⟨f,h0,Set.eqOn_refl _ _,fun j hj => h j (by omega)⟩,fun _ hp => he hp.2⟩

/-- (10.11) Pad each bag by new, single-edge paths. An equivalence with
the unused colors provides simultaneous choices for all extra paths. -/
theorem padding (bags : ℕ → Finset P) :
    (∃ f : P → Fin k, ∀ i, Set.InjOn f ↑(bags i)) ↔
    (∃ f : P → Fin k, ∀ i, Set.InjOn f ↑(bags i) ∧
      Nonempty (Fin (k - (bags i).card) ≃ ↥((bags i).image f)ᶜ)) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f, fun i => ⟨h i, ⟨Fintype.equivOfCardEq ?_⟩⟩⟩
    simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, card_image_of_injOn (h i)]
  rintro ⟨f,h⟩
  exact ⟨f,fun i => (h i).1⟩

/-- (10.12) A prescribed closing frontier is reachable exactly when there
is a global compatible coloring. A full table compares at most (k!)² pairs
per edge after numbering the k active paths of each uniform bag. -/
theorem decide_frontier (convex : Intervals B) (n : ℕ) (last : P → Fin k) :
    (reachable B first n last ↔ Consistent B first n last) ∧
    n * Fintype.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) = n * k.factorial ^ 2 := by
  exact ⟨frontier B first convex n last,by simp [Fintype.card_perm, sq]⟩

end Arcs
end Kleinberg.Forests
