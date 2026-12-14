import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kleinberg & Tardos, §5.4. Closest pair

Comparisons use squared Euclidean distances. A recursive result contains two
distinct input points. In the merge step their better squared distance is δ².
-/

namespace Kleinberg.Divide.ClosestPair

abbrev Point := ℝ × ℝ
abbrev Pair := Point × Point

def sq (p q : Point) := (p.1 - q.1)^2 + (p.2 - q.2)^2

theorem sq_symm (p q : Point) : sq p q = sq q p := by unfold sq; ring

def InStrip (L δ : ℝ) (p : Point) : Prop := L - δ ≤ p.1 ∧ p.1 ≤ L + δ

def Separated (P : Set Point) (L δ : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (p.1 ≤ L ↔ q.1 ≤ L) → δ^2 ≤ sq p q

variable {P : Set Point} {p q : Point} {L δ : ℝ}

/-- (5.8) A cross pair improving the recursive bound lies in the strip. -/
theorem cross_strip (hδ : 0 < δ) (hp : p.1 ≤ L) (hq : L ≤ q.1)
    (close : sq p q < δ^2) : InStrip L δ p ∧ InStrip L δ q := by
  unfold sq at close
  have x : q.1 - p.1 < δ := by
    by_contra! h
    nlinarith [sq_nonneg (p.2 - q.2)]
  unfold InStrip
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem close_strip (hδ : 0 < δ) (sep : Separated P L δ)
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) (close : sq p q < δ^2) :
    InStrip L δ p ∧ InStrip L δ q := by
  have diff : ¬ (p.1 ≤ L ↔ q.1 ≤ L) := fun h => not_lt_of_ge (sep p hp q hq ne h) close
  by_cases a : p.1 ≤ L
  · have b : ¬ q.1 ≤ L := fun b => diff (iff_of_true a b)
    exact cross_strip hδ a (le_of_not_ge b) close
  · have b : q.1 ≤ L := by by_contra c; exact diff (iff_of_false a c)
    exact (cross_strip hδ b (le_of_not_ge a) ((sq_symm p q) ▸ close)).symm

/-- (5.9) Strict improvement is equivalent to finding a close strip pair. -/
theorem strip_iff (hδ : 0 < δ) (sep : Separated P L δ) :
    (∃ p ∈ P, ∃ q ∈ P, p.1 ≤ L ∧ L < q.1 ∧ sq p q < δ^2) ↔
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ InStrip L δ p ∧ InStrip L δ q ∧ sq p q < δ^2) := by
  constructor
  · rintro ⟨p,hp,q,hq,a,b,c⟩
    obtain ⟨f,g⟩ := cross_strip hδ a b.le c
    exact ⟨p,hp,q,hq,fun e => by subst q; linarith,f,g,c⟩
  · rintro ⟨p,hp,q,hq,ne,_,_,c⟩
    have diff : ¬ (p.1 ≤ L ↔ q.1 ≤ L) := fun h => not_lt_of_ge (sep p hp q hq ne h) c
    by_cases a : p.1 ≤ L
    · exact ⟨p,hp,q,hq,a,lt_of_not_ge fun b => diff (iff_of_true a b),c⟩
    · exact ⟨q,hq,p,hp,by by_contra b; exact diff (iff_of_false a b),
        lt_of_not_ge a,by rw [sq_symm]; exact c⟩

/-- Four columns across the strip and two rows anchored at the lower point. -/
noncomputable def box (L δ base : ℝ) (p : Point) : Bool × Bool × Bool :=
  (decide (p.1 ≤ L), decide (p.1 ≤ if p.1 ≤ L then L - δ/2 else L + δ/2),
    decide (p.2 ≤ base + δ/2))

private theorem box_unique {base : ℝ} (hδ : 0 < δ) (sep : Separated P L δ)
    (hp : p ∈ P) (hq : q ∈ P) (sp : InStrip L δ p) (sq' : InStrip L δ q)
    (yp : base ≤ p.2 ∧ p.2 ≤ base + δ) (yq : base ≤ q.2 ∧ q.2 ≤ base + δ)
    (same : box L δ base p = box L δ base q) : p = q := by
  simp only [box, Prod.mk.injEq, decide_eq_decide] at same
  obtain ⟨lr, col, row⟩ := same
  by_contra ne
  have far := sep p hp q hq ne lr
  obtain ⟨a,b⟩ := sp
  obtain ⟨c,d⟩ := sq'
  have dx : -(δ/2) ≤ p.1-q.1 ∧ p.1-q.1 ≤ δ/2 := by
    by_cases left : p.1 ≤ L
    · have right := lr.mp left
      rw [if_pos left, if_pos right] at col
      by_cases h : p.1 ≤ L - δ/2
      · have := col.mp h
        constructor <;> linarith
      · have := mt col.mpr h
        constructor <;> linarith
    · have right := mt lr.mpr left
      rw [if_neg left, if_neg right] at col
      by_cases h : p.1 ≤ L + δ/2
      · have := col.mp h
        constructor <;> linarith
      · have := mt col.mpr h
        constructor <;> linarith
  have dy : -(δ/2) ≤ p.2-q.2 ∧ p.2-q.2 ≤ δ/2 := by
    by_cases h : p.2 ≤ base + δ/2
    · have := row.mp h
      constructor <;> linarith
    · have := mt row.mpr h
      constructor <;> linarith
  unfold sq at far
  nlinarith [mul_nonneg (sub_nonneg.mpr dx.2) (sub_nonneg.mpr dx.1),
    mul_nonneg (sub_nonneg.mpr dy.2) (sub_nonneg.mpr dy.1)]

structure Strip (P : Set Point) (L δ : ℝ) (n : Nat) where
  pt : Fin n → Point
  unique : Function.Injective pt
  sorted : Monotone (fun i => (pt i).2)
  exactStrip : ∀ p, (∃ i, pt i = p) ↔ p ∈ P ∧ InStrip L δ p

variable {n : Nat}

/-- (5.10) Anchoring rows at the lower point improves the window to seven. -/
theorem strip_window (S : Strip P L δ n) (hδ : 0 < δ) (sep : Separated P L δ)
    {i j : Fin n} (close : sq (S.pt i) (S.pt j) < δ^2) : j.val ≤ i.val + 7 := by
  by_contra! gap
  have y : (S.pt j).2 ≤ (S.pt i).2 + δ := by
    unfold sq at close
    by_contra! h
    nlinarith [sq_nonneg ((S.pt i).1 - (S.pt j).1)]
  let idx : Fin 9 → Fin n := fun a => ⟨i.val + a.val, by omega⟩
  let code := fun a => box L δ (S.pt i).2 (S.pt (idx a))
  have vertical (a : Fin 9) :
      (S.pt i).2 ≤ (S.pt (idx a)).2 ∧ (S.pt (idx a)).2 ≤ (S.pt i).2 + δ :=
    ⟨S.sorted (show i ≤ idx a from Fin.le_def.mpr (Nat.le_add_right _ _)),
     le_trans (S.sorted (show idx a ≤ j from Fin.le_def.mpr (by simp [idx]; omega))) y⟩
  have inj : Function.Injective code := by
    intro a b hab
    obtain ⟨ha, sa⟩ := (S.exactStrip _).mp ⟨idx a, rfl⟩
    obtain ⟨hb, sb⟩ := (S.exactStrip _).mp ⟨idx b, rfl⟩
    have eq := S.unique (box_unique hδ sep ha hb sa sb (vertical a) (vertical b) hab)
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have impossible := Fintype.card_le_of_injective code inj
  exact (by decide : ¬ Fintype.card (Fin 9) ≤ Fintype.card (Bool × Bool × Bool)) impossible

def Valid (P : Set Point) (a : Pair) : Prop := a.1 ∈ P ∧ a.2 ∈ P ∧ a.1 ≠ a.2
def cost (a : Pair) := sq a.1 a.2
def Best (test : Pair → Prop) (a : Pair) : Prop :=
  test a ∧ ∀ b, test b → cost a ≤ cost b

def Candidate (a b : Pair) (S : Strip P L δ n) (e : Pair) : Prop :=
  e = a ∨ e = b ∨ ∃ i j : Fin n, i < j ∧ j.val ≤ i.val + 15 ∧ e = (S.pt i, S.pt j)

/-- Recursive execution relation. Only the two recursive winners and forward
strip comparisons enter the merge minimum. -/
inductive Run : Set Point → Pair → Prop where
  | small {P : Set Point} {a} (few : P.Finite ∧ P.ncard ≤ 3) (brute : Best (Valid P) a) : Run P a
  | combine {P a b answer L δ n} (S : Strip P L δ n)
      (left : Run {p ∈ P | p.1 ≤ L} a)
      (right : Run {p ∈ P | ¬ p.1 ≤ L} b)
      (pos : 0 < δ) (radius : δ^2 = min (cost a) (cost b))
      (scan : Best (Candidate a b S) answer) : Run P answer

/-- (5.11) Every result of the recursive algorithm minimizes Euclidean distance. -/
theorem Run.correct {a : Pair} (run : Run P a) : Best (Valid P) a := by
  induction run with
  | small _ brute => exact brute
  | @combine P a b answer L δ n S _ _ pos radius scan ih₁ ih₂ =>
    have sep : Separated P L δ := by
      intro p hp q hq ne same
      rw [radius]
      by_cases side : p.1 ≤ L
      · exact le_trans (min_le_left _ _)
          (ih₁.2 (p,q) ⟨⟨hp,side⟩,⟨hq,same.mp side⟩,ne⟩)
      · exact le_trans (min_le_right _ _)
          (ih₂.2 (p,q) ⟨⟨hp,side⟩,⟨hq,mt same.mpr side⟩,ne⟩)
    constructor
    · rcases scan.1 with eq | eq | ⟨i,j,lt,_,eq⟩
      · subst answer
        exact ⟨ih₁.1.1.1, ih₁.1.2.1.1, ih₁.1.2.2⟩
      · subst answer
        exact ⟨ih₂.1.1.1, ih₂.1.2.1.1, ih₂.1.2.2⟩
      · subst answer
        exact ⟨((S.exactStrip _).mp ⟨i,rfl⟩).1, ((S.exactStrip _).mp ⟨j,rfl⟩).1,
          fun e => (ne_of_lt lt) (S.unique e)⟩
    · rintro ⟨p,q⟩ ⟨hp,hq,ne⟩
      change cost answer ≤ sq p q
      by_cases close : sq p q < δ^2
      · obtain ⟨sp,sq'⟩ := close_strip pos sep hp hq ne close
        obtain ⟨i, rfl⟩ := (S.exactStrip p).mpr ⟨hp,sp⟩
        obtain ⟨j, rfl⟩ := (S.exactStrip q).mpr ⟨hq,sq'⟩
        have ij : i ≠ j := fun e => ne (congrArg S.pt e)
        rcases lt_or_gt_of_ne ij with lt | gt
        · have := strip_window S pos sep close
          exact scan.2 (_,_) (.inr (.inr ⟨i,j,lt,by omega,rfl⟩))
        · rw [sq_symm] at close ⊢
          have := strip_window S pos sep close
          exact scan.2 (_,_) (.inr (.inr ⟨j,i,gt,by omega,rfl⟩))
      · apply le_trans _ (le_of_not_gt close)
        rw [radius]
        exact le_min (scan.2 a (.inl rfl)) (scan.2 b (.inr (.inl rfl)))

/-- (5.12) For arbitrary n, take h to be the least exponent with n ≤ 2^h.
The linear merge charge includes at most 15 distance comparisons per point. -/
theorem recurrence (T : ℕ → ℕ) (c : ℕ) (small : ∀ n ≤ 3, T n ≤ c*n)
    (step : ∀ n > 3, T n ≤ T (n/2) + T ((n+1)/2) + c*n)
    (h : ℕ) : ∀ n ≤ 2^h, T n ≤ c*n*(h+1) := by
  induction h with
  | zero =>
    intro n hn
    simpa using small n (by simp at hn; omega)
  | succ h ih =>
    intro n hn
    by_cases few : n ≤ 3
    · exact le_trans (small n few) (Nat.le_mul_of_pos_right _ (by omega))
    rw [pow_succ] at hn
    have left := ih (n/2) (by omega)
    have right := ih ((n+1)/2) (by omega)
    have split : n/2 + (n+1)/2 = n := by omega
    calc
      T n ≤ _ := step n (by omega)
      _ ≤ c*(n/2)*(h+1) + c*((n+1)/2)*(h+1) + c*n :=
        Nat.add_le_add_right (Nat.add_le_add left right) _
      _ = c*n*(h+1+1) := by rw [← Nat.add_mul, ← Nat.mul_add, split]; ring

end Kleinberg.Divide.ClosestPair
