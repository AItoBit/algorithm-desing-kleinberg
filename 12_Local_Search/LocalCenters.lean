import Mathlib.Tactic

/-!
# Chapter 12, Solved Exercise 1. Alternating center selection

Radii are nonnegative real numbers. Squared Euclidean distances avoid
taking square roots. An assignment is a function, permitting any choice
among tied nearest centers.
-/

namespace Kleinberg.LocalCenters

abbrev Point := ℝ × ℝ

def sq (p q : Point) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

variable {S K : Type}

def Fits (x : S → Point) (c : K → Point) (a : S → K) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ i, sq (x i) (c (a i)) ≤ r^2

def Nearest (x : S → Point) (c : K → Point) (a : S → K) : Prop :=
  ∀ i j, sq (x i) (c (a i)) ≤ sq (x i) (c j)

def Radius (x : S → Point) (c : K → Point) (a : S → K) (r : ℝ) : Prop :=
  Fits x c a r ∧ ∀ a' r', Fits x c a' r' → r ≤ r'

def Recentered (x : S → Point) (a : S → K) (c : K → Point) (r : ℝ) : Prop :=
  Fits x c a r ∧ ∀ c' r', Fits x c' a r' → r ≤ r'

/-- The selected circles minimize the largest assigned radius, a consequence
of minimizing every cluster radius separately. -/
theorem individual_minima (x : S → Point) (a : S → K) (c : K → Point)
    (r : ℝ) (fit : Fits x c a r)
    (tight : ∃ i, sq (x i) (c (a i)) = r^2)
    (minimize : ∀ j y R, (∀ i, a i = j → sq (x i) y ≤ R) →
      ∀ i, a i = j → sq (x i) (c j) ≤ R) :
    Recentered x a c r := by
  refine ⟨fit, ?_⟩
  rintro c' r' ⟨hr,h⟩
  obtain ⟨i,hi⟩ := tight
  have bound : sq (x i) (c (a i)) ≤ r'^2 :=
    minimize (a i) (c' (a i)) _ (fun j hj => by simpa [hj] using h j) i rfl
  nlinarith

/-- Part (a). Each strict run has at most twice as many steps as possible
partitions. A partition cannot recur two or more steps later. This argument
even permits different minimizing center choices for the same partition. -/
theorem termination [Fintype S] [Fintype K] (x : S → Point)
    (c : ℕ → K → Point) (a : ℕ → S → K) (r u : ℕ → ℝ) (d : ℕ)
    (rad : ∀ t ≤ d, Radius x (c t) (a t) (r t))
    (move : ∀ t < d, Recentered x (a t) (c (t+1)) (u t))
    (dec : ∀ i j, i < j → j ≤ d → r j < r i) :
    d ≤ 2 * Fintype.card K ^ Fintype.card S := by
  classical
  have noRepeat (i j : ℕ) (h : i+1 < j) (hj : j < d) (eq : a i = a j) : False := by
    have low := (rad (i+1) (by omega)).2 _ _ (move i (by omega)).1
    have high := (move i (by omega)).2 (c j) (r j) (by rw [eq]; exact (rad j hj.le).1)
    exact (dec _ _ h hj.le).not_ge (low.trans high)
  let f (i : Fin ((d+1)/2)) := a (2*i.val)
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (noRepeat (2*i.val) (2*j.val) (by omega) (by omega) eq).elim
    · exact Fin.ext h
    · exact (noRepeat (2*j.val) (2*i.val) (by omega) (by omega) eq.symm).elim
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fun] at bound
  omega

/-! ### Part (b). A rectangle of width 2 and height 4b. -/

def corners (b : ℝ) (i : Bool × Bool) : Point :=
  (if i.1 then 1 else -1, if i.2 then 2*b else -(2*b))

def columns (j : Bool) : Point := (if j then 1 else -1, 0)
def rows (b : ℝ) (j : Bool) : Point := (0, if j then 2*b else -(2*b))

theorem column_nearest (b : ℝ) : Nearest (corners b) columns Prod.fst := by
  rintro ⟨i,j⟩ l
  cases i <;> cases j <;> cases l <;> norm_num [corners,columns,sq]

theorem column_fits (b : ℝ) (hb : 1 < b) : Fits (corners b) columns Prod.fst (2*b) := by
  refine ⟨by linarith, ?_⟩
  rintro ⟨i,j⟩
  cases i <;> cases j <;> norm_num [corners,columns,sq]

theorem column_radius (b : ℝ) (hb : 1 < b) : Radius (corners b) columns Prod.fst (2*b) := by
  refine ⟨column_fits b hb, ?_⟩
  rintro a r ⟨hr,h⟩
  have bound := (column_nearest b (true,true) _).trans (h (true,true))
  norm_num [sq,corners,columns] at bound
  nlinarith

/-- For either column, a disk containing both endpoints has radius at
least 2b. Equality forces its center to be the vertical midpoint. -/
theorem vertical_pair (b : ℝ) (j : Bool) (p : Point) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, sq (corners b (j,i)) p ≤ r^2) :
    2*b ≤ r ∧ (r = 2*b → p = columns j) := by
  have ht := h true
  have hf := h false
  let t : ℝ := if j then 1 else -1
  change (t - p.1)^2 + (2*b - p.2)^2 ≤ r^2 at ht
  change (t - p.1)^2 + (-(2*b) - p.2)^2 ≤ r^2 at hf
  have key : (t - p.1)^2 + p.2^2 + (2*b)^2 ≤ r^2 := by linarith
  refine ⟨by nlinarith [sq_nonneg (t-p.1),sq_nonneg p.2], ?_⟩
  intro eq
  rw [eq] at key
  have a : (t - p.1)^2 = 0 := by nlinarith [sq_nonneg (t-p.1),sq_nonneg p.2]
  have d : p.2^2 = 0 := by nlinarith [sq_nonneg (t-p.1),sq_nonneg p.2]
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp a)).symm (sq_eq_zero_iff.mp d)

theorem column_fixed (b : ℝ) (hb : 1 < b) :
    Recentered (corners b) Prod.fst columns (2*b) ∧
    ∀ c, Fits (corners b) c Prod.fst (2*b) → c = columns := by
  refine ⟨⟨column_fits b hb, ?_⟩, ?_⟩
  · rintro c r ⟨hr,h⟩
    exact (vertical_pair b true (c true) r hr (fun i => h (true,i))).1
  · rintro c ⟨hr,h⟩
    funext j
    exact (vertical_pair b j (c j) _ hr (fun i => h (j,i))).2 rfl

theorem row_fits (b : ℝ) : Fits (corners b) (rows b) Prod.snd 1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨i,j⟩
  cases i <;> cases j <;> norm_num [corners,rows,sq]


/-- Three of the four sites already force radius at least one, since two
of them must share a center. -/
theorem row_optimal (b : ℝ) (hb : 1 < b) (c : Bool → Point)
    (a : Bool × Bool → Bool) (r : ℝ) (fit : Fits (corners b) c a r) : 1 ≤ r := by
  have pair (i j : Bool × Bool) (eq : a i = a j)
      (far : 4 ≤ sq (corners b i) (corners b j)) : 1 ≤ r := by
    have hi := fit.2 i
    have hj := fit.2 j
    rw [eq] at hi
    have hr := fit.1
    unfold sq at hi hj far
    nlinarith [sq_nonneg ((corners b i).1 + (corners b j).1 - 2 * (c (a j)).1),
      sq_nonneg ((corners b i).2 + (corners b j).2 - 2 * (c (a j)).2)]
  have same : a (true,true) = a (true,false) ∨ a (true,true) = a (false,true) ∨
      a (true,false) = a (false,true) := by
    cases a (true,true) <;> cases a (true,false) <;> cases a (false,true) <;> decide
  rcases same with eq|eq|eq <;> apply pair _ _ eq <;> norm_num [corners,sq] <;> nlinarith

/-- At these initial centers one full update leaves the solution unchanged.
The optimal radius is exactly one, while the returned radius exceeds b. -/
theorem no_constant (b : ℝ) (hb : 1 < b) :
    Nearest (corners b) columns Prod.fst ∧
    Radius (corners b) columns Prod.fst (2*b) ∧
    Recentered (corners b) Prod.fst columns (2*b) ∧
    Fits (corners b) (rows b) Prod.snd 1 ∧
    (∀ (c : Bool → Point) a r, Fits (corners b) c a r → 1 ≤ r) ∧ b * 1 < 2*b :=
  ⟨column_nearest b, column_radius b hb, (column_fixed b hb).1, row_fits b,
    row_optimal b hb, by linarith⟩

end Kleinberg.LocalCenters
