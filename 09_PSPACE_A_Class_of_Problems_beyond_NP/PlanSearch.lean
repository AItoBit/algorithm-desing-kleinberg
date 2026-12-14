import Planning

/-! Chapter 9 §9.4. Counter-based reachability for arbitrary step budgets.
A state is an n-bit vector. The counter visits the possible midpoint states
one at a time, never constructing a list of all configurations. -/

namespace Kleinberg.Planning
namespace BitSearch
variable {n : ℕ}

structure Operator (n : ℕ) where
  pre : BitVec n
  add : BitVec n
  del : BitVec n
  consistent : add &&& del = 0

/-- Prerequisites need only be a subset. Nonaffected bits are preserved. -/
def transition (ops : List (Operator n)) (x y : BitVec n) : Bool :=
  ops.any fun op => decide (x &&& op.pre = op.pre) &&
    decide ((x &&& ~~~op.del) ||| op.add = y)

def Applies (op : Operator n) (x y : BitVec n) :=
  (∀ i (hi : i < n), op.pre[i] = true → x[i] = true) ∧
  ∀ i (hi : i < n), y[i] = true ↔ op.add[i] = true ∨ (x[i] = true ∧ op.del[i] = false)

theorem transition_spec (ops : List (Operator n)) (x y : BitVec n) :
    transition ops x y = true ↔ ∃ op ∈ ops, Applies op x y := by
  simp only [transition,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine exists_congr fun op => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨pre, rfl⟩
    constructor
    · intro i hi h
      have hh := congrArg (fun z : BitVec n => z[i]) pre
      simpa [h] using hh
    · intro i hi
      simp [or_comm]
  rintro ⟨pre,result⟩
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    cases h : op.pre[i]
    · simp [h]
    · simp [h,pre i hi h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have b := result i hi
  simp only [BitVec.getElem_or,BitVec.getElem_and,BitVec.getElem_not]
  apply Bool.eq_iff_iff.mpr
  simp [b, or_comm]

/-- Tail recursion counts down. At most one test result is live at a time. -/
def scan (p : BitVec n → Bool) : ℕ → Bool
  | 0 => false
  | k+1 => if p (BitVec.ofNat n k) then true else scan p k

theorem scan_upto (p : BitVec n → Bool) (k : ℕ) :
    scan p k = true ↔ ∃ i < k, p (BitVec.ofNat n i) = true := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    split
    · rename_i h
      exact iff_of_true rfl ⟨k,by omega,h⟩
    rename_i h
    rw [ih]
    constructor
    · rintro ⟨i,hi,hp⟩
      exact ⟨i,by omega,hp⟩
    rintro ⟨i,hi,hp⟩
    have ne : i ≠ k := fun e => h (e ▸ hp)
    exact ⟨i,by omega,hp⟩

theorem scan_all (p : BitVec n → Bool) :
    scan p (2^n) = true ↔ ∃ w, p w = true := by
  rw [scan_upto]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨_,h⟩
  rintro ⟨w,h⟩
  exact ⟨w.toNat,w.isLt,by simpa [BitVec.ofNat_toNat]⟩

/-- Split odd budgets into floor and ceiling. The two recursive calls
are evaluated sequentially and the midpoint is discarded before advancing. -/
def search (edge : BitVec n → BitVec n → Bool) (L : ℕ) (u v : BitVec n) : Bool :=
  if L ≤ 1 then decide (u = v) || (decide (L = 1) && edge u v)
  else scan (fun w => search edge (L / 2) u w && search edge (L - L / 2) w v) (2^n)
termination_by L
decreasing_by all_goals omega

theorem search_spec (edge : BitVec n → BitVec n → Bool) (L : ℕ) (u v : BitVec n) :
    search edge L u v = true ↔ Within (fun x y => edge x y = true) u v L := by
  induction L using Nat.strong_induction_on generalizing u v with
  | h L ih =>
    rw [search]
    split
    · rename_i bound
      simp only [Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨rfl,h⟩)
        · exact ⟨0,Nat.zero_le _,.nil _⟩
        · exact ⟨1,le_rfl,.cons h (.nil _)⟩
      rintro ⟨k,hk,h⟩
      cases h with
      | nil => exact .inl rfl
      | cons e p =>
        cases p with
        | nil => exact .inr ⟨by omega,e⟩
        | cons => omega
    rw [scan_all]
    have a := ih (L/2) (by omega)
    have b := ih (L-L/2) (by omega)
    simp only [Bool.and_eq_true,a,b]
    rw [← Planning.split, Nat.add_sub_of_le (Nat.div_le_self L 2)]

def solve (ops : List (Operator n)) (start goal : BitVec n) :=
  search (transition ops) (2^n-1) start goal

/-- Exact goal semantics include the empty plan. The finite-state argument
is used only in the proof, and no enumeration is passed to the solver. -/
theorem solve_spec (ops : List (Operator n)) (start goal : BitVec n) :
    solve ops start goal = true ↔
      ∃ k, Steps (fun x y => ∃ op ∈ ops, Applies op x y) start goal k := by
  unfold solve
  rw [search_spec]
  simp only [transition_spec]
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨_,h⟩
  intro h
  let e : Fin (2^n) ≃ BitVec n := ⟨BitVec.ofFin,BitVec.toFin,
    BitVec.toFin_ofFin,BitVec.ofFin_toFin⟩
  letI : Fintype (BitVec n) := Fintype.ofEquiv _ e
  have card : Fintype.card (BitVec n) = 2^n :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  simpa only [card] using short_plan h

/-- Maximum nested search frames, counting the root. The counter loop
is tail recursive. The two children use the same workspace. -/
def frames (L : ℕ) : ℕ :=
  if L ≤ 1 then 1 else 1 + max (frames (L / 2)) (frames (L - L / 2))
termination_by L
decreasing_by all_goals omega

theorem frames_le (L d : ℕ) (h : L ≤ 2^d) : frames L ≤ d+1 := by
  induction d generalizing L with
  | zero => simp at h; rw [frames,if_pos h]
  | succ d ih =>
    rw [frames]
    split
    · omega
    rw [pow_succ] at h
    have := ih (L/2) (by omega)
    have := ih (L-L/2) (by omega)
    omega

/-- Abstract bit model. Each frame has two endpoints, midpoint, an
(n+1)-bit scan counter, two budget registers and control bits. Read-only
input and the edge test's temporary memory are accounted separately. -/
def stack (n b L : ℕ) := frames L * (4*n + 2*b + 8)

theorem stack_general (n L : ℕ) :
    stack n (Nat.log 2 L + 1) L ≤ (Nat.log 2 L + 2) * (4*n + 2*(Nat.log 2 L + 1) + 8) :=
  Nat.mul_le_mul_right _ (frames_le _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le)

theorem stack_solve (n : ℕ) : stack n n (2^n-1) ≤ (n+1)*(6*n+8) := by
  unfold stack
  rw [show 4*n + 2*n + 8 = 6*n + 8 by omega]
  exact Nat.mul_le_mul_right _ (frames_le _ _ (Nat.sub_le _ _))

example : search (fun x y : BitVec 2 => x + 1 == y) 3 0 3 = true ∧
    search (fun x y : BitVec 2 => x + 1 == y) 2 0 3 = false := by
  constructor
  · rw [search_spec]
    exact ⟨3,le_rfl,.cons (y := 1) (by decide)
      (.cons (y := 2) (by decide) (.cons (y := 3) (by decide) (.nil _)))⟩
  rw [Bool.eq_false_iff, ne_eq, search_spec]
  rintro ⟨k,hk,h⟩
  cases h with
  | cons e h =>
    simp at e
    subst_vars
    cases h with
    | cons e h =>
      simp at e
      subst_vars
      cases h with
      | cons => omega

end BitSearch
end Kleinberg.Planning
