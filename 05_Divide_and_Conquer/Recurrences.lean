import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! ## §§5.1–5.2. Divide and conquer

The numbered recurrences follow the book's exact-halving convention.
The first level is size two. Bounds are uniform in depth and have explicit
constants. A separate theorem covers unequal halves in mergesort.
-/

namespace Kleinberg.Divide.Recurrences

variable {T : ℕ → ℕ} {c q : ℕ}

/-- (5.3), specialized to q = 2 for (5.1). -/
structure LinearSplit (T : ℕ → ℕ) (q c : ℕ) : Prop where
  base : T 2 ≤ c
  step : ∀ n ≥ 2, T (2*n) ≤ q * T n + c*n*2

private theorem dyadic (d : ℕ) : 2 ≤ 2 ^ (d+1) := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 d)

/-- (5.2) For n = 2^(d+1) the logarithm is d+1. -/
theorem merge_bound (h : LinearSplit T 2 c) (d : ℕ) :
    T (2^(d+1)) ≤ c * 2^(d+1) * (d+1) := by
  induction d with
  | zero => simpa using h.base.trans (Nat.le_mul_of_pos_right c (by decide : 0 < 2))
  | succ d ih =>
    rw [pow_succ' 2 (d+1)]
    calc
      _ ≤ _ := h.step _ (dyadic d)
      _ ≤ 2 * (c * 2^(d+1) * (d+1)) + c * 2^(d+1) * 2 := by gcongr
      _ = _ := by ring

/-- All sizes, using floor and ceiling and an upper bound d on the depth. -/
theorem merge_rounded (one : T 1 ≤ c)
    (step : ∀ n ≥ 2, T n ≤ T (n/2) + T ((n+1)/2) + c*n)
    (d n : ℕ) (pos : 1 ≤ n) (size : n ≤ 2^d) :
    T n ≤ c*n*(d+1) := by
  induction d generalizing n with
  | zero =>
    have : n = 1 := by rw [pow_zero] at size; omega
    simpa [this] using one
  | succ d ih =>
    by_cases h : n = 1
    · subst n; simpa using one.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos (d+1)))
    rw [pow_succ] at size
    apply (step n (by omega)).trans
    calc
      _ ≤ c*(n/2)*(d+1) + c*((n+1)/2)*(d+1) + c*n :=
        Nat.add_le_add_right (Nat.add_le_add (ih _ (by omega) (by omega))
          (ih _ (by omega) (by omega))) _
      _ = _ := by
        rw [← Nat.add_mul, ← Nat.mul_add, show n/2 + (n+1)/2 = n by omega]
        ring

/-- The extra 2cn term pays for the next combine step. -/
theorem branching (h : LinearSplit T q c) (hq : 3 ≤ q) (d : ℕ) :
    T (2^(d+1)) + 2*c*2^(d+1) ≤ 2*c*q^(d+1) := by
  induction d with
  | zero =>
    simp only [zero_add, pow_one]
    nlinarith [h.base]
  | succ d ih =>
    rw [pow_succ' 2 (d+1), pow_succ' q (d+1)]
    calc
      _ ≤ (q*T (2^(d+1)) + c*2^(d+1)*2) + 2*c*(2*2^(d+1)) :=
        Nat.add_le_add_right (h.step _ (dyadic d)) _
      _ = q*T (2^(d+1)) + 3*(2*c*2^(d+1)) := by ring
      _ ≤ q*T (2^(d+1)) + q*(2*c*2^(d+1)) := by gcongr
      _ = q*(T (2^(d+1)) + 2*c*2^(d+1)) := by ring
      _ ≤ q*(2*c*q^(d+1)) := Nat.mul_le_mul_left q ih
      _ = _ := by ring

theorem dyadic_power (q d : ℕ) (hq : 0 < q) :
    ((2 ^ d : ℕ) : ℝ) ^ Real.logb 2 q = ((q ^ d : ℕ) : ℝ) := by
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- (5.4) The exact real exponent is log base two of the branching factor. -/
theorem superlinear_bound (h : LinearSplit T q c) (hq : 3 ≤ q) (d : ℕ) :
    (T (2^(d+1)) : ℝ) ≤ 2*c*((2^(d+1) : ℕ) : ℝ)^Real.logb 2 q := by
  rw [dyadic_power _ _ (by omega)]
  exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) (branching h hq d))

/-- (5.5) One recursive call. -/
theorem linear_bound (h : LinearSplit T 1 c) (d : ℕ) : T (2^(d+1)) ≤ 2*c*2^(d+1) := by
  induction d with
  | zero => have := h.base; simp only [zero_add, pow_one]; omega
  | succ d ih =>
    rw [pow_succ' 2 (d+1)]
    have step := h.step _ (dyadic d)
    nlinarith

/-- (5.6) Two calls with quadratic combining cost. -/
theorem quadratic_bound (base : T 2 ≤ c)
    (step : ∀ n ≥ 2, T (2*n) ≤ 2*T n + c*(2*n)^2) (d : ℕ) :
    T (2^(d+1)) ≤ 2*c*(2^(d+1))^2 := by
  induction d with
  | zero => simp only [zero_add, pow_one]; nlinarith
  | succ d ih =>
    rw [pow_succ' 2 (d+1)]
    apply (step _ (dyadic d)).trans
    nlinarith

/-- (5.16) One call and a constant number of probes. -/
theorem logarithmic_bound (base : T 2 ≤ c)
    (step : ∀ n ≥ 2, T (2*n) ≤ T n + c) (d : ℕ) :
    T (2^(d+1)) ≤ c*(d+1) := by
  induction d with
  | zero => simpa using base
  | succ d ih =>
    rw [pow_succ' 2 (d+1), Nat.mul_succ c (d+1)]
    exact (step _ (dyadic d)).trans (Nat.add_le_add_right ih _)



/-! ### §5.5. Integer multiplication

At depth d the width allowance is 2^d + 2. Thus halving a width and
adding one carry bit fits the next allowance exactly. -/

def karatsuba : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => x * y
  | d+1, x, y =>
    let b := 2 ^ (2^d + 1)
    let hi := karatsuba d (x/b) (y/b)
    let lo := karatsuba d (x%b) (y%b)
    let both := karatsuba d (x/b + x%b) (y/b + y%b)
    hi * (b*b) + (both-hi-lo)*b + lo

theorem four_products (a b x y z : ℕ) :
    (a*z+x) * (b*z+y) = a*b*(z*z) + (a*y+x*b)*z + x*y := by ring

theorem karatsuba_correct (d x y : ℕ) : karatsuba d x y = x*y := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    simp only [karatsuba, ih]
    let b := 2 ^ (2^d + 1)
    have middle (u v r s : ℕ) : (u+r)*(v+s) - u*v - r*s = u*s+r*v := by
      rw [show (u+r)*(v+s) = u*s+r*v+r*s+u*v by ring]
      omega
    rw [middle, ← four_products, Nat.div_add_mod' x b, Nat.div_add_mod' y b]

theorem carry_fits (d x : ℕ) (h : x < 2 ^ (2^(d+1) + 2)) :
    let b := 2 ^ (2^d + 1)
    x/b < 2 ^ (2^d+2) ∧ x%b < 2 ^ (2^d+2) ∧ x/b + x%b < 2 ^ (2^d+2) := by
  let b := 2 ^ (2^d + 1)
  have pos : 0 < b := by unfold b; positivity
  have hh : x/b < b := by
    rw [Nat.div_lt_iff_lt_mul pos]
    unfold b
    rw [← pow_add, show 2^d+1 + (2^d+1) = 2^(d+1)+2 by rw [pow_succ]; omega]
    exact h
  have hl := Nat.mod_lt x pos
  rw [show (2 : ℕ)^(2^d + 2) = b*2 by unfold b; rw [← pow_succ]]
  dsimp only
  unfold b at hh hl ⊢
  omega

/-- Linear work of c units per allowed bit outside the three calls. -/
def multiplyCost (c : ℕ) : ℕ → ℕ
  | 0 => 3*c
  | d+1 => 3*multiplyCost c d + c*(2^(d+1) + 2)

theorem multiplyCost_bound (c d : ℕ) :
    multiplyCost c d + 6*c*2^d ≤ 9*c*3^d := by
  induction d with
  | zero => simp [multiplyCost]; omega
  | succ d ih =>
    rw [multiplyCost, pow_succ 2, pow_succ 3]
    have := Nat.le_mul_of_pos_right c (show 0 < 2^d by positivity)
    nlinarith

/-- (5.13) Padding to a dyadic width increases the constant by at most
a factor of three. The statement includes the extra bits in the sum calls. -/
theorem multiplication_bound (c n : ℕ) (hn : 0 < n) :
    (multiplyCost c (n.log2+1) : ℝ) ≤ 27*c*(n : ℝ)^Real.logb 2 3 := by
  have stage := (Nat.le_add_right _ _).trans (multiplyCost_bound c (n.log2+1))
  have exp : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have bound := Real.rpow_le_rpow (by positivity : 0 ≤ ((2^n.log2 : ℕ) : ℝ))
    (show ((2^n.log2 : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.log2_self_le hn.ne') exp
  have eq := dyadic_power 3 n.log2 (by decide)
  norm_num only [Nat.cast_ofNat] at eq
  rw [eq] at bound
  apply le_trans (Nat.cast_le.mpr stage)
  rw [pow_succ]
  push_cast at bound ⊢
  nlinarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) c)]

theorem subquadratic_exponent : Real.logb 2 3 ≤ (159/100 : ℝ) := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr
  apply le_of_pow_le_pow_left₀ (n := 100) (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), show 159/100 * ((100 : ℕ) : ℝ) =
    ((159 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-! ### Solved Exercise 1. Locate a peak using two adjacent probes. -/

def peak (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | fuel+1, lo, hi =>
    if lo < hi then
      let m := (lo+hi)/2
      let result := if a m < a (m+1) then peak a fuel (m+1) hi else peak a fuel lo m
      (result.1, result.2 + 2)
    else (lo,0)

theorem peak_spec (a : ℕ → ℤ) (p n : ℕ)
    (slope : ∀ i, i+1 < n → (a i < a (i+1) ↔ i < p))
    (fuel lo hi : ℕ) (l : lo ≤ p) (r : p ≤ hi) (b : hi < n)
    (enough : hi-lo < 2^fuel) :
    (peak a fuel lo hi).1 = p ∧ (peak a fuel lo hi).2 ≤ 2*fuel := by
  induction fuel generalizing lo hi with
  | zero => rw [pow_zero] at enough; simp [peak]; omega
  | succ d ih =>
    rw [pow_succ] at enough
    rw [peak]
    split
    · have h := slope ((lo+hi)/2) (by omega)
      simp only [h]
      split
      · have result := ih ((lo+hi)/2+1) hi (by omega) r b (by omega)
        exact ⟨result.1, by omega⟩
      · have result := ih lo ((lo+hi)/2) l (by omega) (by omega) (by omega)
        exact ⟨result.1, by omega⟩
    · exact ⟨by dsimp; omega, Nat.zero_le _⟩

theorem find_peak (a : ℕ → ℤ) (p n : ℕ) (hp : p < n)
    (slope : ∀ i, i+1 < n → (a i < a (i+1) ↔ i < p)) :
    let result := peak a (n.log2+1) 0 (n-1)
    result.1 = p ∧ result.2 ≤ 2*(n.log2+1) :=
  peak_spec a p n slope _ _ _ (by omega) (by omega) (by omega)
    (by have := Nat.lt_log2_self (n := n); omega)



/-! ### Solved Exercise 2

Maintain the best trade and a minimum-price day for a prefix. A zero-profit
same-day candidate represents abstention. Each extension is a constant-cost
merge with a singleton day, giving a linear bound. -/

structure Trade where
  low : ℕ
  buy : ℕ
  sell : ℕ

variable (price : ℕ → ℤ)

def gain (t : Trade) := price t.sell - price t.buy

def extend (t : Trade) (k : ℕ) : Trade :=
  let low := if price k < price t.low then k else t.low
  if gain price t < price k - price t.low then ⟨low,t.low,k⟩
  else ⟨low,t.buy,t.sell⟩

def trades : ℕ → Trade
  | 0 => ⟨0,0,0⟩
  | k+1 => extend price (trades k) (k+1)

structure Best (t : Trade) (k : ℕ) : Prop where
  lowDay : t.low ≤ k
  lowPrice : ∀ i ≤ k, price t.low ≤ price i
  order : t.buy ≤ t.sell
  bounds : t.sell ≤ k
  optimal : ∀ i j, i ≤ j → j ≤ k → price j - price i ≤ gain price t

theorem trades_best (k : ℕ) : Best price (trades price k) k := by
  induction k with
  | zero =>
    simp only [trades]
    constructor <;> simp [gain]
    grind
  | succ k ih =>
    let t := trades price k
    have low : t.low ≤ k := ih.lowDay
    have buy : t.buy ≤ t.sell := ih.order
    have sell : t.sell ≤ k := ih.bounds
    rw [trades]
    change Best price (extend price t (k+1)) _
    constructor
    · unfold extend; split_ifs <;> dsimp <;> omega
    · intro i hi
      have h : i = k+1 ∨ price t.low ≤ price i := by
        by_cases e : i = k+1
        · exact .inl e
        · exact .inr (ih.lowPrice i (by omega))
      unfold extend; split_ifs <;> dsimp <;> grind
    · unfold extend; split_ifs <;> dsimp <;> omega
    · unfold extend; split_ifs <;> dsimp <;> omega
    · intro i j ij hj
      have old : gain price t ≤ gain price (extend price t (k+1)) := by
        unfold extend; split_ifs <;> simp only [gain] at * <;> omega
      by_cases last : j = k+1
      · subst j
        by_cases same : i = k+1
        · subst i; exact le_trans (by simpa using ih.optimal k k le_rfl le_rfl) old
        have cheap : price t.low ≤ price i := ih.lowPrice i (by omega)
        unfold extend; split_ifs <;> simp only [gain] at * <;> omega
      · exact le_trans (ih.optimal i j ij (by omega)) old

def recommendation (k : ℕ) : Option (ℕ × ℕ) :=
  let t := trades price k
  if 0 < gain price t then some (t.buy,t.sell) else none

theorem trade_spec (k : ℕ) :
    match recommendation price k with
    | none => ∀ i j, i < j → j ≤ k → price j ≤ price i
    | some (a,b) => a < b ∧ b ≤ k ∧ price a < price b ∧
        ∀ i j, i < j → j ≤ k → price j - price i ≤ price b - price a := by
  have v := trades_best price k
  unfold recommendation
  dsimp only
  by_cases h : 0 < gain price (trades price k)
  · simp only [if_pos h]
    unfold gain at h
    have lt : (trades price k).buy < (trades price k).sell :=
      lt_of_le_of_ne v.order (fun e => by rw [e] at h; omega)
    exact ⟨lt,v.bounds,by omega,fun i j ij hj => v.optimal i j ij.le hj⟩
  · simp only [if_neg h]
    intro i j ij hj
    have := v.optimal i j ij.le hj
    omega

end Kleinberg.Divide.Recurrences


