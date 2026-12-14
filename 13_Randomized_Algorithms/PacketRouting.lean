import Chernoff

/-! # Kleinberg & Tardos, §13.11. Block schedules from independent offsets

A packet's simple route gives the zero-based hop at which it uses each
edge. Skipped hop indices allow idle blocks. No edge is traversed twice
by a single packet. Probabilities are finite sums over the offset vectors.
-/

namespace Kleinberg.Randomized.PacketRouting

open Finset Real Chernoff
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] {c d r b : ℕ}

structure Routes (I E : Type) [Fintype I] (c d : ℕ) where
  hop : I → E → Option (Fin d)
  single : ∀ i e f k, hop i e = some k → hop i f = some k → e = f
  congestion : ∀ e, (univ.filter fun i => (hop i e).isSome).card ≤ c

variable (R : Routes I E c d)

def Hit (e : E) (t : ℕ) (i : I) (s : Fin r) : Prop :=
  ∃ k, R.hop i e = some k ∧ s.val + k.val = t

def group (s : I → Fin r) (e : E) (t : ℕ) : Finset I :=
  univ.filter fun i => Hit R e t i (s i)

def Violates (s : I → Fin r) (b : ℕ) (e : E) (t : ℕ) := b < (group R s e t).card

def Overload (s : I → Fin r) (b : ℕ) :=
  ∃ j : E × Fin (r+d), Violates R s b j.1 j.2.val

def slot (S : Finset I) (i : I) :=
  if hi : i ∈ S then (S.equivFin ⟨i,hi⟩).val else 0

def time (s : I → Fin r) (b : ℕ) (i : I) (e : E) (k : Fin d) :=
  let t := (s i).val + k.val
  t*b + slot (group R s e t) i

/-- Only route edges are transmitted. Each transmission is before the
deadline, obeys route order, and has exclusive use of its edge. -/
def ValidSchedule (T : I → E → Fin d → ℕ) (deadline : ℕ) :=
  (∀ i e k, R.hop i e = some k → T i e k < deadline) ∧
  (∀ i e f k l, R.hop i e = some k → R.hop i f = some l → k < l → T i e k < T i f l) ∧
  (∀ i j e k l, R.hop i e = some k → R.hop j e = some l → T i e k = T j e l → i = j)

private theorem before {t u x y : ℕ} (a : t < u) (h : x < b) :
    t*b + x < u*b + y := by
  have := Nat.mul_le_mul_right b (show t+1 ≤ u from a)
  rw [Nat.add_mul,one_mul] at this
  omega

/-- (13.47) Construct an injection into the b available time slots
separately for every edge and block. -/
theorem valid (s : I → Fin r) (good : ¬ Overload R s b) :
    ValidSchedule R (time R s b) (b*(r+d)) := by
  have mem (i e k) (h : R.hop i e = some k) :
      i ∈ group R s e ((s i).val + k.val) :=
    mem_filter.mpr ⟨mem_univ _,k,h,rfl⟩
  have fits (i e k) (h : R.hop i e = some k) :
      slot (group R s e ((s i).val+k.val)) i < b := by
    let j : E × Fin (r+d) := (e,⟨(s i).val+k.val, by omega⟩)
    have small : (group R s e ((s i).val+k.val)).card ≤ b :=
      le_of_not_gt (fun gt => good ⟨j,gt⟩)
    rw [slot,dif_pos (mem i e k h)]
    exact lt_of_lt_of_le (Fin.isLt _) small
  refine ⟨fun i e k h => duration (s i).isLt k.isLt (fits i e k h),?_,?_⟩
  · intro i e f k l h _ lt
    exact before (Nat.add_lt_add_left lt _) (fits i e k h)
  · intro i j e k l hi hj eq
    unfold time at eq
    dsimp only at eq
    have same : (s i).val + k.val = (s j).val + l.val := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with a | a
      · exact (ne_of_lt (before a (fits i e k hi))) eq
      · exact (ne_of_lt (before a (fits j e l hj))) eq.symm
    rw [same] at eq
    have h := Nat.add_left_cancel eq
    have mi := mem i e k hi
    rw [same] at mi
    rw [slot,dif_pos mi,slot,dif_pos (mem j e l hj)] at h
    exact congrArg Subtype.val ((group R s e _).equivFin.injective (Fin.ext h))

def uniform (_s : I → Fin r) : ℝ := ∏ _i : I, (1 : ℝ) / r

theorem normalized (hr : 0 < r) : (∑ s : I → Fin r, uniform s) = 1 := by
  unfold uniform
  rw [← Fintype.prod_sum (fun (_ : I) (_ : Fin r) => (1 : ℝ) / r)]
  exact prod_eq_one fun i _ => by simp [Nat.ne_of_gt hr]

def marginal (f : I → Fin r → Bool) (i : I) : ℝ :=
  ∑ s, if f i s then (1:ℝ) / r else 0

omit [Fintype I] in
private theorem law (hr : 0 < r) (f : I → Fin r → Bool) (i : I) (v : Bool) :
    weight (marginal f) i v = ∑ s, if f i s = v then (1:ℝ) / r else 0 := by
  cases v
  · change 1 - marginal f i = _
    rw [sub_eq_iff_eq_add, marginal, ← sum_add_distrib]
    have h (s : Fin r) : (if f i s = false then (1:ℝ) / r else 0) +
        (if f i s then (1:ℝ) / r else 0) = (1:ℝ) / r := by cases f i s <;> simp
    simp_rw [h]
    simp [Nat.ne_of_gt hr]
  · rfl

/-- Coordinatewise images of independent offsets have the product bit law.
This proves the independence needed for each use of the tail estimate. -/
theorem images (hr : 0 < r) (f : I → Fin r → Bool) (A : (I → Bool) → Prop) :
    (∑ s : I → Fin r, if A (fun i => f i (s i)) then uniform s else 0) =
      prob (marginal f) A := by
  have push (x : I → Bool) : mass (marginal f) x =
      ∑ s : I → Fin r, if (fun i => f i (s i)) = x then uniform s else 0 := by
    unfold mass
    simp_rw [law hr f]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro s _
    rw [prod_ite_zero]
    simp [funext_iff,uniform]
  unfold prob
  conv_rhs => rw [← sum_filter]
  simp_rw [push]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_ite_eq]
  simp

def hitBit (e : E) (t : ℕ) (i : I) (s : Fin r) : Bool := decide (Hit R e t i s)

theorem marginals (hr : 0 < r) (e : E) (t : ℕ) :
    let p := marginal (r := r) (hitBit R e t)
    Valid p ∧ (∑ i, p i) ≤ (c : ℝ) / r := by
  let f := hitBit (r := r) R e t
  have one (i : I) : marginal f i ≤ if (R.hop i e).isSome then (1:ℝ) / r else 0 := by
    let S := univ.filter (fun s => f i s = true)
    have decode (s : Fin r) (hs : s ∈ S) : Hit R e t i s := by
      simpa [f,hitBit] using (mem_filter.mp hs).2
    have card : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨k,hk,hx⟩ := decode x hx
      obtain ⟨l,hl,hy⟩ := decode y hy
      have := Option.some.inj (hk.symm.trans hl)
      subst l
      exact Fin.ext (by omega)
    rw [marginal, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases empty : S.card = 0
    · change (S.card : ℝ) * _ ≤ _
      rw [empty,Nat.cast_zero,zero_mul]
      split <;> positivity
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨k,hk,_⟩ := decode _ hx
    have full : S.card = 1 := by omega
    change (S.card : ℝ) * _ ≤ _
    simp [full,hk]
  constructor
  · intro i
    refine ⟨sum_nonneg (fun _ _ => by split <;> positivity),(one i).trans ?_⟩
    split
    · exact div_le_self (by norm_num) (by exact_mod_cast hr : (1:ℝ) ≤ r)
    · norm_num
  · apply (sum_le_sum (s := univ) (fun i _ => one i)).trans
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast R.congestion e) (by positivity)

theorem one_block (hr : 0 < r) (e : E) (t : ℕ) {μ : ℝ}
    (mean : (c : ℝ) / r ≤ μ) (cap : 3*μ ≤ b) :
    (∑ s : I → Fin r, if Violates R s b e t then uniform s else 0) ≤
      exp (-((3*log 3-2)*μ)) := by
  let f := hitBit (r := r) R e t
  have h := marginals R hr e t
  have tail := (packet h.1 (h.2.trans mean)).2
  rw [← images hr] at tail
  apply le_trans _ tail.le
  apply sum_le_sum
  intro s _
  have identity : load (fun i => f i (s i)) = ((group R s e t).card : ℝ) := by
    simp [load,bit,f,hitBit,group,sum_boole]
  have pos : 0 ≤ uniform s := by unfold uniform; exact prod_nonneg fun _ _ => by positivity
  split
  · rename_i high
    unfold Violates at high
    have : 3*μ < load (fun i => f i (s i)) :=
      identity.symm ▸ (lt_of_le_of_lt cap (by exact_mod_cast high))
    exact le_of_eq (if_pos this).symm
  · split <;> simp [pos]

variable [Fintype E]

/-- (13.48) No independence between different edge-block events is
needed. The exact union factor is m(r+d), with m the number of edges. -/
theorem failure (hr : 0 < r) {μ : ℝ}
    (mean : (c : ℝ) / r ≤ μ) (cap : 3*μ ≤ b) :
    (∑ s : I → Fin r, if Overload R s b then uniform s else 0) ≤
      (Fintype.card E : ℝ) * (r + (d : ℝ)) * exp (-((3*log 3-2)*μ)) := by
  have h := aggregate (fun s : I → Fin r => uniform s)
    (fun s => prod_nonneg fun _ _ => by positivity)
    (fun (j : E × Fin (r+d)) s => Violates R s b j.1 j.2.val)
    _ (fun j => one_block R hr j.1 j.2.val mean cap)
  simp only [Fintype.card_prod, Fintype.card_fin,Nat.cast_add,Nat.cast_mul] at h
  apply le_trans _ h
  apply sum_le_sum
  intro s _
  by_cases bad : ∃ j : E × Fin (r+d), Violates R s b j.1 j.2.val <;> simp [Overload,bad]

/-- Integer parameters use upward rounding, so congestion divided by
the number of offset choices is at most the desired threshold. -/
theorem rounded {L : ℝ} (hc : 0 < c) (hd : 0 < d) (hL : 1 ≤ L) :
    let r := ⌈(c:ℝ) / L⌉₊
    let b := ⌈3*L⌉₊
    0 < r ∧ r ≤ c ∧ (c : ℝ) / r ≤ L ∧ 3*L ≤ b ∧
      (b : ℝ) * (r + (d : ℝ)) ≤ 4*c + 8*L*d := by
  intro r b
  have pos : 0 < L := by linarith
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have size : r ≤ c := Nat.ceil_le.mpr (div_le_self (by positivity) hL)
  have mean : (c : ℝ) / r ≤ L := by
    rw [div_le_iff₀ (by positivity : 0 < (r : ℝ)),mul_comm]
    exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  refine ⟨hr,size,mean,Nat.le_ceil _,?_⟩
  have cap : (b : ℝ) ≤ 4*L :=
    le_trans (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 3*L)).le (by linarith)
  have offset : (r:ℝ)*L ≤ c+L := by
    have := (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ c/L))
    change (r : ℝ) < _ at this
    have lt := (lt_div_iff₀ pos).mp (show (r:ℝ)-1 < c/L by linarith)
    linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact le_trans (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (r:ℝ)+d)) (by nlinarith)

/-- Let N bound c+d and K = mN. A logarithmic block size with any
chosen exponent q gives failure probability at most K/K^q. On its
complement the actual schedule takes at most 4c + 8dq log K steps. -/
theorem high_probability {K : ℝ} {q : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hK : 0 < K) (size : (Fintype.card E : ℝ) * (c + (d:ℝ)) ≤ K)
    (threshold : 1 ≤ q * log K) :
    let L := (q : ℝ) * log K
    let r := ⌈(c:ℝ) / L⌉₊
    let b := ⌈3*L⌉₊
    (∑ s : I → Fin r, if Overload R s b then uniform s else 0) ≤ K / K^q ∧
    ∀ s : I → Fin r, ¬ Overload R s b →
      ValidSchedule R (time R s b) (b*(r+d)) ∧
      ((b*(r+d) : ℕ) : ℝ) ≤ 4*c + 8*L*d := by
  intro L r b
  obtain ⟨hr,rc,mean,cap,bound⟩ := rounded hc hd threshold
  refine ⟨(failure R hr mean cap).trans ?_,fun s good => ⟨valid R s good,?_⟩⟩
  · have hlog : 1 < log 3 := by
      rw [← exp_lt_exp,exp_log (by norm_num : (0:ℝ) < 3)]
      linarith [exp_one_lt_d9]
    have expo : exp (-((3*log 3-2)*L)) ≤ 1 / K^q := by
      calc
        _ ≤ exp (-L) := exp_le_exp.mpr (by change 1 ≤ L at threshold; nlinarith)
        _ = _ := by unfold L; rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hK,one_div]
    rw [← mul_one_div K (K^q)]
    apply mul_le_mul _ expo (exp_pos _).le hK.le
    apply le_trans _ size
    exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr rc) le_rfl) (by positivity)
  · push_cast
    exact bound

end
end Kleinberg.Randomized.PacketRouting
