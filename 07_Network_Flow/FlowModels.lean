import Circulation

/-! # Chapter 7. Integral network reductions, §§7.8–7.12 and (7.69)

Network variables are indexed by the layers of the constructed networks.
Unit-capacity integral edges are Booleans. Forced unit flows are substituted.
-/
namespace Kleinberg.FlowModels
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def rows (x : I → J → Bool) (i : I) := ∑ j, (x i j).toNat
def cols (x : I → J → Bool) (j : J) := ∑ i, (x i j).toNat
theorem totals (x : I → J → Bool) : ∑ i, rows x i = ∑ j, cols x j :=
  sum_comm

/-- (7.53) s-to-customer, product-to-t and return flows. -/
theorem survey (purchased : I → J → Prop) (a b : I → ℕ) (u v : J → ℕ) :
    (∃ x : I → J → Bool, (∀ i j, x i j → purchased i j) ∧
      (∀ i, a i ≤ rows x i ∧ rows x i ≤ b i) ∧ (∀ j, u j ≤ cols x j ∧ cols x j ≤ v j)) ↔
    ∃ (x : I → J → Bool) (s : I → ℕ) (t : J → ℕ) (r : ℕ),
      (∀ i j, x i j → purchased i j) ∧
      (∀ i, a i ≤ s i ∧ s i ≤ b i ∧ s i = rows x i) ∧
      (∀ j, u j ≤ t j ∧ t j ≤ v j ∧ t j = cols x j) ∧
      (∑ i, a i) ≤ r ∧ r ≤ (∑ i, b i) ∧ r = (∑ i, s i) ∧ r = ∑ j, t j := by
  constructor
  · rintro ⟨x,ok,l,h⟩
    exact ⟨x,rows x,cols x,∑ i, rows x i, ok, fun i => ⟨(l i).1,(l i).2,rfl⟩,
      fun j => ⟨(h j).1,(h j).2,rfl⟩, sum_le_sum (fun i _ => (l i).1),
      sum_le_sum (fun i _ => (l i).2),rfl,totals x⟩
  · rintro ⟨x,s,t,r,ok,l,h,_⟩
    exact ⟨x,ok,fun i => (l i).2.2 ▸ And.intro (l i).1 (l i).2.1,
      fun j => (h j).2.2 ▸ And.intro (h j).1 (h j).2.1⟩

/-- (7.54) A path cover is encoded by links between consecutive flights.
At most one predecessor and successor are allowed. A strictly increasing
time rank rules out cycles. Routes are counted by their first flights. -/
theorem airline (link : I → I → Prop) (rank : I → ℕ)
    (later : ∀ i j, link i j → rank i < rank j) (k : ℕ) :
    (∃ x : I → I → Bool, (∀ i j, x i j → link i j ∧ rank i < rank j) ∧
      (∀ i, cols x i ≤ 1 ∧ rows x i ≤ 1) ∧ (∑ i, (1 - cols x i)) ≤ k) ↔
    ∃ (x : I → I → Bool) (s t : I → ℕ) (idle : ℕ),
      (∀ i j, x i j → link i j) ∧
      (∀ i, s i + cols x i = 1 ∧ rows x i + t i = 1) ∧
      (∑ i, s i) + idle = k ∧ (∑ i, t i) + idle = k := by
  constructor
  · rintro ⟨x,ok,deg,lim⟩
    let s := fun i => 1 - cols x i
    let t := fun i => 1 - rows x i
    have eq : ∑ i, s i = ∑ i, t i := by
      have ls : (∑ i, s i) + ∑ i, cols x i = ∑ _ : I, (1:ℕ) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => Nat.sub_add_cancel (deg i).1
      have lt : (∑ i, t i) + ∑ i, rows x i = ∑ _ : I, (1:ℕ) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => Nat.sub_add_cancel (deg i).2
      rw [totals] at lt
      exact Nat.add_right_cancel (ls.trans lt.symm)
    refine ⟨x,s,t,k - ∑ i, s i,fun i j e => (ok i j e).1,fun i =>
      ⟨Nat.sub_add_cancel (deg i).1, Nat.add_sub_of_le (deg i).2⟩, Nat.add_sub_of_le lim, ?_⟩
    rw [← eq]
    exact Nat.add_sub_of_le lim
  · rintro ⟨x,s,t,idle,ok,deg,lim,_⟩
    refine ⟨x,fun i j e => ⟨ok i j e,later i j (ok i j e)⟩,fun i => ?_,?_⟩
    · have := deg i
      omega
    · apply le_trans _ (Nat.le.intro lim)
      exact sum_le_sum fun i _ => by have := deg i; omega

/-- (7.69) Each day has one unit of incoming flow. Intermediate doctor-period
vertices limit the flow to one day per doctor in each period. -/
theorem doctors {P : Type} [Fintype P] [DecidableEq P] (period : J → P)
    (avail : I → J → Prop) (limit : ℕ) :
    let per := fun (x : I → J → Bool) i p => ∑ j, if period j = p then (x i j).toNat else 0
    (∃ x : I → J → Bool, (∀ i j, x i j → avail i j) ∧ (∀ j, cols x j = 1) ∧
      (∀ i, rows x i ≤ limit) ∧ (∀ i p, per x i p ≤ 1)) ↔
    ∃ (x : I → J → Bool) (s : I → ℕ) (g : I → P → ℕ),
      (∀ i j, x i j → avail i j) ∧ (∀ j, cols x j = 1) ∧
      (∀ i, s i ≤ limit ∧ s i = ∑ p, g i p) ∧
      (∀ i p, g i p ≤ 1 ∧ g i p = per x i p) ∧ (∑ i, s i) = Fintype.card J := by
  intro per
  have eq (x : I → J → Bool) (i : I) : (∑ p, per x i p) = rows x i := by
    unfold per rows
    rw [sum_comm]
    simp
  constructor
  · rintro ⟨x,ok,days,cap,hol⟩
    refine ⟨x,rows x,per x,ok,days,fun i => ⟨cap i,(eq x i).symm⟩,
      fun i p => ⟨hol i p,rfl⟩,?_⟩
    rw [totals]
    simp [days]
  · rintro ⟨x,s,g,ok,days,cap,hol,_⟩
    refine ⟨x,ok,days,fun i => ?_,fun i p => by rw [← (hol i p).2]; exact (hol i p).1⟩
    rw [← eq]
    have h := (cap i).1
    rw [(cap i).2] at h
    simpa only [fun p => (hol i p).2] using h

/-- (7.55) The two terminal arcs charge the unchosen labels. Pairwise
boundary costs count one crossing arc per separated pair. -/
theorem segmentation [DecidableEq I] (a b : I → ℤ) (boundary : Finset I → ℤ) (A : Finset I) :
    let cut := fun S : Finset I => (∑ i, if i ∈ S then b i else a i) + boundary S
    let score := fun S : Finset I => (∑ i, if i ∈ S then a i else b i) - boundary S
    (∀ S, cut A ≤ cut S) → ∀ S, score S ≤ score A := by
  intro cut score best S
  have eq (U : Finset I) : cut U + score U = ∑ i, (a i + b i) := by
    unfold cut score
    rw [add_add_sub_cancel, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  have := best S
  linarith [eq A, eq S]

namespace Project
variable (p : I → ℤ) (requires : I → I → Bool)
def budget := ∑ i, max (p i) 0
def profit (A : Finset I) := ∑ i ∈ A, p i
def Closed (A : Finset I) := ∀ i ∈ A, ∀ j, requires i j → j ∈ A

/-- The extra charge caps the penalty at C+1 once a precedence edge crosses.
This preserves both the threshold test and the minimizing cuts. -/
noncomputable def cut (A : Finset I) : ℤ := by
  classical
  exact (∑ i, if i ∈ A then max (-p i) 0 else max (p i) 0) +
    if Closed requires A then 0 else budget p + 1

/-- (7.56) -/
theorem identity {A : Finset I} (h : Closed requires A) :
    cut p requires A = budget p - profit p A := by
  classical
  simp only [cut, if_pos h, add_zero, budget, profit]
  conv_rhs => rhs; rw [← show univ.filter (fun i => i ∈ A) = A by ext; simp, sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

/-- (7.57) -/
theorem closed {A : Finset I} (h : cut p requires A ≤ budget p) :
    Closed requires A := by
  classical
  by_contra hn
  simp only [cut, if_neg hn] at h
  have le : 0 ≤ ∑ i, if i ∈ A then max (-p i) 0 else max (p i) 0 :=
    sum_nonneg fun i _ => by split <;> omega
  omega

/-- (7.58) -/
theorem optimal {A : Finset I} (h : ∀ S, cut p requires A ≤ cut p requires S) :
    Closed requires A ∧ ∀ S, Closed requires S → profit p S ≤ profit p A := by
  have e := h ∅
  rw [identity _ _ (A := ∅) (by simp [Closed])] at e
  simp [profit] at e
  have ok := closed p requires e
  refine ⟨ok,fun S hs => ?_⟩
  have le := h S
  rw [identity _ _ ok, identity _ _ hs] at le
  omega
end Project


namespace Baseball
open Kleinberg.Flow Kleinberg.Circulation
variable [DecidableEq I] [DecidableEq J] (a b : J → I) (room : I → ℤ)
-- One index per remaining game. The two endpoints are a j and b j.
-- room i = maximum possible wins of z minus wins already secured by i.

def games : Network (J ⊕ I ⊕ Bool) (J ⊕ J ⊕ I) where
  src := Sum.elim Sum.inl (Sum.elim Sum.inl fun i => Sum.inr (.inl i))
  dst := Sum.elim (fun j => Sum.inr (.inl (a j))) (Sum.elim
    (fun j => Sum.inr (.inl (b j))) fun _ => Sum.inr (.inr true))
  s := .inr (.inr false)
  t := .inr (.inr true)
  ne := by simp

def quota : J ⊕ J ⊕ I → ℤ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) room)
def owed : J ⊕ I ⊕ Bool → ℤ :=
  Sum.elim (fun _ => -1) (Sum.elim (fun _ => 0) fun t => if t then Fintype.card J else 0)

def wins (a : J → I) (x : J → ℤ) (i : I) := ∑ j, if a j = i then x j else 0

def Alive :=
  ∃ x y : J → ℤ, (∀ j, 0 ≤ x j ∧ 0 ≤ y j ∧ x j + y j = 1) ∧
    ∀ i, wins a x i + wins b y i ≤ room i

omit [DecidableEq I] [DecidableEq J] in
theorem balance : ∑ v : J ⊕ I ⊕ Bool, owed v = 0 := by
  simp [owed, Fintype.sum_sum_type]

theorem allocation :
    Alive a b room ↔ ∃ g, Valid (games a b) (quota room) owed g := by
  have helper (f : J ⊕ J ⊕ I → ℤ) (i : I) :
      net (games a b) f (.inr (.inl i)) =
      - wins a (fun j => f (.inl j)) i - wins b (fun j => f (.inr (.inl j))) i +
      f (.inr (.inr i)) := by
    simp [net, games, Fintype.sum_sum_type, wins, sum_neg_distrib, sub_eq_add_neg, add_assoc]
  have game (f : J ⊕ J ⊕ I → ℤ) (j : J) :
      net (games a b) f (.inl j) = f (.inl j) + f (.inr (.inl j)) := by
    simp [net, games, Fintype.sum_sum_type]
  constructor
  · rintro ⟨x,y,h,lim⟩
    let z := fun i => wins a x i + wins b y i
    let f := Sum.elim x (Sum.elim y z)
    refine ⟨f,?_,?_⟩
    · rintro (j|j|i)
      · change 0 ≤ x j ∧ x j ≤ 1
        have := h j
        omega
      · change 0 ≤ y j ∧ y j ≤ 1
        have := h j
        omega
      · exact ⟨add_nonneg (sum_nonneg fun j _ => by split; exact (h j).1; exact le_rfl)
          (sum_nonneg fun j _ => by split; exact (h j).2.1; exact le_rfl), lim i⟩
    · have total : ∑ i, z i = Fintype.card J := by
        have count (u : J → I) (r : J → ℤ) : ∑ i, wins u r i = ∑ j, r j := by
          unfold wins
          rw [sum_comm]
          simp
        unfold z
        rw [sum_add_distrib, count, count, ← sum_add_distrib]
        simp [fun j => (h j).2.2]
      rintro (j|i|t)
      · rw [game]
        simpa [f,owed] using (h j).2.2
      · rw [helper]
        simp [f, z, owed]
      · cases t <;> simp [net, games, f, owed, Fintype.sum_sum_type, total]
  · rintro ⟨f,h,e⟩
    refine ⟨fun j => f (.inl j), fun j => f (.inr (.inl j)), fun j =>
      ⟨(h _).1,(h _).1,?_⟩, fun i => ?_⟩
    · rw [← game, e]
      simp [owed]
    · have eq := e (.inr (.inl i))
      rw [helper] at eq
      simp only [owed, Sum.elim_inr, Sum.elim_inl, neg_zero] at eq
      have le : f (.inr (.inr i)) ≤ room i := (h _).2
      linarith

/-- (7.60) All remaining games must be routed, one unit per game. -/
theorem eliminated (f) (hf : Maximum (aux (games a b)) (cap (quota room) owed) f) :
    ¬Alive a b room ↔ value (aux (games a b)) f < (Fintype.card J : ℤ) := by
  have eq : ∑ v : J ⊕ I ⊕ Bool, supply owed v = (Fintype.card J : ℤ) := by
    simp [supply, owed, Fintype.sum_sum_type]
  have le := aux_bound (games a b) (quota room) owed f hf.1
  rw [allocation, max_iff _ _ _ _ hf balance, eq]
  omega

/-- (7.59) If the target cannot tie for first, a subset of teams has
more mutual games than its combined remaining allowance for wins. -/
theorem certificate (nn : ∀ i, 0 ≤ room i) (h : ¬Alive a b room) :
    ∃ S : Finset I, (∑ i ∈ S, room i) <
      ∑ j, (if a j ∈ S ∧ b j ∈ S then (1:ℤ) else 0) := by
  have pos : ∀ e : J ⊕ J ⊕ I, 0 ≤ quota room e := by
    rintro (j|j|i)
    · exact zero_le_one
    · exact zero_le_one
    · exact nn i
  rw [allocation, cuts_iff _ _ _ pos balance] at h
  push_neg at h
  obtain ⟨B, lt⟩ := h
  let S := univ.filter (fun i : I => Sum.inr (Sum.inl i) ∉ B)
  refine ⟨S, ?_⟩
  have sink : Sum.inr (Sum.inr true) ∈ B := by
    by_contra ht
    have le : ∑ v ∈ B, owed v ≤ 0 := by
      apply sum_nonpos
      rintro (j|i|t) hv
      · simp [owed]
      · simp [owed]
      · cases t
        · simp [owed]
        · exact False.elim (ht hv)
    have ge : 0 ≤ enters (games a b) (quota room) B :=
      sum_nonneg fun e _ => by split; exact pos _; exact le_rfl
    omega
  have count : (Fintype.card J : ℤ) = ∑ _ : J, (1:ℤ) := by simp
  rw [← show univ.filter (fun v => v ∈ B) = B by ext; simp, sum_filter] at lt
  simp only [enters, games, quota, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at lt
  simp [S, sum_filter, owed, sink] at lt ⊢
  have bridge :
      (∑ j : J, if Sum.inl j ∈ B then (-1:ℤ) else 0) + (Fintype.card J : ℤ) ≤
      (∑ j, if Sum.inl j ∉ B ∧ Sum.inr (Sum.inl (a j)) ∈ B then (1:ℤ) else 0) +
      (∑ j, if Sum.inl j ∉ B ∧ Sum.inr (Sum.inl (b j)) ∈ B then (1:ℤ) else 0) +
      (∑ j, if Sum.inr (Sum.inl (a j)) ∉ B ∧ Sum.inr (Sum.inl (b j)) ∉ B then (1:ℤ) else 0) := by
    rw [count, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    split_ifs <;> grind
  simp at bridge
  omega

end Baseball
end Kleinberg.FlowModels
