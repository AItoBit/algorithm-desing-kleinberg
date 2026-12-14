import Flow

/-! # Chapter 7, §7.7. Integral circulations and the auxiliary max-flow network -/
namespace Kleinberg.Circulation
open Finset Kleinberg.Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Network V E) (c : E → ℤ) (d : V → ℤ)

/-- The original terminals play no role in a circulation. A positive d means
net demand. The sign of Flow.net is outflow minus inflow. -/
def Valid (f : E → ℤ) :=
  (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ ∀ v, net G f v = -d v

/-- (7.49) Demand must balance supply. -/
theorem balanced {f : E → ℤ} (h : Valid G c d f) : ∑ v, d v = 0 := by
  have eq := net_sum (G := G) (f := f) (A := univ)
  simp [h.2, crossing, sum_neg_distrib] at eq
  exact eq

def enters (B : Finset V) :=
  ∑ e, if G.src e ∉ B ∧ G.dst e ∈ B then c e else 0

omit [Fintype V] in
/-- Necessity in (7.51). -/
theorem cut_bound {f : E → ℤ} (h : Valid G c d f) (B : Finset V) :
    ∑ v ∈ B, d v ≤ enters G c B := by
  have eq := net_sum (G := G) (f := f) (A := B)
  simp only [h.2, sum_neg_distrib] at eq
  rw [← neg_neg (∑ v ∈ B, d v), eq, ← sum_neg_distrib]
  apply sum_le_sum
  intro e _
  have := h.1 e
  unfold crossing
  split_ifs <;> grind

omit [Fintype V] in
/-- (7.52) Subtract the lower bounds and adjust demands by their net outflow. -/
theorem lower_bounds (lo : E → ℤ) :
    (∃ f, (∀ e, lo e ≤ f e ∧ f e ≤ c e) ∧ ∀ v, net G f v = -d v) ↔
    ∃ g, Valid G (fun e => c e - lo e) (fun v => d v + net G lo v) g := by
  have sub (f : E → ℤ) (v : V) :
      net G (fun e => f e - lo e) v = net G f v - net G lo v := by
    unfold net
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  constructor
  · rintro ⟨f, bound, bal⟩
    refine ⟨fun e => f e - lo e, fun e => ?_, fun v => ?_⟩
    · have := bound e
      simp only at *
      omega
    · rw [sub, bal]; simp only; omega
  · rintro ⟨g, bound, bal⟩
    refine ⟨fun e => g e + lo e, fun e => ?_, fun v => ?_⟩
    · have := bound e
      simp only at *
      omega
    · have eq := sub (fun e => g e + lo e) v
      simp only [add_sub_cancel_right] at eq
      rw [bal] at eq
      simp only at eq
      linarith

def aux : Network (V ⊕ Bool) (E ⊕ V ⊕ V) where
  src := Sum.elim (fun e => Sum.inl (G.src e))
    (Sum.elim (fun _ => Sum.inr false) Sum.inl)
  dst := Sum.elim (fun e => Sum.inl (G.dst e))
    (Sum.elim Sum.inl (fun _ => Sum.inr true))
  s := Sum.inr false
  t := Sum.inr true
  ne := by simp

def supply (v : V) := max (-d v) 0
def demand (v : V) := max (d v) 0
def cap : (E ⊕ V ⊕ V) → ℤ := Sum.elim c (Sum.elim (supply d) (demand d))

variable (f : (E ⊕ V ⊕ V) → ℤ)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem difference (v : V) : demand d v - supply d v = d v := by
  unfold demand supply
  omega

theorem aux_net (v : V) :
    net (aux G) f (.inl v) = net G (fun e => f (.inl e)) v -
      f (.inr (.inl v)) + f (.inr (.inr v)) := by
  simp [net, Fintype.sum_sum_type, aux, sub_eq_add_neg, add_assoc]

theorem aux_value : value (aux G) f = ∑ v, f (.inr (.inl v)) := by
  simp [value, net, Fintype.sum_sum_type, aux]

theorem aux_bound (hf : Feasible (aux G) (cap c d) f) :
    value (aux G) f ≤ ∑ v, supply d v := by
  rw [aux_value]
  exact sum_le_sum fun v _ => (hf.bounds (.inr (.inl v))).2

theorem lift_flow {g : E → ℤ} (hg : Valid G c d g) :
    ∃ x, Feasible (aux G) (cap c d) x ∧ value (aux G) x = ∑ v, supply d v := by
  let x := Sum.elim g (Sum.elim (supply d) (demand d))
  refine ⟨x, ⟨?_, ?_⟩, aux_value G x⟩
  · rintro (e | v | v)
    · exact hg.1 e
    · exact ⟨le_max_right _ _, le_rfl⟩
    · exact ⟨le_max_right _ _, le_rfl⟩
  · rintro (v | b) hs ht
    · rw [aux_net]
      change net G g v - supply d v + demand d v = 0
      rw [hg.2]
      have := difference d v
      omega
    · cases b <;> simp [aux] at *

theorem project_flow (hf : Feasible (aux G) (cap c d) f)
    (bal : ∑ v, d v = 0) (full : value (aux G) f = ∑ v, supply d v) :
    Valid G c d (fun e => f (.inl e)) := by
  rw [aux_value] at full
  have sat := (sum_eq_sum_iff_of_le (s := univ) (f := fun v => f (.inr (.inl v)))
    (g := supply d) (fun v _ => (hf.bounds (.inr (.inl v))).2)).mp full
  have le (v : V) : -net G (fun e => f (.inl e)) v ≤ d v := by
    have eq := hf.conserve (.inl v) (by simp [aux]) (by simp [aux])
    rw [aux_net, sat v (mem_univ _)] at eq
    have b : f (.inr (.inr v)) ≤ demand d v := (hf.bounds (.inr (.inr v))).2
    have := difference d v
    linarith
  have eq := net_sum (G := G) (f := fun e => f (.inl e)) (A := univ)
  simp [crossing] at eq
  have same := (sum_eq_sum_iff_of_le (s := univ) (fun v _ => le v)).mp
    (by rw [sum_neg_distrib, eq, bal, neg_zero])
  refine ⟨fun e => hf.bounds (.inl e), fun v => ?_⟩
  have := same v (mem_univ _)
  omega

/-- (7.50) Saturation by a maximum integral flow is equivalent to feasibility. -/
theorem max_iff (hf : Maximum (aux G) (cap c d) f) (bal : ∑ v, d v = 0) :
    (∃ g, Valid G c d g) ↔ value (aux G) f = ∑ v, supply d v := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨x,hx,eq⟩ := lift_flow G c d hg
    exact le_antisymm (aux_bound G c d f hf.1) (eq ▸ hf.2 x hx)
  · intro h
    exact ⟨_, project_flow G c d f hf.1 bal h⟩


/-- (7.51) All original cuts suffice. An auxiliary cut with sink side B
has capacity D + c(Bᶜ,B) - demand(B). -/
theorem cuts_iff [DecidableEq E] (nn : ∀ e, 0 ≤ c e) (bal : ∑ v, d v = 0) :
    (∃ g, Valid G c d g) ↔ ∀ B, ∑ v ∈ B, d v ≤ enters G c B := by
  refine ⟨fun ⟨_,hg⟩ => cut_bound G c d hg, ?_⟩
  intro cuts
  have pos : ∀ e, 0 ≤ cap c d e := by
    rintro (e | v | v)
    · exact nn e
    · exact le_max_right _ _
    · exact le_max_right _ _
  obtain ⟨x,A,hx,ha,eq⟩ := integral_duality (aux G) (cap c d) pos
  apply (max_iff G c d x hx bal).mpr
  apply le_antisymm (aux_bound G c d x hx.1)
  rw [eq]
  let B := univ.filter (fun v : V => Sum.inl v ∉ A)
  have cut := cuts B
  have hs : Sum.inr false ∈ A := ha.1.1
  have ht : Sum.inr true ∉ A := ha.1.2
  have capEq : capacity (aux G) (cap c d) A =
      enters G c B + (∑ v, if Sum.inl v ∉ A then supply d v else 0) +
      (∑ v, if Sum.inl v ∈ A then demand d v else 0) := by
    simp [capacity, aux, cap, enters, B, Fintype.sum_sum_type, hs, ht, add_assoc]
  have quota : (∑ v, supply d v) = (∑ v ∈ B, d v) +
      (∑ v, if Sum.inl v ∉ A then supply d v else 0) +
      (∑ v, if Sum.inl v ∈ A then demand d v else 0) := by
    unfold B
    rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    have total : (∑ v, demand d v) = ∑ v, supply d v := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      simp_rw [difference, bal]
    rw [← total]
    apply sum_congr rfl
    intro v _
    have := difference d v
    split_ifs <;> omega
  rw [capEq, quota]
  exact add_le_add_right (add_le_add_right cut _) _

end Kleinberg.Circulation
