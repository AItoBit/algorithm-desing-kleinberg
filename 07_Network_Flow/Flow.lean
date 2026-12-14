import Mathlib.Tactic

namespace Kleinberg.Flow

open Finset

structure Network (V E : Type) where
  src : E → V
  dst : E → V
  s : V
  t : V
  ne : s ≠ t

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def net (G : Network V E) (f : E → ℤ) (v : V) :=
  ∑ e, ((if G.src e = v then f e else 0) - (if G.dst e = v then f e else 0))

def value (G : Network V E) (f : E → ℤ) := net G f G.s

structure Feasible (G : Network V E) (c f : E → ℤ) : Prop where
  bounds : ∀ e, 0 ≤ f e ∧ f e ≤ c e
  conserve : ∀ v, v ≠ G.s → v ≠ G.t → net G f v = 0

def Cut (G : Network V E) (A : Finset V) := G.s ∈ A ∧ G.t ∉ A

def capacity (G : Network V E) (c : E → ℤ) (A : Finset V) :=
  ∑ e, if G.src e ∈ A ∧ G.dst e ∉ A then c e else 0

/-! ### Cut identities for integral capacities, §§7.1–7.2 -/

variable {G : Network V E} {c f g : E → ℤ} {A : Finset V}

def crossing (G : Network V E) (f : E → ℤ) (A : Finset V) (e : E) :=
  (if G.src e ∈ A then f e else 0) - (if G.dst e ∈ A then f e else 0)

omit [Fintype V] [DecidableEq E] in
theorem net_sum : ∑ v ∈ A, net G f v = ∑ e, crossing G f A e := by
  unfold net
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  simp [crossing, eq_comm]

omit [Fintype V] [DecidableEq E] in
/-- (7.6) Summing conservation cancels the internal edges. -/
theorem cut_identity (hf : Feasible G c f) (ha : Cut G A) :
    value G f = ∑ e, crossing G f A e := by
  rw [← net_sum, sum_eq_single_of_mem G.s ha.1]
  · rfl
  · intro v hv hne
    exact hf.conserve v hne (fun h => ha.2 (h ▸ hv))

omit [DecidableEq E] in
/-- (7.7) The complementary side sees the opposite balance. -/
theorem cut_complement (hf : Feasible G c f) (ha : Cut G A) :
    value G f = -(∑ e, crossing G f Aᶜ e) := by
  rw [cut_identity hf ha, ← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  simp only [crossing, mem_compl]
  split_ifs <;> omega

omit [Fintype V] [DecidableEq E] in
/-- (7.8) Every feasible flow is bounded by every cut. -/
theorem weak_duality (hf : Feasible G c f) (ha : Cut G A) : value G f ≤ capacity G c A := by
  rw [cut_identity hf ha]
  apply sum_le_sum
  intro e _
  have := hf.bounds e
  unfold crossing
  split_ifs <;> grind

/-- Single-edge flow change. -/
def adjust (f : E → ℤ) (e : E) (d : ℤ) (x : E) :=
  f x + if x = e then d else 0

def pulse (d : ℤ) (u v : V) := if u = v then d else 0

omit [Fintype V] in
theorem net_adjust (G : Network V E) (f : E → ℤ) (e : E) (d : ℤ) (v : V) :
    net G (adjust f e d) v = net G f v + (pulse d (G.src e) v - pulse d (G.dst e) v) := by
  have aux : (∑ x : E, if x = e then pulse d (G.src e) v - pulse d (G.dst e) v else 0) =
      pulse d (G.src e) v - pulse d (G.dst e) v := by simp
  unfold net
  rw [← aux, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = e
  · subst x
    simp [adjust, pulse]
    split_ifs <;> omega
  · simp [adjust, hx]

/-- A simple residual path from s. The state records its visited vertices
and its resulting flow after sending a common amount d along the path.
Any positive integral d up to the bottleneck is allowed. -/
inductive Aug (G : Network V E) (c f : E → ℤ) (d : ℤ) :
    V → Finset V → (E → ℤ) → Prop
  | start : Aug G c f d G.s {G.s} f
  | forward {e S g} : Aug G c f d (G.src e) S g → G.dst e ∉ S →
      f e + d ≤ c e → Aug G c f d (G.dst e) (insert (G.dst e) S) (adjust g e d)
  | backward {e S g} : Aug G c f d (G.dst e) S g → G.src e ∉ S →
      d ≤ f e → Aug G c f d (G.src e) (insert (G.src e) S) (adjust g e (-d))

variable {d : ℤ} {v : V} {S : Finset V}

omit [Fintype V] [Fintype E] in
theorem Aug.last_mem (p : Aug G c f d v S g) : v ∈ S := by
  cases p <;> simp

omit [Fintype V] [Fintype E] in
theorem Aug.untouched (p : Aug G c f d v S g) (e : E)
    (fresh : G.src e ∉ S ∨ G.dst e ∉ S) : g e = f e := by
  induction p with
  | start => rfl
  | @forward a S g h _ _ ih =>
    have ne : e ≠ a := by
      rintro rfl
      exact fresh.elim (fun h' => h' (mem_insert_of_mem h.last_mem)) (fun h' => h' (mem_insert_self ..))
    simp [adjust, ne, ih (by simp at fresh; tauto)]
  | @backward a S g h _ _ ih =>
    have ne : e ≠ a := by
      rintro rfl
      exact fresh.elim (fun h' => h' (mem_insert_self ..)) (fun h' => h' (mem_insert_of_mem h.last_mem))
    simp [adjust, ne, ih (by simp at fresh; tauto)]

omit [Fintype V] in
theorem Aug.bounds (p : Aug G c f d v S g) (hf : Feasible G c f) (pos : 0 < d) :
    ∀ x, 0 ≤ g x ∧ g x ≤ c x := by
  induction p with
  | start => exact hf.bounds
  | @forward e S g p fresh cap ih =>
    intro x
    by_cases h : x = e
    · subst x
      simp only [adjust, if_true, p.untouched e (.inr fresh)]
      have := hf.bounds e
      omega
    · simpa [adjust, h] using ih x
  | @backward e S g p fresh cap ih =>
    intro x
    by_cases h : x = e
    · subst x
      simp only [adjust, if_true, p.untouched e (.inl fresh)]
      have := hf.bounds e
      omega
    · simpa [adjust, h] using ih x

omit [Fintype V] in
theorem Aug.balance (p : Aug G c f d v S g) (x : V) :
    net G g x = net G f x + pulse d G.s x - pulse d v x := by
  induction p with
  | start => omega
  | forward _ _ _ ih => rw [net_adjust, ih]; omega
  | backward _ _ _ ih =>
    rw [net_adjust, ih]
    unfold pulse
    split_ifs <;> omega

omit [Fintype V] in
/-- (7.1)–(7.3) Integrality is enforced by the edge and increment types. -/
theorem augment (p : Aug G c f d G.t S g) (hf : Feasible G c f) (pos : 0 < d) :
    Feasible G c g ∧ value G g = value G f + d := by
  refine ⟨⟨p.bounds hf pos, ?_⟩, ?_⟩
  · intro v hs ht
    simp [p.balance, hf.conserve v hs ht, pulse, Ne.symm hs, Ne.symm ht]
  · simpa [value, pulse, G.ne.symm] using p.balance G.s

def Search (G : Network V E) (c f : E → ℤ) (v : V) : Prop :=
  ∃ S g, Aug G c f 1 v S g

omit [Fintype V] [Fintype E] in
theorem Aug.visited (p : Aug G c f 1 v S g) : ∀ u ∈ S, Search G c f u := by
  induction p with
  | start =>
    intro u hu
    rw [mem_singleton.mp hu]
    exact ⟨_, _, .start⟩
  | forward p fresh cap ih =>
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨_, _, .forward p fresh cap⟩
    · exact ih _ hu
  | backward p fresh cap ih =>
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨_, _, .backward p fresh cap⟩
    · exact ih _ hu

open Classical in
noncomputable def sourceSide (G : Network V E) (c f : E → ℤ) :=
  univ.filter (Search G c f)

omit [Fintype E] in
theorem mem_sourceSide : v ∈ sourceSide G c f ↔ Search G c f v := by
  simp [sourceSide]

/-- (7.9) The residual reachable set certifies exact equality. -/
theorem residual_cut (hf : Feasible G c f) (stop : ¬Search G c f G.t) :
    Cut G (sourceSide G c f) ∧ value G f = capacity G c (sourceSide G c f) := by
  have ha : Cut G (sourceSide G c f) :=
    ⟨mem_sourceSide.mpr ⟨_, _, .start⟩, fun h => stop (mem_sourceSide.mp h)⟩
  refine ⟨ha, ?_⟩
  rw [cut_identity hf ha]
  unfold capacity
  apply sum_congr rfl
  intro e _
  have hb := hf.bounds e
  unfold crossing
  by_cases hs : G.src e ∈ sourceSide G c f <;> by_cases ht : G.dst e ∈ sourceSide G c f
  · simp [hs, ht]
  · simp [hs, ht]
    rw [mem_sourceSide] at hs ht
    obtain ⟨S, g, p⟩ := hs
    by_contra miss
    exact ht ⟨_, _, .forward p (fun h => ht (p.visited _ h)) (by omega)⟩
  · simp [hs, ht]
    rw [mem_sourceSide] at hs ht
    obtain ⟨S, g, p⟩ := ht
    by_contra miss
    exact hs ⟨_, _, .backward p (fun h => hs (p.visited _ h)) (by omega)⟩
  · simp [hs, ht]

def Maximum (G : Network V E) (c f : E → ℤ) : Prop :=
  Feasible G c f ∧ ∀ g, Feasible G c g → value G g ≤ value G f

def Minimum (G : Network V E) (c : E → ℤ) (A : Finset V) : Prop :=
  Cut G A ∧ ∀ B, Cut G B → capacity G c A ≤ capacity G c B

omit [Fintype V] [DecidableEq E] in
theorem zero_feasible (G : Network V E) (c : E → ℤ) (nn : ∀ e, 0 ≤ c e) :
    Feasible G c 0 :=
  ⟨fun e => ⟨le_rfl, nn e⟩, by intros; simp [net]⟩

omit [Fintype V] [DecidableEq E] in
theorem source_bound (hf : Feasible G c f) : value G f ≤ capacity G c {G.s} :=
  weak_duality hf ⟨mem_singleton_self _, by simpa using G.ne.symm⟩

/-- Each iteration may use any simple augmenting path and any positive
integral increment supported by it, including the full bottleneck. -/
inductive Steps (G : Network V E) (c : E → ℤ) (f : E → ℤ) : ℕ → (E → ℤ) → Prop
  | start : Steps G c f 0 f
  | step {n g h d S} : Steps G c f n g → Aug G c g d G.t S h → 0 < d → Steps G c f (n+1) h

omit [Fintype V] in
theorem steps_progress {n : ℕ} (hf : Feasible G c f) (p : Steps G c f n g) :
    Feasible G c g ∧ value G f + n ≤ value G g := by
  induction p with
  | start => exact ⟨hf, by simp⟩
  | step _ path pos ih =>
    obtain ⟨hg, eq⟩ := augment path ih.1 pos
    exact ⟨hg, by have := ih.2; omega⟩

omit [Fintype V] in
/-- (7.4) A run from zero takes at most the source-cut capacity C steps. -/
theorem step_bound {n : ℕ} (nn : ∀ e, 0 ≤ c e) (p : Steps G c 0 n g) :
    (n : ℤ) ≤ capacity G c {G.s} := by
  obtain ⟨hg, le⟩ := steps_progress (zero_feasible G c nn) p
  have zero : value G 0 = 0 := by simp [value, net]
  have := source_bound hg
  omega

/-- (7.5) One scan budget per iteration plus a last unsuccessful search.
A budget charges one visit per vertex and at most two arcs per edge. -/
theorem scan_budget {n : ℕ} (nn : ∀ e, 0 ≤ c e) (p : Steps G c 0 n g)
    (incident : Fintype.card V ≤ 2 * Fintype.card E) :
    (n+1) * (Fintype.card V + 2 * Fintype.card E) ≤
      ((capacity G c {G.s}).toNat + 1) * (4 * Fintype.card E) := by
  have := step_bound nn p
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Fintype V] in
private theorem finish {f : E → ℤ} (hf : Feasible G c f) :
    ∃ n g, Steps G c f n g ∧ ¬Search G c g G.t := by
  by_cases path : Search G c f G.t
  · obtain ⟨S, h, p⟩ := path
    obtain ⟨hh, gain⟩ := augment p hf (by decide)
    have bound := source_bound hh
    obtain ⟨n, g, steps, stop⟩ := finish (f := h) hh
    refine ⟨n + 1, g, ?_, stop⟩
    clear stop
    induction steps with
    | start => exact .step .start p (by decide)
    | step _ q pos ih => exact .step ih q pos
  · exact ⟨0, f, .start, path⟩
termination_by (capacity G c {G.s} - value G f).toNat
decreasing_by omega

/-- (7.10) Any terminal flow is maximum, with a matching minimum cut. -/
theorem terminal_optimal (hf : Feasible G c f) (stop : ¬Search G c f G.t) :
    Maximum G c f ∧ Minimum G c (sourceSide G c f) := by
  obtain ⟨ha, eq⟩ := residual_cut hf stop
  exact ⟨⟨hf, fun _ hg => (weak_duality hg ha).trans eq.ge⟩,
    ⟨ha, fun _ hb => eq.ge.trans (weak_duality hf hb)⟩⟩

/-- (7.11) A maximum flow determines the cut via residual reachability. -/
theorem maximum_cut (best : Maximum G c f) :
    Minimum G c (sourceSide G c f) ∧ value G f = capacity G c (sourceSide G c f) := by
  have stop : ¬Search G c f G.t := by
    rintro ⟨S, g, path⟩
    obtain ⟨hg, gain⟩ := augment path best.1 (by decide)
    have := best.2 g hg
    omega
  exact ⟨(terminal_optimal best.1 stop).2, (residual_cut best.1 stop).2⟩

/-- (7.12) For every finite graph with nonnegative integral capacities. -/
theorem max_flow_min_cut (G : Network V E) (c : E → ℤ) (nn : ∀ e, 0 ≤ c e) :
    ∃ f A, Feasible G c f ∧ Cut G A ∧ value G f = capacity G c A := by
  have zero := zero_feasible G c nn
  obtain ⟨n, f, steps, stop⟩ := finish zero
  have hf := (steps_progress zero steps).1
  exact ⟨f, _, hf, residual_cut hf stop⟩

/-- (7.13)–(7.14) The extrema are attained and equal. -/
theorem integral_duality (G : Network V E) (c : E → ℤ) (nn : ∀ e, 0 ≤ c e) :
    ∃ f A, Maximum G c f ∧ Minimum G c A ∧ value G f = capacity G c A := by
  obtain ⟨f, A, hf, ha, eq⟩ := max_flow_min_cut G c nn
  exact ⟨f, A, ⟨hf, fun _ hg => (weak_duality hg ha).trans eq.ge⟩,
    ⟨ha, fun _ hb => eq.ge.trans (weak_duality hf hb)⟩, eq⟩

/-- (7.68) Increasing one edge capacity by one. -/
theorem one_more (best : Maximum G c f) (e : E) (new : Maximum G (adjust c e 1) g) :
    value G g = value G f ∨ value G g = value G f + 1 := by
  have feas : Feasible G (adjust c e 1) f := by
    refine ⟨fun x => ⟨(best.1.bounds x).1, ?_⟩, best.1.conserve⟩
    have := best.1.bounds x
    unfold adjust
    split <;> omega
  obtain ⟨ha, eq⟩ := maximum_cut best
  let A := sourceSide G c f
  have cap : capacity G (adjust c e 1) A ≤ capacity G c A + 1 := by
    have key : ∑ x : E, (if x = e then (1 : ℤ) else 0) = 1 := by simp
    unfold capacity
    conv_rhs => rhs; rw [← key]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    unfold adjust
    split_ifs <;> omega
  have upper := (weak_duality new.1 ha.1).trans cap
  have lower := new.2 _ feas
  unfold A at upper
  omega

end Kleinberg.Flow

