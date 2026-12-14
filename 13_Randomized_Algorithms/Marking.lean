import Mathlib.Tactic

/-! Chapter 13, §13.8. Marking, offline lower bounds and harmonic charging.
The cost analysis uses padded phases. The randomized statements take the
equal marginal probabilities of the remaining stale items as hypotheses. -/

namespace Kleinberg.Randomized.Marking
open Finset
variable {α : Type} [DecidableEq α]

/-- (13.34) Recency lists are newest first. Even a never-accessed cache
item is less recent than every item requested in the current phase. -/
theorem lru {C : Finset α} {x : α} (now old : List α)
    (least : ∀ y ∈ C, (now ++ old).idxOf y ≤ (now ++ old).idxOf x)
    (available : ∃ y ∈ C, y ∉ now) : x ∉ now := by
  obtain ⟨y,hy,h⟩ := available
  intro hx
  have b := least y hy
  rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem h] at b
  have := List.idxOf_lt_length_iff.mpr hx
  omega

/-- A phase records the current cache, the set of requests so far and the
miss count. On each miss only an unmarked item may be evicted. -/
inductive Phase (initial : Finset α) : Finset α → Finset α → ℕ → Prop where
  | start : Phase initial initial ∅ 0
  | hit {C M n x} : Phase initial C M n → x ∈ C → Phase initial C (insert x M) n
  | miss {C M n x y} : Phase initial C M n → x ∉ C → y ∈ C → y ∉ M →
      Phase initial (insert x (C.erase y)) (insert x M) (n+1)

variable {I C M : Finset α} {n k : ℕ}

theorem Phase.invariant (p : Phase I C M n) :
    M ⊆ C ∧ C.card = I.card ∧ n ≤ M.card := by
  induction p with
  | start => simp
  | @hit C M n x _ h ih =>
    exact ⟨insert_subset h ih.1, ih.2.1, ih.2.2.trans (card_le_card (subset_insert _ _))⟩
  | @miss C M n x y _ hx hy safe ih =>
    have sub : M ⊆ C.erase y := by
      intro z hz
      exact mem_erase.mpr ⟨fun e => safe (e ▸ hz), ih.1 hz⟩
    refine ⟨insert_subset_insert x sub, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [hx]),card_erase_add_one hy,ih.2.1]
    rw [card_insert_of_notMem (fun h => hx (ih.1 h))]
    exact Nat.add_le_add_right ih.2.2 1

/-- (13.35) Reset is forced by a miss with no available victim. -/
theorem phase_boundary (p : Phase I C M n) (full : C ⊆ M) {x : α} (next : x ∉ C) :
    M.card = I.card ∧ (insert x M).card = I.card + 1 := by
  have h := p.invariant
  rw [Subset.antisymm h.1 full,card_insert_of_notMem next,h.2.1]
  exact ⟨rfl,rfl⟩

/-- (13.36) Partial final phases are allowed in this upper bound. -/
theorem per_phase (p : Phase I C M n) : n ≤ I.card := by
  obtain ⟨h,s,b⟩ := p.invariant
  exact b.trans ((card_le_card h).trans_eq s)

/-- A window certificate records the initial cache and distinct items
loaded in that window. It permits speculative loads and repeated evictions. -/
def Window (k : ℕ) (D : Finset α) (misses : ℕ) :=
  ∃ A L : Finset α, A.card ≤ k ∧ L.card ≤ misses ∧ D ⊆ A ∪ L

theorem distinct_bound {D : Finset α} (w : Window k D n) : D.card ≤ k + n := by
  obtain ⟨A,L,a,l,h⟩ := w
  exact (card_le_card h).trans ((card_union_le A L).trans (Nat.add_le_add a l))

/-- Starting just after a phase's first access, the initial cache already
contains that first item. The rest of the phase and the next first access
therefore give a window covering at least k+1 items. -/
theorem boundary_miss {D : Finset α} {x : α} (full : D.card = k) (hx : x ∉ D)
    (w : Window k (insert x D) n) : 1 ≤ n := by
  have h := distinct_bound w
  rw [card_insert_of_notMem hx,full] at h
  omega

/-- (13.37–38) Disjoint windows charge the offline schedule only once. -/
theorem competitive (r k offline : ℕ) (mark block : ℕ → ℕ)
    (phase : ∀ i < r, mark i ≤ k)
    (boundary : ∀ i < r-1, 1 ≤ block i)
    (partition : ∑ i ∈ range (r-1), block i ≤ offline) :
    r - 1 ≤ offline ∧ ∑ i ∈ range r, mark i ≤ k * offline + k := by
  have off : r - 1 ≤ offline := by
    have := sum_le_sum (s := range (r-1)) (fun i hi => boundary i (mem_range.mp hi))
    simpa using this.trans partition
  refine ⟨off, ?_⟩
  have h := sum_le_sum (s := range r) (fun i hi => phase i (mem_range.mp hi))
  simp only [sum_const,card_range,smul_eq_mul] at h
  have := Nat.mul_le_mul_right k (show r ≤ offline + 1 by omega)
  nlinarith

/-- (13.39) Phase 0 requests the initial cache for free. Each ordinary
phase is charged at most twice by consecutive two-phase windows. -/
theorem fresh_bound (r k : ℕ) (D : ℕ → Finset α) (f : ℕ → ℕ)
    (free : f 0 = 0) (full : ∀ i < r, (D i).card = k)
    (pair : ∀ i < r, Window k (D (i+1) ∪ D i) (f i + f (i+1))) :
    ∑ i ∈ range r, (D (i+1) \ D i).card ≤ 2 * ∑ i ∈ range r, f (i+1) := by
  have step (i) (hi : i ∈ range r) : (D (i+1) \ D i).card ≤ f i + f (i+1) := by
    have b := distinct_bound (pair i (mem_range.mp hi))
    rw [← card_sdiff_add_card,full i (mem_range.mp hi)] at b
    omega
  have b := sum_le_sum step
  rw [sum_add_distrib] at b
  have shift := sum_range_succ' f r
  rw [sum_range_succ,free] at shift
  omega

def harmonic (k : ℕ) : ℚ := ∑ i ∈ range k, 1 / ((i : ℚ) + 1)

/-- If each of m remaining stale items has the same marginal and exactly
c are absent, the requested stale item has miss probability c/m. -/
theorem stale_probability {m : ℕ} (hm : 0 < m) (q : Fin m → ℚ) (c : ℕ)
    (sym : ∀ i j, q i = q j) (mass : ∑ i, q i = c) (x : Fin m) :
    q x = c / (m : ℚ) := by
  apply (eq_div_iff (by positivity : (m : ℚ) ≠ 0)).mpr
  rw [← mass,sum_congr rfl (fun i _ => sym i x)]
  simp [mul_comm]

/-- (13.40) Charge c guaranteed fresh misses. Index stale requests by
the number i+1 of remaining stale items, counting down from k to c+1.
At most c stale items have been displaced at each such request. -/
theorem expected_phase (c k : ℕ) (le : c ≤ k) (q : ℕ → ℚ)
    (marginal : ∀ i ∈ Ico c k, q i ≤ c / ((i : ℚ)+1)) :
    (c : ℚ) + ∑ i ∈ Ico c k, q i ≤ harmonic k * c := by
  have h := sum_le_sum marginal
  have b : ∑ i ∈ Ico c k, (c : ℚ) / ((i : ℚ)+1) =
      c * (harmonic k - harmonic c) := by
    unfold harmonic
    rw [← sum_Ico_eq_sub _ le, mul_sum]
    simp [div_eq_mul_inv]
  rw [b] at h
  by_cases z : c = 0
  · subst c
    simpa using h
  have hc : 1 ≤ harmonic c := by
    have s : range 1 ⊆ range c := range_mono (by omega)
    have b' := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => 1 / ((i : ℚ)+1)) s
      (fun i _ _ => by positivity)
    simpa [harmonic] using b'
  nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℚ) c)]

/-- (13.41) Combine the offline two-window lower bound and per-phase
marginals by linearity of expectation. No independence across phases is needed. -/
theorem expected_competitive (r k offline : ℕ) (c : ℕ → ℕ) (cost : ℕ → ℚ)
    (lower : ∑ i ∈ range r, c i ≤ 2 * offline)
    (upper : ∀ i < r, cost i ≤ harmonic k * c i) :
    ∑ i ∈ range r, cost i ≤ 2 * harmonic k * offline := by
  have b := sum_le_sum (s := range r) (fun i hi => upper i (mem_range.mp hi))
  rw [← mul_sum,← Nat.cast_sum] at b
  have h : (↑(∑ i ∈ range r, c i) : ℚ) ≤ 2 * offline := by exact_mod_cast lower
  have nn : 0 ≤ harmonic k := by unfold harmonic; positivity
  linarith [mul_le_mul_of_nonneg_left h nn]

end Kleinberg.Randomized.Marking
