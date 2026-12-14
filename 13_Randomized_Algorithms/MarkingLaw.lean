import Marking

/-! Chapter 13, §13.8. The uniform eviction law underlying (13.40).
Within a phase only first occurrences can affect the set of unmarked cache
residents. On a hit the requested item becomes marked. On a miss a uniform
resident is evicted and the new item is marked immediately. In either case
the unmarked set loses one element. All probabilities use exact rationals. -/

namespace Kleinberg.Randomized.Marking
open Finset
variable {α : Type} [DecidableEq α]

/-- Expected terminal payoff under uniform random eviction, evaluated
on the phase's list of first occurrences. -/
def expect (f : Finset α → ℚ) (U : Finset α) : List α → ℚ
  | [] => f U
  | x::xs => if x ∈ U then expect f (U.erase x) xs
    else (∑ y ∈ U, expect f (U.erase y) xs) / U.card

def missProb (U : Finset α) (xs : List α) (x : α) : ℚ :=
  expect (fun T => if x ∉ T then 1 else 0) U xs

theorem expect_map (e : α ≃ α) (f : Finset α → ℚ) (U : Finset α) (xs : List α) :
    expect f (U.map e.toEmbedding) (xs.map e) =
      expect (fun T => f (T.map e.toEmbedding)) U xs := by
  induction xs generalizing U with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,expect,mem_map_equiv,
      card_map,sum_map,← Equiv.coe_toEmbedding,← map_erase]
    simp only [Equiv.coe_toEmbedding,ih,Equiv.symm_apply_apply]

/-- Exchangeability of all stale items not yet requested, proved by
permuting two names throughout the random process. -/
theorem symmetry {U : Finset α} {xs : List α} {x y : α}
    (hx : x ∈ U \ xs.toFinset) (hy : y ∈ U \ xs.toFinset) :
    missProb U xs x = missProb U xs y := by
  let e := Equiv.swap x y
  have fixU : U.map e.toEmbedding = U := by
    apply map_eq_of_subset
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    change Equiv.swap x y w ∈ U
    by_cases h : w = x
    · rw [h,Equiv.swap_apply_left]
      exact (mem_sdiff.mp hy).1
    by_cases h' : w = y
    · rw [h',Equiv.swap_apply_right]
      exact (mem_sdiff.mp hx).1
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact hw
  have fixXs : xs.map e = xs := by
    have h : xs.map e = xs.map id := by
      apply List.map_congr_left
      intro z hz
      have hh := List.mem_toFinset.mpr hz
      exact Equiv.swap_apply_of_ne_of_ne
        (fun a => (mem_sdiff.mp hx).2 (a ▸ hh))
        (fun a => (mem_sdiff.mp hy).2 (a ▸ hh))
    simpa using h
  have t := expect_map e (fun T => if x ∉ T then 1 else 0) U xs
  rw [fixU,fixXs] at t
  simpa only [missProb,mem_map_equiv,e,Equiv.symm_swap,Equiv.swap_apply_left] using t

theorem expect_sum (U : Finset α) (xs : List α) (S : Finset α) (f : α → Finset α → ℚ) :
    ∑ i ∈ S, expect (f i) U xs = expect (fun T => ∑ i ∈ S, f i T) U xs := by
  induction xs generalizing U with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ U
    · simp only [expect,if_pos h,ih]
    simp only [expect,if_neg h]
    rw [← sum_div,sum_comm]
    simp only [ih]

/-- All terminal outcomes have lost exactly one unmarked item per
new mark, and none of the requests are still unmarked. -/
theorem expect_constant (U : Finset α) (xs : List α) (f : Finset α → ℚ) (c : ℚ)
    (room : xs.length ≤ U.card)
    (constant : ∀ T ⊆ U, (∀ x ∈ xs, x ∉ T) → T.card + xs.length = U.card → f T = c) :
    expect f U xs = c := by
  induction xs generalizing U with
  | nil => exact constant U (Subset.refl _) (by simp) (by simp)
  | cons x xs ih =>
    simp only [List.length_cons] at room
    have next (y : α) (hy : y ∈ U) (out : x ∉ U.erase y) :
        expect f (U.erase y) xs = c := by
      have size := card_erase_add_one hy
      apply ih _ (by omega)
      intro T sub no card
      apply constant T (sub.trans (erase_subset _ _))
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact fun a => out (sub a)
        exact no w hw
      simp only [List.length_cons]
      omega
    rw [expect]
    split
    · exact next _ (by assumption) (notMem_erase _ _)
    rename_i miss
    have h := sum_congr (s₁ := U) (s₂ := U) rfl
      (fun y hy => next y hy (fun a => miss (mem_of_mem_erase a)))
    rw [h,sum_const,nsmul_eq_mul]
    have pos : 0 < U.card := by omega
    field_simp

theorem stale_mass (U : Finset α) (xs : List α) (unique : xs.Nodup)
    (room : xs.length ≤ U.card) :
    ∑ x ∈ U \ xs.toFinset, missProb U xs x = (xs.toFinset \ U).card := by
  unfold missProb
  rw [expect_sum U xs _ (fun x T => if x ∉ T then 1 else 0)]
  apply expect_constant _ _ _ _ room
  intro T sub no card
  rw [sum_boole]
  have te : T ⊆ U \ xs.toFinset :=
    fun x hx => mem_sdiff.mpr ⟨sub hx, fun a => no x (List.mem_toFinset.mp a) hx⟩
  have h : {x ∈ U \ xs.toFinset | x ∉ T} = (U \ xs.toFinset) \ T := by
    ext x; simp
  rw [h,card_sdiff_of_subset te]
  congr 1
  have a := card_sdiff_add_card_inter U xs.toFinset
  have b := card_sdiff_add_card_inter xs.toFinset U
  rw [inter_comm, List.toFinset_card_of_nodup unique] at b
  omega

/-- At the next stale first occurrence, its exact miss probability is
the number of fresh requests so far divided by the remaining stale count. -/
theorem exact_marginal (U : Finset α) (xs : List α) (unique : xs.Nodup)
    (room : xs.length ≤ U.card) (x : α) (hx : x ∈ U \ xs.toFinset) :
    missProb U xs x = (xs.toFinset \ U).card / ((U \ xs.toFinset).card : ℚ) := by
  have m := stale_mass U xs unique room
  rw [sum_congr rfl (fun _ hy => symmetry hy hx),sum_const,nsmul_eq_mul,mul_comm] at m
  have pos := card_pos.mpr (show (U \ xs.toFinset).Nonempty from ⟨_,hx⟩)
  exact (eq_div_iff (by positivity)).mpr m

/-- Linearity of expectation. To recurse by the last newly marked item
we store these requests in reverse order here. -/
def reverseCost (U : Finset α) : List α → ℚ
  | [] => 0
  | x :: xs => reverseCost U xs + missProb U xs.reverse x

def phaseCost (U : Finset α) (xs : List α) := reverseCost U xs.reverse

omit [DecidableEq α] in
theorem harmonic_mono {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

omit [DecidableEq α] in
theorem harmonic_step (m : ℕ) :
    harmonic (m+1) = harmonic m + 1 / ((m : ℚ) + 1) := by
  unfold harmonic
  rw [sum_range_succ]

private theorem prefix_cost (U : Finset α) (xs : List α) (unique : xs.Nodup)
    (room : xs.length ≤ U.card) :
    reverseCost U xs ≤ (xs.toFinset \ U).card *
      (1 + harmonic U.card - harmonic (U \ xs.toFinset).card) := by
  induction xs with
  | nil => simp [reverseCost]
  | cons x xs ih =>
    obtain ⟨hx,uniq⟩ := List.nodup_cons.mp unique
    simp only [List.length_cons] at room
    have old := ih uniq (by omega)
    have rr : xs.reverse.length ≤ U.card := by rw [List.length_reverse]; omega
    rw [reverseCost,List.toFinset_cons,sdiff_insert]
    by_cases hit : x ∈ U
    · have h : x ∈ U \ xs.toFinset := by simp [hx,hit]
      have m := exact_marginal U xs.reverse (List.nodup_reverse.mpr uniq) rr x (by simpa using h)
      rw [List.toFinset_reverse] at m
      rw [m,insert_sdiff_of_mem _ hit]
      have hs := card_erase_add_one h
      rw [← hs,harmonic_step] at old
      rw [← hs,Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv] at *
      linarith
    have m : missProb U xs.reverse x = 1 := by
      apply expect_constant _ _ _ _ rr
      intro T sub _ _
      exact if_pos (fun h => hit (sub h))
    rw [m,insert_sdiff_of_notMem _ hit,card_insert_of_notMem (by simp [hx]),
      erase_eq_of_notMem (by simp [hit]),Nat.cast_add,Nat.cast_one]
    have b := harmonic_mono (card_le_card (show U \ xs.toFinset ⊆ U from sdiff_subset))
    linarith

/-- (13.40) Direct phase guarantee under the uniform eviction policy.
There is no symmetry assumption or supplied per-request miss bound. -/
theorem phase_cost_bound (U : Finset α) (xs : List α) (unique : xs.Nodup)
    (room : xs.length ≤ U.card) :
    phaseCost U xs ≤ harmonic U.card * (xs.toFinset \ U).card := by
  have b := prefix_cost U xs.reverse (List.nodup_reverse.mpr unique) (by simpa)
  rw [List.toFinset_reverse] at b
  unfold phaseCost
  by_cases z : (xs.toFinset \ U).card = 0
  · simpa [z] using b
  have a := card_sdiff_add_card_inter U xs.toFinset
  have d := card_sdiff_add_card_inter xs.toFinset U
  rw [inter_comm,List.toFinset_card_of_nodup unique] at d
  have h : 1 ≤ harmonic (U \ xs.toFinset).card := by
    have h' := harmonic_mono (show 1 ≤ (U \ xs.toFinset).card by omega)
    have h1 : harmonic 1 = 1 := by simp [harmonic]
    rwa [h1] at h'
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) (xs.toFinset \ U).card)]

/-- (13.41) Combine the actual uniform law and the two-phase window
certificates. D i is the initial cache of phase i, hence the distinct
requests of the previous phase. The input lists retain first occurrences. -/
theorem uniform_competitive (r k : ℕ) (D : ℕ → Finset α) (requests : ℕ → List α)
    (offline : ℕ → ℕ) (free : offline 0 = 0) (full : ∀ i < r, (D i).card = k)
    (pair : ∀ i < r, Window k (D (i+1) ∪ D i) (offline i + offline (i+1)))
    (uniq : ∀ i < r, (requests i).Nodup) (room : ∀ i < r, (requests i).length ≤ k)
    (phase : ∀ i < r, (requests i).toFinset = D (i+1)) :
    ∑ i ∈ range r, phaseCost (D i) (requests i) ≤
      2 * harmonic k * ((∑ i ∈ range r, offline (i+1) : ℕ) : ℚ) := by
  apply expected_competitive _ _ _ (fun i => (D (i+1) \ D i).card) _
    (fresh_bound r k D offline free full pair)
  intro i hi
  have h := phase_cost_bound (D i) (requests i) (uniq i hi) (by rw [full i hi]; exact room i hi)
  rwa [full i hi,phase i hi] at h

end Kleinberg.Randomized.Marking
