import GraphReductions

/-! # §11.3. Weighted set cover and its specialization to vertex cover

The state is the set of uncovered elements. The share assigned to an
element is fixed when it is first covered. Ties in the ratio test are free.
-/
namespace Kleinberg.Approx.GreedyCover
open Finset
noncomputable section

def H : ℕ → ℝ
  | 0 => 0
  | k+1 => H k + 1 / (k+1 : ℝ)

theorem mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro k
  rw [H]
  exact le_add_of_nonneg_right (by positivity)

/-- Charge q to each of n−m elements at once, with q·n ≤ w. -/
theorem gap {w q : ℝ} (hq : 0 ≤ q) {m n : ℕ} (hm : m ≤ n) (hw : q*n ≤ w) :
    (n-m : ℕ)*q + H m*w ≤ H n*w := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hq' : q*n ≤ w := by push_cast at hw; nlinarith
    have hq'' : q ≤ 1/(n+1 : ℝ)*w := by
      rw [one_div,inv_mul_eq_div]
      apply (le_div_iff₀ (by positivity)).mpr
      simpa using hw
    rw [H,Nat.succ_sub h,Nat.cast_succ]
    linarith [ih hq']

variable {X I : Type} [DecidableEq X] {F : I → Finset X} {w : I → ℝ}
  {U : Finset X} {c : ℝ} {a : X → ℝ}

inductive Run (F : I → Finset X) (w : I → ℝ) : Finset X → ℝ → (X → ℝ) → Prop where
  | stop : Run F w ∅ 0 (fun _ => 0)
  | choose {U c a} (i : I) (q : ℝ)
      (progress : (U ∩ F i).Nonempty)
      (pay : q * (U ∩ F i).card = w i)
      (best : ∀ j, q * (U ∩ F j).card ≤ w j)
      (tail : Run F w (U \ F i) c a) :
      Run F w U (w i + c) (fun x => if x ∈ F i then q else a x)

/-- A finite family covering the universe always admits a complete run. -/
theorem exists_run [Fintype I] (hw : ∀ i, 0 ≤ w i) {U : Finset X}
    (hc : ∀ x ∈ U, ∃ i, x ∈ F i) : ∃ c a, Run F w U c a := by
  classical
  by_cases hu : U = ∅
  · subst U
    exact ⟨_,_,.stop⟩
  let choices := univ.filter (fun i => (U ∩ F i).Nonempty)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hu
  obtain ⟨i,hi⟩ := hc x hx
  have hi' : i ∈ choices := mem_filter.mpr ⟨mem_univ _,x,mem_inter.mpr ⟨hx,hi⟩⟩
  let price (j : I) := w j / (U ∩ F j).card
  obtain ⟨j,hj,hmin⟩ := exists_min_image choices price ⟨_,hi'⟩
  have hj' := (mem_filter.mp hj).2
  have hpos : (0 : ℝ) < (U ∩ F j).card := by exact_mod_cast card_pos.mpr hj'
  obtain ⟨c,a,hr⟩ := exists_run hw (U := U \ F j) (fun u h => hc u (mem_sdiff.mp h).1)
  refine ⟨_,_,.choose j (price j) hj' (div_mul_cancel₀ _ hpos.ne') ?_ hr⟩
  intro t
  by_cases hy : (U ∩ F t).Nonempty
  · have hp : (0 : ℝ) < (U ∩ F t).card := by exact_mod_cast card_pos.mpr hy
    exact (le_div_iff₀ hp).mp (hmin t (mem_filter.mpr ⟨mem_univ _,hy⟩))
  · simp [not_nonempty_iff_eq_empty.mp hy,hw]
termination_by U.card
decreasing_by
  have := card_sdiff_add_card_inter U (F j)
  have := card_pos.mpr hj'
  omega

theorem split_bill (A B : Finset X) (q : ℝ) (a : X → ℝ) :
    (∑ x ∈ A, if x ∈ B then q else a x) =
    (∑ x ∈ A \ B, a x) + (A ∩ B).card * q := by
  rw [← sdiff_union_inter A B, sum_union (disjoint_sdiff_inter A B),sdiff_union_inter]
  congr 1
  · exact sum_congr rfl fun x hx => if_neg (mem_sdiff.mp hx).2
  · calc _ = ∑ _x ∈ A ∩ B, q := sum_congr rfl fun x hx => if_pos (mem_inter.mp hx).2
         _ = _ := by simp

/-- (11.9) The total of the first-cover charges is exactly the cost paid. -/
theorem total (r : Run F w U c a) : ∑ x ∈ U, a x = c := by
  induction r with
  | stop => simp
  | choose i q _ pay _ _ ih => rw [split_bill,ih,mul_comm, pay, add_comm]

theorem nonneg (hw : ∀ i, 0 ≤ w i) (r : Run F w U c a) (x : X) : 0 ≤ a x := by
  induction r with
  | stop => exact le_rfl
  | @choose A _ _ i q prog pay _ _ ih =>
    simp only
    by_cases h : x ∈ F i
    · rw [if_pos h]
      have hpos : (0 : ℝ) < (A ∩ F i).card := by exact_mod_cast card_pos.mpr prog
      exact nonneg_of_mul_nonneg_left (pay.symm ▸ hw i : 0 ≤ q * (A ∩ F i).card) hpos
    · rw [if_neg h]; exact ih

/-- (11.10) The bound is local to each candidate set. -/
theorem local_share (hw : ∀ i, 0 ≤ w i) (r : Run F w U c a) (j : I) :
    ∑ x ∈ U ∩ F j, a x ≤ H (U ∩ F j).card * w j := by
  induction r with
  | stop => simp [H]
  | @choose A c a i q prog pay best _ ih =>
    have hpos : (0 : ℝ) < (A ∩ F i).card := by exact_mod_cast card_pos.mpr prog
    have hn := nonneg_of_mul_nonneg_left (pay.symm ▸ hw i : 0 ≤ q * (A ∩ F i).card) hpos
    have heq : A \ F i ∩ F j = (A ∩ F j) \ F i := by ext; simp; tauto
    rw [heq] at ih
    rw [split_bill]
    have key := gap hn (card_le_card (sdiff_subset (s := A ∩ F j) (t := F i))) (best j)
    have hc : (A ∩ F j).card - ((A ∩ F j) \ F i).card = ((A ∩ F j) ∩ F i).card := by
      have := card_sdiff_add_card_inter (A ∩ F j) (F i)
      omega
    rw [hc] at key
    linarith

/-- (11.11) Compare the greedy cost with the cost of any cover. -/
theorem ratio (hw : ∀ i, 0 ≤ w i) (r : Run F w U c a)
    (T : Finset I) (cover : U ⊆ T.biUnion F) (d : ℕ) (size : ∀ i ∈ T, (F i).card ≤ d) :
    c ≤ H d * ∑ i ∈ T, w i := by
  rw [← total r, mul_sum]
  calc _ ≤ ∑ x ∈ U, ∑ i ∈ T, if x ∈ F i then a x else 0 := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (cover hx)
          have b := single_le_sum (s := T) (f := fun j => if x ∈ F j then a x else 0)
            (fun j _ => by simp only; split <;> simp [nonneg hw r x]) hi
          simpa [hx'] using b
       _ = ∑ i ∈ T, ∑ x ∈ U ∩ F i, a x := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => by rw [←sum_filter,filter_mem_eq_inter]
       _ ≤ _ := by
          exact sum_le_sum fun i hi => (local_share hw r i).trans
            (mul_le_mul_of_nonneg_right (mono ((card_le_card inter_subset_right).trans
              (size i hi))) (hw i))

/-- (11.12) For the incident-edge family the set-size parameter is the degree. -/
theorem vertex_cover {V : Type} [DecidableEq V] (G : Finset (V × V))
    {weight : V → ℝ} (hw : ∀ v, 0 ≤ weight v) {shares : V × V → ℝ}
    (r : Run (Reductions.incident G) weight G c shares)
    (T : Finset V) (cover : Reductions.Cover G T)
    (d : ℕ) (deg : ∀ v, (Reductions.incident G v).card ≤ d) :
    c ≤ H d * ∑ v ∈ T, weight v :=
  ratio hw r T (by rw [(Reductions.covered_iff G T).mp cover]) d (fun v _ => deg v)

end
end Kleinberg.Approx.GreedyCover
