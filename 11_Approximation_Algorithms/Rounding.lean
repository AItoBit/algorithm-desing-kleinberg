import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Chapter 11, §11.7. Generalized load balancing

We give a linear algebra proof of the rounding bound. A nonzero perturbation
with zero row and column sums lets us delete a positive entry. At minimum
support the independent perturbations of split jobs give Hall's condition.
This avoids assuming that an LP algorithm has returned a forest.
-/
namespace Kleinberg.Rounding
open Finset
variable {J M : Type} [Fintype J] [Fintype M] [DecidableEq M] [DecidableEq J]
variable (t : J → ℚ) (ok : J → M → Prop)

def LP (L : ℚ) (x : J → M → ℚ) :=
  (∀ j i, 0 ≤ x j i) ∧ (∀ j i, 0 < x j i → ok j i) ∧
  (∀ j, ∑ i, x j i = t j) ∧ (∀ i, ∑ j, x j i ≤ L)

def matrix (f : J → M) (j : J) (i : M) := if f j = i then t j else 0
def Assignment (T : ℚ) (f : J → M) :=
  (∀ j, ok j (f j)) ∧ ∀ i, ∑ j, matrix t f j i ≤ T

omit [DecidableEq J] in
/-- (11.26) Encoding an integral assignment. -/
theorem encode (pos : ∀ j, 0 < t j) (T : ℚ) (f : J → M) :
    Assignment t ok T f ↔ LP t ok T (matrix t f) := by
  constructor
  · rintro ⟨allowed,cap⟩
    refine ⟨fun j i => ?_,fun j i h => ?_,fun j => ?_,cap⟩
    · unfold matrix; split; exact (pos j).le; exact le_rfl
    · by_cases eq : f j = i
      · exact eq ▸ allowed j
      · simp [matrix,eq] at h
    · simp [matrix]
  · rintro ⟨_,allowed,_,cap⟩
    exact ⟨fun j => allowed j _ (by simpa [matrix] using pos j), cap⟩

omit [DecidableEq J] in
/-- (11.27), (11.28) -/
theorem lower (pos : ∀ j, 0 < t j) {T L : ℚ} {f : J → M}
    (h : Assignment t ok T f) (best : ∀ B x, LP t ok B x → L ≤ B) :
    L ≤ T ∧ ∀ j, t j ≤ T := by
  have lp := (encode t ok pos T f).mp h
  refine ⟨best T _ lp, fun j => ?_⟩
  have le := single_le_sum (f := fun k => matrix t f k (f j))
    (fun k _ => lp.1 k (f j)) (mem_univ j)
  exact le_trans (by simpa [matrix] using le) (h.2 (f j))

omit [DecidableEq J] [DecidableEq M] in
/-- (11.31) The job-to-machine matrix determines the final flows to the sink. -/
theorem network (L : ℚ) (x : J → M → ℚ) :
    LP t ok L x ↔ ∃! y : M → ℚ,
      (∀ j i, 0 ≤ x j i) ∧ (∀ j i, 0 < x j i → ok j i) ∧
      (∀ j, ∑ i, x j i = t j) ∧ (∀ i, (∑ j, x j i) = y i ∧ y i ≤ L) := by
  constructor
  · rintro ⟨nn,allowed,row,col⟩
    exact ⟨_, ⟨nn,allowed,row,fun i => ⟨rfl,col i⟩⟩,
      fun y h => funext fun i => (h.2.2.2 i).1.symm⟩
  · rintro ⟨y,⟨nn,allowed,row,col⟩,_⟩
    exact ⟨nn,allowed,row,fun i => (col i).1.trans_le (col i).2⟩

def support (x : J → M → ℚ) := univ.filter (fun p : J × M => 0 < x p.1 p.2)

variable {t ok} {L : ℚ} {x : J → M → ℚ}

omit [DecidableEq J] [DecidableEq M] in
/-- (11.32) Includes alternating cycle updates, with the largest step that
keeps all entries nonnegative. Every machine load is unchanged. -/
theorem shrink (lp : LP t ok L x) (d : J → M → ℚ)
    (row : ∀ j, ∑ i, d j i = 0) (col : ∀ i, ∑ j, d j i = 0)
    (inside : ∀ j i, d j i ≠ 0 → 0 < x j i) (neg : ∃ j i, d j i < 0) :
    ∃ y, LP t ok L y ∧ support y ⊂ support x := by
  classical
  let D := univ.filter (fun p : J × M => d p.1 p.2 < 0)
  have nonempty : D.Nonempty := by
    obtain ⟨j,i,h⟩ := neg
    exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨e,he,best⟩ := exists_min_image D (fun p => x p.1 p.2 / -d p.1 p.2) nonempty
  have hn := (mem_filter.mp he).2
  have hp := inside e.1 e.2 hn.ne
  let a := x e.1 e.2 / -d e.1 e.2
  have pos : 0 < a := div_pos hp (neg_pos.mpr hn)
  let y := fun j i => x j i + a * d j i
  have sub (j i) (h : 0 < y j i) : 0 < x j i := by
    by_cases z : d j i = 0
    · simpa [y,z] using h
    · exact inside j i z
  refine ⟨y,⟨fun j i => ?_,fun j i h => lp.2.1 j i (sub j i h),fun j => ?_,fun i => ?_⟩,?_⟩
  · unfold y
    rcases lt_or_ge (d j i) 0 with n | p
    · have le : a ≤ x j i / -d j i := best (j,i) (mem_filter.mpr ⟨mem_univ _, n⟩)
      have := (le_div_iff₀ (neg_pos.mpr n)).mp le
      linarith
    · exact add_nonneg (lp.1 j i) (mul_nonneg pos.le p)
  · simp [y, sum_add_distrib, ← mul_sum, row, lp.2.2.1]
  · simpa [y, sum_add_distrib, ← mul_sum, col] using lp.2.2.2 i
  · have s : support y ⊆ support x := fun p h =>
      mem_filter.mpr ⟨mem_univ _, sub _ _ (mem_filter.mp h).2⟩
    apply (ssubset_iff_of_subset s).mpr
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,hp⟩,fun h => ?_⟩
    have le : 0 < x e.1 e.2 + a * d e.1 e.2 := (mem_filter.mp h).2
    have eq : a * -d e.1 e.2 = x e.1 e.2 := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hn))
    linarith

def Split (x : J → M → ℚ) (j : J) :=
  ∃ a b, 0 < x j a ∧ 0 < x j b ∧ a ≠ b

/-- At minimum support, different split jobs can be sent to distinct
machines that already process a positive part of them. -/
theorem match_split (lp : LP t ok L x)
    (minimal : ∀ y, LP t ok L y → (support x).card ≤ (support y).card) :
    ∃ f : {j // Split x j} → M, Function.Injective f ∧ ∀ j, 0 < x j.val (f j) := by
  classical
  let B := {j // Split x j}
  let N := fun j : B => univ.filter (fun i => 0 < x j.val i)
  suffices hall : ∀ S : Finset B, S.card ≤ (S.biUnion N).card by
    obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact ⟨f,inj,fun j => (mem_filter.mp (hf j)).2⟩
  intro S
  choose a b ha hb ne using (fun j : B => j.property)
  let U := S.biUnion N
  let pair := fun (j : B) (i : M) =>
    (if a j = i then (1:ℚ) else 0) - (if b j = i then (1:ℚ) else 0)
  let D := fun (z : S → ℚ) (j : J) (i : M) =>
    ∑ k : S, if k.val.val = j then z k * pair k.val i else 0
  let F : (S → ℚ) →ₗ[ℚ] (U → ℚ) := {
    toFun := fun z i => ∑ j, D z j i.val
    map_add' := by
      intro z w
      ext i
      simp [D, add_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      split <;> simp
    map_smul' := by
      intro r z
      ext i
      simp [D, mul_assoc, mul_sum, mul_ite] }
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    ext k
    by_contra hn
    have unique (j : S) (i : M) : D z j.val.val i = z j * pair j.val i := by
      unfold D
      rw [sum_eq_single_of_mem j (mem_univ _), if_pos rfl]
      intro l _ neq
      exact if_neg fun e => neq (Subtype.ext (Subtype.ext e))
    have row (j : J) : ∑ i, D z j i = 0 := by
      unfold D
      rw [sum_comm]
      apply sum_eq_zero
      intro l _
      by_cases eq : l.val.val = j
      · simp [eq, pair, ← mul_sum, sum_sub_distrib]
      · simp [eq]
    have inside (j i) (h : D z j i ≠ 0) : 0 < x j i := by
      by_contra contra
      apply h
      apply sum_eq_zero
      intro l _
      split
      · rename_i eq
        subst j
        have na : a l.val ≠ i := fun e => contra (e ▸ ha l.val)
        have nb : b l.val ≠ i := fun e => contra (e ▸ hb l.val)
        simp [pair,na,nb]
      · rfl
    have col (i : M) : ∑ j, D z j i = 0 := by
      by_cases hi : i ∈ U
      · exact congrFun hz ⟨i,hi⟩
      apply sum_eq_zero
      intro j _
      apply sum_eq_zero
      intro l _
      have na : a l.val ≠ i := by
        rintro rfl
        exact hi (mem_biUnion.mpr ⟨l.val,l.property,mem_filter.mpr ⟨mem_univ _,ha _⟩⟩)
      have nb : b l.val ≠ i := by
        rintro rfl
        exact hi (mem_biUnion.mpr ⟨l.val,l.property,mem_filter.mpr ⟨mem_univ _,hb _⟩⟩)
      simp [pair,na,nb]
    have neg : ∃ j i, D z j i < 0 := by
      change z k ≠ 0 at hn
      rcases lt_or_gt_of_ne hn with n | p
      · exact ⟨k.val.val,a k.val,by simpa [unique,pair,(ne k.val).symm] using n⟩
      · exact ⟨k.val.val,b k.val,by simpa [unique,pair,ne k.val] using p⟩
    obtain ⟨y,ly,sub⟩ := shrink lp (D z) row col inside neg
    exact (not_lt_of_ge (minimal y ly)) (card_lt_card sub)
  have bound := LinearMap.finrank_le_finrank_of_injective (f := F) inj
  simpa only [Module.finrank_pi, Fintype.card_coe] using bound


/-- (11.29) Given a distinct machine per split job, integral rounding adds
at most a single job's worth of load to each machine. -/
theorem round (lp : LP t ok L x) (pos : ∀ j, 0 < t j)
    {T : ℚ} (nonneg : 0 ≤ T) (small : ∀ j, t j ≤ T)
    (matchable : ∃ f : {j // Split x j} → M, Function.Injective f ∧
        ∀ j, 0 < x j.val (f j)) :
    ∃ f, Assignment t ok (L + T) f := by
  classical
  obtain ⟨pick,inj,edge⟩ := matchable
  have avail (j : J) : ∃ i, 0 < x j i := by
    by_contra! h
    exact (pos j).not_ge ((lp.2.2.1 j).symm.trans_le (sum_nonpos fun i _ => h i))
  choose one good using avail
  let f := fun j => if h : Split x j then pick ⟨j,h⟩ else one j
  have used (j) : 0 < x j (f j) := by
    unfold f
    split
    · rename_i hj
      exact edge ⟨j,hj⟩
    · exact good _
  refine ⟨f,fun j => lp.2.1 j _ (used j),fun i => ?_⟩
  let S := univ.filter (fun j => Split x j ∧ f j = i)
  have size : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨sj,ej⟩ := (mem_filter.mp hj).2
    obtain ⟨sk,ek⟩ := (mem_filter.mp hk).2
    simp only [f, dif_pos sj, dif_pos sk] at ej ek
    exact congrArg Subtype.val (inj (ej.trans ek.symm))
  have charge : (∑ j, if j ∈ S then T else 0) ≤ T := by
    simpa using mul_le_mul_of_nonneg_right
      (show (S.card : ℚ) ≤ 1 by exact_mod_cast size) nonneg
  apply le_trans _ (add_le_add (lp.2.2.2 i) charge)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases eq : f j = i
  · rw [matrix, if_pos eq]
    by_cases h : Split x j
    · rw [if_pos (show j ∈ S from mem_filter.mpr ⟨mem_univ _,h,eq⟩)]
      exact le_add_of_nonneg_of_le (lp.1 j i) (small j)
    · have only : ∀ k ∈ univ, k ≠ i → x j k = 0 := by
        intro k _ ne
        apply le_antisymm _ (lp.1 j k)
        by_contra! p
        exact h ⟨k,i,p,eq ▸ used j,ne⟩
      rw [← lp.2.2.1 j, sum_eq_single_of_mem i (mem_univ _) only]
      exact le_add_of_nonneg_right (by split; exact nonneg; exact le_rfl)
  · rw [matrix, if_neg eq]
    exact add_nonneg (lp.1 _ _) (by split; exact nonneg; exact le_rfl)

/-- (11.30), (11.33) Starting with an optimal fractional solution, the
integral load bound holds against every integral competitor. -/
theorem approximation (lp : LP t ok L x) (pos : ∀ j, 0 < t j)
    (best : ∀ B y, LP t ok B y → L ≤ B) {T : ℚ} (nonneg : 0 ≤ T)
    {q : J → M} (other : Assignment t ok T q) :
    ∃ f, Assignment t ok (2*T) f := by
  classical
  obtain ⟨le,small⟩ := lower t ok pos other best
  have ex : ∃ n, ∃ y, LP t ok L y ∧ (support y).card = n := ⟨_,x,lp,rfl⟩
  obtain ⟨y,ly,eq⟩ := Nat.find_spec ex
  have minimal : ∀ z, LP t ok L z → (support y).card ≤ (support z).card := by
    intro z lz
    rw [eq]
    exact Nat.find_min' ex ⟨z,lz,rfl⟩
  obtain ⟨f,okf,cap⟩ := round ly pos nonneg small (match_split ly minimal)
  exact ⟨f,okf,fun i => (cap i).trans (by linarith)⟩

end Kleinberg.Rounding
