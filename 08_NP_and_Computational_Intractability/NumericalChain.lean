import ThreeMatching
import Numerical

/-!
# Chapter 8. Composition of (8.20), (8.23), and (8.24)

This file relates permutation certificates to the digit-column exact-cover
encoding. Composing the verified transformations yields an equivalence
between the input formula and the constructed single-machine instance.
-/
namespace Kleinberg.Numerical
open Finset
variable {I T : Type}

def Cover (S : Finset T) (x : T → I) := ∀ i, ∃! j, j ∈ S ∧ x j = i

theorem cover_image (f : I → T) (x : T → I) (h : Function.Bijective (x ∘ f))
    [Fintype I] [DecidableEq T] : Cover (univ.image f) x := by
  intro i
  obtain ⟨j,eq⟩ := h.2 i
  refine ⟨f j,⟨mem_image_of_mem _ (mem_univ _),eq⟩,?_⟩
  rintro t ⟨m,e⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp m
  exact congrArg f (h.1 (e.trans eq.symm))

theorem cover_digit [DecidableEq I] (S : Finset T) (x : T → I) (i : I) :
    (∑ t ∈ S, if x t = i then (1:ℕ) else 0) = 1 ↔ ∃! j, j ∈ S ∧ x j = i := by
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one, card_eq_one]
  constructor
  · rintro ⟨j,h⟩
    refine ⟨j,mem_filter.mp (h.symm ▸ mem_singleton_self j),?_⟩
    intro k hk
    have : k ∈ S.filter (fun t => x t = i) := mem_filter.mpr hk
    rwa [h,mem_singleton] at this
  · rintro ⟨j,h,unique⟩
    refine ⟨j,?_⟩
    ext k
    simp only [mem_filter,mem_singleton]
    exact ⟨unique k, fun e => e.symm ▸ h⟩

private theorem agrees {a b : ℕ} (h : a = b) : a = 1 ↔ b = 1 := by rw [h]

theorem blocks {n} (x y z : T → Fin n) (S : Finset T) :
    Perfect (fun t => ⟨x t,y t,z t⟩) S ↔ Cover S x ∧ Cover S y ∧ Cover S z := by
  let f : T → Triple n := fun t => ⟨x t,y t,z t⟩
  have a (i : Fin n) : (∑ j ∈ S, bit (f j) i.val) = 1 ↔ ∃! j, j ∈ S ∧ x j = i := by
    rw [← cover_digit]
    apply agrees
    apply sum_congr rfl
    intro j _
    simp only [bit,f,Fin.ext_iff]
    split_ifs <;> omega
  have b (i : Fin n) : (∑ j ∈ S, bit (f j) (n+i.val)) = 1 ↔ ∃! j, j ∈ S ∧ y j = i := by
    rw [← cover_digit]
    apply agrees
    apply sum_congr rfl
    intro j _
    simp only [bit,f,Fin.ext_iff]
    split_ifs <;> omega
  have c (i : Fin n) : (∑ j ∈ S, bit (f j) (2*n+i.val)) = 1 ↔ ∃! j, j ∈ S ∧ z j = i := by
    rw [← cover_digit]
    apply agrees
    apply sum_congr rfl
    intro j _
    simp only [bit,f,Fin.ext_iff]
    split_ifs <;> omega
  constructor
  · intro h
    exact ⟨fun i => (a i).mp (h _ (by omega)),fun i => (b i).mp (h _ (by omega)),
      fun i => (c i).mp (h _ (by omega))⟩
  · rintro ⟨hx,hy,hz⟩ i hi
    by_cases first : i < n
    · exact (a ⟨i,first⟩).mpr (hx _)
    by_cases second : i < 2*n
    · have h := (b ⟨i-n,by omega⟩).mpr (hy _)
      simpa only [show n+(i-n) = i by omega] using h
    · have h := (c ⟨i-2*n,by omega⟩).mpr (hz _)
      simpa only [show 2*n+(i-2*n) = i by omega] using h

theorem cover_equiv {U : Type} (e : I ≃ U) (x : T → I) (S : Finset T) :
    Cover S (e ∘ x) ↔ Cover S x := by
  constructor
  · intro h i
    simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using h (e i)
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using h j

abbrev Allowed (R : I → I → I → Prop) := {u : I × I × I // R u.1 u.2.1 u.2.2}

variable [Fintype I] (R : I → I → I → Prop)

noncomputable def encodeTriple (p : Allowed R) : Triple (Fintype.card I) :=
  ⟨Fintype.equivFin I p.val.1,Fintype.equivFin I p.val.2.1,Fintype.equivFin I p.val.2.2⟩

theorem certificate_iff :
    Kleinberg.ThreeMatching.Perfect R ↔ ∃ S, Perfect (encodeTriple R) S := by
  classical
  let x := fun p : Allowed R => p.val.1
  let y := fun p : Allowed R => p.val.2.1
  let z := fun p : Allowed R => p.val.2.2
  have eq (S) : Perfect (encodeTriple R) S ↔ Cover S x ∧ Cover S y ∧ Cover S z := by
    let e := Fintype.equivFin I
    have h := blocks (e ∘ x) (e ∘ y) (e ∘ z) S
    rw [cover_equiv,cover_equiv,cover_equiv] at h
    exact h
  constructor
  · rintro ⟨u,v,hu,hv,valid⟩
    let f : I → Allowed R := fun i => ⟨(i,u i,v i),valid i⟩
    exact ⟨univ.image f,(eq _).mpr ⟨cover_image f x Function.bijective_id,
      cover_image f y hu,cover_image f z hv⟩⟩
  · rintro ⟨S,h⟩
    obtain ⟨hx,hy,hz⟩ := (eq S).mp h
    choose f hf using fun i => (hx i).exists
    have full (u : Allowed R) (hu : u ∈ S) : f (x u) = u :=
      (hx (x u)).unique (hf _) ⟨hu,rfl⟩
    have bij (w : Allowed R → I) (hw : Cover S w) : Function.Bijective (w ∘ f) := by
      apply Finite.surjective_iff_bijective.mp
      intro i
      obtain ⟨u,⟨hu,e⟩,_⟩ := hw i
      exact ⟨x u,by rw [Function.comp_apply,full _ hu,e]⟩
    refine ⟨y ∘ f,z ∘ f,bij y hy,bij z hz,fun i => ?_⟩
    have hR : R (x (f i)) (y (f i)) (z (f i)) := (f i).property
    rw [(hf i).2] at hR
    exact hR


open scoped Classical

/-- Each allowed triple gives one ordinary job. The target is the forced
start of the special job. As in (8.24), reject if the target exceeds the
sum of all ordinary durations. -/
noncomputable def radix := max 2 (Fintype.card (Allowed R) + 1)

noncomputable def duration (p : Allowed R) :=
  pack (radix R) (3 * Fintype.card I) (bit (encodeTriple R p))

noncomputable def target :=
  pack (radix R) (3 * Fintype.card I) (fun _ => 1)

def ScheduleYes :=
  target R ≤ (∑ p, duration R p) ∧
  Schedulable (duration R) (target R) ((∑ p, duration R p) + 1)

theorem matching_to_schedule :
    Kleinberg.ThreeMatching.Perfect R ↔ ScheduleYes R := by
  apply (certificate_iff R).trans
  apply (matching_iff (encodeTriple R)).trans
  exact schedule_iff (duration R) (target R)

open Kleinberg.ThreeMatching in
theorem formula_to_schedule {n k : ℕ} (φ : Formula n k) :
    Satisfiable φ ↔ ScheduleYes (triples φ) :=
  (reduction φ).trans (matching_to_schedule (triples φ))

/-- A dense table has at most n³ allowed triples. Each produced numeral
fits in 3n(m+1) binary digits, where m is the number of allowed triples.
This is a coarse polynomial size bound for the reduction. -/
theorem size_bounds :
    let m := Fintype.card (Allowed R)
    let n := Fintype.card I
    m ≤ n^3 ∧ target R < 2 ^ ((m+1) * (3*n)) ∧
      ∀ p, duration R p < 2 ^ ((m+1) * (3*n)) := by
  intro m n
  have count : m ≤ Fintype.card (I × I × I) :=
    Fintype.card_le_of_injective (fun j : Allowed R => j.val) Subtype.val_injective
  have r : 2 ≤ radix R := le_max_left _ _
  have bound : radix R ≤ 2^(m+1) := by
    have h : m+1 < 2^(m+1) := Nat.lt_two_pow_self
    have pos : 0 < 2^m := by positivity
    change max 2 (m+1) ≤ _
    omega
  have upper := Nat.pow_le_pow_left bound (3*n)
  rw [← pow_mul] at upper
  refine ⟨?_,lt_of_lt_of_le (pack_bound _ _ (fun _ => 1) (fun i _ => by change 1 < radix R; omega)) upper,
    fun p => lt_of_lt_of_le (pack_bound _ _ (bit (encodeTriple R p)) ?_) upper⟩
  · simpa only [n,Fintype.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using count
  · intro i _
    unfold bit
    split <;> omega

end Kleinberg.Numerical
