import Mathlib.Tactic

/-! # Chapter 9, solved exercise. Counting self-avoiding lattice walks

Length in the exercise counts points. The internal parameter counts the
remaining steps. The reference set stores ordered suffixes. The executable
counter visits four branches depth first and never constructs that set.
-/
namespace Kleinberg.Planning.GridWalks
open Finset
abbrev Point := ℤ × ℤ
def east (p : Point) : Point := (p.1+1,p.2)
def north (p : Point) : Point := (p.1,p.2+1)
def neighbors (p : Point) : Finset Point := {east p, north p, (p.1-1,p.2), (p.1,p.2-1)}
def Adj (p q : Point) : Prop := q ∈ neighbors p

def extend (p : Point) (seen : Finset Point) : ℕ → Finset (List Point)
  | 0 => {[]}
  | k+1 => (neighbors p \ seen).biUnion fun q =>
      (extend q (insert q seen) k).image (List.cons q)

def count (p : Point) (seen : Finset Point) : ℕ → ℕ
  | 0 => 1
  | k+1 => ∑ q ∈ neighbors p \ seen, count q (insert q seen) k

theorem suffix (p : Point) (seen : Finset Point) (k : ℕ) (xs : List Point) :
    xs ∈ extend p seen k ↔ xs.length = k ∧ (p :: xs).IsChain Adj ∧
      xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction k generalizing p seen xs with
  | zero => cases xs <;> simp [extend]
  | succ k ih =>
    cases xs with
    | nil => simp [extend]
    | cons x xs =>
      simp only [extend,mem_biUnion,mem_sdiff,mem_image,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.isChain_cons_cons,List.nodup_cons,
        List.forall_mem_cons,ih,mem_insert,Adj]
      constructor
      · rintro ⟨q,⟨he,hs⟩,ys,⟨hy,hc,hn,ha⟩,rfl,rfl⟩
        exact ⟨hy,⟨he,hc⟩,⟨fun h => ha q h (.inl rfl),hn⟩,hs,
          fun a h h' => ha a h (.inr h')⟩
      · rintro ⟨hl,⟨he,hc⟩,⟨hn,hd⟩,hs,ha⟩
        exact ⟨x,⟨he,hs⟩,xs,⟨hl,hc,hd,fun a h h' =>
          h'.elim (fun eq => hn (eq ▸ h)) (ha a h)⟩,rfl,rfl⟩

theorem exact_count (p : Point) (seen : Finset Point) (k : ℕ) :
    count p seen k = (extend p seen k).card := by
  induction k generalizing p seen with
  | zero => simp [count,extend]
  | succ k ih =>
    rw [count,extend,card_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [ih, card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
    · intro a _ b _ hab
      apply disjoint_left.mpr
      intro xs hx hy
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,eq⟩ := mem_image.mp hy
      exact hab (List.cons.inj eq).1.symm

theorem lower (p : Point) (seen : Finset Point) (k : ℕ)
    (top : ∀ q ∈ seen, q.1 + q.2 ≤ p.1 + p.2) : 2^k ≤ count p seen k := by
  induction k generalizing p seen with
  | zero => simp [count]
  | succ k ih =>
    let S : Finset Point := {east p,north p}
    have ne : east p ≠ north p := by simp [east,north]
    have height (q : Point) (hq : q ∈ S) : q.1+q.2 = p.1+p.2+1 := by
      simp [S] at hq
      rcases hq with rfl|rfl <;> simp [east,north] <;> ring
    have sub : S ⊆ neighbors p \ seen := by
      intro q hq
      refine mem_sdiff.mpr ⟨?_,fun h => ?_⟩
      · simp [neighbors]
        simp [S] at hq
        tauto
      · linarith [height q hq,top q h]
    rw [count]
    calc 2^(k+1) = ∑ _q ∈ S, 2^k := by simp [S,ne,pow_succ,mul_comm]
         _ ≤ ∑ q ∈ S, count q (insert q seen) k := by
            refine sum_le_sum fun q hq => ih q _ (fun a ha => ?_)
            rcases mem_insert.mp ha with rfl|h
            · exact le_rfl
            · linarith [top a h,height q hq]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem upper (p : Point) (seen : Finset Point) (k : ℕ) : count p seen k ≤ 4^k := by
  induction k generalizing p seen with
  | zero => simp [count]
  | succ k ih =>
    have hn : (neighbors p).card ≤ 4 := by
      unfold neighbors
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      apply (card_insert_le _ _).trans
      simp
    rw [count]
    calc _ ≤ ∑ _q ∈ neighbors p \ seen, 4^k := sum_le_sum fun q _ => ih q _
         _ ≤ _ := by
            rw [sum_const,smul_eq_mul,pow_succ,mul_comm (4^k)]
            exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hn)

def walks (k : ℕ) := count (0,0) {(0,0)} k

theorem growth (k : ℕ) : 2^k ≤ walks k ∧ walks k ≤ 4^k :=
  ⟨lower _ _ _ (by simp),upper _ _ _⟩

/-- At most 2k+1 binary digits for every accumulator with k moves left. -/
theorem counter_fits (p : Point) (seen : Finset Point) (k : ℕ) :
    count p seen k < 2^(2*k+1) := by
  apply lt_of_le_of_lt (upper p seen k)
  rw [pow_succ,pow_mul]
  norm_num

/-- Model with two direction bits per step and a branch index and
an accumulator at each stack level. A position can be read by replaying
the prefix. This bound counts logical bits, excluding Lean object headers. -/
def workspace : ℕ → ℕ
  | 0 => 6
  | k+1 => workspace k + (2*(k+1)+6)

theorem workspace_exact (k : ℕ) : workspace k = (k+1)*(k+6) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [workspace,ih]; ring

example : walks 0 = 1 := by decide
example : walks 3 = 36 := by decide

end Kleinberg.Planning.GridWalks
