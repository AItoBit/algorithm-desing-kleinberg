import Mathlib.Tactic

/-!
# Chapter 10, Solved Exercise. Forcing assignments

A clause and a partial assignment are finite sets of variable/value pairs.
Complementary literals in a clause make it tautological. We assume these
clauses have been removed, as required for the converse of (10.22).
-/
namespace Kleinberg.Tractability.Forcing
open Finset
variable {V : Type} [DecidableEq V]
abbrev Lit (V : Type) := V × Bool
abbrev Clause (V : Type) := Finset (Lit V)
abbrev CNF (V : Type) := Finset (Clause V)

def flip (l : Lit V) : Lit V := (l.1, !l.2)
omit [DecidableEq V] in
@[simp] theorem flip_flip (l : Lit V) : flip (flip l) = l := by simp [flip]

def Consistent (P : Clause V) := ∀ l ∈ P, flip l ∉ P
def Normal (F : CNF V) := ∀ C ∈ F, Consistent C
def Hits (P : Clause V) (F : CNF V) := ∀ C ∈ F, ∃ l ∈ C, l ∈ P
def Forces (P : Clause V) (F : CNF V) :=
  ∀ ν : V → Bool, (∀ l ∈ P, ν l.1 = l.2) → ∀ C ∈ F, ∃ l ∈ C, ν l.1 = l.2

variable {F : CNF V} {P C : Clause V} {b : ℕ}

omit [DecidableEq V] in
theorem forces_of_hits (h : Hits P F) : Forces P F := by
  intro ν agrees D hd
  obtain ⟨l,m,a⟩ := h D hd
  exact ⟨l,m,agrees _ a⟩

/-- (10.22) An unhit clause admits a falsifying total extension. -/
theorem forcing_iff (hp : Consistent P) (hf : Normal F) : Forces P F ↔ Hits P F := by
  refine ⟨fun h C hc => ?_, forces_of_hits⟩
  by_contra miss
  push Not at miss
  let ν := fun x => decide ((x,true) ∈ P ∨ (x,false) ∈ C)
  have agrees : ∀ l ∈ P, ν l.1 = l.2 := by
    rintro ⟨x,(_|_)⟩ hl
    · have a : (x,true) ∉ P := hp _ hl
      have b : (x,false) ∉ C := fun m => miss _ m hl
      simp [ν,a,b]
    · simp [ν,hl]
  obtain ⟨⟨x,(_|_)⟩,m,v⟩ := h ν agrees C hc
  · simp [ν,m] at v
  · have a := miss _ m
    have d : (x,false) ∉ C := hf _ hc _ m
    simp [ν,a,d] at v

/-- The cardinality counts variables, since a consistent assignment has
at most one literal for each variable. -/
theorem size_variables (hp : Consistent P) : (P.image Prod.fst).card = P.card := by
  apply card_image_of_injOn
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy e
  change x = y at e
  subst y
  cases a <;> cases b
  · rfl
  · exact (hp _ hx hy).elim
  · exact (hp _ hx hy).elim
  · rfl

def Feasible (b : ℕ) (F : CNF V) := ∃ P, Consistent P ∧ P.card ≤ b ∧ Hits P F

def Possible (b : ℕ) (F : CNF V) := ∃ P, Consistent P ∧ P.card ≤ b ∧ Forces P F

theorem feasible_iff (hf : Normal F) : Feasible b F ↔ Possible b F := by
  constructor
  · rintro ⟨P,hp,n,h⟩
    exact ⟨P,hp,n,forces_of_hits h⟩
  · rintro ⟨P,hp,n,h⟩
    exact ⟨P,hp,n,(forcing_iff hp hf).mp h⟩

/-- Delete satisfied clauses and erase the opposite (false) literal from
every remaining clause, so it cannot be selected in a recursive call. -/
def reduce (F : CNF V) (l : Lit V) :=
  (F.filter fun D => l ∉ D).image fun D => D.erase (flip l)

theorem reduce_normal (hf : Normal F) (l : Lit V) : Normal (reduce F l) := by
  intro D hd a ha hb
  obtain ⟨D,m,rfl⟩ := mem_image.mp hd
  exact hf D (mem_filter.mp m).1 a (mem_erase.mp ha).2 (mem_erase.mp hb).2

theorem reduce_size (h : ∀ D ∈ F, D.card ≤ 3) (l : Lit V) :
    ∀ D ∈ reduce F l, D.card ≤ 3 := by
  intro D hd
  obtain ⟨D,m,rfl⟩ := mem_image.mp hd
  exact (card_le_card (erase_subset _ _)).trans (h _ (mem_filter.mp m).1)

theorem branch (hc : C ∈ F) : Feasible (b+1) F ↔ ∃ l ∈ C, Feasible b (reduce F l) := by
  constructor
  · rintro ⟨P,hp,n,h⟩
    obtain ⟨l,m,a⟩ := h _ hc
    refine ⟨l,m,P.erase l,fun x hx hy => hp x (mem_erase.mp hx).2 (mem_erase.mp hy).2,?_,?_⟩
    · have := card_erase_add_one a
      omega
    intro D hd
    obtain ⟨D,mD,rfl⟩ := mem_image.mp hd
    obtain ⟨d,nl⟩ := mem_filter.mp mD
    obtain ⟨x,hx,p⟩ := h D d
    exact ⟨x,mem_erase.mpr ⟨fun e => hp _ a (e ▸ p),hx⟩,
      mem_erase.mpr ⟨fun e => nl (e ▸ hx),p⟩⟩
  · rintro ⟨l,m,P,hp,n,h⟩
    refine ⟨insert l (P.erase (flip l)),?_,?_,?_⟩
    · intro a ha hb
      rcases mem_insert.mp ha with rfl | d
      · rcases mem_insert.mp hb with eq | e
        · have h := congrArg Prod.snd eq
          cases a with | mk x b => cases b <;> contradiction
        · exact (mem_erase.mp e).1 rfl
      rcases mem_insert.mp hb with eq | e
      · exact (mem_erase.mp d).1 (by rw [← eq,flip_flip])
      · exact hp a (mem_erase.mp d).2 (mem_erase.mp e).2
    · exact (card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_le_card (erase_subset _ _)).trans n))
    intro D hd
    by_cases inD : l ∈ D
    · exact ⟨l,inD,mem_insert_self _ _⟩
    have red : D.erase (flip l) ∈ reduce F l :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hd,inD⟩)
    obtain ⟨x,hx,p⟩ := h _ red
    exact ⟨x,(mem_erase.mp hx).2,mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1,p⟩)⟩

/-- (10.23) Any selected clause provides a complete branching rule. -/
theorem forcing_branch (hf : Normal F) (hc : C ∈ F) :
    Possible (b+1) F ↔ ∃ l ∈ C, Possible b (reduce F l) := by
  rw [← feasible_iff hf, branch hc]
  exact exists_congr fun l => and_congr_right fun _ => feasible_iff (reduce_normal hf l)

/- Search with an arbitrary choice of a clause at every nonterminal node.
The choice may be instantiated by taking the minimum in a linear order. -/
variable (pick : (F : CNF V) → F.Nonempty → List (Lit V))

def search : ℕ → CNF V → Bool
  | 0, F => decide (F = ∅)
  | b+1, F => if h : F.Nonempty then
      (pick F h).dedup.any (fun l => search b (reduce F l))
    else true

def calls : ℕ → CNF V → ℕ
  | 0, _ => 1
  | b+1, F => if h : F.Nonempty then
      1 + ∑ l ∈ (pick F h).toFinset, calls b (reduce F l)
    else 1

variable (valid : ∀ F h, (pick F h).toFinset ∈ F)
include valid

theorem search_correct (hf : Normal F) : search pick b F = true ↔ Possible b F := by
  induction b generalizing F with
  | zero =>
    rw [← feasible_iff hf,search,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨∅,by simp [Consistent],le_rfl,by simp [Hits]⟩
    · rintro ⟨P,_,n,h⟩
      have e : P = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero n)
      exact eq_empty_iff_forall_notMem.mpr fun D m => by simpa [e] using h D m
  | succ b ih =>
    rw [search]
    split
    · rename_i h
      rw [forcing_branch hf (valid _ h), List.any_eq_true]
      simp only [List.mem_dedup,List.mem_toFinset,ih (reduce_normal hf _)]
    · rename_i h
      rw [← feasible_iff hf,not_nonempty_iff_eq_empty.mp h]
      exact iff_of_true rfl ⟨∅,by simp [Consistent],by simp,by simp [Hits]⟩

/-- Twice the search-tree size is at most 3^(b+1) - 1. This bound
counts all recursive children, even if a successful search stops early. -/
theorem calls_bound (h : ∀ D ∈ F, D.card ≤ 3) : 2 * calls pick b F + 1 ≤ 3 ^ (b+1) := by
  induction b generalizing F with
  | zero => simp [calls]
  | succ b ih =>
    rw [calls,pow_succ _ (b+1)]
    have pos : 0 < 3 ^ (b+1) := by positivity
    split
    · rename_i ne
      let f := fun l => calls pick b (reduce F l)
      have bound : ∀ l ∈ (pick F ne).toFinset, f l ≤ (3^(b+1) - 1) / 2 := by
        intro l _
        have hh := ih (reduce_size h l)
        unfold f
        omega
      have le := sum_le_card_nsmul _ _ _ bound
      rw [smul_eq_mul] at le
      have hh := le.trans (Nat.mul_le_mul_right _ (h _ (valid F ne)))
      unfold f at hh
      omega
    · omega

end Kleinberg.Tractability.Forcing
