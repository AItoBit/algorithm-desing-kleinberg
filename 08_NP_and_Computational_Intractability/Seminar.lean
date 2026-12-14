import Mathlib.Tactic

/-!
# Chapter 8, Solved Exercise 2. Lecture planning

The certificate is one speaker per week, with repetitions allowed.
The two reductions below act on explicit availability and project tables.
-/

namespace Kleinberg.Seminar

variable {V : Type} {w p n k : ℕ}

structure Instance (V : Type) (w p : ℕ) where
  available : Fin w → V → Bool
  relevant : Fin p → V → Bool

def Valid (I : Instance V w p) (schedule : Fin w → V) : Prop :=
  (∀ i, I.available i (schedule i) = true) ∧
  ∀ j, ∃ i, I.relevant j (schedule i) = true

def Feasible (I : Instance V w p) : Prop := ∃ schedule, Valid I schedule

/-- An executable certificate checker. The two tables of questions have
one entry per week and one per project-week pair, respectively. -/
def verify (I : Instance V w p) (s : Fin w → V) : Bool :=
  ((List.finRange w).all fun i => I.available i (s i)) &&
    (List.finRange p).all fun j => (List.finRange w).any fun i => I.relevant j (s i)

theorem verify_iff (I : Instance V w p) (s : Fin w → V) :
    verify I s = true ↔ Valid I s := by
  simp [verify, Valid]

theorem check_table_size (w p : ℕ) :
    (List.finRange w).length +
    ((List.finRange p).flatMap fun _ => List.finRange w).length = w + p*w := by
  simp [List.length_flatMap]

inductive Speaker where
  | A | B | C | D
  deriving DecidableEq

open Speaker

def sample : Instance Speaker 2 3 where
  available := ![fun s => decide (s ∈ [A,B,C]), fun s => decide (s ∈ [A,D])]
  relevant := ![fun s => decide (s ∈ [B,C]), fun s => decide (s ∈ [A,B,D]),
    fun s => decide (s ∈ [C,D])]

theorem sample_valid : Valid sample ![B,D] :=
  (verify_iff _ _).mp (by decide)

abbrev Formula (n p : ℕ) := Fin p → Fin 3 → Fin n × Bool

def Sat (φ : Formula n p) : Prop := ∃ x : Fin n → Bool, ∀ j, ∃ t, x (φ j t).1 = (φ j t).2

def ofFormula (φ : Formula n p) : Instance (Fin n × Bool) n p where
  available i s := decide (s.1 = i)
  relevant j s := (List.finRange 3).any fun t => decide (φ j t = s)

theorem sat_iff (φ : Formula n p) : Sat φ ↔ Feasible (ofFormula φ) := by
  simp only [Feasible, Valid, ofFormula, List.any_eq_true, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i => (i,x i), fun _ => rfl, fun j => ?_⟩
    obtain ⟨t,ht⟩ := h j
    exact ⟨(φ j t).1, t, by simp [ht]⟩
  · rintro ⟨s,a,r⟩
    refine ⟨fun i => (s i).2, fun j => ?_⟩
    obtain ⟨i,t,h⟩ := r j
    exact ⟨t, by rw [h, a]⟩

variable [DecidableEq V]

def Cover (edges : Fin p → V × V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ j, (edges j).1 ∈ S ∨ (edges j).2 ∈ S

def ofEdges (edges : Fin p → V × V) (k : ℕ) : Instance V k p where
  available _ _ := true
  relevant j s := decide (s = (edges j).1 ∨ s = (edges j).2)

/-- The extra side condition accounts exactly for an empty speaker pool
with positive duration. With any speaker present, repeat that speaker
in all unfilled slots. -/
theorem cover_exact (edges : Fin p → V × V) (k : ℕ) :
    Feasible (ofEdges edges k) ↔ Cover edges k ∧ Nonempty (Fin k → V) := by
  simp only [Feasible, Valid, ofEdges, decide_eq_true_eq, implies_true, true_and]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨⟨Finset.univ.image s, Finset.card_image_le.trans (by simp), fun j => ?_⟩, ⟨s⟩⟩
    obtain ⟨i,hi|hi⟩ := h j
    · exact .inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    · exact .inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
  · rintro ⟨⟨S,hS,h⟩,⟨fill⟩⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin k) by simpa using hS)
    let s := Function.extend e (fun x : S => x.val) fill
    have hs (x : S) : s (e x) = x.val := e.injective.extend_apply _ _ _
    refine ⟨s,fun j => ?_⟩
    rcases h j with hj|hj
    · exact ⟨e ⟨_,hj⟩,.inl (hs ⟨_,hj⟩)⟩
    · exact ⟨e ⟨_,hj⟩,.inr (hs ⟨_,hj⟩)⟩

theorem cover_iff [Nonempty V] (edges : Fin p → V × V) (k : ℕ) :
    Cover edges k ↔ Feasible (ofEdges edges k) := by
  rw [cover_exact]
  exact ⟨fun h => ⟨h,inferInstance⟩, And.left⟩

end Kleinberg.Seminar
