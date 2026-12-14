import Mathlib.Tactic

/-! # §8.5. Tours and paths

Both reductions preserve yes and no instances. The chosen vertex v anchors
the directed cycle, and the empty tail still requires a loop at v.
-/
namespace Kleinberg.Reductions.Tours
open List
variable {V : Type} (G : V → V → Prop) (v : V)

def Once (xs : List V) := xs.Nodup ∧ ∀ x, x ∈ xs
def Cycle := ∃ xs : List V, Once (v :: xs) ∧ (v :: (xs ++ [v])).IsChain G

section Tsp
variable [DecidableRel G]

def price (x y : V) := if G x y then 1 else 2

def cost (v : V) : V → List V → ℕ
  | x, [] => price G x v
  | x, y :: ys => price G x y + cost v y ys

theorem cost_bound (u : V) (xs : List V) :
    xs.length + 1 ≤ cost G v u xs ∧
    (cost G v u xs ≤ xs.length + 1 ↔ (u :: (xs ++ [v])).IsChain G) := by
  induction xs generalizing u with
  | nil => by_cases h : G u v <;> simp [cost,price,h]
  | cons x xs ih =>
    obtain ⟨hl,he⟩ := ih x
    simp only [cost,price,List.length_cons,cons_append,isChain_cons_cons]
    rw [← he]
    by_cases h : G u x
    · rw [if_pos h, and_iff_right h]
      omega
    · rw [if_neg h]
      constructor
      · omega
      · exact ⟨fun hle => by omega,fun heq => (h heq.1).elim⟩

/-- (8.18) Every arc costs one or two. The threshold is the number of cities. -/
theorem salesman [Fintype V] :
    Cycle G v ↔ ∃ xs, Once (v :: xs) ∧ cost G v v xs ≤ Fintype.card V := by
  classical
  unfold Cycle
  refine exists_congr fun xs => and_congr_right fun h => ?_
  have eq : xs.length + 1 = Fintype.card V := by
    have hu : (v :: xs).toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using h.2)
    simpa [hu] using (List.toFinset_card_of_nodup h.1).symm
  rw [← eq,(cost_bound G v v xs).2]
end Tsp

/-- The extra vertex is the incoming copy of v. The original copy
retains only outgoing edges. -/
def splitEdge (a b : Option V) :=
  a ≠ none ∧ b ≠ some v ∧ G (a.getD v) (b.getD v)

def Path {W : Type} (R : W → W → Prop) := ∃ xs, Once xs ∧ xs.IsChain R

theorem forced_first (u : Option V) (xs : List (Option V))
    (h : (u :: xs).IsChain (splitEdge G v)) (m : some v ∈ u :: xs) : u = some v := by
  induction xs generalizing u with
  | nil => simpa [eq_comm] using m
  | cons x xs ih =>
    rcases mem_cons.mp m with eq|hm
    · exact eq.symm
    · exact False.elim (h.rel_head.2.1 (ih x h.tail hm))

theorem forced_last (xs : List (Option V))
    (h : xs.IsChain (splitEdge G v)) (m : none ∈ xs) :
    ∃ ys : List V, xs = ys.map some ++ [none] := by
  induction xs with
  | nil => simp at m
  | cons x xs ih =>
    cases x with
    | none =>
      cases xs with
      | nil => exact ⟨[],rfl⟩
      | cons => exact False.elim (h.rel_head.1 rfl)
    | some x =>
      obtain ⟨ys,he⟩ := ih h.tail (by simpa using m)
      exact ⟨x :: ys,by simp [he]⟩

theorem once_split (xs : List V) :
    Once ((xs.map some) ++ [none]) ↔ Once xs := by
  have nd : (xs.map some ++ [none]).Nodup ↔ xs.Nodup := by
    rw [nodup_append]
    simp [nodup_map_iff (Option.some_injective V)]
  rw [Once,Once,nd]
  refine and_congr_right fun _ => ⟨fun h x => by simpa using h (some x),?_⟩
  intro h x
  cases x <;> simp [h]

theorem chain_split (u : V) (xs : List V) (h : v ∉ xs) :
    (some u :: (xs.map some ++ [none])).IsChain (splitEdge G v) ↔
      (u :: (xs ++ [v])).IsChain G := by
  induction xs generalizing u with
  | nil => simp [splitEdge]
  | cons x xs ih =>
    have hv : v ≠ x ∧ v ∉ xs := by simpa using h
    simp only [map_cons,cons_append,isChain_cons_cons,ih x hv.2]
    simp [splitEdge,Ne.symm hv.1]

/-- (8.19) Splitting a specified vertex reduces cycle to path. -/
theorem cycle_to_path : Cycle G v ↔ Path (splitEdge G v) := by
  constructor
  · rintro ⟨xs,ho,h⟩
    exact ⟨_,(once_split (v :: xs)).mpr ho,(chain_split G v v xs
      (nodup_cons.mp ho.1).1).mpr h⟩
  · rintro ⟨xs,ho,h⟩
    cases xs with
    | nil => simpa using ho.2 none
    | cons x xs =>
      have eq := forced_first G v x xs h (ho.2 _)
      subst x
      obtain ⟨ys,rfl⟩ := forced_last G v xs h.tail (by simpa using ho.2 none)
      have once := (once_split (v :: ys)).mp ho
      exact ⟨ys,once,(chain_split G v v ys (nodup_cons.mp once.1).1).mp h⟩

end Kleinberg.Reductions.Tours
