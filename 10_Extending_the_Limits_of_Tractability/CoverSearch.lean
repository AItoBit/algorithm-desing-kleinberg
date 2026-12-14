import GraphReductions

/-! # §10.1. Parameterized vertex cover

The list implementation accepts repeated edges. Its decision is independent
of both order and multiplicity. For the sparse input bound a simple graph
is given by one ordered representative per undirected edge.
-/
namespace Kleinberg.CoverSearch
open Finset Kleinberg.Reductions
variable {V : Type} [DecidableEq V] {G : Finset (V × V)} {k d : ℕ}

/-- (10.1) Degree test for rejecting an instance. -/
theorem degree_test (deg : ∀ x, (incident G x).card ≤ d) (yes : HasCover G k) :
    G.card ≤ k * d := by
  obtain ⟨S,hS,h⟩ := yes
  calc G.card = (S.biUnion (incident G)).card := congrArg card ((covered_iff G S).mp h).symm
       _ ≤ S.card * d := card_biUnion_le_card_mul S (incident G) d (fun x _ => deg x)
       _ ≤ k * d := Nat.mul_le_mul_right d hS

/-- (10.2) Count neighbors other than the vertex itself. -/
theorem sparse [Fintype V] (simple : ∀ e ∈ G, e.1 ≠ e.2 ∧ e.swap ∉ G)
    (yes : HasCover G k) : G.card ≤ k * (Fintype.card V - 1) := by
  apply degree_test _ yes
  intro x
  have hc : (univ.erase x).card = Fintype.card V - 1 := by simp
  rw [← hc]
  apply card_le_card_of_injOn (fun e => if e.1 = x then e.2 else e.1)
  · intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    have ne := (simple e he).1
    change (if e.1 = x then e.2 else e.1) ∈ univ.erase x
    simp only [mem_erase,mem_univ,and_true]
    grind
  · intro a ha b hb eq
    obtain ⟨ha,hxa⟩ := mem_filter.mp ha
    obtain ⟨hb,hxb⟩ := mem_filter.mp hb
    have hn := (simple a ha).2
    have hne : a.swap ≠ b := fun h => hn (h.symm ▸ hb)
    obtain ⟨a,b'⟩ := a
    obtain ⟨c,d⟩ := b
    simp only [Prod.swap_prod_mk,ne_eq,Prod.mk.injEq] at *
    grind

def removeAt (G : Finset (V × V)) (x : V) := G.filter (fun e => e.1 ≠ x ∧ e.2 ≠ x)

theorem take_vertex (x : V) (S : Finset V) (hs : S.card ≤ k + 1)
    (hc : Cover G S) (hx : x ∈ S) : HasCover (removeAt G x) k := by
  refine ⟨S.erase x,by rw [card_erase_of_mem hx]; omega,?_⟩
  intro e he
  obtain ⟨h,a,b⟩ := mem_filter.mp he
  exact (hc e h).imp (fun h => mem_erase.mpr ⟨a,h⟩) (fun h => mem_erase.mpr ⟨b,h⟩)

theorem extend (x : V) (h : HasCover (removeAt G x) k) : HasCover G (k + 1) := by
  obtain ⟨S,hs,hc⟩ := h
  refine ⟨insert x S,(card_insert_le _ _).trans (Nat.add_le_add_right hs 1),?_⟩
  intro e he
  by_cases a : e.1 = x
  · exact .inl (mem_insert.mpr (.inl a))
  by_cases b : e.2 = x
  · exact .inr (mem_insert.mpr (.inl b))
  exact (hc e (mem_filter.mpr ⟨he,a,b⟩)).imp (mem_insert_of_mem) (mem_insert_of_mem)

/-- (10.3) Choose an endpoint of any remaining edge. -/
theorem branch {e : V × V} (he : e ∈ G) :
    HasCover G (k + 1) ↔ HasCover (removeAt G e.1) k ∨ HasCover (removeAt G e.2) k := by
  constructor
  · rintro ⟨S,hs,hc⟩
    exact (hc e he).imp (take_vertex _ S hs hc) (take_vertex _ S hs hc)
  · exact fun h => h.elim (extend _) (extend _)

def trim (x : V) (es : List (V × V)) :=
  es.filter fun e => decide (e.1 ≠ x ∧ e.2 ≠ x)

def solve : ℕ → List (V × V) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k+1, e :: es => solve k (trim e.1 es) || solve k (trim e.2 es)

theorem correct (k : ℕ) (es : List (V × V)) : solve k es = true ↔ HasCover es.toFinset k := by
  induction k generalizing es with
  | zero =>
    cases es <;> simp [solve, HasCover, Cover]
  | succ k ih =>
    cases es with
    | nil =>
      exact iff_of_true rfl ⟨∅,by simp,by simp [Cover]⟩
    | cons e es =>
      have he : e ∈ (e :: es).toFinset := by simp
      have drop (x : V) (h : e.1 = x ∨ e.2 = x) :
          (trim x es).toFinset = removeAt (e :: es).toFinset x := by
        ext f
        simp [trim, removeAt]
        grind
      rw [solve, Bool.or_eq_true, ih, ih, branch he,drop e.1 (.inl rfl),drop e.2 (.inr rfl)]

/-- (10.4) A full two-child search at fixed per-node budget. Charging
the initial sparse edge bound k·n at each node gives O(2^k · k · n). -/
def work (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => m + 2 * work m k

theorem work_exact (m k : ℕ) : work m k + m = 2^(k+1) * m := by
  induction k with
  | zero => simp [work, two_mul]
  | succ k ih =>
    rw [work,pow_succ]
    linarith

theorem sparse_work (n m k : ℕ) (h : m ≤ k*n) :
    work m k ≤ 2 * 2^k * k * n := by
  calc work m k ≤ work m k + m := Nat.le_add_right _ _
       _ = 2^(k+1) * m := work_exact _ _
       _ ≤ 2^(k+1) * (k*n) := Nat.mul_le_mul_left _ h
       _ = _ := by ring

end Kleinberg.CoverSearch
