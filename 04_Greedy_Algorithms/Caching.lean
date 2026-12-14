import Mathlib.Data.Finset.Card
import Mathlib.Data.List.MinMax

/-! # §4.3. Optimal offline caching

A full cache is a finite set. Every load replaces one resident item and costs
one unit. An unrestricted schedule may prefetch at any point. A reduced run
performs exactly one load on a miss and none on a hit. It records a decision
for every request, so equality of trace prefixes expresses agreement even
when several items tie for the latest next use.
-/

namespace Kleinberg.Greedy.Caching

variable {α : Type} [DecidableEq α]

def replaceItem (cache : Finset α) (victim item : α) : Finset α :=
  insert item (cache.erase victim)

variable {A B C : Finset α} {x y e f : α} {ds : List α}
  {p q : List (Option α)} {n : Nat}

theorem capacity_preserved (evict : e ∈ C) (miss : x ∉ C) :
    (replaceItem C e x).card = C.card := by
  rw [replaceItem, Finset.card_insert_of_notMem (by simp [miss])]
  exact Finset.card_erase_add_one evict

/-- An item is read only when resident. Loads can occur even between two reads.
The final argument counts loads, including speculative ones. -/
inductive Schedule : Finset α → List α → Nat → Prop
  | done (C) : Schedule C [] 0
  | read {C x ds n} : x ∈ C → Schedule C ds n → Schedule C (x :: ds) n
  | load {C e x ds n} : e ∈ C → x ∉ C → Schedule (replaceItem C e x) ds n →
      Schedule C ds (n + 1)

/-- The policy can constrain which victim to evict on a miss. -/
inductive Run (policy : Finset α → List α → α → Prop) :
    Finset α → List α → List (Option α) → Prop
  | done (C) : Run policy C [] []
  | hit {C x ds p} : x ∈ C → Run policy C ds p →
      Run policy C (x :: ds) (none :: p)
  | miss {C x ds e p} : x ∉ C → e ∈ C → policy C ds e →
      Run policy (replaceItem C e x) ds p → Run policy C (x :: ds) (some e :: p)

abbrev Reduced := Run (α := α) (fun _ _ _ => True)

/-- An absent item has index equal to the suffix length, strictly later than
any item used again. The policy admits every tie-breaking choice. -/
def Farthest (cache : Finset α) (future : List α) (victim : α) :=
  ∀ item ∈ cache, future.idxOf item ≤ future.idxOf victim

abbrev Belady := Run (α := α) Farthest

def misses (trace : List (Option α)) : Nat := trace.countP Option.isSome

omit [DecidableEq α] in
@[simp] theorem miss_hit : misses (none :: p) = misses p := by simp [misses]

omit [DecidableEq α] in
@[simp] theorem miss_load : misses (some x :: p) = misses p + 1 := by simp [misses]

variable {policy : Finset α → List α → α → Prop}

theorem Run.length (r : Run policy C ds p) : p.length = ds.length := by
  induction r <;> simp_all

theorem Run.schedule (r : Run policy C ds p) : Schedule C ds (misses p) := by
  induction r with
  | done => exact .done _
  | hit h _ ih => rw [miss_hit]; exact .read h ih
  | miss m ev _ _ ih =>
    rw [miss_load]
    exact .load ev m (.read (by simp [replaceItem]) ih)

/-! ## Deferred loading (4.11)

Charge one unit of potential for each item of the reference cache B that
the simulated cache A lacks. A speculative load raises this potential by at
most one. A simulated miss during a reference read lowers it by one.
-/

private theorem load_charge (A B : Finset α) (e x : α) :
    (replaceItem B e x \ A).card ≤ (B \ A).card + 1 := by
  apply Nat.le_trans _ (Finset.card_insert_le x (B \ A))
  apply Finset.card_le_card
  intro t ht
  simp only [replaceItem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at ht ⊢
  grind

private theorem read_credit (hit : x ∈ B) (miss : x ∉ A) (outside : e ∉ B) :
    (B \ replaceItem A e x).card < (B \ A).card := by
  apply Nat.lt_of_le_of_lt _ (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hit, miss⟩))
  apply Finset.card_le_card
  intro t ht
  simp only [replaceItem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at ht ⊢
  grind

theorem simulate (s : Schedule B ds n) (size : A.card = B.card) :
    ∃ p, Reduced A ds p ∧ misses p ≤ n + (B \ A).card := by
  induction s generalizing A with
  | done => exact ⟨[], .done _, Nat.zero_le _⟩
  | @load B e x ds n ev miss _ ih =>
    obtain ⟨p, r, bound⟩ := ih (A := A) (size.trans (capacity_preserved ev miss).symm)
    have := load_charge A B e x
    exact ⟨p, r, by omega⟩
  | @read B x ds n hit _ ih =>
    by_cases h : x ∈ A
    · obtain ⟨p, r, bound⟩ := ih size
      exact ⟨none :: p, .hit h r, by simpa using bound⟩
    · have diff : ¬ A ⊆ B := by
        intro sub
        exact h ((Finset.eq_of_subset_of_card_le sub (Nat.le_of_eq size.symm)).symm ▸ hit)
      obtain ⟨e, ev, outside⟩ := Finset.not_subset.mp diff
      obtain ⟨p, r, bound⟩ := ih ((capacity_preserved ev h).trans size)
      have := read_credit hit h outside
      exact ⟨some e :: p, .miss h ev trivial r, by rw [miss_load]; omega⟩

/-- (4.11) Reduction preserves the initial cache and never increases the load count. -/
theorem reduction (s : Schedule C ds n) : ∃ p, Reduced C ds p ∧ misses p ≤ n := by
  simpa using simulate s (A := C) rfl

/-! ## Exchanging evictions

The simulated cache A kept f, whereas the old cache B kept e. Their next
requests satisfy next(f) ≤ next(e). Until the discrepancy disappears or
f is requested, we can mirror all decisions concerning other items.
-/

structure Difference (A B : Finset α) (e f : α) : Prop where
  size : A.card = B.card
  old : e ∈ B
  absent : e ∉ A
  kept : f ∈ A
  evicted : f ∉ B
  common : ∀ t, t ≠ e → t ≠ f → (t ∈ A ↔ t ∈ B)

private theorem after_evictions (m : x ∉ C) (he : e ∈ C) (hf : f ∈ C) (ne : e ≠ f) :
    Difference (replaceItem C e x) (replaceItem C f x) e f := by
  refine ⟨(capacity_preserved he m).trans (capacity_preserved hf m).symm, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [replaceItem, Finset.mem_insert, Finset.mem_erase]
  all_goals grind

private theorem Difference.mirror (d : Difference A B e f)
    (miss : x ∉ B) (xf : x ≠ f) (ev : y ∈ B) (ye : y ≠ e) :
    Difference (replaceItem A y x) (replaceItem B y x) e f := by
  have xe : x ≠ e := fun h => miss (h.symm ▸ d.old)
  have yf : y ≠ f := fun h => d.evicted (h ▸ ev)
  have ma := mt (d.common x xe xf).mp miss
  have ya := (d.common y ye yf).mpr ev
  refine ⟨(capacity_preserved ya ma).trans (d.size.trans (capacity_preserved ev miss).symm),
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [replaceItem, Finset.mem_insert, Finset.mem_erase]
  all_goals obtain ⟨_,_,_,_,_,common⟩ := d
  all_goals grind

private theorem Difference.rejoin (d : Difference A B e f) (x : α) :
    replaceItem A f x = replaceItem B e x := by
  ext t
  simp only [replaceItem, Finset.mem_insert, Finset.mem_erase]
  obtain ⟨_,_,_,_,_,common⟩ := d
  grind

private theorem Difference.saved_load (d : Difference A B e f) (y : α) :
    (replaceItem B y f \ A).card ≤ 1 := by
  suffices replaceItem B y f \ A ⊆ {e} by
    simpa using Finset.card_le_card this
  intro t ht
  simp only [replaceItem, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_singleton] at ht ⊢
  obtain ⟨_,_,_,_,_,common⟩ := d
  grind

theorem exchange_suffix (r : Reduced B ds p) (d : Difference A B e f)
    (earlier : ds.idxOf f ≤ ds.idxOf e) :
    ∃ q, Reduced A ds q ∧ misses q ≤ misses p := by
  induction ds generalizing A B p with
  | nil =>
    cases r
    exact ⟨[], .done _, Nat.le_refl _⟩
  | cons x ds ih =>
    have ne : e ≠ f := fun h => d.absent (h.symm ▸ d.kept)
    have xe : x ≠ e := by
      intro hx
      subst x
      simp [ne] at earlier
    by_cases xf : x = f
    · subst x
      -- A hits at f. B must pay for a load. Use this credit to reduce the
      -- rest of B's schedule starting from A, even if B did not evict e.
      cases r with
      | hit h _ => exact False.elim (d.evicted h)
      | @miss _ _ _ y p m ev _ tail =>
        obtain ⟨q, hq, cost⟩ := simulate tail.schedule
          (d.size.trans (capacity_preserved ev m).symm)
        have := d.saved_load y
        exact ⟨none :: q, .hit d.kept hq, by rw [miss_hit, miss_load]; omega⟩
    have next : ds.idxOf f ≤ ds.idxOf e := by
      simpa [List.idxOf_cons, xe, xf] using earlier
    cases r with
    | hit h tail =>
      obtain ⟨q, hq, cost⟩ := ih tail d next
      exact ⟨none :: q, .hit ((d.common x xe xf).mpr h) hq, by simpa using cost⟩
    | @miss _ _ _ y p m ev _ tail =>
      have ma := mt (d.common x xe xf).mp m
      by_cases ye : y = e
      · subst y
        rw [← d.rejoin x] at tail
        exact ⟨some f :: p, .miss ma d.kept trivial tail, by simp⟩
      · have yf : y ≠ f := fun h => d.evicted (h ▸ ev)
        have ya := (d.common y ye yf).mpr ev
        obtain ⟨q, hq, cost⟩ := ih tail (d.mirror m xf ev ye) next
        exact ⟨some y :: q, .miss ma ya trivial hq, by simpa using cost⟩

/-- (4.12) Extend the agreed prefix by one without increasing the miss count. -/
theorem extend_agreement (greedy : Belady C ds p) (other : Reduced C ds q)
    (j : Nat) (agree : q.take j = p.take j) :
    ∃ better, Reduced C ds better ∧ misses better ≤ misses q ∧
      better.take (j + 1) = p.take (j + 1) := by
  induction j generalizing C ds p q with
  | zero =>
    cases greedy with
    | done => cases other; exact ⟨[], .done _, Nat.le_refl _, rfl⟩
    | hit h _ =>
      cases other with
      | hit _ tail => exact ⟨_, .hit h tail, Nat.le_refl _, rfl⟩
      | miss m _ _ _ => exact False.elim (m h)
    | @miss C x ds e p m he far _ =>
      cases other with
      | hit h _ => exact False.elim (m h)
      | @miss _ _ _ f q _ hf _ tail =>
        by_cases ef : e = f
        · subst f
          exact ⟨_, .miss m he trivial tail, Nat.le_refl _, rfl⟩
        · obtain ⟨better, h, cost⟩ := exchange_suffix tail
            (after_evictions m he hf ef) (far f hf)
          exact ⟨_, .miss m he trivial h, by simpa using cost, rfl⟩
  | succ j ih =>
    cases greedy with
    | done => cases other; exact ⟨[], .done _, Nat.le_refl _, rfl⟩
    | hit h rest =>
      cases other with
      | hit _ tail =>
        simp only [List.take_succ_cons, List.cons.injEq] at agree
        obtain ⟨better, hb, cost, pref⟩ := ih rest tail agree.2
        exact ⟨_, .hit h hb, by simpa using cost, by simp only [List.take_succ_cons, pref]⟩
      | miss m _ _ _ => exact False.elim (m h)
    | @miss C x ds e p m he _ rest =>
      cases other with
      | hit h _ => exact False.elim (m h)
      | @miss _ _ _ f q _ _ _ tail =>
        simp only [List.take_succ_cons, List.cons.injEq, Option.some.injEq] at agree
        obtain ⟨rfl, pref⟩ := agree
        obtain ⟨better, hb, cost, next⟩ := ih rest tail pref
        exact ⟨_, .miss m he trivial hb, by simpa using cost,
          by simp only [List.take_succ_cons, next]⟩

theorem optimal_reduced (greedy : Belady C ds p) (other : Reduced C ds q) :
    misses p ≤ misses q := by
  have prefix_exists (j : Nat) :
      ∃ s, Reduced C ds s ∧ misses s ≤ misses q ∧ s.take j = p.take j := by
    induction j with
    | zero => exact ⟨q, other, Nat.le_refl _, by simp⟩
    | succ j ih =>
      obtain ⟨s, hs, bound, agree⟩ := ih
      obtain ⟨t, ht, cost, next⟩ := extend_agreement greedy hs j agree
      exact ⟨t, ht, Nat.le_trans cost bound, next⟩
  obtain ⟨s, hs, bound, agree⟩ := prefix_exists ds.length
  rw [List.take_of_length_le (Nat.le_of_eq hs.length),
      List.take_of_length_le (Nat.le_of_eq greedy.length)] at agree
  exact agree ▸ bound

/-- (4.13) Every farthest-in-future run minimizes loads even against
unrestricted schedules. On reduced runs each load is a cache miss. -/
theorem optimal (greedy : Belady C ds p) (other : Schedule C ds n) : misses p ≤ n := by
  obtain ⟨q, hq, cost⟩ := reduction other
  exact Nat.le_trans (optimal_reduced greedy hq) cost

/-! ## An executable policy with ties broken by list order -/

def compute (cache : List α) : List α → List (Option α)
  | [] => []
  | x :: ds =>
    if x ∈ cache then none :: compute cache ds
    else
      match cache.argmax (fun item => ds.idxOf item) with
      | none => []
      | some e => some e :: compute (x :: cache.filter (· != e)) ds

theorem compute_correct {cache : List α} (nonempty : cache ≠ []) (ds : List α) :
    Belady cache.toFinset ds (compute cache ds) := by
  induction ds generalizing cache with
  | nil => exact .done _
  | cons x ds ih =>
    rw [compute]
    split
    next hit => exact .hit (List.mem_toFinset.mpr hit) (ih nonempty)
    next miss =>
      cases pick : cache.argmax (fun item => ds.idxOf item) with
      | none => exact False.elim (nonempty (List.argmax_eq_none.mp pick))
      | some e =>
        have chosen : e ∈ cache.argmax (fun item => ds.idxOf item) := pick
        have update : (x :: cache.filter (· != e)).toFinset = replaceItem cache.toFinset e x := by
          ext y
          simp [replaceItem, and_comm]
        apply Run.miss (mt List.mem_toFinset.mp miss)
          (List.mem_toFinset.mpr (List.argmax_mem chosen))
        · intro item h
          exact List.le_of_mem_argmax (List.mem_toFinset.mp h) chosen
        · rw [← update]
          exact ih (by simp)

theorem executable_optimal {cache : List α} (nonempty : cache ≠ [])
    (other : Schedule cache.toFinset ds n) :
    misses (compute cache ds) ≤ n := optimal (compute_correct nonempty ds) other

theorem exists_optimal (nonempty : C.Nonempty) (ds : List α) :
    ∃ p, Belady C ds p ∧ Schedule C ds (misses p) ∧ ∀ n, Schedule C ds n → misses p ≤ n := by
  have r := compute_correct (cache := C.toList)
    (fun h => nonempty.ne_empty (Finset.toList_eq_nil.mp h)) ds
  rw [Finset.toList_toFinset] at r
  exact ⟨_, r, r.schedule, fun _ => optimal r⟩

/-- Page 133. The initial cache holds a and b. Misses occur at steps 3 and 6. -/
theorem two_miss_trace :
    compute ['a','b'] ['a','b','c','b','c','a','b'] =
      [none, none, some 'a', none, none, some 'c', none] := by decide

theorem two_misses_necessary {n : Nat}
    (other : Schedule { 'a', 'b' } ['a','b','c','b','c','a','b'] n) : 2 ≤ n := by
  have h := executable_optimal (cache := ['a','b']) (by decide)
    (by simpa using other : Schedule ['a','b'].toFinset ['a','b','c','b','c','a','b'] n)
  rw [two_miss_trace] at h
  exact h

end Kleinberg.Greedy.Caching
