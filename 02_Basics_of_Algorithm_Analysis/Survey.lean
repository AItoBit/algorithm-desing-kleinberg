import Std

/-!
## §2.4. Representative algorithms and operation counts

The cost unit is specified for each algorithm. Counts concern comparisons,
probes or enumerated candidates, independent of Lean's evaluation overhead.
-/

namespace Kleinberg.Survey

/-- Single pass, initialized with the first element. -/
def maximum (x : Int) : List Int → Int × Nat
  | [] => (x, 0)
  | y :: ys =>
    let result := maximum (max x y) ys
    (result.1, result.2 + 1)

theorem maximum_correct (x : Int) (xs : List Int) :
    (x :: xs).max? = some (maximum x xs).1 ∧ (maximum x xs).2 = xs.length := by
  induction xs generalizing x with
  | nil => simp [maximum]
  | cons y ys ih =>
    simpa only [maximum, List.max?_cons', List.foldl_cons, List.length_cons,
      Nat.add_right_cancel_iff] using ih (max x y)

/-- One comparison per extraction until one input is exhausted. -/
def mergeCount : List Nat → List Nat → List Nat × Nat
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if x ≤ y then
      let tail := mergeCount xs (y :: ys)
      (x :: tail.1, tail.2 + 1)
    else
      let tail := mergeCount (x :: xs) ys
      (y :: tail.1, tail.2 + 1)
termination_by xs ys => xs.length + ys.length

theorem mergeCount_spec (xs ys : List Nat) :
    (mergeCount xs ys).1 = xs.merge ys ∧
    (mergeCount xs ys).2 ≤ xs.length + ys.length := by
  induction xs, ys using mergeCount.induct with
  | case1 => simp [mergeCount]
  | case2 xs h => cases xs <;> simp [mergeCount]
  | case3 x xs y ys h ih =>
    simp [mergeCount, h, ih.1]
    simp only [List.length_cons] at ih
    omega
  | case4 x xs y ys h ih =>
    simp [mergeCount, h, ih.1]
    simp only [List.length_cons] at ih
    omega

private theorem mergeSorted {xs ys : List Nat}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (mergeCount xs ys).1.Pairwise (· ≤ ·) := by
  rw [(mergeCount_spec xs ys).1]
  have h := List.sorted_merge (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) xs ys (by simpa using hx) (by simpa using hy)
  simpa using h

/-- Split by length and allow at most one merge per level on each branch. -/
def sortCount : Nat → List Nat → List Nat × Nat
  | 0, xs => (xs, 0)
  | d + 1, xs =>
    let a := sortCount d (xs.take (xs.length / 2))
    let b := sortCount d (xs.drop (xs.length / 2))
    let c := mergeCount a.1 b.1
    (c.1, a.2 + b.2 + c.2)

theorem sortCount_spec (d : Nat) (xs : List Nat) (h : xs.length ≤ 2 ^ d) :
    (sortCount d xs).1.Perm xs ∧ (sortCount d xs).1.Pairwise (· ≤ ·) ∧
    (sortCount d xs).2 ≤ xs.length * d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortCount]
    | cons x xs =>
      have : xs = [] := by simpa using h
      simp [sortCount, this]
  | succ d ih =>
    rw [Nat.pow_succ] at h
    let l := xs.take (xs.length / 2)
    let r := xs.drop (xs.length / 2)
    have hl := ih l (by simp [l]; omega)
    have hr := ih r (by simp [r]; omega)
    have len : l.length + r.length = xs.length := by simp [l, r]; omega
    let a := sortCount d l
    let b := sortCount d r
    change (mergeCount a.1 b.1).1.Perm xs ∧
      (mergeCount a.1 b.1).1.Pairwise (· ≤ ·) ∧
      a.2 + b.2 + (mergeCount a.1 b.1).2 ≤ xs.length * (d + 1)
    refine ⟨?_, mergeSorted hl.2.1 hr.2.1, ?_⟩
    · rw [(mergeCount_spec _ _).1]
      have hp := (List.merge_perm_append (fun i j : Nat => decide (i ≤ j))).trans
        (hl.1.append hr.1)
      simpa only [l, r, List.take_append_drop] using hp
    · have hcost : (mergeCount a.1 b.1).2 ≤ l.length + r.length := by
        rw [← hl.1.length_eq, ← hr.1.length_eq]
        exact (mergeCount_spec _ _).2
      have total := Nat.add_le_add (Nat.add_le_add hl.2.2 hr.2.2) hcost
      rw [← Nat.add_mul, len, ← Nat.mul_succ] at total
      exact total

theorem sort_log_bound (xs : List Nat) :
    let d := xs.length.log2 + 1
    (sortCount d xs).1.Perm xs ∧ (sortCount d xs).1.Pairwise (· ≤ ·) ∧
    (sortCount d xs).2 ≤ xs.length * d :=
  sortCount_spec _ _ (Nat.le_of_lt Nat.lt_log2_self)

def gaps : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

theorem gaps_count (xs : List Nat) : (gaps xs).length = xs.length - 1 := by
  induction xs using gaps.induct with
  | case1 => simp_all [gaps]
  | case2 xs h =>
    cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> simp_all [gaps]

/-- Largest gap between consecutive arrivals, with no result for fewer than two. -/
def largestGap (xs : List Nat) : Option Nat :=
  (gaps (sortCount (xs.length.log2 + 1) xs).1).max?

theorem largestGap_spec (xs : List Nat) (v : Nat) :
    let sorted := (sortCount (xs.length.log2 + 1) xs).1
    largestGap xs = some v ↔ v ∈ gaps sorted ∧ ∀ w ∈ gaps sorted, w ≤ v :=
  List.max?_eq_some_iff



/-! ### Pair searches, quadratic and cubic -/

variable {α : Type}

def pairs : List α → List (α × α)
  | [] => []
  | a :: xs => xs.map (fun b => (a, b)) ++ pairs xs

theorem mem_pairs (a b : α) (xs : List α) :
    (a, b) ∈ pairs xs ↔ [a,b].Sublist xs := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp [pairs, List.sublist_cons_iff, ih]
    grind

theorem pairs_count (xs : List α) :
    2 * (pairs xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel, Nat.mul_add, ih, Nat.add_mul, Nat.one_mul]
    cases he : xs.length with
    | zero => rfl
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.mul_succ]
      omega

/-- Squared distances suffice to compare Euclidean distances exactly. -/
def squaredDistance (a b : Int × Int) : Int :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

def closestDistanceSq (xs : List (Int × Int)) : Option Int :=
  ((pairs xs).map fun (a,b) => squaredDistance a b).min?

theorem closest_spec (xs : List (Int × Int)) (d : Int) :
    closestDistanceSq xs = some d ↔
      (∃ a b, [a,b].Sublist xs ∧ squaredDistance a b = d) ∧
      ∀ a b, [a,b].Sublist xs → d ≤ squaredDistance a b := by
  simp [closestDistanceSq, List.min?_eq_some_iff, mem_pairs]
  grind

/-- Boolean incidence table. The inner scan costs at most one round
(two membership queries) per element of the ground set. -/
def hasDisjointPair (rows : List α) (ground : List Nat)
    (contains : α → Nat → Bool) : Bool :=
  (pairs rows).any fun (a,b) => ground.all fun x => !(contains a x && contains b x)

theorem disjoint_spec (rows : List α) (ground : List Nat) (contains : α → Nat → Bool) :
    hasDisjointPair rows ground contains = true ↔
      ∃ a b, [a,b].Sublist rows ∧ ∀ x ∈ ground, contains a x = true → contains b x = false := by
  simp [hasDisjointPair, mem_pairs]
  grind

theorem cubic_query_budget (rows : List α) (ground : List Nat)
    (h : ground.length ≤ rows.length) :
    2 * (pairs rows).length * ground.length ≤ rows.length ^ 3 := by
  rw [pairs_count, Nat.pow_succ, Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h

/-! ### Independent sets, with fixed and unrestricted cardinality -/

/-- Enumerate each subset in the order induced by its vertex list. -/
def choose : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: xs => choose (k+1) xs ++ (choose k xs).map (a :: ·)

theorem mem_choose (k : Nat) (xs ys : List α) :
    ys ∈ choose k xs ↔ ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing k ys with
  | nil => cases k <;> cases ys <;> simp [choose]
  | cons x xs ih =>
    cases k with
    | zero => cases ys <;> simp [choose]
    | succ k =>
      simp only [choose, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨hs, hl⟩ | ⟨zs, ⟨hs,hl⟩, rfl⟩)
        · exact ⟨.inl hs, hl⟩
        · exact ⟨.inr ⟨_,rfl,hs⟩, by simp [hl]⟩
      · rintro ⟨hs | ⟨zs,rfl,hs⟩,hl⟩
        · exact .inl ⟨hs,hl⟩
        · exact .inr ⟨zs,⟨hs, by simpa using hl⟩,rfl⟩

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => factorial k * (k+1)

private theorem power_increment (n k : Nat) :
    n ^ (k+1) + n ^ k * (k+1) ≤ (n+1) ^ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ (n+1) (k+1), Nat.mul_succ]
    have h := Nat.mul_le_mul_right n ih
    rw [Nat.add_mul, Nat.mul_right_comm (n ^ k) (k+1), ← Nat.pow_succ, ← Nat.pow_succ] at h
    have le := Nat.pow_le_pow_left (Nat.le_succ n) (k + 1)
    simp only [Nat.succ_eq_add_one] at h le
    rw [Nat.mul_succ ((n+1) ^ (k+1)) n]
    omega

/-- Binomial bound without division, valid also for k > n. -/
theorem choose_bound (xs : List α) (k : Nat) :
    (choose k xs).length * factorial k ≤ xs.length ^ k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [choose, factorial]
  | cons x xs ih =>
    cases k with
    | zero => simp [choose, factorial]
    | succ k =>
      simp only [choose, List.length_cons, List.length_map, List.length_append, Nat.add_mul]
      apply Nat.le_trans _ (power_increment xs.length k)
      exact Nat.add_le_add (ih (k+1)) (by
        rw [factorial, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (ih k))

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let tail := subsets xs
    tail ++ tail.map (x :: ·)

theorem mem_subsets (xs ys : List α) : ys ∈ subsets xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    grind

theorem subsets_count (xs : List α) : (subsets xs).length = 2 ^ xs.length := by
  induction xs <;> simp_all [subsets, Nat.pow_succ, Nat.mul_two]

/-- For an undirected graph each unordered pair needs just one test. -/
def independent (edge : α → α → Bool) (xs : List α) : Bool :=
  (pairs xs).all fun (a,b) => !edge a b

theorem independent_spec (edge : α → α → Bool) (xs : List α) :
    independent edge xs = true ↔ ∀ a b, [a,b].Sublist xs → edge a b = false := by
  simp [independent, mem_pairs]

def hasIndependent (edge : α → α → Bool) (xs : List α) (k : Nat) : Bool :=
  (choose k xs).any (independent edge)

theorem hasIndependent_spec (edge : α → α → Bool) (xs : List α) (k : Nat) :
    hasIndependent edge xs k = true ↔
      ∃ ys, (ys.Sublist xs ∧ ys.length = k) ∧ independent edge ys = true := by
  simp [hasIndependent, mem_choose]

def independenceNumber (edge : α → α → Bool) (xs : List α) : Option Nat :=
  (((subsets xs).filter (independent edge)).map List.length).max?

theorem independenceNumber_spec (edge : α → α → Bool) (xs : List α) (k : Nat) :
    independenceNumber edge xs = some k ↔
      (∃ ys, (ys.Sublist xs ∧ independent edge ys = true) ∧ ys.length = k) ∧
      ∀ ys, ys.Sublist xs → independent edge ys = true → ys.length ≤ k := by
  simp [independenceNumber, List.max?_eq_some_iff, mem_subsets]
  grind




theorem fixed_pair_budget (xs : List α) (k : Nat) :
    (choose k xs).length * k^2 ≤ xs.length ^ k * k^2 := by
  have pos : 0 < factorial k := by
    induction k with
    | zero => decide
    | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos k)
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_mul_of_pos_right _ pos) (choose_bound xs k))

theorem all_pair_budget (xs : List α) :
    (subsets xs).length * xs.length^2 = xs.length^2 * 2^xs.length := by
  rw [subsets_count, Nat.mul_comm]

/-! ### Factorial search spaces

An ordering of the right side encodes a perfect matching for a fixed order
of the left side. For a tour, the same search is run on the remaining cities
after one start city has been fixed. -/

def insertAtEach (x : α) : List α → List (List α)
  | [] => [[x]]
  | a :: xs => (x :: a :: xs) :: (insertAtEach x xs).map (a :: ·)

theorem insertAtEach_count (x : α) (xs : List α) :
    (insertAtEach x xs).length = xs.length + 1 := by
  induction xs <;> simp_all [insertAtEach]

theorem insertAtEach_perm (x : α) (xs ys : List α)
    (h : ys ∈ insertAtEach x xs) : (x :: xs).Perm ys := by
  induction xs generalizing ys with
  | nil => simp [insertAtEach] at h; subst ys; exact .refl _
  | cons a xs ih =>
    simp only [insertAtEach, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨zs, hz, rfl⟩
    · exact .refl _
    · exact (List.Perm.swap _ _ _).trans ((ih _ hz).cons a)

theorem insertAtEach_split (x : α) (l r : List α) :
    (l ++ x :: r) ∈ insertAtEach x (l ++ r) := by
  induction l with
  | nil => cases r <;> simp [insertAtEach]
  | cons a l ih =>
    simp only [List.cons_append, insertAtEach, List.mem_cons, List.mem_map]
    exact .inr ⟨_, ih, rfl⟩

def orders : List α → List (List α)
  | [] => [[]]
  | a :: xs => (orders xs).flatMap (insertAtEach a)

theorem mem_orders (xs ys : List α) : ys ∈ orders xs ↔ xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [orders, List.mem_singleton]
    constructor
    · rintro rfl; exact .refl _
    · intro h; exact List.eq_nil_of_length_eq_zero h.length_eq.symm
  | cons x xs ih =>
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨zs,hz,h⟩
      exact ((ih _ |>.mp hz).cons x).trans (insertAtEach_perm x zs ys h)
    · intro h
      obtain ⟨l,r,rfl⟩ := List.append_of_mem (h.mem_iff.mp List.mem_cons_self)
      exact ⟨l ++ r, (ih _).mpr (h.trans List.perm_middle).cons_inv, insertAtEach_split x l r⟩

private theorem flatMap_count {β : Type} (f : α → List β) (xs : List α) (n : Nat)
    (h : ∀ a ∈ xs, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem orders_count (xs : List α) : (orders xs).length = factorial xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [orders, List.length_cons, factorial, ← ih]
    exact flatMap_count _ _ _ (fun ys h => by
      rw [insertAtEach_count, ((mem_orders _ _).mp h).length_eq])



/-! ### Binary search by probing a random-access input on [lo, hi) -/

def binary (a : Nat → Nat) (key : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0, _, _ => (false, 0)
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let v := a mid
      if v = key then (true, 1)
      else
        let result := if v < key then binary a key fuel (mid+1) hi
                      else binary a key fuel lo mid
        (result.1, result.2 + 1)
    else (false, 0)

/-- At most one probe per unit of fuel, and no loss of a possible index.
Monotonicity is required only inside the current search window. -/
theorem binary_spec (a : Nat → Nat) (key fuel lo hi : Nat)
    (sorted : ∀ i j, lo ≤ i → i ≤ j → j < hi → a i ≤ a j)
    (small : hi - lo < 2 ^ fuel) :
    ((binary a key fuel lo hi).1 = true ↔ ∃ i, lo ≤ i ∧ i < hi ∧ a i = key) ∧
    (binary a key fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    simp [binary]
    omega
  | succ fuel ih =>
    rw [binary]
    split
    · let m := (lo + hi) / 2
      have hm : lo ≤ m ∧ m < hi := by unfold m; omega
      rw [Nat.pow_succ] at small
      by_cases hit : a m = key
      · simp only [show a ((lo + hi) / 2) = key from hit, if_true]
        exact ⟨iff_of_true trivial ⟨m, hm.1, hm.2, hit⟩, Nat.succ_le_succ (Nat.zero_le _)⟩
      simp only [show a ((lo + hi) / 2) ≠ key from hit, if_false]
      by_cases less : a m < key
      · simp only [show a ((lo + hi) / 2) < key from less, if_true]
        have hr := ih (m+1) hi (fun i j h₁ h₂ h₃ => sorted i j (by omega) h₂ h₃)
          (by unfold m; omega)
        refine ⟨hr.1.trans ⟨?_, ?_⟩, Nat.succ_le_succ hr.2⟩
        · rintro ⟨i,hl,hh,hk⟩
          exact ⟨i, by omega, hh,hk⟩
        · rintro ⟨i,hl,hh,hk⟩
          refine ⟨i,?_,hh,hk⟩
          by_cases h : i ≤ m
          · have := sorted i m hl h hm.2
            omega
          · omega
      · simp only [show ¬ a ((lo + hi) / 2) < key from less, if_false]
        have hl := ih lo m (fun i j h₁ h₂ h₃ => sorted i j h₁ h₂ (by omega))
          (by unfold m; omega)
        refine ⟨hl.1.trans ⟨?_, ?_⟩, Nat.succ_le_succ hl.2⟩
        · rintro ⟨i,h₁,h₂,hk⟩
          exact ⟨i,h₁,by omega,hk⟩
        · rintro ⟨i,h₁,h₂,hk⟩
          refine ⟨i,h₁,?_,hk⟩
          by_cases h : m ≤ i
          · have := sorted m i hm.1 h h₂
            omega
          · omega
    · simp
      omega

theorem binary_log_bound (a : Nat → Nat) (key n : Nat)
    (sorted : ∀ i j, i ≤ j → j < n → a i ≤ a j) :
    let result := binary a key (n.log2+1) 0 n
    (result.1 = true ↔ ∃ i, i < n ∧ a i = key) ∧ result.2 ≤ n.log2+1 := by
  simpa using binary_spec a key (n.log2+1) 0 n
    (fun i j _ => sorted i j) (by simpa using (Nat.lt_log2_self (n := n)))

/-! ### (2.11) Sorting by a priority queue

The abstract interface tracks contents up to permutation, so repeated keys
are preserved. The cost counts calls to insert and extract, not their internals.
-/

structure Queue (State : Type) where
  empty : State
  insert : Nat → State → State
  extract : State → Option (Nat × State)
  contents : State → List Nat
  init : contents empty = []
  add : ∀ x q, (contents (insert x q)).Perm (x :: contents q)
  pop : ∀ q, contents q ≠ [] → ∃ x r, extract q = some (x,r) ∧
    (contents q).Perm (x :: contents r) ∧ ∀ y ∈ contents r, x ≤ y

namespace Queue

variable {State : Type} (Q : Queue State)

def fill : List Nat → State × Nat
  | [] => (Q.empty, 0)
  | x :: xs =>
    let tail := fill xs
    (Q.insert x tail.1, tail.2 + 1)

def drain : Nat → State → List Nat × Nat
  | 0, _ => ([], 0)
  | n+1, q =>
    match Q.extract q with
    | none => ([], 1)
    | some (x,r) =>
      let tail := drain n r
      (x :: tail.1, tail.2 + 1)

theorem fill_spec (xs : List Nat) :
    (Q.contents (Q.fill xs).1).Perm xs ∧ (Q.fill xs).2 = xs.length := by
  induction xs with
  | nil => simp [fill, Q.init]
  | cons x xs ih =>
    exact ⟨(Q.add x _).trans (ih.1.cons x), congrArg Nat.succ ih.2⟩

theorem drain_spec (n : Nat) (q : State) (h : (Q.contents q).length = n) :
    (Q.drain n q).1.Perm (Q.contents q) ∧
    (Q.drain n q).1.Pairwise (· ≤ ·) ∧ (Q.drain n q).2 = n := by
  induction n generalizing q with
  | zero => simp [drain, List.eq_nil_of_length_eq_zero h]
  | succ n ih =>
    obtain ⟨x, r, hx, hp, least⟩ := Q.pop q (by intro he; simp [he] at h)
    have ht := ih r (by simpa [hp.length_eq] using h)
    rw [drain, hx]
    exact ⟨(ht.1.cons x).trans hp.symm, List.pairwise_cons.mpr
      ⟨fun y hy => least y (ht.1.mem_iff.mp hy), ht.2.1⟩, congrArg Nat.succ ht.2.2⟩

def sort (xs : List Nat) : List Nat × Nat :=
  let build := Q.fill xs
  let output := Q.drain xs.length build.1
  (output.1, build.2 + output.2)

/-- (2.11) Exactly n insertions and n minimum extractions. -/
theorem sort_spec (xs : List Nat) :
    (Q.sort xs).1.Perm xs ∧ (Q.sort xs).1.Pairwise (· ≤ ·) ∧
    (Q.sort xs).2 = 2 * xs.length := by
  have build := Q.fill_spec xs
  have out := Q.drain_spec xs.length (Q.fill xs).1 build.1.length_eq
  exact ⟨out.1.trans build.1, out.2.1, by simp only [sort, build.2, out.2.2, Nat.two_mul]⟩

/-- A simple executable implementation with an unsorted list. -/
def unsorted : Queue (List Nat) where
  empty := []
  insert := List.cons
  extract q := q.min?.map (fun x => (x, q.erase x))
  contents := id
  init := rfl
  add _ _ := .refl _
  pop q h := by
    cases hm : q.min? with
    | none => exact (h (List.min?_eq_none_iff.mp hm)).elim
    | some x =>
      have least := List.min?_eq_some_iff.mp hm
      exact ⟨x, q.erase x, rfl, List.perm_cons_erase least.1,
        fun y hy => least.2 y (List.mem_of_mem_erase hy)⟩

end Queue
end Kleinberg.Survey


