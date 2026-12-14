import Std

/-!
# Binary heaps (Chapter 2, §2.5, pp. 59–65)

A store represents a one-based array whose live indices are 1 through n.
Elements carry identities independently of their keys. The cost counts
visited heap positions, including the final inspection. Each visit uses
boundedly many indexed operations and key comparisons in the array model.
-/

namespace Kleinberg.Heap

abbrev Store (α : Type) := Nat → α

variable {α β : Type} {n i j : Nat}

def write (a : Store α) (i : Nat) (x : α) : Store α :=
  fun k => if k = i then x else a k

def swap (a : Store α) (i j : Nat) : Store α :=
  fun k => if k = i then a j else if k = j then a i else a k

def items (n : Nat) (a : Store α) : List α := (List.range' 1 n).map a

private theorem front {xs : List Nat} (h : i ∈ xs) :
    ∃ ys, xs.Perm (i :: ys) := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem h
  exact ⟨as ++ bs, List.perm_middle⟩

/-- Transposing two live slots preserves every item, including multiplicities. -/
theorem swap_perm (a : Store α) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    (items n (swap a i j)).Perm (items n a) := by
  by_cases eq : i = j
  · subst j
    have e : swap a i i = a := by
      funext k
      by_cases h : k = i <;> simp [swap, h]
    rw [e]
  have mi : i ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨hi, by omega⟩
  have mj : j ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨hj, by omega⟩
  obtain ⟨ys, p⟩ := front mi
  have hjy := (List.mem_cons.mp (p.mem_iff.mp mj)).resolve_left (Ne.symm eq)
  obtain ⟨zs, q⟩ := front hjy
  have r := p.trans (q.cons i)
  have nd : (i :: j :: zs).Nodup := (List.nodup_range' (s := 1) (n := n)).perm r
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have rest : zs.map (swap a i j) = zs.map a := by
    apply List.map_congr_left
    intro k hk
    have ni : k ≠ i := fun e => nd.1.2 (e ▸ hk)
    have nj : k ≠ j := fun e => nd.2.1 (e ▸ hk)
    simp [swap, ni, nj]
  apply (r.map (swap a i j)).trans
  apply List.Perm.trans _ (r.map a).symm
  simp only [List.map_cons, rest]
  simpa [swap, Ne.symm eq] using List.Perm.swap (a i) (a j) (zs.map a)

theorem items_succ (n : Nat) (a : Store α) :
    items (n + 1) a = items n a ++ [a (n + 1)] := by
  simp [items, List.range'_1_concat, Nat.add_comm 1 n]

variable [LE β] (key : α → β)

/-- Every non-root slot has key at least that of its parent. -/
def Ordered (n : Nat) (keys : Store β) : Prop :=
  ∀ k, 1 < k → k ≤ n → keys (k / 2) ≤ keys k

def IsHeap (n : Nat) (a : Store α) : Prop := Ordered n (key ∘ a)

/-- The repair witness can be a key without any corresponding stored item. -/
def TooSmall (n : Nat) (a : Store α) (i : Nat) : Prop :=
  ∃ c, key (a i) ≤ c ∧ Ordered n (write (key ∘ a) i c)

def TooBig (n : Nat) (a : Store α) (i : Nat) : Prop :=
  ∃ c, c ≤ key (a i) ∧ Ordered n (write (key ∘ a) i c)

private theorem parent_le {a : Store α} {c : β}
    (h : Ordered n (write (key ∘ a) i c)) (hi : 1 < i) (hin : i ≤ n) :
    key (a (i / 2)) ≤ c := by
  have ne : i / 2 ≠ i := by omega
  simpa [write, ne] using h i hi hin

private theorem le_children {a : Store α} {c : β}
    (h : Ordered n (write (key ∘ a) i c)) (hj : 1 < j) (hjn : j ≤ n)
    (hp : j / 2 = i) : c ≤ key (a j) := by
  have ne : j ≠ i := by omega
  simpa [write, hp, ne] using h j hj hjn

private theorem change_witness {a : Store α} {b c : β}
    (h : Ordered n (write (key ∘ a) i c))
    (above : 1 < i → key (a (i / 2)) ≤ b)
    (below : ∀ j, 1 < j → j ≤ n → j / 2 = i → b ≤ key (a j)) :
    Ordered n (write (key ∘ a) i b) := by
  intro k hk hkn
  by_cases e : k = i
  · subst k
    have ne : i / 2 ≠ i := by omega
    simpa [write, ne] using above hk
  by_cases p : k / 2 = i
  · simpa [write, e, p] using below k hk hkn p
  simpa [write, e, p] using h k hk hkn

private theorem restore {a : Store α} {c : β}
    (h : Ordered n (write (key ∘ a) i c))
    (above : 1 < i → key (a (i / 2)) ≤ key (a i))
    (below : ∀ j, 1 < j → j ≤ n → j / 2 = i → key (a i) ≤ key (a j)) :
    IsHeap key n a := by
  have eq : write (key ∘ a) i (key (a i)) = key ∘ a := by
    funext k
    by_cases e : k = i <;> simp [write, e]
  have t := change_witness key h above below
  rw [eq] at t
  exact t

omit [LE β] in
private theorem swap_witness (a : Store α) (ne : i ≠ j) :
    write (key ∘ swap a i j) j (key (a j)) = write (key ∘ a) i (key (a j)) := by
  funext k
  by_cases e : k = i
  · simp [write, swap, e, ne]
  by_cases f : k = j <;> simp [write, swap, e, f]

variable [Std.IsLinearPreorder β]

/-- A nonempty heap's first entry minimizes the key. -/
theorem root_min {a : Store α} (h : IsHeap key n a) (hi : 1 ≤ i) (hin : i ≤ n) :
    key (a 1) ≤ key (a i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i = 1
    · subst i; exact Std.le_refl _
    exact Std.le_trans (ih (i / 2) (by omega) (by omega) (by omega)) (h i (by omega) hin)

theorem up_swap {a : Store α} (hi : 1 < i) (hin : i ≤ n) (h : TooSmall key n a i)
    (bad : ¬ key (a (i / 2)) ≤ key (a i)) :
    TooSmall key n (swap a i (i / 2)) (i / 2) := by
  have ne : i ≠ i / 2 := by omega
  obtain ⟨c, _, hc⟩ := h
  refine ⟨key (a (i / 2)), ?_, ?_⟩
  · simpa [swap, Ne.symm ne] using (Std.le_total.resolve_left bad)
  rw [swap_witness key a ne]
  exact change_witness key hc (fun _ => Std.le_refl _) fun _ hj hjn hp =>
    Std.le_trans (parent_le key hc hi hin) (le_children key hc hj hjn hp)

theorem down_swap {a : Store α} (hin : i ≤ n) (hj : 1 < j) (hjn : j ≤ n)
    (hp : j / 2 = i) (h : TooBig key n a i)
    (best : ∀ k, 1 < k → k ≤ n → k / 2 = i → key (a j) ≤ key (a k))
    (bad : ¬ key (a i) ≤ key (a j)) : TooBig key n (swap a i j) j := by
  have ne : i ≠ j := by omega
  obtain ⟨c, _, hc⟩ := h
  refine ⟨key (a j), ?_, ?_⟩
  · simpa [swap, Ne.symm ne] using (Std.le_total.resolve_left bad)
  rw [swap_witness key a ne]
  exact change_witness key hc (fun hi =>
    Std.le_trans (parent_le key hc hi hin) (le_children key hc hj hjn hp)) best

/-- The measured result records both the array and the number of visits. -/
structure Result (α : Type) where
  data : Store α
  visits : Nat

/-- A common loop for the two directions of repair. Each choice is either
a stopping test or the index to exchange with the damaged entry. -/
def sift (next : Store α → Nat → Option Nat) : Nat → Store α → Nat → Result α
  | 0, a, _ => ⟨a, 0⟩
  | fuel + 1, a, i =>
    match next a i with
    | none => ⟨a, 1⟩
    | some j =>
      let r := sift next fuel (swap a i j) j
      ⟨r.data, r.visits + 1⟩

structure Correct (n : Nat) (a : Store α) (r : Result α) (budget : Nat) : Prop where
  heap : IsHeap key n r.data
  perm : (items n r.data).Perm (items n a)
  bound : r.visits ≤ budget

omit [Std.IsLinearPreorder β] in
private theorem sift_correct (next : Store α → Nat → Option Nat)
    (rank : Nat → Nat) (damage : Store α → Nat → Prop)
    (step : ∀ a i, 1 ≤ i → i ≤ n → damage a i →
      match next a i with
      | none => IsHeap key n a
      | some j => 1 ≤ j ∧ j ≤ n ∧ rank j < rank i ∧ damage (swap a i j) j)
    (fuel : Nat) (a : Store α) (i : Nat) (hi : 1 ≤ i) (hin : i ≤ n)
    (h : damage a i) (enough : rank i < fuel) :
    Correct key n a (sift next fuel a i) (rank i + 1) := by
  induction fuel generalizing a i with
  | zero => omega
  | succ fuel ih =>
    have move := step a i hi hin h
    cases e : next a i with
    | none =>
      rw [e] at move
      rw [sift, e]
      exact ⟨move, .refl _, Nat.succ_le_succ (Nat.zero_le _)⟩
    | some j =>
      rw [e] at move
      obtain ⟨hj, hjn, dec, good⟩ := move
      have recOK := ih (swap a i j) j hj hjn good (by omega)
      rw [sift, e]
      exact ⟨recOK.heap, recOK.perm.trans (swap_perm a hi hin hj hjn),
        Nat.succ_le_succ (Nat.le_trans recOK.bound dec)⟩

private theorem log_mono (hi : 1 ≤ i) (hin : i ≤ n) : i.log2 ≤ n.log2 :=
  (Nat.le_log2 (by omega : n ≠ 0)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega : i ≠ 0)) hin)

variable [DecidableLE β]

def upChoice (a : Store α) (i : Nat) : Option Nat :=
  if 1 < i ∧ ¬ key (a (i / 2)) ≤ key (a i) then some (i / 2) else none

def heapifyUp (a : Store α) (i : Nat) : Result α :=
  sift (upChoice key) (i.log2 + 1) a i

/-- (2.12) An upward repair takes at most floor(log₂ i) + 1 visits. -/
theorem heapifyUp_correct (a : Store α) (hi : 1 ≤ i) (hin : i ≤ n)
    (h : TooSmall key n a i) :
    Correct key n a (heapifyUp key a i) (i.log2 + 1) := by
  refine sift_correct key (upChoice key) Nat.log2 (TooSmall key n) ?_
    (i.log2 + 1) a i hi hin h (Nat.lt_succ_self _)
  intro b k hk hkn hb
  by_cases bad : 1 < k ∧ ¬ key (b (k / 2)) ≤ key (b k)
  · simp only [upChoice, if_pos bad]
    have hd : k.log2 = (k / 2).log2 + 1 := by
      rw [Nat.log2_def k, if_pos (show 2 ≤ k from bad.1)]
    exact ⟨by omega, by omega, by omega, up_swap key bad.1 hkn hb bad.2⟩
  · simp only [upChoice, if_neg bad]
    obtain ⟨_, le, hc⟩ := hb
    exact restore key hc (fun h1 => Decidable.byContradiction fun wrong => bad ⟨h1, wrong⟩)
      fun _ h1 hn hp => Std.le_trans le (le_children key hc h1 hn hp)

/-- Called with a live left child. On a tie, choose the left one. -/
def smallerChild (n : Nat) (a : Store α) (i : Nat) : Nat :=
  if 2 * i < n ∧ ¬ key (a (2 * i)) ≤ key (a (2 * i + 1)) then 2 * i + 1 else 2 * i

theorem smallerChild_spec (a : Store α) (hi : 1 ≤ i) (left : 2 * i ≤ n) :
    let j := smallerChild key n a i
    1 < j ∧ j ≤ n ∧ j / 2 = i ∧
      ∀ k, 1 < k → k ≤ n → k / 2 = i → key (a j) ≤ key (a k) := by
  dsimp only [smallerChild]
  split
  · next h =>
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro k _ _ hp
    by_cases e : k = 2 * i
    · rw [e]; exact Std.le_total.resolve_left h.2
    rw [show k = 2 * i + 1 by omega]
    exact Std.le_refl _
  · next h =>
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro k _ hn hp
    by_cases e : k = 2 * i
    · rw [e]; exact Std.le_refl _
    rw [show k = 2 * i + 1 by omega]
    exact Decidable.byContradiction fun bad => h ⟨by omega, bad⟩

def downChoice (n : Nat) (a : Store α) (i : Nat) : Option Nat :=
  if 2 * i ≤ n ∧ ¬ key (a i) ≤ key (a (smallerChild key n a i)) then
    some (smallerChild key n a i)
  else none

def heapifyDown (n : Nat) (a : Store α) (i : Nat) : Result α :=
  sift (downChoice key n) (n.log2 - i.log2 + 1) a i

/-- (2.13) Every downward swap increases the depth by one. -/
theorem heapifyDown_correct (a : Store α) (hi : 1 ≤ i) (hin : i ≤ n)
    (h : TooBig key n a i) :
    Correct key n a (heapifyDown key n a i) (n.log2 - i.log2 + 1) := by
  refine sift_correct key (downChoice key n) (fun k => n.log2 - k.log2)
    (TooBig key n) ?_ (n.log2 - i.log2 + 1) a i hi hin h (Nat.lt_succ_self _)
  intro b k hk hkn hb
  by_cases bad : 2 * k ≤ n ∧ ¬ key (b k) ≤ key (b (smallerChild key n b k))
  · simp only [downChoice, if_pos bad]
    obtain ⟨hj, hjn, hp, best⟩ := smallerChild_spec key b hk bad.1
    have le := log_mono (by omega) hjn
    have hd : (smallerChild key n b k).log2 = k.log2 + 1 := by
      rw [Nat.log2_def, if_pos (show 2 ≤ smallerChild key n b k from hj), hp]
    exact ⟨by omega, hjn, by omega, down_swap key hkn hj hjn hp hb best bad.2⟩
  · simp only [downChoice, if_neg bad]
    obtain ⟨_, le, hc⟩ := hb
    apply restore key hc (fun h1 => Std.le_trans (parent_le key hc h1 hkn) le)
    intro l hl hln hp
    have left : 2 * k ≤ n := by omega
    obtain ⟨_, _, _, best⟩ := smallerChild_spec key b hk left
    exact Std.le_trans (Decidable.byContradiction fun wrong => bad ⟨left, wrong⟩)
      (best l hl hln hp)

/-- Append a new leaf before repairing upward. -/
def insert (n : Nat) (a : Store α) (x : α) : Result α :=
  heapifyUp key (write a (n + 1) x) (n + 1)

theorem insert_correct {a : Store α} (h : IsHeap key n a) (x : α) :
    let r := insert key n a x
    IsHeap key (n + 1) r.data ∧ (items (n + 1) r.data).Perm (items n a ++ [x]) ∧
      r.visits ≤ (n + 1).log2 + 1 := by
  let b := write a (n + 1) x
  have large : ∃ c, key x ≤ c ∧ key (a ((n + 1) / 2)) ≤ c := by
    rcases Std.le_total (a := key x) (b := key (a ((n + 1) / 2))) with le | le
    · exact ⟨_, le, Std.le_refl _⟩
    · exact ⟨_, Std.le_refl _, le⟩
  obtain ⟨c, hx, hp⟩ := large
  have small : TooSmall key (n + 1) b (n + 1) := by
    refine ⟨c, by simpa [b, write] using hx, ?_⟩
    intro k hk hkn
    have ne : k / 2 ≠ n + 1 := by omega
    by_cases e : k = n + 1
    · subst k
      simpa [b, write, ne] using hp
    simpa [b, write, e, ne] using h k hk (by omega)
  have old : items n b = items n a := by
    apply List.map_congr_left
    intro k hk
    have e : k ≠ n + 1 := by
      have := List.mem_range'_1.mp hk
      omega
    simp [b, write, e]
  have ok := heapifyUp_correct key b (by omega) (Nat.le_refl _) small
  have perm := ok.perm
  rw [items_succ n b, old, show b (n + 1) = x by simp [b, write]] at perm
  exact ⟨ok.heap, perm, ok.bound⟩

/-- This covers ChangeKey by replacing an item with its updated version. -/
def replaceAt (n : Nat) (a : Store α) (i : Nat) (x : α) : Result α :=
  if key x ≤ key (a i) then heapifyUp key (write a i x) i
  else heapifyDown key n (write a i x) i

theorem replaceAt_correct {a : Store α} (h : IsHeap key n a)
    (hi : 1 ≤ i) (hin : i ≤ n) (x : α) :
    Correct key n (write a i x) (replaceAt key n a i x) (n.log2 + 1) := by
  have old : Ordered n (write (key ∘ write a i x) i (key (a i))) := by
    have eq : write (key ∘ write a i x) i (key (a i)) = key ∘ a := by
      funext k
      by_cases e : k = i <;> simp [write, e]
    rw [eq]
    exact h
  unfold replaceAt
  split
  · next le =>
    have ok := heapifyUp_correct key (write a i x) hi hin ⟨_, by simpa [write] using le, old⟩
    exact ⟨ok.heap, ok.perm, Nat.le_trans ok.bound (Nat.succ_le_succ (log_mono hi hin))⟩
  · next gt =>
    have ok := heapifyDown_correct key (write a i x) hi hin
      ⟨_, by simpa [write] using (Std.le_total.resolve_left gt), old⟩
    exact ⟨ok.heap, ok.perm, Nat.le_trans ok.bound (Nat.succ_le_succ (Nat.sub_le _ _))⟩

/-- Remove the last slot, using its item to fill a hole when needed. -/
def delete (n : Nat) (a : Store α) (i : Nat) : Result α :=
  if i = n then ⟨a, 0⟩ else replaceAt key (n - 1) a i (a n)

theorem delete_correct {a : Store α} (h : IsHeap key n a)
    (hi : 1 ≤ i) (hin : i ≤ n) :
    let r := delete key n a i
    IsHeap key (n - 1) r.data ∧ (a i :: items (n - 1) r.data).Perm (items n a) ∧
      r.visits ≤ n.log2 + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have smaller : IsHeap key n a := fun k hk hkn => h k hk (by omega)
    simp only [delete, Nat.add_sub_cancel]
    split
    · next e =>
      subst i
      rw [items_succ n a]
      exact ⟨smaller, List.perm_append_comm (l₁ := [a (n + 1)]), Nat.zero_le _⟩
    · next e =>
      have ok := replaceAt_correct key smaller hi (by omega) (a (n + 1))
      have p := swap_perm a hi hin (by omega : 1 ≤ n + 1) (Nat.le_refl _)
      have old : items n (swap a i (n + 1)) = items n (write a i (a (n + 1))) := by
        apply List.map_congr_left
        intro k hk
        have ne : k ≠ n + 1 := by
          have := List.mem_range'_1.mp hk
          omega
        simp [swap, write, ne]
      rw [items_succ n (swap a i (n + 1)), old,
        show swap a i (n + 1) (n + 1) = a i by simp [swap, Ne.symm e]] at p
      refine ⟨ok.heap, (ok.perm.cons _).trans ?_,
        Nat.le_trans ok.bound (Nat.succ_le_succ (log_mono (by omega) (by omega)))⟩
      exact (List.perm_append_comm (l₁ := [a i])).trans p

/-- ExtractMin combines a root lookup with deletion at slot 1. -/
theorem extractMin_correct {a : Store α} (h : IsHeap key n a) (hne : 1 ≤ n) :
    let r := delete key n a 1
    (∀ i, 1 ≤ i → i ≤ n → key (a 1) ≤ key (a i)) ∧
    IsHeap key (n - 1) r.data ∧ (a 1 :: items (n - 1) r.data).Perm (items n a) ∧
      r.visits ≤ n.log2 + 1 :=
  ⟨fun _ hi hin => root_min key h hi hin, delete_correct key h (Nat.le_refl _) hne⟩

/-! ## Operations by identity (p. 65)

A name has position zero exactly when it is absent. Array slots and
the Position table are updated together, including on equal-key heaps.
-/

variable {Id : Type} (name : α → Id)

/-- The table is a partial inverse in both directions. -/
structure Indexed (n : Nat) (a : Store α) (p : Id → Nat) : Prop where
  locate : ∀ i, 1 ≤ i → i ≤ n → p (name (a i)) = i
  back : ∀ x, p x ≠ 0 → p x ≤ n ∧ name (a (p x)) = x

variable {a : Store α} {p : Id → Nat}

theorem indexed_empty (a : Store α) : Indexed name 0 a (fun _ => 0) :=
  ⟨fun _ hi hn => by omega, fun _ h => False.elim (h rfl)⟩

theorem Indexed.distinct (ok : Indexed name n a p)
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) (ne : i ≠ j) :
    name (a i) ≠ name (a j) := by
  intro eq
  have h := congrArg p eq
  rw [ok.locate i hi hin, ok.locate j hj hjn] at h
  exact ne h

theorem Indexed.agree {b : Store α} (ok : Indexed name n a p)
    (eq : ∀ i, 1 ≤ i → i ≤ n → name (b i) = name (a i)) : Indexed name n b p := by
  constructor
  · intro i hi hin
    rw [eq i hi hin, ok.locate i hi hin]
  · intro x hx
    obtain ⟨le, back⟩ := ok.back x hx
    exact ⟨le, (eq _ (by omega) le).trans back⟩

variable [DecidableEq Id]

def setPos (p : Id → Nat) (x : Id) (i : Nat) : Id → Nat :=
  fun y => if y = x then i else p y

/-- Two table writes accompany a transposition. -/
def exchanged (a : Store α) (p : Id → Nat) (i j : Nat) : Id → Nat :=
  setPos (setPos p (name (a i)) j) (name (a j)) i

theorem Indexed.exchange (ok : Indexed name n a p) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    Indexed name n (swap a i j) (exchanged name a p i j) := by
  by_cases same : i = j
  · subst j
    have e : swap a i i = a := by
      funext k
      by_cases h : k = i <;> simp [swap, h]
    have u : exchanged name a p i i = p := by
      funext x
      by_cases h : x = name (a i) <;> simp [exchanged, setPos, h, ok.locate i hi hin]
    rw [e, u]
    exact ok
  have different := ok.distinct name hi hin hj hjn same
  constructor
  · intro k hk hkn
    by_cases ki : k = i
    · simp [swap, ki, exchanged, setPos]
    by_cases kj : k = j
    · simp [swap, kj, Ne.symm same, exchanged, setPos, different]
    simp [swap, ki, kj, exchanged, setPos, ok.distinct name hk hkn hi hin ki,
      ok.distinct name hk hkn hj hjn kj, ok.locate k hk hkn]
  · intro x hx
    by_cases xj : x = name (a j)
    · simp [exchanged, setPos, xj, hin, swap]
    by_cases xi : x = name (a i)
    · simp [exchanged, setPos, xi, different, hjn, swap, Ne.symm same]
    simp only [exchanged, setPos, if_neg xi, if_neg xj] at hx ⊢
    obtain ⟨le, back⟩ := ok.back x hx
    have ni : p x ≠ i := fun e => xi (back.symm.trans (congrArg (name ∘ a) e))
    have nj : p x ≠ j := fun e => xj (back.symm.trans (congrArg (name ∘ a) e))
    exact ⟨le, by simpa [swap, ni, nj] using back⟩

theorem Indexed.append (ok : Indexed name n a p) (x : α) (fresh : p (name x) = 0) :
    Indexed name (n + 1) (write a (n + 1) x) (setPos p (name x) (n + 1)) := by
  constructor
  · intro k hk hkn
    by_cases last : k = n + 1
    · simp [write, setPos, last]
    have old := ok.locate k hk (by omega)
    have ne : name (a k) ≠ name x := by intro e; rw [e, fresh] at old; omega
    simp [write, setPos, last, ne, old]
  · intro y hy
    by_cases eq : y = name x
    · simp [setPos, write, eq]
    simp only [setPos, if_neg eq] at hy ⊢
    obtain ⟨le, back⟩ := ok.back y hy
    exact ⟨by omega, by simpa [write, show p y ≠ n + 1 by omega] using back⟩

theorem Indexed.shrink (ok : Indexed name n a p) (hn : 1 ≤ n) :
    Indexed name (n - 1) a (setPos p (name (a n)) 0) := by
  constructor
  · intro k hk hkn
    have ne := ok.distinct name hk (by omega) hn (Nat.le_refl _) (by omega)
    simp [setPos, ne, ok.locate k hk (by omega)]
  · intro x hx
    by_cases eq : x = name (a n)
    · simp [setPos, eq] at hx
    simp only [setPos, if_neg eq] at hx ⊢
    obtain ⟨le, back⟩ := ok.back x hx
    have ne : p x ≠ n := fun e => eq (back.symm.trans (congrArg (name ∘ a) e))
    exact ⟨by omega, back⟩

structure IndexedResult (α Id : Type) where
  result : Result α
  positions : Id → Nat
  writes : Nat

structure Tracks (n : Nat) (out : IndexedResult α Id) (plain : Result α) (extra : Nat) : Prop where
  same : out.result = plain
  indexed : Indexed name n out.result.data out.positions
  cost : out.writes ≤ extra + 2 * out.result.visits

def indexedSift (next : Store α → Nat → Option Nat) :
    Nat → Store α → Nat → (Id → Nat) → IndexedResult α Id
  | 0, a, _, p => ⟨⟨a, 0⟩, p, 0⟩
  | fuel + 1, a, i, p =>
    match next a i with
    | none => ⟨⟨a, 1⟩, p, 0⟩
    | some j =>
      let r := indexedSift next fuel (swap a i j) j (exchanged name a p i j)
      ⟨⟨r.result.data, r.result.visits + 1⟩, r.positions, r.writes + 2⟩

/-- Tracking names leaves the underlying computation unchanged. -/
theorem indexedSift_correct (next : Store α → Nat → Option Nat)
    (live : ∀ a i j, 1 ≤ i → i ≤ n → next a i = some j → 1 ≤ j ∧ j ≤ n)
    (fuel : Nat) (ok : Indexed name n a p) (hi : 1 ≤ i) (hin : i ≤ n) :
    Tracks name n (indexedSift name next fuel a i p) (sift next fuel a i) 0 := by
  induction fuel generalizing a i p with
  | zero => exact ⟨rfl, ok, Nat.zero_le _⟩
  | succ fuel ih =>
    cases e : next a i with
    | none =>
      rw [indexedSift, sift, e]
      exact ⟨rfl, ok, Nat.zero_le _⟩
    | some j =>
      obtain ⟨hj, hjn⟩ := live a i j hi hin e
      have recOK := ih (ok.exchange name hi hin hj hjn) hj hjn
      rw [indexedSift, sift, e]
      constructor
      · simp only [recOK.same]
      · exact recOK.indexed
      · simpa [Nat.mul_succ] using Nat.add_le_add_right recOK.cost 2

omit [Std.IsLinearPreorder β] in
private theorem up_live (a : Store α) (i j : Nat) (_ : 1 ≤ i) (hin : i ≤ n)
    (h : upChoice key a i = some j) : 1 ≤ j ∧ j ≤ n := by
  unfold upChoice at h
  split at h
  · injection h; omega
  · contradiction

private theorem down_live (a : Store α) (i j : Nat) (hi : 1 ≤ i) (_ : i ≤ n)
    (h : downChoice key n a i = some j) : 1 ≤ j ∧ j ≤ n := by
  unfold downChoice at h
  split at h
  · next bad =>
    obtain ⟨hj, hjn, _⟩ := smallerChild_spec key a hi bad.1
    injection h; omega
  · contradiction

def indexedReplace (n : Nat) (a : Store α) (i : Nat) (x : α) (p : Id → Nat) :
    IndexedResult α Id :=
  let b := write a i x
  if key x ≤ key (a i) then indexedSift name (upChoice key) (i.log2 + 1) b i p
  else indexedSift name (downChoice key n) (n.log2 - i.log2 + 1) b i p

private theorem indexedReplace_correct {x : α} (ok : Indexed name n (write a i x) p)
    (hi : 1 ≤ i) (hin : i ≤ n) :
    Tracks name n (indexedReplace key name n a i x p) (replaceAt key n a i x) 0 := by
  simp only [indexedReplace, replaceAt]
  split
  · exact indexedSift_correct name _ (up_live key) _ ok hi hin
  · exact indexedSift_correct name _ (down_live key) _ ok hi hin

omit [DecidableEq Id] in
private theorem track_bound {out : IndexedResult α Id} {plain : Result α} {extra budget : Nat}
    (track : Tracks name n out plain extra) (h : plain.visits ≤ budget) :
    out.writes ≤ extra + 2 * budget := by
  have cost := track.cost
  rw [track.same] at cost
  omega

def indexedInsert (n : Nat) (a : Store α) (p : Id → Nat) (x : α) : IndexedResult α Id :=
  let b := write a (n + 1) x
  let q := setPos p (name x) (n + 1)
  let r := indexedSift name (upChoice key) ((n + 1).log2 + 1) b (n + 1) q
  { r with writes := 1 + r.writes }

theorem indexedInsert_correct (heap : IsHeap key n a) (ok : Indexed name n a p)
    (x : α) (fresh : p (name x) = 0) :
    let r := indexedInsert key name n a p x
    Tracks name (n + 1) r (insert key n a x) 1 ∧ r.writes ≤ 1 + 2 * ((n + 1).log2 + 1) := by
  have t := indexedSift_correct name _ (up_live key) ((n+1).log2 + 1)
    (ok.append name x fresh) (by omega : 1 ≤ n+1) (Nat.le_refl _)
  have cost := t.cost
  rw [Nat.zero_add] at cost
  have track : Tracks name (n + 1) (indexedInsert key name n a p x) (insert key n a x) 1 :=
    ⟨t.same, t.indexed, Nat.add_le_add_left cost 1⟩
  exact ⟨track, track_bound name track (insert_correct key heap x).2.2⟩

/-- Look up the replacement by its unchanged identity, even when keys tie. -/
def changeByName (n : Nat) (a : Store α) (p : Id → Nat) (x : α) : IndexedResult α Id :=
  indexedReplace key name n a (p (name x)) x p

theorem changeByName_correct (heap : IsHeap key n a) (ok : Indexed name n a p)
    (x : α) (present : p (name x) ≠ 0) :
    let r := changeByName key name n a p x
    Tracks name n r (replaceAt key n a (p (name x)) x) 0 ∧ r.writes ≤ 2 * (n.log2 + 1) := by
  obtain ⟨le, back⟩ := ok.back _ present
  have changed : Indexed name n (write a (p (name x)) x) p := by
    apply ok.agree name
    intro k _ _
    by_cases e : k = p (name x) <;> simp [e, write, back]
  have track := indexedReplace_correct key name changed (by omega) le
  have bound := track_bound name track (replaceAt_correct key heap (by omega) le x).bound
  rw [Nat.zero_add] at bound
  exact ⟨track, bound⟩

/-- Exchange the requested item with the last one, clear its index, and
repair the remaining heap. The three initial writes are counted even if
the requested item was already last. -/
def deleteByName (n : Nat) (a : Store α) (p : Id → Nat) (x : Id) : IndexedResult α Id :=
  let i := p x
  let q := setPos (exchanged name a p i n) x 0
  if i = n then ⟨⟨a, 0⟩, q, 3⟩ else
    let r := indexedReplace key name (n - 1) a i (a n) q
    { r with writes := 3 + r.writes }

theorem deleteByName_correct (heap : IsHeap key n a) (ok : Indexed name n a p)
    (x : Id) (present : p x ≠ 0) :
    let r := deleteByName key name n a p x
    Tracks name (n - 1) r (delete key n a (p x)) 3 ∧ r.writes ≤ 3 + 2 * (n.log2 + 1) := by
  obtain ⟨le, back⟩ := ok.back _ present
  have removed := (ok.exchange name (by omega) le (by omega) (Nat.le_refl n)).shrink name (by omega)
  have last : name (swap a (p x) n n) = x := by
    by_cases e : n = p x
    · simp [swap, e, back]
    simp [swap, e, back]
  rw [last] at removed
  have track : Tracks name (n - 1) (deleteByName key name n a p x) (delete key n a (p x)) 3 := by
    simp only [deleteByName, delete]
    split
    · next e =>
      refine ⟨rfl, removed.agree name ?_, Nat.le_refl _⟩
      intro k _ hk
      simp [swap, show k ≠ p x by omega, show k ≠ n by omega]
    · next ne =>
      let q := setPos (exchanged name a p (p x) n) x 0
      have filled : Indexed name (n - 1) (write a (p x) (a n)) q := by
        apply removed.agree name
        intro k _ hk
        simp [swap, write, show k ≠ n by omega]
      have t := indexedReplace_correct key name filled (by omega) (by omega)
      have cost := t.cost
      rw [Nat.zero_add] at cost
      exact ⟨t.same, t.indexed, Nat.add_le_add_left cost 3⟩
  exact ⟨track, track_bound name track (delete_correct key heap (by omega) le).2.2⟩


omit [DecidableEq Id] in
theorem Indexed.unique (ok : Indexed name n a p) : ((items n a).map name).Nodup := by
  have eq : ((items n a).map name).map p = List.range' 1 n := by
    simp only [items, List.map_map]
    refine Eq.trans ?_ (List.map_id (l := List.range' 1 n))
    apply List.map_congr_left
    intro k hk
    have := List.mem_range'_1.mp hk
    exact ok.locate k (by omega) (by omega)
  have nd : (((items n a).map name).map p).Nodup := by
    rw [eq]
    exact List.nodup_range'
  exact List.Pairwise.of_map p (fun _ _ h e => h (congrArg p e)) nd

theorem deleted_absent (heap : IsHeap key n a) (ok : Indexed name n a p)
    (x : Id) (present : p x ≠ 0) : (deleteByName key name n a p x).positions x = 0 := by
  obtain ⟨le, back⟩ := ok.back _ present
  have track := (deleteByName_correct key name heap ok x present).1
  have perm := (delete_correct key heap (by omega) le).2.1
  rw [← track.same] at perm
  have nd := (ok.unique name).perm (perm.map name).symm
  rw [List.map_cons, back, List.nodup_cons] at nd
  apply Decidable.byContradiction
  intro ne
  obtain ⟨hle, hname⟩ := track.indexed.back x ne
  apply nd.1
  rw [items, List.map_map]
  apply List.mem_map.mpr
  exact ⟨_, List.mem_range'_1.mpr ⟨by omega, by omega⟩, hname⟩

end Kleinberg.Heap
