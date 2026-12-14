import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Huffman codes and data compression (Chapter 4, §4.8)

Represent each node by its path from the root, with false for left and true
for right. A finite alphabet is a finset, and only the codewords on it matter.
Weights may be counts or frequencies. When they sum to one, the weighted
path length is the average bits per letter. Optimality allows zero weights.
Strict positivity is needed to rule out unary nodes in *every* optimum.
-/

namespace Kleinberg.Greedy.Huffman

abbrev Word := List Bool
abbrev Code (α : Type) := α → Word
variable {α R : Type} {s : Finset α} {c : Code α} {x y : α}

/-- Equality is a prefix, so distinct letters also have distinct encodings. -/
def PrefixFree (s : Finset α) (c : Code α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, c x <+: c y → x = y

/-- A binary tree is represented by its prefix-closed set of paths. -/
structure Tree where
  node : Word → Prop
  closed : ∀ {p q : Word}, p <+: q → node q → node p

def Tree.Leaf (t : Tree) (p : Word) : Prop :=
  t.node p ∧ ∀ b : Bool, ¬ t.node (p ++ [b])

def Tree.Full (t : Tree) : Prop :=
  ∀ p : Word, ∀ b : Bool, t.node (p ++ [b]) → t.node (p ++ [!b])

theorem Tree.Leaf.terminal {t : Tree} {p q : Word} (h : t.Leaf p)
    (hq : t.node q) (pre : p <+: q) : p = q := by
  obtain ⟨suffix, rfl⟩ := pre
  cases suffix with
  | nil => simp
  | cons b rest =>
    exact False.elim (h.2 b (t.closed ⟨rest, by simp⟩ hq))

/-- (4.27) Distinct labels at distinct leaves give a prefix code. -/
theorem leaves_prefixFree (t : Tree) (leaves : ∀ x ∈ s, t.Leaf (c x))
    (distinct : ∀ x ∈ s, ∀ y ∈ s, c x = c y → x = y) : PrefixFree s c :=
  fun x hx y hy pre => distinct x hx y hy ((leaves x hx).terminal (leaves y hy).1 pre)

/-- The tree associated to an arbitrary code, including all ancestors. -/
def trie (s : Finset α) (c : Code α) : Tree where
  node p := ∃ x ∈ s, p <+: c x
  closed := by
    rintro p q hp ⟨x, hx, hq⟩
    exact ⟨x, hx, hp.trans hq⟩

theorem leaf_iff (h : PrefixFree s c) (p : Word) :
    (trie s c).Leaf p ↔ ∃ x ∈ s, c x = p := by
  constructor
  · intro l
    obtain ⟨x, hx, hp⟩ := l.1
    exact ⟨x, hx, (l.terminal ⟨x, hx, List.prefix_rfl⟩ hp).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx, List.prefix_rfl⟩, ?_⟩
    rintro b ⟨y, hy, pre⟩
    have e := h x hx y hy ((List.prefix_append _ [b]).trans pre)
    subst y
    simpa using pre.length_le

/-- The nonempty-codeword condition is automatic for alphabets of size ≥ 2. -/
theorem code_nonempty (h : PrefixFree s c) (many : 1 < s.card) (hx : x ∈ s) :
    c x ≠ [] := by
  obtain ⟨y, hy, ne⟩ := Finset.exists_mem_ne many x
  intro e
  exact ne (h x hx y hy (by rw [e]; exact List.nil_prefix)).symm

/-- Decoding is unambiguous: equal concatenations have equal source texts. -/
theorem unique_decoding (h : PrefixFree s c) (many : 1 < s.card)
    (xs ys : List α) (hx : ∀ x ∈ xs, x ∈ s) (hy : ∀ y ∈ ys, y ∈ s)
    (eq : xs.flatMap c = ys.flatMap c) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have ne := code_nonempty h many (hy y (by simp))
      simp [ne] at eq
  | cons x xs ih =>
    cases ys with
    | nil =>
      have ne := code_nonempty h many (hx x (by simp))
      simp [ne] at eq
    | cons y ys =>
      obtain ⟨mx, rx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨my, ry⟩ := List.forall_mem_cons.mp hy
      rw [List.flatMap_cons, List.flatMap_cons] at eq
      have pre : c x <+: c y ++ ys.flatMap c := ⟨xs.flatMap c, eq⟩
      have same : x = y := by
        rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append (c y) _) with p | p
        · exact h x mx y my p
        · exact (h y my x mx p).symm
      subst y
      rw [ih ys rx ry (List.append_cancel_left eq)]

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : α → R}

def cost (s : Finset α) (f : α → R) (c : Code α) : R :=
  ∑ x ∈ s, f x * (c x).length

def Optimal (s : Finset α) (f : α → R) (c : Code α) : Prop :=
  PrefixFree s c ∧ ∀ d, PrefixFree s d → cost s f c ≤ cost s f d

/-- Delete the one outgoing edge at p, everywhere below p. -/
def shorten (p w : Word) : Word :=
  if p <+: w then p ++ (w.drop p.length).tail else w

private theorem shortened {p : Word} {b : Bool} (unary : ¬ (trie s c).node (p ++ [!b]))
    (h : PrefixFree s c) (hasChild : (trie s c).node (p ++ [b]))
    (hx : x ∈ s) (pre : p <+: c x) :
    ∃ tail, c x = p ++ b :: tail ∧ shorten p (c x) = p ++ tail := by
  obtain ⟨tail, e⟩ := pre
  cases tail with
  | nil =>
    obtain ⟨y, hy, hp⟩ := hasChild
    simp only [List.append_nil] at e
    subst p
    have eq := h x hx y hy ((List.prefix_append _ [b]).trans hp)
    subst y
    simpa using hp.length_le
  | cons d rest =>
    have hd : d = b := by
      by_contra ne
      have de : d = !b := by cases b <;> cases d <;> simp_all
      exact unary ⟨x, hx, rest, by rw [← e, de]; simp⟩
    subst d
    refine ⟨rest, e.symm, ?_⟩
    rw [← e, shorten, if_pos (List.prefix_append _ _), List.drop_left]
    rfl

private theorem shorten_ok {p : Word} {b : Bool}
    (unary : ¬ (trie s c).node (p ++ [!b])) (h : PrefixFree s c)
    (hasChild : (trie s c).node (p ++ [b])) :
    PrefixFree s (shorten p ∘ c) ∧ (∀ x ∈ s, (shorten p (c x)).length ≤ (c x).length) ∧
      ∃ x ∈ s, (shorten p (c x)).length < (c x).length := by
  have cut := fun x hx hp => shortened unary h hasChild (x := x) hx hp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy pre
    simp only [Function.comp_apply] at pre
    by_cases px : p <+: c x
    · obtain ⟨u, ox, nx⟩ := cut x hx px
      rw [nx] at pre
      by_cases py : p <+: c y
      · obtain ⟨v, oy, ny⟩ := cut y hy py
        rw [ny, List.prefix_append_right_inj] at pre
        obtain ⟨r, hr⟩ := pre
        exact h x hx y hy ⟨r, by rw [ox, oy]; simp [hr]⟩
      rw [shorten, if_neg py] at pre
      exact False.elim (py ((List.prefix_append _ u).trans pre))
    rw [shorten, if_neg px] at pre
    by_cases py : p <+: c y
    · obtain ⟨v, _, ny⟩ := cut y hy py
      rw [ny] at pre
      rcases List.prefix_or_prefix_of_prefix pre (List.prefix_append p v) with a | a
      · exact h x hx y hy (a.trans py)
      · exact False.elim (px a)
    rw [shorten, if_neg py] at pre
    exact h x hx y hy pre
  · intro x hx
    by_cases px : p <+: c x
    · obtain ⟨u, ox, nx⟩ := cut x hx px
      rw [nx, ox]
      simp
    rw [shorten, if_neg px]
  · obtain ⟨x, hx, hp⟩ := hasChild
    obtain ⟨u, ox, nx⟩ := cut x hx ((List.prefix_append _ [b]).trans hp)
    exact ⟨x, hx, by rw [nx, ox]; simp⟩

/-- (4.28) Positive frequencies make every unary node strictly wasteful. -/
theorem optimal_full (pos : ∀ x ∈ s, 0 < f x) (h : Optimal s f c) : (trie s c).Full := by
  intro p b child
  by_contra unary
  obtain ⟨ok, le, x, hx, lt⟩ := shorten_ok unary h.1 child
  apply (h.2 _ ok).not_gt
  exact Finset.sum_lt_sum
    (fun z hz => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le z hz)) (pos z hz).le)
    ⟨x, hx, mul_lt_mul_of_pos_left (Nat.cast_lt.mpr lt) (pos x hx)⟩

/-- At zero frequencies some optima have unary nodes, but pruning still
yields a full competitor of no greater cost. -/
theorem full_competitor {c : Code α} (nn : ∀ x ∈ s, 0 ≤ f x) (h : PrefixFree s c) :
    ∃ d, PrefixFree s d ∧ (trie s d).Full ∧ cost s f d ≤ cost s f c := by
  by_cases full : (trie s c).Full
  · exact ⟨c, h, full, le_rfl⟩
  unfold Tree.Full at full
  push Not at full
  obtain ⟨p, b, child, unary⟩ := full
  obtain ⟨ok, le, lt⟩ := shorten_ok unary h child
  obtain ⟨d, hd, fd, bound⟩ := full_competitor nn ok
  exact ⟨d, hd, fd, bound.trans (Finset.sum_le_sum
    (fun z hz => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le z hz)) (nn z hz)))⟩
termination_by ∑ x ∈ s, (c x).length
decreasing_by exact Finset.sum_lt_sum le lt

variable [DecidableEq α]

def relabel (c : Code α) (x y : α) : Code α := c ∘ Equiv.swap x y

private theorem swap_mem (hx : x ∈ s) (hy : y ∈ s) {z : α} (hz : z ∈ s) :
    Equiv.swap x y z ∈ s := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem relabel_prefix (h : PrefixFree s c) (hx : x ∈ s) (hy : y ∈ s) :
    PrefixFree s (relabel c x y) :=
  fun _ ha _ hb p => (Equiv.swap x y).injective
    (h _ (swap_mem hx hy ha) _ (swap_mem hx hy hb) p)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem split_cost (f : α → R) (c : Code α)
    (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    cost s f c = f x * (c x).length + f y * (c y).length +
      cost ((s.erase y).erase x) f c := by
  unfold cost
  rw [← Finset.sum_erase_add _ _ hy, ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨ne, hx⟩)]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem exchange_delta (f : α → R) (c : Code α) (hx : x ∈ s) (hy : y ∈ s) :
    cost s f (relabel c x y) = cost s f c +
      (f x - f y) * ((c y).length - ((c x).length : R)) := by
  by_cases ne : x = y
  · subst y; simp [relabel]
  have rest : cost ((s.erase y).erase x) f (relabel c x y) =
      cost ((s.erase y).erase x) f c := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    obtain ⟨nx, hz⟩ := Finset.mem_erase.mp hz
    simp [relabel, Equiv.swap_apply_of_ne_of_ne nx (Finset.mem_erase.mp hz).1]
  rw [split_cost f _ hx hy ne, split_cost f c hx hy ne, rest]
  simp only [relabel, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- (4.29) A shorter codeword in an optimum cannot have lower frequency. -/
theorem depth_order (h : Optimal s f c) (hx : x ∈ s) (hy : y ∈ s)
    (short : (c x).length < (c y).length) : f y ≤ f x := by
  have bound := h.2 _ (relabel_prefix h.1 hx hy)
  rw [exchange_delta f c hx hy] at bound
  by_contra! less
  have neg := mul_neg_of_neg_of_pos (sub_neg.mpr less)
    (sub_pos.mpr (Nat.cast_lt (α := R) |>.mpr short))
  exact bound.not_gt (add_lt_of_neg_right _ neg)

private theorem swap_le (hx : x ∈ s) (hy : y ∈ s) (low : f x ≤ f y)
    (short : (c x).length ≤ (c y).length) : cost s f (relabel c x y) ≤ cost s f c := by
  rw [exchange_delta f c hx hy]
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low) (sub_nonneg.mpr (Nat.cast_le.mpr short)))

omit [DecidableEq α] in
/-- (4.30) In a full tree the sibling of a deepest leaf is a leaf. -/
theorem deepest_sibling (full : (trie s c).Full) (hx : x ∈ s)
    (deep : ∀ z ∈ s, (c z).length ≤ (c x).length)
    {p : Word} {b : Bool} (path : c x = p ++ [b]) :
    ∃ y ∈ s, c y = p ++ [!b] := by
  obtain ⟨y, hy, pre⟩ := full p b ⟨x, hx, by rw [path]⟩
  exact ⟨y, hy, (pre.eq_of_length_le (by simpa [path] using deep y hy)).symm⟩

def Siblings (c : Code α) (x y : α) : Prop :=
  ∃ (p : Word) (b : Bool), c x = p ++ [b] ∧ c y = p ++ [!b]

structure Lowest (s : Finset α) (f : α → R) (x y : α) : Prop where
  left : x ∈ s
  right : y ∈ s
  ne : x ≠ y
  first : ∀ z ∈ s, f x ≤ f z
  second : ∀ z ∈ s, z ≠ x → f y ≤ f z

omit [CommRing R] [IsStrictOrderedRing R] in
theorem lowest_exists (f : α → R) (many : 1 < s.card) : ∃ x y, Lowest s f x y := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image f (Finset.card_pos.mp (by omega))
  obtain ⟨z, hz, ne⟩ := Finset.exists_mem_ne many x
  obtain ⟨y, hy, hnext⟩ := (s.erase x).exists_min_image f ⟨z, Finset.mem_erase.mpr ⟨ne, hz⟩⟩
  obtain ⟨ne', hy⟩ := Finset.mem_erase.mp hy
  exact ⟨x, y, hx, hy, ne'.symm, hmin, fun _ hw nw => hnext _ (Finset.mem_erase.mpr ⟨nw, hw⟩)⟩

/-- The exchange argument works against every competitor, before we have
proved even the existence of an optimal code. Ties are arbitrary. -/
theorem make_siblings (nn : ∀ z ∈ s, 0 ≤ f z) (low : Lowest s f x y) (h : PrefixFree s c) :
    ∃ d, PrefixFree s d ∧ Siblings d x y ∧ cost s f d ≤ cost s f c := by
  obtain ⟨a, ha, full, le⟩ := full_competitor nn h
  obtain ⟨u, hu, deepest⟩ := s.exists_max_image (fun z => (a z).length) ⟨x, low.left⟩
  have many := Finset.one_lt_card.mpr ⟨x, low.left, y, low.right, low.ne⟩
  obtain empty | ⟨p, b, path⟩ := List.eq_nil_or_concat (a u)
  · exact False.elim (code_nonempty ha many hu empty)
  rw [List.concat_eq_append] at path
  obtain ⟨v, hv, pair⟩ := deepest_sibling full hu deepest path
  let d := relabel a x u
  let w := Equiv.swap x u v
  have hw : w ∈ s := swap_mem low.left hu hv
  have first : d x = p ++ [b] := by simp [d, relabel, path]
  have second : d w = p ++ [!b] := by simp [d, relabel, w, pair]
  have ne : w ≠ x := by
    intro eq
    rw [eq, first] at second
    cases b <;> simp at second
  have le₁ : cost s f d ≤ cost s f a :=
    swap_le low.left hu (low.first u hu) (deepest _ low.left)
  have short : (d y).length ≤ (d w).length := by
    have bd := deepest _ (swap_mem low.left hu low.right)
    rw [second]
    simpa [d, relabel, path] using bd
  have le₂ := swap_le low.right hw (low.second w hw ne) short
  refine ⟨relabel d y w, relabel_prefix (relabel_prefix ha low.left hu) low.right hw,
    ⟨p, b, ?_, ?_⟩, le₂.trans (le₁.trans le)⟩
  · exact (congrArg d (Equiv.swap_apply_of_ne_of_ne low.ne ne.symm)).trans first
  · exact (congrArg d (Equiv.swap_apply_left y w)).trans second


/-- Keep the name x for the merged letter and remove y from the alphabet. -/
def combine (f : α → R) (x y : α) : α → R :=
  fun z => if z = x then f x + f y else f z

def Opens (a c : Code α) (x y : α) : Prop :=
  ∃ b : Bool, c x = a x ++ [b] ∧ c y = a x ++ [!b] ∧ ∀ z, z ≠ x → z ≠ y → c z = a z

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- (4.32) Expanding the merged letter adds exactly its combined weight. -/
theorem merge_cost {a : Code α} (e : Opens a c x y) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (f : α → R) : cost s f c = cost (s.erase y) (combine f x y) a + (f x + f y) := by
  obtain ⟨b, ex, ey, rest⟩ := e
  have eq : cost ((s.erase y).erase x) f c =
      cost ((s.erase y).erase x) (combine f x y) a := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    obtain ⟨nx, hz⟩ := Finset.mem_erase.mp hz
    rw [rest z nx (Finset.mem_erase.mp hz).1, combine, if_neg nx]
  rw [split_cost f c hx hy ne, ex, ey, eq]
  unfold cost
  rw [← Finset.sum_erase_add (s.erase y) _ (Finset.mem_erase.mpr ⟨ne, hx⟩)]
  simp [combine]
  ring

theorem contract {a : Code α} (e : Opens a c x y) (hx : x ∈ s) (hy : y ∈ s)
    (h : PrefixFree s c) : PrefixFree (s.erase y) a := by
  obtain ⟨b, ex, ey, rest⟩ := e
  intro u hu v hv pre
  obtain ⟨uy, hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨vy, hv⟩ := Finset.mem_erase.mp hv
  by_cases ux : u = x
  · subst u
    by_cases vx : v = x
    · exact vx.symm
    rw [← rest _ vx vy] at pre
    obtain ⟨t, et⟩ := pre
    cases t with
    | nil =>
      simp only [List.append_nil] at et
      exact (h v hv x hx (by rw [ex, et]; exact List.prefix_append _ _)).symm
    | cons d t =>
      by_cases db : d = b
      · exact h x hx v hv ⟨t, by rw [ex, ← et, db]; simp⟩
      have nd : d = !b := by cases b <;> cases d <;> simp_all
      exact False.elim (vy (h y hy v hv ⟨t, by rw [ey, ← et, nd]; simp⟩).symm)
  rw [← rest _ ux uy] at pre
  by_cases vx : v = x
  · subst v
    exact h u hu x hx (by rw [ex]; exact pre.trans (List.prefix_append _ _))
  rw [← rest _ vx vy] at pre
  exact h u hu v hv pre

def expand (a : Code α) (x y : α) : Code α :=
  fun z => if z = x then a x ++ [false] else if z = y then a x ++ [true] else a z

theorem expand_opens (a : Code α) (ne : x ≠ y) : Opens a (expand a x y) x y :=
  ⟨false, by simp [expand], by simp [expand, ne.symm], fun _ nx ny => by simp [expand, nx, ny]⟩

theorem expand_prefix {a : Code α} (hx : x ∈ s) (ne : x ≠ y)
    (h : PrefixFree (s.erase y) a) : PrefixFree s (expand a x y) := by
  let parent := fun z => if z = y then x else z
  have mem (z) (hz : z ∈ s) : parent z ∈ s.erase y := by
    by_cases zy : z = y <;> simp [parent, zy, ne, hx, hz]
  have pre (z) : a (parent z) <+: expand a x y z := by
    by_cases zx : z = x
    · simp [parent, zx, expand]
    by_cases zy : z = y
    · simp [parent, expand, zy, ne.symm]
    simp [parent, expand, zx, zy]
  intro u hu v hv p
  have eq : parent u = parent v := by
    rcases List.prefix_or_prefix_of_prefix ((pre u).trans p) (pre v) with e | e
    · exact h _ (mem _ hu) _ (mem _ hv) e
    · exact (h _ (mem _ hv) _ (mem _ hu) e).symm
  by_cases uy : u = y <;> by_cases vy : v = y <;> simp only [parent, uy, vy, if_true, if_false] at eq
  · exact uy.trans vy.symm
  · have vx : v = x := eq.symm
    have := p.eq_of_length (by simp [expand, uy, vx, ne.symm])
    simp [expand, uy, vx, ne.symm] at this
  · have ux : u = x := eq
    have := p.eq_of_length (by simp [expand, ux, vy, ne.symm])
    simp [expand, ux, vy, ne.symm] at this
  · exact eq

/-- A complete run of Huffman's algorithm, with all possible ways of
breaking ties. The singleton base case assigns the empty word, so the
first two-letter expansion assigns the one-bit words 0 and 1. -/
inductive Run : Finset α → (α → R) → Code α → Prop where
  | one {x : α} {f} : Run {x} f (fun _ => [])
  | merge {s f x y a} : Lowest s f x y → Run (s.erase y) (combine f x y) a →
      Run s f (expand a x y)

omit [IsStrictOrderedRing R] in
theorem run_exists (s : Finset α) (f : α → R) (ne : s.Nonempty) : ∃ c, Run s f c := by
  by_cases many : 1 < s.card
  · obtain ⟨x, y, low⟩ := lowest_exists f many
    obtain ⟨a, ha⟩ := run_exists (s.erase y) (combine f x y)
      ⟨x, Finset.mem_erase.mpr ⟨low.ne, low.left⟩⟩
    exact ⟨_, .merge low ha⟩
  have one : s.card = 1 := by have := Finset.card_pos.mpr ne; omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp one
  exact ⟨_, .one⟩
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem low.right

/-- (4.33) Every run minimizes weighted length among *all* prefix codes. -/
theorem run_optimal (r : Run s f c) (nn : ∀ z ∈ s, 0 ≤ f z) : Optimal s f c := by
  induction r with
  | @one x f =>
    refine ⟨by intro u hu v hv _; simp_all, ?_⟩
    intro d _
    simpa [cost] using mul_nonneg (nn x (by simp)) (Nat.cast_nonneg (α := R) (d x).length)
  | @merge s f x y a low _ ih =>
    have merged : ∀ z ∈ s.erase y, 0 ≤ combine f x y z := by
      intro z hz
      unfold combine
      split
      · exact add_nonneg (nn x low.left) (nn y low.right)
      · exact nn z (Finset.mem_erase.mp hz).2
    have opt := ih merged
    refine ⟨expand_prefix low.left low.ne opt.1, ?_⟩
    intro d hd
    obtain ⟨e, he, ⟨p, b, px, py⟩, le⟩ := make_siblings nn low hd
    let smaller := Function.update e x p
    have op : Opens smaller e x y :=
      ⟨b, by simp [smaller, px], by simp [smaller, py],
       fun z zx _ => by simp [smaller, zx]⟩
    have bound := opt.2 smaller (contract op low.left low.right he)
    apply le_trans _ le
    rw [merge_cost (expand_opens a low.ne) low.left low.right low.ne,
      merge_cost op low.left low.right low.ne]
    exact add_le_add_right bound _

/-- (4.31) Any chosen pair of two least frequent symbols can be siblings
in an optimal tree, even when there are ties. -/
theorem optimal_siblings (nn : ∀ z ∈ s, 0 ≤ f z) (low : Lowest s f x y) :
    ∃ c, Optimal s f c ∧ Siblings c x y := by
  obtain ⟨a, r⟩ := run_exists (s.erase y) (combine f x y)
    ⟨x, Finset.mem_erase.mpr ⟨low.ne, low.left⟩⟩
  obtain ⟨b, ex, ey, _⟩ := expand_opens a low.ne
  exact ⟨_, run_optimal (.merge low r) nn, a x, b, ex, ey⟩

end Kleinberg.Greedy.Huffman
