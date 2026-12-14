import Std

/-!
# Chapter 2, Exercises 6–8

Costs count unit-time operations on integers. For nonnegative integer
functions, the little-o condition is expressed with integer multipliers.
-/

namespace Kleinberg.Exercises2

def Smaller (f g : Nat → Nat) : Prop :=
  ∀ C : Nat, 0 < C → ∃ N, ∀ n ≥ N, C * f n < g n

def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

theorem twice_triangle (n : Nat) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triangle]; grind

namespace Sums

/-- An inclusive sum from slot i to slot i + d in a one-based array. -/
def interval (a : Nat → Int) (i : Nat) : Nat → Int
  | 0 => a i
  | d + 1 => interval a i d + a (i + d + 1)

/-- Produce a row by extending a running total once per output. -/
def extend (a : Nat → Int) (i : Nat) (acc : Int) : Nat → List Int
  | 0 => []
  | r + 1 =>
    let next := acc + a (i + 1)
    next :: extend a (i + 1) next r

/-- Only defined entries are stored. Row i contains columns i+1 through n. -/
def table (a : Nat → Int) (n : Nat) : List (List Int) :=
  (List.range' 1 n).map fun i => extend a i (a i) (n - i)

theorem extend_spec (a : Nat → Int) (i t r : Nat) :
    extend a (i + t) (interval a i t) r =
      (List.range' (t + 1) r).map (interval a i) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [extend]
    change interval a i (t + 1) :: extend a (i + (t + 1)) (interval a i (t + 1)) r = _
    rw [ih]
    rfl

theorem table_entry (a : Nat → Int) {i j n : Nat} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    ((table a n)[i - 1]?.bind fun row => row[j - i - 1]?) = some (interval a i (j - i)) := by
  rw [table, List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Nat.one_mul, show 1 + (i - 1) = i by omega, Option.map_some, Option.bind_some]
  rw [show extend a i (a i) (n - i) = _ from extend_spec a i 0 (n - i),
      List.getElem?_map, List.getElem?_range' (by omega)]
  simp [show 1 + (j - i - 1) = j - i by omega]

/-- With n columns still available after the current diagonal cell, the
naive row adds 1 + … + n times. The running row adds exactly n times. -/
def naiveAdds : Nat → Nat
  | 0 => 0
  | n + 1 => naiveAdds n + triangle n

def fastAdds : Nat → Nat
  | 0 => 0
  | n + 1 => fastAdds n + n

theorem naive_exact (n : Nat) : 6 * naiveAdds n + n = n ^ 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [naiveAdds]; have := twice_triangle n; grind

theorem fast_exact (n : Nat) : 2 * fastAdds n + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fastAdds]; grind

/-- Exercises 6(a,b,c). Explicit constants for both tight bounds. -/
theorem tight_bounds {n : Nat} (hn : 2 ≤ n) :
    (naiveAdds n ≤ n ^ 3 ∧ n ^ 3 ≤ 12 * naiveAdds n) ∧
    (fastAdds n ≤ n ^ 2 ∧ n ^ 2 ≤ 4 * fastAdds n) := by
  have sq : 2 * n ≤ n ^ 2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right n hn
  have cube : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have := naive_exact n
  have := fast_exact n
  omega

theorem quadratic_smaller : Smaller (fun n => n ^ 2) (fun n => n ^ 3) := by
  intro C hC
  refine ⟨C + 1, fun n hn => ?_⟩
  change C * n ^ 2 < n ^ (2 + 1)
  rw [Nat.pow_succ _ 2, Nat.mul_comm C]
  exact Nat.mul_lt_mul_of_pos_left hn (Nat.pow_pos (by omega))

theorem fast_smaller : Smaller fastAdds naiveAdds := by
  intro C hC
  obtain ⟨N, hN⟩ := quadratic_smaller (12 * C) (by omega)
  refine ⟨max N 2, fun n hn => ?_⟩
  obtain ⟨⟨_, upper⟩, lower, _⟩ := tight_bounds (n := n) (by omega)
  have lt := hN n (by omega)
  have bound := Nat.mul_le_mul_left (12 * C) lower
  simp only [Nat.mul_assoc] at bound
  simp only [Nat.mul_assoc] at lt
  omega

end Sums

namespace Songs

/-- The newest line and latest verse come first. -/
abbrev Script (Word : Type) := List (List Word)
variable {Word : Type}

def verses : Script Word → List (Script Word)
  | [] => []
  | line :: older => (line :: older) :: verses older

def encode (song : List (Script Word)) : Script Word := song.headD []

theorem recover (s : Script Word) : encode (verses s) = s := by cases s <;> rfl

def words : Script Word → Nat
  | [] => 0
  | x :: xs => x.length + words xs

def sung (s : Script Word) : Nat := ((verses s).map words).sum

theorem sung_step (x : List Word) (xs : Script Word) :
    sung (x :: xs) = words (x :: xs) + sung xs := by simp [sung, verses]

def Bounded (c : Nat) (s : Script Word) : Prop :=
  ∀ line ∈ s, 1 ≤ line.length ∧ line.length ≤ c

theorem size_bounds {c : Nat} {s : Script Word} (h : Bounded c s) :
    (s.length ≤ words s ∧ words s ≤ c * s.length) ∧
    (triangle s.length ≤ sung s ∧ sung s ≤ c * triangle s.length) := by
  induction s with
  | nil => simp [words, sung, verses, triangle]
  | cons x xs ih =>
    obtain ⟨⟨lo, hi⟩, rest⟩ := (List.forall_mem_cons.mp h)
    obtain ⟨⟨wl, wu⟩, sl, su⟩ := ih rest
    rw [List.length_cons, sung_step, words, triangle, Nat.mul_succ, Nat.mul_add, Nat.mul_succ]
    omega

/-- Exercise 7. A script containing each new line once occupies Θ(√n)
words for fixed c, stated without rounding or real square roots. -/
theorem square_bounds {c : Nat} {s : Script Word} (h : Bounded c s) :
    sung s ≤ c * (words s) ^ 2 ∧ (words s) ^ 2 ≤ 2 * c ^ 2 * sung s := by
  obtain ⟨⟨wl, wu⟩, sl, su⟩ := size_bounds h
  have tri := twice_triangle s.length
  have sq := Nat.mul_le_mul (Nat.le_refl s.length) (Nat.le_succ s.length)
  have upper : triangle s.length ≤ s.length ^ 2 := by
    have le : s.length ≤ s.length ^ 2 := by
      cases s.length with
      | zero => exact Nat.zero_le _
      | succ n => simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 2)
    rw [Nat.mul_succ] at tri
    rw [Nat.pow_two] at le ⊢
    omega
  constructor
  · exact Nat.le_trans su (Nat.mul_le_mul_left c (Nat.le_trans upper (Nat.pow_le_pow_left wl _)))
  calc
    _ ≤ (c * s.length) ^ 2 := Nat.pow_le_pow_left wu _
    _ = c ^ 2 * (s.length * s.length) := by rw [Nat.mul_pow, Nat.pow_two s.length]
    _ ≤ c ^ 2 * (2 * sung s) := Nat.mul_le_mul_left _ (Nat.le_trans sq (by rw [← tri]; omega))
    _ = _ := by grind


/- A worst-case lower bound for any lossless binary transmission.
There are 2^m songs with m one-word binary lines, but fewer than 2^m
bit strings of length strictly less than m. -/

private def bitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
    (bitStrings m).map (false :: ·) ++ (bitStrings m).map (true :: ·)

private theorem distinct_image {X Y : Type} {l : List X} {f : X → Y}
    (nd : l.Nodup) (inj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.Pairwise.map f (fun x y ne eq => ne (inj x y eq)) nd

private theorem bitStrings_spec (m : Nat) :
    (bitStrings m).Nodup ∧ (bitStrings m).length = 2^m ∧
      ∀ xs ∈ bitStrings m, xs.length = m := by
  induction m with
  | zero => simp [bitStrings]
  | succ m ih =>
    obtain ⟨nd, len, size⟩ := ih
    rw [bitStrings]
    refine ⟨List.nodup_append.mpr ⟨distinct_image nd ?_, distinct_image nd ?_, ?_⟩, ?_, ?_⟩
    · simp
    · simp
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp
    · simp [len, Nat.pow_succ, Nat.mul_two]
    · intro xs hx
      rcases List.mem_append.mp hx with left | right
      · obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp left
        simp [size ys hy]
      · obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp right
        simp [size ys hy]

/-- Add a leading 1 to distinguish encodings with different lengths. -/
private def index : List Bool → Nat
  | [] => 1
  | false :: xs => 2 * index xs
  | true :: xs => 2 * index xs + 1

private theorem index_bound (xs : List Bool) :
    0 < index xs ∧ index xs < 2^(xs.length + 1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> rw [index, List.length_cons, Nat.pow_succ _ (xs.length + 1)] <;> omega

private theorem index_injective (xs ys : List Bool) (e : index xs = index ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => have := index_bound ys; cases b <;> simp only [index] at e <;> omega
  | cons a xs ih =>
    cases ys with
    | nil => have := index_bound xs; cases a <;> simp only [index] at e <;> omega
    | cons b ys =>
      cases a <;> cases b <;> simp only [index] at e
      · rw [ih ys (by omega)]
      · omega
      · omega
      · rw [ih ys (by omega)]

private theorem count_distinct {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem (sub x (by simp))
    have less : xs.length ≤ (as ++ bs).length := by
      apply ih nd
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      simpa [ne] using sub y (List.mem_cons_of_mem _ hy)
    simp only [List.length_append, List.length_cons] at less ⊢
    omega

private def binaryScript (xs : List Bool) : Script Bool := xs.map (fun b => [b])

private theorem flatten_binary (xs : List Bool) : (binaryScript xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [binaryScript] at ih ⊢; exact ih

/-- At every triangular length m(m+1)/2, some song requires at least
m bits even if an arbitrary lossless coding scheme is allowed. -/
theorem binary_lower_bound (m : Nat) (code : List (Script Bool) → List Bool)
    (decode : List Bool → List (Script Bool))
    (lossless : ∀ s, decode (code (verses s)) = verses s) :
    ∃ s, Bounded 1 s ∧ sung s = triangle m ∧ m ≤ (code (verses s)).length := by
  obtain ⟨nd, len, size⟩ := bitStrings_spec m
  let f := fun xs => index (code (verses (binaryScript xs)))
  have inj : ∀ xs ys, f xs = f ys → xs = ys := by
    intro xs ys h
    have e := congrArg decode (index_injective _ _ h)
    rw [lossless, lossless] at e
    have eq := congrArg encode e
    rw [recover, recover] at eq
    simpa only [flatten_binary] using congrArg List.flatten eq
  apply Classical.byContradiction
  intro small
  have sub : ∀ i ∈ (bitStrings m).map f, i ∈ List.range' 1 (2^m - 1) := by
    intro i hi
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hi
    have bound : Bounded 1 (binaryScript xs) := by
      intro line hline
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hline
      simp
    have same : sung (binaryScript xs) = triangle m := by
      have hs := (size_bounds bound).2
      have sz : (binaryScript xs).length = m := by simp [binaryScript, size xs hx]
      rw [sz, Nat.one_mul] at hs
      exact Nat.le_antisymm hs.2 hs.1
    have short : (code (verses (binaryScript xs))).length < m :=
      Nat.lt_of_not_ge (fun ge => small ⟨_, bound, same, ge⟩)
    obtain ⟨pos, lt⟩ := index_bound (code (verses (binaryScript xs)))
    have upper := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 2 > 0) short)
    rw [List.mem_range'_1]
    unfold f
    omega
  have h := count_distinct (distinct_image nd inj) sub
  simp only [List.length_map, len, List.length_range'] at h
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  omega

end Songs

namespace Jars

/-- Number of consecutive possible answers distinguishable using d drops
and k jars. The range of answers includes zero, so an n-rung ladder needs
capacity n+1. A break and a safe landing lead to disjoint subintervals. -/
def capacity : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d + 1, k + 1 => capacity d k + capacity d (k + 1)

theorem capacity_pos (d k : Nat) : 0 < capacity d k := by
  induction d generalizing k with
  | zero => simp [capacity]
  | succ d ih =>
    cases k with
    | zero => simp [capacity]
    | succ k => rw [capacity]; have := ih k; omega

theorem capacity_mono {d e : Nat} (h : d ≤ e) (k : Nat) :
    capacity d k ≤ capacity e k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    cases k with
    | zero => cases d <;> simp [capacity]
    | succ k => rw [capacity]; omega

/-- A decision tree specifies the next drop independently of its outcome. -/
inductive Plan where
  | answer (rung : Nat)
  | test (rung : Nat) (broken safe : Plan)

def Plan.run (safe : Nat → Bool) : Plan → Nat
  | .answer r => r
  | .test r left right => if safe r then right.run safe else left.run safe

/-- Valid d k lo width t means t distinguishes [lo,lo+width) using at
most d drops and k jars. Every drop splits the remaining possibilities
into two nonempty intervals and consumes a jar only on a break. -/
inductive Valid : Nat → Nat → Nat → Nat → Plan → Prop where
  | leaf {d k lo} : Valid d k lo 1 (.answer lo)
  | split {d k lo a b left right} :
    0 < a → 0 < b → Valid d k lo a left → Valid d (k+1) (lo+a) b right →
    Valid (d+1) (k+1) lo (a+b) (.test (lo+a) left right)

theorem Valid.correct {d k lo width : Nat} {t : Plan} (h : Valid d k lo width t)
    {r : Nat} (low : lo ≤ r) (high : r < lo + width)
    (safe : Nat → Bool) (oracle : ∀ i, safe i = true ↔ i ≤ r) : t.run safe = r := by
  induction h with
  | leaf => rw [Plan.run]; omega
  | split ha hb _ _ broken survived =>
    rw [Plan.run]
    split
    · next yes => exact survived ((oracle _).mp yes) (by omega)
    · next no => exact broken low (Nat.lt_of_not_ge (fun e => no ((oracle _).mpr e)))

theorem Valid.bound {d k lo width : Nat} {t : Plan} (h : Valid d k lo width t) :
    width ≤ capacity d k := by
  induction h with
  | leaf => exact capacity_pos _ _
  | split _ _ _ _ left right => rw [capacity]; exact Nat.add_le_add left right

/-- Allocate as many candidates as possible to the break branch while
leaving at least one candidate for the other branch. -/
def build : Nat → Nat → Nat → Nat → Plan
  | 0, _, lo, _ => .answer lo
  | _ + 1, 0, lo, _ => .answer lo
  | d + 1, k + 1, lo, width =>
    if width ≤ 1 then .answer lo else
    let a := min (capacity d k) (width - 1)
    .test (lo+a) (build d k lo a) (build d (k+1) (lo+a) (width-a))

theorem build_valid {d k lo width : Nat} (pos : 0 < width)
    (fits : width ≤ capacity d k) : Valid d k lo width (build d k lo width) := by
  induction d generalizing k lo width with
  | zero =>
    rw [capacity] at fits
    rw [show width = 1 by omega, build]
    exact .leaf
  | succ d ih =>
    cases k with
    | zero =>
      rw [capacity] at fits
      rw [show width = 1 by omega, build]
      exact .leaf
    | succ k =>
      rw [build]
      split
      · rw [show width = 1 by omega]; exact .leaf
      · rw [capacity] at fits
        let a := min (capacity d k) (width - 1)
        have ha : 0 < a := by have := capacity_pos d k; omega
        have small : a < width := by omega
        have left := ih (k := k) (lo := lo) ha (by omega)
        have nonempty := capacity_pos d (k+1)
        have right := ih (k := k+1) (lo := lo+a) (width := width-a) (by omega) (by omega)
        have ok := Valid.split ha (by omega) left right
        rw [Nat.add_sub_of_le (Nat.le_of_lt small)] at ok
        exact ok

/-- Increasing the ladder by one rung requires at most one more drop. -/
def drops (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let d := drops k n
    if n + 2 ≤ capacity d k then d else d + 1

theorem enough {k : Nat} (hk : 0 < k) (n : Nat) : n + 1 ≤ capacity (drops k n) k := by
  induction n with
  | zero => simp [drops, capacity]
  | succ n ih =>
    rw [drops]
    split
    · assumption
    · cases k with
      | zero => omega
      | succ k => rw [capacity]; have := capacity_pos (drops (k+1) n) k; omega

theorem least {k n d : Nat} (fits : n + 1 ≤ capacity d k) : drops k n ≤ d := by
  induction n with
  | zero => simp [drops]
  | succ n ih =>
    have prev := ih (by omega)
    rw [drops]
    split
    · exact prev
    · have ne : drops k n ≠ d := by intro e; rw [← e] at fits; omega
      omega

def strategy (k n : Nat) := build (drops k n) k 0 (n + 1)

theorem strategy_valid {k : Nat} (hk : 0 < k) (n : Nat) :
    Valid (drops k n) k 0 (n + 1) (strategy k n) :=
  build_valid (by omega) (enough hk n)

theorem strategy_correct {k n r : Nat} (hk : 0 < k) (hr : r ≤ n)
    (safe : Nat → Bool) (oracle : ∀ i, safe i = true ↔ i ≤ r) :
    (strategy k n).run safe = r :=
  (strategy_valid hk n).correct (by omega) (by omega) safe oracle

theorem optimal {d k n : Nat} {t : Plan} (h : Valid d k 0 (n + 1) t) :
    drops k n ≤ d := least h.bound

theorem capacity_upper (d k : Nat) : capacity d k ≤ (d + 1)^k := by
  induction d generalizing k with
  | zero => simp [capacity]
  | succ d ih =>
    cases k with
    | zero => simp [capacity]
    | succ k =>
      rw [capacity]
      calc
        _ ≤ (d+1)^k + (d+1)^(k+1) := Nat.add_le_add (ih k) (ih (k+1))
        _ = (d+1)^k * (d+2) := by rw [Nat.pow_succ]; grind
        _ ≤ (d+2)^k * (d+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := (Nat.pow_succ _ _).symm

private theorem capacity_block (d k m : Nat) :
    m * capacity d k ≤ capacity (d + m) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, capacity]
    have := capacity_mono (Nat.le_add_right d m) k
    omega

theorem capacity_lower (m k : Nat) : m^k ≤ capacity (m*k) k := by
  induction k with
  | zero => simp [capacity]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_succ, Nat.mul_comm (m^k)]
    exact Nat.le_trans (Nat.mul_le_mul_left m ih) (capacity_block _ _ _)

theorem one_jar (n : Nat) : drops 1 n = n := by
  have cap (d : Nat) : capacity d 1 = d + 1 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have hz : capacity d 0 = 1 := by cases d <;> rfl
      rw [capacity, ih, hz]; omega
  have fit := enough (by decide : 0 < 1) n
  rw [cap] at fit
  exact Nat.le_antisymm (least (by rw [cap]; exact Nat.le_refl _)) (by omega)

/-- Exercise 8(b). Every additional jar strictly lowers the growth order
of the worst-case drop budget. -/
theorem extra_jar {k : Nat} (hk : 0 < k) : Smaller (drops (k + 1)) (drops k) := by
  intro C hc
  let D := C * (k + 1)
  let R := 2 * D
  let M := (2 * R)^k
  have hD : 0 < D := Nat.mul_pos hc (Nat.succ_pos k)
  have hR : 0 < R := by omega
  have hM : 0 < M := Nat.pow_pos (by omega)
  refine ⟨(M * R + 1)^k, fun n hn => ?_⟩
  let d := drops k n
  have hi : n + 1 ≤ (d + 1)^k := Nat.le_trans (enough hk n) (capacity_upper d k)
  have large : M * R < d := by
    apply Nat.lt_of_not_ge
    intro le
    have lePow : (d + 1)^k ≤ (M * R + 1)^k := Nat.pow_le_pow_left (Nat.succ_le_succ le) k
    omega
  let b := d / R
  have mb : M ≤ b := (Nat.le_div_iff_mul_le hR).mpr (Nat.le_of_lt large)
  have de : d + 1 ≤ b * (2 * R) := by
    have l : d < (b + 1) * R := (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self _)
    have le : b + 1 ≤ b * 2 := by omega
    rw [← Nat.mul_assoc]
    exact Nat.le_trans l (Nat.mul_le_mul_right _ le)
  have fit : n + 1 ≤ capacity (b * (k + 1)) (k + 1) := by
    calc
      _ ≤ (d + 1)^k := hi
      _ ≤ (b * (2 * R))^k := Nat.pow_le_pow_left de k
      _ = b^k * M := Nat.mul_pow _ _ _
      _ ≤ b^k * b := Nat.mul_le_mul_left _ mb
      _ = b^(k+1) := (Nat.pow_succ _ _).symm
      _ ≤ _ := capacity_lower _ _
  have half : 2 * (D * b) ≤ d := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le d R
  calc
    _ ≤ C * (b * (k + 1)) := Nat.mul_le_mul_left _ (least fit)
    _ = D * b := by unfold D; grind
    _ < d := by omega

/-- Exercise 8(a), relative to the single-jar linear scan. -/
theorem two_jars : Smaller (drops 2) (fun n => n) := by
  have e : drops 1 = (fun n => n) := funext one_jar
  rw [← e]
  exact extra_jar (by decide : 0 < 1)

end Jars
end Kleinberg.Exercises2
