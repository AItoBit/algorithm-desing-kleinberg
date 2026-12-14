import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# Chapter 5, §5.6. Polynomial evaluation, interpolation and convolution

The input functions are read only at indices below n. The transforms use
arrays, so each recursive table is produced once and shared across all
butterflies. The operation count is for exact field arithmetic, as in the
chapter. Roots of unity are supplied to the algorithm.
-/

namespace Kleinberg.DivideConquer.FFT

open Finset
variable {K : Type} [Field K] {N n : ℕ} {ζ : K}

def dft (N : ℕ) (ζ : K) (a : ℕ → K) (j : ℕ) : K :=
  ∑ t ∈ range N, a t * (ζ ^ j) ^ t

def convolution (n : ℕ) (a b : ℕ → K) (k : ℕ) : K :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i + j = k then a i * b j else 0

/-- No cyclic wraparound when the evaluation length covers the product. -/
theorem convolution_eval (a b : ℕ → K) (j : ℕ) (room : 2 * n ≤ N) :
    dft N ζ (convolution n a b) j = dft n ζ a j * dft n ζ b j := by
  unfold dft convolution
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have huv : u + v ∈ range N := by
    simp only [mem_range] at hu hv ⊢
    omega
  rw [sum_eq_single_of_mem (u+v) huv]
  · rw [if_pos rfl, pow_add]
    ring
  · intro t _ h
    simp [Ne.symm h]

private theorem orthogonal (root : IsPrimitiveRoot ζ N) {t j : ℕ} (ht : t < N) (hj : j < N) :
    (∑ r ∈ range N, (ζ ^ (t + (N - j))) ^ r) = if t = j then (N : K) else 0 := by
  by_cases e : t = j
  · subst t
    rw [show j + (N-j) = N by omega, root.pow_eq_one]
    simp
  have ne : ζ ^ (t + (N - j)) ≠ 1 := by
    rw [Ne, root.pow_eq_one_iff_dvd]
    intro div
    have le := Nat.le_of_dvd (by omega : 0 < t + (N - j)) div
    have lt := Nat.le_of_dvd (by omega : 0 < t + (N - j) - N) (Nat.dvd_sub div (dvd_refl N))
    omega
  have p : (ζ ^ (t + (N - j))) ^ N = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow]
  rw [geom_sum_eq ne, p, sub_self, zero_div, if_neg e]

theorem twice_dft (root : IsPrimitiveRoot ζ N) (a : ℕ → K) {j : ℕ} (hj : j < N) :
    dft N ζ (dft N ζ a) (N - j) = a j * (N : K) := by
  simp only [dft, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ range N, a t * (∑ r ∈ range N, (ζ ^ (t + (N - j))) ^ r) := by
      apply sum_congr rfl
      intro t _
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      rw [pow_add, mul_pow, ← pow_mul ζ r t, Nat.mul_comm r t, pow_mul, mul_assoc]
    _ = _ := by
      rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
      · rw [orthogonal root hj hj, if_pos rfl]
      · intro t ht ne
        rw [orthogonal root (mem_range.mp ht) hj, if_neg ne, mul_zero]

/-- (5.14) Includes j = 0, where N − j is the periodic index N. -/
theorem interpolation [CharZero K] (root : IsPrimitiveRoot ζ N)
    (a : ℕ → K) {j : ℕ} (hj : j < N) :
    a j = dft N ζ (dft N ζ a) (N - j) / (N : K) := by
  have nz : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twice_dft root a hj, mul_div_cancel_right₀ _ nz]

theorem even_odd (a : ℕ → K) (n j : ℕ) (ζ : K) :
    dft (2 * n) ζ a j = dft n (ζ^2) (fun t => a (2*t)) j +
      ζ^j * dft n (ζ^2) (fun t => a (2*t+1)) j := by
  induction n with
  | zero => simp [dft]
  | succ n ih =>
    rw [Nat.mul_succ]
    unfold dft at ih ⊢
    rw [sum_range_succ _ (2*n+1), sum_range_succ _ (2*n), ih,
        sum_range_succ _ n, sum_range_succ _ n, pow_succ _ (2*n),
        pow_mul _ 2 n, ← pow_mul ζ j 2, Nat.mul_comm j 2, pow_mul]
    ring

private def tab (n : ℕ) (f : ℕ → K) : Array K := Array.ofFn (fun j : Fin n => f j.val)
def read (a : Array K) (j : ℕ) : K := a[j]?.getD 0

private theorem read_tab (f : ℕ → K) {j : ℕ} (hj : j < N) :
    read (tab N f) j = f j := by simp [tab, read, hj]

/-- Generate a table of successive powers with one multiplication per entry. -/
private def powers (ζ : K) : ℕ → K → List K
  | 0, _ => []
  | n+1, x => x :: powers ζ n (x * ζ)

private theorem powers_at (ζ x : K) {j : ℕ} (hj : j < N) :
    (powers ζ N x)[j]? = some (x * ζ^j) := by
  induction N generalizing j x with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [powers]
    | succ j =>
      rw [powers, List.getElem?_cons_succ, ih _ (by omega), pow_succ]
      congr 1
      ring

def fft : ℕ → K → (ℕ → K) → Array K
  | 0, _, a => #[a 0]
  | k+1, ζ, a =>
    let even := fft k (ζ^2) (fun t => a (2*t))
    let odd := fft k (ζ^2) (fun t => a (2*t+1))
    let roots := (powers ζ (2^(k+1)) 1).toArray
    tab (2^(k+1)) fun j =>
      read even (j % 2^k) + read roots j * read odd (j % 2^k)

theorem fft_correct (k : ℕ) (root : ζ^(2^k) = 1) (a : ℕ → K) {j : ℕ} (hj : j < 2^k) :
    read (fft k ζ a) j = dft (2^k) ζ a j := by
  induction k generalizing ζ j a with
  | zero =>
    simp at hj
    simp [hj, fft, read, dft]
  | succ k ih =>
    have eq : 2^(k+1) = 2 * 2^k := by rw [pow_succ, Nat.mul_comm]
    have root' : (ζ ^ 2) ^ (2^k) = 1 := by rw [← pow_mul, ← eq, root]
    have m : j % 2^k < 2^k := Nat.mod_lt _ (by positivity)
    have periodic (b : ℕ → K) :
        dft (2^k) (ζ^2) b (j % 2^k) = dft (2^k) (ζ^2) b j := by
      unfold dft
      rw [← pow_eq_pow_mod j root']
    have roots : read (powers ζ (2^(k+1)) 1).toArray j = ζ^j := by
      simp [read, powers_at ζ 1 hj]
    rw [fft, read_tab _ hj, ih root' _ m, ih root' _ m, roots, periodic, periodic]
    conv => rhs; rw [eq, even_odd]

def pad (n : ℕ) (a : ℕ → K) (i : ℕ) : K := if i < n then a i else 0

theorem dft_pad (a : ℕ → K) (le : n ≤ N) (j : ℕ) :
    dft N ζ (pad n a) j = dft n ζ a j := by
  unfold dft
  rw [← sum_range_add_sum_Ico _ le]
  have zero : ∑ i ∈ Ico n N, pad n a i * (ζ^j)^i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [pad, not_lt.mpr (mem_Ico.mp hi).1]
  rw [zero, add_zero]
  apply sum_congr rfl
  intro i hi
  simp [pad, mem_range.mp hi]

/-- Two forward transforms, one pointwise product and one reverse transform. -/
def multiply (k n : ℕ) (ζ : K) (a b : ℕ → K) : Array K :=
  let u := fft k ζ (pad n a)
  let v := fft k ζ (pad n b)
  let w := tab (2^k) fun j => read u j * read v j
  let d := fft k ζ (read w)
  tab (2^k) fun j => read d ((2^k-j) % (2^k)) / (2^k : ℕ)

theorem multiply_correct [CharZero K] {k : ℕ} (root : IsPrimitiveRoot ζ (2^k))
    (room : 2 * n ≤ 2^k) (a b : ℕ → K) {j : ℕ} (hj : j < 2^k) :
    read (multiply k n ζ a b) j = convolution n a b j := by
  let N := 2^k
  let u := fft k ζ (pad n a)
  let v := fft k ζ (pad n b)
  let w := tab N fun i => read u i * read v i
  have values (i) (hi : i < N) : read w i = dft N ζ (convolution n a b) i := by
    unfold w u v
    rw [read_tab _ hi, fft_correct _ root.pow_eq_one _ hi, fft_correct _ root.pow_eq_one _ hi,
      dft_pad _ (by omega), dft_pad _ (by omega), convolution_eval a b _ room]
  have m : (N - j) % N < N := Nat.mod_lt _ (by unfold N; positivity)
  rw [multiply, read_tab _ hj, fft_correct _ root.pow_eq_one _ m]
  rw [interpolation root (convolution n a b) hj]
  congr 1
  unfold dft
  rw [← pow_eq_pow_mod _ root.pow_eq_one]
  refine sum_congr rfl fun i hi => ?_
  exact congrArg (fun z => z * (ζ ^ (N-j)) ^ i) (values i (mem_range.mp hi))


/-- A transform stage squares the root twice, generates N powers, and does
a multiplication and an addition per output. Indexing uses unit-cost RAM. -/
def transformOps : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * transformOps k + 2 + 3 * 2^(k+1)

def productOps (k : ℕ) := 3 * transformOps k + 2 * 2^k

theorem transform_bound (k : ℕ) : transformOps k ≤ 4 * 2^k * k := by
  induction k with
  | zero => simp [transformOps]
  | succ k ih =>
    rw [transformOps, pow_succ]
    have pos : 0 < 2^k := by positivity
    calc
      _ ≤ 2 * (4 * 2^k * k) + 2 * 2^k + 3 * (2^k * 2) := by omega
      _ = _ := by ring

/-- (5.15) Padding gives the bound for arbitrary nonempty input lengths,
with a uniform primitive root over the complex numbers. -/
theorem fast_convolution (n : ℕ) (hn : 0 < n) (a b : ℕ → ℂ) :
    let k := n.log2 + 2
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (2^k : ℕ))
    (∀ j < 2 * n, read (multiply k n ζ a b) j = convolution n a b j) ∧
      productOps k ≤ 104 * n * (n.log2 + 1) := by
  let k := n.log2 + 2
  have pow : 2^k = 2^n.log2 * 4 := by unfold k; rw [pow_add]; rfl
  have room : 2*n ≤ 2^k := by
    have := Nat.lt_log2_self (n := n)
    rw [pow_succ] at this
    omega
  have upper : 2^k ≤ 4*n := by
    have := Nat.log2_self_le hn.ne'
    omega
  constructor
  · intro j hj
    exact multiply_correct (Complex.isPrimitiveRoot_exp (2^k) (by positivity)) room a b
      (lt_of_lt_of_le hj room)
  · change productOps k ≤ _
    unfold productOps
    calc
      _ ≤ 3 * (4 * (4*n) * k) + 2 * (4*n) := by
        have h := (transform_bound k).trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 upper))
        omega
      _ = 48 * n * n.log2 + 104 * n := by unfold k; ring
      _ ≤ _ := by rw [Nat.mul_add _ n.log2, Nat.mul_one, Nat.mul_assoc 48, Nat.mul_assoc 104]; omega

end Kleinberg.DivideConquer.FFT
