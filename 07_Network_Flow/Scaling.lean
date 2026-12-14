import Flow

/-! ## §§7.3–7.4. Capacity scaling and preflow-push

Integral units are used throughout. The scaling phase certificate accounts
for augmentation gains. Preflow updates use their local capacity and
balance effects. The counting lemmas state the trace conditions explicitly.
-/

namespace Kleinberg.Flow.Scaling

open Finset Relation

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {G : Network V E} {c f g : E → ℤ} {D : ℤ}

def Arc (G : Network V E) (c f : E → ℤ) (D : ℤ) (u v : V) : Prop :=
  ∃ e, (G.src e = u ∧ G.dst e = v ∧ D ≤ c e - f e) ∨
    (G.dst e = u ∧ G.src e = v ∧ D ≤ f e)

abbrev Path (G : Network V E) (c f : E → ℤ) (D : ℤ) := ReflTransGen (Arc G c f D)

def Maximum (G : Network V E) (c f : E → ℤ) :=
  Feasible G c f ∧ ∀ g, Feasible G c g → value G g ≤ value G f

omit [Fintype V] in
theorem sum_net (G : Network V E) (f : E → ℤ) (A : Finset V) :
    ∑ v ∈ A, net G f v = ∑ e, ((if G.src e ∈ A then f e else 0) -
      (if G.dst e ∈ A then f e else 0)) := by
  unfold net
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]

omit [Fintype V] in
theorem across {A : Finset V} (hf : Feasible G c f) (cut : Cut G A) :
    value G f = ∑ e, ((if G.src e ∈ A then f e else 0) -
      (if G.dst e ∈ A then f e else 0)) := by
  rw [← sum_net, sum_eq_single_of_mem G.s cut.1]
  · rfl
  · intro v hv ne
    exact hf.conserve _ ne (fun eq => cut.2 (eq ▸ hv))

omit [Fintype V] in
theorem weak_dual {A : Finset V} (hf : Feasible G c f) (cut : Cut G A) :
    value G f ≤ capacity G c A := by
  rw [across hf cut]
  apply sum_le_sum
  intro e _
  have := hf.bounds e
  split_ifs <;> grind

/-- (7.18) For integer capacities each residual loss is at most D−1. -/
theorem phase_cut (hf : Feasible G c f) (hd : 1 ≤ D)
    (stop : ¬ Path G c f D G.s G.t) :
    ∃ A, Cut G A ∧ capacity G c A ≤ value G f + Fintype.card E * (D-1) := by
  classical
  let A := univ.filter (Path G c f D G.s)
  have mem (x : V) : x ∈ A ↔ Path G c f D G.s x := by simp [A]
  have cut : Cut G A := ⟨(mem _).mpr .refl, fun h => stop ((mem _).mp h)⟩
  refine ⟨A, cut, ?_⟩
  rw [across hf cut, show (Fintype.card E : ℤ) * (D-1) = ∑ _ : E, (D-1) by simp [mul_sub],
    ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have fw (u : G.src e ∈ A) (v : G.dst e ∉ A) : c e - f e < D :=
    lt_of_not_ge fun h => v ((mem _).mpr (((mem _).mp u).tail ⟨e,.inl ⟨rfl,rfl,h⟩⟩))
  have bw (v : G.dst e ∈ A) (u : G.src e ∉ A) : f e < D :=
    lt_of_not_ge fun h => u ((mem _).mpr (((mem _).mp v).tail ⟨e,.inr ⟨rfl,rfl,h⟩⟩))
  split_ifs <;> grind

/-- (7.15) Positive integral residual capacity is equivalent to capacity
at least one. The final phase leaves zero duality gap. -/
theorem final_phase (hf : Feasible G c f) (stop : ¬ Path G c f 1 G.s G.t) :
    Maximum G c f := by
  obtain ⟨A,cut,bound⟩ := phase_cut hf le_rfl stop
  simp at bound
  exact ⟨hf, fun _ hg => (weak_dual hg cut).trans bound⟩

/-- (7.16) Starting at the largest power of two at most C. -/
theorem phases (C : ℕ) (h : 0 < C) :
    2^C.log2 ≤ C ∧ C < 2^(C.log2+1) :=
  ⟨Nat.log2_self_le h.ne', Nat.lt_log2_self⟩

omit [Fintype V] in
/-- (7.17) A path augmentation uses its minimum residual capacity. -/
theorem gain (bottleneck : ℤ) (e : E) (slack : E → ℤ)
    (selected : bottleneck = slack e) (large : D ≤ slack e)
    (augment : value G g = value G f + bottleneck) :
    value G f + D ≤ value G g := by omega

/-- (7.19) The previous phase ended at threshold 2D. Starting from zero
also satisfies this stop condition when 2D exceeds the source capacity. -/
theorem phase_bound (hd : 1 ≤ D) (hf : Feasible G c f)
    (prev : ¬ Path G c f (2*D) G.s G.t) (hg : Feasible G c g) (gains : List ℤ)
    (positive : ∀ a ∈ gains, D ≤ a) (total : value G g = value G f + gains.sum) :
    gains.length ≤ 2 * Fintype.card E := by
  obtain ⟨A,cut,h⟩ := phase_cut hf (D := 2*D) (by omega) prev
  have lower : (gains.length : ℤ)*D ≤ gains.sum := by
    clear total
    induction gains with
    | nil => simp
    | cons a xs ih =>
      have := ih (fun x hx => positive x (by simp [hx]))
      have := positive a List.mem_cons_self
      rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      omega
  have dual := weak_dual hg cut
  have result : (gains.length : ℤ) ≤ 2 * Fintype.card E := by
    apply le_of_mul_le_mul_right _ (show 0 < D by omega)
    nlinarith
  exact_mod_cast result

/-- (7.20) Include a final unsuccessful residual search in every phase. -/
theorem scaling_time (counts : List ℕ) (m C : ℕ) (hm : 1 ≤ m)
    (length : counts.length ≤ C.log2+1) (each : ∀ k ∈ counts, k ≤ 2*m) :
    counts.sum ≤ 2*m*(C.log2+1) ∧ (counts.sum+counts.length)*m ≤ 3*m^2*(C.log2+1) := by
  have bound : counts.sum ≤ 2*m*counts.length := by
    clear length
    induction counts with
    | nil => simp
    | cons a xs ih =>
      have h := ih (fun x hx => each x (by simp [hx]))
      have := each a List.mem_cons_self
      rw [List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  have h := bound.trans (Nat.mul_le_mul_left _ length)
  refine ⟨h, ?_⟩
  have hl := length.trans (Nat.le_mul_of_pos_left _ hm)
  calc
    _ ≤ (2*m*(C.log2+1) + m*(C.log2+1))*m := Nat.mul_le_mul_right _ (Nat.add_le_add h hl)
    _ = _ := by ring

/-! ### Preflow labels and residual reachability -/

structure Preflow (G : Network V E) (c f : E → ℤ) : Prop where
  bounds : ∀ e, 0 ≤ f e ∧ f e ≤ c e
  excess : ∀ x, x ≠ G.s → net G f x ≤ 0

structure Compatible (G : Network V E) (c f : E → ℤ) (h : V → ℕ) : Prop where
  source : h G.s = Fintype.card V
  sink : h G.t = 0
  slope : ∀ x y, Arc G c f 1 x y → h x ≤ h y + 1

variable {h : V → ℕ} {u v : V}

omit [Fintype E] [DecidableEq V] in
/-- A descent of d requires at least d+1 different heights, even on a walk. -/
theorem drop_bound (ok : Compatible G c f h) (path : Path G c f 1 u v) :
    h u < h v + Fintype.card V := by
  have span : ∀ k, h v ≤ k → k ≤ h u → ∃ x, h x = k := by
    induction path with
    | refl => exact fun k lo hi => ⟨_,le_antisymm lo hi⟩
    | @tail x y _ e ih =>
      intro k lo hi
      have := ok.slope x y e
      by_cases small : h x ≤ k
      · exact ih k small hi
      · exact ⟨y,by omega⟩
  have sub : Icc (h v) (h u) ⊆ univ.image h := by
    intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    obtain ⟨x,hx⟩ := span k a b
    exact mem_image.mpr ⟨x,mem_univ _,hx⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc, card_univ] at bound
  omega

omit [Fintype E] [DecidableEq V] in
theorem no_path (ok : Compatible G c f h) : ¬ Path G c f 1 G.s G.t := by
  intro path
  have h := drop_bound ok path
  rw [ok.source, ok.sink] at h
  omega

theorem maximum_of_compatible (ok : Compatible G c f h) (hf : Feasible G c f) :
    Maximum G c f := final_phase hf (no_path ok)

def firstFlow (G : Network V E) (c : E → ℤ) (e : E) := if G.src e = G.s then c e else 0

def firstHeight (G : Network V E) (x : V) := if x = G.s then Fintype.card V else 0

theorem initial (G : Network V E) (hc : ∀ e, 0 ≤ c e) :
    Preflow G c (firstFlow G c) ∧ Compatible G c (firstFlow G c) (firstHeight G) := by
  refine ⟨⟨?_, ?_⟩, ⟨by simp [firstHeight], by simp [firstHeight, G.ne.symm], ?_⟩⟩
  · intro e; unfold firstFlow; split <;> simp [hc]
  · intro x hx
    apply sum_nonpos
    intro e _
    have := hc e
    unfold firstFlow
    split_ifs <;> grind
  · rintro x y ⟨e,he⟩
    unfold firstHeight
    unfold firstFlow at he
    split_ifs <;> grind

theorem excess_path (hf : Preflow G c f) (pos : net G f u < 0) : Path G c f 1 u G.s := by
  classical
  by_contra miss
  let A := univ.filter (Path G c f 1 u)
  have mem (x : V) : x ∈ A ↔ Path G c f 1 u x := by simp [A]
  have neg : ∑ x ∈ A, net G f x < 0 :=
    sum_neg' (fun x hx => hf.excess x (fun eq => miss ((mem _).mp (eq ▸ hx))))
      ⟨u, (mem _).mpr .refl, pos⟩
  rw [sum_net] at neg
  apply (not_le_of_gt neg)
  apply sum_nonneg
  intro e _
  have reverse (v : G.dst e ∈ A) (u : G.src e ∉ A) : f e < 1 :=
    lt_of_not_ge fun h => u ((mem _).mpr (((mem _).mp v).tail ⟨e,.inr ⟨rfl,rfl,h⟩⟩))
  have := hf.bounds e
  split_ifs <;> grind

theorem excess_height (ok : Compatible G c f h) (hf : Preflow G c f) (pos : net G f u < 0) :
    h u < 2 * Fintype.card V := by
  have bound := drop_bound ok (excess_path hf pos)
  rw [ok.source] at bound
  omega



/-- (7.24) Local push certificate. The pushed amount fits the surplus,
only the sender and recipient change balances, and only the reverse arc
can be newly available. -/
theorem push_preserves (hf : Preflow G c f) (ok : Compatible G c f h)
    (down : h u = h v + 1) (delta : ℤ) (pos : 0 ≤ delta) (room : delta ≤ -net G f u)
    (bounds : ∀ e, 0 ≤ g e ∧ g e ≤ c e)
    (balances : ∀ x, net G g x = net G f x + (if x = u then delta else 0)
      - (if x = v then delta else 0))
    (arcs : ∀ x y, Arc G c g 1 x y → Arc G c f 1 x y ∨ (x=v ∧ y=u)) :
    Preflow G c g ∧ Compatible G c g h := by
  refine ⟨⟨bounds, ?_⟩, ⟨ok.source,ok.sink,?_⟩⟩
  · intro x hx
    have := hf.excess x hx
    rw [balances]
    split_ifs <;> grind
  · intro x y he
    rcases arcs x y he with old | ⟨rfl,rfl⟩
    · exact ok.slope x y old
    · omega

omit [Fintype E] in
theorem relabel (ok : Compatible G c f h) (hs : u ≠ G.s) (ht : u ≠ G.t)
    (blocked : ∀ y, Arc G c f 1 u y → h u ≤ h y) :
    Compatible G c f (fun x => if x = u then h u+1 else h x) := by
  refine ⟨by simp [Ne.symm hs,ok.source], by simp [Ne.symm ht,ok.sink], ?_⟩
  intro x y e
  have := ok.slope x y e
  split_ifs <;> grind

theorem terminated (hf : Preflow G c f) (ok : Compatible G c f h)
    (stop : ∀ x, x ≠ G.s → x ≠ G.t → ¬ net G f x < 0) : Maximum G c f :=
  maximum_of_compatible ok ⟨hf.bounds, fun x xs xt =>
    le_antisymm (hf.excess x xs) (le_of_not_gt (stop x xs xt))⟩

/-- (7.26) The newly raised vertex still has excess, and all other
heights retain their earlier bound. -/
theorem heights_after_relabel (hf : Preflow G c f)
    (ok : Compatible G c f (fun x => if x = u then h u+1 else h x))
    (old : ∀ x, h x < 2*Fintype.card V) (pos : net G f u < 0) (x : V) :
    (if x = u then h u+1 else h x) < 2*Fintype.card V := by
  have := excess_height ok hf pos
  simpa using (show (if x=u then h u+1 else h x) < 2*Fintype.card V by
    split
    · simpa using this
    · exact old x)

/-! ### Charging the event records of a run -/

/-- (7.27) Each relabel strictly raises one height. -/
theorem relabels (n : ℕ) (hn : 0 < n) (count : Fin n → ℕ)
    (height : ∀ v, count v < 2*n) : ∑ v, count v < 2*n^2 := by
  calc
    _ < ∑ _ : Fin n, 2*n := sum_lt_sum_of_nonempty
      ⟨⟨0,hn⟩,mem_univ _⟩ (fun i _ => height i)
    _ = _ := by simp; ring

/-- To restore a saturated directed edge the opposite direction must be
used at height one above its old tail, forcing a rise of at least two. -/
theorem spacing (oldTail oldHead newTail newHead : ℕ)
    (sat : oldTail = oldHead+1) (restore : newHead = newTail+1)
    (mono : oldTail ≤ newTail) : oldHead+2 ≤ newHead := by omega

/-- (7.28) Per direction, record the receiving heights in reverse chronological
order. Besides counting, sum the possible potential increases. This sharper
sum is needed for the factor two in the statement of (7.29). -/
theorem saturation_record (n : ℕ) (hs : List ℕ)
    (spaced : hs.Pairwise (fun a b => b+2 ≤ a))
    (bounded : ∀ a ∈ hs, a+1 < 2*n) :
    hs.length ≤ n ∧ hs.sum ≤ n*(n-1) := by
  induction hs generalizing n with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨gap,rest⟩ := List.pairwise_cons.mp spaced
    have hi := bounded a List.mem_cons_self
    have sub := ih (n-1) rest (fun b hb => by have := gap b hb; omega)
    rw [List.sum_cons, List.length_cons]
    refine ⟨by omega, ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one] at sub ⊢
      cases k with
      | zero => simp at sub; omega
      | succ k => simp only [Nat.succ_sub_one] at sub; nlinarith [sub.2]

theorem saturation_total (n m : ℕ) (records : Fin (2*m) → List ℕ)
    (gap : ∀ i, (records i).Pairwise (fun a b => b+2 ≤ a))
    (cap : ∀ i, ∀ a ∈ records i, a+1 < 2*n) :
    (∑ i, (records i).length) ≤ 2*n*m ∧
    (∑ i, (records i).sum) ≤ 2*m*(n*(n-1)) := by
  constructor
  · have h := sum_le_card_nsmul univ (fun i => (records i).length) n
      (fun i _ => (saturation_record n _ (gap i) (cap i)).1)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  · have h := sum_le_card_nsmul univ (fun i => (records i).sum) (n*(n-1))
      (fun i _ => (saturation_record n _ (gap i) (cap i)).2)
    simpa using h

/-- Each nonsaturating push spends one potential unit, each relabel adds
one and a saturation can add the receiving height. -/
inductive Account : ℕ → ℕ → ℕ → ℕ → Prop where
  | start : Account 0 0 0 0
  | raise {a b d p} : Account a b d p → Account (a+1) b d (p+1)
  | sat {a b d p q h} : Account a b d p → q ≤ p+h → Account a (b+h) d q
  | drain {a b d p q} : Account a b d p → q < p → Account a b (d+1) q

theorem Account.balance {a b d p} (h : Account a b d p) : d+p ≤ a+b := by
  induction h <;> omega

/-- (7.29) Use m ≥ n−1 for connected underlying networks. At most n−1
vertices can be relabeled. -/
theorem nonsaturating {n m a b d p : ℕ} (ledger : Account a b d p)
    (rels : a ≤ 2*n*(n-1)) (sat : b ≤ 2*m*(n*(n-1))) (connected : n-1 ≤ m) :
    d ≤ 2*n^2*m := by
  have := ledger.balance
  cases n with
  | zero => simp at rels sat; omega
  | succ k =>
    rw [Nat.succ_sub_one] at rels sat connected
    have h := Nat.mul_le_mul_left (2*(k+1)) connected
    nlinarith

/-- (7.30) Take the runs of a fixed positive maximum active height. Each
vertex drains at most once in such a run. Total rises are bounded by relabels,
and there cannot be more falls than rises. -/
theorem highest_first (n rises falls d : ℕ) (r : rises ≤ 2*n^2) (f : falls ≤ rises)
    (phases : d ≤ (rises + falls) * n) : d ≤ 4*n^3 := by
  have h := Nat.mul_le_mul_right n (show rises+falls ≤ 4*n^2 by omega)
  nlinarith

/-- (7.31) Either the head was already high, or restoring the residual edge
required a reverse push. Its height cannot drop afterwards. -/
theorem skipped (tail head later : ℕ) (reason : tail ≤ head ∨ tail+1 ≤ head)
    (mono : head ≤ later) : tail ≠ later+1 := by omega

omit [Fintype E] [DecidableEq V] in
theorem end_of_list (ok : Compatible G c f h)
    (seen : ∀ w, Arc G c f 1 u w → h u ≠ h w + 1) :
    ∀ w, Arc G c f 1 u w → h u ≤ h w := by
  intro w e
  have := ok.slope u w e
  have := seen w e
  omega

/-- (7.33) Each of the 2m adjacency entries is scanned at most 2n times.
Charge one work unit for each scan, saturation, relabel or drain. -/
theorem work (n m scans sat rel drain : ℕ) (hn : 1 ≤ n) (sparse : m ≤ n^2)
    (hs : scans ≤ 2*m*(2*n)) (hp : sat ≤ 2*n*m) (hr : rel ≤ 2*n*m) :
    (drain ≤ 2*n^2*m → scans+sat+rel+drain ≤ 10*n^2*m) ∧
    (drain ≤ 4*n^3 → scans+sat+rel+drain ≤ 12*n^3) := by
  have h := Nat.mul_le_mul_right m (show n ≤ n^2 by nlinarith)
  have h' := Nat.mul_le_mul_left n sparse
  constructor <;> intro hd <;> nlinarith

end Kleinberg.Flow.Scaling

