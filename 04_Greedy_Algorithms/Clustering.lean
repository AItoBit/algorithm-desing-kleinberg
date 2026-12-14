import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

/-! # Kleinberg & Tardos, §4.7. Single-link clustering

A label function encodes a partition. Only occupied labels count, so every
cluster is nonempty. Kruskal stops after n − k successful joins. Its next
edge measures the spacing when k ≥ 2. Symmetry and positivity are allowed
but not used in the comparison argument, which also handles ties.
-/

namespace Kleinberg.Greedy.Clustering

variable {V D : Type*} [Fintype V] [DecidableEq V] [LinearOrder D]

def labels (P : V → V) : Finset V := Finset.univ.image P

theorem mem_labels {P : V → V} {v : V} : v ∈ labels P ↔ ∃ x, P x = v := by
  simp [labels]

def merge (P : V → V) (x y v : V) : V :=
  if P v = P x then P y else P v

theorem merge_labels {P : V → V} {x y : V} (ne : P x ≠ P y) :
    labels (merge P x y) = (labels P).erase (P x) := by
  ext v
  simp only [mem_labels, Finset.mem_erase, merge]
  constructor
  · rintro ⟨z, rfl⟩
    split
    · exact ⟨Ne.symm ne, y, rfl⟩
    · next h => exact ⟨h, z, rfl⟩
  · rintro ⟨h, z, rfl⟩
    exact ⟨z, if_neg h⟩

theorem merge_count {P : V → V} {x y : V} (ne : P x ≠ P y) :
    (labels (merge P x y)).card + 1 = (labels P).card := by
  have hx : P x ∈ labels P := mem_labels.mpr ⟨x, rfl⟩
  rw [merge_labels ne, Finset.card_erase_of_mem hx]
  have := Finset.card_pos.mpr ⟨_, hx⟩
  omega

/-- If every P-cluster is contained in one Q-cluster, Q has at most as many labels. -/
theorem coarser_count {P Q : V → V} (h : ∀ a b, P a = P b → Q a = Q b) :
    (labels Q).card ≤ (labels P).card := by
  classical
  by_cases hv : Nonempty V
  · let f := fun y => Q (Function.invFun P y)
    refine le_trans (Finset.card_le_card (t := (labels P).image f) ?_) Finset.card_image_le
    intro q hq
    obtain ⟨x, rfl⟩ := mem_labels.mp hq
    exact Finset.mem_image.mpr ⟨P x, mem_labels.mpr ⟨x, rfl⟩,
      h _ x (Function.invFun_eq ⟨x, rfl⟩)⟩
  · have empty : labels Q = ∅ := by
      ext v
      exact (hv ⟨v⟩).elim
    simp [empty]

omit [Fintype V] in
theorem merge_refines {P Q : V → V} {x y : V} (h : ∀ a b, P a = P b → Q a = Q b)
    (same : Q x = Q y) : ∀ a b, merge P x y a = merge P x y b → Q a = Q b := by
  intro a b eq
  unfold merge at eq
  by_cases ha : P a = P x <;> by_cases hb : P b = P x <;>
    simp only [ha, hb, if_true, if_false] at eq
  · exact h a b (ha.trans hb.symm)
  · exact (h a x ha).trans (same.trans (h y b eq))
  · exact (h a y eq).trans (same.symm.trans (h b x hb).symm)
  · exact h a b eq

def Nearest (d : V → V → D) (P : V → V) (x y : V) : Prop :=
  P x ≠ P y ∧ ∀ u v, P u ≠ P v → d x y ≤ d u v

/-- The selected edges are stored in reverse chronological order. -/
inductive Kruskal (d : V → V → D) : (V → V) → List (V × V) → Prop where
  | start : Kruskal d id []
  | join {P edges x y} (before : Kruskal d P edges) (step : Nearest d P x y) :
      Kruskal d (merge P x y) ((x,y) :: edges)

variable {d : V → V → D} {P Q : V → V} {edges : List (V × V)}

theorem nearest_exists (d : V → V → D) (many : 1 < (labels P).card) :
    ∃ x y, Nearest d P x y := by
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨x, rfl⟩ := mem_labels.mp ha
  obtain ⟨y, rfl⟩ := mem_labels.mp hb
  let candidates := (Finset.univ : Finset (V × V)).filter (fun e => P e.1 ≠ P e.2)
  have mem : ∀ u v, (u,v) ∈ candidates ↔ P u ≠ P v := by simp [candidates]
  obtain ⟨⟨u,v⟩, huv, best⟩ := candidates.exists_min_image (fun e => d e.1 e.2)
    ⟨(x,y), (mem x y).mpr ne⟩
  exact ⟨u, v, (mem _ _).mp huv, fun r s h => best (r,s) ((mem _ _).mpr h)⟩

theorem Kruskal.count (run : Kruskal d P edges) :
    edges.length + (labels P).card = Fintype.card V := by
  induction run with
  | start => simp [labels]
  | join _ step ih =>
    have := merge_count step.1
    rw [List.length_cons]
    omega

/-- Continue greedily to exactly k clusters, retaining the already chosen edges. -/
theorem Kruskal.continueTo (run : Kruskal d P edges) {k : Nat}
    (pos : 0 < k) (le : k ≤ (labels P).card) :
    ∃ R extra, Kruskal d R (extra ++ edges) ∧ (labels R).card = k ∧
      extra.length + k = (labels P).card := by
  suffices ∀ fuel, (labels P).card ≤ fuel + k →
      ∃ R extra, Kruskal d R (extra ++ edges) ∧ (labels R).card = k ∧
        extra.length + k = (labels P).card from this _ (Nat.le_add_right _ _)
  intro fuel
  induction fuel generalizing P edges with
  | zero =>
    intro h
    exact ⟨P, [], run, by omega, by simp; omega⟩
  | succ fuel ih =>
    intro h
    by_cases stop : (labels P).card = k
    · exact ⟨P, [], run, stop, by simp [stop]⟩
    obtain ⟨x,y,step⟩ := nearest_exists d (P := P) (by omega)
    have := merge_count step.1
    obtain ⟨R, extra, hr, hk, hl⟩ := ih (run.join step) (by omega) (by omega)
    exact ⟨R, extra ++ [(x,y)], by simpa using hr, hk, by simp; omega⟩

/- Any cross-cluster threshold bounds every edge used so far. A partition
keeping all pairs within that threshold together must respect every join. -/
omit [Fintype V] in
theorem Kruskal.refines (run : Kruskal d P edges) {x y : V} (cross : P x ≠ P y)
    (close : ∀ u v, d u v ≤ d x y → Q u = Q v) :
    ∀ a b, P a = P b → Q a = Q b := by
  induction run with
  | start => exact fun _ _ h => congrArg Q h
  | @join R es a b before step ih =>
    have old : R x ≠ R y := fun eq => cross (by simp [merge, eq])
    exact merge_refines (ih old) (close a b (step.2 x y old))

/-- (4.26) If the next Kruskal edge costs d(x,y), every k-clustering has
some cross-cluster pair of distance at most d(x,y). -/
theorem maximum_spacing (run : Kruskal d P edges) {x y : V} (next : Nearest d P x y)
    (sameCount : (labels Q).card = (labels P).card) :
    ∃ u v, Q u ≠ Q v ∧ d u v ≤ d x y := by
  by_contra fail
  have close : ∀ u v, d u v ≤ d x y → Q u = Q v :=
    fun u v h => Classical.byContradiction fun ne => fail ⟨u,v,ne,h⟩
  have refines := run.refines next.1 close
  have smaller := coarser_count (merge_refines refines (close x y le_rfl))
  have := merge_count next.1
  omega

omit [Fintype V] in
theorem Kruskal.edge_bound (run : Kruskal d P edges) {x y : V} (ne : P x ≠ P y) :
    ∀ e ∈ edges, d e.1 e.2 ≤ d x y := by
  induction run with
  | start => simp
  | @join R es a b before step ih =>
    have old : R x ≠ R y := fun eq => ne (by simp [merge, eq])
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact step.2 _ _ old
    · exact ih old e he

omit [Fintype V] in
theorem Kruskal.expensive_first (run : Kruskal d P edges) :
    edges.Pairwise (fun e f => d f.1 f.2 ≤ d e.1 e.2) := by
  induction run with
  | start => exact .nil
  | join before step ih => exact List.pairwise_cons.mpr ⟨before.edge_bound step.1, ih⟩

/-- A stopped run gives the maximum spacing and extends by exactly k−1
further joins to a one-component Kruskal tree. -/
theorem single_linkage (d : V → V → D) {k : Nat} (two : 2 ≤ k) (le : k ≤ Fintype.card V) :
    ∃ P edges x y R extra, Kruskal d P edges ∧ (labels P).card = k ∧
      Nearest d P x y ∧
      (∀ Q, (labels Q).card = k → ∃ u v, Q u ≠ Q v ∧ d u v ≤ d x y) ∧
      Kruskal d R (extra ++ edges) ∧ (labels R).card = 1 ∧ extra.length = k - 1 ∧
      (∀ a ∈ extra, ∀ b ∈ edges, d b.1 b.2 ≤ d a.1 a.2) := by
  obtain ⟨P, edges, run, hk, _⟩ := (Kruskal.start (d := d)).continueTo (k := k)
    (by omega) (by simpa [labels] using le)
  rw [List.append_nil] at run
  obtain ⟨x,y,near⟩ := nearest_exists d (P := P) (by omega)
  obtain ⟨R, extra, tree, one, len⟩ := run.continueTo (k := 1) (by omega) (by omega)
  exact ⟨P, edges, x, y, R, extra, run, hk, near,
    fun Q h => maximum_spacing run near (h.trans hk.symm), tree, one, by omega,
    (List.pairwise_append.mp tree.expensive_first).2.2⟩

end Kleinberg.Greedy.Clustering
