import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kleinberg & Tardos, §§6.8–6.10. Bellman–Ford and negative cycles

An adjacency row specifies outgoing edges. Costs are real. Positive infinity
means unreachable. A walk records the tail of every edge, omitting its final
vertex, so list length is exactly the number of edges.
-/

namespace Kleinberg.Dynamic.BellmanFord

variable {V : Type*} {E : V → Finset V} {w : V → V → ℝ} {s u v t : V}
  {p q : List V} {c d : ℝ}

inductive Walk (E : V → Finset V) (w : V → V → ℝ) :
    V → V → List V → ℝ → Prop where
  | nil (v) : Walk E w v v [] 0
  | cons {x y t p c} (edge : y ∈ E x) (next : Walk E w y t p c) :
      Walk E w x t (x :: p) (w x y + c)

theorem Walk.append (a : Walk E w s u p c) (b : Walk E w u t q d) :
    Walk E w s t (p ++ q) (c+d) := by
  induction a with
  | nil => simpa
  | cons e _ ih =>
    rw [add_assoc, List.cons_append]
    exact .cons e (ih b)

theorem Walk.split (a : Walk E w s t p c) (hv : v ∈ p ++ [t]) :
    ∃ l r x y, Walk E w s v l x ∧ Walk E w v t r y ∧
      p = l ++ r ∧ c = x + y ∧ v ∉ l := by
  induction a with
  | nil z =>
    have : v = z := by simpa using hv
    subst v
    exact ⟨[], [], 0, 0, .nil _, .nil _, rfl, by simp, by simp⟩
  | @cons a b t p c edge next ih =>
    by_cases h : v = a
    · subst v
      exact ⟨[], _, 0, _, .nil _, .cons edge next, rfl, (zero_add _).symm, by simp⟩
    · obtain ⟨l,r,x,y,hl,hr,rfl,rfl,notin⟩ := ih ((List.mem_cons.mp hv).resolve_left h)
      exact ⟨_,_,_,_,.cons edge hl,hr,rfl,(add_assoc _ _ _).symm, by simp [notin,h]⟩

/-- Decompose at an actual repeated vertex. The middle walk is a simple cycle. -/
theorem Walk.repeated (a : Walk E w s t p c) (dup : ¬ (p ++ [t]).Nodup) :
    ∃ v l cycle r x y z, Walk E w s v l x ∧ Walk E w v v cycle y ∧ Walk E w v t r z ∧
      cycle ≠ [] ∧ cycle.Nodup ∧ p = l ++ cycle ++ r ∧ c = x + y + z := by
  induction a with
  | nil => simp at dup
  | @cons a b t p c edge next ih =>
    by_cases simple : (p ++ [t]).Nodup
    · have ha : a ∈ p ++ [t] := by
        by_contra absent
        exact dup (List.nodup_cons.mpr ⟨absent, simple⟩)
      obtain ⟨l,r,x,y,hl,hr,rfl,rfl,notin⟩ := next.split ha
      have nd := (List.nodup_append.mp (List.nodup_append.mp simple).1).1
      exact ⟨a,[],_,_,0,_,_,.nil _,.cons edge hl,hr,by simp,
        List.nodup_cons.mpr ⟨notin,nd⟩,rfl,by ring⟩
    · obtain ⟨v,l,cycle,r,x,y,z,hl,hc,hr,ne,nd,rfl,rfl⟩ := ih simple
      exact ⟨v,_,_,_,_,_,_,.cons edge hl,hc,hr,ne,nd,rfl,by ring⟩

/-- Only cycles from which the destination can be reached matter. -/
def Safe (E : V → Finset V) (w : V → V → ℝ) (t : V) : Prop :=
  ∀ v cycle y, Walk E w v v cycle y → cycle.Nodup →
    ∀ r z, Walk E w v t r z → 0 ≤ y

/-- (6.22) Remove a nonnegative cycle until no vertex is repeated. -/
theorem Walk.simplify {p : List V} {c : ℝ} (a : Walk E w s t p c) (safe : Safe E w t) :
    ∃ q d, Walk E w s t q d ∧ (q ++ [t]).Nodup ∧ d ≤ c := by
  by_cases simple : (p ++ [t]).Nodup
  · exact ⟨_,_,a,simple,le_rfl⟩
  obtain ⟨v,l,cycle,r,x,y,z,hl,hc,hr,ne,nd,eq,ec⟩ := a.repeated simple
  have pos := safe v cycle y hc nd r z hr
  obtain ⟨q,d,hq,nq,le⟩ := (hl.append hr).simplify safe
  exact ⟨q,d,hq,nq,by linarith⟩
termination_by p.length
decreasing_by
  have := List.length_pos_iff.mpr ne
  simp only [eq,List.length_append]
  omega

variable [DecidableEq V]

/-- (6.23) The bounded-edge recurrence, using infinity for absent routes. -/
noncomputable def opt (E : V → Finset V) (w : V → V → ℝ) (t : V) :
    ℕ → V → WithTop ℝ
  | 0, v => if v = t then 0 else ⊤
  | i + 1, v => min (opt E w t i v)
      ((E v).inf fun u => (w v u : WithTop ℝ) + opt E w t i u)

/-- Exact threshold semantics, including negative edges and unreachable vertices. -/
theorem opt_iff (i : ℕ) :
    opt E w t i v ≤ (c : WithTop ℝ) ↔
      ∃ p d, Walk E w v t p d ∧ p.length ≤ i ∧ d ≤ c := by
  induction i generalizing v c with
  | zero =>
    rw [opt]
    constructor
    · intro h
      split at h
      · next eq =>
        subst v
        exact ⟨[],0,.nil _,le_rfl,WithTop.coe_le_coe.mp h⟩
      · exact (not_le_of_gt (WithTop.coe_lt_top _) h).elim
    · rintro ⟨p,d,path,len,bound⟩
      have : p = [] := by simpa using len
      subst p
      cases path
      rw [if_pos rfl]
      exact WithTop.coe_le_coe.mpr bound
  | succ i ih =>
    rw [opt, min_le_iff, Finset.inf_le_iff (WithTop.coe_lt_top _)]
    constructor
    · rintro (old | ⟨u,edge,h⟩)
      · obtain ⟨p,d,path,len,le⟩ := ih.mp old
        exact ⟨p,d,path,by omega,le⟩
      · have le : opt E w t i u ≤ ((c - w v u : ℝ) : WithTop ℝ) := by
          apply (WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := w v u))).mp
          rw [← WithTop.coe_add, add_sub_cancel]
          exact h
        obtain ⟨p,d,path,len,le'⟩ := ih.mp le
        exact ⟨_,_,.cons edge path, by simp [len], by linarith⟩
    · rintro ⟨p,d,path,len,le⟩
      cases path with
      | nil => exact .inl (ih.mpr ⟨[],0,.nil _,Nat.zero_le _,le⟩)
      | @cons x y _ q b edge tail =>
        have sub := (ih (v := y) (c := b)).mpr ⟨_,_,tail,by simp at len; omega,le_rfl⟩
        refine .inr ⟨y,edge,le_trans (add_le_add_left sub (w _ _ : WithTop ℝ)) ?_⟩
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le

theorem opt_attained {i : ℕ} (h : opt E w t i v = (c : WithTop ℝ)) :
    ∃ p, Walk E w v t p c ∧ p.length ≤ i := by
  obtain ⟨p,d,path,len,le⟩ := (opt_iff _).mp h.le
  have bound : opt E w t i v ≤ (d : WithTop ℝ) := (opt_iff _).mpr ⟨p,d,path,len,le_rfl⟩
  rw [h] at bound
  have := le_antisymm le (WithTop.coe_le_coe.mp bound)
  subst d
  exact ⟨p,path,len⟩

/-- (6.30) Repeating a negative cycle eventually beats every real threshold. -/
theorem tends_to_neg_inf (cycle : Walk E w v v p c) (neg : c < 0)
    (exit : Walk E w v t q d) (b : ℝ) :
    ∃ N, ∀ i ≥ N, opt E w t i v < (b : WithTop ℝ) := by
  have pump (n : ℕ) : ∃ r, Walk E w v t r (n*c+d) := by
    induction n with
    | zero => exact ⟨q,by simpa using exit⟩
    | succ n ih =>
      obtain ⟨r,h⟩ := ih
      exact ⟨p ++ r, by convert cycle.append h using 1; push_cast; ring⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((d-b)/(-c))
  have small : n*c+d < b := by
    have := (div_lt_iff₀ (neg_pos.mpr neg)).mp hn
    linarith
  obtain ⟨r,hr⟩ := pump n
  exact ⟨r.length, fun i hi => lt_of_le_of_lt ((opt_iff i).mpr ⟨r,_,hr,hi,le_rfl⟩)
    (WithTop.coe_lt_coe.mpr small)⟩

variable [Fintype V]

/-- (6.24) At n−1 iterations the result is no greater than the cost of any walk. -/
theorem shortest_bound (safe : Safe E w t) (path : Walk E w v t p c) :
    opt E w t (Fintype.card V - 1) v ≤ (c : WithTop ℝ) := by
  obtain ⟨q,d,hq,nd,le⟩ := path.simplify safe
  have := nd.length_le_card
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  exact (opt_iff _).mpr ⟨q,d,hq,by omega,le⟩

theorem shortest_exists (safe : Safe E w t) (path : Walk E w v t p c) :
    ∃ q d, Walk E w v t q d ∧ (q ++ [t]).Nodup ∧ q.length ≤ Fintype.card V - 1 ∧
      ∀ p c, Walk E w v t p c → d ≤ c := by
  obtain ⟨d,hd,_⟩ := WithTop.le_coe_iff.mp (shortest_bound safe path)
  obtain ⟨q,hq,_⟩ := opt_attained hd
  obtain ⟨r,e,hr,nd,le⟩ := hq.simplify safe
  have count := nd.length_le_card
  simp at count
  refine ⟨r,e,hr,nd,by omega,?_⟩
  intro p c hp
  have := shortest_bound safe hp
  rw [hd] at this
  exact le.trans (WithTop.coe_le_coe.mp this)

omit [Fintype V] in
theorem opt_mono {i j : ℕ} (h : i ≤ j) :
    opt E w t j v ≤ opt E w t i v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [opt]; exact (min_le_left _ _).trans ih

/-- (6.31) The whole table stabilizes, including infinity entries. -/
theorem stable (safe : Safe E w t) {i : ℕ} (hi : Fintype.card V - 1 ≤ i) :
    opt E w t i = opt E w t (Fintype.card V - 1) := by
  funext v
  apply le_antisymm (opt_mono hi)
  by_cases inf : opt E w t i v = ⊤
  · rw [inf]; exact le_top
  obtain ⟨c,eq⟩ := WithTop.ne_top_iff_exists.mp inf
  obtain ⟨p,hp,_⟩ := opt_attained eq.symm
  rw [← eq]
  exact shortest_bound safe hp

omit [Fintype V] in
theorem fixed_forever {i : ℕ} (h : opt E w t (i+1) = opt E w t i) {j : ℕ} (le : i ≤ j) :
    opt E w t j = opt E w t i := by
  induction le with
  | refl => rfl
  | step _ ih =>
    funext x
    rw [opt, ih]
    exact congrFun h x

/-- (6.32) No negative cycle can reach t exactly when two successive tables
agree by round n. -/
theorem safe_iff_fixed :
    Safe E w t ↔ opt E w t (Fintype.card V) = opt E w t (Fintype.card V - 1) := by
  constructor
  · exact fun safe => stable safe (by omega)
  · intro eq a p c cycle _ q d exit
    have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
    let i := Fintype.card V - 1
    have fixed : opt E w t (i+1) = opt E w t i := by
      have : i + 1 = Fintype.card V := by unfold i; omega
      rw [this]; exact eq
    by_contra! neg
    have fin : opt E w t (i + q.length) a ≤ (d : WithTop ℝ) :=
      (opt_iff _).mpr ⟨q,d,exit,by omega,le_rfl⟩
    rw [fixed_forever fixed (by omega : i ≤ i + q.length)] at fin
    obtain ⟨b,hb,_⟩ := WithTop.le_coe_iff.mp fin
    obtain ⟨N,hN⟩ := tends_to_neg_inf cycle neg exit b
    have small := hN (i + N) (by omega)
    rw [fixed_forever fixed (by omega : i ≤ i + N), hb] at small
    exact (lt_irrefl _ small)

/-- (6.33) An improving n-edge optimum exhibits a negative simple cycle
on the stored walk, with a suffix continuing to the sink. -/
theorem improving_cycle (improved : opt E w t (Fintype.card V) v ≠
    opt E w t (Fintype.card V - 1) v) :
    ∃ p c a l cycle r x y z, Walk E w v t p c ∧ p.length = Fintype.card V ∧
      opt E w t (Fintype.card V) v = (c : WithTop ℝ) ∧
      p = l ++ cycle ++ r ∧ Walk E w v a l x ∧ Walk E w a a cycle y ∧
      Walk E w a t r z ∧ cycle.Nodup ∧ y < 0 := by
  have strict := lt_of_le_of_ne (opt_mono (Nat.sub_le (Fintype.card V) 1)) improved
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt strict)
  obtain ⟨p,path,len⟩ := opt_attained hc.symm
  rw [← hc] at strict
  have cheaper : ∀ q d, Walk E w v t q d → q.length < Fintype.card V → c < d := by
    intro q d hq short
    exact WithTop.coe_lt_coe.mp (strict.trans_le ((opt_iff _).mpr ⟨q,d,hq,by omega,le_rfl⟩))
  have full : p.length = Fintype.card V :=
    le_antisymm len (le_of_not_gt fun h => (lt_irrefl _) (cheaper p c path h))
  have dup : ¬ (p ++ [t]).Nodup := by
    intro nd
    have := nd.length_le_card
    simp [full] at this
  obtain ⟨a,l,cycle,r,x,y,z,hl,hcycle,hr,ne,nd,eq,ec⟩ := path.repeated dup
  have pos := List.length_pos_iff.mpr ne
  have short : (l ++ r).length < Fintype.card V := by
    simp only [eq,List.length_append] at full ⊢
    omega
  have := cheaper _ _ (hl.append hr) short
  exact ⟨p,c,a,l,cycle,r,x,y,z,path,full,hc.symm,eq,hl,hcycle,hr,nd,by linarith⟩

/- (6.27) The last pointer update closes a strictly improving edge against
the pre-update potential. The other pointer inequalities telescope. -/
omit [DecidableEq V] [Fintype V] in
theorem pointer_cycle (M : V → ℝ) (P : V → Finset V)
    (inv : ∀ a b, b ∈ P a → w a b + M b ≤ M a)
    (chain : Walk P w u v p c) (improve : w v u + M u < M v) : w v u + c < 0 := by
  have sum : c + M v ≤ M u := by
    clear improve
    induction chain with
    | nil => simp
    | cons e _ ih =>
      rw [add_assoc]
      exact (add_le_add_left ih _).trans (inv _ _ e)
  linarith

omit [DecidableEq V] [Fintype V] in
theorem pointer_path (M : V → ℝ) (P : V → Finset V) (sink : M t = 0)
    (tight : ∀ a b, b ∈ P a → M a = w a b + M b)
    (chain : Walk P w v t p c) : M v = c := by
  induction chain with
  | nil => exact sink
  | cons edge _ ih => rw [tight _ _ edge, ih sink]

/-- (6.24–25, 6.34) Row scans charge one comparison per edge per round.
A dense implementation instead visits every ordered pair. -/
theorem operation_counts (n m : ℕ) :
    (n-1)*n*n ≤ n^3 ∧ (n-1)*m ≤ n*m ∧ n*m = m*n := by
  rw [pow_succ, pow_two]
  exact ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),
    Nat.mul_le_mul_right _ (Nat.sub_le _ _), Nat.mul_comm _ _⟩

/-! ### In-place relaxations -/

section
omit [Fintype V]

def Sound (E : V → Finset V) (w : V → V → ℝ) (t : V) (M : V → WithTop ℝ) : Prop :=
  ∀ v (c : ℝ), M v = (c : WithTop ℝ) → ∃ p, Walk E w v t p c

noncomputable def relax (w : V → V → ℝ) (M : V → WithTop ℝ) (e : V × V) :=
  Function.update M e.1 (min (M e.1) ((w e.1 e.2 : WithTop ℝ) + M e.2))

theorem relax_le (w : V → V → ℝ) (M : V → WithTop ℝ) (e : V × V) : relax w M e ≤ M := by
  intro v
  by_cases eq : v = e.1
  · subst v; simp [relax]
  · simp [relax, eq]

theorem Sound.relaxation {M : V → WithTop ℝ} (sound : Sound E w t M)
    {e : V × V} (edge : e.2 ∈ E e.1) : Sound E w t (relax w M e) := by
  intro v c h
  by_cases eq : v = e.1
  · subst v
    rw [relax, Function.update_self] at h
    rcases min_choice (M e.1) ((w e.1 e.2 : WithTop ℝ) + M e.2) with old | new
    · exact sound _ _ (old.symm.trans h)
    · rw [new] at h
      by_cases inf : M e.2 = ⊤
      · simp [inf] at h
      obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp inf
      obtain ⟨p,hp⟩ := sound e.2 d hd.symm
      rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
      subst c
      exact ⟨_, .cons edge hp⟩
  · exact sound _ _ (by simpa [relax,eq] using h)

noncomputable def sweep (w : V → V → ℝ) (edges : List (V × V)) (M : V → WithTop ℝ) :=
  edges.foldl (relax w) M

theorem sweep_le (w : V → V → ℝ) (edges : List (V × V)) (M : V → WithTop ℝ) :
    sweep w edges M ≤ M := by
  induction edges generalizing M with
  | nil => exact le_rfl
  | cons e edges ih => exact (ih _).trans (relax_le w M e)

theorem sweep_edge {edges : List (V × V)} (edge : (u,v) ∈ edges) (M : V → WithTop ℝ) :
    sweep w edges M u ≤ (w u v : WithTop ℝ) + M v := by
  induction edges generalizing M with
  | nil => contradiction
  | cons e edges ih =>
    rcases List.mem_cons.mp edge with eq | tail
    · subst e
      apply le_trans (sweep_le w edges (relax w M (u,v)) u)
      simp [relax]
    · exact le_trans (ih tail _) (add_le_add_left (relax_le _ _ _ _) _)

theorem sweep_sound {M : V → WithTop ℝ} (sound : Sound E w t M) (edges : List (V × V))
    (ok : ∀ e ∈ edges, e.2 ∈ E e.1) : Sound E w t (sweep w edges M) := by
  induction edges generalizing M with
  | nil => exact sound
  | cons e edges ih =>
    exact ih (sound.relaxation (ok e List.mem_cons_self)) (fun _ h => ok _ (List.mem_cons_of_mem _ h))

/-- (6.26) In-place updates preserve walk witnesses and can only improve
on the bounded-edge recurrence. Infinite entries need no witness. -/
theorem in_place (edges : List (V × V)) (ok : ∀ a b, (a,b) ∈ edges ↔ b ∈ E a) (n : ℕ) :
    let M := (sweep w edges)^[n] (opt E w t 0)
    Sound E w t M ∧ M ≤ opt E w t n := by
  induction n with
  | zero =>
    exact ⟨fun _ _ h => by obtain ⟨p,hp,_⟩ := opt_attained h; exact ⟨p,hp⟩, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨sweep_sound ih.1 edges (fun e h => (ok _ _).mp h), ?_⟩
    intro x
    rw [opt]
    apply le_min ((sweep_le _ _ _ x).trans (ih.2 x))
    exact Finset.le_inf_iff.mpr fun y e =>
      (sweep_edge ((ok _ _).mpr e) _).trans (add_le_add_left (ih.2 y) _)

end

/-! ### The augmented graph -/

def augmented (E : V → Finset V) : Option V → Finset (Option V)
  | none => ∅
  | some v => insert none ((E v).image some)

noncomputable def weights (w : V → V → ℝ) : Option V → Option V → ℝ
  | some u, some v => w u v
  | _, _ => 0

omit [Fintype V] in
theorem Walk.lift (h : Walk E w u v p c) :
    Walk (augmented E) (weights w) (some u) (some v) (p.map some) c := by
  induction h with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (by simp [augmented,edge]) ih

omit [Fintype V] in
private theorem lower {x y : Option V} {q : List (Option V)}
    (h : Walk (augmented E) (weights w) x y q c) (dest : y = some t) :
    ∃ a p, x = some a ∧ q = p.map some ∧ Walk E w a t p c := by
  induction h with
  | nil => exact ⟨t,[],dest,rfl,.nil _⟩
  | @cons a b z q d edge next ih =>
    obtain ⟨v,p,rfl,rfl,hp⟩ := ih dest
    cases a with
    | none => simp [augmented] at edge
    | some a => exact ⟨a,a :: p,rfl,rfl,.cons (by simpa [augmented] using edge) hp⟩

/- (6.29) Every original vertex has a zero-cost edge to the new sink, which
has no outgoing edge. This makes all negative cycles detectable. -/
omit [Fintype V] in
theorem augmented_safe : Safe (augmented E) (weights w) none ↔
    ∀ v p c, Walk E w v v p c → p.Nodup → 0 ≤ c := by
  constructor
  · intro h a p c cycle nd
    have nd' : (p.map some).Nodup := nd.map (Option.some_injective _)
    have exit : Walk (augmented E) (weights w) (some a) none [some a] 0 := by
      simpa [weights] using (Walk.cons (w := weights w) (E := augmented E)
        (x := some a) (y := none) (by simp [augmented]) (.nil none))
    exact h _ _ _ cycle.lift nd' _ _ exit
  · intro h a q c cycle nd _ _ _
    cases a with
    | none =>
      cases cycle with
      | nil => exact le_rfl
      | cons edge _ => simp [augmented] at edge
    | some a =>
      obtain ⟨b,p,eq,rfl,hp⟩ := lower cycle rfl
      cases eq
      exact h _ _ _ hp (List.Nodup.of_map _ nd)

/- (6.35–36) A round witnessed by a simple path with at least i edges
must precede round n. Removing dormant pointers is charged to creations. -/
omit [DecidableEq V] in
theorem dormant_bound {i : ℕ} (simple : (p ++ [t]).Nodup) (trigger : i ≤ p.length) :
    i < Fintype.card V := by
  have := simple.length_le_card
  simp at this
  omega

theorem dormant_charges {removed updates n m : ℕ}
    (credits : removed ≤ updates) (work : updates ≤ n*m) : removed + updates ≤ 2*n*m := by
  rw [Nat.mul_assoc]
  omega

end Kleinberg.Dynamic.BellmanFord
