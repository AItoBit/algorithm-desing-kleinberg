import Mathlib.Tactic

/-! # §4.5. Minimum spanning trees

Edges have identities, so parallel edges are allowed. A two-coloring is
constant on each connected component exactly when it respects every edge.
We use this cut formulation to exchange edges without assuming unique paths.
The objective in the network design problem uses positive real costs.
-/

namespace Kleinberg.Greedy.SpanningTree
open Finset
open scoped Classical
variable {E V : Type}

structure Graph (E V : Type) where
  edges : Finset E
  a : E → V
  b : E → V
  cost : E → ℝ

namespace Graph
variable (G : Graph E V) {S T : Finset E} {e f : E}

def Same (p : V → Prop) (e : E) := p (G.a e) ↔ p (G.b e)
def Respects (S : Finset E) (p : V → Prop) := ∀ f ∈ S, G.Same p f
def Joins (S : Finset E) (e : E) := ∀ p, G.Respects S p → G.Same p e
def Connected (S : Finset E) := ∀ p, G.Respects S p → ∀ u v, p u ↔ p v

inductive Walk (S : Finset E) (x : V) : V → Prop where
  | start : Walk S x x
  | forward (f : E) (h : f ∈ S) : Walk S x (G.a f) → Walk S x (G.b f)
  | backward (f : E) (h : f ∈ S) : Walk S x (G.b f) → Walk S x (G.a f)

theorem joins_iff : G.Joins S e ↔ G.Walk S (G.a e) (G.b e) := by
  constructor
  · intro h
    exact (h (G.Walk S (G.a e)) (fun f hf => ⟨.forward f hf, .backward f hf⟩)).mp .start
  · intro h p hp
    unfold Same
    generalize G.b e = y at h ⊢
    induction h with
    | start => rfl
    | forward f hf _ ih => exact ih.trans (hp f hf)
    | backward f hf _ ih => exact ih.trans (hp f hf).symm

def Tree (T : Finset E) := G.Connected T ∧ ∀ e ∈ T, ¬ G.Connected (T.erase e)
def Minimum (T : Finset E) :=
  T ⊆ G.edges ∧ G.Connected T ∧
  ∀ S ⊆ G.edges, G.Connected S → ∑ f ∈ T, G.cost f ≤ ∑ f ∈ S, G.cost f

theorem exists_minimum (h : G.Connected G.edges) : ∃ T, G.Minimum T := by
  let family := G.edges.powerset.filter G.Connected
  have he : G.edges ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩
  obtain ⟨T, ht, opt⟩ := exists_min_image family (fun S => ∑ f ∈ S, G.cost f) ⟨_, he⟩
  exact ⟨T, mem_powerset.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2,
    fun S hs hc => opt S (mem_filter.mpr ⟨mem_powerset.mpr hs, hc⟩)⟩

/-- (4.16) Every minimum positive-cost network is a spanning tree. -/
theorem minimum_tree (pos : ∀ f ∈ G.edges, 0 < G.cost f) (ht : G.Minimum T) :
    G.Tree T := by
  refine ⟨ht.2.1, fun f hf hc => ?_⟩
  have h := ht.2.2 _ ((erase_subset f T).trans ht.1) hc
  have hsum := add_sum_erase T G.cost hf
  linarith [pos f (ht.1 hf)]

theorem exchange (ht : G.Connected T) (h : G.Joins (insert e (T.erase f)) f) :
    G.Connected (insert e (T.erase f)) := by
  intro p hp
  apply ht p
  intro g hg
  by_cases eq : g = f
  · subst g
    exact h p hp
  · exact hp g (mem_insert_of_mem (mem_erase.mpr ⟨eq,hg⟩))

/-- If f is indispensable for a connection, inserting that connection
reconnects the endpoints of f. The auxiliary cut is a symmetric difference. -/
theorem pivot (h : G.Joins S e) (hn : ¬ G.Joins (S.erase f) e) :
    G.Joins (insert e (S.erase f)) f := by
  unfold Joins at hn
  push_neg at hn
  obtain ⟨p,hp,he⟩ := hn
  have hf : ¬ G.Same p f := by
    intro hpf
    apply he
    apply h p
    intro g hg
    by_cases eq : g = f
    · exact eq.symm ▸ hpf
    · exact hp g (mem_erase.mpr ⟨eq,hg⟩)
  intro q hq
  have qe := hq e (mem_insert_self _ _)
  by_contra qf
  have hx : G.Same (fun x => p x ↔ q x) e := by
    apply h
    intro g hg
    by_cases eq : g = f
    · subst g
      unfold Same at *
      tauto
    · have a := hp g (mem_erase.mpr ⟨eq,hg⟩)
      have b := hq g (mem_insert_of_mem (mem_erase.mpr ⟨eq,hg⟩))
      exact iff_congr a b
  unfold Same at hx qe he
  tauto

theorem exchange_cost (ht : G.Minimum T) (he : e ∈ G.edges) (hne : e ∉ T)
    (hf : f ∈ T) (h : G.Joins (insert e (T.erase f)) f) : G.cost f ≤ G.cost e := by
  have opt := ht.2.2 _ (insert_subset he ((erase_subset f T).trans ht.1))
    (G.exchange ht.2.1 h)
  rw [sum_insert (fun h => hne (mem_of_mem_erase h))] at opt
  linarith [add_sum_erase T G.cost hf]

/-- (4.17) A uniquely cheapest crossing edge is forced. -/
theorem cut (ht : G.Minimum T) (he : e ∈ G.edges) (p : V → Prop) (hx : ¬ G.Same p e)
    (light : ∀ f ∈ G.edges, ¬ G.Same p f → f ≠ e → G.cost e < G.cost f) : e ∈ T := by
  by_contra hne
  have h : G.Joins T e := fun q hq => ht.2.1 q hq _ _
  let family := T.powerset.filter (fun S => G.Joins S e)
  have heT : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨P,hP,minP⟩ := exists_min_image family card ⟨_,heT⟩
  have sub := mem_powerset.mp (mem_filter.mp hP).1
  have path := (mem_filter.mp hP).2
  have hp : ¬ G.Respects P p := fun hp => hx (path p hp)
  unfold Respects at hp
  push_neg at hp
  obtain ⟨f,hf,hxf⟩ := hp
  have ne : f ≠ e := fun eq => hne (eq ▸ sub hf)
  apply (light f (ht.1 (sub hf)) hxf ne).not_ge
  apply G.exchange_cost ht he hne (sub hf)
  have hmin : ¬ G.Joins (P.erase f) e := fun hc =>
    (card_erase_lt_of_mem hf).not_ge (minP _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f _).trans sub),hc⟩))
  exact fun q hq => G.pivot path hmin q (fun g hg =>
    hq g (insert_subset_insert e (erase_subset_erase f sub) hg))

noncomputable def cheaper (e : E) := G.edges.filter fun f => G.cost f < G.cost e

/-- (4.20) A strictly cheaper alternate path excludes an edge. -/
theorem cycle (ht : G.Minimum T) (tree : G.Tree T) (path : G.Joins (G.cheaper e) e) :
    e ∉ T := by
  intro he
  have hn := tree.2 e he
  unfold Connected at hn
  push_neg at hn
  obtain ⟨p,hp,x,y,hxy⟩ := hn
  have hx : ¬ G.Same p e := by
    intro eq
    have hi := ht.2.1 p (fun g hg => by
      by_cases h : g = e
      · exact h.symm ▸ eq
      · exact hp g (mem_erase.mpr ⟨h,hg⟩)) x y
    tauto
  have hh : ¬ G.Respects (G.cheaper e) p := fun h => hx (path p h)
  unfold Respects at hh
  push_neg at hh
  obtain ⟨f,hf,hxf⟩ := hh
  obtain ⟨fg,lt⟩ := mem_filter.mp hf
  have ne : f ≠ e := fun h => lt.ne (congrArg G.cost h)
  have ft : f ∉ T := fun h => hxf (hp f (mem_erase.mpr ⟨ne,h⟩))
  apply lt.not_ge
  apply G.exchange_cost ht fg ft he
  apply G.pivot (S := T) (fun q hq => ht.2.1 q hq _ _)
  exact fun h => hxf (h p hp)

/-- (4.41) Test membership by a single cheaper-edge reachability query. -/
theorem membership (ht : G.Minimum T) (tree : G.Tree T) (he : e ∈ G.edges)
    (inj : Set.InjOn G.cost ↑G.edges) :
    e ∉ T ↔ G.Walk (G.cheaper e) (G.a e) (G.b e) := by
  rw [← G.joins_iff]
  refine ⟨fun hn => ?_, G.cycle ht tree⟩
  intro p hp
  by_contra hx
  apply hn
  apply G.cut ht he p hx
  intro f hf hxf ne
  exact lt_of_le_of_ne (le_of_not_gt (fun h =>
    hxf (hp f (mem_filter.mpr ⟨hf,h⟩)))) (fun h => ne (inj hf he h.symm))

/-- A spanning subgraph of a tree must already contain every tree edge. -/
theorem eq_tree (tree : G.Tree T) (sub : S ⊆ T) (conn : G.Connected S) : S = T := by
  refine Subset.antisymm sub ?_
  intro f hf
  by_contra hn
  apply tree.2 f hf
  exact fun p hp => conn p (fun g hg => hp g
    (mem_erase.mpr ⟨fun eq => hn (eq ▸ hg), sub hg⟩))

/-- The scan skips edges whose endpoints are already joined. Prim's choice
uses a frontier which is a union of current components. -/
def Kruskal (S : Finset E) (e : E) :=
  e ∈ G.edges ∧ ¬ G.Joins S e ∧
  ∀ f ∈ G.edges, ¬ G.Joins S f → G.cost e ≤ G.cost f
def Prim (S : Finset E) (e : E) :=
  e ∈ G.edges ∧ ∃ p, G.Respects S p ∧ ¬ G.Same p e ∧
    ∀ f ∈ G.edges, ¬ G.Same p f → G.cost e ≤ G.cost f

theorem kruskal_choice (h : G.Kruskal S e) : G.Prim S e := by
  obtain ⟨he, hn, hmin⟩ := h
  unfold Joins at hn
  push_neg at hn
  obtain ⟨p,hp,hx⟩ := hn
  exact ⟨he,p,hp,hx,fun f hf hxf => hmin f hf (fun j => hxf (j p hp))⟩

theorem prim_safe (ht : G.Minimum T) (inj : Set.InjOn G.cost ↑G.edges)
    (h : G.Prim S e) : e ∈ T := by
  obtain ⟨he,p,_,hx,least⟩ := h
  exact G.cut ht he p hx fun f hf hxf ne =>
    lt_of_le_of_ne (least f hf hxf) (fun eq => ne (inj hf he eq.symm))

inductive Grow (rule : Finset E → E → Prop) : Finset E → Prop where
  | start : Grow rule ∅
  | add {A e} : Grow rule A → rule A e → Grow rule (insert e A)

theorem greedy_optimum {rule : Finset E → E → Prop}
    (good : ∀ {A e}, rule A e → G.Prim A e)
    (pos : ∀ f ∈ G.edges, 0 < G.cost f) (inj : Set.InjOn G.cost ↑G.edges)
    (hg : G.Connected G.edges) (run : Grow rule S) (done : G.Connected S) :
    G.Minimum S := by
  obtain ⟨T,ht⟩ := G.exists_minimum hg
  have sub : S ⊆ T := by
    clear done
    induction run with
    | start => exact empty_subset _
    | add _ h ih => exact insert_subset (G.prim_safe ht inj (good h)) ih
  exact (G.eq_tree (G.minimum_tree pos ht) sub done).symm ▸ ht

/-- (4.18) Every completed Kruskal run is optimal. -/
theorem kruskal_optimum (pos : ∀ f ∈ G.edges, 0 < G.cost f) (inj : Set.InjOn G.cost ↑G.edges)
    (hg : G.Connected G.edges) (run : Grow G.Kruskal S) (done : G.Connected S) :
    G.Minimum S := G.greedy_optimum (fun h => G.kruskal_choice h) pos inj hg run done

/-- (4.19) Prim, including any implementation that chooses a light cut edge. -/
theorem prim_optimum (pos : ∀ f ∈ G.edges, 0 < G.cost f) (inj : Set.InjOn G.cost ↑G.edges)
    (hg : G.Connected G.edges) (run : Grow G.Prim S) (done : G.Connected S) :
    G.Minimum S := G.greedy_optimum (fun h => h) pos inj hg run done

theorem grow_terminates {S : Finset E} (hg : G.Connected G.edges) (sub : S ⊆ G.edges)
    (run : Grow G.Kruskal S) : ∃ T, Grow G.Kruskal T ∧ G.Connected T := by
  by_cases done : G.Connected S
  · exact ⟨_,run,done⟩
  let choices := G.edges.filter fun e => ¬ G.Joins S e
  have someChoice : choices.Nonempty := by
    by_contra hn
    apply done
    intro p hp
    apply hg p
    intro f hf
    by_contra hx
    exact hn ⟨f,mem_filter.mpr ⟨hf,fun j => hx (j p hp)⟩⟩
  obtain ⟨e,he,hmin⟩ := exists_min_image choices G.cost someChoice
  obtain ⟨eg,hne⟩ := mem_filter.mp he
  have hs : e ∉ S := fun h => hne (fun p hp => hp e h)
  have hc : G.Kruskal S e := ⟨eg,hne,fun f hf hn => hmin f (mem_filter.mpr ⟨hf,hn⟩)⟩
  exact grow_terminates hg (insert_subset eg sub) (run.add hc)
termination_by G.edges.card - S.card
decreasing_by
  have h := card_le_card (insert_subset eg sub)
  rw [card_insert_of_notMem hs] at h ⊢
  omega

/-- Prim's actual frontier consists of vertices reachable from a fixed root. -/
def Reached (root : V) (S : Finset E) (x : V) := G.Walk S root x

theorem reached_respects (root : V) (S : Finset E) :
    G.Respects S (G.Reached root S) := fun f hf => ⟨.forward f hf,.backward f hf⟩

theorem reached_all (root : V) (S : Finset E) :
    G.Connected S ↔ ∀ x, G.Reached root S x := by
  constructor
  · intro h x
    exact (h _ (G.reached_respects root S) root x).mp .start
  · intro h p hp x y
    have same (z : V) : p root ↔ p z := by
      have hz := h z
      unfold Reached at hz
      induction hz with
      | start => rfl
      | forward f hf _ ih => exact ih.trans (hp f hf)
      | backward f hf _ ih => exact ih.trans (hp f hf).symm
    exact (same x).symm.trans (same y)

def FromRoot (root : V) (S : Finset E) (e : E) :=
  e ∈ G.edges ∧ ¬ G.Same (G.Reached root S) e ∧
  ∀ f ∈ G.edges, ¬ G.Same (G.Reached root S) f → G.cost e ≤ G.cost f

theorem rooted_safe (root : V) (h : G.FromRoot root S e) : G.Prim S e :=
  ⟨h.1,_,G.reached_respects root S,h.2.1,h.2.2⟩

theorem prim_terminates (root : V) {S : Finset E} (hg : G.Connected G.edges)
    (sub : S ⊆ G.edges) (run : Grow (G.FromRoot root) S) :
    ∃ T, Grow (G.FromRoot root) T ∧ G.Connected T := by
  by_cases done : G.Connected S
  · exact ⟨_,run,done⟩
  let choices := G.edges.filter fun e => ¬ G.Same (G.Reached root S) e
  have someChoice : choices.Nonempty := by
    by_contra hn
    apply done
    rw [G.reached_all root S]
    have respect : G.Respects G.edges (G.Reached root S) := by
      intro f hf
      by_contra h
      exact hn ⟨f,mem_filter.mpr ⟨hf,h⟩⟩
    exact fun x => (hg _ respect root x).mp .start
  obtain ⟨e,he,hmin⟩ := exists_min_image choices G.cost someChoice
  obtain ⟨eg,hne⟩ := mem_filter.mp he
  have hs : e ∉ S := fun h => hne (G.reached_respects root S e h)
  have hc : G.FromRoot root S e := ⟨eg,hne,fun f hf hn => hmin f (mem_filter.mpr ⟨hf,hn⟩)⟩
  exact prim_terminates root hg (insert_subset eg sub) (run.add hc)
termination_by G.edges.card - S.card
decreasing_by
  have h := card_le_card (insert_subset eg sub)
  rw [card_insert_of_notMem hs] at h ⊢
  omega

theorem rooted_prim_mst (root : V) (hg : G.Connected G.edges)
    (pos : ∀ f ∈ G.edges, 0 < G.cost f) (inj : Set.InjOn G.cost ↑G.edges) :
    ∃ T, Grow (G.FromRoot root) T ∧ G.Tree T ∧ G.Minimum T := by
  obtain ⟨T,hr,hd⟩ := G.prim_terminates root hg (empty_subset _) .start
  have ht := G.greedy_optimum (fun h => G.rooted_safe root h) pos inj hg hr hd
  exact ⟨T,hr,G.minimum_tree pos ht,ht⟩

/-- Reverse-delete skips bridges, which stay bridges as the graph shrinks. -/
def Delete (S : Finset E) (e : E) :=
  e ∈ S ∧ G.Connected (S.erase e) ∧
  ∀ f ∈ S, G.Connected (S.erase f) → G.cost f ≤ G.cost e

theorem deletion_safe (hg : G.Connected S) (sub : S ⊆ G.edges)
    (inj : Set.InjOn G.cost ↑G.edges) (step : G.Delete S e) :
    G.Joins (G.cheaper e) e := by
  obtain ⟨he,hc,hmax⟩ := step
  let family := (S.erase e).powerset.filter (fun P => G.Joins P e)
  have hh : S.erase e ∈ family :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun p hp => hc p hp _ _⟩
  obtain ⟨P,hP,hmin⟩ := exists_min_image family card ⟨_,hh⟩
  have ps := mem_powerset.mp (mem_filter.mp hP).1
  have path := (mem_filter.mp hP).2
  intro p hp
  apply path p
  intro f hf
  obtain ⟨ne,fs⟩ := mem_erase.mp (ps hf)
  have hn : ¬ G.Joins (P.erase f) e := fun h =>
    (card_erase_lt_of_mem hf).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f _).trans ps),h⟩))
  have link := G.pivot path hn
  have hdel : G.Connected (S.erase f) := by
    intro q hq
    apply hg q
    intro g gs
    by_cases eq : g = f
    · subst g
      apply link q
      exact fun a ha => hq a (insert_subset (mem_erase.mpr ⟨ne.symm,he⟩)
        (erase_subset_erase f (ps.trans (erase_subset _ _))) ha)
    · exact hq g (mem_erase.mpr ⟨eq,gs⟩)
  exact hp f (mem_filter.mpr ⟨sub fs,lt_of_le_of_ne (hmax f fs hdel)
    (fun h => ne (inj (sub fs) (sub he) h))⟩)

inductive Shrink : Finset E → Prop where
  | start : Shrink G.edges
  | remove {S e} : Shrink S → G.Delete S e → Shrink (S.erase e)

/-- (4.21) Once every remaining edge is a bridge, the cost is minimum. -/
theorem reverse_delete (pos : ∀ f ∈ G.edges, 0 < G.cost f) (inj : Set.InjOn G.cost ↑G.edges)
    (hg : G.Connected G.edges) (run : G.Shrink S) (done : G.Tree S) :
    G.Minimum S := by
  obtain ⟨T,ht⟩ := G.exists_minimum hg
  have inv : S ⊆ G.edges ∧ G.Connected S ∧ T ⊆ S := by
    clear done
    induction run with
    | start => exact ⟨Subset.refl _,hg,ht.1⟩
    | @remove A e _ h ih =>
      have hn := G.cycle ht (G.minimum_tree pos ht) (G.deletion_safe ih.2.1 ih.1 inj h)
      exact ⟨(erase_subset e A).trans ih.1,h.2.1,fun f hf =>
        mem_erase.mpr ⟨fun eq => hn (eq ▸ hf),ih.2.2 hf⟩⟩
  exact G.eq_tree done inv.2.2 ht.2.1 ▸ ht

theorem shrink_terminates {S : Finset E} (hc : G.Connected S)
    (run : G.Shrink S) : ∃ T, G.Shrink T ∧ G.Tree T := by
  by_cases done : G.Tree S
  · exact ⟨S, run, done⟩
  let choices := S.filter fun e => G.Connected (S.erase e)
  have nonempty : choices.Nonempty := by
    by_contra hn
    exact done ⟨hc,fun e he h => hn ⟨e,mem_filter.mpr ⟨he,h⟩⟩⟩
  obtain ⟨e,he,hmax⟩ := exists_max_image choices G.cost nonempty
  obtain ⟨es,hc'⟩ := mem_filter.mp he
  have step : G.Delete S e := ⟨es,hc',fun f hf h => hmax f (mem_filter.mpr ⟨hf,h⟩)⟩
  exact shrink_terminates hc' (run.remove step)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem es

end Graph
end Kleinberg.Greedy.SpanningTree
