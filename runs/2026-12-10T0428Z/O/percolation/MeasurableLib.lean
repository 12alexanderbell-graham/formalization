import Readings.percolation

/-!
# Percolation (O145): measurability of the connection events (reader B), run 2026-12-10T0428Z

Closes reader B's two auxiliary readings
* `ReaderB.readingEventsMeasurable` (bond and site "infinite cluster" events, countable vertex set),
* `ReaderB.readingConnMeasurable` (multigraph connection events `ConnTo M o A`, countable V and E).

Mathlib only (no OpenAI library, no challenge). The generic lemmas `PathLength`, `rtg_iff_exists_pathLength`,
`measurableSet_rtg`, `infinite_iff_escape_finset`, `measurableSet_infinite_fiber` are copied, with
renamed namespace, from OpenAI's `OAI/Probability/CriticalZ3/Basic.lean` (openai/math, pin 3344da5,
Apache License 2.0); `walk_edges_iff`, `walk_support_iff` are copied from our
`runs/2026-12-03T1228Z/O/percolation/closure/ClosureQT.lean` (which imports the challenge).
Route: reachability = `∃ n`, length-`n` reachability, each a countable union of cylinder events by
induction on `n`; "cluster infinite" = `∀` finite set `t`, `∃ y ∉ t` in the cluster (countable
intersection of countable unions, since `Finset V` is countable).
-/

namespace PercClosure

open MeasureTheory

/-! ## Generic tools (copied from OpenAI's `CriticalZ3/Basic.lean`, Apache 2.0) -/

/-- Finite path length, used solely to prove measurability of reachability. -/
def PathLengthM {V : Type*} (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, PathLengthM r n x z ∧ r z y

theorem pathLengthM_rtg {V : Type*} {r : V → V → Prop} {n : ℕ} {x y : V}
    (h : PathLengthM r n x y) : Relation.ReflTransGen r x y := by
  induction n generalizing y with
  | zero => cases h; exact .refl
  | succ n ih =>
    obtain ⟨z, hz, hy⟩ := h
    exact (ih hz).tail hy

theorem rtg_iff_exists_pathLengthM {V : Type*} {r : V → V → Prop} {x y : V} :
    Relation.ReflTransGen r x y ↔ ∃ n, PathLengthM r n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail y z _ hy ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, y, hn, hy⟩
  · rintro ⟨n, hn⟩
    exact pathLengthM_rtg hn

theorem measurableSet_rtgM {Ω : Type*} {V : Type*} [MeasurableSpace Ω] [Countable V]
    (r : Ω → V → V → Prop) (hr : ∀ x y, MeasurableSet {ω | r ω x y}) (x y : V) :
    MeasurableSet {ω | Relation.ReflTransGen (r ω) x y} := by
  have hpath (n : ℕ) (x y : V) : MeasurableSet {ω | PathLengthM (r ω) n x y} := by
    induction n generalizing x y with
    | zero => simp only [PathLengthM]; exact MeasurableSet.const _
    | succ n ih =>
      simp only [PathLengthM, Set.ofPred_exists]
      exact MeasurableSet.iUnion (fun z => (ih x z).inter (hr z y))
  simp only [rtg_iff_exists_pathLengthM, Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun n => hpath n x y)

theorem infinite_iff_escape_finsetM {V : Type*} (s : Set V) :
    s.Infinite ↔ ∀ t : Finset V, ∃ y ∈ s, y ∉ t := by
  classical
  constructor
  · exact fun hs t => hs.exists_notMem_finset t
  · intro h hs
    obtain ⟨y, hy, hn⟩ := h hs.toFinset
    exact hn (hs.mem_toFinset.mpr hy)

theorem measurableSet_infinite_fiberM {Ω : Type*} {V : Type*} [MeasurableSpace Ω] [Countable V]
    (r : Ω → V → Prop) (hr : ∀ y, MeasurableSet {ω | r ω y}) :
    MeasurableSet {ω | {y | r ω y}.Infinite} := by
  have : {ω | {y | r ω y}.Infinite} = ⋂ t : Finset V, ⋃ y : V, ({ω | r ω y} ∩ {_ω | y ∉ t}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, infinite_iff_escape_finsetM, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff]
  rw [this]
  exact MeasurableSet.iInter (fun t => MeasurableSet.iUnion (fun y => (hr y).inter (MeasurableSet.const _)))

/-! ## Walks as `ReflTransGen` (copied from `ClosureQT.lean`) -/

theorem walk_edges_iffM {V : Type*} (G : SimpleGraph V) (Q : Sym2 V → Prop) (x y : V) :
    (∃ w : G.Walk x y, ∀ e ∈ w.edges, Q e) ↔
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ Q s(a, b)) x y := by
  constructor
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons h p ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, forall_eq_or_imp] at hw
      exact Relation.ReflTransGen.head ⟨h, hw.1⟩ (ih hw.2)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | head hab _ ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨SimpleGraph.Walk.cons hab.1 w, ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hab.2, hw⟩

theorem walk_support_iffM {V : Type*} (G : SimpleGraph V) (Q : V → Prop) (x y : V) :
    (∃ w : G.Walk x y, ∀ v ∈ w.support, Q v) ↔
      Q x ∧ Relation.ReflTransGen (fun a b => G.Adj a b ∧ Q b) x y := by
  constructor
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact ⟨hw _ (by simp), Relation.ReflTransGen.refl⟩
    | cons h p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hw
      obtain ⟨hq, hr⟩ := ih hw.2
      exact ⟨hw.1, Relation.ReflTransGen.head ⟨h, hq⟩ hr⟩
  · rintro ⟨hx, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨SimpleGraph.Walk.nil, by simpa using hx⟩
    | head hab _ ih =>
      obtain ⟨w, hw⟩ := ih hab.2
      refine ⟨SimpleGraph.Walk.cons hab.1 w, ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hx, hw⟩

/-! ## Reader B, simple-graph events -/

theorem measurableSet_coord_true {ι : Type*} (i : ι) :
    MeasurableSet {ω : ι → Bool | ω i = true} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem B_measurable_isOpenEdge {V : Type} (G : SimpleGraph V) (a b : V) :
    MeasurableSet {ω : ReaderB.BondConfig G | G.Adj a b ∧ ReaderB.IsOpenEdge ω s(a, b)} := by
  by_cases h : s(a, b) ∈ G.edgeSet
  · have : {ω : ReaderB.BondConfig G | G.Adj a b ∧ ReaderB.IsOpenEdge ω s(a, b)} =
        {ω | ω ⟨_, h⟩ = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ReaderB.IsOpenEdge]
      exact ⟨fun ⟨_, _, hω⟩ => hω, fun hω => ⟨(SimpleGraph.mem_edgeSet G).1 h, h, hω⟩⟩
    rw [this]; exact measurableSet_coord_true _
  · have : {ω : ReaderB.BondConfig G | G.Adj a b ∧ ReaderB.IsOpenEdge ω s(a, b)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hab, _⟩; exact h ((SimpleGraph.mem_edgeSet G).2 hab)
    rw [this]; exact MeasurableSet.empty

theorem B_measurable_bondConn {V : Type} [Countable V] (G : SimpleGraph V) (x y : V) :
    MeasurableSet {ω : ReaderB.BondConfig G | ReaderB.BondConn ω x y} := by
  have : {ω : ReaderB.BondConfig G | ReaderB.BondConn ω x y} =
      {ω | Relation.ReflTransGen (fun a b => G.Adj a b ∧ ReaderB.IsOpenEdge ω s(a, b)) x y} := by
    ext ω
    exact walk_edges_iffM G (ReaderB.IsOpenEdge ω) x y
  rw [this]
  exact measurableSet_rtgM (fun ω a b => G.Adj a b ∧ ReaderB.IsOpenEdge ω s(a, b))
    (B_measurable_isOpenEdge G) x y

theorem B_measurable_siteConn {V : Type} [Countable V] (G : SimpleGraph V) (x y : V) :
    MeasurableSet {ω : ReaderB.SiteConfig (V := V) | @ReaderB.SiteConn V G ω x y} := by
  have : {ω : ReaderB.SiteConfig (V := V) | @ReaderB.SiteConn V G ω x y} =
      {ω | ω x = true} ∩
        {ω | Relation.ReflTransGen (fun a b => G.Adj a b ∧ ω b = true) x y} := by
    ext ω
    exact walk_support_iffM G (fun v => ω v = true) x y
  rw [this]
  refine (measurableSet_coord_true x).inter
    (measurableSet_rtgM (fun (ω : V → Bool) a b => G.Adj a b ∧ ω b = true) (fun a b => ?_) x y)
  exact (MeasurableSet.const _).inter (measurableSet_coord_true b)

theorem closure_B_events_measurable_lib : type_of% @ReaderB.readingEventsMeasurable := by
  intro V G _ x
  have hAt : ∀ x : V, MeasurableSet (ReaderB.bondInfAt G x) := fun x =>
    measurableSet_infinite_fiberM (fun ω y => ReaderB.BondConn ω x y) (B_measurable_bondConn G x)
  have hSAt : ∀ x : V, MeasurableSet (ReaderB.siteInfAt G x) := fun x =>
    measurableSet_infinite_fiberM (fun ω y => @ReaderB.SiteConn V G ω x y)
      (B_measurable_siteConn G x)
  refine ⟨hAt x, ?_, hSAt x, ?_⟩
  · have : ReaderB.bondInfAny G = ⋃ x, ReaderB.bondInfAt G x := by
      ext ω; simp [ReaderB.bondInfAny, ReaderB.bondInfAt]
    rw [this]; exact MeasurableSet.iUnion hAt
  · have : ReaderB.siteInfAny G = ⋃ x, ReaderB.siteInfAt G x := by
      ext ω; simp [ReaderB.siteInfAny, ReaderB.siteInfAt]
    rw [this]; exact MeasurableSet.iUnion hSAt

/-! ## Reader B, multigraph connection events -/

/-- Reader B's inductive `MReach` is `ReflTransGen` of open incidence. -/
theorem B_mreach_iff {V E : Type} (M : ReaderB.MultiGraph V E) (ω : E → Bool) (x y : V) :
    ReaderB.MReach M ω x y ↔
      Relation.ReflTransGen (fun a b => ∃ e, M.ends e = s(a, b) ∧ ω e = true) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | step e he hends _ ih => exact ih.tail ⟨e, hends, he⟩
  · intro h
    induction h with
    | refl => exact ReaderB.MReach.refl
    | tail _ hbc ih =>
      obtain ⟨e, hends, he⟩ := hbc
      exact ReaderB.MReach.step e he hends ih

theorem closure_B_conn_measurable_lib : type_of% @ReaderB.readingConnMeasurable := by
  intro V E _ _ M o A
  have hrel : ∀ a b : V,
      MeasurableSet {ω : E → Bool | ∃ e, M.ends e = s(a, b) ∧ ω e = true} := by
    intro a b
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun e => (MeasurableSet.const _).inter (measurableSet_coord_true e))
  have hconn : ∀ y, MeasurableSet {ω : E → Bool | ReaderB.MReach M ω o y} := by
    intro y
    have : {ω : E → Bool | ReaderB.MReach M ω o y} =
        {ω | Relation.ReflTransGen (fun a b => ∃ e, M.ends e = s(a, b) ∧ ω e = true) o y} := by
      ext ω; exact B_mreach_iff M ω o y
    rw [this]
    exact measurableSet_rtgM (fun (ω : E → Bool) a b => ∃ e, M.ends e = s(a, b) ∧ ω e = true) hrel o y
  have : ReaderB.ConnTo M o A = ⋃ y : V, ({_ω | y ∈ A} ∩ {ω | ReaderB.MReach M ω o y}) := by
    ext ω; simp [ReaderB.ConnTo]
  rw [this]
  exact MeasurableSet.iUnion (fun y => (MeasurableSet.const _).inter (hconn y))

end PercClosure

#print axioms PercClosure.closure_B_events_measurable_lib
#print axioms PercClosure.closure_B_conn_measurable_lib
