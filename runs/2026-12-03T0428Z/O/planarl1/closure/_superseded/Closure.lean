import Readings.planarl1
import ComparatorChallenges.PlanarL1
import ComparatorChallenges.BoundedTreewidthL1

/-!
# Closure of family `planarl1` (target O, run 2026-12-03T0428Z)

Frozen statements: `OAI.PlanarL1.planar_graph_metrics_embed_L1` (PlanarL1.lean) and
`OAI.BoundedTreewidthL1.main_theorem` (BoundedTreewidthL1.lean); scope document 089.

## Common model and bridges (all proved, no `sorry`)
* `M G ℓ x y := ⨅ p : G.Walk x y, (p.edges.map ℓ).sum`, universe polymorphic: readers A and C's
  `graphDist` by `rfl`; reader B's relational `IsShortestPathMetric` metric equals it (`M_of_spm`).
* `frozenPlanar_graphDistance_eq`: the frozen `graphDistance G len` (an `sInf` over walks with a
  two-argument `length`) IS `M G ℓ` whenever `len a b = ℓ s(a, b)`, with no hypothesis at all.
  Conversely any symmetric `len` is `fun a b => ℓ s(a, b)` for `ℓ := Sym2.lift`. So the frozen
  metric is the readers' metric; the global symmetry hypothesis costs nothing.
* `frozenTW_spd_eq`: the frozen `shortestPathDistance` (an `sInf` over PATHS) equals `M` for
  positive lengths and reachable endpoints (`exists_min_path`: a minimizing walk exists and can be
  taken a path, via `bypass`). No loss from paths.
* `M_iso`: `M` is invariant under graph isomorphisms across universes; with `Finite.exists_equiv_fin`
  this transports everything to `Fin n` (frozen PlanarL1 is stated on `Fin n`, frozen treewidth on
  `V : Type`). `frozenTD_of_TD` transports a tree decomposition on any finite `ι : Type` and any
  vertex universe to the frozen `Fin m`-indexed one. So `V : Type` in BoundedTreewidthL1 loses
  nothing: reader A's universe-polymorphic readings (`V : Type u`) are closed for every `u`.
* `piLp_to_L1`: `PiLp 1 (Fin m → ℝ)` embeds isometrically into `Lp ℝ 1 (count on Fin m)`; the
  frozen treewidth statement (finite-dimensional ℓ₁) therefore implies the `L¹` readings.
* Planarity: `planarA_to_frozen`, `planarB_to_frozen'`, `planarC_to_frozen` (reader drawing on `G`,
  isomorphism `G ≃g G'` ⇒ frozen `IsPlanar G'`), and `frozen_to_planarA` (converse for reader A).
  Hence the frozen ordered-arc `IsPlanar` (separate arcs for `(u, v)` and `(v, u)`, whose
  interiors may even overlap) is exactly the usual drawing definition (reader A's). It is not
  vacuous on graphs with edges: `frozen_K2_planar`.

## Links (reader theorem → status)
Reader A
* `reading_planar` → CLOSED `closure_A_reading_planar` (frozen planar theorem, `planarA_to_frozen`).
* `reading_treewidth` → CLOSED `closure_A_reading_treewidth` (frozen treewidth + `piLp_to_L1`).
* `reading_treewidth_finite_dim` → CLOSED `closure_A_reading_treewidth_finite_dim`
  (frozen treewidth; `‖·‖` of `PiLp 1` is `Σ |·|`, `piLp1_norm_sub`).
* `reading_excluded_planar_minor` → OPEN (c), no frozen statement. Proved modulo the named Prop
  `RS_A` (`closure_A_reading_excluded_planar_minor_of_RS`): the Robertson–Seymour
  excluded-planar-minor theorem (Graph Minors V: excluding a fixed planar graph as a minor bounds
  the treewidth). Mathlib has no graph minors, no treewidth, no grid theorem.
Reader B
* `reading_shortest_path_exists` → CLOSED `closure_B_reading_shortest_path_exists` (direct, no
  frozen statement needed: well-definedness, `exists_min_path`).
* `reading_planar` → CLOSED `closure_B_reading_planar` (`planarB_to_frozen'`, `M_of_spm`).
* `reading_treewidth` → CLOSED `closure_B_reading_treewidth`.
* `reading_treewidth_finite_dim` → CLOSED `closure_B_reading_treewidth_finite_dim`.
* `reading_excluded_planar_minor` → OPEN (c), no frozen statement; proved modulo `RS_B`
  (`closure_B_reading_excluded_planar_minor_of_RS`), same missing theorem.
Reader C
* `reading_planar` → CLOSED `closure_C_reading_planar`, but GAP in the reading (b):
  `readerC_planar_edgeless` proves that `ReaderC.IsPlanar G` forces `G` edgeless. Reader C wrote
  `Sym2.mk (u, v) ≠ Sym2.mk (u', v')`; `Sym2.mk` is curried here and at the pin
  (`s(a, b) = Sym2.mk a b`), so this is an inequality of partial applications, i.e. of ORDERED
  pairs; the disjointness clause then applies to the two orientations of one edge, whose arcs
  have equal images by the symmetric-range clause. Reader C's planar theorem is thus only about
  one-vertex graphs (strictly weaker than the paper).
* `reading_treewidth` → CLOSED `closure_C_reading_treewidth`.
* `reading_treewidth_finite_dimensional` → CLOSED `closure_C_reading_treewidth_finite_dimensional`.
* `reading_excluded_planar_minor` → CLOSED `closure_C_reading_excluded_planar_minor`, only
  because of the same degeneracy (planar `H` is edgeless, so "no `H` minor" means `|V| < |W|`,
  one bag of size `≤ max 2 |W|`); the intended reading would need Robertson–Seymour as for A, B.

## Frozen-statement audit
* PlanarL1 `IsPlanar`: equivalent to the usual definition (both directions above).
* PlanarL1 `graphDistance`: equal to the readers' shortest-path metric (above); under the frozen
  hypotheses (connected, positive on edges) the `sInf` is a genuine minimum (`exists_min_path`).
* BoundedTreewidthL1: `V : Type`, `Fin n`-indexed trees and paths lose nothing (above).
* The finite-dimensional ℓ₁ remark (treewidth excerpt) is covered by
  `BoundedTreewidthL1.main_theorem` itself (`HasL1Embedding` is into `PiLp 1 (Fin m → ℝ)`), and the
  scope document says so. No reader states a planar finite-dimensional remark; PlanarL1 is `L¹`.
* Not covered by any frozen statement: the excluded-planar-minor consequence (all three readers).
  Scope document 089 does not mention it: UNDISCLOSED omission (it is a one-line corollary via
  the cited Robertson–Seymour theorem, which the paper does not prove).
-/

namespace ClosurePlanarL1

open MeasureTheory

universe u v

/-! ## Common metric model -/

section Metric

variable {V : Type u}

/-- Sum of `ℓ` over the edges of a walk (the readers' walk length, all three readers). -/
def wcost {G : SimpleGraph V} (ℓ : Sym2 V → ℝ) {x y : V} (p : G.Walk x y) : ℝ :=
  (p.edges.map ℓ).sum

/-- Infimum over walks (the readers' graph metric, readers A and C verbatim). -/
noncomputable def M (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (x y : V) : ℝ :=
  ⨅ p : G.Walk x y, wcost ℓ p

theorem wcost_nonneg {G : SimpleGraph V} {ℓ : Sym2 V → ℝ} (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e)
    {x y : V} (p : G.Walk x y) : 0 ≤ wcost ℓ p := by
  unfold wcost
  refine List.sum_nonneg ?_
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact (hℓ e (p.edges_subset_edgeSet he)).le

theorem wcost_bypass_le [DecidableEq V] {G : SimpleGraph V} {ℓ : Sym2 V → ℝ}
    (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) {x y : V} (p : G.Walk x y) :
    wcost ℓ p.bypass ≤ wcost ℓ p := by
  have hsub : List.Subperm p.bypass.edges p.edges :=
    List.subperm_of_subset p.bypass_isPath.isTrail.edges_nodup (p.edges_bypass_subset_edges)
  obtain ⟨l, hperm, hl⟩ := hsub
  unfold wcost
  rw [← (hperm.map ℓ).sum_eq]
  refine (hl.map ℓ).sum_le_sum ?_
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact (hℓ e (p.edges_subset_edgeSet he)).le

/-- A minimizing walk exists, and it can be taken to be a path. -/
theorem exists_min_path [Finite V] {G : SimpleGraph V} {ℓ : Sym2 V → ℝ}
    (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) {x y : V} (hr : G.Reachable x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ q : G.Walk x y, wcost ℓ p ≤ wcost ℓ q := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨w⟩ := hr
  haveI : Nonempty (G.Path x y) := ⟨w.toPath⟩
  obtain ⟨p, hp⟩ := Finite.exists_min (fun p : G.Path x y => wcost ℓ p.1)
  exact ⟨p.1, p.2, fun q => (hp q.toPath).trans (wcost_bypass_le hℓ q)⟩

theorem M_eq_of_min {G : SimpleGraph V} {ℓ : Sym2 V → ℝ} {x y : V} (p : G.Walk x y)
    (hp : ∀ q : G.Walk x y, wcost ℓ p ≤ wcost ℓ q) : M G ℓ x y = wcost ℓ p := by
  haveI : Nonempty (G.Walk x y) := ⟨p⟩
  refine le_antisymm (ciInf_le ⟨wcost ℓ p, ?_⟩ p) (le_ciInf hp)
  rintro _ ⟨q, rfl⟩
  exact hp q

theorem wcost_map {W : Type v} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G')
    (ℓ' : Sym2 W → ℝ) {x y : V} (p : G.Walk x y) :
    wcost ℓ' (p.map f) = wcost (fun s => ℓ' (Sym2.map f s)) p := by
  simp only [wcost, SimpleGraph.Walk.edges_map, List.map_map]
  rfl

/-- The metric is invariant under graph isomorphism (across universes). -/
theorem M_iso {W : Type v} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (ℓ : Sym2 V → ℝ) (ℓ' : Sym2 W → ℝ) (hℓ : ∀ s, ℓ' (Sym2.map φ s) = ℓ s) (x y : V) :
    M G' ℓ' (φ x) (φ y) = M G ℓ x y := by
  have hℓ' : ∀ s, ℓ (Sym2.map φ.symm s) = ℓ' s := by
    intro s
    induction s using Sym2.ind with
    | h a b => rw [← hℓ]; simp
  unfold M
  rw [← sInf_range, ← sInf_range]
  congr 1
  ext r
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(q.map φ.symm.toHom).copy (by simp) (by simp), ?_⟩
    simp only [wcost, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map, List.map_map]
    congr 1
    refine List.map_congr_left (fun s _ => ?_)
    exact hℓ' s
  · rintro ⟨p, rfl⟩
    refine ⟨p.map φ.toHom, ?_⟩
    simp only [wcost, SimpleGraph.Walk.edges_map, List.map_map]
    congr 1
    refine List.map_congr_left (fun s _ => ?_)
    exact hℓ s

theorem edge_symm_mem {W : Type v} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {s : Sym2 W} (hs : s ∈ G'.edgeSet) : Sym2.map φ.symm s ∈ G.edgeSet := by
  induction s using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk]
    exact φ.symm.map_adj_iff.mpr hs

end Metric

/-! ## Bridges to the frozen metrics -/

theorem frozenPlanar_walkLength_eq {W : Type} {G : SimpleGraph W} (len : W → W → ℝ)
    (ℓ : Sym2 W → ℝ) (h : ∀ a b, len a b = ℓ s(a, b)) {x y : W} (p : G.Walk x y) :
    OAI.PlanarL1.walkLength len p = wcost ℓ p := by
  induction p with
  | nil => simp [OAI.PlanarL1.walkLength, wcost]
  | cons hadj p ih =>
    rw [OAI.PlanarL1.walkLength, ih, h]
    simp [wcost]

/-- The frozen `graphDistance` is the readers' infimum over walks (no hypothesis needed). -/
theorem frozenPlanar_graphDistance_eq {W : Type} (G : SimpleGraph W) (len : W → W → ℝ)
    (ℓ : Sym2 W → ℝ) (h : ∀ a b, len a b = ℓ s(a, b)) (x y : W) :
    OAI.PlanarL1.graphDistance G len x y = M G ℓ x y := by
  unfold OAI.PlanarL1.graphDistance M
  rw [← sInf_range]
  congr 1
  ext r
  simp [frozenPlanar_walkLength_eq len ℓ h]

theorem frozenTW_walkLength_eq {W : Type} (G : SimpleGraph W) (ℓ : Sym2 W → ℝ)
    {x y : W} (p : G.Walk x y) :
    OAI.BoundedTreewidthL1.walkLength G (fun ε => ℓ ε.1) p = wcost ℓ p := by
  induction p with
  | nil => simp [OAI.BoundedTreewidthL1.walkLength, wcost]
  | cons hadj p ih =>
    rw [OAI.BoundedTreewidthL1.walkLength, ih]
    simp [wcost]

/-- The frozen `shortestPathDistance` (infimum over paths) is the infimum over walks, for
positive lengths on a finite graph and reachable endpoints. -/
theorem frozenTW_spd_eq {W : Type} [Finite W] (G : SimpleGraph W) (ℓ : Sym2 W → ℝ)
    (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e) {x y : W} (hr : G.Reachable x y) :
    OAI.BoundedTreewidthL1.shortestPathDistance G (fun ε => ℓ ε.1) x y = M G ℓ x y := by
  obtain ⟨p, hpath, hmin⟩ := exists_min_path hℓ hr
  rw [M_eq_of_min p hmin]
  unfold OAI.BoundedTreewidthL1.shortestPathDistance
  refine IsLeast.csInf_eq ⟨⟨p, hpath, frozenTW_walkLength_eq G ℓ p⟩, ?_⟩
  rintro r ⟨q, -, rfl⟩
  rw [frozenTW_walkLength_eq G ℓ q]
  exact hmin q

/-! ## `PiLp 1` (finite-dimensional `ℓ₁`) into `L¹` of counting measure -/

theorem piLp1_norm_sub {m : ℕ} (a b : PiLp 1 (fun _ : Fin m => ℝ)) :
    ‖a - b‖ = ∑ i, |a i - b i| := by
  rw [PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

theorem piLp_to_L1 (m : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (ι : PiLp 1 (fun _ : Fin m => ℝ) → Lp ℝ 1 μ), ∀ a b, ‖ι a - ι b‖ = ‖a - b‖ := by
  refine ⟨Fin m, inferInstance, Measure.count,
    fun a => (MemLp.of_discrete (f := fun i => a i) (p := 1) (μ := Measure.count)).toLp _,
    fun a b => ?_⟩
  show ‖(MemLp.of_discrete (f := fun i => a i - b i) (p := 1) (μ := Measure.count)).toLp _‖ = _
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
    lintegral_fintype,
    piLp1_norm_sub]
  simp only [Measure.count_singleton, mul_one, Pi.sub_apply]
  rw [ENNReal.toReal_sum (fun i _ => enorm_ne_top)]
  simp [Real.norm_eq_abs]

/-! ## Planarity bridges -/

open unitInterval in
/-- Orient an arc whose endpoint pair is `{p, q}` so that it runs from `p` to `q`. -/
theorem orient (γ : C(unitInterval, ℝ × ℝ)) (hinj : Function.Injective γ) (p q : ℝ × ℝ)
    (h : s(p, q) = s(γ 0, γ 1)) :
    ∃ γ' : C(unitInterval, ℝ × ℝ), γ' 0 = p ∧ γ' 1 = q ∧ Function.Injective γ' ∧
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
        ∃ t' : unitInterval, 0 < (t' : ℝ) ∧ (t' : ℝ) < 1 ∧ γ' t = γ t' := by
  rcases Sym2.eq_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact ⟨γ, hp.symm, hq.symm, hinj, fun t h0 h1 => ⟨t, h0, h1, rfl⟩⟩
  · refine ⟨γ.comp ⟨σ, continuous_symm⟩, ?_, ?_, ?_, ?_⟩
    · simp [symm_zero, hp]
    · simp [symm_one, hq]
    · exact hinj.comp symm_involutive.injective
    · intro t h0 h1
      refine ⟨σ t, ?_, ?_, rfl⟩ <;> rw [coe_symm_eq] <;> linarith

theorem ne_zero_of_pos {t : unitInterval} (h : 0 < (t : ℝ)) : t ≠ 0 := by
  rintro rfl; simp at h

theorem ne_one_of_lt {t : unitInterval} (h : (t : ℝ) < 1) : t ≠ 1 := by
  rintro rfl; simp at h

theorem pos_of_ne_zero {t : unitInterval} (h : t ≠ 0) : 0 < (t : ℝ) :=
  lt_of_le_of_ne t.2.1 (fun h' => h (Subtype.ext h'.symm))

theorem lt_one_of_ne_one {t : unitInterval} (h : t ≠ 1) : (t : ℝ) < 1 :=
  lt_of_le_of_ne t.2.2 (fun h' => h (Subtype.ext h'))

/-- Reader A's drawing (one arc per unordered edge, ends matched as a `Sym2`) gives the frozen
ordered-arc drawing on any isomorphic graph. -/
theorem planarA_to_frozen {V : Type u} {W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (hP : ReaderA.PlanarL1.IsPlanar G) : OAI.PlanarL1.IsPlanar G' := by
  obtain ⟨D⟩ := hP
  have hadj : ∀ {a b : W}, G'.Adj a b → G.Adj (φ.symm a) (φ.symm b) :=
    fun hab => φ.symm.map_adj_iff.mpr hab
  let ε : ∀ a b : W, G'.Adj a b → G.edgeSet := fun a b hab => ⟨s(φ.symm a, φ.symm b), hadj hab⟩
  have key : ∀ (a b : W) (hab : G'.Adj a b), ∃ γ' : C(unitInterval, ℝ × ℝ),
      γ' 0 = D.pos (φ.symm a) ∧ γ' 1 = D.pos (φ.symm b) ∧ Function.Injective γ' ∧
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
        ∃ t' : unitInterval, 0 < (t' : ℝ) ∧ (t' : ℝ) < 1 ∧ γ' t = D.arc (ε a b hab) t' := by
    intro a b hab
    refine orient ⟨D.arc (ε a b hab), D.arc_continuous _⟩ (D.arc_injective _) _ _ ?_
    have := D.arc_ends (ε a b hab)
    simp only [ε, Sym2.map_mk] at this
    exact this
  choose arc h0 h1 hinj hint using key
  refine ⟨fun a => D.pos (φ.symm a), arc, D.pos_injective.comp φ.symm.injective,
    fun a b hab => ⟨h0 a b hab, h1 a b hab⟩, hinj, ?_, ?_⟩
  · intro a b hab t w ht0 ht1 heq
    obtain ⟨t', ht0', ht1', ht'⟩ := hint a b hab t ht0 ht1
    exact D.interior_avoids_vertices _ t' (ne_zero_of_pos ht0') (ne_one_of_lt ht1') (φ.symm w)
      (ht'.symm.trans heq)
  · intro a b hab x y hxy s t hs0 hs1 ht0 ht1 heq
    obtain ⟨s', hs0', hs1', hs'⟩ := hint a b hab s hs0 hs1
    obtain ⟨t', ht0', ht1', ht'⟩ := hint x y hxy t ht0 ht1
    by_cases hε : ε a b hab = ε x y hxy
    · have h2 : s(φ.symm a, φ.symm b) = s(φ.symm x, φ.symm y) := congrArg Subtype.val hε
      rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨φ.symm.injective h3, φ.symm.injective h4⟩
      · exact Or.inr ⟨φ.symm.injective h3, φ.symm.injective h4⟩
    · exact absurd (hs'.symm.trans (heq.trans ht'))
        (D.interiors_disjoint _ _ hε s' (ne_zero_of_pos hs0') (ne_one_of_lt hs1') t')

/-- Converse: the frozen ordered-arc drawing gives reader A's (usual) drawing. With
`planarA_to_frozen φ := Iso.refl` this shows the two notions of planarity coincide on `V : Type`. -/
theorem frozen_to_planarA {V : Type} {G : SimpleGraph V} (hP : OAI.PlanarL1.IsPlanar G) :
    ReaderA.PlanarL1.IsPlanar G := by
  obtain ⟨point, arc, hinj, hends, harcinj, havoid, hdisj⟩ := hP
  have hrep : ∀ e : G.edgeSet, ∃ ab : V × V, ∃ h : G.Adj ab.1 ab.2, s(ab.1, ab.2) = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b => exact ⟨(a, b), he, rfl⟩
  choose ab hab hab' using hrep
  refine ⟨{ pos := point, pos_injective := hinj,
            arc := fun e => arc (ab e).1 (ab e).2 (hab e),
            arc_continuous := fun e => (arc _ _ _).continuous,
            arc_injective := fun e => harcinj _ _ _,
            arc_ends := ?_, interior_avoids_vertices := ?_, interiors_disjoint := ?_ }⟩
  · intro e
    rw [← hab' e, Sym2.map_mk, (hends _ _ (hab e)).1, (hends _ _ (hab e)).2]
  · intro e t ht0 ht1 x
    exact havoid _ _ (hab e) t x (pos_of_ne_zero ht0) (lt_one_of_ne_one ht1)
  · intro e e' hne t ht0 ht1 t' heq
    have heq : arc _ _ (hab e) t = arc _ _ (hab e') t' := heq
    have hnv : ∀ w, arc _ _ (hab e) t ≠ point w := fun w =>
      havoid _ _ (hab e) t w (pos_of_ne_zero ht0) (lt_one_of_ne_one ht1)
    have ht'0 : t' ≠ 0 := by
      rintro rfl; exact hnv _ (heq.trans (hends _ _ (hab e')).1)
    have ht'1 : t' ≠ 1 := by
      rintro rfl; exact hnv _ (heq.trans (hends _ _ (hab e')).2)
    have := hdisj _ _ (hab e) _ _ (hab e') t t' (pos_of_ne_zero ht0) (lt_one_of_ne_one ht1)
      (pos_of_ne_zero ht'0) (lt_one_of_ne_one ht'1) heq
    apply hne
    apply Subtype.ext
    rw [← hab' e, ← hab' e']
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]

/-- `EuclideanSpace ℝ (Fin 2) → ℝ × ℝ`, continuous and injective. -/
noncomputable def toProd (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

theorem toProd_injective : Function.Injective toProd := by
  intro x y h
  simp only [toProd, Prod.mk.injEq] at h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h.1
  · exact h.2

theorem toProd_continuous : Continuous toProd :=
  ((EuclideanSpace.proj (0 : Fin 2)).continuous).prodMk (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- Reader B's drawing (arc sets in `EuclideanSpace ℝ (Fin 2)`) gives the frozen drawing. -/
theorem planarB_to_frozen {V : Type u} {W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {p : V → EuclideanSpace ℝ (Fin 2)} {A : Sym2 V → Set (EuclideanSpace ℝ (Fin 2))}
    (hp : Function.Injective p)
    (hγ : ∀ u v, G.Adj u v → ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
        γ 0 = p u ∧ γ 1 = p v ∧ γ '' Set.Icc 0 1 = A s(u, v))
    (hAA : ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' →
        A e ∩ A e' = p '' {x | x ∈ e ∧ x ∈ e'})
    (hAp : ∀ e ∈ G.edgeSet, A e ∩ Set.range p = p '' {x | x ∈ e}) :
    OAI.PlanarL1.IsPlanar G' := by
  have hadj : ∀ {a b : W}, G'.Adj a b → G.Adj (φ.symm a) (φ.symm b) :=
    fun hab => φ.symm.map_adj_iff.mpr hab
  choose γ hcont hinj hγ0 hγ1 himg using hγ
  -- interior points of an arc are not vertex points
  have hnv : ∀ (u v : V) (h : G.Adj u v) (t : ℝ), 0 < t → t < 1 → ∀ w, γ u v h t ≠ p w := by
    intro u v h t ht0 ht1 w heq
    have hmem : γ u v h t ∈ A s(u, v) ∩ Set.range p :=
      ⟨himg u v h ▸ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, ⟨w, heq.symm⟩⟩
    rw [hAp _ h] at hmem
    obtain ⟨z, hz, hzt⟩ := hmem
    rcases Sym2.mem_iff.mp hz with hz' | hz'
    · rw [hz'] at hzt
      have := hinj u v h ⟨ht0.le, ht1.le⟩ ⟨le_rfl, zero_le_one⟩ (hzt.symm.trans (hγ0 u v h).symm)
      linarith
    · rw [hz'] at hzt
      have := hinj u v h ⟨ht0.le, ht1.le⟩ ⟨zero_le_one, le_rfl⟩ (hzt.symm.trans (hγ1 u v h).symm)
      linarith
  let arc : ∀ a b : W, G'.Adj a b → C(unitInterval, ℝ × ℝ) := fun a b hab =>
    ⟨fun t => toProd (γ _ _ (hadj hab) t),
      toProd_continuous.comp ((hcont _ _ (hadj hab)).comp_continuous continuous_subtype_val
        (fun t => t.2))⟩
  refine ⟨fun a => toProd (p (φ.symm a)), arc, toProd_injective.comp (hp.comp φ.symm.injective),
    ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine ⟨?_, ?_⟩
    · show toProd (γ _ _ (hadj hab) ((0 : unitInterval) : ℝ)) = toProd (p (φ.symm a))
      rw [Set.Icc.coe_zero, hγ0]
    · show toProd (γ _ _ (hadj hab) ((1 : unitInterval) : ℝ)) = toProd (p (φ.symm b))
      rw [Set.Icc.coe_one, hγ1]
  · intro a b hab s t hst
    exact Subtype.ext (hinj _ _ (hadj hab) s.2 t.2 (toProd_injective hst))
  · intro a b hab t w ht0 ht1 heq
    exact hnv _ _ (hadj hab) t ht0 ht1 (φ.symm w) (toProd_injective heq)
  · intro a b hab x y hxy s t hs0 hs1 ht0 ht1 heq
    have heq' := toProd_injective heq
    by_cases hε : s(φ.symm a, φ.symm b) = s(φ.symm x, φ.symm y)
    · rcases Sym2.eq_iff.mp hε with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨φ.symm.injective h3, φ.symm.injective h4⟩
      · exact Or.inr ⟨φ.symm.injective h3, φ.symm.injective h4⟩
    · exfalso
      have hmem : γ _ _ (hadj hab) s ∈ A s(φ.symm a, φ.symm b) ∩ A s(φ.symm x, φ.symm y) :=
        ⟨himg _ _ (hadj hab) ▸ ⟨s, s.2, rfl⟩,
         heq'.symm ▸ himg _ _ (hadj hxy) ▸ ⟨t, t.2, rfl⟩⟩
      rw [hAA _ (hadj hab) _ (hadj hxy) hε] at hmem
      obtain ⟨z, -, hz⟩ := hmem
      exact hnv _ _ (hadj hab) s hs0 hs1 z hz.symm

theorem planarB_to_frozen' {V : Type} {W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (hP : ReaderB.IsPlanar G) : OAI.PlanarL1.IsPlanar G' := by
  obtain ⟨p, A, hp, hγ, hAA, hAp⟩ := hP
  exact planarB_to_frozen φ hp hγ hAA hAp

/-- Reader C writes `Sym2.mk (u, v) ≠ Sym2.mk (u', v')`. In this Mathlib (and at the pin)
`Sym2.mk` is curried (`s(a, b) = Sym2.mk a b`), so this is the partial application
`Sym2.mk (u, v) : V × V → Sym2 (V × V)`, and the condition says `(u, v) ≠ (u', v')` as ordered
pairs. An inequality of unordered edges implies it. -/
theorem sym2_ne_of_ne {V : Type} {a b x y : V} (h : s(a, b) ≠ s(x, y)) :
    Sym2.mk (a, b) ≠ Sym2.mk (x, y) := by
  intro h'
  have h2 := congrFun h' (a, b)
  have h3 : (a, b) = (x, y) := by
    rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact h3
    · exact h3
  apply h
  rw [show a = x from congrArg Prod.fst h3, show b = y from congrArg Prod.snd h3]

/-- **Gap (reader C degenerate).** Because of the curried `Sym2.mk` (see `sym2_ne_of_ne`),
reader C's disjointness clause applies to the two orientations `(u, v)` and `(v, u)` of one
edge, whose arcs have the same image by the symmetric-range clause; so no graph with an edge is
`ReaderC.IsPlanar`. Reader C's planar theorem is therefore only about one-vertex graphs, and its
excluded-minor theorem only about edgeless `H`. -/
theorem readerC_planar_edgeless {V : Type} {G : SimpleGraph V} (hP : ReaderC.IsPlanar G)
    (u v : V) : ¬ G.Adj u v := by
  intro huv
  obtain ⟨pos, arc, -, harc, hrange, hvert, hdisj⟩ := hP
  obtain ⟨-, hi, h0, h1⟩ := harc u v huv
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨t', ht'⟩ : arc u v t ∈ Set.range (arc v u) := by
    rw [← hrange u v huv]; exact ⟨t, rfl⟩
  have hne : Sym2.mk (u, v) ≠ Sym2.mk (v, u) := by
    intro h'
    have h2 := congrFun h' (u, v)
    have h3 : (u, v) = (v, u) := by
      rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact h3
      · exact h3
    exact huv.ne (congrArg Prod.fst h3)
  obtain ⟨w, hw1, -, hw⟩ := hdisj u v v u huv huv.symm hne t t' ht'.symm
  rcases hw1 with rfl | rfl
  · have := congrArg Subtype.val (hi (hw.trans h0.symm))
    norm_num [t] at this
  · have := congrArg Subtype.val (hi (hw.trans h1.symm))
    norm_num [t] at this

/-- Reader C's drawing (ordered arcs with symmetric images) gives the frozen drawing (proved for
the intended reading; by `readerC_planar_edgeless` it is only ever applied to edgeless graphs). -/
theorem planarC_to_frozen {V : Type} {W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (hP : ReaderC.IsPlanar G) : OAI.PlanarL1.IsPlanar G' := by
  obtain ⟨pos, arc, hpos, harc, -, hvert, hdisj⟩ := hP
  have hadj : ∀ {a b : W}, G'.Adj a b → G.Adj (φ.symm a) (φ.symm b) :=
    fun hab => φ.symm.map_adj_iff.mpr hab
  have hnv : ∀ (u v : V) (h : G.Adj u v) (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      ∀ w, arc u v t ≠ pos w := by
    intro u v h t ht0 ht1 w heq
    obtain ⟨-, hi, h0, h1⟩ := harc u v h
    rcases hvert u v h t w heq with rfl | rfl
    · exact ne_zero_of_pos ht0 (hi (heq.trans h0.symm))
    · exact ne_one_of_lt ht1 (hi (heq.trans h1.symm))
  refine ⟨fun a => pos (φ.symm a), fun a b hab => ⟨arc (φ.symm a) (φ.symm b), (harc _ _ (hadj hab)).1⟩,
    hpos.comp φ.symm.injective, fun a b hab => ⟨(harc _ _ (hadj hab)).2.2.1, (harc _ _ (hadj hab)).2.2.2⟩,
    fun a b hab => (harc _ _ (hadj hab)).2.1, ?_, ?_⟩
  · intro a b hab t w ht0 ht1 heq
    exact hnv _ _ (hadj hab) t ht0 ht1 _ heq
  · intro a b hab x y hxy s t hs0 hs1 ht0 ht1 heq
    by_cases hε : s(φ.symm a, φ.symm b) = s(φ.symm x, φ.symm y)
    · rcases Sym2.eq_iff.mp hε with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨φ.symm.injective h3, φ.symm.injective h4⟩
      · exact Or.inr ⟨φ.symm.injective h3, φ.symm.injective h4⟩
    · exfalso
      obtain ⟨w, -, -, hw⟩ := hdisj (φ.symm a) (φ.symm b) (φ.symm x) (φ.symm y) (hadj hab) (hadj hxy) (sym2_ne_of_ne hε) s t heq
      exact hnv _ _ (hadj hab) s hs0 hs1 w hw

/-- The frozen `IsPlanar` is satisfiable by a graph with an edge (`K₂`, straight segments in
both orientations), so the frozen planar hypothesis is not vacuous beyond edgeless graphs. -/
theorem frozen_K2_planar : OAI.PlanarL1.IsPlanar (⊤ : SimpleGraph (Fin 2)) := by
  let point : Fin 2 → ℝ × ℝ := fun i => (((i : ℕ) : ℝ), 0)
  let seg : Fin 2 → Fin 2 → C(unitInterval, ℝ × ℝ) := fun u v =>
    ⟨fun t => ((1 - (t : ℝ)) * ((u : ℕ) : ℝ) + (t : ℝ) * ((v : ℕ) : ℝ), 0), by fun_prop⟩
  refine ⟨point, fun u v _ => seg u v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [point]
  · intro u v _
    simp [seg, point]
  · intro u v h s t hst
    have huv : u ≠ v := h
    have h1 := congrArg Prod.fst hst
    simp only [seg, ContinuousMap.coe_mk] at h1
    apply Subtype.ext
    generalize (s : ℝ) = a at h1 ⊢
    generalize (t : ℝ) = b at h1 ⊢
    fin_cases u <;> fin_cases v <;> simp at huv h1 <;> linarith
  · intro u v h t w ht0 ht1 heq
    have huv : u ≠ v := h
    have h1 := congrArg Prod.fst heq
    simp only [seg, point, ContinuousMap.coe_mk] at h1
    generalize (t : ℝ) = r at h1 ht0 ht1
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at huv h1 <;> linarith
  · intro u v h x y k s t _ _ _ _ _
    have huv : u ≠ v := h
    have hxy : x ≠ y := k
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp at huv hxy ⊢

/-! ## Tree decompositions -/

/-- Universe-polymorphic tree decomposition with bags of size `≤ k` (readers B and C verbatim,
reader A up to the structure wrapper). -/
def TD {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (B : ι → Finset V),
    T.IsTree ∧ (∀ v, ∃ t, v ∈ B t) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v, (T.induce {t | v ∈ B t}).Connected) ∧ ∀ t, (B t).card ≤ k

theorem frozenTD_of_TD {V : Type u} {W : Type} [DecidableEq W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G ≃g G') {k : ℕ} (h : TD G k) :
    OAI.BoundedTreewidthL1.HasTreeDecomposition G' k := by
  obtain ⟨ι, hι, T, B, hT, hcov, hedge, hsub, hcard⟩ := h
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨T', ⟨ψ⟩⟩ : ∃ T' : SimpleGraph (Fin m), Nonempty (T ≃g T') :=
    ⟨_, ⟨SimpleGraph.Iso.map f T⟩⟩
  have hmem : ∀ (v : W) (t : Fin m), v ∈ (B (ψ.symm t)).image φ ↔ φ.symm v ∈ B (ψ.symm t) := by
    intro v t
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      simpa using ha
    · intro h
      exact Finset.mem_image.mpr ⟨_, h, by simp⟩
  refine ⟨m, T', fun t => (B (ψ.symm t)).image φ, ψ.isTree_iff.mp hT, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨t, ht⟩ := hcov (φ.symm v)
    exact ⟨ψ t, (hmem _ _).mpr (by simpa using ht)⟩
  · intro a b hab
    obtain ⟨t, ha, hb⟩ := hedge _ _ (φ.symm.map_adj_iff.mpr hab)
    exact ⟨ψ t, (hmem _ _).mpr (by simpa using ha), (hmem _ _).mpr (by simpa using hb)⟩
  · intro v
    let h : T.induce {t | φ.symm v ∈ B t} →g T'.induce {t | v ∈ (B (ψ.symm t)).image φ} :=
      { toFun := fun t => ⟨ψ t.1, (hmem _ _).mpr (by rw [RelIso.symm_apply_apply]; exact t.2)⟩
        map_rel' := fun {a b} hab => ψ.map_adj_iff.mpr hab }
    refine (hsub (φ.symm v)).map h ?_
    rintro ⟨t, ht⟩
    refine ⟨⟨ψ.symm t, (hmem v t).mp ht⟩, ?_⟩
    exact Subtype.ext (ψ.apply_symm_apply t)
  · intro t
    rw [Finset.card_image_of_injective _ φ.injective]
    exact hcard _

/-! ## Cores: the frozen theorems transported to arbitrary finite vertex types -/

theorem planar_core : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    G.Connected → (∀ {W : Type} {G' : SimpleGraph W}, (G ≃g G') → OAI.PlanarL1.IsPlanar G') →
    ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : V → Lp ℝ 1 μ),
      ∀ x y, M G ℓ x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * M G ℓ x y := by
  obtain ⟨C, hC1, hC⟩ := OAI.PlanarL1.planar_graph_metrics_embed_L1
  refine ⟨C, hC1, fun V _ G hconn hP ℓ hℓ => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨G', ⟨φ⟩⟩ : ∃ G' : SimpleGraph (Fin n), Nonempty (G ≃g G') :=
    ⟨_, ⟨SimpleGraph.Iso.map e G⟩⟩
  let ℓ' : Sym2 (Fin n) → ℝ := fun s => ℓ (Sym2.map φ.symm s)
  have hℓ' : ∀ s, ℓ' (Sym2.map φ s) = ℓ s := by
    intro s; simp [ℓ', Sym2.map_map, Function.comp_def]
  obtain ⟨Ω, mΩ, μ, f, hf⟩ := hC n G' (fun a b => ℓ' s(a, b)) (φ.connected_iff.mp hconn) (hP φ)
    (fun a b => by simp only [Sym2.eq_swap]) (fun a b hab => hℓ _ (edge_symm_mem φ hab))
  refine ⟨Ω, mΩ, μ, fun x => f (φ x), fun x y => ?_⟩
  have hd : OAI.PlanarL1.graphDistance G' (fun a b => ℓ' s(a, b)) (φ x) (φ y) = M G ℓ x y := by
    rw [frozenPlanar_graphDistance_eq G' _ ℓ' (fun a b => rfl)]
    exact M_iso φ ℓ ℓ' hℓ' x y
  rw [← hd]
  exact hf _ _

theorem tw_core (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type u) [Finite V]
    (G : SimpleGraph V), G.Connected → TD G k →
    ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
    ∃ (m : ℕ) (F : V → PiLp 1 (fun _ : Fin m => ℝ)),
      ∀ x y, M G ℓ x y ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ C * M G ℓ x y := by
  obtain ⟨C, hC1, hC⟩ := OAI.BoundedTreewidthL1.main_theorem k hk
  refine ⟨C, hC1, fun V _ G hconn htd ℓ hℓ => ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨G', ⟨φ⟩⟩ : ∃ G' : SimpleGraph (Fin n), Nonempty (G ≃g G') :=
    ⟨_, ⟨SimpleGraph.Iso.map e G⟩⟩
  have hconn' : G'.Connected := φ.connected_iff.mp hconn
  haveI : Nonempty (Fin n) := hconn'.nonempty
  let ℓ' : Sym2 (Fin n) → ℝ := fun s => ℓ (Sym2.map φ.symm s)
  have hℓ' : ∀ s, ℓ' (Sym2.map φ s) = ℓ s := by
    intro s; simp [ℓ', Sym2.map_map, Function.comp_def]
  have hℓ'pos : ∀ s ∈ G'.edgeSet, 0 < ℓ' s := fun s hs => hℓ _ (edge_symm_mem φ hs)
  obtain ⟨m, F, hF⟩ := hC (Fin n) G' hconn' (frozenTD_of_TD φ htd) (fun ε => ℓ' ε.1)
    (fun ε => hℓ'pos _ ε.2)
  refine ⟨m, fun x => F (φ x), fun x y => ?_⟩
  have hd : OAI.BoundedTreewidthL1.shortestPathDistance G' (fun ε => ℓ' ε.1) (φ x) (φ y)
      = M G ℓ x y := by
    rw [frozenTW_spd_eq G' ℓ' hℓ'pos (hconn'.preconnected _ _)]
    exact M_iso φ ℓ ℓ' hℓ' x y
  rw [← hd]
  exact hF _ _

theorem tw_core_L1 (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type u) [Finite V]
    (G : SimpleGraph V), G.Connected → TD G k →
    ∀ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : V → Lp ℝ 1 μ),
      ∀ x y, M G ℓ x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ C * M G ℓ x y := by
  obtain ⟨C, hC1, hC⟩ := tw_core.{u} k hk
  refine ⟨C, hC1, fun V _ G hconn htd ℓ hℓ => ?_⟩
  obtain ⟨m, F, hF⟩ := hC V G hconn htd ℓ hℓ
  obtain ⟨Ω, mΩ, μ, ι, hι⟩ := piLp_to_L1 m
  exact ⟨Ω, mΩ, μ, fun x => ι (F x), fun x y => by rw [hι]; exact hF x y⟩

/-! ## Reader B's relational metric -/

theorem M_of_spm {V : Type} {G : SimpleGraph V} {ℓ : Sym2 V → ℝ} {d : V → V → ℝ}
    (hd : ReaderB.IsShortestPathMetric G ℓ d) (x y : V) : d x y = M G ℓ x y := by
  obtain ⟨⟨p, hp⟩, hle⟩ := hd x y
  rw [M_eq_of_min p (fun q => by have := hle q; rw [← hp] at this; exact this)]
  exact hp.symm

/-! ## Closures, reader A -/

theorem closure_A_reading_planar : type_of% @ReaderA.PlanarL1.reading_planar.{u} := by
  obtain ⟨C, hC1, hC⟩ := planar_core.{u}
  exact ⟨C, hC1, fun V _ G hc hP ℓ hℓ => hC V G hc (fun φ => planarA_to_frozen φ hP) ℓ hℓ⟩

theorem TD_of_A {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : ReaderA.PlanarL1.HasDecompositionWithBags G k) : TD G k := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.ι, D.finite_ι, D.T, D.bag, D.isTree, D.cover, D.edge_mem, D.subtree, hD⟩

theorem closure_A_reading_treewidth : type_of% @ReaderA.PlanarL1.reading_treewidth.{u} := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core_L1.{u} k hk
  exact ⟨C, hC1, fun V _ G hc hT ℓ hℓ => hC V G hc (TD_of_A hT) ℓ hℓ⟩

theorem closure_A_reading_treewidth_finite_dim :
    type_of% @ReaderA.PlanarL1.reading_treewidth_finite_dim.{u} := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core.{u} k hk
  refine ⟨C, hC1, fun V _ G hc hT ℓ hℓ => ?_⟩
  obtain ⟨m, F, hF⟩ := hC V G hc (TD_of_A hT) ℓ hℓ
  refine ⟨m, fun x i => F x i, fun x y => ?_⟩
  have := hF x y
  rw [piLp1_norm_sub] at this
  exact this

/-- The excluded-planar-minor theorem of Robertson and Seymour (Graph Minors V), in reader A's
vocabulary: excluding a fixed finite planar graph as a minor bounds the bag size. Not in
Mathlib; no frozen statement. -/
def RS_A : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), ReaderA.PlanarL1.IsPlanar H →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      ¬ ReaderA.PlanarL1.IsMinor H G → ReaderA.PlanarL1.HasDecompositionWithBags G k

theorem closure_A_reading_excluded_planar_minor_of_RS (hRS : RS_A.{u}) :
    type_of% @ReaderA.PlanarL1.reading_excluded_planar_minor.{u} := by
  intro W _ H hH
  obtain ⟨k, hk, hRSk⟩ := hRS W H hH
  obtain ⟨C, hC1, hC⟩ := closure_A_reading_treewidth.{u} k hk
  exact ⟨C, hC1, fun V _ G hc hm ℓ hℓ => hC V G hc (hRSk V G hm) ℓ hℓ⟩

/-! ## Closures, reader B -/

theorem closure_B_reading_shortest_path_exists :
    type_of% @ReaderB.reading_shortest_path_exists := by
  intro V _ G hG ℓ hℓ
  refine ⟨M G ℓ, fun x y => ?_⟩
  obtain ⟨p, -, hmin⟩ := exists_min_path hℓ (hG.preconnected x y)
  have hM := M_eq_of_min p hmin
  exact ⟨⟨p, hM.symm⟩, fun q => hM ▸ hmin q⟩

theorem closure_B_reading_planar : type_of% @ReaderB.reading_planar := by
  obtain ⟨C, hC1, hC⟩ := planar_core.{0}
  refine ⟨C, hC1, fun V _ G hc hP ℓ hℓ d hd => ?_⟩
  obtain ⟨Ω, mΩ, μ, f, hf⟩ := hC V G hc (fun φ => planarB_to_frozen' φ hP) ℓ hℓ
  exact ⟨Ω, mΩ, μ, f, fun x y => by rw [M_of_spm hd]; exact hf x y⟩

theorem closure_B_reading_treewidth : type_of% @ReaderB.reading_treewidth := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core_L1.{0} k hk
  refine ⟨C, hC1, fun V _ G hc hT ℓ hℓ d hd => ?_⟩
  obtain ⟨Ω, mΩ, μ, f, hf⟩ := hC V G hc hT ℓ hℓ
  exact ⟨Ω, mΩ, μ, f, fun x y => by rw [M_of_spm hd]; exact hf x y⟩

theorem closure_B_reading_treewidth_finite_dim :
    type_of% @ReaderB.reading_treewidth_finite_dim := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core.{0} k hk
  refine ⟨C, hC1, fun V _ G hc hT ℓ hℓ d hd => ?_⟩
  obtain ⟨m, F, hF⟩ := hC V G hc hT ℓ hℓ
  exact ⟨m, F, fun x y => by rw [M_of_spm hd]; exact hF x y⟩

/-- Robertson–Seymour excluded-planar-minor theorem in reader B's vocabulary (not in Mathlib). -/
def RS_B : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), ReaderB.IsPlanar H →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      ¬ ReaderB.IsMinor H G → ReaderB.HasTreeDecomp G k

theorem closure_B_reading_excluded_planar_minor_of_RS (hRS : RS_B) :
    type_of% @ReaderB.reading_excluded_planar_minor := by
  intro W _ H hH
  obtain ⟨k, hk, hRSk⟩ := hRS W H hH
  obtain ⟨C, hC1, hC⟩ := closure_B_reading_treewidth k hk
  exact ⟨C, hC1, fun V _ G hc hm ℓ hℓ d hd => hC V G hc (hRSk V G hm) ℓ hℓ d hd⟩

/-! ## Closures, reader C -/

theorem closure_C_reading_planar : type_of% @ReaderC.reading_planar := by
  obtain ⟨C, hC1, hC⟩ := planar_core.{0}
  exact ⟨C, hC1, fun V _ G ℓ hc hP hℓ => hC V G hc (fun φ => planarC_to_frozen φ hP) ℓ hℓ⟩

theorem closure_C_reading_treewidth : type_of% @ReaderC.reading_treewidth := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core_L1.{0} k hk
  exact ⟨C, hC1, fun V _ G ℓ hc hT hℓ => hC V G hc hT ℓ hℓ⟩

theorem closure_C_reading_treewidth_finite_dimensional :
    type_of% @ReaderC.reading_treewidth_finite_dimensional := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core.{0} k hk
  exact ⟨C, hC1, fun V _ G ℓ hc hT hℓ => hC V G hc hT ℓ hℓ⟩

/-- A one-bag tree decomposition (tree: the one-vertex graph on `Unit`). -/
theorem hasBags_of_card_le {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : ReaderC.HasBagsOfSize G k := by
  classical
  have hconn : ∀ (s : Set Unit), s.Nonempty → ((⊥ : SimpleGraph Unit).induce s).Connected := by
    rintro s ⟨x, hx⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨x, hx⟩, fun w => Subsingleton.elim ⟨x, hx⟩ w ▸ SimpleGraph.Reachable.refl _⟩
  refine ⟨Unit, inferInstance, ⊥, fun _ => Finset.univ, ⟨?_, ?_⟩,
    fun v => ⟨(), Finset.mem_univ v⟩, fun u v _ => ⟨(), Finset.mem_univ u, Finset.mem_univ v⟩,
    fun v => hconn _ ⟨(), Finset.mem_univ v⟩, fun _ => by simpa [Finset.card_univ] using hk⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨(), fun w => Subsingleton.elim () w ▸ SimpleGraph.Reachable.refl _⟩
  · intro v c hc
    cases c with
    | nil => first | exact SimpleGraph.Walk.not_isCycle_nil hc | exact hc.ne_nil rfl
    | cons h _ => exact h.elim

/-- An edgeless `H` is a minor of every graph with at least as many vertices (singleton branch
sets). -/
theorem minor_of_card_le {W V : Type} [Fintype W] [Fintype V] (H : SimpleGraph W)
    (G : SimpleGraph V) (hH : ∀ a b, ¬ H.Adj a b) (hcard : Fintype.card W ≤ Fintype.card V) :
    ReaderC.IsMinorOf H G := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun w => {g w}, fun w => Set.singleton_nonempty _, fun w w' hne => ?_, fun w => ?_,
    fun w w' hadj => (hH w w' hadj).elim⟩
  · rw [Set.disjoint_singleton]
    exact fun h => hne (g.injective h)
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨g w, rfl⟩, fun x => Subsingleton.elim ⟨g w, rfl⟩ x ▸ SimpleGraph.Reachable.refl _⟩

/-- Reader C's excluded-planar-minor reading is closed, but only because its `IsPlanar` forces
`H` edgeless (`readerC_planar_edgeless`): then "no `H` minor" bounds `|V|` by `|W|`, and the
treewidth closure with `k = max 2 |W|` applies to a one-bag decomposition. -/
theorem closure_C_reading_excluded_planar_minor :
    type_of% @ReaderC.reading_excluded_planar_minor := by
  intro W _ H hH
  have hE := readerC_planar_edgeless hH
  obtain ⟨C, hC1, hC⟩ := closure_C_reading_treewidth (max 2 (Fintype.card W)) (le_max_left _ _)
  refine ⟨C, hC1, fun V _ G ℓ hc hm hℓ => hC V G ℓ hc (hasBags_of_card_le G ?_) hℓ⟩
  by_contra hlt
  have h1 := lt_of_not_ge hlt
  have h2 := le_max_right 2 (Fintype.card W)
  exact hm (minor_of_card_le H G hE (by omega))

end ClosurePlanarL1

#print axioms ClosurePlanarL1.closure_A_reading_planar
#print axioms ClosurePlanarL1.closure_A_reading_treewidth
#print axioms ClosurePlanarL1.closure_A_reading_treewidth_finite_dim
#print axioms ClosurePlanarL1.closure_A_reading_excluded_planar_minor_of_RS
#print axioms ClosurePlanarL1.closure_B_reading_shortest_path_exists
#print axioms ClosurePlanarL1.closure_B_reading_planar
#print axioms ClosurePlanarL1.closure_B_reading_treewidth
#print axioms ClosurePlanarL1.closure_B_reading_treewidth_finite_dim
#print axioms ClosurePlanarL1.closure_B_reading_excluded_planar_minor_of_RS
#print axioms ClosurePlanarL1.closure_C_reading_planar
#print axioms ClosurePlanarL1.closure_C_reading_treewidth
#print axioms ClosurePlanarL1.closure_C_reading_treewidth_finite_dimensional
#print axioms ClosurePlanarL1.closure_C_reading_excluded_planar_minor
#print axioms ClosurePlanarL1.frozen_to_planarA
#print axioms ClosurePlanarL1.readerC_planar_edgeless
#print axioms ClosurePlanarL1.frozen_K2_planar
#print axioms ClosurePlanarL1.planarA_to_frozen
#print axioms ClosurePlanarL1.planarB_to_frozen
#print axioms ClosurePlanarL1.planarC_to_frozen
#print axioms ClosurePlanarL1.frozenPlanar_graphDistance_eq
#print axioms ClosurePlanarL1.frozenTW_spd_eq
#print axioms ClosurePlanarL1.frozenTD_of_TD
#print axioms ClosurePlanarL1.M_iso
#print axioms ClosurePlanarL1.piLp_to_L1
