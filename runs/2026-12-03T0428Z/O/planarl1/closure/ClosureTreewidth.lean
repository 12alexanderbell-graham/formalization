import Closure.PlanarL1Common
import ComparatorChallenges.BoundedTreewidthL1

/-!
# Family `planarl1`, closures against `BoundedTreewidthL1` (module `Closure.TreewidthL1`, run 2026-12-03T0428Z)

Imports `Closure.PlanarL1Common` and `ComparatorChallenges.BoundedTreewidthL1` only. Frozen
theorem: `OAI.BoundedTreewidthL1.main_theorem`; scope document 089.

## Bridges (proved)
* `frozenTW_spd_eq`: the frozen `shortestPathDistance` (an `sInf` over PATHS) equals the readers'
  infimum over walks for positive lengths and reachable endpoints. No loss from paths.
* `frozenTD_of_TD`: a tree decomposition on any finite `ι : Type`, vertices in any universe,
  transports to the frozen `Fin m`-indexed one along a graph isomorphism. With `M_iso` the frozen
  `V : Type` loses nothing: reader A's readings (`V : Type u`) close for every `u` (`tw_core`).
* `tw_core_L1`: finite-dimensional `PiLp 1` target into `L¹` (`piLp_to_L1`).
* The treewidth excerpt's finite-dimensional ℓ₁ remark is covered by `main_theorem` itself
  (`HasL1Embedding` is into `PiLp 1 (Fin m → ℝ)`); scope document 089 says so.

## Links
* A `reading_treewidth` → CLOSED `closure_A_reading_treewidth`.
* A `reading_treewidth_finite_dim` → CLOSED `closure_A_reading_treewidth_finite_dim`.
* A `reading_excluded_planar_minor` → OPEN (c): no frozen statement; proved modulo `RS_A`
  (`closure_A_reading_excluded_planar_minor_of_RS`). Missing: Robertson–Seymour excluded-planar-
  minor theorem (absent from Mathlib). Not mentioned in scope document 089: UNDISCLOSED omission
  (a one-line corollary of a cited external theorem).
* B `reading_treewidth` → CLOSED `closure_B_reading_treewidth`.
* B `reading_treewidth_finite_dim` → CLOSED `closure_B_reading_treewidth_finite_dim`.
* B `reading_excluded_planar_minor` → OPEN (c), as for A, modulo `RS_B`
  (`closure_B_reading_excluded_planar_minor_of_RS`); undisclosed.
* C `reading_treewidth` → CLOSED `closure_C_reading_treewidth`.
* C `reading_treewidth_finite_dimensional` → CLOSED `closure_C_reading_treewidth_finite_dimensional`.
* C `reading_excluded_planar_minor` → CLOSED `closure_C_reading_excluded_planar_minor`, only
  because reader C's `IsPlanar` forces `H` edgeless (`readerC_planar_edgeless`), so "no `H` minor"
  means `|V| < |W|` and one bag suffices; the intended reading would need Robertson–Seymour.
* Planar readings and B's `reading_shortest_path_exists`: see `Closure.PlanarL1`.
-/

namespace ClosurePlanarL1

open MeasureTheory

universe u v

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

theorem closure_A_reading_excluded_planar_minor_of_RS (hRS : RS_A.{u}) :
    type_of% @ReaderA.PlanarL1.reading_excluded_planar_minor.{u} := by
  intro W _ H hH
  obtain ⟨k, hk, hRSk⟩ := hRS W H hH
  obtain ⟨C, hC1, hC⟩ := closure_A_reading_treewidth.{u} k hk
  exact ⟨C, hC1, fun V _ G hc hm ℓ hℓ => hC V G hc (hRSk V G hm) ℓ hℓ⟩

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

theorem closure_B_reading_excluded_planar_minor_of_RS (hRS : RS_B) :
    type_of% @ReaderB.reading_excluded_planar_minor := by
  intro W _ H hH
  obtain ⟨k, hk, hRSk⟩ := hRS W H hH
  obtain ⟨C, hC1, hC⟩ := closure_B_reading_treewidth k hk
  exact ⟨C, hC1, fun V _ G hc hm ℓ hℓ d hd => hC V G hc (hRSk V G hm) ℓ hℓ d hd⟩

theorem closure_C_reading_treewidth : type_of% @ReaderC.reading_treewidth := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core_L1.{0} k hk
  exact ⟨C, hC1, fun V _ G ℓ hc hT hℓ => hC V G hc hT ℓ hℓ⟩

theorem closure_C_reading_treewidth_finite_dimensional :
    type_of% @ReaderC.reading_treewidth_finite_dimensional := by
  intro k hk
  obtain ⟨C, hC1, hC⟩ := tw_core.{0} k hk
  exact ⟨C, hC1, fun V _ G ℓ hc hT hℓ => hC V G hc hT ℓ hℓ⟩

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

#print axioms ClosurePlanarL1.closure_A_reading_treewidth
#print axioms ClosurePlanarL1.closure_A_reading_treewidth_finite_dim
#print axioms ClosurePlanarL1.closure_A_reading_excluded_planar_minor_of_RS
#print axioms ClosurePlanarL1.closure_B_reading_treewidth
#print axioms ClosurePlanarL1.closure_B_reading_treewidth_finite_dim
#print axioms ClosurePlanarL1.closure_B_reading_excluded_planar_minor_of_RS
#print axioms ClosurePlanarL1.closure_C_reading_treewidth
#print axioms ClosurePlanarL1.closure_C_reading_treewidth_finite_dimensional
#print axioms ClosurePlanarL1.closure_C_reading_excluded_planar_minor
#print axioms ClosurePlanarL1.frozenTW_spd_eq
#print axioms ClosurePlanarL1.frozenTD_of_TD
#print axioms ClosurePlanarL1.tw_core
#print axioms ClosurePlanarL1.tw_core_L1
