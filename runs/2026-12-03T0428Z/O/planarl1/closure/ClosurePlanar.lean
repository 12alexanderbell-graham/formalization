import Closure.PlanarL1Common
import ComparatorChallenges.PlanarL1

/-!
# Family `planarl1`, closures against `PlanarL1` (module `Closure.PlanarL1`, run 2026-12-03T0428Z)

Imports `Closure.PlanarL1Common` and `ComparatorChallenges.PlanarL1` only. Frozen theorem:
`OAI.PlanarL1.planar_graph_metrics_embed_L1`; scope document 089.

## Bridges (proved)
* `frozenPlanar_graphDistance_eq`: the frozen `graphDistance G len` IS the readers' metric `M G ℓ`
  whenever `len a b = ℓ s(a, b)`, with no hypothesis; any symmetric `len` has this form
  (`ℓ := Sym2.lift`), so the frozen global symmetry hypothesis costs nothing.
* `planarA_to_frozen`, `planarB_to_frozen'`, `planarC_to_frozen`: each reader's drawing of `G` gives
  the frozen `IsPlanar` of any isomorphic `G'`; `frozen_to_planarA` is the converse for reader A. So
  the frozen ordered-arc `IsPlanar` (separate arcs for `(u, v)` and `(v, u)`) is exactly the usual
  drawing definition. `frozen_K2_planar`: it is satisfiable by a graph with an edge.
* `planar_core`: the frozen theorem transported from `Fin n` to any finite type in any universe.

## Links
* A `reading_planar` → CLOSED `closure_A_reading_planar` (all universes `u`).
* B `reading_shortest_path_exists` → CLOSED `closure_B_reading_shortest_path_exists` (direct,
  needs no frozen statement; placed here).
* B `reading_planar` → CLOSED `closure_B_reading_planar`.
* C `reading_planar` → CLOSED `closure_C_reading_planar`, with GAP in the reading
  (`readerC_planar_edgeless` in the common module): reader C's planarity holds only for edgeless
  graphs, so its planar theorem only speaks of one-vertex graphs.
* Treewidth and excluded-minor readings: see `Closure.TreewidthL1`.
-/

namespace ClosurePlanarL1

open MeasureTheory

universe u v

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

theorem closure_A_reading_planar : type_of% @ReaderA.PlanarL1.reading_planar.{u} := by
  obtain ⟨C, hC1, hC⟩ := planar_core.{u}
  exact ⟨C, hC1, fun V _ G hc hP ℓ hℓ => hC V G hc (fun φ => planarA_to_frozen φ hP) ℓ hℓ⟩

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

theorem closure_C_reading_planar : type_of% @ReaderC.reading_planar := by
  obtain ⟨C, hC1, hC⟩ := planar_core.{0}
  exact ⟨C, hC1, fun V _ G ℓ hc hP hℓ => hC V G hc (fun φ => planarC_to_frozen φ hP) ℓ hℓ⟩

end ClosurePlanarL1

#print axioms ClosurePlanarL1.closure_A_reading_planar
#print axioms ClosurePlanarL1.closure_B_reading_shortest_path_exists
#print axioms ClosurePlanarL1.closure_B_reading_planar
#print axioms ClosurePlanarL1.closure_C_reading_planar
#print axioms ClosurePlanarL1.frozen_to_planarA
#print axioms ClosurePlanarL1.frozen_K2_planar
#print axioms ClosurePlanarL1.planarA_to_frozen
#print axioms ClosurePlanarL1.planarB_to_frozen
#print axioms ClosurePlanarL1.planarC_to_frozen
#print axioms ClosurePlanarL1.frozenPlanar_graphDistance_eq
#print axioms ClosurePlanarL1.planar_core
