import Mathlib
import Readings.planarl1

/-!
# Family `planarl1`, common bridges (module `Closure.PlanarL1Common`, run 2026-12-03T0428Z)

Imports no challenge. Model-independent facts used by `Closure.PlanarL1` (ClosurePlanar.lean) and
`Closure.TreewidthL1` (ClosureTreewidth.lean); all proved, standard axioms only.
* `M G ℓ x y := ⨅ p : G.Walk x y, (p.edges.map ℓ).sum` (universe polymorphic): readers A and C's
  `graphDist` by `rfl`; reader B's relational metric equals it (`M_of_spm`).
* `exists_min_path`: for positive lengths on a finite graph a minimizing walk exists and can be
  taken a path (`bypass`); `M_eq_of_min`.
* `M_iso`, `edge_symm_mem`: the metric is invariant under graph isomorphisms across universes.
* `piLp1_norm_sub`, `piLp_to_L1`: `PiLp 1 (Fin m → ℝ)` norm is `Σ |·|` and embeds isometrically into
  `Lp ℝ 1 (count on Fin m)`.
* `orient` and unit-interval helpers; `toProd` (`EuclideanSpace ℝ (Fin 2)` → `ℝ × ℝ`).
* `TD` (universe-polymorphic tree decomposition), `TD_of_A`.
* Reader C gap (b): `sym2_ne_of_ne`, `readerC_planar_edgeless`. Reader C wrote
  `Sym2.mk (u, v) ≠ Sym2.mk (u', v')`; `Sym2.mk` is curried here and at the pin
  (`s(a, b) = Sym2.mk a b`), so this compares ORDERED pairs; the disjointness clause then hits the
  two orientations of one edge, whose arcs have equal images, so `ReaderC.IsPlanar G` forces `G`
  edgeless. `hasBags_of_card_le`, `minor_of_card_le` use this for reader C's excluded-minor reading.
* `RS_A`, `RS_B`: the Robertson–Seymour excluded-planar-minor theorem (Graph Minors V) in readers A
  and B's vocabulary, as named Props (not in Mathlib: no minors, no treewidth there).
-/

namespace ClosurePlanarL1

open MeasureTheory

universe u v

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

/-- Universe-polymorphic tree decomposition with bags of size `≤ k` (readers B and C verbatim,
reader A up to the structure wrapper). -/
def TD {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (B : ι → Finset V),
    T.IsTree ∧ (∀ v, ∃ t, v ∈ B t) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v, (T.induce {t | v ∈ B t}).Connected) ∧ ∀ t, (B t).card ≤ k

theorem TD_of_A {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : ReaderA.PlanarL1.HasDecompositionWithBags G k) : TD G k := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.ι, D.finite_ι, D.T, D.bag, D.isTree, D.cover, D.edge_mem, D.subtree, hD⟩

theorem M_of_spm {V : Type} {G : SimpleGraph V} {ℓ : Sym2 V → ℝ} {d : V → V → ℝ}
    (hd : ReaderB.IsShortestPathMetric G ℓ d) (x y : V) : d x y = M G ℓ x y := by
  obtain ⟨⟨p, hp⟩, hle⟩ := hd x y
  rw [M_eq_of_min p (fun q => by have := hle q; rw [← hp] at this; exact this)]
  exact hp.symm

/-- The excluded-planar-minor theorem of Robertson and Seymour (Graph Minors V), in reader A's
vocabulary: excluding a fixed finite planar graph as a minor bounds the bag size. Not in
Mathlib; no frozen statement. -/
def RS_A : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), ReaderA.PlanarL1.IsPlanar H →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      ¬ ReaderA.PlanarL1.IsMinor H G → ReaderA.PlanarL1.HasDecompositionWithBags G k

/-- Robertson–Seymour excluded-planar-minor theorem in reader B's vocabulary (not in Mathlib). -/
def RS_B : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W), ReaderB.IsPlanar H →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      ¬ ReaderB.IsMinor H G → ReaderB.HasTreeDecomp G k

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

end ClosurePlanarL1

#print axioms ClosurePlanarL1.M_iso
#print axioms ClosurePlanarL1.exists_min_path
#print axioms ClosurePlanarL1.piLp_to_L1
#print axioms ClosurePlanarL1.readerC_planar_edgeless
#print axioms ClosurePlanarL1.hasBags_of_card_le
#print axioms ClosurePlanarL1.minor_of_card_le
#print axioms ClosurePlanarL1.TD_of_A
#print axioms ClosurePlanarL1.M_of_spm
