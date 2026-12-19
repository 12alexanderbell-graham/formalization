import OAI.Geometry.Cannon.Main
import Readings.cannon

/-!
# O130 (Cannon's conjecture, `CannonGeometricAction`, scope document 246): reader A closed outright

Run 2026-12-19T0427Z. Proves `BridgeA_Boundary` of `runs/2026-12-03T0228Z/O/cannon/closure/Closure.lean`
(open since 2026-12-03, filed as "Bridson–Haefliger III.H.3, not in Mathlib"): reader A's boundary
(asymptotic classes of geodesic rays with ARBITRARY start points, with the visual topology
`mkOfNhds` of Gromov-product neighbourhoods) is homeomorphic to the frozen `Boundary` (based rays,
quotient of the pointwise-convergence topology). Every geometric input is OpenAI's library at the pin:

* `exists_rebased_ray` (every ray is uniformly close to a ray based at `1`) gives surjectivity;
* `visualMetricSpace` (a metric whose topology IS the frozen quotient topology, by
  `quotientVisualHomeomorph`), `visual_distance_le`, `preDist_le_twice_visual_distance`,
  `tendsto_decay`, `product2_ray_sum` and `product2_prefix` compare reader A's neighbourhoods
  (`2R + d(γ i, γ' j) ≤ i + j` eventually) with metric balls in both directions (`visual_eq`);
* `TopologicalSpace.nhds_mkOfNhds` then identifies reader A's `mkOfNhds` topology (`topo_eq`).

With the bridge proved, `closure_A_reading_main` closes reader A's Theorem 1.1 outright from the frozen
`OAI.CannonRelease.cannon`. The rest of the 2026-12-03 closure that reader A needs (Cayley graph, thin
triangles, the conclusion transfer) is copied verbatim below, since the comparator challenge and the
library define the same names and cannot be imported together.
-/

open Set

set_option linter.style.haveILetI false

namespace CannonA2

open OAI.CannonRelease OAI.CannonVisual OAI.CannonGraph

section Toolkit

variable {V : Type*} {Γ : SimpleGraph V}

theorem dist_chain (hΓ : Γ.Connected) (f : ℕ → V) (i : ℕ) :
    ∀ j, i ≤ j → (∀ k, i ≤ k → k < j → Γ.dist (f k) (f (k + 1)) ≤ 1) →
      Γ.dist (f i) (f j) ≤ j - i := by
  intro j
  induction j with
  | zero =>
    intro hij _
    have : i = 0 := by omega
    subst this
    simp
  | succ j ih =>
    intro hij hstep
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; simp
    · have h1 := ih (by omega) (fun k hk1 hk2 => hstep k hk1 (by omega))
      have h2 := hstep j (by omega) (by omega)
      have h3 := hΓ.dist_triangle (u := f i) (v := f j) (w := f (j + 1))
      omega

theorem walk_getVert_dist (hΓ : Γ.Connected) {u v : V} (p : Γ.Walk u v)
    (hp : p.length = Γ.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    Γ.dist (p.getVert i) (p.getVert j) = j - i := by
  have step : ∀ k, k < p.length → Γ.dist (p.getVert k) (p.getVert (k + 1)) ≤ 1 :=
    fun k hk => (SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ hk)).le
  have a1 := dist_chain hΓ p.getVert 0 i (Nat.zero_le _) (fun k _ hk => step k (by omega))
  have a2 := dist_chain hΓ p.getVert i j hij (fun k _ hk => step k (by omega))
  have a3 := dist_chain hΓ p.getVert j p.length hj (fun k _ hk => step k hk)
  rw [SimpleGraph.Walk.getVert_zero] at a1
  rw [SimpleGraph.Walk.getVert_length] at a3
  have t1 := hΓ.dist_triangle (u := u) (v := p.getVert i) (w := v)
  have t2 := hΓ.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v)
  omega

end Toolkit

section Frozen
noncomputable def hArg (x y : HyperbolicThree) : ℝ :=
  1 + (∑ i : Fin 3, (x.val i - y.val i) ^ 2) / (2 * x.val 2 * y.val 2)

theorem hArg_den_pos (x y : HyperbolicThree) : 0 < 2 * x.val 2 * y.val 2 :=
  mul_pos (mul_pos two_pos x.2) y.2

theorem hArg_ge_one (x y : HyperbolicThree) : 1 ≤ hArg x y := by
  have : 0 ≤ (∑ i : Fin 3, (x.val i - y.val i) ^ 2) / (2 * x.val 2 * y.val 2) :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (hArg_den_pos x y).le
  unfold hArg; linarith

/-- F2: the frozen distance is the standard upper-half-space metric. -/
theorem cosh_arcosh' {a : ℝ} (ha : 1 ≤ a) : Real.cosh (Real.arcosh a) = a := by
  first
  | exact Real.cosh_arcosh ha
  | (have hs : √(a ^ 2 - 1) ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
     have hs0 : 0 ≤ √(a ^ 2 - 1) := Real.sqrt_nonneg _
     have hz : 0 < a + √(a ^ 2 - 1) := by linarith
     have hinv : (a + √(a ^ 2 - 1))⁻¹ = a - √(a ^ 2 - 1) :=
       inv_eq_of_mul_eq_one_right (by linear_combination -hs)
     unfold Real.arcosh
     rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hz, hinv]
     ring)

theorem frozen_cosh_hyperbolicDist (x y : HyperbolicThree) :
    Real.cosh (hyperbolicDist x y) = hArg x y :=
  cosh_arcosh' (hArg_ge_one x y)


theorem frozen_isom_preserves_hArg (f : H3Isom) (x y : HyperbolicThree) :
    hArg (f.val x) (f.val y) = hArg x y := by
  have hf : ∀ a b, hyperbolicDist (f.val a) (f.val b) = hyperbolicDist a b := f.2
  rw [← frozen_cosh_hyperbolicDist, ← frozen_cosh_hyperbolicDist, hf]

end Frozen

section Gens

variable {G : Type*} [Group G]

/-- Adjacency in `mulCayley` for a group (portable: falls back to the definition). -/
theorem myAdj (s : Set G) (u v : G) :
    (SimpleGraph.mulCayley s).Adj u v ↔ u ≠ v ∧ (u⁻¹ * v ∈ s ∨ v⁻¹ * u ∈ s) := by
  have key : ∀ a b : G, (∃ g ∈ s, a * g = b) ↔ a⁻¹ * b ∈ s := fun a b =>
    ⟨fun ⟨g, hg, h⟩ => by rw [← h, inv_mul_cancel_left]; exact hg,
     fun h => ⟨a⁻¹ * b, h, mul_inv_cancel_left a b⟩⟩
  first
  | exact SimpleGraph.mulCayley_adj s u v
  | (unfold SimpleGraph.mulCayley; rw [SimpleGraph.fromRel_adj, key, key])

open scoped Pointwise in
/-- The symmetrized generating set `T ∪ T⁻¹`. -/
noncomputable def symmGens (T : Finset G) : Finset G := by
  classical exact T ∪ T⁻¹

open scoped Pointwise in
theorem coe_symmGens (T : Finset G) :
    (symmGens T : Set G) = (T : Set G) ∪ (T : Set G)⁻¹ := by
  classical
  unfold symmGens
  rw [Finset.coe_union, Finset.coe_inv]

theorem symmGens_symm (T : Finset G) : ∀ x ∈ symmGens T, x⁻¹ ∈ symmGens T := by
  intro x hx
  rw [← Finset.mem_coe, coe_symmGens] at hx ⊢
  simp only [Set.mem_union, Set.mem_inv, inv_inv, Finset.mem_coe] at hx ⊢
  tauto

theorem mulCayley_symmGens (T : Finset G) :
    SimpleGraph.mulCayley (symmGens T : Set G) = SimpleGraph.mulCayley (T : Set G) := by
  ext u v
  rw [myAdj, myAdj, coe_symmGens]
  simp only [Set.mem_union, Set.mem_inv, mul_inv_rev, inv_inv, Finset.mem_coe]
  tauto

/-- The frozen Cayley data for the symmetrization of `T`. -/
noncomputable def mkCD (T : Finset G)
    (hT : (SimpleGraph.mulCayley (symmGens T : Set G)).Connected) : CayleyData G :=
  ⟨symmGens T, symmGens_symm T, hT⟩

end Gens

section H3
/-- Pushing the frozen isometry group to reader A's permutations (same carrier type). -/
noncomputable def homA : H3Isom →* Equiv.Perm ReaderA.H3 where
  toFun f := (f.val.toEquiv : Equiv.Perm HyperbolicThree)
  map_one' := Equiv.ext fun x => rfl
  map_mul' f g := Equiv.ext fun x => rfl
end H3

section Concl
variable {G : Type*} [Group G]
theorem conclA (ρ : G →* H3Isom) (hpr : ProperAction ρ) (hco : CocompactAction ρ)
    (hker : (ρ.ker : Set G).Finite) :
    ∃ ρ' : G →* Equiv.Perm ReaderA.H3, ReaderA.IsIsometric ρ' ∧ ReaderA.IsProperAction ρ' ∧
      ReaderA.IsCocompactAction ρ' ∧ (ρ'.ker : Set G).Finite := by
  refine ⟨homA.comp ρ, ?_, ?_, ?_, ?_⟩
  · intro g p q
    exact frozen_isom_preserves_hArg (ρ g) p q
  · intro K hK
    refine (hpr K hK).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, hy⟩
  · obtain ⟨K, hK, hcov⟩ := hco
    refine ⟨K, hK, Set.eq_univ_of_forall fun x => ?_⟩
    obtain ⟨g, y, hy, hgy⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨g, y, hy, hgy⟩
  · refine hker.subset fun g hg => ?_
    have h1 : homA (ρ g) = 1 := MonoidHom.mem_ker.mp hg
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext; apply Homeomorph.ext; intro x
    exact congrArg (fun f : Equiv.Perm ReaderA.H3 => f x) h1

end Concl

section ReaderABridge
variable {G : Type*} [Group G]
theorem readerA_cayley_eq (S : Set G) : SimpleGraph.mulCayley S = ReaderA.cayleyGraph S := by
  ext u v
  rw [myAdj]
  simp only [ReaderA.cayleyGraph, SimpleGraph.fromRel_adj]

theorem readerA_thin_to_frozen (S : Set G) (D : CayleyData G) (hD : D.graph = ReaderA.cayleyGraph S)
    (δ : ℕ) (hthin : ReaderA.ThinTriangles S δ) : D.ThinTriangles := by
  have hconn : D.graph.Connected := D.connected
  have hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b := by
    intro a b
    show (ReaderA.cayleyGraph S).dist a b = _
    rw [hD]
  have seg : ∀ {u v : G} (w : D.graph.Walk u v), w.length = D.graph.dist u v →
      ReaderA.IsGeodesicSeg S w.getVert w.length u v := by
    intro u v w hw'
    refine ⟨w.getVert_zero, w.getVert_length, ?_⟩
    intro i j hij hj
    rw [hw, walk_getVert_dist hconn w hw' hij hj]
    omega
  refine ⟨δ, ?_⟩
  intro x y z p q r hp hq hr a ha
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, hj⟩ := hthin x y z p.getVert q.getVert r.getVert p.length q.length r.length
    (seg p hp) (seg q hq) (seg r hr) i hi
  rcases hj with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact ⟨q.getVert j, List.mem_append_left _ (q.getVert_mem_support j), by rw [← hw]; exact hd⟩
  · exact ⟨r.getVert j, List.mem_append_right _ (r.getVert_mem_support j), by rw [← hw]; exact hd⟩

end ReaderABridge

/-! ## The bridge: reader A's visual boundary is the frozen boundary -/

section Bridge

variable {G : Type*} [Group G] (S : Set G) (D : CayleyData G)

/-- `D.connected`, stated for `D.graph` (so that `omega` sees one graph, not its unfolding). -/
theorem conn : D.graph.Connected := D.connected

theorem wdist_eq (hD : D.graph = ReaderA.cayleyGraph S) (a b : G) :
    ReaderA.wdist S a b = D.graph.dist a b := by
  show (ReaderA.cayleyGraph S).dist a b = _
  rw [hD]

/-- Reader A's (arbitrary-start) geodesic rays are the library's geodesic rays of `D.graph`. -/
theorem ray_of_A (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b)
    (γ : ReaderA.GeodesicRay S) : ∀ i j, D.graph.dist (γ.1 i) (γ.1 j) = i.dist j := by
  intro i j
  rcases le_total i j with h | h
  · have := γ.2 i j h
    rw [hw] at this
    unfold Nat.dist; omega
  · have := γ.2 j i h
    rw [hw, SimpleGraph.dist_comm] at this
    unfold Nat.dist; omega

theorem A_of_ray (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b)
    (r : ℕ → G) (hr : ∀ i j, D.graph.dist (r i) (r j) = i.dist j) :
    ∀ i j, i ≤ j → ReaderA.wdist S (r i) (r j) + i = j := by
  intro i j h
  rw [hw, hr]; unfold Nat.dist; omega

/-- A based frozen ray as a reader-A ray. -/
def toA (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) (r : BasedRay D) :
    ReaderA.GeodesicRay S :=
  ⟨r.1, A_of_ray S D hw r.1 r.2.2⟩

theorem asym_equiv (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) :
    Equivalence (ReaderA.Asymptotic S) where
  refl γ := ⟨0, fun n => by rw [hw, SimpleGraph.dist_self]⟩
  symm := by
    rintro γ γ' ⟨K, hK⟩
    exact ⟨K, fun n => by rw [hw, SimpleGraph.dist_comm, ← hw]; exact hK n⟩
  trans := by
    rintro γ γ' γ'' ⟨K, hK⟩ ⟨L, hL⟩
    refine ⟨K + L, fun n => ?_⟩
    have h1 := hK n
    have h2 := hL n
    rw [hw] at h1 h2 ⊢
    have := (conn D).dist_triangle (u := γ.1 n) (v := γ'.1 n) (w := γ''.1 n)
    omega

/-- The map from the frozen boundary to reader A's. -/
def psi (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) : Boundary D → ReaderA.Boundary S :=
  Quotient.lift (fun r => Quot.mk _ (toA S D hw r)) (by
    intro r s h
    obtain ⟨C, hC⟩ := h
    exact Quot.sound ⟨C, fun n => by rw [hw]; exact hC n⟩)

theorem psi_mk (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) (r : BasedRay D) :
    psi S D hw (Quotient.mk _ r) = Quot.mk _ (toA S D hw r) := rfl

theorem psi_inj (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) :
    Function.Injective (psi S D hw) := by
  intro x y h
  induction x using Quotient.inductionOn with | h r => ?_
  induction y using Quotient.inductionOn with | h s => ?_
  rw [psi_mk, psi_mk] at h
  have h' : ReaderA.Asymptotic S (toA S D hw r) (toA S D hw s) :=
    (asym_equiv S D hw).eqvGen_iff.mp (Quot.eqvGen_exact h)
  obtain ⟨K, hK⟩ := h'
  exact Quotient.sound ⟨K, fun n => by rw [← hw]; exact hK n⟩

/-- Every reader-A ray (any start point) is asymptotic to a ray based at `1`: OpenAI's
`exists_rebased_ray` (local finiteness of the Cayley graph and thin triangles). -/
theorem psi_surj [TopologicalSpace G] [DiscreteTopology G]
    (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) {δ : ℕ} (hδ : Thin D.graph δ) :
    Function.Surjective (psi S D hw) := by
  intro ξ
  induction ξ using Quot.ind with | mk γ => ?_
  obtain ⟨s, hs0, hs, hb⟩ := exists_rebased_ray (conn D)
    (fun v => finite_cayley_neighbors D.generators v) hδ γ.1 (ray_of_A S D hw γ) 1
  refine ⟨Quotient.mk _ ⟨s, hs0, hs⟩, ?_⟩
  show Quot.mk _ (toA S D hw ⟨s, hs0, hs⟩) = _
  exact Quot.sound ⟨3 * D.graph.dist 1 (γ.1 0) + 2 * δ, fun n => by rw [hw]; exact hb n⟩

/-- `|r i| = i` for a based ray. -/
theorem based_norm (r : BasedRay D) (i : ℕ) : D.graph.dist 1 (r.1 i) = i := by
  have := r.2.2 0 i
  rw [r.2.1] at this
  rw [this]; unfold Nat.dist; omega

/-- The Gromov product of two based rays at unequal times is large once the synchronous product
is large and both times are large (OpenAI's `product2_prefix`, both orders). -/
theorem product_async {δ : ℕ} (hδ : Thin D.graph δ) (r s : BasedRay D) (K n1 : ℕ)
    (hP : ∀ n, n1 ≤ n → 2 * K < product2 (G := D.graph) 1 (r.1 n) (s.1 n)) (i j : ℕ)
    (hi : n1 + K ≤ i) (hj : n1 + K ≤ j) :
    2 * K ≤ product2 (G := D.graph) 1 (r.1 i) (s.1 j) + (8 * δ + 6) := by
  rcases le_total i j with h | h
  · have := (product2_prefix (o := (1 : G)) (conn D) hδ r s h).2
    have hj' := hP j (by omega)
    have : min (2 * i) (product2 (G := D.graph) 1 (r.1 j) (s.1 j)) = 2 * i ∨
        min (2 * i) (product2 (G := D.graph) 1 (r.1 j) (s.1 j)) =
          product2 (G := D.graph) 1 (r.1 j) (s.1 j) := by
      rcases le_total (2 * i) (product2 (G := D.graph) 1 (r.1 j) (s.1 j)) with h' | h'
      · exact Or.inl (min_eq_left h')
      · exact Or.inr (min_eq_right h')
    omega
  · have := (product2_prefix (o := (1 : G)) (conn D) hδ s r h).2
    have hi' := hP i (by omega)
    rw [product2_comm (G := D.graph) 1 (s.1 i) (r.1 i), product2_comm (G := D.graph) 1 (s.1 j) (r.1 i)] at this
    have : min (2 * j) (product2 (G := D.graph) 1 (r.1 i) (s.1 i)) = 2 * j ∨
        min (2 * j) (product2 (G := D.graph) 1 (r.1 i) (s.1 i)) =
          product2 (G := D.graph) 1 (r.1 i) (s.1 i) := by
      rcases le_total (2 * j) (product2 (G := D.graph) 1 (r.1 i) (s.1 i)) with h' | h'
      · exact Or.inl (min_eq_left h')
      · exact Or.inr (min_eq_right h')
    omega

/-- The key comparison: at every frozen boundary point, reader A's visual neighbourhoods
generate the image of the neighbourhood filter of the frozen boundary's topology. -/
theorem visual_eq [TopologicalSpace G] [DiscreteTopology G]
    (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) {δ : ℕ} (hδ : Thin D.graph δ)
    (r : BasedRay D) :
    (⨅ R : ℕ, Filter.principal (ReaderA.visualNbhd S (psi S D hw (Quotient.mk _ r)) R)) =
      Filter.map (psi S D hw) (nhds (Quotient.mk _ r : Boundary D)) := by
  letI := visualMetricSpace D hδ
  have hε0 := visualExponent_pos δ
  apply le_antisymm
  · intro U hU
    rw [Filter.mem_map] at hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨R, hR⟩ : ∃ R : ℕ, visualScale δ R < ε :=
      ((visualScale_tendsto_zero δ).eventually (gt_mem_nhds hε)).exists
    refine Filter.mem_iInf_of_mem R ?_
    rw [Filter.mem_principal]
    rintro η ⟨γ, γ', hγ0, hγ'0, hγ, hγ', N, hN⟩
    let g : BasedRay D := ⟨γ.1, hγ0, ray_of_A S D hw γ⟩
    let s : BasedRay D := ⟨γ'.1, hγ'0, ray_of_A S D hw γ'⟩
    have hg : (Quotient.mk _ g : Boundary D) = Quotient.mk _ r :=
      psi_inj S D hw (by rw [psi_mk, psi_mk]; exact hγ)
    have hη : η = psi S D hw (Quotient.mk _ s) := by rw [psi_mk]; exact hγ'.symm
    rw [hη]
    apply hball
    show @dist (Boundary D) _ (Quotient.mk _ s) (Quotient.mk _ r) < ε
    rw [← hg]
    show @dist (Ray D.graph 1) (rayPseudoMetric δ).toDist s g < ε
    refine lt_of_le_of_lt (visual_distance_le δ s g) (lt_of_le_of_lt ?_ hR)
    refine le_trans (NNReal.coe_le_coe.mpr (preDist_le_decay _ s g N)) ?_
    have hsum := product2_ray_sum (o := (1 : G)) (conn D) s g N
    have hN' := hN N N le_rfl le_rfl
    rw [hw] at hN'
    have hcomm : D.graph.dist (γ.1 N) (γ'.1 N) = D.graph.dist (s.1 N) (g.1 N) :=
      SimpleGraph.dist_comm
    have hP : 2 * R ≤ product2 (G := D.graph) 1 (s.1 N) (g.1 N) := by omega
    show Real.exp (-visualExponent δ * ↑(product2 (G := D.graph) 1 (s.1 N) (g.1 N))) ≤
      Real.exp (-visualExponent δ * ↑(2 * R))
    apply Real.exp_le_exp.mpr
    have : ((2 * R : ℕ) : ℝ) ≤ (product2 (G := D.graph) 1 (s.1 N) (g.1 N) : ℝ) := by
      exact_mod_cast hP
    nlinarith
  · refine le_iInf fun R => Filter.le_principal_iff.mpr ?_
    rw [Filter.mem_map]
    refine Metric.mem_nhds_iff.mpr ?_
    set K := R + 4 * δ + 3 with hK
    have hpos := visualScale_pos δ K
    refine ⟨visualScale δ K / 2, by positivity, fun x hx => ?_⟩
    induction x using Quotient.inductionOn with | h s => ?_
    change @dist (Ray D.graph 1) (rayPseudoMetric δ).toDist s r < visualScale δ K / 2 at hx
    have hpd := preDist_le_twice_visual_distance (o := (1 : G)) (conn D) hδ r s
    have hsym : @dist (Ray D.graph 1) (rayPseudoMetric δ).toDist r s =
        @dist (Ray D.graph 1) (rayPseudoMetric δ).toDist s r :=
      @dist_comm _ (rayPseudoMetric δ) r s
    have h1 : (preDist (visualExponent δ) r s : ℝ) < visualScale δ K := by
      rw [hsym] at hpd; linarith
    have ht := NNReal.tendsto_coe.mpr (tendsto_decay (o := (1 : G)) (conn D) hε0.le r s)
    obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds h1))
    have hP : ∀ n, n1 ≤ n → 2 * K < product2 (G := D.graph) 1 (r.1 n) (s.1 n) := by
      intro n hn
      have h2 := hn1 n hn
      change Real.exp (-visualExponent δ * ↑(product2 (G := D.graph) 1 (r.1 n) (s.1 n))) <
        Real.exp (-visualExponent δ * ↑(2 * K)) at h2
      rw [Real.exp_lt_exp] at h2
      have : ((2 * K : ℕ) : ℝ) < (product2 (G := D.graph) 1 (r.1 n) (s.1 n) : ℝ) := by
        by_contra hc
        have hc' := not_lt.mp hc
        nlinarith
      exact_mod_cast this
    show psi S D hw (Quotient.mk _ s) ∈ ReaderA.visualNbhd S (psi S D hw (Quotient.mk _ r)) R
    refine ⟨toA S D hw r, toA S D hw s, r.2.1, s.2.1, rfl, rfl, n1 + K, fun i j hi hj => ?_⟩
    have hA := product_async D hδ r s K n1 hP i j hi hj
    show 2 * R + ReaderA.wdist S (r.1 i) (s.1 j) ≤ i + j
    rw [hw]
    have hri := based_norm D r i
    have hsj := based_norm D s j
    have htri := (conn D).dist_triangle (u := r.1 i) (v := 1) (w := s.1 j)
    have hc1 : D.graph.dist (r.1 i) 1 = D.graph.dist 1 (r.1 i) := SimpleGraph.dist_comm
    unfold product2 at hA
    omega

/-- The equivalence of boundaries. -/
noncomputable def bdryEquiv [TopologicalSpace G] [DiscreteTopology G]
    (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) {δ : ℕ} (hδ : Thin D.graph δ) :
    Boundary D ≃ ReaderA.Boundary S :=
  Equiv.ofBijective (psi S D hw) ⟨psi_inj S D hw, psi_surj S D hw hδ⟩

/-- Reader A's visual topology is the frozen topology transported along the equivalence. -/
theorem topo_eq [TopologicalSpace G] [DiscreteTopology G]
    (hw : ∀ a b, ReaderA.wdist S a b = D.graph.dist a b) {δ : ℕ} (hδ : Thin D.graph δ) :
    ReaderA.boundaryTopology S =
      TopologicalSpace.induced (bdryEquiv S D hw hδ).symm (inferInstance : TopologicalSpace (Boundary D)) := by
  set e := bdryEquiv S D hw hδ
  set T' : TopologicalSpace (ReaderA.Boundary S) :=
    TopologicalSpace.induced e.symm (inferInstance : TopologicalSpace (Boundary D))
  have hn : (fun ξ => ⨅ R : ℕ, Filter.principal (ReaderA.visualNbhd S ξ R)) = fun ξ => @nhds _ T' ξ := by
    funext ξ
    obtain ⟨x, rfl⟩ := e.surjective ξ
    induction x using Quotient.inductionOn with | h r => ?_
    have h3 : e.symm (e (Quotient.mk _ r)) = (Quotient.mk _ r : Boundary D) := e.symm_apply_apply _
    rw [nhds_induced, h3, ← Filter.map_equiv_symm e.symm, e.symm_symm]
    exact visual_eq S D hw hδ r
  apply TopologicalSpace.ext_nhds
  intro ξ
  show @nhds _ (TopologicalSpace.mkOfNhds (fun ξ => ⨅ R : ℕ, Filter.principal (ReaderA.visualNbhd S ξ R))) ξ = _
  rw [hn]
  exact TopologicalSpace.nhds_mkOfNhds _ ξ (fun a => @pure_le_nhds _ T' a)
    (fun a s hs => @Filter.Eventually.eventually_nhds _ T' a (· ∈ s) hs)

end Bridge

/-- The bridge of `runs/2026-12-03T0228Z/O/cannon/closure/Closure.lean`, restated verbatim against
OpenAI's library (the challenge and the library cannot be imported together). -/
def BridgeA_Boundary.{u} : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] (S : Set G) (D : CayleyData G),
    D.graph = ReaderA.cayleyGraph S → ReaderA.IsHyperbolicWRT S →
    Nonempty (ReaderA.Boundary S ≃ₜ Boundary D)

theorem bridgeA_boundary.{u} : BridgeA_Boundary.{u} := by
  intro G _ _ _ S D hD hS
  obtain ⟨_, _, δA, hthinA⟩ := hS
  obtain ⟨δ, hδ⟩ := readerA_thin_to_frozen S D hD δA hthinA
  have hw := wdist_eq S D hD
  have ht := topo_eq S D hw hδ
  set e := bdryEquiv S D hw hδ
  have c1 : @Continuous _ _ (TopologicalSpace.induced e.symm inferInstance) _ e.symm :=
    continuous_induced_dom
  have c2 : @Continuous _ _ _ (TopologicalSpace.induced e.symm inferInstance) e := by
    apply continuous_induced_rng.mpr
    have : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [this]; exact continuous_id
  rw [← ht] at c1 c2
  exact ⟨{ toEquiv := e.symm, continuous_toFun := c1, continuous_invFun := c2 }⟩

/-- Reader A's Theorem 1.1, closed outright from the frozen `OAI.CannonRelease.cannon` (copied from
the 2026-12-03 closure with the bridge hypothesis replaced by `bridgeA_boundary`). -/
theorem closure_A_reading_main.{u} : type_of% @ReaderA.reading_main.{u} := by
  intro G _ S hS hbd
  obtain ⟨hfin, hconn, δ, hthin⟩ := hS
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  have hTS : SimpleGraph.mulCayley ((symmGens hfin.toFinset : Finset G) : Set G) =
      ReaderA.cayleyGraph S := by
    rw [mulCayley_symmGens, Set.Finite.coe_toFinset, readerA_cayley_eq]
  have hc : (SimpleGraph.mulCayley ((symmGens hfin.toFinset : Finset G) : Set G)).Connected := by
    rw [hTS]; exact hconn
  have hD : (mkCD hfin.toFinset hc).graph = ReaderA.cayleyGraph S := hTS
  obtain ⟨e⟩ := bridgeA_boundary G S (mkCD hfin.toFinset hc) hD ⟨hfin, hconn, δ, hthin⟩
  obtain ⟨h⟩ := hbd
  obtain ⟨ρ, hpr, hco, hker⟩ := OAI.CannonRelease.cannon G (mkCD hfin.toFinset hc)
    (readerA_thin_to_frozen S _ hD δ hthin) ⟨e.symm.trans h⟩
  exact conclA ρ hpr hco hker

end CannonA2

#print axioms CannonA2.bridgeA_boundary
#print axioms CannonA2.closure_A_reading_main
