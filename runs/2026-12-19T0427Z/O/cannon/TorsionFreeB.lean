import Closure.CannonTFA

/-!
# O130: reader B's torsion-free corollary closed outright (run 2026-12-19T0427Z)

`ReaderB.readingCorollaryTorsionFree`: a free, proper, cocompact isometric action whose quotient
`H³/ρ(G)` (reader B's own orbit quotient) is a closed topological three-manifold (compact, Hausdorff,
second countable, locally homeomorphic to `ℝ³`) with `π₁ ≅ G` at some point.

* The action: OpenAI's frozen `cannon` through reader B's bridges of the 2026-12-03 closure (copied
  below verbatim: the challenge and the library cannot be imported together), freeness from
  torsion-freeness (`frozen_free_of_torsionFree`).
* The quotient (`quotient_package_B`, general for reader B's `H³`): reader B's orbit setoid is
  Mathlib's `MulAction.orbitRel`; Hausdorff by `t2Space_of_properlyDiscontinuousSMul_of_t2Space`,
  second countable by `ContinuousConstSMul.secondCountableTopology`, the covering map and
  `π₁ ≃* Gᵐᵒᵖ` as for reader A, and charts: a ball of `H³` inside a sheet of the covering is
  homeomorphic to its image and to `ℝ³` (`OpenPartialHomeomorph.univBall`).
-/

open Set

set_option linter.style.haveILetI false

namespace CannonA2

open OAI.CannonRelease

section Gens2

variable {G : Type*} [Group G]

theorem mulCayley_reach_translate (s : Set G) (x : G) {u v : G}
    (h : (SimpleGraph.mulCayley s).Reachable u v) :
    (SimpleGraph.mulCayley s).Reachable (x * u) (x * v) := by
  let φ : SimpleGraph.mulCayley s →g SimpleGraph.mulCayley s :=
    { toFun := fun g => x * g
      map_rel' := by
        intro a b hab
        rw [myAdj] at hab ⊢
        refine ⟨fun h => hab.1 (mul_left_cancel h), ?_⟩
        simpa [mul_inv_rev, mul_assoc] using hab.2 }
  exact h.map φ

theorem mulCayley_connected_of_closure (T : Finset G)
    (h : Subgroup.closure (T : Set G) = ⊤) : (SimpleGraph.mulCayley (T : Set G)).Connected := by
  let H : Subgroup G :=
    { carrier := {g | (SimpleGraph.mulCayley (T : Set G)).Reachable 1 g}
      one_mem' := SimpleGraph.Reachable.refl _
      mul_mem' := by
        intro a b ha hb
        have ha' : (SimpleGraph.mulCayley (T : Set G)).Reachable 1 a := ha
        have hb' : (SimpleGraph.mulCayley (T : Set G)).Reachable 1 b := hb
        have := mulCayley_reach_translate (T : Set G) a hb'
        rw [mul_one] at this
        exact ha'.trans this
      inv_mem' := by
        intro a ha
        have ha' : (SimpleGraph.mulCayley (T : Set G)).Reachable 1 a := ha
        have := mulCayley_reach_translate (T : Set G) a⁻¹ ha'
        rw [mul_one, inv_mul_cancel] at this
        exact this.symm }
  have hle : Subgroup.closure (T : Set G) ≤ H := by
    rw [Subgroup.closure_le]
    intro s hs
    by_cases h1 : (1 : G) = s
    · subst h1; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [myAdj]
      exact ⟨h1, Or.inl (by simpa using hs)⟩
  have hall : ∀ g, (SimpleGraph.mulCayley (T : Set G)).Reachable 1 g := by
    intro g
    have hg : g ∈ Subgroup.closure (T : Set G) := by rw [h]; exact Subgroup.mem_top g
    exact hle hg
  haveI : Nonempty G := ⟨1⟩
  exact SimpleGraph.Connected.mk (fun u v => (hall u).symm.trans (hall v))

end Gens2

section H3B
noncomputable def Φ : HyperbolicThree ≃ₜ ReaderB.H3 where
  toFun x := ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm x.val, by first | exact x.2 | simpa using x.2⟩
  invFun p := ⟨EuclideanSpace.equiv (Fin 3) ℝ p.val, by first | exact p.2 | simpa using p.2⟩
  left_inv x := Subtype.ext ((EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply x.val)
  right_inv p := Subtype.ext ((EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply p.val)
  continuous_toFun :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => by first | exact x.2 | simpa using x.2)
  continuous_invFun :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val).subtype_mk
      (fun p => by first | exact p.2 | simpa using p.2)

theorem Φ_apply_coord (z : HyperbolicThree) (i : Fin 3) : ((Φ z).1 : ReaderB.E3) i = z.val i := by
  first | rfl | simp [Φ]

theorem coshB_Φ (x y : HyperbolicThree) : ReaderB.coshDist (Φ x) (Φ y) = hArg x y := by
  unfold ReaderB.coshDist hArg
  have hn : ‖(Φ x).1 - (Φ y).1‖ ^ 2 = ∑ i : Fin 3, (x.val i - y.val i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Φ_apply_coord, Φ_apply_coord]
  rw [hn, Φ_apply_coord, Φ_apply_coord]

theorem coshB_eq (p q : ReaderB.H3) : ReaderB.coshDist p q = hArg (Φ.symm p) (Φ.symm q) := by
  rw [← coshB_Φ, Φ.apply_symm_apply, Φ.apply_symm_apply]

/-- Reader C's `hdist` is `arcosh` of reader B's `coshDist` (C's H3 is B's H3). -/
theorem readerC_hdist_eq (p q : ReaderC.H3) :
    ReaderC.hdist p q = Real.arcosh (ReaderB.coshDist p q) := rfl

/-- Reader C's distance is the frozen `hyperbolicDist` under `Φ`. -/
theorem readerC_hdist_Φ (x y : HyperbolicThree) :
    ReaderC.hdist (Φ x) (Φ y) = hyperbolicDist x y := by
  rw [readerC_hdist_eq, coshB_Φ]; rfl

theorem memB (f : H3Isom) :
    (Φ.symm.toEquiv.trans f.val.toEquiv).trans Φ.toEquiv ∈ ReaderB.HypIsom := by
  intro p q
  show ReaderB.coshDist (Φ (f.val (Φ.symm p))) (Φ (f.val (Φ.symm q))) = ReaderB.coshDist p q
  rw [coshB_Φ, frozen_isom_preserves_hArg, coshB_eq]

/-- Pushing the frozen isometry group to reader B's. -/
noncomputable def homB : H3Isom →* ReaderB.HypIsom where
  toFun f := ⟨(Φ.symm.toEquiv.trans f.val.toEquiv).trans Φ.toEquiv, memB f⟩
  map_one' := by
    apply Subtype.ext; apply Equiv.ext; intro p
    show Φ ((1 : H3Isom).val (Φ.symm p)) = p
    exact Φ.apply_symm_apply p
  map_mul' f g := by
    apply Subtype.ext; apply Equiv.ext; intro p
    show Φ ((f * g).val (Φ.symm p)) = Φ (f.val (Φ.symm (Φ (g.val (Φ.symm p)))))
    rw [Φ.symm_apply_apply]; rfl

end H3B

section ConclB
variable {G : Type*} [Group G]
theorem conclB (ρ : G →* H3Isom) (hpr : ProperAction ρ) (hco : CocompactAction ρ)
    (hker : (ρ.ker : Set G).Finite) :
    ∃ ρ' : G →* ReaderB.HypIsom, ReaderB.IsProperAction ρ' ∧ ReaderB.IsCocompactAction ρ' ∧
      (ρ'.ker : Set G).Finite := by
  refine ⟨homB.comp ρ, ?_, ?_, ?_⟩
  · intro K hK
    refine (hpr (Φ.symm '' K) (hK.image Φ.symm.continuous)).subset ?_
    rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
    refine ⟨Φ.symm p, ⟨p, hp, rfl⟩, ⟨_, hq, ?_⟩⟩
    exact Φ.symm_apply_apply ((ρ g).val (Φ.symm p))
  · obtain ⟨K, hK, hcov⟩ := hco
    refine ⟨Φ '' K, hK.image Φ.continuous, fun p => ?_⟩
    obtain ⟨g, y, hy, hgy⟩ := hcov (Φ.symm p)
    refine ⟨g, Φ y, ⟨y, hy, rfl⟩, ?_⟩
    show Φ ((ρ g).val (Φ.symm (Φ y))) = p
    rw [Φ.symm_apply_apply, hgy, Φ.apply_symm_apply]
  · refine hker.subset fun g hg => ?_
    have h1 : homB (ρ g) = 1 := MonoidHom.mem_ker.mp hg
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext; apply Homeomorph.ext; intro x
    have h2 := congrArg (fun f : ReaderB.HypIsom => f.val (Φ x)) h1
    change Φ ((ρ g).val (Φ.symm (Φ x))) = Φ x at h2
    rw [Φ.symm_apply_apply] at h2
    exact Φ.injective h2

end ConclB

section ReaderBBridge

variable {G : Type*} [Group G] (S : Finset G)

/-- The frozen Cayley graph for reader B's generating set. -/
abbrev ΓB : SimpleGraph G := SimpleGraph.mulCayley (symmGens S : Set G)

theorem ΓB_adj (a b : G) : (ΓB S).Adj a b ↔ a ≠ b ∧ ReaderB.Adj S a b := by
  rw [ΓB, myAdj, coe_symmGens]
  unfold ReaderB.Adj
  simp only [Set.mem_union, Set.mem_inv, mul_inv_rev, inv_inv, Finset.mem_coe]
  tauto

theorem adjB_dist {a b : G} (h : ReaderB.Adj S a b) : (ΓB S).dist a b ≤ 1 := by
  by_cases hab : a = b
  · subst hab; simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr ((ΓB_adj S a b).mpr ⟨hab, h⟩)).le

theorem path_dist (hc : (ΓB S).Connected) {m : ℕ} {q : ℕ → G} {a b : G}
    (h : ReaderB.IsPath S m q a b) : (ΓB S).dist a b ≤ m := by
  obtain ⟨h0, hm, hadj⟩ := h
  have := dist_chain hc q 0 m (Nat.zero_le _) (fun k _ hk => adjB_dist S (hadj k hk))
  rw [h0, hm] at this
  omega

theorem walk_path {a b : G} (w : (ΓB S).Walk a b) : ReaderB.IsPath S w.length w.getVert a b :=
  ⟨w.getVert_zero, w.getVert_length, fun _ hi => ((ΓB_adj S _ _).mp (w.adj_getVert_succ hi)).2⟩

theorem near_iff (hc : (ΓB S).Connected) (δ : ℕ) (a b : G) :
    ReaderB.Near S δ a b ↔ (ΓB S).dist a b ≤ δ := by
  constructor
  · rintro ⟨m, q, hm, hp⟩
    exact (path_dist S hc hp).trans hm
  · intro h
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist a b
    exact ⟨w.length, w.getVert, by rw [hw]; exact h, walk_path S w⟩

theorem geod_iff (hc : (ΓB S).Connected) (n : ℕ) (p : ℕ → G) (a b : G) :
    ReaderB.IsGeodesic S n p a b ↔ ReaderB.IsPath S n p a b ∧ (ΓB S).dist a b = n := by
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, le_antisymm (path_dist S hc hp) ?_⟩
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist a b
    rw [← hw]
    exact hmin w.length w.getVert (walk_path S w)
  · rintro ⟨hp, hd⟩
    exact ⟨hp, fun m q hq => by rw [← hd]; exact path_dist S hc hq⟩

theorem ray_iff (hc : (ΓB S).Connected) (r : ℕ → G) :
    ReaderB.IsRay S r ↔ (r 0 = 1 ∧ ∀ i j, (ΓB S).dist (r i) (r j) = Nat.dist i j) := by
  constructor
  · rintro ⟨h0, hg⟩
    have hg' := fun n => (geod_iff S hc n r 1 (r n)).mp (hg n)
    have step : ∀ k, (ΓB S).dist (r k) (r (k + 1)) ≤ 1 :=
      fun k => adjB_dist S ((hg' (k + 1)).1.2.2 k (Nat.lt_succ_self k))
    have key : ∀ i j, i ≤ j → (ΓB S).dist (r i) (r j) = j - i := by
      intro i j hij
      have a1 := dist_chain hc r i j hij (fun k _ _ => step k)
      have t := hc.dist_triangle (u := 1) (v := r i) (w := r j)
      rw [(hg' i).2, (hg' j).2] at t
      omega
    refine ⟨h0, fun i j => ?_⟩
    rcases le_total i j with h | h
    · rw [key i j h]; unfold Nat.dist; omega
    · rw [SimpleGraph.dist_comm, key j i h]; unfold Nat.dist; omega
  · rintro ⟨h0, hd⟩
    refine ⟨h0, fun n => (geod_iff S hc n r 1 (r n)).mpr ⟨⟨h0, rfl, fun i _ => ?_⟩, ?_⟩⟩
    · have h1 : (ΓB S).dist (r i) (r (i + 1)) = 1 := by rw [hd]; unfold Nat.dist; omega
      exact ((ΓB_adj S _ _).mp (SimpleGraph.dist_eq_one_iff_adj.mp h1)).2
    · rw [← h0, hd]; unfold Nat.dist; omega

theorem thinB (hc : (ΓB S).Connected) (δ : ℕ) (hthin : ReaderB.IsThinWith S δ) :
    (mkCD S hc).ThinTriangles := by
  have geo : ∀ {u v : G} (w : (ΓB S).Walk u v), w.length = (ΓB S).dist u v →
      ReaderB.IsGeodesic S w.length w.getVert u v :=
    fun w hw => (geod_iff S hc _ _ _ _).mpr ⟨walk_path S w, hw.symm⟩
  refine ⟨δ, ?_⟩
  intro x y z p q r hp hq hr a ha
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
  rcases hthin x y z p.length q.length r.length p.getVert q.getVert r.getVert
      (geo p hp) (geo q hq) (geo r hr) i hi with ⟨j, _, hn⟩ | ⟨j, _, hn⟩
  · exact ⟨q.getVert j, List.mem_append_left _ (q.getVert_mem_support j), (near_iff S hc δ _ _).mp hn⟩
  · exact ⟨r.getVert j, List.mem_append_right _ (r.getVert_mem_support j), (near_iff S hc δ _ _).mp hn⟩

/-- Reader B's boundary is the frozen boundary, for any discrete topology on `G`. -/
theorem bdryB_homeo (hc : (ΓB S).Connected) [t : TopologicalSpace G] [DiscreteTopology G] :
    Nonempty (ReaderB.Bdry S ≃ₜ Boundary (mkCD S hc)) := by
  have ht : t = ⊥ := DiscreteTopology.eq_bot
  subst ht
  letI : TopologicalSpace G := ⊥
  letI : TopologicalSpace (ReaderB.GeodRay S) := ReaderB.rayTop S
  let E : ReaderB.GeodRay S ≃ BasedRay (mkCD S hc) :=
    Equiv.subtypeEquivRight (fun r => ray_iff S hc r)
  have hE : @Continuous _ _ (ReaderB.rayTop S) _ E := by
    apply Continuous.subtype_mk
    exact continuous_induced_dom
  have hEs : @Continuous _ _ _ (ReaderB.rayTop S) E.symm :=
    continuous_induced_rng.2 continuous_subtype_val
  have rel1 : ∀ r r' : ReaderB.GeodRay S, ReaderB.AsymRel S r r' →
      (Quotient.mk (raySetoid (mkCD S hc)) (E r) : Boundary (mkCD S hc)) = Quotient.mk _ (E r') := by
    rintro r r' ⟨K, hK⟩
    exact Quotient.sound ⟨K, fun n => (near_iff S hc K _ _).mp (hK n)⟩
  have rel2 : ∀ s s' : BasedRay (mkCD S hc), (raySetoid (mkCD S hc)).r s s' →
      (Quot.mk (ReaderB.AsymRel S) (E.symm s) : ReaderB.Bdry S) = Quot.mk _ (E.symm s') := by
    rintro s s' ⟨K, hK⟩
    exact Quot.sound ⟨K, fun n => (near_iff S hc K _ _).mpr (hK n)⟩
  let F : ReaderB.Bdry S → Boundary (mkCD S hc) := Quot.lift _ rel1
  let Finv : Boundary (mkCD S hc) → ReaderB.Bdry S := Quotient.lift _ rel2
  refine ⟨{
    toFun := F
    invFun := Finv
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · exact Quot.ind fun r => congrArg (Quot.mk _) (E.symm_apply_apply r)
  · exact Quotient.ind fun s => congrArg (Quotient.mk _) (E.apply_symm_apply s)
  · apply continuous_coinduced_dom.2
    exact continuous_coinduced_rng.comp hE
  · apply continuous_coinduced_dom.2
    exact continuous_coinduced_rng.comp hEs

end ReaderBBridge

/-- The properties of `homB.comp ρ` (the proof of `conclB`, per conjunct). -/
theorem conclB_spec {G : Type*} [Group G] (ρ : G →* H3Isom) (hpr : ProperAction ρ)
    (hco : CocompactAction ρ) :
    ReaderB.IsProperAction (homB.comp ρ) ∧ ReaderB.IsCocompactAction (homB.comp ρ) := by
  refine ⟨?_, ?_⟩
  · intro K hK
    refine (hpr (Φ.symm '' K) (hK.image Φ.symm.continuous)).subset ?_
    rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
    refine ⟨Φ.symm p, ⟨p, hp, rfl⟩, ⟨_, hq, ?_⟩⟩
    exact Φ.symm_apply_apply ((ρ g).val (Φ.symm p))
  · obtain ⟨K, hK, hcov⟩ := hco
    refine ⟨Φ '' K, hK.image Φ.continuous, fun p => ?_⟩
    obtain ⟨g, y, hy, hgy⟩ := hcov (Φ.symm p)
    refine ⟨g, Φ y, ⟨y, hy, rfl⟩, ?_⟩
    show Φ ((ρ g).val (Φ.symm (Φ y))) = p
    rw [Φ.symm_apply_apply, hgy, Φ.apply_symm_apply]

theorem convex_H3B : Convex ℝ {p : ReaderB.E3 | 0 < p 2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx
    nlinarith [mul_nonneg hb hy.le]

/-- A free, proper, cocompact action on reader B's `H³` by homeomorphisms: reader B's orbit quotient
is a closed topological three-manifold with fundamental group `G`. -/
theorem quotient_package_B {G : Type*} [Group G] (ρ : G →* ReaderB.HypIsom)
    (hcont : ∀ g, Continuous (ρ g).1) (hpr : ReaderB.IsProperAction ρ)
    (hco : ReaderB.IsCocompactAction ρ) (hfree : ReaderB.IsFreeAction ρ) :
    ReaderB.IsClosedThreeManifold (Quotient (ReaderB.orbitSetoid ρ)) ∧
      ∃ x : Quotient (ReaderB.orbitSetoid ρ),
        Nonempty (FundamentalGroup (Quotient (ReaderB.orbitSetoid ρ)) x ≃* G) := by
  letI : MulAction G ReaderB.H3 := MulAction.compHom _ (ReaderB.HypIsom.subtype.comp ρ)
  have hsmul : ∀ (g : G) (p : ReaderB.H3), g • p = (ρ g).1 p := fun _ _ => rfl
  have hs : ReaderB.orbitSetoid ρ = MulAction.orbitRel G ReaderB.H3 := by
    ext a b
    show (∃ g : G, (ρ g).1 a = b) ↔ a ∈ MulAction.orbit G b
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      show g⁻¹ • b = a
      rw [← hg, hsmul]
      exact inv_smul_smul g a
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hsmul, ← hg]
      exact inv_smul_smul g b
  rw [hs]
  have : ContinuousConstSMul G ReaderB.H3 := ⟨fun g => hcont g⟩
  have : ProperlyDiscontinuousSMul G ReaderB.H3 := ⟨fun {K L} hK hL => by
    refine (hpr (K ∪ L) (hK.union hL)).subset ?_
    intro g hg
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hg
    exact ⟨g • x, ⟨x, Or.inl hx, rfl⟩, Or.inr hy⟩⟩
  have hopen : IsOpen {p : ReaderB.E3 | 0 < p 2} := isOpen_lt continuous_const (by fun_prop)
  have : LocallyCompactSpace ReaderB.H3 := hopen.locallyCompactSpace
  have : IsCancelSMul G ReaderB.H3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g x h => by
      by_contra hg
      exact hfree g hg x h)
  have p0 : ReaderB.H3 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have : ContractibleSpace ReaderB.H3 := convex_H3B.contractibleSpace ⟨p0.1, p0.2⟩
  have : SimplyConnectedSpace ReaderB.H3 := SimplyConnectedSpace.ofContractible _
  set X := Quotient (MulAction.orbitRel G ReaderB.H3)
  let π : ReaderB.H3 → X := Quotient.mk _
  have hq : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  have hfG : ∀ {e₁ e₂ : ReaderB.H3}, π e₁ = π e₂ ↔ e₁ ∈ MulAction.orbit G e₂ := by
    intro e₁ e₂
    exact Quotient.eq
  have hp : IsQuotientCoveringMap π G := hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul hfG
  refine ⟨⟨?_, inferInstance, ContinuousConstSMul.secondCountableTopology, ?_⟩,
    π p0, ⟨(hp.fundamentalGroupEquiv ⟨p0, rfl⟩).trans (MulEquiv.inv' G).symm⟩⟩
  · obtain ⟨K, hK, hcov⟩ := hco
    have himg : π '' K = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨p, rfl⟩ := hq.surjective x
      obtain ⟨g, q, hq', hgq⟩ := hcov p
      exact ⟨q, hq', (hfG.mpr ⟨g, hgq⟩).symm⟩
    exact ⟨by rw [← himg]; exact hK.image hq.continuous⟩
  · intro x
    obtain ⟨e₀, rfl⟩ := hq.surjective x
    obtain ⟨φ, he₀, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph e₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (φ.open_source.mem_nhds he₀)
    set r' := min r (e₀.1 2) with hr'def
    have hr' : 0 < r' := lt_min hr e₀.2
    have hs_sub : Metric.ball e₀ r' ⊆ φ.source :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball
    refine ⟨φ '' Metric.ball e₀ r', φ.isOpen_image_of_subset_source Metric.isOpen_ball hs_sub,
      ⟨e₀, Metric.mem_ball_self hr', by rw [hφ]⟩, ?_⟩
    have h1 : Metric.ball e₀ r' ≃ₜ (φ '' Metric.ball e₀ r') :=
      φ.homeomorphOfImageSubsetSource hs_sub rfl
    have pos : ∀ q : ReaderB.E3, q ∈ Metric.ball e₀.1 r' → 0 < q 2 := by
      intro q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have h2 := PiLp.norm_apply_le (q - e₀.1) 2
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
      have h3 := neg_abs_le (q 2 - e₀.1 2)
      have h4 : r' ≤ e₀.1 2 := min_le_right _ _
      linarith
    have h2 : Metric.ball e₀ r' ≃ₜ Metric.ball e₀.1 r' :=
      { toFun := fun p => ⟨p.1.1, p.2⟩
        invFun := fun q => ⟨⟨q.1, pos q.1 q.2⟩, q.2⟩
        left_inv := fun p => rfl
        right_inv := fun q => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have h3 : Metric.ball e₀.1 r' ≃ₜ ReaderB.E3 :=
      (Homeomorph.setCongr
          (OpenPartialHomeomorph.univBall_target (E := ReaderB.E3) e₀.1 hr').symm).trans
        ((OpenPartialHomeomorph.univBall (E := ReaderB.E3) e₀.1 r').toHomeomorphSourceTarget.symm.trans
          ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ReaderB.E3) e₀.1 r')).trans
            (Homeomorph.Set.univ ReaderB.E3)))
    exact ⟨h1.symm.trans (h2.trans h3)⟩

/-- Reader B's `cor:torsion-free`, closed outright from the frozen `OAI.CannonRelease.cannon`. -/
theorem closure_B_readingCorollaryTorsionFree :
    type_of% @ReaderB.readingCorollaryTorsionFree := by
  intro G _ h htf
  obtain ⟨S, hgen, ⟨δ, hthin⟩, ⟨e⟩⟩ := h
  have hc : (ΓB S).Connected := by
    show (SimpleGraph.mulCayley (symmGens S : Set G)).Connected
    rw [mulCayley_symmGens]
    exact mulCayley_connected_of_closure S hgen
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨f⟩ := bdryB_homeo S hc
  obtain ⟨ρ, hpr, hco, -⟩ :=
    OAI.CannonRelease.cannon G (mkCD S hc) (thinB S hc δ hthin) ⟨f.symm.trans e⟩
  have hfree := frozen_free_of_torsionFree ρ hpr htf
  obtain ⟨hpr', hco'⟩ := conclB_spec ρ hpr hco
  have hfreeB : ReaderB.IsFreeAction (homB.comp ρ) := by
    intro g hg p hp
    apply hg
    apply hfree g (Φ.symm p)
    have h1 : Φ ((ρ g).val (Φ.symm p)) = p := hp
    have h2 := congrArg Φ.symm h1
    rwa [Φ.symm_apply_apply] at h2
  have hcont : ∀ g, Continuous ((homB.comp ρ) g).1 := fun g =>
    Φ.continuous.comp ((ρ g).val.continuous.comp Φ.symm.continuous)
  exact ⟨homB.comp ρ, hfreeB, hpr', hco', quotient_package_B _ hcont hpr' hco' hfreeB⟩

end CannonA2

#print axioms CannonA2.closure_B_readingCorollaryTorsionFree
