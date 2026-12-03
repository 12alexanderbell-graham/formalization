import Readings.cannon
import ComparatorChallenges.CannonGeometricAction

/-!
# Closure of the `cannon` family (challenge `CannonGeometricAction`, scope document 246)

Frozen theorem used: `OAI.CannonRelease.cannon` (only this one).

## Links (reader theorem → status)

* `ReaderB.readingTheorem1_1` → (a) CLOSED: `closure_B_readingTheorem1_1`, from `OAI.CannonRelease.cannon`.
  Bridges proved here: reader B's Cayley graph (adjacency `a⁻¹ b ∈ S ∪ S⁻¹`, paths as sequences) is the frozen
  `mulCayley (S ∪ S⁻¹)` (`ΓB_adj`), B's `Near`/`IsGeodesic`/`IsRay`/`AsymRel` are the frozen graph-distance notions
  (`near_iff`, `geod_iff`, `ray_iff`), B's thinness gives the frozen `ThinTriangles` (`thinB`), and B's boundary
  (quotient of the pointwise-convergence topology on based rays) is homeomorphic to the frozen `Boundary` for any
  discrete topology on `G` (`bdryB_homeo`). B's `H3` (subtype of `EuclideanSpace ℝ (Fin 3)`) is homeomorphic to the
  frozen `HyperbolicThree` (`Φ`), `coshDist` corresponds to `cosh ∘ hyperbolicDist` (`coshB_Φ`), so the frozen
  action conjugates to B's (`homB`, `conclB`).
* `ReaderA.reading_main` → closed MODULO the named Prop `BridgeA_Boundary` (`closure_A_reading_main`).
  Proved: A's Cayley graph is `mulCayley S` (`readerA_cayley_eq`), A's thin triangles give the frozen ones
  (`readerA_thin_to_frozen`, via `walk_getVert_dist`), and the frozen conclusion gives A's (`conclA`; A's isometric
  permutations preserve `coshDist`, which is `cosh ∘ hyperbolicDist`). Missing (c): A's boundary carries the
  visual topology built with `TopologicalSpace.mkOfNhds` from Gromov-product neighbourhoods, over rays with
  ARBITRARY start points; relating it to the frozen quotient of based rays needs (i) every ray is asymptotic to a
  ray based at `1` (Arzelà–Ascoli diagonal argument + thin triangles) and (ii) the visual neighbourhoods form a
  neighbourhood basis whose topology equals the quotient topology of pointwise convergence (Bridson–Haefliger
  III.H.3.5–3.7 for the vertex model). Mathlib has neither. `BridgeA_Boundary` states the homeomorphism.
* `ReaderC.reading_thm_1_1` → (b) GAP PROVED (reading strictly stronger in a stated way): the topology on C's
  boundary is an instance ARGUMENT, so C's hypothesis only says that the boundary has the cardinality of `S²`.
  `gap_C_reading_thm_1_1_iff_cardinality` proves in Lean that C's theorem is EQUIVALENT to the statement with the
  hypothesis `Nonempty (Boundary S ≃ Sphere2)` (a bare bijection). That statement is false mathematically
  (the free group `F₂` is hyperbolic, `δ = 0`, its boundary is a Cantor set of cardinality continuum, and `F₂` has
  no proper cocompact action on `H³`: it is not virtually a closed 3-manifold group); the counterexample is not
  formalized (needs the Cantor-set boundary of the tree and cohomological dimension). So C's reading is stronger
  than the paper and than the frozen statement; the frozen statement (quotient topology) is the correct reading.
  The conclusion side of C matches the frozen one: `readerC_hdist_Φ` (C's `hdist` is `hyperbolicDist` under `Φ`).
* Corollaries (no frozen statement; the scope document 246 claims only "Cannon's geometric-action conclusion",
  links one comparator statement, and does not mention the corollaries: classified as disclosed by the scope's
  restriction to Theorem 1.1, not named as omitted):
  - `ReaderA.reading_cor_torsion_free`, `ReaderB.readingCorollaryTorsionFree`: (c) no frozen statement for the
    quotient manifold / covering map / `π₁(H³/G) ≅ G` (needs covering-space theory: `H³` simply connected, deck
    group of a free proper action; Mathlib has `IsCoveringMap` but not the deck-group/π₁ identification). The
    freeness conjunct does follow from the frozen theorem: `frozen_free_of_torsionFree`.
  - `ReaderC.reading_cor_torsion_free`: (b) same topology defect as C's main theorem, proved in Lean:
    `gap_C_reading_cor_torsion_free_iff_cardinality` (equivalent to the bare-bijection form). Its conclusion
    (isometric, proper, cocompact, free) is what `cannon` + `frozen_free_of_torsionFree` give for the quotient
    topology, so the only gap is the hypothesis.
  - `ReaderA.reading_cor_virtual_structure`, `ReaderA.reading_cor_virtual_structure_special_proxy`,
    `ReaderB.readingCorollaryVirtualStructure`, `ReaderC.reading_cor_virtual_structure`: (c) no frozen statement
    (Agol / Wise virtual specialness, surface-by-ℤ fibration, residual finiteness; nothing in Mathlib).

## Findings about the frozen statement

* F1 `frozen_proper_finite_kernel`: the frozen `ProperAction` already implies finite kernel (take `K = {x}`);
  the third conjunct is redundant, not weaker.
* F2 `frozen_cosh_hyperbolicDist`, `frozen_hyperbolicDist_eq_zero`: `cosh (hyperbolicDist x y) = 1 + |x-y|²/(2x₃y₃)`
  (the standard upper-half-space formula) and `hyperbolicDist` separates points; so `H3Isom` is exactly the group of
  homeomorphisms preserving the standard hyperbolic metric (orientation-reversing included, as the paper's
  `Isom(H³)`), not all homeomorphisms. (Every distance-preserving bijection is a homeomorphism for this metric, so
  the group is not too small either; that continuity is not formalized here and is not needed for the closures,
  which only push the frozen action forward.)
* F3 `frozen_hsphere_false_of_finite`: for a finite group the frozen boundary is empty and `hsphere` fails; the
  hypothesis is not trivially satisfiable. (Satisfiability for a cocompact Kleinian group is the standard fact
  that the Gromov boundary of `π₁(M³)` is `S²`; not formalized.)
* Topology: the frozen `Boundary` is the quotient of the based integer-time geodesic rays in the product topology
  of the discrete `G` (= compact-open topology for the proper Cayley graph) by bounded synchronous distance. For a
  hyperbolic Cayley graph this ray space is compact and the relation is closed, so the quotient is the (Hausdorff)
  Gromov boundary with its usual topology (B–H III.H.3.7); vertex rays from `1` represent all classes. This is the
  paper's boundary; reader B uses literally the same model (closed above); reader A's visual topology is the same
  space by the standard theorem (open bridge); reader C's arbitrary topology is strictly weaker as a hypothesis.
* `ProperAction` (finitely many `g` with `gK ∩ K ≠ ∅`) and `CocompactAction` (a compact set whose translates cover)
  are the paper's definitions; `G →* H3Isom` is an action by isometries. No weakening found.
-/

namespace CannonClosure

open OAI.CannonRelease

/-! ## 0. Graph-metric toolkit -/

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

/-! ## 1. Findings about the frozen statement -/

section Frozen

/-- The argument of `arcosh` in `hyperbolicDist`. -/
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

/-- F2: `hyperbolicDist` separates points (so `H3Isom` is not the full homeomorphism group). -/
theorem frozen_hyperbolicDist_eq_zero {x y : HyperbolicThree} (h : hyperbolicDist x y = 0) :
    x = y := by
  have h1 : hArg x y = 1 := by rw [← frozen_cosh_hyperbolicDist, h, Real.cosh_zero]
  have hs : (∑ i : Fin 3, (x.val i - y.val i) ^ 2) = 0 := by
    unfold hArg at h1
    have h2 : (∑ i : Fin 3, (x.val i - y.val i) ^ 2) / (2 * x.val 2 * y.val 2) = 0 := by linarith
    rcases div_eq_zero_iff.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (hArg_den_pos x y).ne'
  apply Subtype.ext
  funext i
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x.val i - y.val i))).mp hs i
    (Finset.mem_univ i)
  have h5 : x.val i - y.val i = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
  linarith

theorem frozen_isom_preserves_hArg (f : H3Isom) (x y : HyperbolicThree) :
    hArg (f.val x) (f.val y) = hArg x y := by
  have hf : ∀ a b, hyperbolicDist (f.val a) (f.val b) = hyperbolicDist a b := f.2
  rw [← frozen_cosh_hyperbolicDist, ← frozen_cosh_hyperbolicDist, hf]

/-- F1: the frozen properness already gives a finite kernel. -/
theorem frozen_proper_finite_kernel {G : Type*} [Group G] (ρ : G →* H3Isom)
    (hρ : ProperAction ρ) : (ρ.ker : Set G).Finite := by
  let x0 : HyperbolicThree := ⟨![0, 0, 1], by simp⟩
  refine (hρ {x0} isCompact_singleton).subset ?_
  intro g hg
  have h1 : ρ g = 1 := MonoidHom.mem_ker.mp hg
  refine ⟨x0, rfl, ?_⟩
  rw [h1]
  exact Set.mem_singleton_iff.mpr rfl

/-- The only consequence of the frozen theorem toward the torsion-free corollaries: freeness. -/
theorem frozen_free_of_torsionFree {G : Type*} [Group G] (ρ : G →* H3Isom)
    (hρ : ProperAction ρ) (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∀ g : G, ∀ x : HyperbolicThree, (ρ g).val x = x → g = 1 := by
  intro g x hx
  apply htf
  have hfin := hρ {x} isCompact_singleton
  have hpow : ∀ n : ℕ, (ρ (g ^ n)).val x = x := by
    intro n
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih =>
      rw [pow_succ, map_mul]
      show (ρ (g ^ n)).val ((ρ g).val x) = x
      rw [hx, ih]
  by_contra hno
  have hinj : Function.Injective (fun n : ℕ => g ^ n) := injective_pow_iff_not_isOfFinOrder.mpr hno
  have : Set.Infinite (Set.range (fun n : ℕ => g ^ n)) := Set.infinite_range_of_injective hinj
  apply this
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨x, rfl, by rw [hpow n]; exact rfl⟩

theorem frozen_basedRay_empty_of_finite {G : Type*} [Group G] [Finite G] (D : CayleyData G) :
    IsEmpty (BasedRay D) := by
  refine ⟨fun r => ?_⟩
  have hinj : Function.Injective r.val := by
    intro i j hij
    have h := r.2.2 i j
    rw [hij, SimpleGraph.dist_self] at h
    unfold Nat.dist at h
    omega
  exact not_injective_infinite_finite r.val hinj

/-- F3: for a finite group, the frozen hypothesis `hsphere` fails. -/
theorem frozen_hsphere_false_of_finite {G : Type*} [Group G] [TopologicalSpace G] [Finite G]
    (D : CayleyData G) : ¬ Nonempty (Boundary D ≃ₜ SphereTwo) := by
  rintro ⟨e⟩
  haveI := frozen_basedRay_empty_of_finite D
  obtain ⟨x, hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨r, -⟩ := Quotient.exists_rep (s := raySetoid D) (e.symm ⟨x, hx⟩)
  exact IsEmpty.false r

end Frozen

/-! ## 2. Generators and Cayley graphs -/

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

end Gens

/-! ## 3. Hyperbolic three-space: the readers' models and the frozen one -/

section H3

/-- The frozen upper half-space and reader B's/C's (a subtype of `EuclideanSpace ℝ (Fin 3)`). -/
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

/-- Pushing the frozen isometry group to reader A's permutations (same carrier type). -/
noncomputable def homA : H3Isom →* Equiv.Perm ReaderA.H3 where
  toFun f := (f.val.toEquiv : Equiv.Perm HyperbolicThree)
  map_one' := Equiv.ext fun x => rfl
  map_mul' f g := Equiv.ext fun x => rfl

end H3

/-! ## 4. Conclusion bridges: frozen conclusion ⇒ readers' conclusions -/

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

end Concl

/-! ## 5. Reader A -/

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

/-- OPEN BRIDGE (c) for reader A: A's visual boundary (rays with arbitrary start, topology
`mkOfNhds` of Gromov-product neighbourhoods) is homeomorphic to the frozen boundary (based rays,
quotient of the pointwise-convergence topology). Standard for hyperbolic Cayley graphs
(Bridson–Haefliger III.H.3); not in Mathlib. -/
def BridgeA_Boundary.{u} : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] (S : Set G) (D : CayleyData G),
    D.graph = ReaderA.cayleyGraph S → ReaderA.IsHyperbolicWRT S →
    Nonempty (ReaderA.Boundary S ≃ₜ Boundary D)

theorem closure_A_reading_main.{u} (hB : BridgeA_Boundary.{u}) :
    type_of% @ReaderA.reading_main.{u} := by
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
  obtain ⟨e⟩ := hB G S (mkCD hfin.toFinset hc) hD ⟨hfin, hconn, δ, hthin⟩
  obtain ⟨h⟩ := hbd
  obtain ⟨ρ, hpr, hco, hker⟩ := OAI.CannonRelease.cannon G (mkCD hfin.toFinset hc)
    (readerA_thin_to_frozen S _ hD δ hthin) ⟨e.symm.trans h⟩
  exact conclA ρ hpr hco hker

end ReaderABridge

/-! ## 6. Reader B -/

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

/-- (a) Reader B's Theorem 1.1 from the frozen theorem. -/
theorem closure_B_readingTheorem1_1 : type_of% @ReaderB.readingTheorem1_1 := by
  intro G _ h
  obtain ⟨S, hgen, ⟨δ, hthin⟩, ⟨e⟩⟩ := h
  have hc : (ΓB S).Connected := by
    show (SimpleGraph.mulCayley (symmGens S : Set G)).Connected
    rw [mulCayley_symmGens]
    exact mulCayley_connected_of_closure S hgen
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨f⟩ := bdryB_homeo S hc
  obtain ⟨ρ, hpr, hco, hker⟩ :=
    OAI.CannonRelease.cannon G (mkCD S hc) (thinB S hc δ hthin) ⟨f.symm.trans e⟩
  exact conclB ρ hpr hco hker

end ReaderBBridge

/-! ## 7. Reader C: the gap -/

/-- (b) Reader C's theorem (arbitrary topology instance on its boundary) is EQUIVALENT to the
statement whose boundary hypothesis is a bare bijection with `S²` (a cardinality condition). -/
theorem gap_C_reading_thm_1_1_iff_cardinality :
    type_of% @ReaderC.reading_thm_1_1 ↔
    ∀ {G : Type} [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ → ∀ δ : ℕ,
      ReaderC.IsThinTriangles S δ → Nonempty (ReaderC.Boundary S ≃ ReaderC.Sphere2) →
      ∃ ρ : G → ReaderC.H3 → ReaderC.H3, ReaderC.IsH3ActionHom ρ ∧ ReaderC.IsProperAction ρ ∧
        ReaderC.IsCocompactAction ρ ∧ Set.Finite {g : G | ρ g = fun p => p} := by
  constructor
  · intro h G _ S hgen δ hthin he
    obtain ⟨e⟩ := he
    letI : TopologicalSpace (ReaderC.Boundary S) := TopologicalSpace.induced e inferInstance
    refine h S hgen δ hthin ⟨{
      toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 ?_ }⟩
    first
    | simpa using continuous_id
    | (convert continuous_id using 1; ext x; simp)
  · intro h G _ S hgen δ hthin _ he
    obtain ⟨e⟩ := he
    exact h S hgen δ hthin ⟨e.toEquiv⟩

/-- (b) The same defect for reader C's torsion-free corollary: equivalent to the bare-bijection form. -/
theorem gap_C_reading_cor_torsion_free_iff_cardinality :
    type_of% @ReaderC.reading_cor_torsion_free ↔
    ∀ {G : Type} [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ → ∀ δ : ℕ,
      ReaderC.IsThinTriangles S δ → (∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1) →
      Nonempty (ReaderC.Boundary S ≃ ReaderC.Sphere2) →
      ∃ ρ : G → ReaderC.H3 → ReaderC.H3, ReaderC.IsH3ActionHom ρ ∧ ReaderC.IsProperAction ρ ∧
        ReaderC.IsCocompactAction ρ ∧ ∀ g : G, ∀ p : ReaderC.H3, ρ g p = p → g = 1 := by
  constructor
  · intro h G _ S hgen δ hthin htf he
    obtain ⟨e⟩ := he
    letI : TopologicalSpace (ReaderC.Boundary S) := TopologicalSpace.induced e inferInstance
    refine h S hgen δ hthin htf ⟨{
      toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 ?_ }⟩
    first
    | simpa using continuous_id
    | (convert continuous_id using 1; ext x; simp)
  · intro h G _ S hgen δ hthin htf _ he
    obtain ⟨e⟩ := he
    exact h S hgen δ hthin htf ⟨e.toEquiv⟩

end CannonClosure

#print axioms CannonClosure.closure_B_readingTheorem1_1
#print axioms CannonClosure.closure_A_reading_main
#print axioms CannonClosure.gap_C_reading_thm_1_1_iff_cardinality
#print axioms CannonClosure.frozen_proper_finite_kernel
#print axioms CannonClosure.frozen_cosh_hyperbolicDist
#print axioms CannonClosure.frozen_hyperbolicDist_eq_zero
#print axioms CannonClosure.frozen_hsphere_false_of_finite
#print axioms CannonClosure.frozen_free_of_torsionFree
#print axioms CannonClosure.readerC_hdist_Φ
#print axioms CannonClosure.gap_C_reading_cor_torsion_free_iff_cardinality
#print axioms CannonClosure.bdryB_homeo
#print axioms CannonClosure.thinB
#print axioms CannonClosure.readerA_thin_to_frozen
#print axioms CannonClosure.conclA
#print axioms CannonClosure.conclB
