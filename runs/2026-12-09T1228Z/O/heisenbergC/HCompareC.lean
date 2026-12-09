import Mathlib
import Readings.Heisenberg

/-!
# HCompareC (closure module for reader C of the Heisenberg target, O157)

Reader C (`ReaderHC`) states the claim for every model `M : QLA n d` of the quasi-local algebra: a
C*-algebra with injective compatible unital *-embeddings `ι G` of the local matrix algebras whose
union is dense. This module proves that any two models are canonically *-isomorphic
(`compareEquiv`), compatibly with the embeddings, the translations and the dynamics.

* `spectrum_ι`, `norm_ι_eq`: an injective unital *-homomorphism of a matrix algebra into a
  C*-algebra preserves spectra, hence norms (C*-identity and spectral radius).
* `compare M N : M.A →⋆ₐ[ℂ] N.A`: extension by continuity (`LinearMap.extendOfIsometry`) of the map
  `M.ι G B ↦ N.ι G B`, defined on the direct sum of the local algebras.
* `compareEquiv`, `compare_T`, `ι_exp`, `compare_dyn`, `isDynamics_transport`.
-/

open Filter Topology ReaderHC

noncomputable section

namespace ClosureH

variable {n d : ℕ}

/-! ### Spectra and norms of local elements -/

theorem spectrum_ι (M : QLA n d) (G : Finset (Site d)) (B : LocalAlg n G) :
    spectrum ℂ (M.ι G B) = spectrum ℂ B := by
  apply Set.Subset.antisymm (AlgHom.spectrum_apply_subset (M.ι G) B)
  intro r hr
  rw [spectrum.mem_iff] at hr ⊢
  intro hu
  set X : LocalAlg n G := algebraMap ℂ (LocalAlg n G) r - B with hX
  have hdet : X.det = 0 := by
    by_contra h
    exact hr ((Matrix.isUnit_iff_isUnit_det X).2 (isUnit_iff_ne_zero.2 h))
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let C : LocalAlg n G := Matrix.of fun i _ => v i
  have hC : X * C = 0 := by
    ext i j
    have := congrFun hv i
    simpa [C, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hC0 : C ≠ 0 := by
    intro h
    apply hv0
    funext i
    have := congrFun (congrFun h i) (fun _ => 0)
    simpa [C] using this
  have hι : M.ι G X = algebraMap ℂ M.A r - M.ι G B := by
    rw [hX, map_sub, AlgHomClass.commutes]
  have h0 : M.ι G C = 0 := by
    have h1 : M.ι G X * M.ι G C = 0 := by rw [← map_mul, hC, map_zero]
    rw [hι] at h1
    exact hu.mul_right_eq_zero.1 h1
  apply hC0
  apply M.ι_injective G
  rw [h0, map_zero]

theorem nnnorm_mul_self_ι (M : QLA n d) (G : Finset (Site d)) (B : LocalAlg n G) :
    ((‖M.ι G B‖₊ * ‖M.ι G B‖₊ : NNReal) : ENNReal) = spectralRadius ℂ (star B * B) := by
  have hs := (IsSelfAdjoint.star_mul_self (M.ι G B)).spectralRadius_eq_nnnorm
  rw [CStarRing.nnnorm_star_mul_self, ← map_star, ← map_mul] at hs
  rw [← hs, spectralRadius, spectralRadius, quasispectrum_eq_spectrum_union_zero,
    quasispectrum_eq_spectrum_union_zero, spectrum_ι]

theorem norm_ι_eq (M N : QLA n d) (G : Finset (Site d)) (B : LocalAlg n G) :
    ‖M.ι G B‖ = ‖N.ι G B‖ := by
  have h := (nnnorm_mul_self_ι M G B).trans (nnnorm_mul_self_ι N G B).symm
  rw [ENNReal.coe_inj] at h
  have h2 : ‖M.ι G B‖₊ = ‖N.ι G B‖₊ := (mul_self_inj zero_le zero_le).1 h
  rw [← coe_nnnorm, h2, coe_nnnorm]

/-! ### Density and common local algebras -/

theorem denseRange_local (M : QLA n d) :
    DenseRange (fun p : (Σ G : Finset (Site d), LocalAlg n G) => M.ι p.1 p.2) := by
  intro a
  rw [Set.range_sigma_eq_iUnion_range]
  exact M.ι_dense a

theorem ι_union_left (M : QLA n d) (F G : Finset (Site d)) (B : LocalAlg n F) :
    M.ι (F ∪ G) (liftTo (F ∪ G) F B) = M.ι F B :=
  M.ι_compat F (F ∪ G) Finset.subset_union_left B

theorem ι_union_right (M : QLA n d) (F G : Finset (Site d)) (B : LocalAlg n G) :
    M.ι (F ∪ G) (liftTo (F ∪ G) G B) = M.ι G B :=
  M.ι_compat G (F ∪ G) Finset.subset_union_right B

/-- Any two local elements lie in one local algebra, with the same matrices for every model. -/
theorem exists_common (F G : Finset (Site d)) (B : LocalAlg n F) (C : LocalAlg n G) :
    ∃ (H : Finset (Site d)) (B' C' : LocalAlg n H), ∀ M : QLA n d,
      M.ι H B' = M.ι F B ∧ M.ι H C' = M.ι G C :=
  ⟨F ∪ G, liftTo (F ∪ G) F B, liftTo (F ∪ G) G C, fun M =>
    ⟨ι_union_left M F G B, ι_union_right M F G C⟩⟩

/-! ### The comparison map -/

/-- The direct sum of the local algebras. -/
abbrev LocSum (n d : ℕ) := DirectSum (Finset (Site d)) (fun G => LocalAlg n G)

/-- The sum of the embeddings, a linear map from the direct sum of the local algebras. -/
def emb (M : QLA n d) : LocSum n d →ₗ[ℂ] M.A :=
  DirectSum.toModule ℂ (Finset (Site d)) M.A (fun G => (M.ι G).toAlgHom.toLinearMap)

theorem emb_lof (M : QLA n d) (G : Finset (Site d)) (B : LocalAlg n G) :
    emb M (DirectSum.lof ℂ (Finset (Site d)) (fun G => LocalAlg n G) G B) = M.ι G B := by
  rw [emb, DirectSum.toModule_lof]
  rfl

theorem emb_common (M N : QLA n d) (x : LocSum n d) :
    ∃ (H : Finset (Site d)) (B : LocalAlg n H), emb M x = M.ι H B ∧ emb N x = N.ι H B := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | of G B =>
    refine ⟨G, B, ?_, ?_⟩
    · rw [← DirectSum.lof_eq_of ℂ, emb_lof]
    · rw [← DirectSum.lof_eq_of ℂ, emb_lof]
  | add x y hx hy =>
    obtain ⟨H1, B1, h1, h1'⟩ := hx
    obtain ⟨H2, B2, h2, h2'⟩ := hy
    refine ⟨H1 ∪ H2, liftTo (H1 ∪ H2) H1 B1 + liftTo (H1 ∪ H2) H2 B2, ?_, ?_⟩
    · rw [map_add, map_add, h1, h2, ι_union_left, ι_union_right]
    · rw [map_add, map_add, h1', h2', ι_union_left, ι_union_right]

theorem denseRange_emb (M : QLA n d) : DenseRange (emb M) := by
  refine Dense.mono ?_ (denseRange_local M)
  rintro _ ⟨⟨G, B⟩, rfl⟩
  exact ⟨DirectSum.lof ℂ _ (fun G => LocalAlg n G) G B, emb_lof M G B⟩

theorem norm_emb (M N : QLA n d) (x : LocSum n d) : ‖emb N x‖ = ‖emb M x‖ := by
  obtain ⟨H, B, h1, h2⟩ := emb_common M N x
  rw [h1, h2, norm_ι_eq]

/-- The comparison map as a linear isometry. -/
def compareL (M N : QLA n d) : M.A →ₗᵢ[ℂ] N.A :=
  (emb N).extendOfIsometry (denseRange_emb M) (norm_emb M N)

theorem compareL_ι (M N : QLA n d) (G : Finset (Site d)) (B : LocalAlg n G) :
    compareL M N (M.ι G B) = N.ι G B := by
  rw [← emb_lof M G B, compareL, LinearMap.extendOfIsometry_eq, emb_lof]

theorem continuous_compareL (M N : QLA n d) : Continuous (compareL M N) :=
  (compareL M N).continuous

theorem compareL_mul (M N : QLA n d) (a b : M.A) :
    compareL M N (a * b) = compareL M N a * compareL M N b := by
  refine (denseRange_local M).induction_on₂
    (p := fun a b => compareL M N (a * b) = compareL M N a * compareL M N b) ?_ ?_ a b
  · exact isClosed_eq ((continuous_compareL M N).comp (continuous_fst.mul continuous_snd))
      (((continuous_compareL M N).comp continuous_fst).mul
        ((continuous_compareL M N).comp continuous_snd))
  · rintro ⟨F, B⟩ ⟨G, C⟩
    dsimp only
    rw [← ι_union_left M F G B, ← ι_union_right M F G C, ← map_mul, compareL_ι, compareL_ι,
      compareL_ι, map_mul]

theorem compareL_star (M N : QLA n d) (a : M.A) :
    compareL M N (star a) = star (compareL M N a) := by
  refine (denseRange_local M).induction_on
    (p := fun a => compareL M N (star a) = star (compareL M N a)) a ?_ ?_
  · exact isClosed_eq ((continuous_compareL M N).comp continuous_star)
      ((continuous_compareL M N).star)
  · rintro ⟨F, B⟩
    dsimp only
    rw [← map_star, compareL_ι, compareL_ι, map_star]

theorem compareL_one (M N : QLA n d) : compareL M N 1 = 1 := by
  rw [← map_one (M.ι ∅), compareL_ι, map_one]

/-- The canonical *-homomorphism between two models, `M.ι G B ↦ N.ι G B`. -/
def compare (M N : QLA n d) : M.A →⋆ₐ[ℂ] N.A where
  toFun := compareL M N
  map_one' := compareL_one M N
  map_mul' := compareL_mul M N
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [map_smul, compareL_one]
  map_star' := compareL_star M N

theorem compare_apply (M N : QLA n d) (a : M.A) : compare M N a = compareL M N a := rfl

theorem compare_ι (M N : QLA n d) (G : Finset (Site d)) (B : LocalAlg n G) :
    compare M N (M.ι G B) = N.ι G B :=
  compareL_ι M N G B

theorem norm_compare (M N : QLA n d) (a : M.A) : ‖compare M N a‖ = ‖a‖ :=
  (compareL M N).norm_map a

theorem continuous_compare (M N : QLA n d) : Continuous (compare M N) :=
  (compareL M N).continuous

/-! ### Uniqueness on local elements -/

theorem ext_local {M : QLA n d} {X : Type*} [TopologicalSpace X] [T2Space X] {f g : M.A → X}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ G B, f (M.ι G B) = g (M.ι G B)) : f = g :=
  hf.ext_on (denseRange_local M) hg (by rintro _ ⟨⟨G, B⟩, rfl⟩; exact h G B)

theorem continuous_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A ≃⋆ₐ[ℂ] B) : Continuous φ :=
  (StarAlgEquiv.isometry φ).continuous

theorem compare_T (M N : QLA n d) (x : Site d) (a : M.A) :
    compare M N (M.T x a) = N.T x (compare M N a) := by
  have h := ext_local (f := fun a => compare M N (M.T x a)) (g := fun a => N.T x (compare M N a))
    ((continuous_compare M N).comp (continuous_starAlgEquiv (M.T x)))
    ((continuous_starAlgEquiv (N.T x)).comp (continuous_compare M N))
    (fun G B => by simp only [M.T_compat, N.T_compat, compare_ι])
  exact congrFun h a

theorem compare_compare (M N : QLA n d) (a : M.A) : compare N M (compare M N a) = a := by
  have h := ext_local (f := fun a => compare N M (compare M N a)) (g := id)
    ((continuous_compare N M).comp (continuous_compare M N)) continuous_id
    (fun G B => by simp only [compare_ι, id])
  exact congrFun h a

/-- The canonical *-isomorphism between two models. -/
def compareEquiv (M N : QLA n d) : M.A ≃⋆ₐ[ℂ] N.A :=
  StarAlgEquiv.ofStarAlgHom (compare M N) (compare N M)
    (StarAlgHom.ext fun a => compare_compare M N a)
    (StarAlgHom.ext fun b => compare_compare N M b)

theorem compareEquiv_apply (M N : QLA n d) (a : M.A) : compareEquiv M N a = compare M N a := rfl

theorem compareEquiv_symm_apply (M N : QLA n d) (b : N.A) :
    (compareEquiv M N).symm b = compare N M b := rfl

/-! ### Exponentials and dynamics -/

theorem ι_exp (M : QLA n d) (G : Finset (Site d)) (X : LocalAlg n G) :
    M.ι G (NormedSpace.exp X) = NormedSpace.exp (M.ι G X) := by
  have hc : Continuous (M.ι G) :=
    LinearMap.continuous_of_finiteDimensional (M.ι G).toAlgHom.toLinearMap
  let _ : Algebra ℚ M.A := Algebra.compHom M.A (algebraMap ℚ ℂ)
  exact open scoped Matrix.Norms.Operator in NormedSpace.map_exp (M.ι G) hc X

theorem compare_dyn (M N : QLA n d) (τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A)) (hτ : IsDynamics M τ)
    (σ : ℝ → N.A → N.A) (hσc : ∀ t, Continuous (σ t))
    (hσ : ∀ (t : ℝ) (G : Finset (Site d)) (B : LocalAlg n G),
      Filter.Tendsto
        (fun k : ℕ =>
          N.ι (box d k)
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • hamiltonian n (box d k))
              * liftTo (box d k) G B
              * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamiltonian n (box d k))))
        Filter.atTop (nhds (σ t (N.ι G B))))
    (t : ℝ) (a : M.A) : compare M N (τ t a) = σ t (compare M N a) := by
  have h := ext_local (f := fun a => compare M N (τ t a)) (g := fun a => σ t (compare M N a))
    ((continuous_compare M N).comp (continuous_starAlgEquiv (τ t)))
    ((hσc t).comp (continuous_compare M N))
    (fun G B => by
      have h1 := ((continuous_compare M N).tendsto _).comp (hτ t G B)
      simp only [Function.comp_def, compare_ι] at h1
      rw [compare_ι]
      exact tendsto_nhds_unique h1 (hσ t G B))
  exact congrFun h a

theorem isDynamics_transport (M N : QLA n d) (σ : ℝ → (N.A ≃⋆ₐ[ℂ] N.A)) (hσ : IsDynamics N σ) :
    IsDynamics M (fun t => ((compareEquiv M N).trans (σ t)).trans (compareEquiv M N).symm) := by
  intro t G B
  have h1 := ((continuous_compare N M).tendsto _).comp (hσ t G B)
  simp only [Function.comp_def, compare_ι] at h1
  simpa only [StarAlgEquiv.trans_apply, compareEquiv_apply, compareEquiv_symm_apply,
    compare_ι] using h1

end ClosureH

#print axioms ClosureH.spectrum_ι
#print axioms ClosureH.norm_ι_eq
#print axioms ClosureH.denseRange_local
#print axioms ClosureH.exists_common
#print axioms ClosureH.compare
#print axioms ClosureH.compare_ι
#print axioms ClosureH.norm_compare
#print axioms ClosureH.continuous_compare
#print axioms ClosureH.ext_local
#print axioms ClosureH.compare_T
#print axioms ClosureH.compareEquiv
#print axioms ClosureH.compareEquiv_apply
#print axioms ClosureH.compareEquiv_symm_apply
#print axioms ClosureH.ι_exp
#print axioms ClosureH.compare_dyn
#print axioms ClosureH.isDynamics_transport
