import Closure.Elasticity
import Closure.ElasticityDomain

/-!
# The analytic bridges of the elasticity closure (run 2026-12-03T2028Z, target O, family O140)

`BridgeA_DN` and `BridgeB_DN` are proved modulo `DirichletSolvable` and named facts identifying
the frozen Sobolev objects with each reader's (see the section "Named facts").
-/

namespace ClosureElasticity.DNBridges

open MeasureTheory Set OAI.Elasticity

/-! ## The frozen trace relation is an equivalence -/

theorem coordDeriv_add {f g : X → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (i : Fin 3) : coordDeriv (f + g) i = coordDeriv f i + coordDeriv g i := by
  funext x
  simp only [coordDeriv, Pi.add_apply]
  rw [fderiv_add ((smooth_differentiable' hf) x) ((smooth_differentiable' hg) x)]
  rfl
where
  smooth_differentiable' {f : X → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Differentiable ℝ f := by
    first
    | exact hf.differentiable (by simp)
    | exact hf.differentiable le_top
    | exact hf.differentiable (by decide)

theorem coordDeriv_neg (f : X → V) (i : Fin 3) : coordDeriv (-f) i = -coordDeriv f i := by
  funext x
  first
  | (simp only [coordDeriv, Pi.neg_apply, fderiv_neg, neg_apply]; done)
  | (simp only [coordDeriv, Pi.neg_apply, fderiv_neg, ContinuousLinearMap.neg_apply]; done)
  | (simp only [coordDeriv, Pi.neg_apply]
     rw [show (-f) = fun y => -f y from rfl, fderiv_neg]
     rfl)

theorem coordDeriv_zero (i : Fin 3) : coordDeriv (0 : X → V) i = 0 := by
  funext x
  simp [coordDeriv]

/-- The test jets form an additive subgroup of the ambient space. -/
def testJetsSubgroup (Ω : Set X) : AddSubgroup (Ambient Ω) where
  carrier := TestJets Ω
  zero_mem' := by
    refine ⟨0, MemLp.zero, fun i => by rw [coordDeriv_zero]; exact MemLp.zero, contDiff_const,
      HasCompactSupport.zero, by simp, ?_, ?_⟩
    · rfl
    · funext i
      symm
      simp only [Prod.snd_zero, Pi.zero_apply]
      rw [MemLp.toLp_congr _ (MemLp.zero : MemLp (0 : X → V) 2 (volume.restrict Ω))
        (by rw [coordDeriv_zero]), MemLp.toLp_zero]
  add_mem' := by
    rintro a b ⟨f, hf, hd, hfs, hfc, hft, ha1, ha2⟩ ⟨g, hg, he, hgs, hgc, hgt, hb1, hb2⟩
    have hsum : ∀ i, coordDeriv (f + g) i = coordDeriv f i + coordDeriv g i :=
      coordDeriv_add hfs hgs
    refine ⟨f + g, hf.add hg, fun i => by rw [hsum i]; exact (hd i).add (he i), hfs.add hgs,
      hfc.add hgc, ?_, ?_, ?_⟩
    · exact (tsupport_add f g).trans (union_subset hft hgt)
    · show a.1 + b.1 = _
      rw [ha1, hb1, ← MemLp.toLp_add]
    · show a.2 + b.2 = _
      rw [ha2, hb2]
      funext i
      rw [Pi.add_apply, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (by rw [hsum i])
  neg_mem' := by
    rintro a ⟨f, hf, hd, hfs, hfc, hft, ha1, ha2⟩
    have hd' : ∀ i, MemLp (coordDeriv (-f) i) 2 (volume.restrict Ω) := fun i => by
      rw [coordDeriv_neg]; exact (hd i).neg
    have hfs' : ContDiff ℝ (⊤ : ℕ∞) (-f) := hfs.neg
    have hfc' : HasCompactSupport (-f) := hfc.neg
    have hft' : tsupport (-f) ⊆ Ω := by rw [tsupport_neg]; exact hft
    refine ⟨-f, hf.neg, hd', hfs', hfc', hft', ?_, ?_⟩
    · show -a.1 = _
      rw [ha1, ← MemLp.toLp_neg]
    · show -a.2 = _
      rw [ha2]
      funext i
      rw [Pi.neg_apply, ← MemLp.toLp_neg]
      exact MemLp.toLp_congr _ _ (by rw [coordDeriv_neg])

theorem mem_closure_testJets_iff (Ω : Set X) (a : Ambient Ω) :
    a ∈ closure (TestJets Ω) ↔ a ∈ (testJetsSubgroup Ω).topologicalClosure := Iff.rfl

theorem sameTrace_equivalence (Ω : Set X) : Equivalence (SameTrace Ω) where
  refl u := by
    show u.val - u.val ∈ closure (TestJets Ω)
    rw [sub_self, mem_closure_testJets_iff]; exact zero_mem _
  symm {u v} h := by
    show v.val - u.val ∈ closure (TestJets Ω)
    rw [← neg_sub, mem_closure_testJets_iff]
    exact neg_mem ((mem_closure_testJets_iff _ _).1 h)
  trans {u v w} h₁ h₂ := by
    show u.val - w.val ∈ closure (TestJets Ω)
    rw [← sub_add_sub_cancel u.val v.val w.val, mem_closure_testJets_iff]
    exact add_mem ((mem_closure_testJets_iff _ _).1 h₁) ((mem_closure_testJets_iff _ _).1 h₂)

/-- Equal frozen traces mean the same-trace relation (not only its equivalence closure). -/
theorem sameTrace_of_trace_eq {Ω : Set X} {u : H1 Ω} {f : BoundaryData Ω}
    (h : trace Ω u = f) : SameTrace Ω u f.out := by
  have h' : Quot.mk (SameTrace Ω) u = Quot.mk (SameTrace Ω) f.out := by
    rw [Quot.out_eq]; exact h
  exact (sameTrace_equivalence Ω).eqvGen_iff.1 (Quot.eqvGen_exact h')

/-! ## Test fields give frozen zero-trace elements -/

/-- The frozen jet of a smooth compactly supported field in `Ω`: an element of `H1` with zero
trace whose components are a.e. the field and its coordinate derivatives. -/
theorem exists_testJet {Ω : Set X} {φ : X → V} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∃ j : H1 Ω, HasZeroTrace Ω j ∧ (j.val.1 : X → V) =ᵐ[volume.restrict Ω] φ ∧
      ∀ i, (j.val.2 i : X → V) =ᵐ[volume.restrict Ω] coordDeriv φ i := by
  have hf : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  have hcd : ∀ i, Continuous (coordDeriv φ i) := fun i =>
    (smooth_continuous_fderiv' hφ).clm_apply continuous_const
  have hd : ∀ i, MemLp (coordDeriv φ i) 2 (volume.restrict Ω) := fun i =>
    ((hcd i).memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  have hT : ((hf.toLp φ, fun i => (hd i).toLp (coordDeriv φ i)) : Ambient Ω) ∈ TestJets Ω :=
    ⟨φ, hf, hd, hφ, hc, hs, rfl, rfl⟩
  have hS : ((hf.toLp φ, fun i => (hd i).toLp (coordDeriv φ i)) : Ambient Ω) ∈ SmoothJets Ω :=
    ⟨φ, hf, hd, hφ, rfl, rfl⟩
  exact ⟨⟨_, subset_closure hS⟩, subset_closure hT, hf.coeFn_toLp, fun i => (hd i).coeFn_toLp⟩
where
  smooth_continuous_fderiv' {φ : X → V} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
      Continuous (fderiv ℝ φ) := by
    first
    | exact hφ.continuous_fderiv (by simp)
    | exact hφ.continuous_fderiv le_top
    | exact hφ.continuous_fderiv (by decide)

/-! ## Reader A -/

/-- Reader A's representation of a frozen `H1` element: the field and its Jacobian
`(Du) i j = ∂_j u_i`. -/
noncomputable def funA {Ω : Set X} (h : H1 Ω) : ReaderA.E3 → ReaderA.E3 := fun x => h.val.1 x

noncomputable def derA {Ω : Set X} (h : H1 Ω) : ReaderA.E3 → ReaderA.M3 :=
  fun x => Matrix.of fun i j => h.val.2 j x i

/-- **Named fact A1** (integration by parts for smooth jets, then the `L²` limit): every frozen
`H1` element is a reader-A `H¹` pair. -/
def FrozenH1_IsH1A : Prop :=
  ∀ Ω : Set X, Domain Ω → ∀ h : H1 Ω, ReaderA.IsH1 Ω (funA h) (derA h)

/-- **Named fact A2** (frozen zero trace ⇒ reader A's `H¹₀`): the `L²×L²` closure of the
test jets is contained in reader A's `H¹`-closure of `C_c^∞(Ω)` fields. -/
def FrozenSameTrace_IsH10A : Prop :=
  ∀ Ω : Set X, Domain Ω → ∀ u v : H1 Ω, SameTrace Ω u v →
    ReaderA.IsH10 Ω (funA u - funA v) (derA u - derA v)

theorem energy_eq_energyPairingA (Ω : Set X) (lam mu : X → ℝ) (u v : H1 Ω) :
    energy Ω lam mu u v = ReaderA.energyPairing Ω lam mu (derA u) (derA v) := by
  unfold energy ReaderA.energyPairing
  congr 1
  funext x
  simp only [div, strain, derA, ReaderA.divergence, ReaderA.frob, ReaderA.strain,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul]
  ring

/-- A frozen weak solution is a reader-A weak solution. -/
theorem isWeakSolA {Ω : Set X} {lam mu : X → ℝ} {u : H1 Ω} (hH : ReaderA.IsH1 Ω (funA u) (derA u))
    (hu : WeakSolution Ω lam mu u) : ReaderA.IsWeakSol Ω lam mu (funA u) (derA u) := by
  refine ⟨hH, fun φ hφ => ?_⟩
  obtain ⟨j, hj0, -, hj2⟩ := exists_testJet hφ.1 hφ.2.1 hφ.2.2
  have h0 := hu j hj0
  rw [← h0]
  unfold energy
  refine integral_congr_ae ?_
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ i, (j.val.2 i : X → V) x = coordDeriv φ i x :=
    ae_all_iff.2 hj2
  filter_upwards [hall] with x hx
  simp only [div, strain, hx, derA, coordDeriv, coordVector, ReaderA.frob, ReaderA.stress,
    ReaderA.jac, ReaderA.divergence, ReaderA.strain, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul]
  simp
  ring

theorem bridgeA_DN_of (hS : DirichletSolvable) (h1 : FrozenH1_IsH1A)
    (h0 : FrozenSameTrace_IsH10A) : BridgeA_DN := by
  intro Ω lam₁ mu₁ lam₂ mu₂ hΩ ha₁ ha₂ hΛ
  funext f g
  obtain ⟨hs₁t, hs₁w⟩ := dirichletSolution_spec (hS Ω hΩ lam₁ mu₁ ha₁ f)
  obtain ⟨hs₂t, hs₂w⟩ := dirichletSolution_spec (hS Ω hΩ lam₂ mu₂ ha₂ f)
  have key := hΛ (funA f.out) (derA f.out) (funA g.out) (derA g.out)
    (funA (dirichletSolution Ω lam₁ mu₁ f)) (derA (dirichletSolution Ω lam₁ mu₁ f))
    (funA (dirichletSolution Ω lam₂ mu₂ f)) (derA (dirichletSolution Ω lam₂ mu₂ f))
    (h1 Ω hΩ _) (h1 Ω hΩ _)
    ⟨isWeakSolA (h1 Ω hΩ _) hs₁w, h0 Ω hΩ _ _ (sameTrace_of_trace_eq hs₁t)⟩
    ⟨isWeakSolA (h1 Ω hΩ _) hs₂w, h0 Ω hΩ _ _ (sameTrace_of_trace_eq hs₂t)⟩
  simp only [DN]
  rw [energy_eq_energyPairingA, energy_eq_energyPairingA]
  exact key

/-! ## Reader B (transport by `eB`) -/

/-- Reader B's representation of a frozen `H1` element on `eB ⁻¹' Ω`. -/
noncomputable def funB {Ω : Set ReaderB.X} (h : H1 (eB ⁻¹' Ω)) : ReaderB.X → (Fin 3 → ℝ) :=
  fun x i => h.val.1 (eB.symm x) i

noncomputable def derB {Ω : Set ReaderB.X} (h : H1 (eB ⁻¹' Ω)) : ReaderB.X → ReaderB.Mat :=
  fun x => Matrix.of fun i j => h.val.2 j (eB.symm x) i

/-- **Named fact B1** (as A1, transported): every frozen `H1` element is a reader-B `H1Elt`. -/
def FrozenH1_H1EltB : Prop :=
  ∀ Ω : Set ReaderB.X, ReaderB.GoodDomain Ω → ∀ h : H1 (eB ⁻¹' Ω),
    ∃ a : ReaderB.H1Elt Ω, a.u = funB h ∧ a.G = derB h

/-- **Named fact B2** (frozen zero trace ⇒ reader B's `H¹₀`). -/
def FrozenSameTrace_ClosureTestB : Prop :=
  ∀ Ω : Set ReaderB.X, ReaderB.GoodDomain Ω → ∀ u v : H1 (eB ⁻¹' Ω), SameTrace _ u v →
    ReaderB.ClosureTest Ω (fun x => funB u x - funB v x) (fun x => derB u x - derB v x)

/-- **Named fact B3** (reader B's `H¹₀` ⇒ frozen zero trace): a reader-B `H1Elt` in the
`H¹`-closure of test fields is, up to null sets, a frozen zero-trace element. -/
def ClosureTestB_FrozenZeroTrace : Prop :=
  ∀ Ω : Set ReaderB.X, ReaderB.GoodDomain Ω → ∀ v : ReaderB.H1Elt Ω,
    ReaderB.ClosureTest Ω v.u v.G →
      ∃ h : H1 (eB ⁻¹' Ω), HasZeroTrace _ h ∧ v.G =ᵐ[volume.restrict Ω] derB h

theorem eB_measurePreserving : MeasurePreserving (eB : X → ReaderB.X) volume volume := by
  first
  | exact PiLp.volume_preserving_ofLp (ι := Fin 3)
  | exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  | exact EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)

theorem setIntegral_eB {Ω : Set ReaderB.X} (F : ReaderB.X → ℝ) :
    ∫ x in Ω, F x = ∫ y in eB ⁻¹' Ω, F (eB y) :=
  (eB_measurePreserving.setIntegral_preimage_emb eB.toHomeomorph.measurableEmbedding F Ω).symm

theorem bform_eq_energy {Ω : Set ReaderB.X} (l m : ReaderB.X → ℝ) (a b : ReaderB.H1Elt Ω)
    (u v : H1 (eB ⁻¹' Ω)) (ha : a.G =ᵐ[volume.restrict Ω] derB u)
    (hb : b.G =ᵐ[volume.restrict Ω] derB v) :
    ReaderB.Bform Ω l m a b = energy (eB ⁻¹' Ω) (l ∘ eB) (m ∘ eB) u v := by
  unfold ReaderB.Bform
  rw [integral_congr_ae (g := fun x => l x * ReaderB.divG (derB u x) * ReaderB.divG (derB v x) +
      2 * m x * ∑ i, ∑ j, ReaderB.strain (derB u x) i j * ReaderB.strain (derB v x) i j)
    (by filter_upwards [ha, hb] with x hx hy; rw [hx, hy]), setIntegral_eB]
  unfold energy
  first
  | rfl
  | (congr 1
     funext y
     simp only [derB, ReaderB.divG, ReaderB.strain, div, strain, Matrix.of_apply,
       ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
     done)

theorem bridgeB_DN_of (hS : DirichletSolvable) (h1 : FrozenH1_H1EltB)
    (h0 : FrozenSameTrace_ClosureTestB) (h3 : ClosureTestB_FrozenZeroTrace) : BridgeB_DN := by
  intro Ω l₁ m₁ l₂ m₂ hG hΩ ha₁ ha₂ hDN
  funext f g
  obtain ⟨hs₁t, hs₁w⟩ := dirichletSolution_spec (hS _ hΩ _ _ ha₁ f)
  obtain ⟨hs₂t, hs₂w⟩ := dirichletSolution_spec (hS _ hΩ _ _ ha₂ f)
  obtain ⟨w, hwu, hwG⟩ := h1 Ω hG f.out
  obtain ⟨gg, -, hgG⟩ := h1 Ω hG g.out
  obtain ⟨a₁, ha₁u, ha₁G⟩ := h1 Ω hG (dirichletSolution _ (l₁ ∘ eB) (m₁ ∘ eB) f)
  obtain ⟨a₂, ha₂u, ha₂G⟩ := h1 Ω hG (dirichletSolution _ (l₂ ∘ eB) (m₂ ∘ eB) f)
  have ws₁ : ReaderB.IsWeakSol Ω l₁ m₁ w a₁ := by
    refine ⟨?_, fun v hv => ?_⟩
    · rw [ha₁u, ha₁G, hwu, hwG]
      exact h0 Ω hG _ _ (sameTrace_of_trace_eq hs₁t)
    · obtain ⟨h, hh0, hhG⟩ := h3 Ω hG v hv
      rw [bform_eq_energy l₁ m₁ a₁ v _ h (by rw [ha₁G]) hhG]
      exact hs₁w h hh0
  have ws₂ : ReaderB.IsWeakSol Ω l₂ m₂ w a₂ := by
    refine ⟨?_, fun v hv => ?_⟩
    · rw [ha₂u, ha₂G, hwu, hwG]
      exact h0 Ω hG _ _ (sameTrace_of_trace_eq hs₂t)
    · obtain ⟨h, hh0, hhG⟩ := h3 Ω hG v hv
      rw [bform_eq_energy l₂ m₂ a₂ v _ h (by rw [ha₂G]) hhG]
      exact hs₂w h hh0
  have key := hDN w gg a₁ a₂ ws₁ ws₂
  simp only [DN]
  rw [← bform_eq_energy l₁ m₁ a₁ gg _ _ (by rw [ha₁G]) (by rw [hgG]),
    ← bform_eq_energy l₂ m₂ a₂ gg _ _ (by rw [ha₂G]) (by rw [hgG])]
  exact key

end ClosureElasticity.DNBridges

/-! ## The readings modulo the named facts (domain bridges from `Domain.lean`) -/

open ClosureElasticity ClosureElasticity.DNBridges in
theorem readingA_main_of_facts (hS : DirichletSolvable) (h1 : FrozenH1_IsH1A)
    (h0 : FrozenSameTrace_IsH10A) : type_of% @ReaderA.reading_thm_main :=
  closure_A_thm_main_of_DN (bridgeA_DN_of hS h1 h0)

open ClosureElasticity ClosureElasticity.DNBridges in
theorem readingA_abstract_of_facts (hS : DirichletSolvable) (h1 : FrozenH1_IsH1A)
    (h0 : FrozenSameTrace_IsH10A) : type_of% @ReaderA.reading_abstract :=
  closure_A_abstract_of_DN (bridgeA_DN_of hS h1 h0)

open ClosureElasticity ClosureElasticity.DNBridges in
theorem readingB_main_of_facts (hS : DirichletSolvable) (h1 : FrozenH1_H1EltB)
    (h0 : FrozenSameTrace_ClosureTestB) (h3 : ClosureTestB_FrozenZeroTrace) :
    type_of% @ReaderB.readingMain :=
  closure_B_main_of_DN (bridgeB_DN_of hS h1 h0 h3)

open ClosureElasticity ClosureElasticity.DNBridges in
theorem readingB_abstract_of_facts (hS : DirichletSolvable) (h1 : FrozenH1_H1EltB)
    (h0 : FrozenSameTrace_ClosureTestB) (h3 : ClosureTestB_FrozenZeroTrace) :
    type_of% @ReaderB.readingAbstract :=
  closure_B_abstract_of_DN (bridgeB_DN_of hS h1 h0 h3)

#print axioms ClosureElasticity.DNBridges.sameTrace_of_trace_eq
#print axioms ClosureElasticity.DNBridges.bridgeA_DN_of
#print axioms ClosureElasticity.DNBridges.bridgeB_DN_of
#print axioms readingA_main_of_facts
#print axioms readingA_abstract_of_facts
#print axioms readingB_main_of_facts
#print axioms readingB_abstract_of_facts
