import Mathlib

/-!
# Transport of reader B's two Tate claims, stated at the SHAPE of reader B's `Tl` (run 2026-12-26T0627Z)

General tool, Mathlib only. Same content as `TateClaimTransport.integral_iff`, `rational_iff` (run 2026-12-26T0027Z),
but the module `T` is a submodule `p` of a product `∀ n, E n` of additive groups, as reader B's
`Tl Y ℓ : Submodule ℤ_[ℓ] (∀ n, H2 Y ℓ n)` is, instead of an abstract `[AddCommGroup T] [Module R T]`.

Why: instantiated at reader B's `Tl`, the abstract version spells the additive monoid of `T` as
`AddCommGroup.toAddCommMonoid Submodule.addCommGroup`, while reader B's `clZ` (elaborated by instance search on the
concrete submodule) spells it `Submodule.addCommMonoid (Pi.addCommMonoid …)`. The two are equal, but the kernel proves
it by unfolding the `AddCommGroup` structure of reader B's `Ext` groups to a constructor and was killed for memory
(run 2026-12-26T0427Z, `bisect/T3.lean`; this run, `bisect/A.lean`: even `clZ (a ⊗ₜ x) = a • cl x`, proved in
reader B's own terms, is killed). Stated here over a VARIABLE family `E`, instance search produces reader B's own
spelling, so the instantiated statements are reader B's syntactically: `bisect/B.lean` checks
`ReaderTateB.clZ f K ℓ hℓ = clZ (ReaderTateB.cl f K ℓ hℓ)` by `rfl` in the kernel at once.
-/

open TensorProduct

namespace TateClaimTransportPi

universe uR uS uP uP' uE uE' uG uG'

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] [Algebra R S]
  {P : Type uP} [AddCommGroup P] {P' : Type uP'} [AddCommGroup P']
  {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}
  {E' : ℕ → Type uE'} [∀ n, AddCommGroup (E' n)] [∀ n, Module R (E' n)] {p' : Submodule R (∀ n, E' n)}
  {G : Type uG} {G' : Type uG'}

/-- Reader B's `clZ` shape: `R ⊗[ℤ] P →ₗ[R] p`. -/
noncomputable abbrev clZ (cl : P →+ p) : R ⊗[ℤ] P →ₗ[R] p :=
  LinearMap.liftBaseChange R cl.toIntLinearMap

/-- Reader B's `clQ` shape: `S ⊗[ℤ] P →ₗ[S] S ⊗[R] p`. -/
noncomputable abbrev clQ (cl : P →+ p) : S ⊗[ℤ] P →ₗ[S] S ⊗[R] p :=
  LinearMap.liftBaseChange S ((TensorProduct.mk R S p 1).toAddMonoidHom.comp cl).toIntLinearMap

variable (Φ : P ≃+ P') (Ψ : p ≃ₗ[R] p') (β : G ≃ G') {cl : P →+ p} {cl' : P' →+ p'}
  {g : G → p →ₗ[R] p} {g' : G' → p' →ₗ[R] p'}

theorem clZ_comm (hcl : ∀ x, Ψ (cl x) = cl' (Φ x)) (t : R ⊗[ℤ] P) :
    Ψ (clZ cl t) = clZ cl' (Φ.toIntLinearEquiv.baseChange ℤ R _ _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [clZ, LinearMap.liftBaseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.map_smul]
    exact congrArg (a • ·) (hcl x)
  | add s t hs ht => simp only [map_add, hs, ht]

theorem clQ_comm (hcl : ∀ x, Ψ (cl x) = cl' (Φ x)) (t : S ⊗[ℤ] P) :
    Ψ.baseChange R S _ _ (clQ (R := R) cl t) = clQ cl' (Φ.toIntLinearEquiv.baseChange ℤ S _ _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [clQ, LinearMap.liftBaseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.map_smul]
    refine congrArg (a • ·) ?_
    change Ψ.baseChange R S _ _ ((1 : S) ⊗ₜ[R] cl x) = (1 : S) ⊗ₜ[R] cl' (Φ x)
    rw [LinearEquiv.baseChange_tmul, hcl]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem gal_comm_bc (hg : ∀ σ a, Ψ (g σ a) = g' (β σ) (Ψ a)) (σ : G) (v : S ⊗[R] p) :
    Ψ.baseChange R S _ _ ((g σ).baseChange S v) = (g' (β σ)).baseChange S (Ψ.baseChange R S _ _ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, hg]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Image of a fixed-point set under an equivalence intertwining the actions. -/
theorem image_fixed {A A' : Type*} (e : A ≃ A') (h : G → A → A) (h' : G' → A' → A')
    (he : ∀ σ a, e (h σ a) = h' (β σ) (e a)) :
    e '' {a | ∀ σ, h σ a = a} = {b | ∀ σ', h' σ' b = b} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩ σ'
    obtain ⟨σ, rfl⟩ := β.surjective σ'
    rw [← he, ha σ]
  · intro hb
    refine ⟨e.symm b, fun σ => e.injective ?_, e.apply_symm_apply b⟩
    rw [he, e.apply_symm_apply, hb]

/-- **The integral claim moves along `(Φ, Ψ, β)`.** -/
theorem integral_iff (hcl : ∀ x, Ψ (cl x) = cl' (Φ x)) (hg : ∀ σ a, Ψ (g σ a) = g' (β σ) (Ψ a)) :
    Set.range (clZ (R := R) cl) = {a | ∀ σ, g σ a = a} ↔
      Set.range (clZ (R := R) cl') = {a | ∀ σ', g' σ' a = a} := by
  have hr : Ψ.toEquiv '' Set.range (clZ (R := R) cl) = Set.range (clZ (R := R) cl') := by
    rw [← Set.range_comp]
    ext b
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (clZ_comm Φ Ψ hcl t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(Φ.toIntLinearEquiv.baseChange ℤ R _ _).symm t, ?_⟩
      change Ψ (clZ cl _) = _
      rw [clZ_comm Φ Ψ hcl, LinearEquiv.apply_symm_apply]
  have hf := image_fixed β Ψ.toEquiv (fun σ => g σ) (fun σ => g' σ) hg
  rw [← hr, ← hf]
  exact (Set.image_injective.2 Ψ.toEquiv.injective).eq_iff.symm

/-- **The rational claim moves along `(Φ, Ψ, β)`.** -/
theorem rational_iff (hcl : ∀ x, Ψ (cl x) = cl' (Φ x)) (hg : ∀ σ a, Ψ (g σ a) = g' (β σ) (Ψ a)) :
    Set.range (clQ (R := R) (S := S) cl) = {v | ∀ σ, (g σ).baseChange S v = v} ↔
      Set.range (clQ (R := R) (S := S) cl') = {v | ∀ σ', (g' σ').baseChange S v = v} := by
  let Ψq := Ψ.baseChange R S p p'
  have hr : Ψq.toEquiv '' Set.range (clQ (R := R) (S := S) cl) = Set.range (clQ (R := R) (S := S) cl') := by
    rw [← Set.range_comp]
    ext b
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (clQ_comm Φ Ψ hcl t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(Φ.toIntLinearEquiv.baseChange ℤ S _ _).symm t, ?_⟩
      change Ψq (clQ cl _) = _
      rw [clQ_comm Φ Ψ hcl, LinearEquiv.apply_symm_apply]
  have hf := image_fixed β Ψq.toEquiv (fun σ => (g σ).baseChange S) (fun σ => (g' σ).baseChange S)
    (gal_comm_bc Ψ β hg)
  rw [← hr, ← hf]
  exact (Set.image_injective.2 Ψq.toEquiv.injective).eq_iff.symm

end TateClaimTransportPi

#print axioms TateClaimTransportPi.integral_iff
#print axioms TateClaimTransportPi.rational_iff
