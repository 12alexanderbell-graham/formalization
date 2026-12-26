import Readings.TateB
import Closure.TateClaimTransportPi

/-!
# Reader B's two Tate claims move along `(Φ, Ψ, β)` (runs 2026-12-26T0627Z, integral; 2026-12-26T0827Z, rational)

Over variable surfaces and fields. The kernel kills of runs 2026-12-26T0427Z and 0627Z
(`runs/2026-12-26T0627Z/O/tate/universe/bisect/`) came from applications that identify reader B's `clZ` with a
general one at TWO different reader-B objects in one term. Here no term does that:

1. `tmul`, `tmulQ'` (general, at the shape of reader B's `Tl`: a submodule of a product over a variable family) are
   instantiated at ONE reader-B object per theorem (`clZ_tmul`, `clQ_tmul'`); their statements are then reader B's
   syntactically (`runs/2026-12-26T0627Z/O/tate/universe/bisect/B.lean`, `W.lean` s1);
2. every statement about two objects (`clZ_comm`, `clQ_comm`, `integral_transport`, `rational_transport`) is proved
   by rewriting with those one-object theorems, `Ψ`'s linearity and the hypotheses, all in reader B's own spelling.

Rational half (run 2026-12-26T0827Z, `runs/2026-12-26T0827Z/O/tate/universe/bisect/`): the `add` cases of an
induction on `ℚ_ℓ ⊗ Pic` or `ℚ_ℓ ⊗[ℤ_ℓ] Tl` time out in the elaborator at reader B's objects (run 0627Z). `clQ_comm`
avoids them by `TensorProduct.AlgebraTensorModule.ext` (an equality of `ℚ_ℓ`-linear maps checked on pure tensors,
with `clQ (a ⊗ x) = a ⊗ cl x`, no scalar rewrite: `map_smul` there timed out, `A_out.txt`); `gal_comm_bc` instantiates
`bc_comm`, proved over variables (the same `ext` at reader B's `Tl` timed out, `C_out.txt`).
-/

universe u uR uS uP uE

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace UnivTateBTransport

/-- General, one object: `clZ cl (a ⊗ₜ x) = a • cl x` at the shape of reader B's `Tl`. -/
theorem tmul {R : Type uR} [CommRing R] {P : Type uP} [AddCommGroup P]
    {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}
    (cl : P →+ p) (a : R) (x : P) : TateClaimTransportPi.clZ cl (a ⊗ₜ x) = a • cl x := by
  simp [TateClaimTransportPi.clZ]

/-- Reader B's `clZ` on a pure tensor (one object; from `tmul`). -/
theorem clZ_tmul {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (a : ℤ_[ℓ]) (x : ReaderTateB.Pic X) :
    ReaderTateB.clZ f K ℓ hℓ (a ⊗ₜ x) = a • ReaderTateB.cl f K ℓ hℓ x :=
  tmul (ReaderTateB.cl f K ℓ hℓ) a x

/-- `Ψ ∘ clZ₀ = clZ ∘ (Φ ⊗ ℤ_ℓ)`, in reader B's terms. -/
theorem clZ_comm {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (t : ℤ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X₀) :
    Ψ (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀ t) =
      ReaderTateB.clZ f K ℓ hℓ (Φ.toIntLinearEquiv.baseChange ℤ ℤ_[ℓ] _ _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x =>
    rw [LinearEquiv.baseChange_tmul, clZ_tmul, clZ_tmul, map_smul, hcl]
    rfl
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, map_add]

/-- **Reader B's integral claim moves along `(Φ, Ψ, β)`** (over variable surfaces and fields). -/
theorem integral_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀) = {a | ∀ τ : K₀ ≃ₐ[k₀] K₀, ReaderTateB.gal f₀ K₀ ℓ τ a = a}) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} := by
  have hr : Ψ.toEquiv '' Set.range (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀) = Set.range (ReaderTateB.clZ f K ℓ hℓ) := by
    rw [← Set.range_comp]
    ext b
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (clZ_comm f₀ K₀ f K ℓ hℓ₀ hℓ Φ Ψ hcl t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(Φ.toIntLinearEquiv.baseChange ℤ ℤ_[ℓ] _ _).symm t, ?_⟩
      change Ψ (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀ _) = _
      rw [clZ_comm f₀ K₀ f K ℓ hℓ₀ hℓ Φ Ψ hcl, LinearEquiv.apply_symm_apply]
  have hf := TateClaimTransportPi.image_fixed β Ψ.toEquiv (fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (fun σ => ReaderTateB.gal f K ℓ σ) hg
  rw [← hr, h₀]
  exact hf

/-- General, one object: `clQ cl (a ⊗ₜ x) = a • (1 ⊗ₜ cl x)` at the shape of reader B's `Tl`. -/
theorem tmulQ {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] [Algebra R S] {P : Type uP} [AddCommGroup P]
    {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}
    (cl : P →+ p) (a : S) (x : P) :
    TateClaimTransportPi.clQ (R := R) cl (a ⊗ₜ x) = a • ((1 : S) ⊗ₜ[R] cl x) := by
  simp [TateClaimTransportPi.clQ]

/-- General, one object: `clQ cl (a ⊗ₜ x) = a ⊗ₜ cl x` at the shape of reader B's `Tl`. -/
theorem tmulQ' {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] [Algebra R S] {P : Type uP} [AddCommGroup P]
    {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}
    (cl : P →+ p) (a : S) (x : P) :
    TateClaimTransportPi.clQ (R := R) cl (a ⊗ₜ x) = a ⊗ₜ[R] cl x := by
  rw [tmulQ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

set_option maxHeartbeats 800000 in
/-- Reader B's `clQ` on a pure tensor, second form (one object; from `tmulQ'`). -/
theorem clQ_tmul' {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (a : ℚ_[ℓ]) (x : ReaderTateB.Pic X) :
    ReaderTateB.clQ f K ℓ hℓ (a ⊗ₜ x) = a ⊗ₜ[ℤ_[ℓ]] ReaderTateB.cl f K ℓ hℓ x :=
  tmulQ' (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ) a x

set_option maxHeartbeats 1600000 in
/-- `(Ψ ⊗ ℚ_ℓ) ∘ clQ₀ = clQ ∘ (Φ ⊗ ℚ_ℓ)`, in reader B's terms. -/
theorem clQ_comm {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (t : ℚ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X₀) :
    Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀ t) =
      ReaderTateB.clQ f K ℓ hℓ (Φ.toIntLinearEquiv.baseChange ℤ ℚ_[ℓ] _ _ t) := by
  have key : (Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).toLinearMap ∘ₗ ReaderTateB.clQ f₀ K₀ ℓ hℓ₀ =
      ReaderTateB.clQ f K ℓ hℓ ∘ₗ (Φ.toIntLinearEquiv.baseChange ℤ ℚ_[ℓ] _ _).toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.baseChange_tmul, clQ_tmul', clQ_tmul', LinearEquiv.baseChange_tmul, hcl]
    rfl
  exact LinearMap.congr_fun key t

/-- General: a linear equivalence intertwining two endomorphisms intertwines their base changes (over variables;
`gal_comm_bc` instantiates it, where an `ext` proof at reader B's objects timed out, `bisect/C_out.txt`). -/
theorem bc_comm {R : Type uR} [CommSemiring R] {A : Type uS} [CommSemiring A] [Algebra R A]
    {M : Type uP} [AddCommMonoid M] [Module R M] {N : Type uE} [AddCommMonoid N] [Module R N]
    (Ψ : M ≃ₗ[R] N) (g : M →ₗ[R] M) (g' : N →ₗ[R] N) (hg : ∀ a, Ψ (g a) = g' (Ψ a)) (v : A ⊗[R] M) :
    Ψ.baseChange R A M N (g.baseChange A v) = g'.baseChange A (Ψ.baseChange R A M N v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
      LinearMap.baseChange_tmul, hg]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- `Ψ ⊗ ℚ_ℓ` intertwines the base-changed Galois actions, in reader B's terms (an instance of `bc_comm`). -/
theorem gal_comm_bc {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime]
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (τ : K₀ ≃ₐ[k₀] K₀) (v : ℚ_[ℓ] ⊗[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) :
    Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ ((ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v) =
      (ReaderTateB.gal f K ℓ (β τ)).baseChange ℚ_[ℓ] (Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ v) :=
  bc_comm Ψ (ReaderTateB.gal f₀ K₀ ℓ τ) (ReaderTateB.gal f K ℓ (β τ)) (hg τ) v

/-- **Reader B's rational claim moves along `(Φ, Ψ, β)`** (over variable surfaces and fields). -/
theorem rational_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀) =
      {v | ∀ τ : K₀ ≃ₐ[k₀] K₀, (ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} := by
  let Ψq := Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  have hr : Ψq.toEquiv '' Set.range (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀) = Set.range (ReaderTateB.clQ f K ℓ hℓ) := by
    rw [← Set.range_comp]
    ext b
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (clQ_comm f₀ K₀ f K ℓ hℓ₀ hℓ Φ Ψ hcl t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(Φ.toIntLinearEquiv.baseChange ℤ ℚ_[ℓ] _ _).symm t, ?_⟩
      change Ψq (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀ _) = _
      rw [clQ_comm f₀ K₀ f K ℓ hℓ₀ hℓ Φ Ψ hcl, LinearEquiv.apply_symm_apply]
  have hf := TateClaimTransportPi.image_fixed β Ψq.toEquiv
    (fun τ => (ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ]) (fun σ => (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ])
    (gal_comm_bc f₀ K₀ f K ℓ Ψ β hg)
  rw [← hr, h₀]
  exact hf

end UnivTateBTransport

#print axioms UnivTateBTransport.clZ_comm
#print axioms UnivTateBTransport.integral_transport
#print axioms UnivTateBTransport.clQ_comm
#print axioms UnivTateBTransport.rational_transport
