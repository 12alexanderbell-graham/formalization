import Mathlib

/-!
# Transport of reader B's two Tate claims along isomorphisms of their algebraic data (run 2026-12-26T0027Z)

General tool, Mathlib only, any universes. Reader B's claims (`ReaderTateB.reading_tate_integral`, `…_rational`) say:
for the cycle class `cl : Pic X →+ T` (`T = Tl (Xbar f K) ℓ`) and the Galois action `gal σ : T →ₗ[ℤ_ℓ] T`,

* integral: `range (liftBaseChange ℤ_ℓ cl) = {a | ∀ σ, gal σ a = a}`;
* rational: `range (liftBaseChange ℚ_ℓ ((mk ℤ_ℓ ℚ_ℓ T 1) ∘ cl)) = {v | ∀ σ, (gal σ).baseChange ℚ_ℓ v = v}`.

Both are statements about the data `(P, T, cl, G, gal)` only. So once `(P, T, cl, G, gal)` of one surface is
identified with that of another (an additive equivalence `Φ` of the `Pic` groups, an `R`-linear equivalence `Ψ` of
the `T`'s, a bijection `β` of the Galois groups, with `Ψ ∘ cl = cl' ∘ Φ` and `Ψ ∘ gal σ = gal' (β σ) ∘ Ψ`), each
claim for one is equivalent to the claim for the other: **`integral_iff`**, **`rational_iff`** (stated for any
commutative ring `R` in place of `ℤ_ℓ` and any `R`-algebra `S` in place of `ℚ_ℓ`). This is the last step of the
universe route (piece (u5)): the claims at universe 0 (from OpenAI's theorems) move to every universe, and along
isomorphisms of schemes at one universe, once `Φ`, `Ψ`, `β` are built.
-/

open TensorProduct

namespace TateClaimTransport

universe uR uS uP uP' uT uT' uG uG'

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] [Algebra R S]
  {P : Type uP} [AddCommGroup P] {P' : Type uP'} [AddCommGroup P']
  {T : Type uT} [AddCommGroup T] [Module R T] {T' : Type uT'} [AddCommGroup T'] [Module R T']
  {G : Type uG} {G' : Type uG'}

/-- Reader B's `clZ` shape: `R ⊗[ℤ] P →ₗ[R] T`. -/
noncomputable abbrev clZ (cl : P →+ T) : R ⊗[ℤ] P →ₗ[R] T :=
  LinearMap.liftBaseChange R cl.toIntLinearMap

/-- Reader B's `clQ` shape: `S ⊗[ℤ] P →ₗ[S] S ⊗[R] T`. -/
noncomputable abbrev clQ (cl : P →+ T) : S ⊗[ℤ] P →ₗ[S] S ⊗[R] T :=
  LinearMap.liftBaseChange S ((TensorProduct.mk R S T 1).toAddMonoidHom.comp cl).toIntLinearMap

variable (Φ : P ≃+ P') (Ψ : T ≃ₗ[R] T') (β : G ≃ G') {cl : P →+ T} {cl' : P' →+ T'}
  {g : G → T →ₗ[R] T} {g' : G' → T' →ₗ[R] T'}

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

theorem gal_comm_bc (hg : ∀ σ a, Ψ (g σ a) = g' (β σ) (Ψ a)) (σ : G) (v : S ⊗[R] T) :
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
  let Ψq := Ψ.baseChange R S T T'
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

end TateClaimTransport
