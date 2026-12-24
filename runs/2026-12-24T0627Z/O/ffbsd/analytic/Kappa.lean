import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Galois
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.FrobeniusPolynomial
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.BirchSwinnertonDyer

/-!
# O176 FunctionFieldBSD: OpenAI's untwisted Kummer map is an isomorphism `Hom(V_ℓ A, ℚ_ℓ) ≅ H¹` at every place

Run 2026-12-24T0627Z. The readers' local factor uses `H¹ = Hom(V_ℓ A, ℚ_ℓ)` with the contragredient action; OpenAI's
`IsLocalPoly` uses étale `H¹` of `A` over `bar K Kv` (the algebraic closure of `K` inside `AlgebraicClosure Kv`).
OpenAI's library has two comparisons: `LocalPoly.kummer` (`V_ℓ A ≅ H¹` with a Tate twist, through `Pic` and a
polarization; equivariant for every geometric Frobenius and inertia element) and `FFPoly.Kummer.rational`
(`Dual (V_ℓ A) → H¹`, untwisted, from division coverings), which the library proves bijective only over the algebraic
closure of a FINITE field (`FFPoly.compare`, by point counts).

`kappa_bijective`: for every abelian variety `A` over any field `K`, every `K`-algebra field `Kv` and `ℓ` invertible
in `K`, `Kummer.rational` for the base change of `A` to `bar K Kv` is bijective (injective by `rational_inj`, and
`finrank H¹ = finrank V_ℓ` through `LocalPoly.kummer`, `LocalPoly.changeClosure` and `FFPoly.onPoints`).
`geom_eq`: that base change is OpenAI's `LocalPoly.geom A Kv` by `rfl`, so its `H¹` is `LocalPoly.H A Kv ℓ`.

Open for the local-factor link: the Galois equivariance of `Kummer.rational` (OpenAI states its naturality only for
morphisms of group schemes over the same base, `rational_pull`; the Galois action `LocalPoly.act` is a semilinear
automorphism, `LocalPoly.semi`).
-/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD Module

noncomputable section

namespace FFBSDKappa

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- `A` over `bar K Kv`. -/
abbrev G (Kv : Type) [Field Kv] [Algebra K Kv] : AGp (Sp (LocalPoly.bar K Kv)) :=
  A.baseChange (Sp.map (algebraMap K (LocalPoly.bar K Kv)))

theorem geom_eq : (G A Kv).alg.X = LocalPoly.geom A Kv := rfl

instance : IsAlgClosed (LocalPoly.bar K Kv) := IsAlgClosure.isAlgClosed K

omit [Fact (Nat.Prime ℓ)] in
theorem nonzero (hℓ : (ℓ : K) ≠ 0) : (ℓ : LocalPoly.bar K Kv) ≠ 0 :=
  FFPoly.nonzero hℓ (algebraMap K (LocalPoly.bar K Kv))

/-- OpenAI's untwisted Kummer map for `A` over `bar K Kv`. -/
abbrev kappa (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Dual ℚ_[ℓ] (Tate.V (G A Kv).ratPt ℓ) →ₗ[ℚ_[ℓ]] Et.cohomQ (G A Kv).alg.X ℓ 1 :=
  FFPoly.Kummer.rational (nonzero ℓ hℓ) (a.toGood.of_cart (A.cart _))

theorem root_eq :
    (Sp.pt (algebraMap K (LocalPoly.bar K Kv))).map
        (algebraMap (LocalPoly.bar K Kv) (AlgebraicClosure Kv)) = LocalPoly.rootPt K Kv := by
  rw [Sp.pt_map]; rfl

/-- `V_ℓ A(bar K Kv) ≃ H¹`, through OpenAI's points of the base change, change of closure and `kummer`. -/
theorem finrank_eq (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    finrank ℚ_[ℓ] (Tate.V (G A Kv).ratPt ℓ) = finrank ℚ_[ℓ] (Et.cohomQ (G A Kv).alg.X ℓ 1) := by
  have := AGp.DualTheory.functionBSD
  let c := A.cart (Sp.map (algebraMap K (LocalPoly.bar K Kv)))
  let e1 := LinearEquiv.ofBijective _
    (Tate.map_bijective ℓ (f := (FFPoly.onPoints c).toAddMonoidHom) (FFPoly.onPoints c).bijective)
  let e2 := LinearEquiv.ofBijective _ (LocalPoly.changeClosure (root_eq (K := K) (Kv := Kv)) a.toGood hℓ)
  obtain ⟨e3, -⟩ := LocalPoly.kummer Kv ℓ a hℓ
  exact ((e1.trans e2).trans e3).finrank_eq

/-- **OpenAI's untwisted Kummer map is bijective over `bar K Kv`, for every abelian variety and every field.** -/
theorem kappa_bijective (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Function.Bijective (kappa (Kv := Kv) A ℓ a hℓ) := by
  have := AGp.DualTheory.functionBSD
  have : Module.Finite ℚ_[ℓ] (Tate.V (G A Kv).ratPt ℓ) :=
    LocalPoly.ab_finite _ ℓ (a.of_cart (A.cart (Sp.map (algebraMap K (LocalPoly.bar K Kv)))))
  have : Module.Finite ℚ_[ℓ] (Et.cohomQ (G A Kv).alg.X ℓ 1) := LocalPoly.finiteH Kv ℓ a hℓ
  have inj := FFPoly.Kummer.rational_inj (nonzero (Kv := Kv) ℓ hℓ)
    (a.toGood.of_cart (A.cart (Sp.map (algebraMap K (LocalPoly.bar K Kv)))))
  refine ⟨inj, ?_⟩
  have hd : finrank ℚ_[ℓ] (Dual ℚ_[ℓ] (Tate.V (G A Kv).ratPt ℓ)) =
      finrank ℚ_[ℓ] (Et.cohomQ (G A Kv).alg.X ℓ 1) :=
    (Subspace.dual_finrank_eq).trans (finrank_eq A ℓ a hℓ)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj

end FFBSDKappa
