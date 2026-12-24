import Closure.FFBSDTateChange
import Closure.FFBSDEquiv

/-!
# OpenAI's local Tate module `V_ℓ (A ×_K bar K Kv)(bar K Kv)` IS `V_ℓ A(AlgebraicClosure Kv)`, Galois-equivariantly

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route piece (b), second half (`../ROUTE.md` step 1). OpenAI's local
factor lives on `Tate.V (FFBSDKappa.G A Kv).ratPt ℓ`: the rational points of the base change of `A` to `bar K Kv`
(the algebraic closure of `K` inside `AlgebraicClosure Kv`), with `σ` acting by `FFBSDEquiv.conj σ`. For every field
`K`, every `K`-field `Kv`, every abelian variety `A` and `ℓ` invertible in `K`:

* `onV`: `Tate.V` of OpenAI's `FFPoly.onPoints` (rational points of the base change `≃` `A`'s `bar K Kv`-points);
* **`closureEquiv : Tate.V (FFBSDKappa.G A Kv).ratPt ℓ ≃ₗ[ℚ_ℓ] Tate.V (A.pt (sL (AlgebraicClosure Kv))) ℓ`** (`onV`,
  then `FFBSDTateChange.changeEquiv` along `bar K Kv ⊂ AlgebraicClosure Kv`);
* **`closureEquiv_conj`**: for every `σ : Gal Kv`, `closureEquiv` carries `Tate.map (conj σ)` to the INVERSE of
  `Tate.map (A.map σ)` on `V_ℓ A(AlgebraicClosure Kv)`: `map (A.map σ) (closureEquiv (map (conj σ) w)) = closureEquiv w`.
-/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD Module

noncomputable section

namespace FFBSDTateClosure

open FFBSDPtEquiv FFBSDTateChange

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- `bar K Kv ⊂ AlgebraicClosure Kv` over `K`. -/
abbrev j : LocalPoly.bar K Kv →ₐ[K] AlgebraicClosure Kv := (algebraicClosure K (AlgebraicClosure Kv)).val

/-- `Tate.V` of OpenAI's identification of the base change's rational points with `A(bar K Kv)`. -/
def onV : Tate.V (FFBSDKappa.G A Kv).ratPt ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (A.pt (sL (K := K) (LocalPoly.bar K Kv))) ℓ :=
  LinearEquiv.ofBijective (Tate.map ℓ (FFPoly.onPoints (A.cart (FFBSDEquiv.u K Kv))).toAddMonoidHom)
    (Tate.map_bijective ℓ (FFPoly.onPoints (A.cart (FFBSDEquiv.u K Kv))).bijective)

theorem onV_apply (w : Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) :
    onV A ℓ w = Tate.map ℓ (FFPoly.onPoints (A.cart (FFBSDEquiv.u K Kv))).toAddMonoidHom w := rfl

variable {ℓ}

/-- **OpenAI's local `V_ℓ` is `V_ℓ A(AlgebraicClosure Kv)`.** -/
def closureEquiv (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Tate.V (FFBSDKappa.G A Kv).ratPt ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (A.pt (sL (K := K) (AlgebraicClosure Kv))) ℓ :=
  (onV A ℓ).trans (changeEquiv A ℓ a hℓ (j (K := K) (Kv := Kv)))

theorem closureEquiv_apply (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) (w : Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) :
    closureEquiv A a hℓ w = Tate.map ℓ (gm A (j (K := K) (Kv := Kv))) (onV A ℓ w) := rfl

/-- `σ` restricted to `bar K Kv` is OpenAI's `onBar σ`. -/
theorem j_onBar (σ : LocalPoly.Gal Kv) (y : LocalPoly.bar K Kv) :
    (σ.restrictScalars K) (j y) = j (LocalPoly.onBar K σ y) := rfl

/-- `A.map (onBar σ)` with OpenAI's proof term is `gm` of `onBar σ`. -/
theorem map_onBar (σ : LocalPoly.Gal Kv) (x : A.pt (sL (K := K) (LocalPoly.bar K Kv))) :
    A.map (LocalPoly.onBar K σ).toRingEquiv.toRingHom (FFBSDEquiv.bar_stable σ) x =
      gm A (LocalPoly.onBar K σ).toAlgHom x := rfl

/-- **`conj σ` is the inverse of the point action of `σ` across `closureEquiv`.** -/
theorem closureEquiv_conj (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) (σ : LocalPoly.Gal Kv)
    (w : Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) :
    Tate.map ℓ (gm A (σ.restrictScalars K).toAlgHom) (closureEquiv A a hℓ (Tate.map ℓ (FFBSDEquiv.conj A σ) w)) =
      closureEquiv A a hℓ w := by
  rw [closureEquiv_apply, closureEquiv_apply,
    tate_intertwine A ℓ (j (K := K) (Kv := Kv)) (LocalPoly.onBar K σ) (σ.restrictScalars K) (j_onBar σ)]
  congr 1
  rw [onV_apply, onV_apply]
  have e : ((gm A (LocalPoly.onBar K σ).toAlgHom).comp
      (FFPoly.onPoints (A.cart (FFBSDEquiv.u K Kv))).toAddMonoidHom).comp (FFBSDEquiv.conj A σ) =
        (FFPoly.onPoints (A.cart (FFBSDEquiv.u K Kv))).toAddMonoidHom :=
    AddMonoidHom.ext fun y => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_onBar]
      exact (FFBSDEquiv.cart_conj A σ y).symm
  have h2 := congrArg (fun f => Tate.map ℓ f w) e
  simp only [Tate.map_comp, LinearMap.comp_apply] at h2
  exact h2

end FFBSDTateClosure
