import OAI.NumberTheory.ShaAV.Finiteness
import Readings.ShaAVC

/-!
# O176 ShaAV, reader C: its Galois action on points is a RIGHT action (run 2026-12-23T0627Z)

Reader C (Haiku, `runs/2026-12-23T0427Z/O/shaav/C/reading.lean`) defines the action of `σ ∈ Gal(k̄/k)` on `A(R)` as
`actPt σ p = Spec(σ⁻¹) ≫ p` and calls it "a left action". The brief (`runs/2026-12-23T0427Z/O/shaav/BRIEF.md`) and
readers A and B use the textbook action `σ • p = Spec(σ) ≫ p` (= OpenAI's `SAV.AbVar.act`). This module proves, at the
pin, on the O-shaav build:

* `P_actPt`: reader C's `actPt σ` IS OpenAI's `act σ⁻¹` (by `rfl`, after `toSAV`);
* `actPt_mul`: `actPt (σ * τ) = actPt τ ∘ actPt σ`, a right action, not the left action reader C states;
* `cocycle_commute`: every one of reader C's cocycles `f` (`f(στ) = f(σ) · actPt σ (f τ)`) takes values on which
  `actPt ρ` and `actPt σ` commute, for all `ρ, σ`: a constraint textbook cocycles do not satisfy (a textbook
  coboundary `σ ↦ σP − P` satisfies it only for points `P` whose orbit is acted on commutatively).

So reader C's `H¹` and `Ш` are not the textbook ones (a Translation error of reader C, not a property of OpenAI's
statement), and reader C's claim is not closed from `SAV.main` (no attempt is recorded as a closure).
-/

namespace ShaAVReaderC
open ReaderShaAVC CategoryTheory
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
noncomputable section

variable {k : Type} [Field k]

/-- Reader C's abelian variety as OpenAI's. -/
def toSAV (V : AbelianVariety k) : SAV.AbVar k := @SAV.AbVar.mk k _ V.A V.proper V.geomIntegral V.grp

variable (V : AbelianVariety k)

/-- Reader C's points as OpenAI's (the identity). -/
abbrev P {R : Type} [CommRing R] [Algebra k R] (x : Pt V R) : (toSAV V).Point R := Additive.ofMul x

lemma P_injective {R : Type} [CommRing R] [Algebra k R] : Function.Injective (P V (R := R)) :=
  Additive.ofMul.injective

/-- Reader C's `actPt σ` is OpenAI's `act σ⁻¹`. -/
lemma P_actPt (σ : SAV.GK k) (x : Pt V (AlgebraicClosure k)) :
    P V (actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) x) = (toSAV V).act σ⁻¹ (P V x) := rfl

/-- **Reader C's action is a right action:** `actPt (σ τ) = actPt τ ∘ actPt σ`. -/
theorem actPt_mul (σ τ : SAV.GK k) (x : Pt V (AlgebraicClosure k)) :
    actPt k V ((σ * τ : SAV.GK k) : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) x =
      actPt k V (τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
        (actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) x) := by
  apply P_injective V
  rw [P_actPt, P_actPt, P_actPt, mul_inv_rev, SAV.AbVar.act_mul]

/-- **Every cocycle of reader C takes values on which `actPt ρ` and `actPt σ` commute.** -/
theorem cocycle_commute (f : Cocycle k V) (ρ σ τ : SAV.GK k) :
    actPt k V (ρ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
        (actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (f.1 τ)) =
      actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
        (actPt k V (ρ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (f.1 τ)) := by
  -- reader C's cocycle law, read in OpenAI's additive points
  have hc : ∀ a b : SAV.GK k, P V (f.1 (a * b)) = P V (f.1 a) + (toSAV V).act a⁻¹ (P V (f.1 b)) :=
    fun a b => (congrArg (P V) (f.2.2 a b)).trans rfl
  apply P_injective V
  rw [P_actPt, P_actPt, P_actPt, P_actPt]
  have e1 := hc ρ (σ * τ)
  rw [hc σ τ, map_add] at e1
  have e2 := hc (ρ * σ) τ
  rw [hc ρ σ, mul_inv_rev, SAV.AbVar.act_mul, mul_assoc] at e2
  rw [e1, add_assoc] at e2
  have e3 := add_left_cancel (add_left_cancel e2)
  exact e3

end
end ShaAVReaderC

#print axioms ShaAVReaderC.actPt_mul
#print axioms ShaAVReaderC.cocycle_commute
