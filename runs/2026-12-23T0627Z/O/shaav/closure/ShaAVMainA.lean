import OAI.NumberTheory.ShaAV.Finiteness
import Readings.ShaAVA

/-!
# O176 ShaAV, reader A closed from OpenAI's internal theorem `SAV.main` at universe 0 (run 2026-12-23T0627Z)

Reader A (Opus, `runs/2026-12-23T0427Z/O/shaav/A/reading.lean`) wrote Ш(A/k) with the textbook local condition as a
`Set` of classes of `H¹(k, A)` (a `Quotient` of locally constant cocycles, multiplicative notation) whose restriction
along EVERY given family of embeddings `jinf v : k̄ → k̄_v`, `jfin v : k̄ → k̄_v` is the neutral class, at every infinite
place (`InfinitePlace.Completion`) and every finite place (`adicCompletion`); the claim is universe-polymorphic
(`k : Type u`).

OpenAI's `SAV.main : SAV.Theorem1_2` is for `k : Type` only. This module closes reader A's claim at `u = 0`
(`readerA_claim0 : type_of% @ReaderShaAVA.reading_shaav_finite.{0}`) with no bridge: each of reader A's embeddings
is used as a `SAV.Lift` through OpenAI's `SAV.AbVar.local_eq_zero_iff` (the local condition is the same along any
lift with the same base map). The claim for `k : Type u` with `u > 0` is NOT closed here: it needs a transport of
number fields and abelian varieties across universes (named in the run record, not a bridge Prop of this module).

`rfl` probes at the concrete objects (run 2026-12-23T0627Z, `Probe4`): `SAV.AbVar.Point (toSAV A) R` is
`Additive (Points A R)`; multiplication, `Points.map`, `act` are OpenAI's `+`, `map`, `act` by `rfl`.
-/

namespace ShaAVMainA
open ReaderShaAVA CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section

variable {k : Type} [Field k]

/-- Reader A's abelian variety as OpenAI's. -/
def toSAV (A : AbelianVariety k) : SAV.AbVar k := @SAV.AbVar.mk k _ A.X A.proper A.geomIntegral A.grp

variable (A : AbelianVariety k)

/-- Reader A's points as OpenAI's points (the identity, `Additive.ofMul`). -/
abbrev P {R : Type} [CommRing R] [Algebra k R] (x : Points A R) : (toSAV A).Point R := Additive.ofMul x

/-- OpenAI's points as reader A's points (the identity, `Additive.toMul`). -/
abbrev U {R : Type} [CommRing R] [Algebra k R] (x : (toSAV A).Point R) : Points A R := Additive.toMul x

lemma P_injective {R : Type} [CommRing R] [Algebra k R] : Function.Injective (P A (R := R)) :=
  Additive.ofMul.injective

/-- Reader A's cocycle as an element of OpenAI's `Z`. -/
def zOf (c : Cocycle k A) : (toSAV A).Z k :=
  ⟨fun σ => P A (c.toFun σ), c.cont, fun σ τ => (congrArg (P A) (c.cocycle σ τ)).trans rfl⟩

/-- Reader A's embedding `j : k̄ → F̄` as OpenAI's `SAV.Lift k k F` over the structure map `k → F`. -/
def liftA {F : Type} [Field F] [Algebra k F] (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) :
    SAV.Lift k k F where
  base := Algebra.ofId k F
  top := j
  comm x := by
    rw [j.commutes x]
    exact IsScalarTower.algebraMap_apply k F (AlgebraicClosure F) x

lemma liftA_res {F : Type} [Field F] [Algebra k F] (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (τ : SAV.GK F) : (liftA j).res τ = galRes j τ := by
  apply AlgEquiv.ext
  intro x
  have h : j ((liftA j).res τ x) = j (toAut (galRes j τ) x) :=
    ((liftA j).res_spec τ x).trans (galRes_spec j τ x).symm
  exact RingHom.injective j.toRingHom h

lemma alg {G : Type*} [AddCommGroup G] (Q aQ zx zy : G) (h : aQ - Q = zy - zx) : zy = -Q + zx + aQ := by
  rw [show zy = (zy - zx) + zx by abel, ← h]; abel

/-- Reader A's "restriction along `j` is the neutral class" is OpenAI's coboundary condition along `liftA j`. -/
lemma loc_of {F : Type} [Field F] [Algebra k F] (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (c : Cocycle k A) (h : H1.res j (Quotient.mk _ c) = H1.zero F A) :
    ∃ Q, ((toSAV A).d F) Q = ((toSAV A).resZ (liftA j)) (zOf A c) := by
  have h' : Cohomologous (Cocycle.res j c) (Cocycle.one F A) := Quotient.exact h
  obtain ⟨b, hb⟩ := h'
  refine ⟨- P A b, Subtype.ext (funext fun τ => ?_)⟩
  rw [SAV.AbVar.d_apply, SAV.AbVar.resZ_apply, liftA_res]
  have e : P A ((Cocycle.one F A).toFun τ) = P A (b⁻¹ * (Cocycle.res j c).toFun τ * act A τ b) :=
    congrArg (P A) (hb τ)
  have e1 : P A ((Cocycle.one F A).toFun τ) = 0 := rfl
  have e2 : P A (b⁻¹ * (Cocycle.res j c).toFun τ * act A τ b) =
      - P A b + (toSAV A).map (liftA j).top (P A (c.toFun (galRes j τ))) + (toSAV A).act τ (P A b) := rfl
  rw [e1, e2] at e
  show (toSAV A).act τ (- P A b) - - P A b = (toSAV A).map (liftA j).top (P A (c.toFun (galRes j τ)))
  rw [map_neg]
  rw [show (toSAV A).map (liftA j).top (P A (c.toFun (galRes j τ))) =
    (- P A b + (toSAV A).map (liftA j).top (P A (c.toFun (galRes j τ))) + (toSAV A).act τ (P A b)) +
      P A b - (toSAV A).act τ (P A b) by abel, ← e]
  abel

section main
variable [NumberField k]
  (jinf : ∀ v : NumberField.InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure v.Completion)
  (jfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
    AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k))

lemma mem_sha (c : Cocycle k A) (hc : Quotient.mk _ c ∈ Sha A jinf jfin) :
    (toSAV A).mkClass k (zOf A c) ∈ (toSAV A).Sha k := by
  rw [SAV.AbVar.mem_Sha_iff]
  intro v
  cases v with
  | infinite w =>
    exact ((toSAV A).local_eq_zero_iff (zOf A c) (SAV.Place.infinite w)
      (liftA (F := (SAV.Place.infinite w).Completion) (jinf w)) (fun _ => rfl)).2 (loc_of A (jinf w) c (hc.1 w))
  | finite w =>
    exact ((toSAV A).local_eq_zero_iff (zOf A c) (SAV.Place.finite w)
      (liftA (F := (SAV.Place.finite w).Completion) (jfin w)) (fun _ => rfl)).2 (loc_of A (jfin w) c (hc.2 w))

/-- Reader A's `Sha A jinf jfin` into OpenAI's internal `A.Sha k`. -/
def toMain (x : Sha A jinf jfin) : (toSAV A).Sha k :=
  ⟨(toSAV A).mkClass k (zOf A (Quotient.out x.1)),
    mem_sha A jinf jfin _
      (@Eq.subst (H1 k A) (fun y => y ∈ Sha A jinf jfin) _ _ (Quotient.out_eq x.1).symm x.2)⟩

lemma toMain_injective : Function.Injective (toMain A jinf jfin) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [toMain] at h
  have h0 : (toSAV A).mkClass k (zOf A (Quotient.out y.1) - zOf A (Quotient.out x.1)) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨Q, hQ⟩ := ((toSAV A).mkClass_eq_zero _).1 h0
  apply Subtype.ext
  rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
  apply Quotient.sound
  refine ⟨U A Q, fun σ => P_injective A ?_⟩
  have e := congrArg (fun z : (toSAV A).Z k => (z : SAV.GK k → (toSAV A).Point (AlgebraicClosure k)) σ) hQ
  have e2 : P A ((U A Q)⁻¹ * (Quotient.out x.1).toFun σ * act A σ (U A Q)) =
      - Q + P A ((Quotient.out x.1).toFun σ) + (toSAV A).act σ Q := rfl
  rw [e2]
  exact alg Q ((toSAV A).act σ Q) (P A ((Quotient.out x.1).toFun σ)) (P A ((Quotient.out y.1).toFun σ)) e

end main

/-- **Reader A's claim at universe 0, closed from OpenAI's library theorem `SAV.main`, no bridge.** -/
theorem readerA_of_main0 (k : Type) [Field k] [NumberField k] (A : AbelianVariety k)
    (jinf : ∀ v : NumberField.InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure v.Completion)
    (jfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
      AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k)) :
    (Sha A jinf jfin).Finite := by
  have := SAV.main k (toSAV A)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (toMain_injective A jinf jfin))

end

/-- The same, with exactly the type of reader A's claim at universe 0. -/
theorem readerA_claim0 : type_of% @ReaderShaAVA.reading_shaav_finite.{0} := readerA_of_main0

end ShaAVMainA

#print axioms ShaAVMainA.readerA_of_main0
#print axioms ShaAVMainA.readerA_claim0
