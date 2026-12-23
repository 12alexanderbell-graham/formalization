import OAI.NumberTheory.ShaAV.Finiteness
import Closure.ShaAVCpReading

/-!
# O176 ShaAV, C' (reader C with the textbook Galois action) closed from OpenAI's `SAV.main` (run 2026-12-23T0627Z)

Reader C's blind reading (`runs/2026-12-23T0427Z/O/shaav/C/reading.lean`) acts on points by `Spec(σ⁻¹) ≫ p`, a right
action (`Closure.ShaAVReaderC.actPt_mul`); the referee (`runs/2026-12-23T0627Z/O/shaav/referee/REFEREE.md`) ruled it a
Translation defect of reader C. C' (`runs/2026-12-23T0627Z/O/shaav/Cprime/reading.lean`) is reader C's file with that
one change (`Spec(σ) ≫ p`). This module closes C' from `SAV.main`, for every pair of embedding families `ef`, `ei`:
reader C's pairwise local condition ("for every σ, τ with `emb ∘ σ = τ ∘ emb`") is used at `σ = res τ` of
`liftC emb` (OpenAI's `Lift.res_spec`), and OpenAI's `local_eq_zero_iff` moves the condition to OpenAI's lift.
-/

namespace ShaAVMainCp
open ReaderShaAVCp CategoryTheory CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
noncomputable section

variable {k : Type} [Field k]

/-- C''s abelian variety as OpenAI's. -/
def toSAV (V : AbelianVariety k) : SAV.AbVar k := @SAV.AbVar.mk k _ V.A V.proper V.geomIntegral V.grp

variable (V : AbelianVariety k)

abbrev P {R : Type} [CommRing R] [Algebra k R] (x : Pt V R) : (toSAV V).Point R := Additive.ofMul x
abbrev U {R : Type} [CommRing R] [Algebra k R] (x : (toSAV V).Point R) : Pt V R := Additive.toMul x

lemma P_injective {R : Type} [CommRing R] [Algebra k R] : Function.Injective (P V (R := R)) :=
  Additive.ofMul.injective

lemma P_actPt (σ : SAV.GK k) (x : Pt V (AlgebraicClosure k)) :
    P V (actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) x) = (toSAV V).act σ (P V x) := rfl

lemma P_actPtK (F : Type) [Field F] [Algebra k F] (τ : SAV.GK F) (x : Pt V (AlgebraicClosure F)) :
    P V (actPt k V ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from τ).restrictScalars k) x) =
      (toSAV V).act τ (P V x) := rfl

/-- C''s cocycle as an element of OpenAI's `Z`. -/
def zOf (f : Cocycle k V) : (toSAV V).Z k :=
  ⟨fun σ => P V (f.1 σ), fun s => @Continuous.isOpen_preimage _ _ _ ⊥ _ f.2.1 s (@isOpen_discrete _ ⊥ (discreteTopology_bot _) s),
    fun σ τ => (congrArg (P V) (f.2.2 σ τ)).trans rfl⟩

/-- An embedding `emb : k̄ → F̄` as OpenAI's `SAV.Lift k k F`. -/
def liftC {F : Type} [Field F] [Algebra k F] (emb : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) :
    SAV.Lift k k F where
  base := Algebra.ofId k F
  top := emb
  comm x := by
    rw [emb.commutes x]
    exact IsScalarTower.algebraMap_apply k F (AlgebraicClosure F) x

lemma loc_of {F : Type} [Field F] [Algebra k F] (emb : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (f : Cocycle k V) (h : LocTriv k V F emb f) :
    ∃ Q, ((toSAV V).d F) Q = ((toSAV V).resZ (liftC emb)) (zOf V f) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨P V a, Subtype.ext (funext fun τ => ?_)⟩
  rw [SAV.AbVar.d_apply, SAV.AbVar.resZ_apply]
  have e := congrArg (P V) (ha ((liftC emb).res τ) τ (fun x => (liftC emb).res_spec τ x))
  have e2 : P V (a⁻¹ * actPt k V ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from τ).restrictScalars k) a) =
      - P V a + (toSAV V).act τ (P V a) := rfl
  have e3 : P V (ptMap k V emb (f.1 ((liftC emb).res τ))) =
      (toSAV V).map (liftC emb).top (P V (f.1 ((liftC emb).res τ))) := rfl
  rw [e2, e3] at e
  show (toSAV V).act τ (P V a) - P V a = (toSAV V).map (liftC emb).top (P V (f.1 ((liftC emb).res τ)))
  rw [e]; abel

lemma alg {G : Type*} [AddCommGroup G] (Q aQ zx zy : G) (h : aQ - Q = zy - zx) : zy = -Q + zx + aQ := by
  rw [show zy = (zy - zx) + zx by abel, ← h]; abel

section main
variable [NumberField k]
  (ef : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
    AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k))
  (ei : ∀ w : NumberField.InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure w.Completion)

/-- The locally trivial cocycles of C'. -/
abbrev Good (f : Cocycle k V) : Prop :=
  (∀ v, LocTriv k V (v.adicCompletion k) (ef v) f) ∧ (∀ w, LocTriv k V w.Completion (ei w) f)

lemma mem_sha (f : Cocycle k V) (hf : Good V ef ei f) :
    (toSAV V).mkClass k (zOf V f) ∈ (toSAV V).Sha k := by
  rw [SAV.AbVar.mem_Sha_iff]
  intro v
  cases v with
  | infinite w =>
    exact ((toSAV V).local_eq_zero_iff (zOf V f) (SAV.Place.infinite w)
      (liftC (F := (SAV.Place.infinite w).Completion) (ei w)) (fun _ => rfl)).2 (loc_of V (ei w) f (hf.2 w))
  | finite w =>
    exact ((toSAV V).local_eq_zero_iff (zOf V f) (SAV.Place.finite w)
      (liftC (F := (SAV.Place.finite w).Completion) (ef w)) (fun _ => rfl)).2 (loc_of V (ef w) f (hf.1 w))

/-- C''s `Sha` into OpenAI's internal `A.Sha k`. -/
def toMain (x : Sha k V ef ei) : (toSAV V).Sha k :=
  ⟨(toSAV V).mkClass k (zOf V (Classical.choose x.2)), mem_sha V ef ei _ (Classical.choose_spec x.2).1⟩

lemma toMain_injective : Function.Injective (toMain V ef ei) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [toMain] at h
  have h0 : (toSAV V).mkClass k (zOf V (Classical.choose y.2) - zOf V (Classical.choose x.2)) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨Q, hQ⟩ := ((toSAV V).mkClass_eq_zero _).1 h0
  apply Subtype.ext
  rw [← (Classical.choose_spec x.2).2, ← (Classical.choose_spec y.2).2]
  apply Quot.sound
  refine ⟨U V Q, fun σ => P_injective V ?_⟩
  have e := congrArg (fun z : (toSAV V).Z k => (z : SAV.GK k → (toSAV V).Point (AlgebraicClosure k)) σ) hQ
  have e2 : P V ((U V Q)⁻¹ * (Classical.choose x.2).1 σ *
      actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (U V Q)) =
      - Q + P V ((Classical.choose x.2).1 σ) + (toSAV V).act σ Q := rfl
  rw [e2]
  exact alg Q ((toSAV V).act σ Q) (P V ((Classical.choose x.2).1 σ)) (P V ((Classical.choose y.2).1 σ)) e

end main

/-- **C''s claim, closed from OpenAI's library theorem `SAV.main`, no bridge.** -/
theorem readerCp_of_main : ∀ (k : Type) [Field k] [NumberField k] (V : AbelianVariety k)
    (ef : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
      AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k))
    (ei : ∀ w : NumberField.InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure w.Completion),
    (Sha k V ef ei).Finite := fun k _ _ V ef ei => by
  have := SAV.main k (toSAV V)
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (toMain_injective V ef ei))

end

/-- The same, with exactly the type of C''s claim. -/
theorem readerCp_claim : type_of% @ReaderShaAVCp.reading_shaav_finite := readerCp_of_main

end ShaAVMainCp

#print axioms ShaAVMainCp.readerCp_of_main
#print axioms ShaAVMainCp.readerCp_claim
