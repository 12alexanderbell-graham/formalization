import OAI.NumberTheory.ShaAV.Finiteness
import Readings.ShaAVB

/-!
# O176 ShaAV, reader B closed from OpenAI's internal theorem `SAV.main` (run 2026-12-23T0627Z)

Reader B (Sonnet, `runs/2026-12-23T0427Z/O/shaav/B/reading.lean`) wrote Ш(A/k) for an abelian variety over a number
field with the textbook local condition: a class of `H¹(k, A)` with one representative cocycle `c : G_k → A(k̄)`
(locally constant, multiplicative notation, `Quot` of `Cohomologous`) whose restriction
`τ ↦ A(ι)(c(ρ τ))` is a coboundary in `A(k̄_v)` at every infinite place (`InfinitePlace.Completion`) and every finite
place (`adicCompletion`), along the fixed embedding `ι = IsAlgClosed.lift : k̄ → k̄_v`.

OpenAI's `SAV.main : SAV.Theorem1_2` proves finiteness of `A.Sha k`, the kernel of `A.localization k` (textbook local
condition, local points `A(k̄_v)`, every place of `SAV.Place k`, along OpenAI's lift `SAV.Place.lift`, whose `top` is
a `Classical.choose`). The two embeddings differ; OpenAI's own `SAV.AbVar.local_eq_zero_iff` says the local condition
is the same along ANY lift with the same base map, so reader B's embedding is used as a `SAV.Lift` directly.

Pieces (all `rfl` probes run at the concrete objects first, PROMPT working note of run 2026-12-23T0427Z):
`toSAV A := ⟨A.A⟩`; `SAV.AbVar.Point (toSAV A) R` is `Additive (Pts A R)`, and multiplication, inverse, reader B's
`ptMap`, `act` and `actK` are OpenAI's `+`, `-`, `map`, `act` by `rfl`; `(SAV.Place.infinite w).Completion` is
`w.Completion` and `(SAV.Place.finite w).Completion` is `w.adicCompletion k` by `rfl`.
-/

namespace ShaAVMainB
open ReaderShaAVB CategoryTheory
noncomputable section

variable {k : Type} [Field k]

/-- Reader B's abelian variety as OpenAI's. -/
def toSAV (A : AbelianVariety k) : SAV.AbVar k := ⟨A.A⟩

variable (A : AbelianVariety k)

/-- Reader B's points as OpenAI's points (the identity, `Additive.ofMul`). -/
abbrev P {R : Type} [CommRing R] [Algebra k R] (x : Pts A R) : (toSAV A).Point R := Additive.ofMul x

/-- OpenAI's points as reader B's points (the identity, `Additive.toMul`). -/
abbrev U {R : Type} [CommRing R] [Algebra k R] (x : (toSAV A).Point R) : Pts A R := Additive.toMul x

lemma P_injective {R : Type} [CommRing R] [Algebra k R] : Function.Injective (P A (R := R)) :=
  Additive.ofMul.injective

lemma P_mul {R : Type} [CommRing R] [Algebra k R] (a b : Pts A R) : P A (a * b) = P A a + P A b := rfl

lemma P_inv {R : Type} [CommRing R] [Algebra k R] (a : Pts A R) : P A a⁻¹ = - P A a := rfl

lemma P_act (σ : Gk k) (x : Pts A (AlgebraicClosure k)) : P A (act A σ x) = (toSAV A).act σ (P A x) := rfl

lemma P_actK (K : Type) [Field K] [Algebra k K] (τ : Field.absoluteGaloisGroup K)
    (x : Pts A (AlgebraicClosure K)) : P A (actK A K τ x) = (toSAV A).act τ (P A x) := rfl

lemma P_ptMap {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S)
    (x : Pts A R) : P A ((ptMap A ψ).hom x) = (toSAV A).map ψ (P A x) := rfl

/-! ## Cocycles -/

/-- Reader B's cocycle as an element of OpenAI's `Z`. -/
def zOf (c : Cocycle A) : (toSAV A).Z k :=
  ⟨fun σ => P A (c.c σ), c.continuous, fun σ τ => (congrArg (P A) (c.cocycle σ τ)).trans rfl⟩

/-! ## Reader B's embedding as a `SAV.Lift` -/

/-- Reader B's `resGal` is characterized by `embed (ρ τ x) = τ (embed x)`. -/
lemma resGal_spec (K : Type) [Field K] [Algebra k K] (τ : Field.absoluteGaloisGroup K)
    (x : AlgebraicClosure k) :
    embed k K ((show SAV.GK k from resGal k K τ) x) = (show SAV.GK K from τ) (embed k K x) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := (embed k K).toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((embed k K).commutes x).symm)
  exact AlgEquiv.restrictNormal_commutes
    ((show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from τ).restrictScalars k) (AlgebraicClosure k) x

/-- Reader B's embedding `k̄ → K̄` as OpenAI's `SAV.Lift k k K` over the structure map `k → K`. -/
def liftB (K : Type) [Field K] [Algebra k K] : SAV.Lift k k K where
  base := Algebra.ofId k K
  top := embed k K
  comm x := by
    rw [(embed k K).commutes x]
    exact IsScalarTower.algebraMap_apply k K (AlgebraicClosure K) x

lemma liftB_res (K : Type) [Field K] [Algebra k K] (τ : SAV.GK K) :
    (liftB K).res τ = resGal k K τ := by
  apply AlgEquiv.ext
  intro x
  have h : (embed k K) ((liftB K).res τ x) = (embed k K) ((show SAV.GK k from resGal k K τ) x) :=
    ((liftB K).res_spec τ x).trans (resGal_spec K τ x).symm
  exact RingHom.injective (embed k K).toRingHom h

/-- Reader B's local triviality at `K` is OpenAI's coboundary condition along `liftB K`. -/
lemma loc_of (K : Type) [Field K] [Algebra k K] (c : Cocycle A) (h : LocallyTrivialAt A K c) :
    ∃ Q, ((toSAV A).d K) Q = ((toSAV A).resZ (liftB K)) (zOf A c) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨P A a, Subtype.ext (funext fun τ => ?_)⟩
  rw [SAV.AbVar.d_apply, SAV.AbVar.resZ_apply, liftB_res]
  have e : P A ((ptMap A (embed k K)).hom (c.c (resGal k K τ))) = P A (a⁻¹ * actK A K τ a) :=
    congrArg (P A) (ha τ)
  have e2 : P A (a⁻¹ * actK A K τ a) = - P A a + (toSAV A).act τ (P A a) := rfl
  have e3 : P A ((ptMap A (embed k K)).hom (c.c (resGal k K τ))) =
      (toSAV A).map (liftB K).top (P A (c.c (resGal k K τ))) := rfl
  rw [e3, e2] at e
  show (toSAV A).act τ (P A a) - P A a = (toSAV A).map (liftB K).top (P A (c.c (resGal k K τ)))
  rw [e]; abel

/-! ## Reader B's Ш into OpenAI's `A.Sha k` -/

lemma mem_sha [NumberField k] (c : Cocycle A) (hc : ∀ v : Place k, LocallyTrivialAtPlace A v c) :
    (toSAV A).mkClass k (zOf A c) ∈ (toSAV A).Sha k := by
  rw [SAV.AbVar.mem_Sha_iff]
  intro v
  cases v with
  | infinite w =>
    exact ((toSAV A).local_eq_zero_iff (zOf A c) (SAV.Place.infinite w)
      (liftB (SAV.Place.infinite w).Completion) (fun _ => rfl)).2 (loc_of A _ c (hc (.inl w)))
  | finite w =>
    exact ((toSAV A).local_eq_zero_iff (zOf A c) (SAV.Place.finite w)
      (liftB (SAV.Place.finite w).Completion) (fun _ => rfl)).2 (loc_of A _ c (hc (.inr w)))

/-- Reader B's `Sha A` into OpenAI's internal `A.Sha k`. -/
def toMain [NumberField k] (x : ReaderShaAVB.Sha A) : (toSAV A).Sha k :=
  ⟨(toSAV A).mkClass k (zOf A (Classical.choose x.2)),
    mem_sha A _ (Classical.choose_spec x.2).2⟩

lemma alg {G : Type*} [AddCommGroup G] (Q aQ zx zy : G) (h : aQ - Q = zy - zx) : zy = -Q + zx + aQ := by
  rw [show zy = (zy - zx) + zx by abel, ← h]; abel

lemma toMain_injective [NumberField k] : Function.Injective (toMain A) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [toMain] at h
  have h0 : (toSAV A).mkClass k (zOf A (Classical.choose y.2) - zOf A (Classical.choose x.2)) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨Q, hQ⟩ := ((toSAV A).mkClass_eq_zero _).1 h0
  apply Subtype.ext
  rw [← (Classical.choose_spec x.2).1, ← (Classical.choose_spec y.2).1]
  apply Quot.sound
  refine ⟨U A Q, fun σ => P_injective A ?_⟩
  have e := congrArg (fun z : (toSAV A).Z k => (z : SAV.GK k → (toSAV A).Point (AlgebraicClosure k)) σ) hQ
  have e2 : P A ((U A Q)⁻¹ * (Classical.choose x.2).c σ * act A σ (U A Q)) =
      - Q + P A ((Classical.choose x.2).c σ) + (toSAV A).act σ Q := rfl
  rw [e2]
  exact alg Q ((toSAV A).act σ Q) (P A ((Classical.choose x.2).c σ)) (P A ((Classical.choose y.2).c σ)) e

/-- **Reader B's claim, closed from OpenAI's library theorem `SAV.main`, no bridge.** -/
theorem readerB_of_main : ∀ (k : Type) [Field k] [NumberField k] (A : AbelianVariety k), Finite (Sha A) :=
  fun k _ _ A =>
    haveI := SAV.main k (toSAV A)
    Finite.of_injective _ (toMain_injective A)

end

/-- The same, with exactly the type of reader B's claim. -/
theorem readerB_claim : type_of% @ReaderShaAVB.reading_shaav_finite := readerB_of_main

end ShaAVMainB

#print axioms ShaAVMainB.readerB_of_main
#print axioms ShaAVMainB.readerB_claim
