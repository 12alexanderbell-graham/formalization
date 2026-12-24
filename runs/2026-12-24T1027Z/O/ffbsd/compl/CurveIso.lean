import Closure.FFBSDCurveLocal
import Closure.FFBSDComplSurj

/-!
# Reader B's local field IS OpenAI's, over `K`

Run 2026-12-24T1027Z, O176 FunctionFieldBSD. Run 0427Z built `FFBSDCurve.psi x : D.Kv x →+* v.K` (reader B's
completion `D.Kv x = (D.hv x).adicCompletion D.K` into OpenAI's `v.K = FractionRing (AdicCompletion 𝔪 O)` for the
corresponding place `v = vOf D x`) and proved it is over `K` (`psi_algebraMap`), but not that it is onto. With
`FFBSDComplSurj.theta_surjective`:

* `thetaB_bijective`: reader B's local integers `≃` OpenAI's `v.Ô`;
* **`psi_bijective`**, **`psiEquiv : D.Kv x ≃+* v.K`** with `psiEquiv_algebraMap` (`psiEquiv x k = v.loc k`) and
  `psiEquiv_integers` (it carries reader B's valuation ring onto OpenAI's `v.Ô`).

So reader B's local Galois data (`Gal(K_v^{sep}/K_v)`, inertia and Frobenius through the valuation ring) and OpenAI's
(`Gal(AlgebraicClosure v.K/v.K)`) live over isomorphic valued fields; the remaining comparisons are of closures and
of predicates, not of fields.
-/

open CategoryTheory AlgebraicGeometry IsDedekindDomain HeightOneSpectrum

noncomputable section

namespace FFBSDCurve

open OAI.AlgebraicGeometry.FunctionFieldBSD

variable {D : ReaderFFBSDB.CurveData.{0}}

theorem thetaB_surjective (x : D.Place) : Function.Surjective (thetaB x) :=
  FFBSDComplSurj.theta_surjective (K := D.K) (D.hv x)

theorem thetaB_bijective (x : D.Place) : Function.Bijective (thetaB x) :=
  ⟨thetaB_injective x, thetaB_surjective x⟩

/-- `psi` on reader B's integers is `thetaB` followed by OpenAI's inclusion. -/
theorem psi_integers (x : D.Place) (a : (D.hv x).adicCompletionIntegers D.K) :
    psi x (algebraMap ((D.hv x).adicCompletionIntegers D.K) (D.Kv x) a) =
      algebraMap (vOf D x).Ô (vOf D x).K (thetaB x a) := by
  rw [psi, IsFractionRing.lift_algebraMap, RingHom.comp_apply]

/-- **Reader B's completion maps ONTO OpenAI's.** -/
theorem psi_surjective (x : D.Place) : Function.Surjective (psi x) := by
  intro y
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := (vOf D x).Ô) y
  obtain ⟨a', rfl⟩ := thetaB_surjective x a
  obtain ⟨b', rfl⟩ := thetaB_surjective x b
  refine ⟨algebraMap ((D.hv x).adicCompletionIntegers D.K) (D.Kv x) a' /
    algebraMap ((D.hv x).adicCompletionIntegers D.K) (D.Kv x) b', ?_⟩
  rw [map_div₀, psi_integers, psi_integers]

theorem psi_bijective (x : D.Place) : Function.Bijective (psi x) :=
  ⟨(psi x).injective, psi_surjective x⟩

/-- **Reader B's local field and OpenAI's are isomorphic, over `K`.** -/
def psiEquiv (x : D.Place) : D.Kv x ≃+* (vOf D x).K :=
  RingEquiv.ofBijective (psi x) (psi_bijective x)

theorem psiEquiv_apply (x : D.Place) (a : D.Kv x) : psiEquiv x a = psi x a := rfl

theorem psiEquiv_algebraMap (x : D.Place) (k : D.K) :
    psiEquiv x (algebraMap D.K (D.Kv x) k) = (vOf D x).loc k :=
  psi_algebraMap x k

/-- `psiEquiv` carries reader B's valuation ring ONTO OpenAI's `v.Ô`: `a` is a local integer of reader B iff its
image comes from `v.Ô`. -/
theorem psiEquiv_integers (x : D.Place) (a : D.Kv x) :
    a ∈ (D.hv x).adicCompletionIntegers D.K ↔
      ∃ b : (vOf D x).Ô, algebraMap (vOf D x).Ô (vOf D x).K b = psiEquiv x a := by
  constructor
  · intro ha
    refine ⟨thetaB x ⟨a, ha⟩, ?_⟩
    rw [psiEquiv_apply, ← psi_integers]
    rfl
  · rintro ⟨b, hb⟩
    obtain ⟨b', rfl⟩ := thetaB_surjective x b
    rw [← psi_integers, psiEquiv_apply] at hb
    have := (psi x).injective hb
    rw [← this]
    exact b'.2

end FFBSDCurve
