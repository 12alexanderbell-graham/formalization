import Closure.FFBSDCurveBase
import Closure.FFBSDCompl

/-!
# The curve link, part (b): reader B's completion `D.Kv x` maps into OpenAI's `v.K`, over `K`

Run 2026-12-24T0427Z, O176 FunctionFieldBSD, piece P4-i. For reader B's curve `D` and a place `x`, with `v` the
corresponding place of `FFBSDCurve.base D`:

* `thetaB x : Ov →+* v.Ô` (reader B's valuation ring of `D.Kv x` into OpenAI's `AdicCompletion 𝔪 O`), injective;
* **`psi x : D.Kv x →+* v.K`**, the extension to fraction fields;
* **`psi_algebraMap`**: `psi x (k : D.Kv x) = v.loc k` for every `k : K`: the map is over `K`, so OpenAI's
  localization `v.loc` factors through reader B's completion.

What the Ш landing (P4-iii) needs is exactly such a `K`-embedding of reader B's local field into OpenAI's (reader B's
local coboundary `m ∈ A(K_x^sep)` is pushed along it into OpenAI's local stalk); an isomorphism is not needed for it.
-/

open CategoryTheory AlgebraicGeometry IsDedekindDomain HeightOneSpectrum

noncomputable section

namespace FFBSDCurve

open OAI.AlgebraicGeometry.FunctionFieldBSD

variable (D : ReaderFFBSDB.CurveData.{0})

/-- OpenAI's place corresponding to reader B's `x`. -/
abbrev vOf (x : D.Place) : (base D).V := ⟨x.1, x.2⟩

theorem vOf_eq (x : D.Place) : vOf D x = (places D).symm x := rfl

variable {D}

/-- Reader B's local integers into OpenAI's completed local ring. -/
def thetaA (x : D.Place) :
    (D.hv x).adicCompletionIntegers D.K →+* AdicCompletion (IsLocalRing.maximalIdeal (D.R x)) (D.R x) :=
  FFBSDCompl.theta (K := D.K) (D.hv x)

/-- The two spellings of OpenAI's completed local ring. -/
def castO (x : D.Place) : AdicCompletion (IsLocalRing.maximalIdeal (D.R x)) (D.R x) →+* (vOf D x).Ô :=
  RingHom.id _

def thetaB (x : D.Place) : (D.hv x).adicCompletionIntegers D.K →+* (vOf D x).Ô :=
  (castO x).comp (thetaA x)

theorem thetaB_injective (x : D.Place) : Function.Injective (thetaB x) :=
  FFBSDCompl.theta_injective (K := D.K) (D.hv x)

theorem gB_injective (x : D.Place) :
    Function.Injective ((algebraMap (vOf D x).Ô (vOf D x).K).comp (thetaB x)) :=
  (IsFractionRing.injective (vOf D x).Ô (vOf D x).K).comp (thetaB_injective x)

/-- **Reader B's local field into OpenAI's.** -/
def psi (x : D.Place) : D.Kv x →+* (vOf D x).K :=
  IsFractionRing.lift (A := (D.hv x).adicCompletionIntegers D.K) (gB_injective x)

theorem thetaB_ofR (x : D.Place) (r : D.R x) :
    thetaB x (FFBSDCompl.ofR (K := D.K) (D.hv x) r) = (vOf D x).completion r :=
  FFBSDCompl.theta_ofR (K := D.K) (D.hv x) r

/-- **`psi` is over `K`**: on the image of `K` it is OpenAI's localization `v.loc`. -/
theorem psi_algebraMap (x : D.Place) (k : D.K) : psi x (algebraMap D.K (D.Kv x) k) = (vOf D x).loc k := by
  have h : (psi x).comp (algebraMap D.K (D.Kv x)) = (vOf D x).loc := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (D.R x))
    ext r
    simp only [RingHom.comp_apply]
    have e1 : algebraMap D.K (D.Kv x) (algebraMap (D.R x) D.K r) =
        algebraMap ((D.hv x).adicCompletionIntegers D.K) (D.Kv x) (FFBSDCompl.ofR (K := D.K) (D.hv x) r) := rfl
    rw [e1, psi, IsFractionRing.lift_algebraMap, RingHom.comp_apply, thetaB_ofR]
    exact (DFunLike.congr_fun (Base.V.loc_incl (vOf D x)) r).symm
  exact congrArg (fun f => f k) h

end FFBSDCurve
