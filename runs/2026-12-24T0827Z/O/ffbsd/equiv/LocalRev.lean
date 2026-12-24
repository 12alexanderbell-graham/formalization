import Closure.FFBSDEquiv

/-!
# O176 FunctionFieldBSD: OpenAI's normalized local polynomial is reader B's `charpoly.reverse` at `T/q`

Run 2026-12-24T0827Z. Reader B's local factor (`TateData.localPoly`) is `(charpoly (contra F | H¹^I)).reverse`;
OpenAI's `IsLocalPoly A Kv q P` asks `P(T) = det(1 - (T/q) • act σ | H¹^I)` for every geometric Frobenius `σ`.

* `eval_reverse_charpoly` (general tool, Mathlib only): `f.charpoly.reverse.eval T = det (1 - T • f)` for every
  endomorphism of a finite-dimensional vector space.
* **`isLocalPoly_iff_rev`**: `IsLocalPoly A Kv q P` iff a geometric Frobenius exists and, for every `ℓ ≠ char K` and
  every geometric Frobenius `σ`, `P ⊗ ℚ_ℓ = (charpoly (contra σ | (Dual V_ℓ)^I)).reverse ∘ (X/q)` as polynomials
  (any `q`; `q = 0` reads `X/0 = 0` on both sides), with `contra σ = χ ↦ χ ∘ conj σ` the contragredient point action (`FFBSDEquiv.cart_conj`).
-/

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD Module Polynomial

noncomputable section

namespace FFBSDLocalRev

/-- `det (1 - T f)` is the reversed characteristic polynomial at `T`. -/
theorem eval_reverse_charpoly {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (f : Module.End F V) (T : F) : f.charpoly.reverse.eval T = LinearMap.det (1 - T • f) := by
  let b := Module.Free.chooseBasis F V
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.reverse_charpoly, Matrix.charpolyRev,
    ← LinearMap.det_toMatrix b, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, LinearMap.toMatrix_apply, Matrix.sub_apply]
  split_ifs with h
  · subst h; simp [mul_comm]
  · simp [Ne.symm h, mul_comm]

/-- A polynomial agrees with `T ↦ det (1 - (T/c) f)` everywhere iff it is `f.charpoly.reverse` at `X/c`. -/
theorem eval_det_iff {F V : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (f : Module.End F V) (p : Polynomial F) (c : F) :
    (∀ T : F, p.eval T = LinearMap.det (1 - (T / c) • f)) ↔ p = f.charpoly.reverse.comp (C c⁻¹ * X) := by
  constructor
  · intro h
    apply Polynomial.funext
    intro T
    rw [h T, eval_comp, eval_mul, eval_C, eval_X, eval_reverse_charpoly, div_eq_inv_mul]
  · intro h T
    rw [h, eval_comp, eval_mul, eval_C, eval_X, eval_reverse_charpoly, div_eq_inv_mul]

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K))

/-- **OpenAI's local polynomial in reader B's form**: the reversed characteristic polynomial of the contragredient
action of a geometric Frobenius on the inertia invariants of `Hom(V_ℓ A(bar K Kv), ℚ_ℓ)`, evaluated at `X/q`. -/
theorem isLocalPoly_iff_rev (a : A.AbVar) (q : ℕ) (P : Polynomial ℚ) :
    IsLocalPoly A Kv q P ↔
      (∃ σ : LocalPoly.Gal Kv, LocalPoly.geomFrob q σ) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Module.Finite ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)] (_ : (ℓ : K) ≠ 0)
        (σ : LocalPoly.Gal Kv), LocalPoly.geomFrob q σ →
        ∃ hs : ∀ χ ∈ FFBSDEquiv.dualInv (Kv := Kv) A ℓ,
            FFBSDEquiv.contra A ℓ σ χ ∈ FFBSDEquiv.dualInv A ℓ,
          P.map (algebraMap ℚ ℚ_[ℓ]) =
            ((FFBSDEquiv.contra A ℓ σ).restrict hs).charpoly.reverse.comp (C ((q : ℚ_[ℓ])⁻¹) * X) := by
  have key : ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Module.Finite ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)]
      (σ : LocalPoly.Gal Kv)
      (hs : ∀ χ ∈ FFBSDEquiv.dualInv (Kv := Kv) A ℓ, FFBSDEquiv.contra A ℓ σ χ ∈ FFBSDEquiv.dualInv A ℓ),
      (∀ T : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval T =
          LinearMap.det (1 - (T/(q:ℚ_[ℓ])) • (FFBSDEquiv.contra A ℓ σ).restrict hs)) ↔
        P.map (algebraMap ℚ ℚ_[ℓ]) =
          ((FFBSDEquiv.contra A ℓ σ).restrict hs).charpoly.reverse.comp (C ((q : ℚ_[ℓ])⁻¹) * X) := by
    intro ℓ _ _ σ hs
    exact eval_det_iff _ _ _
  have fin : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.Finite ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) := fun ℓ _ =>
    LocalPoly.ab_finite _ ℓ (a.of_cart (A.cart (Sp.map (algebraMap K (LocalPoly.bar K Kv)))))
  rw [FFBSDEquiv.isLocalPoly_iff A a q P]
  constructor
  · rintro ⟨hg, hd⟩
    refine ⟨hg, fun ℓ _ _ hℓ σ hσ => ?_⟩
    obtain ⟨hs, hP⟩ := hd ℓ hℓ σ hσ
    exact ⟨hs, (key ℓ σ hs).mp hP⟩
  · rintro ⟨hg, hd⟩
    refine ⟨hg, fun ℓ _ hℓ σ hσ => ?_⟩
    have := fin ℓ
    obtain ⟨hs, hP⟩ := hd ℓ hℓ σ hσ
    exact ⟨hs, (key ℓ σ hs).mpr hP⟩

end FFBSDLocalRev
