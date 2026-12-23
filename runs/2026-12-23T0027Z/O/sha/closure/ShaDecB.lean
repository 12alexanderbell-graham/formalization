import Mathlib
import Readings.ShaB

/-!
# O176 ShaFiniteness, reader B: the local condition in `E(ℚ̄)` versus the textbook one in `E(L̄)` (run 2026-12-23T0027Z)

Reader B (blind, `runs/2026-12-23T0027Z/O/sha/B/reading.lean`) states Ш(E/ℚ) with the textbook local condition: the
restriction of a cocycle to `G_L` (`L = ℝ`, `ℚ_[p]`), pushed into `E(L̄)` along `emb L : ℚ̄ → L̄`, is a coboundary there
(`LocTriv`). The frozen statement (`WeierstrassCurve.Affine.tateShafarevich`, printed in
`runs/2026-12-20T0227Z/O/bsd/frozen_shafin_print.txt`) asks instead that the restriction to the decomposition group,
with values still in `E(ℚ̄)`, be a coboundary of a point of `E(ℚ̄)` (`DecTriv` below, in reader B's own terms).

This module proves, Mathlib only:
* `locTriv_of_decTriv`: `DecTriv → LocTriv` (push the point along `emb`; uses `emb ∘ res τ = τ ∘ emb`);
* so the frozen-shape group `ShaDec` sits inside reader B's `Sha` (`shaDecEmb`, injective);
* `LocalInj L` (named bridge, OPEN): `LocTriv L → DecTriv L` for every elliptic curve over ℚ; this is the
  injectivity of `H¹(G_L, E(ℚ̄)) → H¹(G_L, E(L̄))`, a standard theorem (Tate; henselian/real-closed approximation:
  `runs/2026-12-20T0227Z/O/bsd/referee/REFEREE_SHA.md`), not in Mathlib at the pin;
* `sha_finite_of_shaDec`: finiteness of `ShaDec` and `LocalInj` at ℝ and every `ℚ_[p]` give reader B's claim.

The direction OpenAI's theorem gives for free is the WRONG one for the reading: `ShaDec ⊆ Sha`, so finiteness of
the frozen (smaller) group implies the textbook claim only through `LocalInj`. Next piece: frozen ⇒ `Finite ShaDec`
(transport from `InfinitePlace.Completion ℚ`/`adicCompletion ℚ v` to `ℝ`/`ℚ_[p]` and the change of embedding), which
needs the O-shafin build (`OAI.NumberTheory.ShaCohomology`, `Closure.ShaH1`).
-/

namespace ReaderShaB
open WeierstrassCurve
open scoped Classical
noncomputable section

variable (L : Type) [Field L] [Algebra ℚ L]

/-- `emb ∘ res τ = τ ∘ emb` on `ℚ̄`. -/
lemma emb_res (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure ℚ) :
    emb L ((res L τ).toAlgHom x) = τ.toAlgHom (emb L x) := by
  let _ : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L) := (emb L).toRingHom.toAlgebra
  exact (AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) (AlgebraicClosure ℚ) x)

/-- Equivariance of `ptEmb`. -/
lemma ptEmb_act (E : WeierstrassCurve ℚ) (τ : Field.absoluteGaloisGroup L) (Q : Pts E ℚ) :
    ptEmb L E (act E ℚ (res L τ) Q) = act E L τ (ptEmb L E Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · rfl
  · simp only [ptEmb, act, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨emb_res L τ x, emb_res L τ y⟩

/-- The frozen statement's local condition, in reader B's terms: on the decomposition group, `c` is the coboundary of
a point of `E(ℚ̄)`. -/
def DecTriv (E : WeierstrassCurve ℚ) (c : Z1 E) : Prop :=
  ∃ Q : Pts E ℚ, ∀ τ : Field.absoluteGaloisGroup L, c.1 (res L τ) = act E ℚ (res L τ) Q - Q

lemma locTriv_of_decTriv (E : WeierstrassCurve ℚ) (c : Z1 E) (h : DecTriv L E c) : LocTriv L E c := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨ptEmb L E Q, fun τ => ?_⟩
  rw [hQ τ, map_sub, ptEmb_act]

/-- **Named bridge (OPEN)**: injectivity of `H¹(G_L, E(ℚ̄)) → H¹(G_L, E(L̄))` on restricted global cocycles. -/
def LocalInj : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (c : Z1 E), LocTriv L E c → DecTriv L E c

/-- Ш with the frozen statement's local condition, in reader B's terms. -/
def ShaDec (E : WeierstrassCurve ℚ) : Type :=
  {x : H1 E // ∃ c : Z1 E, Quot.mk _ c = x ∧ DecTriv ℝ E c ∧ ∀ (p : ℕ) [Fact p.Prime], DecTriv ℚ_[p] E c}

/-- `ShaDec ⊆ Sha`. -/
def shaDecEmb (E : WeierstrassCurve ℚ) : ShaDec E → Sha E := fun x =>
  ⟨x.1, by
    obtain ⟨c, hc, hR, hp⟩ := x.2
    exact ⟨c, hc, locTriv_of_decTriv ℝ E c hR, fun p _ => locTriv_of_decTriv ℚ_[p] E c (hp p)⟩⟩

lemma shaDecEmb_injective (E : WeierstrassCurve ℚ) : Function.Injective (shaDecEmb E) := by
  intro x y h
  exact Subtype.ext (congrArg Subtype.val h :)

/-- With the bridge, `Sha` and `ShaDec` are the same set of classes. -/
lemma shaDecEmb_surjective (E : WeierstrassCurve ℚ) [E.IsElliptic] (hR : LocalInj ℝ)
    (hp : ∀ (p : ℕ) [Fact p.Prime], LocalInj ℚ_[p]) : Function.Surjective (shaDecEmb E) := by
  rintro ⟨x, c, hc, h1, h2⟩
  exact ⟨⟨x, c, hc, hR E c h1, fun p _ => hp p E c (h2 p)⟩, rfl⟩

/-- Reader B's claim from finiteness of the frozen-shape group and the bridge. -/
theorem sha_finite_of_shaDec (hR : LocalInj ℝ) (hp : ∀ (p : ℕ) [Fact p.Prime], LocalInj ℚ_[p])
    (hD : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (ShaDec E)) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (Sha E) := fun E _ =>
  Finite.of_surjective _ (shaDecEmb_surjective E hR hp)

/-- And conversely the reading gives finiteness of `ShaDec` with no bridge (the direction that holds for free). -/
theorem shaDec_finite_of_sha (h : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (Sha E)) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (ShaDec E) := fun E _ =>
  Finite.of_injective _ (shaDecEmb_injective E)

end
end ReaderShaB

#print axioms ReaderShaB.sha_finite_of_shaDec
#print axioms ReaderShaB.shaDec_finite_of_sha
