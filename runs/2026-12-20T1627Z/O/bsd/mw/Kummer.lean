import Mathlib
import Closure.BSDSelmerFinite
/-!
# Weak Mordell–Weil over ℚ for `y² = x³ + ax + b`, `a, b ∈ ℤ` (run 2026-12-20T1627Z; O176 BSD, reader C)

A general tool. Mathlib only (plus `Closure.BSDSelmerFinite`, this run's finiteness of `K⟮S, n⟯`); standard axioms at
OpenAI's pin (Lean 4.34.1, Mathlib d13f23b).

**`KummerQ.weak_mordell_weil`**: for `a, b ∈ ℤ` with `y² = x³ + ax + b` elliptic over ℚ, `2·E(ℚ)` has finite index in
`E(ℚ)`. Mathlib at the pin has the height half of Mordell–Weil (`AddCommGroup.fg_of_descent'`, naive height, Northcott)
but not this half. The proof is the classical 2-descent through the cubic algebra `ℚ[T]/(T³ + aT + b)`, done factor by
factor so that no product decomposition of the algebra is needed:

* `exists_half` (halving): if `x₀ - T` is a square modulo `f = T³ + aT + b` and `y₀ ≠ 0`, then `(x₀, y₀) ∈ 2·E(ℚ)`.
  From `s² ≡ x₀ - T` (`deg s ≤ 2`) one builds the line `y = λx + ν` with `f - (λx + ν)² = (x - x₀)(x - x_Q)²`; the
  point `Q = (x_Q, λx_Q + ν)` has `2Q = ±P` by Mathlib's doubling formulas.
* `collinear_product`: for `P₁ + P₂` with Mathlib's slope `ℓ`, `(x₁ - θ)(x₂ - θ)(x₃ - θ) = (ℓ(θ - x₁) + y₁)²` in any
  ℚ-algebra where `θ³ + aθ + b = 0` (from Mathlib's `addPolynomial_slope`).
* `val_sub_root_sq`, `mem_selmer`: for each monic irreducible factor `g | f`, in the number field `L = ℚ[T]/(g)`, the
  class of `x - θ` has even valuation at every prime not dividing `4a³ + 27b²`, so lies in `L⟮S, 2⟯`, finite by
  `SelmerFinite.NumberField.finite_selmerGroup`.
* `sq_mod_of_factors` (Chinese remainder over the factors of the squarefree `f`) and `half_of_kappa_eq_one`: trivial
  Kummer image in every factor field ⇒ `P ∈ 2·E(ℚ)`.
* `weak_mordell_weil`: with `T = E(ℚ)_tors` (finite, Mathlib `finite_torsion`) and `H = 2E(ℚ) + T`, the Kummer map is
  injective on `E(ℚ)/H` away from `0`, so `E(ℚ)/H` is finite; `H/2E(ℚ)` is a quotient of `T`.
-/
open Polynomial WeierstrassCurve IsDedekindDomain NumberField

namespace KummerQ

/-- Short Weierstrass curve `y² = x³ + a x + b` over ℚ (the fields of reader C's `wmodel`). -/
def short (a b : ℚ) : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- `f = X³ + a X + b`. -/
noncomputable def cubic (a b : ℚ) : ℚ[X] := X ^ 3 + C a * X + C b

lemma cubic_monic (a b : ℚ) : (cubic a b).Monic := by
  unfold cubic; monicity!

lemma cubic_degree (a b : ℚ) : (cubic a b).degree = 3 := by
  unfold cubic; compute_degree!

lemma eval_cubic (a b t : ℚ) : (cubic a b).eval t = t ^ 3 + a * t + b := by
  simp [cubic]

/-- The discriminant identity: `4a³ + 27b² = r·f' + q·f` with integer polynomials. -/
lemma disc_identity {R : Type*} [CommRing R] (a b t : R) :
    4 * a ^ 3 + 27 * b ^ 2 =
      (4 * a ^ 2 + 6 * a * t ^ 2 - 9 * b * t) * (3 * t ^ 2 + a) - 9 * (2 * a * t - 3 * b) * (t ^ 3 + a * t + b) := by
  ring

lemma short_equation_iff (a b x y : ℚ) : (short a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]; simp [short]

lemma short_nonsingular_of_ne (a b x y : ℚ) (h : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) :
    (short a b).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, short_equation_iff]
  refine ⟨h, Or.inr ?_⟩
  simp [short]
  intro h'; apply hy; linarith

/-- A polynomial of degree `< 3` is `r₀ + r₁ X + r₂ X²`. -/
lemma eq_quadratic_of_degree_lt {p : ℚ[X]} (hp : p.degree < 3) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  ext n
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast (by omega : 3 ≤ n + 3)))]
    simp

lemma quadratic_eq_zero {c2 c1 c0 : ℚ} (h : C c2 * X ^ 2 + C c1 * X + C c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have e2 := congrArg (fun p => p.coeff 2) h
  have e1 := congrArg (fun p => p.coeff 1) h
  have e0 := congrArg (fun p => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e2 e1 e0
  norm_num at e2 e1 e0
  exact ⟨e2, e1, e0⟩

/-- **Halving.** If `x₀ - X` is a square modulo `f = X³ + aX + b` and `(x₀, y₀)` is a point with `y₀ ≠ 0`,
then `(x₀, y₀) ∈ 2·E(ℚ)`. -/
theorem exists_half (a b : ℚ) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {x0 y0 : ℚ}
    (h0 : (short a b).toAffine.Nonsingular x0 y0) (hy0 : y0 ≠ 0)
    (s : ℚ[X]) (hs : cubic a b ∣ s ^ 2 - (C x0 - X)) :
    ∃ Q : (short a b).toAffine.Point, Q + Q = .some _ _ h0 := by
  classical
  set f := cubic a b with hf
  have hfm : f.Monic := cubic_monic a b
  have hfd : f.degree = 3 := cubic_degree a b
  -- reduce `s` modulo `f`
  set s' := s %ₘ f with hs'
  have hs'deg : s'.degree < 3 := hfd ▸ degree_modByMonic_lt s hfm
  have hdiv' : f ∣ s' ^ 2 - (C x0 - X) := by
    set d := s /ₘ f
    have hss : s' + f * d = s := modByMonic_add_div s f
    have : s' ^ 2 - (C x0 - X) = (s ^ 2 - (C x0 - X)) - f * (d * (2 * s' + f * d)) := by
      rw [← hss]; ring
    rw [this]; exact dvd_sub hs (dvd_mul_right _ _)
  set r0 := s'.coeff 0
  set r1 := s'.coeff 1
  set r2 := s'.coeff 2
  have hsq : s' = C r0 + C r1 * X + C r2 * X ^ 2 := eq_quadratic_of_degree_lt hs'deg
  obtain ⟨q, hq⟩ := hdiv'
  -- `r₂ ≠ 0`
  have hr2 : r2 ≠ 0 := by
    intro h2
    have hlin : s' ^ 2 - (C x0 - X) = C (r1 ^ 2) * X ^ 2 + C (2 * r0 * r1 + 1) * X + C (r0 ^ 2 - x0) := by
      rw [hsq, h2]; simp only [map_zero, zero_mul, add_zero, map_add, map_mul, map_pow, map_ofNat, map_one,
        map_sub]; ring
    have hz : s' ^ 2 - (C x0 - X) = 0 := by
      apply eq_zero_of_dvd_of_degree_lt ⟨q, hq⟩
      rw [hfd, hlin]
      exact lt_of_le_of_lt degree_quadratic_le (by norm_num)
    rw [hlin] at hz
    obtain ⟨c2, c1, -⟩ := quadratic_eq_zero hz
    have : r1 = 0 := by simpa using c2
    rw [this] at c1; norm_num at c1
  set xQ := r1 / r2 with hxQ
  have hr1 : r1 = r2 * xQ := by rw [hxQ]; field_simp
  set lam := r0 - r1 * xQ - a * r2 with hlam
  set nu := -b * r2 - r0 * xQ with hnu
  have hline : (X - C xQ) * s' - C r2 * f = C lam * X + C nu := by
    rw [hsq, hf, cubic, hlam, hnu, hr1]
    simp only [map_sub, map_mul, map_neg]
    ring
  set W : ℚ[X] := (X - C xQ) ^ 2 * q - 2 * C r2 * (X - C xQ) * s' + C r2 ^ 2 * f - 1
  have hg : (C lam * X + C nu) ^ 2 + (X - C x0) * (X - C xQ) ^ 2 - f = f * W := by
    linear_combination (-(C lam * X + C nu + ((X - C xQ) * s' - C r2 * f))) * hline + (X - C xQ) ^ 2 * hq
  have hgq : (C lam * X + C nu) ^ 2 + (X - C x0) * (X - C xQ) ^ 2 - f =
      C (lam ^ 2 - x0 - 2 * xQ) * X ^ 2 + C (2 * lam * nu + xQ ^ 2 + 2 * x0 * xQ - a) * X +
        C (nu ^ 2 - x0 * xQ ^ 2 - b) := by
    rw [hf, cubic]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]; ring
  have hg0 : (C lam * X + C nu) ^ 2 + (X - C x0) * (X - C xQ) ^ 2 - f = 0 := by
    apply eq_zero_of_dvd_of_degree_lt ⟨W, hg⟩
    rw [hfd, hgq]
    exact lt_of_le_of_lt degree_quadratic_le (by norm_num)
  rw [hgq] at hg0
  obtain ⟨e2, e1, e0⟩ := quadratic_eq_zero hg0
  have hP : y0 ^ 2 = x0 ^ 3 + a * x0 + b := (short_equation_iff a b x0 y0).mp h0.1
  set yQ := lam * xQ + nu with hyQ
  have hQ : yQ ^ 2 = xQ ^ 3 + a * xQ + b := by linear_combination xQ ^ 2 * e2 + xQ * e1 + e0
  have hder : 3 * xQ ^ 2 + a = 2 * lam * yQ := by linear_combination (-2 * xQ) * e2 - e1
  have hsign : (lam * x0 + nu) ^ 2 = y0 ^ 2 := by linear_combination x0 ^ 2 * e2 + x0 * e1 + e0 - hP
  have hyQ0 : yQ ≠ 0 := by
    intro hz
    apply hD
    have h1 : xQ ^ 3 + a * xQ + b = 0 := by rw [← hQ, hz]; ring
    have h2 : 3 * xQ ^ 2 + a = 0 := by rw [hder, hz]; ring
    rw [disc_identity a b xQ, h1, h2]; ring
  have hnsQ : (short a b).toAffine.Nonsingular xQ yQ := short_nonsingular_of_ne a b xQ yQ hQ hyQ0
  have hneg : ∀ x y : ℚ, (short a b).toAffine.negY x y = -y := by
    intro x y; simp [Affine.negY, short]
  have hYne : yQ ≠ (short a b).toAffine.negY xQ yQ := by
    rw [hneg]; intro h; apply hyQ0; linarith
  have hslope : (short a b).toAffine.slope xQ xQ yQ yQ = lam := by
    rw [Affine.slope_of_Y_ne rfl hYne, hneg]
    simp only [short]
    field_simp
    linear_combination hder
  have h2Q : Affine.Point.some _ _ hnsQ + Affine.Point.some _ _ hnsQ =
      Affine.Point.some x0 (-(lam * x0 + nu)) (short_nonsingular_of_ne a b x0 _ (by rw [neg_sq, hsign, hP])
        (by rw [neg_ne_zero]; intro h; apply hy0; nlinarith [hsign, h])) := by
    rw [Affine.Point.add_self_of_Y_ne hYne]
    simp only [Affine.Point.some.injEq]
    constructor
    · simp only [Affine.addX]; rw [hslope]; simp only [short]; linear_combination e2
    · simp only [Affine.addY, Affine.negAddY, Affine.addX]; rw [hslope, hneg]; simp only [short]
      linear_combination (-lam) * e2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsign with h | h
  · refine ⟨-Affine.Point.some _ _ hnsQ, ?_⟩
    rw [← neg_add, h2Q, Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, hneg, h]
    simp
  · refine ⟨Affine.Point.some _ _ hnsQ, ?_⟩
    rw [h2Q]
    simp only [Affine.Point.some.injEq, h]
    simp


/-- **Collinear points.** For `P₁ + P₂` computed with Mathlib's slope `ℓ`, and any `θ` in a commutative
`ℚ`-algebra with `θ³ + aθ + b = 0`: `(x₁ - θ)(x₂ - θ)(x₃ - θ) = (ℓ(θ - x₁) + y₁)²`, `x₃ = x(P₁ + P₂)`. -/
theorem collinear_product {B : Type*} [CommRing B] [Algebra ℚ B] (a b : ℚ) (θ : B)
    (hθ : θ ^ 3 + algebraMap ℚ B a * θ + algebraMap ℚ B b = 0)
    {x₁ x₂ y₁ y₂ : ℚ} (h₁ : (short a b).toAffine.Equation x₁ y₁) (h₂ : (short a b).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (short a b).toAffine.negY x₂ y₂)) :
    (algebraMap ℚ B x₁ - θ) * (algebraMap ℚ B x₂ - θ) *
        (algebraMap ℚ B ((short a b).toAffine.addX x₁ x₂ ((short a b).toAffine.slope x₁ x₂ y₁ y₂)) - θ) =
      (algebraMap ℚ B ((short a b).toAffine.slope x₁ x₂ y₁ y₂) * (θ - algebraMap ℚ B x₁) +
        algebraMap ℚ B y₁) ^ 2 := by
  classical
  have h := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [Affine.addPolynomial_eq] at h
  set ℓ := (short a b).toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := (short a b).toAffine.addX x₁ x₂ ℓ
  have h' := congrArg (Polynomial.aeval θ) h
  simp only [Cubic.toPoly, map_neg, map_add, map_mul, map_pow, aeval_C, aeval_X, map_sub, map_one] at h'
  simp only [short] at h'
  simp only [map_zero, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat] at h'
  linear_combination (-1 : B) * h' - hθ

section Val
variable {L : Type*} [Field L] [NumberField L]

/-- The primes of `𝓞 L` dividing `4a³ + 27b²`. -/
def bad (L : Type*) [Field L] [NumberField L] (a b : ℤ) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | v.valuation L ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : L) < 1}

lemma val_int_le_one (v : HeightOneSpectrum (𝓞 L)) (n : ℤ) : v.valuation L (n : L) ≤ 1 := by
  have := v.valuation_le_one (K := L) (n : 𝓞 L)
  simpa using this

lemma val_O_le_one (v : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) : v.valuation L (r : L) ≤ 1 :=
  v.valuation_le_one (K := L) r

/-- **Even valuations.** For a point `(x, y)` with `y ≠ 0` of `y² = x³ + ax + b` and a root `θ ∈ 𝓞 L` of
`T³ + aT + b`, the valuation of `x - θ` at every prime not dividing `4a³ + 27b²` is a square. -/
theorem val_sub_root_sq (a b : ℤ) (θ : 𝓞 L) (hθ : θ ^ 3 + (a : 𝓞 L) * θ + (b : 𝓞 L) = 0)
    {x y : ℚ} (hy : y ≠ 0) (hxy : y ^ 2 = x ^ 3 + a * x + b)
    (v : HeightOneSpectrum (𝓞 L)) (hv : v ∉ bad L a b) :
    ∃ c : WithZero (Multiplicative ℤ), c ≠ 0 ∧ v.valuation L ((x : L) - (θ : L)) = c ^ 2 := by
  set w := v.valuation L with hw
  have hθL : (θ : L) ^ 3 + (a : L) * θ + (b : L) = 0 := by
    have := congrArg (algebraMap (𝓞 L) L) hθ
    simpa using this
  have hxyL : (y : L) ^ 2 = (x : L) ^ 3 + (a : L) * x + (b : L) := by
    have := congrArg (fun t : ℚ => (t : L)) hxy
    push_cast at this; exact this
  have hyL : (y : L) ≠ 0 := by exact_mod_cast hy
  have wθ : w (θ : L) ≤ 1 := val_O_le_one v θ
  have wa : w (a : L) ≤ 1 := val_int_le_one v a
  have wb : w (b : L) ≤ 1 := val_int_le_one v b
  rcases lt_or_ge 1 (w (x : L)) with hx | hx
  · -- `x` has a pole at `v`
    have hx0 : (x : L) ≠ 0 := by
      intro h; rw [h, map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
    have h1 : w ((x : L) - θ) = w x := Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt wθ hx)
    have hlin : w ((a : L) * x + b) ≤ w x := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (le_trans wb hx.le))
      rw [map_mul]; exact le_trans (mul_le_of_le_one_left' wa) le_rfl
    have hcube : w x < w ((x : L) ^ 3) := by
      rw [map_pow]; exact lt_self_pow₀ hx (by norm_num)
    have hy2 : w (y : L) ^ 2 = w (x : L) ^ 3 := by
      rw [← map_pow, hxyL, add_assoc, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hlin hcube), map_pow]
    refine ⟨w ((y : L) / x), by simp [hyL, hx0], ?_⟩
    rw [h1, map_div₀, div_pow, hy2]
    have : w (x : L) ≠ 0 := by simpa using hx0
    field_simp
  · have hle : w ((x : L) - θ) ≤ 1 := le_trans (Valuation.map_sub _ _ _) (max_le hx wθ)
    rcases eq_or_lt_of_le hle with h1 | hlt
    · exact ⟨1, one_ne_zero, by rw [h1, one_pow]⟩
    · set q : L := (θ : L) ^ 2 + x * θ + x ^ 2 + a
      have hq : ((x : L) - θ) * q = (y : L) ^ 2 := by linear_combination (-1 : L) * hxyL - hθL
      set fp : L := 3 * (θ : L) ^ 2 + a
      have hD : (((4 * a ^ 3 + 27 * b ^ 2 : ℤ)) : L) =
          (4 * (a : L) ^ 2 + 6 * a * (θ : L) ^ 2 - 9 * b * θ) * fp := by
        push_cast; linear_combination (-9 * (2 * (a : L) * θ - 3 * b)) * hθL
      have wD : w (((4 * a ^ 3 + 27 * b ^ 2 : ℤ)) : L) = 1 :=
        le_antisymm (val_int_le_one v _) (not_lt.mp hv)
      have wr : w (4 * (a : L) ^ 2 + 6 * a * (θ : L) ^ 2 - 9 * b * θ) ≤ 1 := by
        have := val_O_le_one v (4 * (a : 𝓞 L) ^ 2 + 6 * a * θ ^ 2 - 9 * b * θ)
        push_cast at this; exact this
      have wfp1 : w fp ≤ 1 := by
        have := val_O_le_one v (3 * θ ^ 2 + (a : 𝓞 L))
        push_cast at this; exact this
      have wfp : w fp = 1 := by
        refine le_antisymm wfp1 ?_
        calc (1 : WithZero (Multiplicative ℤ)) = w _ := wD.symm
          _ = w (4 * (a : L) ^ 2 + 6 * a * (θ : L) ^ 2 - 9 * b * θ) * w fp := by rw [hD, map_mul]
          _ ≤ w fp := mul_le_of_le_one_left' wr
      have wdiff : w (q - fp) < 1 := by
        have : q - fp = ((x : L) - θ) * ((x : L) + 2 * θ) := by ring
        rw [this, map_mul]
        have h2 : w ((x : L) + 2 * θ) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le hx ?_)
          have := val_O_le_one v (2 * θ)
          push_cast at this; exact this
        calc w ((x : L) - θ) * w ((x : L) + 2 * θ) ≤ w ((x : L) - θ) := mul_le_of_le_one_right' h2
          _ < 1 := hlt
      have wq : w q = 1 := by
        have : q = fp + (q - fp) := by ring
        rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [wfp]; exact wdiff), wfp]
      refine ⟨w (y : L), by simpa using hyL, ?_⟩
      rw [← map_pow, ← hq, map_mul, wq, mul_one]

lemma bad_finite (a b : ℤ) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (bad L a b).Finite := by
  have hD' : ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : 𝓞 L) ≠ 0 := by exact_mod_cast hD
  have hI : Ideal.span {((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hD'
  refine (Ideal.finite_factors hI).subset ?_
  intro v hv
  simp only [bad, Set.mem_ofPred_eq] at hv ⊢
  have : v.valuation L (algebraMap (𝓞 L) L ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : 𝓞 L)) < 1 := by
    rw [map_intCast]; exact hv
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem] at this
  rwa [Ideal.dvd_span_singleton]

/-- The class of `x - θ` lies in the Selmer group `L⟮bad, 2⟯`. -/
theorem mem_selmer (a b : ℤ) (θ : 𝓞 L) (hθ : θ ^ 3 + (a : 𝓞 L) * θ + (b : 𝓞 L) = 0)
    {x y : ℚ} (hy : y ≠ 0) (hxy : y ^ 2 = x ^ 3 + a * x + b) (hne : (x : L) - (θ : L) ≠ 0) :
    (QuotientGroup.mk (Units.mk0 ((x : L) - (θ : L)) hne) : Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) ∈
      selmerGroup (R := 𝓞 L) (K := L) (S := bad L a b) (n := 2) := by
  intro v hv
  obtain ⟨c, hc0, hc⟩ := val_sub_root_sq a b θ hθ hy hxy v hv
  obtain ⟨c', rfl⟩ := WithZero.ne_zero_iff_exists.mp hc0
  have h1 : (v.valuationOfNeZero (Units.mk0 ((x : L) - (θ : L)) hne) : WithZero (Multiplicative ℤ)) =
      ((c' ^ 2 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, hc, WithZero.coe_pow]
  have h2 := WithZero.coe_inj.mp h1
  erw [HeightOneSpectrum.valuationOfNeZeroMod, MonoidHom.comp_apply, ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := Lˣ) (N := MonoidHom.range (powMonoidHom 2))]
  change Multiplicative.ofAdd ((Int.quotientZMultiplesNatEquivZMod 2)
    ((Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 ((x : L) - (θ : L)) hne)) : ℤ) :
      ℤ ⧸ AddSubgroup.zmultiples ((2 : ℕ) : ℤ))) = 1
  rw [ofAdd_eq_one, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff, Int.mem_zmultiples_iff, h2,
    toAdd_pow]
  exact ⟨Multiplicative.toAdd c', by push_cast; ring⟩

end Val

/-- Chinese remainder for square roots modulo two coprime elements. -/
lemma sq_mod_mul {R : Type*} [CommRing R] {g h c : R} (hgh : IsCoprime g h)
    (hg : ∃ s, g ∣ s ^ 2 - c) (hh : ∃ s, h ∣ s ^ 2 - c) : ∃ s, g * h ∣ s ^ 2 - c := by
  obtain ⟨s1, hs1⟩ := hg
  obtain ⟨s2, hs2⟩ := hh
  obtain ⟨u, v, huv⟩ := hgh
  refine ⟨s1 * v * h + s2 * u * g, IsCoprime.mul_dvd ⟨u, v, huv⟩ ?_ ?_⟩
  · have e : (s1 * v * h + s2 * u * g) ^ 2 - c =
        (s1 ^ 2 - c) + g * (u * (s2 - s1) * (s1 * v * h + s2 * u * g + s1)) := by
      linear_combination (s1 * v * h + s2 * u * g + s1) * s1 * huv
    rw [e]; exact dvd_add hs1 (dvd_mul_right _ _)
  · have e : (s1 * v * h + s2 * u * g) ^ 2 - c =
        (s2 ^ 2 - c) + h * (v * (s1 - s2) * (s1 * v * h + s2 * u * g + s2)) := by
      linear_combination (s1 * v * h + s2 * u * g + s2) * s2 * huv
    rw [e]; exact dvd_add hs2 (dvd_mul_right _ _)

/-- A square modulo every monic irreducible factor of a squarefree polynomial is a square modulo it. -/
theorem sq_mod_of_factors (c p : ℚ[X]) (hp : Squarefree p)
    (hfac : ∀ g : ℚ[X], g.Monic → Irreducible g → g ∣ p → ∃ s, g ∣ s ^ 2 - c) : ∃ s, p ∣ s ^ 2 - c := by
  induction p using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd hp not_squarefree_zero
  | h1 hu => exact ⟨0, hu.dvd⟩
  | hpr i hprime =>
    rename_i q
    rcases i with _ | _ | i
    · exact ⟨0, by simp⟩
    · have hq0 : q ≠ 0 := hprime.ne_zero
      set g := q * C q.leadingCoeff⁻¹
      have hgm : g.Monic := monic_mul_leadingCoeff_inv hq0
      have hassoc : Associated q g :=
        associated_mul_unit_right q _ (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0)).isUnit)
      obtain ⟨s, hs⟩ := hfac g hgm (hassoc.irreducible hprime.irreducible) (by rw [pow_one]; exact hassoc.symm.dvd)
      exact ⟨s, by rw [pow_one]; exact hassoc.dvd.trans hs⟩
    · exfalso
      apply hprime.not_isUnit
      apply hp q
      exact ⟨q ^ i, by ring⟩
  | hcp hrel hx hy =>
    rename_i x y
    apply sq_mod_mul hrel.isCoprime
    · exact hx (hp.of_mul_left) (fun g hg hirr hgx => hfac g hg hirr (hgx.trans (dvd_mul_right _ _)))
    · exact hy (hp.of_mul_right) (fun g hg hirr hgy => hfac g hg hirr (hgy.trans (dvd_mul_left _ _)))


section Setup
variable (a b : ℤ)

/-- The monic irreducible factors of `f = X³ + aX + b` over ℚ. -/
abbrev Fac : Type := {g : ℚ[X] // g.Monic ∧ Irreducible g ∧ g ∣ cubic (a : ℚ) (b : ℚ)}

instance (g : Fac a b) : Fact (Irreducible g.1) := ⟨g.2.2.1⟩

instance : Finite (Fac a b) := by
  classical
  have hf0 : cubic (a : ℚ) (b : ℚ) ≠ 0 := (cubic_monic _ _).ne_zero
  refine Finite.of_injective (β := (UniqueFactorizationMonoid.normalizedFactors (cubic (a : ℚ) (b : ℚ))).toFinset)
    (fun g => ⟨g.1, ?_⟩) ?_
  · obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf0 g.2.2.1 g.2.2.2
    have hqm : q.Monic := by
      have hq0 : q ≠ 0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
      have := monic_normalize hq0
      rwa [UniqueFactorizationMonoid.normalize_normalized_factor q hq] at this
    rw [eq_of_monic_of_associated g.2.1 hqm hgq]
    exact Multiset.mem_toFinset.mpr hq
  · intro g h e
    exact Subtype.ext (by simpa using congrArg Subtype.val e)

/-- `f` is squarefree when `4a³ + 27b² ≠ 0`. -/
lemma cubic_squarefree (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : Squarefree (cubic (a : ℚ) (b : ℚ)) := by
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def]
  have hD' : (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2) ≠ 0 := by exact_mod_cast hD
  have hder : derivative (cubic (a : ℚ) (b : ℚ)) = C 3 * X ^ 2 + C (a : ℚ) := by
    simp only [cubic, derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X]
    simp
  refine ⟨C (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2)⁻¹ * (-9 * (C (2 * (a : ℚ)) * X - C (3 * (b : ℚ)))),
    C (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2)⁻¹ * (C (4 * (a : ℚ) ^ 2) + C (6 * (a : ℚ)) * X ^ 2 - C (9 * (b : ℚ)) * X),
    ?_⟩
  rw [hder, cubic]
  have hC : C (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2)⁻¹ * C (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD', C_1]
  rw [← hC]
  simp only [map_add, map_mul, map_pow, map_ofNat, map_sub, map_neg]
  ring

lemma root_cubic (g : Fac a b) : AdjoinRoot.root g.1 ^ 3 + (a : AdjoinRoot g.1) * AdjoinRoot.root g.1 +
    (b : AdjoinRoot g.1) = 0 := by
  have h := AdjoinRoot.mk_eq_zero.mpr g.2.2.2
  simpa [cubic, map_intCast] using h

/-- The root `θ` of a factor, as an algebraic integer. -/
lemma root_isIntegral (g : Fac a b) : IsIntegral ℤ (AdjoinRoot.root g.1) := by
  refine ⟨X ^ 3 + Polynomial.C (R := ℤ) a * X + Polynomial.C (R := ℤ) b, by monicity!, ?_⟩
  rw [eval₂_add, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_C, eval₂_X, eq_intCast,
    eq_intCast]
  exact root_cubic a b g

noncomputable def root (g : Fac a b) : 𝓞 (AdjoinRoot g.1) := ⟨AdjoinRoot.root g.1, root_isIntegral a b g⟩

lemma root_eq (g : Fac a b) :
    root a b g ^ 3 + (a : 𝓞 (AdjoinRoot g.1)) * root a b g + (b : 𝓞 (AdjoinRoot g.1)) = 0 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 (AdjoinRoot g.1)) (AdjoinRoot g.1)
  simp only [map_add, map_mul, map_pow, map_intCast, map_zero]
  have hr : algebraMap (𝓞 (AdjoinRoot g.1)) (AdjoinRoot g.1) (root a b g) = AdjoinRoot.root g.1 := rfl
  rw [hr]; exact root_cubic a b g

end Setup

section Descent
variable (a b : ℤ)

abbrev Pt := (short (a : ℚ) (b : ℚ)).toAffine.Point

noncomputable abbrev Sel (g : Fac a b) :=
  selmerGroup (R := 𝓞 (AdjoinRoot g.1)) (K := AdjoinRoot g.1) (S := bad (AdjoinRoot g.1) a b) (n := 2)

instance : Fact (0 < 2) := ⟨by norm_num⟩

lemma finite_sel (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (g : Fac a b) : Finite (Sel a b g) :=
  SelmerFinite.NumberField.finite_selmerGroup _ 2 (bad_finite a b hD)

lemma sub_root_ne (g : Fac a b) {x y : ℚ} (hy : y ≠ 0) (hxy : y ^ 2 = x ^ 3 + a * x + b) :
    (x : AdjoinRoot g.1) - ((root a b g : 𝓞 (AdjoinRoot g.1)) : AdjoinRoot g.1) ≠ 0 := by
  intro h
  have hx : (x : AdjoinRoot g.1) = AdjoinRoot.root g.1 := sub_eq_zero.mp h
  have h3 := root_cubic a b g
  rw [← hx] at h3
  have : ((y ^ 2 : ℚ) : AdjoinRoot g.1) = 0 := by
    rw [hxy]; push_cast; exact h3
  apply hy
  exact_mod_cast pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by exact_mod_cast this)

/-- The Kummer map of a point `(x, y)` with `y ≠ 0`: the classes of `x - θ` in every factor field. -/
noncomputable def kappa {x y : ℚ} (hy : y ≠ 0) (hxy : y ^ 2 = x ^ 3 + a * x + b) : ∀ g : Fac a b, Sel a b g :=
  fun g => ⟨QuotientGroup.mk (Units.mk0 _ (sub_root_ne a b g hy hxy)),
    mem_selmer a b (root a b g) (root_eq a b g) hy hxy _⟩

/-- The Kummer map on all points (`1` on `0` and on points with `y = 0`). -/
noncomputable def Phi : Pt a b → ∀ g : Fac a b, Sel a b g
  | .zero => 1
  | .some x y h => if hy : y = 0 then 1 else kappa a b hy ((short_equation_iff _ _ x y).mp h.1)

/-- **Kernel.** A point with trivial Kummer image is divisible by `2`. -/
theorem half_of_kappa_eq_one (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {x y : ℚ}
    (h : (short (a : ℚ) (b : ℚ)).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (h1 : kappa a b hy ((short_equation_iff _ _ x y).mp h.1) = 1) :
    ∃ Q : Pt a b, Q + Q = .some _ _ h := by
  have hD' : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hD
  obtain ⟨s, hs⟩ := sq_mod_of_factors (C x - X) (cubic (a : ℚ) (b : ℚ)) (cubic_squarefree a b hD)
    (fun g hgm hgirr hgd => by
      have : Fact (Irreducible g) := ⟨hgirr⟩
      let G : Fac a b := ⟨g, hgm, hgirr, hgd⟩
      have hG := congrFun h1 G
      rw [Pi.one_apply] at hG
      have hG' := congrArg Subtype.val hG
      simp only [kappa, OneMemClass.coe_one] at hG'
      rw [QuotientGroup.eq_one_iff] at hG'
      obtain ⟨w, hw⟩ := hG'
      have hw' := congrArg Units.val hw
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] at hw'
      have hr : ((root a b G : 𝓞 (AdjoinRoot g)) : AdjoinRoot g) = AdjoinRoot.root g := rfl
      rw [hr] at hw'
      obtain ⟨s, hs⟩ := AdjoinRoot.mk_surjective (g := g) (w : AdjoinRoot g)
      refine ⟨s, ?_⟩
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, hs, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, eq_ratCast]
      rw [hw']; ring)
  exact exists_half (a : ℚ) (b : ℚ) hD' h hy s hs

lemma negY_short (x y : ℚ) : (short (a : ℚ) (b : ℚ)).toAffine.negY x y = -y := by
  simp [Affine.negY, short]

/-- **Homomorphism.** If `P ≠ Q` have the same Kummer image and `P - Q = (x₃, y₃)` with `y₃ ≠ 0`, then the
Kummer image of `P - Q` is trivial. -/
theorem kappa_sub_eq_one {x1 y1 x2 y2 x3 y3 : ℚ}
    (h1 : (short (a : ℚ) (b : ℚ)).toAffine.Nonsingular x1 y1)
    (h2 : (short (a : ℚ) (b : ℚ)).toAffine.Nonsingular x2 y2)
    (h3 : (short (a : ℚ) (b : ℚ)).toAffine.Nonsingular x3 y3)
    (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0)
    (hne : (Affine.Point.some _ _ h1 : Pt a b) ≠ Affine.Point.some _ _ h2)
    (hR : (Affine.Point.some _ _ h1 : Pt a b) - Affine.Point.some _ _ h2 = Affine.Point.some _ _ h3)
    (heq : kappa a b hy1 ((short_equation_iff _ _ _ _).mp h1.1) =
      kappa a b hy2 ((short_equation_iff _ _ _ _).mp h2.1)) :
    kappa a b hy3 ((short_equation_iff _ _ _ _).mp h3.1) = 1 := by
  classical
  have hxy : ¬(x1 = x2 ∧ y1 = (short (a : ℚ) (b : ℚ)).toAffine.negY x2
      ((short (a : ℚ) (b : ℚ)).toAffine.negY x2 y2)) := by
    rintro ⟨hx, hy⟩
    rw [Affine.negY_negY] at hy
    subst hx hy
    exact hne rfl
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some hxy] at hR
  simp only [Affine.Point.some.injEq] at hR
  obtain ⟨hx3, -⟩ := hR
  funext g
  apply Subtype.ext
  simp only [kappa, Pi.one_apply, OneMemClass.coe_one]
  have heqg := congrArg Subtype.val (congrFun heq g)
  simp only [kappa] at heqg
  set L := AdjoinRoot g.1
  set θ : L := ((root a b g : 𝓞 L) : L) with hθdef
  have hθ : θ ^ 3 + algebraMap ℚ L (a : ℚ) * θ + algebraMap ℚ L (b : ℚ) = 0 := by
    rw [eq_ratCast, eq_ratCast, Rat.cast_intCast, Rat.cast_intCast]; exact root_cubic a b g
  have h2' : (short (a : ℚ) (b : ℚ)).toAffine.Equation x2 ((short (a : ℚ) (b : ℚ)).toAffine.negY x2 y2) :=
    (Affine.equation_neg _ _).mpr h2.1
  have hcol := collinear_product (B := L) (a : ℚ) (b : ℚ) θ hθ h1.1 h2' hxy
  rw [hx3] at hcol
  simp only [eq_ratCast] at hcol
  set z : L := ((short (a : ℚ) (b : ℚ)).toAffine.slope x1 x2 y1
    ((short (a : ℚ) (b : ℚ)).toAffine.negY x2 y2) : L) * (θ - (x1 : L)) + (y1 : L)
  have n1 := sub_root_ne a b g hy1 ((short_equation_iff _ _ _ _).mp h1.1)
  have n2 := sub_root_ne a b g hy2 ((short_equation_iff _ _ _ _).mp h2.1)
  have n3 := sub_root_ne a b g hy3 ((short_equation_iff _ _ _ _).mp h3.1)
  have hz : z ≠ 0 := by
    intro hz0
    have : ((x1 : L) - θ) * ((x2 : L) - θ) * ((x3 : L) - θ) = 0 := by rw [hcol, hz0]; ring
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact n1 h
      · exact n2 h
    · exact n3 h
  rw [QuotientGroup.eq_one_iff]
  rw [QuotientGroup.eq] at heqg
  obtain ⟨s, hs⟩ := heqg
  refine ⟨Units.mk0 z hz * (Units.mk0 _ n1 * s)⁻¹, ?_⟩
  have hs' := congrArg Units.val hs
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0] at hs'
  apply Units.ext
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_mk0]
  have hsv : (s : L) ≠ 0 := s.ne_zero
  have n1' : (x1 : L) - θ ≠ 0 := n1
  rw [← hθdef] at hs' ⊢
  have hx2 : (x2 : L) - θ = ((x1 : L) - θ) * (s : L) ^ 2 := by
    rw [hs', ← mul_assoc, mul_inv_cancel₀ n1', one_mul]
  rw [hx2] at hcol
  field_simp
  linear_combination (-1 : L) * hcol

lemma short_Δ : (short (a : ℚ) (b : ℚ)).Δ = -16 * (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, short]
  ring

lemma disc_ne_zero [(short (a : ℚ) (b : ℚ)).IsElliptic] : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  have h := (short (a : ℚ) (b : ℚ)).isUnit_Δ.ne_zero
  rw [short_Δ] at h
  intro h0; apply h
  have : (4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2) = 0 := by exact_mod_cast h0
  rw [this]; ring

/-- A point that is not torsion is `(x, y)` with `y ≠ 0`. -/
lemma eq_some_of_not_torsion (P : Pt a b) (hP : P ∉ AddCommGroup.torsion (Pt a b)) :
    ∃ x y, ∃ h : (short (a : ℚ) (b : ℚ)).toAffine.Nonsingular x y, P = .some _ _ h ∧ y ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd (AddSubgroup.zero_mem _) hP
  · refine ⟨x, y, h, rfl, ?_⟩
    intro hy
    apply hP
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, by norm_num, ?_⟩
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_eq (by rw [negY_short, hy, neg_zero])

/-- **Weak Mordell–Weil over ℚ** for `y² = x³ + ax + b` (`a, b ∈ ℤ`, nonzero discriminant):
`2·E(ℚ)` has finite index in `E(ℚ)`. -/
theorem weak_mordell_weil [(short (a : ℚ) (b : ℚ)).IsElliptic] :
    (nsmulAddMonoidHom (α := Pt a b) 2).range.FiniteIndex := by
  classical
  have hD := disc_ne_zero a b
  have hsel : ∀ g : Fac a b, Finite (Sel a b g) := finite_sel a b hD
  set N := (nsmulAddMonoidHom (α := Pt a b) 2).range with hN
  set T := AddCommGroup.torsion (Pt a b) with hT
  have hTfin : Finite T := Affine.finite_torsion (W := (short (a : ℚ) (b : ℚ)).toAffine)
  set H := N ⊔ T with hH
  -- the key step: equal Kummer images of non-torsion points differ by an element of `H`
  have key : ∀ P Q : Pt a b, P ∉ T → Q ∉ T → Phi a b P = Phi a b Q → P - Q ∈ H := by
    intro P Q hP hQ hPQ
    by_cases hT' : P - Q ∈ T
    · exact AddSubgroup.mem_sup_right hT'
    obtain ⟨x1, y1, h1, rfl, hy1⟩ := eq_some_of_not_torsion a b P hP
    obtain ⟨x2, y2, h2, rfl, hy2⟩ := eq_some_of_not_torsion a b Q hQ
    obtain ⟨x3, y3, h3, hR, hy3⟩ := eq_some_of_not_torsion a b _ hT'
    have hne : (Affine.Point.some _ _ h1 : Pt a b) ≠ Affine.Point.some _ _ h2 := by
      intro he; apply hT'; rw [he, sub_self]; exact AddSubgroup.zero_mem _
    have heq : kappa a b hy1 ((short_equation_iff _ _ _ _).mp h1.1) =
        kappa a b hy2 ((short_equation_iff _ _ _ _).mp h2.1) := by
      simpa [Phi, hy1, hy2] using hPQ
    have h1' := kappa_sub_eq_one a b h1 h2 h3 hy1 hy2 hy3 hne hR heq
    obtain ⟨Q', hQ'⟩ := half_of_kappa_eq_one a b hD h3 hy3 h1'
    apply AddSubgroup.mem_sup_left
    rw [hR]
    exact ⟨Q', by simp [two_nsmul, hQ']⟩
  -- `E(ℚ)/H` is finite
  have hfin : Finite (Pt a b ⧸ H) := by
    refine Finite.of_injective (fun c : Pt a b ⧸ H => if c = 0 then none else some (Phi a b c.out)) ?_
    intro c c' hcc
    have hnotT : ∀ d : Pt a b ⧸ H, d ≠ 0 → d.out ∉ T := by
      intro d hd hdT
      apply hd
      rw [← QuotientAddGroup.out_eq' d]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_sup_right hdT)
    by_cases hc : c = 0 <;> by_cases hc' : c' = 0
    · rw [hc, hc']
    · simp [hc, hc'] at hcc
    · simp [hc, hc'] at hcc
    · simp only [hc, hc', ite_false, Option.some.injEq] at hcc
      rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.out_eq' c']
      apply QuotientAddGroup.eq.mpr
      have := key _ _ (hnotT c hc) (hnotT c' hc') hcc
      have h2 : -c.out + c'.out = -(c.out - c'.out) := by abel
      rw [h2]; exact H.neg_mem this
  -- finite index of `N`
  have hHidx : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have hrel : N.relIndex H ≠ 0 := by
    rw [hH, AddSubgroup.relIndex_sup_left]
    rw [AddSubgroup.relIndex]
    exact AddSubgroup.index_ne_zero_of_finite
  refine ⟨?_⟩
  rw [← AddSubgroup.relIndex_mul_index (le_sup_left : N ≤ H)]
  exact mul_ne_zero hrel hHidx

end Descent

end KummerQ
