import Mathlib

/-!
Blind reading A of target O, families 382–385 (run 2026-12-16T0027Z).
Written only from `BRIEF.md` and `sources/excerpts.tex`, plus Mathlib source for names of
general notions. Every claim is a `theorem … := sorry`.
-/

namespace ReaderBigA

open scoped NumberField

universe u

/-! ## Arithmetic definitions -/

/-- `rad m = ∏_{p ∣ m} p`, the product of the distinct prime divisors of `m`
(abc paper, introduction). `rad 1 = 1` (empty product). `rad 0 = 1` too, by the
convention `Nat.primeFactors 0 = ∅`, but it is never evaluated at `0` below. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The tower `tow₀(t) = t`, `tow_{j+1}(t) = 2^{tow_j(t)}` (abc paper, before `thm:abc`),
in `ℕ` (it is only applied to the natural number `10¹⁵ N`). -/
def tow : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => 2 ^ tow j t

/-- An abc triple: coprime positive integers `a, b, c` with `a + b = c`. Coprimality is
written as `Nat.Coprime a b`; given `a + b = c` this is equivalent to pairwise coprimality
and to `gcd(a, b, c) = 1`. -/
def IsABCTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a + b = c

/-- Quality `q(a,b,c) = log c / log rad(abc)`. For an abc triple `c ≥ 2` so `rad(abc) ≥ 2`
and the denominator is positive; no junk division occurs on the triples where it is used. -/
noncomputable def quality (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log (rad (a * b * c) : ℝ)

/-! ## 1. Beal (Beal paper, Theorem `thm:beal`) -/

/-- If `x, y, z` are positive integers and `x^i + y^j = z^k` with integers `i, j, k ≥ 3`,
then some prime divides all three of `x, y, z`. (Exponents `≥ 3` in `ℤ` are the same as
natural numbers `≥ 3`.) -/
theorem reading_beal :
    ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ∀ i j k : ℕ, 3 ≤ i → 3 ≤ j → 3 ≤ k →
        x ^ i + y ^ j = z ^ k →
          ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z := sorry

/-! ## 2. Fermat's Last Theorem (family 385) -/

/-- `x^n + y^n = z^n` has no positive integer solutions for any integer `n ≥ 3`. -/
theorem reading_flt :
    ∀ n : ℕ, 3 ≤ n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ n + y ^ n ≠ z ^ n := sorry

/-! ## 3–6. abc (abc paper, family 383) -/

/-- For every real `ε > 0` there is `K_ε` with `c ≤ K_ε · rad(abc)^{1+ε}` for all coprime
positive integers `a, b, c` with `a + b = c`. -/
theorem reading_abc_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, IsABCTriple a b c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε) := sorry

/-- For every real `ε > 0` only finitely many abc triples have `c > rad(abc)^{1+ε}`. -/
theorem reading_abc_finite :
    ∀ ε : ℝ, 0 < ε →
      {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧
        (rad (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}.Finite := sorry

/-- For every real `ε > 0` only finitely many abc triples have quality `> 1 + ε`. -/
theorem reading_abc_quality :
    ∀ ε : ℝ, 0 < ε →
      {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧
        1 + ε < quality t.1 t.2.1 t.2.2}.Finite := sorry

/-- Main Theorem `thm:abc`: with `N = 1 + ⌈1/ε⌉`, every abc triple satisfies
`c ≤ max{tow₆(10¹⁵ N), rad(abc)^{1+ε}}`. -/
theorem reading_abc_explicit :
    ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, IsABCTriple a b c →
        (c : ℝ) ≤ max ((tow 6 (10 ^ 15 * (1 + ⌈1 / ε⌉₊)) : ℕ) : ℝ)
                      ((rad (a * b * c) : ℝ) ^ (1 + ε)) := sorry

/-! ## 7–9. Schanuel (Schanuel paper, Theorem `sc`; family 382) -/

/-- `rk_ℚ z`: dimension of the `ℚ`-span of the entries of `z` (a finite-dimensional
subspace of `ℂ`, so `finrank` is its true dimension). -/
noncomputable def ratRank {m : ℕ} (z : Fin m → ℂ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The field `ℚ(z₁,…,z_m, e^{z₁},…,e^{z_m}) ⊆ ℂ`. -/
noncomputable def schanuelField {m : ℕ} (z : Fin m → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i => Complex.exp (z i)))

/-- Theorem `sc`: `trdeg_ℚ ℚ(z, e^z) ≥ rk_ℚ z`, with `Algebra.trdeg` (cardinal-valued:
supremum of cardinalities of algebraically independent subsets). -/
theorem reading_schanuel :
    ∀ (m : ℕ) (z : Fin m → ℂ),
      ((ratRank z : ℕ) : Cardinal.{0}) ≤ Algebra.trdeg ℚ (schanuelField z) := sorry

/-- The 2m numbers `z₁,…,z_m, e^{z₁},…,e^{z_m}`, indexed by `Fin m ⊕ Fin m`. -/
noncomputable def schanuelList {m : ℕ} (z : Fin m → ℂ) : Fin m ⊕ Fin m → ℂ
  | Sum.inl i => z i
  | Sum.inr i => Complex.exp (z i)

/-- Classical form: if `z₁,…,z_m` are `ℚ`-linearly independent, then at least `m` of
`z₁,…,z_m, e^{z₁},…,e^{z_m}` are algebraically independent over `ℚ`. -/
theorem reading_schanuel_classical :
    ∀ (m : ℕ) (z : Fin m → ℂ), LinearIndependent ℚ z →
      ∃ I : Finset (Fin m ⊕ Fin m), m ≤ I.card ∧
        AlgebraicIndependent ℚ (fun i : I => schanuelList z i) := sorry

/-- `e` and `π` are algebraically independent over `ℚ`. -/
theorem reading_e_pi : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := sorry

/-! ## 10–12. Riemann hypotheses (ERH paper, Theorem `r:main`; family 384) -/

/-- The Dirichlet series `∑_{𝔞 ≠ 0} (N𝔞)^{-s}` over nonzero integral ideals of `𝓞 K`,
with `N𝔞 = |𝓞_K / 𝔞|` written literally as `Nat.card (𝓞 K ⧸ 𝔞)`. Only used for
`Re s > 1`, where the family is summable (so `tsum` is the true sum, not the junk `0`). -/
noncomputable def dedekindSeries (K : Type u) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∑' 𝔞 : {I : Ideal (𝓞 K) // I ≠ ⊥}, ((Nat.card (𝓞 K ⧸ (𝔞 : Ideal (𝓞 K))) : ℂ) ^ (-s))

/-- `F` is a meromorphic continuation of `ζ_K` to the plane: meromorphic at every point of
`ℂ` and equal to the Dirichlet series on `Re s > 1`. -/
def IsDedekindZetaContinuation (K : Type u) [Field K] [NumberField K] (F : ℂ → ℂ) : Prop :=
  MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 1 < s.re → F s = dedekindSeries K s

/-- `s` is a zero of the meromorphic function `F`: its order at `s` is positive. This
excludes poles and is insensitive to the values of `F` at isolated points (which a merely
meromorphic `F` may take arbitrarily). -/
def IsZeroOf (F : ℂ → ℂ) (s : ℂ) : Prop := 0 < meromorphicOrderAt F s

/-- Theorem `r:main` (ERH): for every number field `K` (any universe), `ζ_K` has a
meromorphic continuation to the plane, and for every such continuation every zero in
`0 < Re s < 1` lies on `Re s = 1/2`. -/
theorem reading_erh :
    ∀ (K : Type u) [Field K] [NumberField K],
      (∃ F : ℂ → ℂ, IsDedekindZetaContinuation K F) ∧
      ∀ F : ℂ → ℂ, IsDedekindZetaContinuation K F →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → IsZeroOf F s → s.re = 1 / 2 := sorry

/-- Classical RH, with Mathlib's `riemannZeta` (the genuine analytic continuation on
`ℂ \ {1}`; at `s = 1` a junk finite value, outside the strip anyway). -/
theorem reading_rh :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := sorry

/-- GRH for primitive Dirichlet characters, with Mathlib's `DirichletCharacter.LFunction`
(the meromorphic continuation of `∑ χ(n) n^{-s}`, analytic except at `s = 1` for the
trivial character). The modulus-1 character is primitive and its `LFunction` is
`riemannZeta`. -/
theorem reading_grh :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
        s.re = 1 / 2 := sorry

end ReaderBigA

/-!
## Choices and ambiguities

* `rad m = ∏_{p ∈ m.primeFactors} p` (ℕ). `rad 1 = 1`. `rad 0 = 1` is a junk value but every
  use is at `abc` with `a, b, c > 0`, so `abc ≥ 2`, never `0`.
* Coprimality: `Nat.Coprime a b`. With `a + b = c`, `gcd(a,b) = 1 ⇔ gcd(a,c) = gcd(b,c) = 1
  ⇔ gcd(a,b,c) = 1`, so pairwise / triple-gcd readings agree. `0 < c` is redundant.
* `rad^{1+ε}`: `Real.rpow` of the real cast of `rad(abc) ≥ 2 > 0` (no `0^x` junk); `c` cast to ℝ.
* `reading_abc_uniform`: `K_ε : ℝ` is unrestricted in sign; any valid `K` is ≥ 1/2 > 0 anyway
  (take a=b=1,c=2: 2 ≤ K·2^{1+ε}), so no difference.
* Quality: `log c / log rad(abc)`. On an abc triple `c ≥ 2`, `rad(abc) ≥ 2` (rad = 1 would force
  `a = b = c = 1`, impossible), so `Real.log rad > 0`; no `x/0 = 0` or `log 0` junk.
* "Finitely many triples": `Set (ℕ × ℕ × ℕ)` with `Set.Finite`. `c > rad^{1+ε}` is strict.
* `thm:abc`: `N = 1 + ⌈1/ε⌉₊` (`Nat.ceil`; equal to `Int.ceil` since `1/ε > 0`). `tow` in ℕ,
  cast to ℝ; `10^15 * N` with natural multiplication. `max` in ℝ. No subtraction anywhere.
* Beal: bases and exponents in ℕ with positivity / `≥ 3` hypotheses; integer exponents `≥ 3`
  coincide with natural ones. "some prime divides all three": `∃ p, p.Prime ∧ p ∣ x ∧ …`.
* FLT: `n : ℕ`, `3 ≤ n`, positive `x, y, z`; written directly (no Mathlib FLT definitions).
* Transcendence degree: `Algebra.trdeg ℚ ↥(schanuelField z) : Cardinal.{0}`, the supremum of the
  cardinalities of algebraically independent subsets. It is a genuine cardinal (not truncated
  to ℕ, no "0 if infinite" convention); here it is ≤ 2m anyway. The field is
  `IntermediateField.adjoin ℚ (range z ∪ range (exp ∘ z))`, a subfield of ℂ, so trdeg of the
  field over ℚ is the trdeg of the generated field as in the source.
* `rk_ℚ z = Module.finrank ℚ (Submodule.span ℚ (range z))`. The span of a finite set is
  finite-dimensional, so `finrank` (0 on infinite-dimensional spaces) gives the true dimension.
  Compared to trdeg after the cast ℕ → Cardinal.
* Schanuel classical: "at least m of the 2m numbers are algebraically independent" read as: a set
  `I` of at least `m` indices in `Fin m ⊕ Fin m` (inl = z_i, inr = e^{z_i}) whose subfamily is
  `AlgebraicIndependent ℚ` (which forces the chosen values to be distinct). Counting indices vs.
  distinct values coincides because algebraic independence forces injectivity.
* e and π: `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]` in ℝ (equivalent to the same in ℂ,
  since ℝ → ℂ is an injective ℚ-algebra map).
* ζ_K: Mathlib's `NumberField.dedekindZeta` is only an `LSeries` (junk `0` for `Re s ≤ 1`),
  so it is NOT used. I define the Dirichlet series myself as a `tsum` over nonzero ideals of
  `𝓞 K` with `N𝔞 = Nat.card (𝓞 K ⧸ 𝔞)` (literally `|𝓞_K/𝔞|`; finite for `𝔞 ≠ ⊥`, so the
  `Nat.card`-of-infinite = 0 junk never occurs). The series is only consulted on `Re s > 1`,
  where it converges absolutely, so the `tsum` junk value is never reached.
  Continuation: I quantify over every `F : ℂ → ℂ` meromorphic on all of ℂ that agrees with the
  series on `Re s > 1`, and conjoin the existence of one (Hecke). Uniqueness: ℂ is connected,
  so two such `F` agree off a discrete set and have the same `meromorphicOrderAt` everywhere;
  hence the universal statement is about the one true ζ_K, and the existence conjunct prevents
  vacuity. (Mathlib's meromorphic functions may take arbitrary values at isolated points,
  so "zero" cannot be `F s = 0`: a universally quantified `F` could be altered at one point;
  that would make the claim false, not easier, but it would misstate it.)
  "Zero of ζ_K at s": `0 < meromorphicOrderAt F s`, which excludes poles (negative order);
  order `⊤` (F locally zero) is impossible since F agrees with a nonvanishing series on an
  open half-plane. Inside the strip ζ_K has no poles anyway (only pole s = 1).
* Number fields: `K : Type u` with `[Field K] [NumberField K]`, universe-polymorphic theorem;
  every number field, in every universe. Number field = characteristic 0 and finite over ℚ.
* RH: Mathlib's `riemannZeta` equals the Dirichlet series for `Re s > 1` and is the analytic
  continuation on `ℂ \ {1}`; at `s = 1` it has the junk value `(γ - log 4π)/2 ≠ 0`, outside the
  open strip, so it does not matter. A zero is `riemannZeta s = 0` (genuine analytic values).
* GRH: Mathlib's `DirichletCharacter.LFunction χ` (not `LSeries`, which is junk `0` for
  `Re s ≤ 1`). For `χ ≠ 1` it is entire; for the trivial character it has a pole at `s = 1`
  only (with a junk finite value there), outside the open strip. Modulus `N ≥ 1` via
  `[NeZero N]`. Primitive = `χ.IsPrimitive` (conductor = modulus). The modulus-1 character is
  primitive and gives RH again. Imprimitive characters are excluded (their L-functions differ
  from the primitive one by finitely many Euler factors with zeros on Re s = 0, so including
  them would also be fine, but the source says primitive).
* Left open by the source: the ERH paper's "zero" for a meromorphic function (taken as
  positive order); whether "every number field" means up to isomorphism (universe-polymorphic
  quantification covers all); Theorem `sc` is for each fixed `m` (quantified over all `m`).
-/
