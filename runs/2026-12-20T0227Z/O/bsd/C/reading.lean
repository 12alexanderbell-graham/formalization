import Mathlib

/-!
Blind reading C of the Birch and Swinnerton-Dyer conjecture, from Wiles's Clay problem description
(`sources/birchswin.txt`). Only the source text and the brief were used.
-/

open Filter Topology
open scoped Classical

namespace ReaderBSDC

/-- The cubic discriminant of `y² = x³ + a x + b`, namely `-4a³ - 27b²`. The source writes ∆ for it. -/
def cubicDisc (a b : ℤ) : ℤ := -4 * a ^ 3 - 27 * b ^ 2

/-- The Weierstrass model `y² = x³ + a x + b` over ℚ, written in general Weierstrass form
with `a₁ = a₂ = a₃ = 0`, `a₄ = a`, `a₆ = b`. -/
def wmodel (a b : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (a : ℚ), a₆ := (b : ℚ) }

/-- `N_p = #{(x, y) ∈ (ℤ/p)² : y² ≡ x³ + a x + b mod p}`, affine solutions only, no point at infinity.
`Nat.card` is used so that no `Fintype` instance is needed. -/
noncomputable def Np (a b : ℤ) (p : ℕ) : ℕ :=
  Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + (a : ZMod p) * q.1 + (b : ZMod p)}

/-- `a_p = p - N_p`, an integer. -/
noncomputable def apCoeff (a b : ℤ) (p : ℕ) : ℤ := (p : ℤ) - (Np a b p : ℤ)

/-- The Euler factor `(1 - a_p p^{-s} + p^{1-2s})^{-1}` at `p`, with `s : ℂ` and complex powers. -/
noncomputable def eulerFactor (a b : ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - ((apCoeff a b p : ℤ) : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- The primes entering the incomplete product: `p ∤ 2Δ`, where `Δ = cubicDisc a b`.
Since `2 ∣ 2Δ` always, `p = 2` is always omitted. -/
def goodPrime (a b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ ((p : ℤ) ∣ 2 * cubicDisc a b)

/-- Partial Euler product over good primes `p < N`. The infinite product `L(C, s)` is defined as the
limit of these partial products as `N → ∞`, which is how the source's convergence claim is read.
This avoids the `tprod` convention for non-convergent families. -/
noncomputable def partialL (a b : ℤ) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ (Finset.range N).filter (fun p => goodPrime a b p), eulerFactor a b p s

/-- `F` is a holomorphic continuation to all of ℂ (entire) of the incomplete L-series:
`F` is differentiable on ℂ, and for `Re s > 3/2` it equals the limit of the partial Euler products. -/
def IsEntireContinuation (a b : ℤ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
    ∀ s : ℂ, (3 / 2 : ℝ) < s.re → Tendsto (fun N : ℕ => partialL a b N s) atTop (𝓝 (F s))

/-- `C(ℚ)`: affine solutions together with the point at infinity, Mathlib's `WeierstrassCurve.Affine.Point`
(with its `AddCommGroup` structure). It is defined for an elliptic curve (`IsElliptic`, i.e. `Δ` a unit). -/
abbrev CQ (W : WeierstrassCurve ℚ) [W.IsElliptic] : Type := WeierstrassCurve.Affine.Point W

/-- The rank `r` of `C(ℚ)`: `Module.finrank ℤ (C(ℚ) / C(ℚ)_tors)`. The torsion submodule is
`Submodule.torsion ℤ`. Finite generation is not assumed here: the claims also assert `Module.Finite`
of this quotient, so `finrank = 0` by junk cannot make a claim true. -/
noncomputable def mwRank (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ :=
  Module.finrank ℤ (CQ W ⧸ Submodule.torsion ℤ (CQ W))

/-- Birch and Swinnerton-Dyer, as stated in the source (page 2), for `y² = x³ + a x + b` with `a, b ∈ ℤ`.
The hypothesis `[(wmodel a b).IsElliptic]` says `Δ ≠ 0` (see the comment block below).
Both parts quantify over `F` and assert existence of the continuation, so neither is vacuous:
- the continuation exists (entire, agreeing with the Euler product on `Re s > 3/2`);
- for every such `F`, `C(ℚ)` is finitely generated, and `F` has expansion
  `c (s-1)^r + (s-1)^(r+1) g(s)` near `s = 1` with `c ≠ 0`, `g` analytic at 1, `r = rank C(ℚ)`. -/
theorem reading_bsd_rank :
    ∀ a b : ℤ, ∀ [(wmodel a b).IsElliptic],
      (∃ F : ℂ → ℂ, IsEntireContinuation a b F) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation a b F →
        Module.Finite ℤ (CQ (wmodel a b) ⧸ Submodule.torsion ℤ (CQ (wmodel a b))) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
          Filter.Eventually
            (fun s : ℂ => F s = c * (s - 1) ^ (mwRank (wmodel a b)) +
              (s - 1) ^ (mwRank (wmodel a b) + 1) * g s)
            (𝓝 (1 : ℂ)) := by
  sorry

/-- The "in particular" of the source: `L(C, 1) = 0 ⇔ C(ℚ)` is infinite, for the same `L`.
The same existence clause and universal quantifier over the continuation as in `reading_bsd_rank`. -/
theorem reading_bsd_weak :
    ∀ a b : ℤ, ∀ [(wmodel a b).IsElliptic],
      (∃ F : ℂ → ℂ, IsEntireContinuation a b F) ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation a b F →
        (F 1 = 0 ↔ Infinite (CQ (wmodel a b))) := by
  sorry

end ReaderBSDC

/-!
## Comment block: ambiguities, choices, and what the source leaves open

**Curves (quantifier).** The source takes an elliptic curve `C` over ℚ with an affine model
`y² = x³ + ax + b`, `a, b ∈ ℤ`, and the discriminant `Δ` of the cubic. I quantify over all `a b : ℤ`
with the instance `[(wmodel a b).IsElliptic]`, which is `IsUnit (Δ of wmodel)`, i.e. the curve discriminant
`-16(4a³ + 27b²)` is nonzero in ℚ. This is the same as `cubicDisc a b ≠ 0`. I used the instance binder rather
than a bare hypothesis, so that `CQ` and `mwRank` can be defined with Mathlib's instances. I did not check
which hypotheses Mathlib's `AddCommGroup` on `WeierstrassCurve.Affine.Point` needs. The file compiles.
The point at infinity is included, because `Affine.Point` has the `zero` constructor.

**Continuation.** Mathlib has no L-function of an elliptic curve (I did not look at the Mathlib
`LFunction` file, which the brief forbids; only its file name appeared in a directory listing). I
therefore state the continuation as `IsEntireContinuation`: `F : ℂ → ℂ` is `Differentiable ℂ` (entire,
as the source says "the whole complex plane") and equals the limit of the partial Euler products over good
primes `p < N` for `Re s > 3/2`. I chose the limit of partial products over `tprod` so that a divergent
family gives no junk value. Universal quantification over `F` is safe because entire functions agreeing
on the half-plane are unique by the identity theorem, so the `∀ F` clause is equivalent to a statement
about the one continuation. The `∃ F` clause ensures that the claim is not vacuous: if no continuation
existed, the `∀ F` part would be trivially true. The existence of `F` is a theorem (Wiles, Taylor–Wiles,
Breuil–Conrad–Diamond–Taylor), so the `∃` conjunct is a true statement, not an extra assumption. For the
*incomplete* L-series it also follows from the completed one, since the omitted Euler factors at bad
primes are finitely many polynomials in `p^{-s}` (or 1). I did not check that argument in detail, and it
is not needed for the statement.

**Rank.** `mwRank W = Module.finrank ℤ (C(ℚ) ⧸ torsion)`. Mordell's theorem (source: "finitely generated")
is not in Mathlib in this form as far as I know, so the junk value `finrank = 0` for an infinitely generated
module is excluded by the separate conjunct `Module.Finite ℤ (…)`. Without that conjunct, rank 0 could
come from junk. With it, the claim asserts Mordell's theorem, which is true. `Submodule.torsion ℤ` is the
torsion submodule (elements killed by some nonzero integer), as the source's `C(ℚ)_tors`.

**Order of vanishing / Taylor expansion.** I did not use `analyticOrderAt` (which is `⊤` for the zero
function, a junk case). The source's "Taylor expansion `c(s−1)^r + higher order terms` with `c ≠ 0`" is
stated as: there is `c ≠ 0` and `g` analytic at 1 with `F s = c (s−1)^r + (s−1)^(r+1) g(s)` near 1. This
excludes `F ≡ 0`: then `c + (s−1) g(s) = 0` near 1 forces `c = 0`. It also needs `r` to be the true rank,
which is the point of the `Module.Finite` conjunct.

**Euler factors and omitted primes.** The source omits `p | 2Δ`. In my statement `goodPrime` excludes
`p` with `(p : ℤ) ∣ 2 * cubicDisc a b`, so `p = 2` is always omitted, and the odd primes dividing
`Δ` are omitted. The cubic discriminant `-4a³ - 27b²` and the curve discriminant `-16(4a³+27b²)` have
the same prime divisors apart from 2, so the omitted set does not depend on which discriminant one takes.
The source says `Δ` is "the discriminant of the cubic". I used that.

**`N_p` and `a_p`.** `N_p` counts affine solutions in `ZMod p × ZMod p` with no point at infinity, as the
source says. `a_p = p − N_p` is an integer. The Euler factor is `(1 − a_p p^{-s} + p^{1−2s})^{-1}`,
with complex powers `(p : ℂ) ^ (−s)` and `(p : ℂ) ^ (1 − 2 s)`.

**Item 2 (weak form).** `F 1 = 0 ↔ Infinite C(ℚ)`. `Infinite` is the Mathlib class on the type of
points, which includes the point at infinity. The source's "in particular" is a consequence of item 1
together with "rank zero iff finite", but I state it as an independent claim as the brief asks.

**Item 3 (general Weierstrass model).** Skipped, which the brief allows. The source states the conjecture
only for the short model `y² = x³ + ax + b`. A general-form version would need a choice of integral
model and of Euler factors for it. The source does not give that choice. Every elliptic curve over ℚ has a
short integral model, but the Euler factors at omitted primes can differ between models, so the statement
would not be the source's.

**Source-open points.** The source does not say whether `F` is unique (it is, given the identity theorem)
and does not give the precise form of the continuation beyond "holomorphic continuation to the whole complex
plane". It does not say whether a nonzero `c` is required to hold for the completed or the incomplete
series. I used the incomplete series, as the source's `L(C, s)`. The refined conjecture about `L*` and
`c*` is not part of this reading.
-/
