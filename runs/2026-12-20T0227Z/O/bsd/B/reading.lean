import Mathlib

open Complex Filter Topology

namespace ReaderBSDB

/-- The short Weierstrass curve y² = x³ + a x + b over ℚ. -/
def curve (a b : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, (a : ℚ), (b : ℚ)⟩

/-- Minus the discriminant of the cubic x³+ax+b, i.e. 4a³+27b² (an integer). The curve's own
discriminant is -16 times this, the cubic's is its negative; all have the same prime divisors
once 2 is added, so `p ∣ 2 * disc` is the source's `p ∣ 2Δ`. -/
def disc (a b : ℤ) : ℤ := 4 * a ^ 3 + 27 * b ^ 2

lemma isElliptic_curve (a b : ℤ) (h : disc a b ≠ 0) : (curve a b).IsElliptic := by
  refine ⟨?_⟩
  have : (curve a b).Δ = -16 * ((disc a b : ℤ) : ℚ) := by
    simp [curve, disc, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [this]
  exact (Ne.isUnit (mul_ne_zero (by norm_num) (by exact_mod_cast h)))

/-- C(ℚ): Mathlib's `Affine.Point` (affine nonsingular points plus the point at infinity), as an
additive group. -/
abbrev Pts (a b : ℤ) (h : disc a b ≠ 0) : Type :=
  haveI := isElliptic_curve a b h
  (curve a b).toAffine.Point

noncomputable instance (a b : ℤ) (h : disc a b ≠ 0) : AddCommGroup (Pts a b h) :=
  haveI := isElliptic_curve a b h
  inferInstanceAs (AddCommGroup (curve a b).toAffine.Point)

/-- rank C(ℚ) as the cardinal `Module.rank ℤ` (no junk if C(ℚ) were not finitely generated). -/
noncomputable def rank (a b : ℤ) (h : disc a b ≠ 0) : Cardinal :=
  Module.rank ℤ (Pts a b h)

/-- N_p: affine solutions (x,y) ∈ (ZMod p)² of y² = x³ + a x + b. -/
noncomputable def Np (a b : ℤ) (p : ℕ) : ℕ :=
  Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (a : ZMod p) * xy.1 + (b : ZMod p)}

/-- a_p = p - N_p. -/
noncomputable def ap (a b : ℤ) (p : ℕ) : ℤ := (p : ℤ) - (Np a b p : ℤ)

/-- Euler factor (1 - a_p p^{-s} + p^{1-2s})^{-1}. -/
noncomputable def eulerFactor (a b : ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (ap a b p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- Primes not dividing 2Δ. -/
def GoodPrimes (a b : ℤ) : Type := {p : ℕ // p.Prime ∧ ¬ (p : ℤ) ∣ 2 * disc a b}

/-- The incomplete L-series as an Euler product (meaningful for Re s > 3/2, where it converges
absolutely; elsewhere `tprod` may be junk, so it is only ever used on that half-plane). -/
noncomputable def Lprod (a b : ℤ) (s : ℂ) : ℂ :=
  ∏' p : GoodPrimes a b, eulerFactor a b p.1 s

/-- `F` is a holomorphic continuation of L(C,s): entire and equal to the Euler product on
Re s > 3/2. Unique by the identity theorem. -/
def IsContinuation (a b : ℤ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 3 / 2 < s.re → F s = Lprod a b s

/-- Taylor expansion at 1 of the form c (s-1)^r + higher order, c ≠ 0: there is an analytic G
near 1 with G 1 = c ≠ 0 and F(s) = (s-1)^r G(s) near 1. -/
def LeadingTerm (F : ℂ → ℂ) (r : ℕ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ ∀ᶠ s in 𝓝 (1 : ℂ), F s = (s - 1) ^ r * G s

/-- The Birch and Swinnerton-Dyer conjecture (source p. 2). Part 1: a continuation exists
(a theorem of Wiles et al., stated so the claim is not vacuous). Part 2: for every continuation
(unique anyway), the leading term at 1 has order r = rank C(ℚ) with nonzero coefficient. -/
theorem reading_bsd_rank (a b : ℤ) (h : disc a b ≠ 0) :
    (∃ F, IsContinuation a b F) ∧
    ∀ F, IsContinuation a b F → ∃ r : ℕ, rank a b h = (r : Cardinal) ∧ LeadingTerm F r := sorry

/-- "In particular": L(C,1) = 0 ⇔ C(ℚ) infinite. -/
theorem reading_bsd_weak (a b : ℤ) (h : disc a b ≠ 0) :
    (∃ F, IsContinuation a b F) ∧
    ∀ F, IsContinuation a b F → (F 1 = 0 ↔ Infinite (Pts a b h)) := sorry

end ReaderBSDB

/-
AMBIGUITIES AND CHOICES

* Continuation: Mathlib has none. I quantify over every entire F agreeing with the Euler product
  on Re s > 3/2, AND assert one exists (conjunct 1). Since the half-plane is connected with
  accumulation points, an entire F is unique (identity theorem), so "∀ F" is not weaker than the
  intended claim; the existence conjunct prevents vacuity (and is the true theorem of
  Wiles/Taylor–Wiles/BCDT). Without it ∀F would be vacuous if none existed. Entire (not merely
  analytic near the half-plane) is what the source says ("whole complex plane").
* Junk: Lprod uses tprod, which is 1 if not multipliable; irrelevant since only Re s > 3/2 is used,
  where the product converges (Hasse bound |a_p| ≤ 2√p). The tprod is unconditional convergence;
  absolute convergence implies it. Euler factors are inverses in ℂ; the denominator is nonzero on
  Re s > 1/2 so no 0⁻¹ junk there.
* Order of vanishing: expressed via LeadingTerm (G analytic, G 1 ≠ 0), so F ≡ 0 is impossible
  (it would need G 1 ≠ 0 and G = 0 near 1... F=0=(s-1)^r G forces G=0 near 1, contradicting
  G 1 ≠ 0). I do not use analyticOrderAt (which is ⊤ for 0).
* Rank: `Module.rank ℤ` of C(ℚ) as a Cardinal, claim says it equals a natural r. Mordell–Weil is
  not (to my knowledge) in Mathlib, so finrank could be 0 by junk for non-f.g.; the cardinal
  rank avoids this (equals r for ℤ^r ⊕ finite, and ≥ℵ0 if not f.g. of infinite rank).
  Torsion has rank 0 over ℤ, so this is the usual rank.
* C(ℚ): Mathlib `Affine.Point` (nonsingular points + ∞); for a nonzero discriminant all affine
  points are nonsingular. The group law is Mathlib's AddCommGroup (needs IsElliptic, proved from
  disc ≠ 0; I wrapped it in `Pts` since the instance is not global).
* N_p counts affine solutions in ZMod p × ZMod p, no point at infinity (as source). For p=2
  excluded anyway. Nat.card of the finite set is the actual count.
* Omitted primes: p ∣ 2Δ where I use disc = 4a³+27b² (Δ_curve = -16·disc, Δ_cubic = -disc);
  p | 2Δ is the same condition for all three, so the choice does not matter. Divisibility in ℤ.
* Curves: all a,b ∈ ℤ with disc ≠ 0 (no minimality; the Euler product is not isomorphism
  invariant at omitted primes). Item 3 (general Weierstrass model, minimal model) not done.
  Remark: changing the finite set of omitted primes multiplies L by finitely many Euler
  factors, which are nonzero at s=1 only if the factor 1 - a_p p^{-1} + p^{-1} ≠ 0; for bad p
  this factor is (1 - ε/p) or 1, nonzero (ε ∈ {0,±1}) and for good p, a_p ≤ 2√p < p+1 for
  p ≥ 5... so the order at 1 does not depend on the omitted set, but I did not formalize this.
* Source leaves open: the meaning of "higher order terms" (taken as analytic G), c real/complex
  (complex), and whether "rank" is a cardinal or integer (Mordell's theorem makes it an integer).
-/
