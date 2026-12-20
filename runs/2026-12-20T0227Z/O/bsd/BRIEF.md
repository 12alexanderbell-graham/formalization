# Blind reading brief: target O, OpenAI release update of 2026-12-19 (rev 25d68c071): the BSD challenge

Committed before any reader runs and before this run has seen any frozen statement of the update (run
2026-12-20T0227Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

**Source.** The release added comparator challenges named `BSD`, `FunctionFieldBSD`, `ShaAV`, `ShaFiniteness` and
`TateDivisorsSurface` (file names only; the session does not read the release's files, STATE open question 1). The
claim a challenge named `BSD` makes is the Birch and Swinnerton-Dyer conjecture, and its standard statement is the
Clay Mathematics Institute's official problem description: A. Wiles, "The Birch and Swinnerton-Dyer conjecture"
(`sources/birchswin.txt`, the text of `sources/birchswin.pdf`, claymath.org/wp-content/uploads/2022/05/birchswin.pdf,
fetched 2026-12-20). Read only this brief and that file.

You have NOT seen, and must not look for, any Lean formalization of BSD: not OpenAI's release, not any file under
`/home/claude/ext/` except the Mathlib sources named below, not `runs/` other than your own folder, not Mathlib files
whose name contains `BSD`, `Birch`, `Sha`, `TateShafarevich` or `LFunction` of an elliptic curve (if any exist). You
may read Mathlib's source at `/home/claude/ext/pin/.lake/packages/mathlib` (the Mathlib of OpenAI's pin) for names of
general notions: `WeierstrassCurve`, `WeierstrassCurve.IsElliptic`, `WeierstrassCurve.Affine.Point` (and its
`AddCommGroup`), `WeierstrassCurve.Δ`, `Module.rank`, `Module.finrank`, `Nat.Prime`, `ZMod`, `Finset.card`, `Fintype`,
`LSeries`, `tprod`/`tsum`, `AnalyticAt`, `AnalyticOnNhd`, `Differentiable`, `meromorphicOrderAt`/`analyticOrderAt`
(or `AnalyticAt.order`), `Polynomial`. No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-20T0227Z/O/bsd/<your letter>/reading.lean`, inside
`namespace ReaderBSD<your letter>` (`ReaderBSDA`, `ReaderBSDB`, `ReaderBSDC`), with every definition the claims need
written by you from the source and the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_bsd_rank`: the Conjecture (Birch and Swinnerton-Dyer) as the source states it on page 2: for every
   elliptic curve C over ℚ, given by y² = x³ + ax + b with a, b ∈ ℤ and nonzero discriminant, the Taylor expansion of
   L(C, s) at s = 1 is c(s − 1)^r + higher order terms with c ≠ 0 and r = rank C(ℚ). Here L(C, s) is the source's
   incomplete L-series ∏_{p ∤ 2Δ} (1 − a_p p^{-s} + p^{1−2s})^{-1}, a_p = p − N_p, N_p = #{(x, y) mod p :
   y² ≡ x³ + ax + b}, which converges for Re s > 3/2, and "L(C, s) at s = 1" means its holomorphic continuation to
   ℂ (proved by Wiles, Taylor–Wiles, Breuil–Conrad–Diamond–Taylor; not in Mathlib). You must say in Lean what the
   continuation is, since Mathlib has none: e.g. quantify over every entire (or analytic on a connected open set
   containing 1 and the half-plane) function agreeing with the product on Re s > 3/2, or assert that one exists with
   the property, or state both. Say which, and why your choice neither weakens nor trivializes the claim (watch junk
   values: `tprod`/`tsum` of a non-convergent family is 1 or 0 by convention; an order of vanishing of the zero
   function is ⊤; a function analytic only near the half-plane is not unique at 1).
2. `reading_bsd_weak`: the source's "in particular": L(C, 1) = 0 ⇔ C(ℚ) is infinite (same L).
3. `reading_bsd_minimal_model` (optional, if your item 1 fixes a short Weierstrass model): the same statement for every
   elliptic curve over ℚ in general Weierstrass form (a₁, a₂, a₃, a₄, a₆ ∈ ℚ, Δ ≠ 0), with L defined from an integral
   model; say whether this differs from item 1 (every elliptic curve over ℚ has a short model with a, b ∈ ℤ; the
   Euler factors at the omitted primes are nonzero at s = 1, or not?).

Definitions you must fix and justify: C(ℚ) (projective points, i.e. affine solutions plus the point at infinity;
Mathlib's `WeierstrassCurve.Affine.Point`), its rank (a cardinal `Module.rank ℤ`, `Module.finrank ℤ` of the quotient
by torsion, or `Module.finrank ℚ (ℚ ⊗[ℤ] C(ℚ))`; `finrank` is 0 for a module that is not finite: is C(ℚ) shown
finitely generated anywhere in Mathlib? if not, could your rank be 0 by junk?), N_p (affine solutions in ZMod p,
without the point at infinity, as the source says), which primes are omitted (p | 2Δ, with Δ the discriminant of the
cubic or of the curve: say which and whether it matters), the order of vanishing at 1 (ℕ∞-valued; what if the
function is identically zero), and the quantifier over curves (all a, b ∈ ℤ with Δ ≠ 0).

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/ext/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake
env lean -DautoImplicit=false <absolute path of your file>` (`sorry` only in the claim theorems; use a timeout of at
least 10 minutes; if `/home/claude/ext/pin/.lake/packages/mathlib/.lake/build` does not exist yet, wait a few minutes
and retry). No git commands. Reply with the file path, one line per theorem, and one line each saying how L(C, s),
its continuation, the rank and the order of vanishing are built.
