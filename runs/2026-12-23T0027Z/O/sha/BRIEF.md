# Blind reading brief: target O, OpenAI release update of 2026-12-19 (rev 25d68c071): the ShaFiniteness challenge

Committed before any reader runs (run 2026-12-23T0027Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
The session that wrote this brief has seen the frozen statement (runs of 2026-12-20); this brief therefore gives
only the claim's name and the standard textbook definition in its usual notation, and makes no choice for you.

**Claim.** The release has a comparator challenge named `ShaFiniteness`, for elliptic curves over ℚ. The claim is:
*for every elliptic curve E over ℚ, the Tate–Shafarevich group Ш(E/ℚ) is finite.* (Clay's BSD description,
`runs/2026-12-20T0227Z/O/bsd/source/birchswin.txt` lines 60–95, mentions Ш(E/ℚ) and its conjectured finiteness;
you may read that file.)

**Standard definition (textbook notation; e.g. Silverman, The Arithmetic of Elliptic Curves, §X.4):**

    Ш(E/ℚ) = ker( H¹(ℚ, E) → ∏_v H¹(ℚ_v, E) ),

where v runs over all places of ℚ (the real place and every prime p), ℚ_v is the completion of ℚ at v (ℝ, or ℚ_p),
and for a field F of characteristic 0, H¹(F, E) = H¹(Gal(F̄/F), E(F̄)) is the first continuous (profinite, Krull
topology, E(F̄) discrete) Galois cohomology group of the points of E over an algebraic closure F̄ of F; the map is the
one induced by an embedding ℚ̄ → ℚ̄_v (restriction of cocycles along Gal(ℚ̄_v/ℚ_v) → Gal(ℚ̄/ℚ), composed with
E(ℚ̄) → E(ℚ̄_v)). "Elliptic curve over ℚ": a Weierstrass curve with rational coefficients and nonzero discriminant.

You have NOT seen, and must not look for, any Lean formalization of Ш: not OpenAI's release, not any file under
`/home/claude/ext/` except Mathlib's sources, not `runs/` other than your own folder and the Clay text above, no web.
You may read Mathlib at `/home/claude/ext/pin/.lake/packages/mathlib` (the Mathlib of OpenAI's pin) for general
notions: `WeierstrassCurve`, `WeierstrassCurve.IsElliptic`, `WeierstrassCurve.Affine.Point` (its `AddCommGroup`,
`WeierstrassCurve.Affine.Point.map`, `WeierstrassCurve.baseChange`), `AlgebraicClosure`, `Field.absoluteGaloisGroup`
(and `.map`, `.mapOfAlgebra`), `krullTopology`, `Padic` (`ℚ_[p]`), `Real`, `NumberField.InfinitePlace`,
`IsDedekindDomain.HeightOneSpectrum`, `adicCompletion`, group cohomology (`groupCohomology`, `TopRep`,
`continuousCohomology`, or your own cocycles). Do not open Mathlib files whose name contains `Sha`, `Selmer`,
`TateShafarevich` or `BSD` (if any exist).

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-23T0027Z/O/sha/<your letter>/reading.lean`, inside
`namespace ReaderSha<your letter>` (`ReaderShaA`, `ReaderShaB`, `ReaderShaC`), with every definition the claim needs
written by you from the definition above, and the claim as `theorem reading_sha_finite : … := sorry`, as literally
as possible (quantified over every elliptic curve over ℚ). Fix and justify, in a comment block below the code:
- the group H¹: continuous cocycles modulo coboundaries, or Mathlib's cohomology (say which; if you write your own,
  require continuity for the Krull topology and the discrete topology on points);
- the local fields ℚ_v (which Lean types for the real place and for each p) and the local points E(ℚ̄_v);
- how Gal(ℚ̄_v/ℚ_v) maps to Gal(ℚ̄/ℚ) and how E(ℚ̄) maps to E(ℚ̄_v), and whether your Ш depends on the choice of
  embedding;
- the quantifier over curves (general Weierstrass form, or short form, with Δ ≠ 0) and why it matches the claim;
- junk values: `Finite` of a type that is accidentally a subsingleton, a product or kernel that is trivially the
  whole group, an empty index set of places. Say why your Ш cannot be trivially finite.

Check names and arities in Mathlib's source. Check the file compiles: `cd /home/claude/ext/pin && export
PATH=$HOME/.elan/bin:$PATH && timeout 1500 lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorem; if `/home/claude/ext/pin/.lake/packages/mathlib/.lake/build` is not complete yet,
wait a few minutes and retry). No git commands. Reply with the file path, the theorem's statement, and one line each
for H¹, the local fields, the maps, and the quantifier.
