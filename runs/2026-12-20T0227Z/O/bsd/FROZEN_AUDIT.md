# O176: first reading of two frozen statements (run 2026-12-20T0227Z)

Read AFTER the blind readings were committed (d1c5c12). Source of the text: our own CI's build of the challenge
modules alone (statement-probe lines O-bsd-stmt, O-shafin-stmt, run 50573593384; `fetch_build.sh`, `#print` at the
pin), printed verbatim in `frozen_bsd_print.txt` and `frozen_shafin_print.txt`. Not a replay: these lines check
nothing about the proofs. This is the main session's reading (one reader, not blind); it is a plan for closures and
referees, not a verdict.

## `ComparatorChallenges.BSD`: `WeierstrassCurve.Affine.Rat.weakBSD`

    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L, (Meromorphic L ∧ ∀ s, 3/2 < s.re → L s = E.LSeries s) ∧
           meromorphicOrderAt L 1 = ↑(Module.finrank ℤ E.Point)

with `E.LSeries` Mathlib's (`AlgebraicGeometry/EllipticCurve/LFunction.lean` at d13f23b): `LSeries` of the
`ArithmeticFunction` built as the Euler product over all primes of the local factors of a minimal model at each
place (good: 1 − a_p T + p T², a_p = p + 1 − #E(F_p); split / nonsplit multiplicative: 1 ∓ T; additive: 1).
The challenge defines only `HasseWeil.HasMeromorphicContinuation` and `NumberField.WeakBSD`.

What it says, in words: for every elliptic curve over ℚ in general Weierstrass form, the complete Hasse–Weil
L-series has a meromorphic continuation to ℂ whose order at s = 1 is the ℤ-rank of E(ℚ). That is the rank part of
BSD, which is the Conjecture of Clay's official description (page 2); "weak" means not the refined formula of
Remark 1 (Sha, regulator, periods, Tamagawa numbers), which no challenge of the update states.

Checks, one by one:
- **Not trivial.** The order is that of any meromorphic L agreeing with `E.LSeries` on Re s > 3/2 (two meromorphic
  functions on ℂ agreeing on an open set have the same order everywhere), so `∃ L` picks nothing. An L that is 0
  near 1 has order ⊤, never a natural number, so a junk-zero L-series would make the statement false, not true.
- **Junk in `LSeries`.** Mathlib's `LSeries` is 0 where the series is not summable; it is used only on
  Re s > 3/2, where it converges absolutely by Hasse's bound (true, not in Mathlib). Nothing is read at s = 1.
- **Junk in the rank.** `Module.finrank ℤ E.Point` is 0 when E(ℚ) has infinite rank; Mordell's theorem (true, not
  in Mathlib) excludes that, so the statement means what it says; a closure to readers A/B (cardinal rank) needs
  Mordell–Weil or the library's own proof of it.
- **Model and Euler factors.** Readers used the incomplete product over p ∤ 2Δ of a short model; the frozen
  statement the complete minimal-model L-series. They differ by finitely many Euler factors, each entire and
  nonzero at s = 1 (a good factor there is #E(F_p)/p > 0, the point at infinity counting; 1 ∓ 1/p ≠ 0), hence
  nonzero near 1, so the order at 1 is the same, with no Hasse bound: a Lean fact to prove in the closure.
- **Continuation.** The frozen statement asserts a meromorphic continuation only; the readers asserted an entire
  one (holomorphy is a theorem, modularity, and not part of BSD's content). So frozen ⇒ reading needs the entire
  continuation as an extra input (the library's, if it proves modularity, or a named hypothesis), and
  reading ⇒ frozen needs Mathlib's `LSeries` to equal the Euler product on Re s > 3/2 (summability there is Hasse's
  bound; on Re s > 2 the trivial bound |a_p| ≤ p suffices, and the identity theorem carries the rest).
- Verdict of this reading: **the statement matches Clay's Conjecture (rank form), for every elliptic curve over ℚ**;
  to be confirmed by closures of readers A, B, C and by the replay. If the replay passes (match, standard axioms,
  two kernels), the rank part of BSD over ℚ is machine-checked: message Alexander (L.2) at once.

## `ComparatorChallenges.ShaFiniteness`: `WeierstrassCurve.Affine.Rat.finite_tateShafarevich`

    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite ↥E.tateShafarevich

    E.tateShafarevich = Sha_∞ ⊓ Sha_fin,  Sha_f = ⨅ v, ker (H¹(G_K, A) → H¹(G_{f v}, res A)),
    A = E(K̄) (`galoisRepresentation`, discrete topology), H¹ Mathlib's continuous cohomology,
    v over infinite places (completion) and over height-one primes (`adicCompletion`).

The local condition restricts the class to the decomposition group G_{K_v} = Gal(K̄_v/K_v) **with coefficients
E(K̄)**, not E(K̄_v): the standard Sha is the kernel of H¹(K, E) → ∏_v H¹(K_v, E) with H¹(K_v, E) =
H¹(G_{K_v}, E(K̄_v)). OpenAI's group is contained in the standard one, and they are equal iff, at every v,
H¹(G_{K_v}, E(K̄)) → H¹(G_{K_v}, E(K̄_v)) is injective. Argument here (plain words, not in Lean): Q = E(K̄_v)/E(K̄) is
uniquely divisible (E(K̄_v) is divisible; an n-th root of a point of E(K̄) is algebraic over K), so H¹(G_{K_v}, Q) = 0
and the kernel of that map is coker(E(K_v) → Q^{G_{K_v}}), a torsion group. Whether it is zero is **not settled**
by this run. If it is not zero for some curve and place, `Finite E.tateShafarevich` could be weaker than finiteness
of Sha (finiteness of a subgroup). Open judgment link, first for the next run: a referee from a different model
shown only the two definitions; then a Lean proof of injectivity (or of the gap) if the referee calls it standard.
Also to check: non-vacuity (a curve whose group is provably nontrivial in this definition, e.g. a 2-torsion class
by descent, would show the definition is not degenerate); `ShaAV` presumably shares the shape (not read yet).

**Referee (Sonnet, shown only the two definitions; `referee/REFEREE_SHA.md`): "VERDICT: EQUAL (proved)".** The kernel
V/I (V = Q^{G_v}, I the image of E(K_v)) is torsion and V is a ℚ-vector space; I is divisible (finite v: E(K_v) =
U + H with U ≅ ℤ_p^d open and H = E(K_v ∩ K̄) dense, so for u ∈ U the open coset u + pU meets H and u ∈ pU + (U ∩ H);
real v: the identity component; complex v: G_v trivial), hence a ℚ-subspace, so V/I is torsion and torsion-free,
i.e. 0. Checked by the main session step by step (the finite-place divisibility argument above is its own check).
So OpenAI's Sha equals the standard Sha: the local-coefficient difference is a choice of definition, not a weaker
statement. Status: settled in plain words by one referee plus the main session; not in Lean.
