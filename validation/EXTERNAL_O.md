# External test, target O: the rest of OpenAI's 6 October release (github.com/openai/math)

PROMPT, queue after target R. Release pin 3344da59991ed94f9ba711217b29c1d760badfa6 (Lean 4.34.1, Mathlib
d13f23b). 425 comparator challenges (`lean/ComparatorChallenges/*.json`). Order: smallest challenge file
first; target S families skipped. Blind: no review, forum thread, blog or analysis of a family is read
before its verdict is committed. Readers: three models (Opus, Sonnet, Haiku) per family (item 2).

## Running table

| # | family (challenge) | verdict | finding |
|---|---|---|---|
| O1 | The Quasi-Riemann Hypothesis (`QuasiRiemannHypothesis`, `DirichletSevenEighths`, `HeckeSevenEighths`) | **NOT DONE** (statement: ζ and Dirichlet parts closed; Hecke part open; proofs of `DirichletSevenEighths` and `HeckeSevenEighths` PASSED with the dependency patches (nanoda 125,027 / 124,996 declarations), leanchecker running; `QuasiRiemannHypothesis` replay pending) | **1248Z: disclosed** (CONTENTS 003: "A companion gives a different proof of the zero-free half-plane Re s > 11/12"; the Lean states the stronger 7/8) — not a finding. the two manuscripts state different theorems (7/8 on 30 Sep, 11/12 on 5 Oct); the Lean states 7/8 |
| O2 | Catalan's constant is irrational (`Catalan`) | **NOT DONE** (statement DONE: 7/7; replay with OpenAI's dependency patch PASSED: match, axioms, nanoda 88,413 declarations, coverage COMPLETE (run 45973479628); leanchecker pending) | none at statement level; the L(2, χ₋₄) form proved equal to the frozen series in Lean |
| O3 | Kaplansky direct finiteness, characteristic two (`KaplanskyFinitelyPresented`; second challenge `KaplanskyDirectFiniteness`, the f.g. form, replay line O-kaplansky2-fg) | **NOT DONE** (Theorem 1.1 closed 3/3; replay PASSED: match, axioms, nanoda 82,359 declarations, leanchecker 3 of 4 shards OK, 4th running) | **1248Z: reclassified.** Gottschalk's conjecture *is* refuted in the family's Lean: `OddKaplansky` (same scope document `docs/197.md`) states an injective, non-surjective cellular automaton; only the char-2 paper's own corollary for its G is unstated (scope document silent: undisclosed, minor). **New finding (index, undisclosed):** CONTENTS item 197 and the title of `docs/197.md` present "a finitely presented torsion-free nonsofic group whose group algebra over 𝔽₂ is not directly finite … even without torsion" under the Lean link; none of the family's four Lean statements says torsion-free or 𝔽₂ — `KaplanskyFinitelyPresented.lean:10` asserts an element of odd prime order, the field is any finite field of characteristic 2, and the torsion-free paper (4 Oct) is not among the document's papers. the manuscript's Gottschalk (surjunctivity) consequence, stated as proved, has no Lean statement in this family |
| O4 | The Euclidean plane is not five-colorable (`EuclideanFiveColor` + `PlaneColoring`) | **NOT DONE** (statement DONE: 9/9 closed with the family's two frozen statements; replays PASSED for both: `no_proper_five_coloring` nanoda 82,222 declarations, `properColoring_seven` nanoda 18,649, coverage COMPLETE on O-plane7; leanchecker shards running) | none: χ ≤ 7 (Isbell, cited by the manuscript) is the family's second challenge `properColoring_seven`; the first record of this row (χ ≤ 7 uncovered) was corrected the same run |
| O5 | The additive indecomposability of the primes (`OstmannPrimes`) | **NOT DONE** (statement DONE: 7/7; replay with the dependency patches PASSED: match, axioms, nanoda 148,846 declarations, coverage COMPLETE; leanchecker queued; second challenge `OstmannComplete` dispatched) | none at statement level |
| O6 | A power saving for square-difference-free sets (`SquareDifference`) | **NOT DONE** (statement DONE: 6/6 closed; match and axioms PASSED, closures' axioms standard; nanoda crashed on a stack overflow (ours: its threads' 32 MiB default), re-dispatched with 1 GiB) | none at statement level; the frozen `C` is unconstrained and `c` is not bounded by 1, as in the source (readers B, C note c > 1 would make it false, so the theorem forces c ≤ 1) |
| O7 | A complete local domain without a small Cohen–Macaulay module (`SurfaceConeCandidateSupport`) | **NOT DONE** (0/9 readings closable; the frozen statement's proof PASSED: match, axioms, nanoda 63,751 declarations; readings do not elaborate under OpenAI's Mathlib pin (no `IsLocalRing.depth`)) | **1248Z: disclosed** (`docs/195.md`: "verifies only the ring-theoretic candidate … does not assert the absence of small Cohen–Macaulay modules") — a disclosed scope limit, not a mismatch; the fact below stands, the word finding does not. **the family's only Lean statement does not state the claim**: it asserts that *some* complete Noetherian normal local domain of dimension 3 with residue field ℂ exists — any such ring (e.g. ℂ⟦x, y, z⟧) satisfies it — and says nothing about small Cohen–Macaulay modules; the manuscript's Theorem 1.1 and its disproof of the conjecture have no Lean statement |
| O8 | The Falconer distance conjecture in all dimensions (`FalconerAllDimensions`; second challenge `PlanarFalconer`, the d = 2 case, replay line O-falconer-planar) | **NOT DONE** (statement DONE: 3/3; replay PASSED: match, axioms, nanoda 87,904 declarations, coverage COMPLETE; leanchecker running; second challenge `PlanarFalconer` PASSED incl. leanchecker, nanoda 70,239) | none at statement level |
| O9 | The irrationality exponent of π is 2 (`PiExponent`) | **NOT DONE** (6/10 closed: μ(π) = 2 and the inequality, every reader; replay PASSED: match, axioms, nanoda 118,090 declarations; leanchecker pending) | **1248Z: disclosed** (`docs/017.md`: "The paper's convergence consequence for the Flint–Hills series is outside this selected statement") — not a finding. the abstract's consequence "the Flint–Hills series converges" has no Lean statement |
| O10 | An explicit noncoordinate polynomial with affine three-space zero fibre (`AbhyankarSathaye`) | **NOT DONE** (Corollary 1.2 closed 3/3; replay PASSED, run 45967351577) | the headline Theorem 1.1 is about an explicit F; ~~no Lean statement names F (the Lean states only the existential corollary)~~ **withdrawn 1248Z: wrong** — `CommutingDerivations` (same scope document `docs/049.md`) defines the manuscript's F term by term and states, at n = 4, that it is not a coordinate; every reader's "F is not a coordinate" closed against it (`runs/2026-11-27T1248Z/O/noncoord/Closure.lean`, standard axioms, replay line O-noncoord-cd). Still unstated for the named F: R/(F) ≅ ℂ^[3] (scope document silent: undisclosed, minor; the existential Corollary 1.2 is stated). Tested here: the source's identity x² + y³ = h·s, F(P) = −1 and ∇F(P) = 0 at P = (2, 0, −1/2, 1/2) hold (Lean, `noncoord/check/Gradient.lean`) |
| O11 | A logarithmic independence bound for clique-free graphs (`CliqueFreeLog`) | **DONE pending leanchecker** (statement DONE: 3/3, frozen ⇒ reading; replay PASSED: match, axioms, nanoda 46,877 declarations, coverage COMPLETE; leanchecker shards pending) | none at statement level; a 5.5k-line proof of a bound removing Shearer's log log d factor for every r ≥ 4 checks |
| O12 | (second challenge of O4: `PlaneColoring.properColoring_seven`) | see O4 | — |
| O13 | An infinite finitely presented simple amenable group (`SimpleAmenable`) | **NOT DONE** (statement DONE: 3/3; replay PASSED with the closure fixed for OpenAI's pin: nanoda 96,392 declarations, coverage COMPLETE; leanchecker queued) | none at statement level |
| O14 | An exponential bound for sunflowers (`Sunflower`) | **NOT DONE** (3/7: every reader's qualitative Theorem 1.1 closed; replay dispatched) | **1248Z: disclosed** (`docs/379.md` § Sunflowers: "the paper's threshold B_r^k … remains unformalized") — not a finding. the manuscript's explicit B_r = 2^{C H⁴ L^{5/2}} with an absolute C has no Lean statement: the Lean states only that some base C(r) exists (the Erdős–Rado sunflower conjecture itself) |
| O15 | Real Littlewood polynomials are asymptotically minimal (`AsymptoticallyMinimalLittlewood`) | **DONE** (statement DONE: 6/6 — the "Equivalently" form and, with the lower bound proved here, the "lim m_N = 1" form, every reader; replay PASSED: match, axioms, nanoda 62,941 declarations, leanchecker 4/4 shards, coverage COMPLETE, run 45974543330) | the Lean states only the upper bound; the headline limit also needs m_N ≥ 1, which the source cites as known — proved here in Lean (discrete orthogonality at the N-th roots of unity), so the frozen statement does imply the headline |
| O16 | The dyadic case of the Erdős similarity conjecture (`DyadicAvoidance`) | **NOT DONE** (statement DONE: 5/5; replay PASSED: match, axioms, nanoda 39,826 declarations, coverage COMPLETE; leanchecker pending) | **1248Z: new finding (index, undisclosed):** CONTENTS item 084 ("For every fixed q ∈ (0,1) … resolves the geometric-progression case … for every ratio") and the title of `docs/084.md` ("The geometric case …") sit on the Lean link; the only Lean statement (`DyadicAvoidance`) is hard-wired to 2⁻ⁿ and the geometric paper (5 Oct) is not among the document's papers; its scope text says "proves the dyadic case" but nowhere that general q is not formalized. none at statement level |
| O17 | Almost-everywhere Fourier convergence in L log L (`FourierLLogL`) | **DONE** (statement DONE: 3/3; replay PASSED: match, axioms, nanoda 60,516 declarations, leanchecker 4/4, coverage COMPLETE; run 45978039795) | none at statement level: every reader's normalised measure is Mathlib's `haarAddCircle`, every reader's e^{ikx} is `fourier k`, so coefficients and partial sums are the frozen ones; the frozen hypothesis (integrability of ‖f‖ log(2+‖f‖)) follows from the readers' (lower integral < ∞) |
| O18 | A power saving for planar unit distances (`PlanarUnitDistances`) | **DONE** (statement DONE: 6/6, both forms; replay PASSED: match, axioms, nanoda 75,221 declarations, leanchecker 4/4, coverage COMPLETE; run 45978039795) | none at statement level: the readers' counts (2-element subsets for A and C, `Sym2` for B) proved equal to the frozen `Sym2` count |
| O19 | A universal group of type F∞ (`UniversalFInfinity`) | **NOT DONE** (3/7: Theorem 1.1 closed for every reader; proof replay PASSED incl. leanchecker 4/4, nanoda 58,001 declarations) | **1248Z: disclosed** (`docs/250.md`: "The paper's converse about recursively presented subgroups is not included") — not a finding. Corollary 1.2 (f.g. G embeds in H iff recursively presented) has no Lean statement; it rests on Higman's embedding theorem, not in Lean |
| O20 | The symmetric Mahler conjecture and its equality cases (`MahlerConjecture`) | **NOT DONE** (4/6: the inequality for every reader; reader A's equality case against `SymmetricMahlerEquality` (B, C: Euclidean transport not written); replays dispatched) | ~~the equality case has no Lean statement~~ **withdrawn 11:07Z: wrong** — the family has a second challenge, `SymmetricMahlerEquality` (54 lines, `OAI.Analysis.Mahler.Classification`), stating it; closure against it pending |
| O21 | A classification of finite Euclidean Ramsey configurations (`EuclideanRamseySpherical`, `…Circle`, `…Transitive`) | **NOT DONE** (5 of 12 claim readings closed: every reader's necessity (iii), reader B's circle (ii), reader B's Classification against `EuclideanRamsey.classification`; replays dispatched) | **1248Z:** the family has **seven** challenges (`docs/172.md`), not six: `GrahamSpherical` (the twelve-point non-Ramsey set, Proposition cons:twelve) was missed by `family_challenges.py`'s count; Corollary cons:kites' "not subtransitive" is cited (Leader–Russell–Walters), not proved by the paper. ~~the headline Classification theorem has no Lean statement~~ **withdrawn 11:07Z: wrong** — the family has six challenges; `EuclideanRamsey.classification` (52 lines) states the Classification, and `EuclideanRamseyNine`, `EuclideanRamseyQuadratic` state further consequences; closures against them pending. (Original text: the release states three consequences (a Ramsey set is cospherical — the classical 1973 theorem the paper cites —, at most five points on a circle are Ramsey, subtransitive sets are Ramsey); readers A and C's circle form (in ℝ^m) and every reader's subtransitive form not closed this run |
| O22 | The circulant Hadamard conjecture (`CirculantHadamard` + `EvenBarker`) | **NOT DONE** (3/6: Theorem 1.1 closed for every reader; replays dispatched) | **1248Z: disclosed** (`docs/179.md`: "The paper's classification of odd Barker lengths is outside this selected additional statement") — not a finding. Corollary 1.2 (Barker lengths exactly {2,3,4,5,7,11,13}) is stated in Lean only for even lengths (`even_length_eq_two_or_four`); the odd case (cited) and existence are not |
| O23 | A quadratic bound for Jacobsthal's function (`JacobsthalImproved` + `Jacobsthal`) | **NOT DONE** (statement DONE: 6/6 — Theorem 1.1 and Jacobsthal's quadratic question, every reader; replays dispatched) | none at statement level; the frozen iterated-log bound also gives the quadratic form (C' = C/(log log 3)²), closed in Lean |
| O24 | Single-fold Diophantine representations (`SingleFold`) | **NOT DONE** (3/6: Theorem 1.1 closed for every reader; replay dispatched) | **1248Z: disclosed** (`docs/242.md`: "The consequence that solvability remains undecidable under an at-most-one-solution promise is not separately formalized") — not a finding. the Corollary (undecidability under an at-most-one-solution promise) has no Lean statement |
| O25 | A single lattice covering bound of order n log n (`SingleLatticeCovering`) | **NOT DONE** (statement DONE: 3/3; replay dispatched) | none at statement level |
| O26 | The Euclidean Steinitz–Bergström theorem (`SteinitzBergstrom`) | **NOT DONE** (8/11: Theorems 1.1 and 1.2 with one constant, every reader; replay dispatched) | **1248Z: not a gap** — `docs/097.md` describes the Lean exactly ("one absolute constant C … the same bound"); the readers' every-constant form is a reading of an ambiguous sentence, not a claim presented as formalized. the source's "the constant in Theorem 1.1 also suffices here", read by all three readers also as *every* 1.1-constant works for 1.2, is not in the Lean (it gives one common C) |
| O27 | A doubling Hilbert subset with no finite-dimensional bi-Lipschitz embedding (`DoublingHilbert` + `CompactBanach`) | **NOT DONE** (4/6: readers A and C, both theorems; replays dispatched) | the source does not say open or closed balls; the Lean fixes open balls; reader B's closed-ball reading (constant 76800) does not follow — an ambiguity resolved by the Lean, not a mismatch with the text |
| O28 | Uniform exclusion of Landau–Siegel zeros (`SiegelZeros`) | **NOT DONE** (statement DONE: 4/4, every reader; replay dispatched) | none at statement level: the frozen statement is the readers' up to argument order (`LFunction` pinned in target R) |
| O29 | The sharp logarithmic exponent of r(5,t) (`RamseyFive`) | **NOT DONE** (statement DONE: 6/6 — bounds and limit, every reader; replay dispatched) | none at statement level |
| O30 | The subcritical Hénon–Lane–Emden conjecture (`HenonEmden`) | **NOT DONE** (statement DONE: 6/6 — Theorem 1.1, and Corollary 1.2 derived in Lean from the frozen theorem at A = B = 0, every reader; replay dispatched) | none at statement level |
| O31 | Relative independence of the separable quotient problem (`SeparableQuotientNegative`) | **NOT DONE** (1 of 6 claims: reader A's (ii); replay dispatched) | **1248Z: disclosed** (`docs/323.md`: "The positive consistency direction and the paper's full relative-independence conclusions are outside the selected statement") — not a finding. Theorem 1.1 (i) (real-valued measurable 𝔠 ⇒ SQ) has no Lean statement; only (ii) (CH ⇒ ¬SQ) is stated; the independence conclusions are about provability in ZFC (not statable, all readers agree) |
| O32 | Finite algebraic envelopes and the Boone–Higman conjecture (`BooneHigman`) | **NOT DONE** (3/4: every reader's Theorem 1.1 with "some generating family", G in `Type`; replay dispatched) | none at statement level; reader A's extra "every generating family" form is not closed (true, needs a computability argument) |
| O33 | An explicit failure of complex affine space cancellation (`ComplexCancellation`) | **NOT DONE** (7/10: Theorem 1.1, every reader; replay dispatched) | **1248Z: disclosed** (`docs/047.md`: "The separate stable-coordinate and general line-bundle lifting consequences are not included") — not a finding. Corollary 1.2 (H is a stable coordinate but not a coordinate: the Stable Coordinate Conjecture fails) has no Lean statement |
| O34 | Bi-Lipschitz absorption of c₀ without a linear copy of c₀ (`C0Absorption`) | **NOT DONE** (1/3: reader C; replay dispatched) | none at statement level; readers A and B define c₀ inside ℓ^∞ (isometric to the frozen `C₀(ℕ, ℝ)`; transport not written) |
| O35 | Kaplansky's direct finiteness conjecture in odd characteristic (`OddKaplansky`) | **NOT DONE** (statement DONE: 4/4, every reader; replay dispatched) | none at statement level; the prime p = minFac((C(1200,600)!)² + 1) is never evaluated — each reader's p is proved equal to the frozen one symbolically |
| O36 | A nine-dimensional counterexample to Borsuk's covering assertion (`BorsukNine`) | **NOT DONE** (readings committed; closures not written this run; proof replay dispatched) | **1248Z: not a gap** — the frozen statement asserts `projectorSet ⊆ traceOneSymmetric` (a 9-dimensional affine subspace) and `docs/156.md` says exactly that; the identification with ℝ⁹ is a link of ours not yet closed, not a gap of the Lean. the frozen statement is about X in `EuclideanSpace ℝ (Fin 4 × Fin 4)`; "Borsuk fails in dimension nine" (a set in ℝ⁹) has no Lean statement — it needs the trace-one hyperplane identified with ℝ⁹ |
| O37 | A counterexample to the infinite matroid packing/covering conjecture (`InfiniteMatroid` + `InfiniteMatroidCorollaries`) | **NOT DONE** (Theorem 1.1 closed for every reader — A's two forms, B, C's three — against `main`; Corollary 1.4 readings, against the second challenge, not written this run; replays dispatched) | none found: Corollary 1.4 (intersection fails, partitional) is the second challenge |
| O38 | Fixed points of nonexpansive maps in reflexive Banach spaces (`ReflexiveFixedPoints`; scope document 328) | **NOT DONE** (Theorem 1.1 closed 3/3: readers A, B directly, reader C, which omits completeness, through a proof here that a space whose canonical map into the bidual is onto is complete; non-vacuity: ℝ is reflexive, proved; replay dispatched) | none at statement level; Corollary 1.2 (commuting families, through Bruck's cited theorem) has no Lean statement and the scope document does not mention it (undisclosed, minor) |
| O39 | Pure-point spectrum for the two-dimensional Anderson model (`PlanarAndersonSpectrum`; scope document 261) | **NOT DONE** (conclusion (i), the spectrum, closed 3/3 across three models of the randomness, each transported to the frozen product law; B and C's "every operator with the formula" reduced to the frozen one by uniqueness; replay dispatched) | the headline — pure-point type, eigenbasis, dense eigenvalues — has no Lean statement; **disclosed** (`docs/261.md`: "It does not assert the pure-point spectral type claimed in the accompanying paper"); the Lean statement (spectrum = [−4−h, 4+h]) is the classical part (767-line proof) |
| O40 | Quasipolynomial bounds for arithmetic progressions (`ErdosReciprocal`; scope document 159) | **NOT DONE** (Corollary 1.2 — Erdős's reciprocal-sum conjecture — closed 3/3, reader A's sum in ENNReal; the solution's closure is 4,774 files, 1.12 M lines; replay dispatched) | Theorem 1.1 (the density bound) and its threshold form have no Lean statement: **disclosed** (`docs/159.md`) |
| O41 | A counterexample to Hadwiger's conjecture (`HadwigerCounterexample`; scope document 157, with O42's paper) | **NOT DONE** ("Hadwiger's conjecture is false" closed 3/3 from `not_hadwiger_conjecture`, the frozen Hadwiger number shown a genuine maximum (t ≤ |V| for a K_t minor); Theorem 1.1 (α ≤ 2, cm < m/100) closures not written (connected matchings: Sym2 edges vs two-element finsets); replay dispatched) | none at statement level for the disproof; the corollary's χ_f bounds (and the fractional weakening's disproof) have no Lean statement: **disclosed** (`docs/157.md`) |
| O42 | A linear list-coloring bound in terms of the Hadwiger number (`ListHadwiger`; scope document 157) | **NOT DONE** (Theorem 1.1 closed 3/3; the frozen `listChromaticNumber` (`sInf`) shown non-vacuous by Hall's theorem; Corollary 1.2 (χ ≤ C h) has no Lean statement, a one-line consequence; replay dispatched) | none at statement level |
| O43 | Rokhlin's multiple-mixing problem for one transformation (`Rokhlin`; scope document 145) | **NOT DONE** (reader A's explicit Theorem 1.1 closed (gap filters, ℕ+ vs positive ℕ, the two mixing filters on ℤ proved related); readers B (ε–N, toReal) and C (`Equiv.Perm` with measurable inverse) and every reader's "order k for every k ≥ 2, arbitrary t₁" form not written; replay dispatched) | none found |
| O44 | Seymour's second-neighborhood conjecture (`SeymourSecondNeighborhood`; scope document 173) | **NOT DONE** (Theorem 1.1 closed 3/3 **in both directions**: each reader's statement implies the frozen one and is implied by it; orientation shown needed (two vertices with both arcs: no good vertex); replay O-seymour dispatched) | none at statement level. The paper's directed-triangle consequence (minimum in- and outdegree ≥ n/3) has no Lean statement and the scope document does not mention it: undisclosed, minor (a stated corollary). It was not read blind: the brief's excerpt stopped one line before it (brief defect, ours) |
| O45 | A counterexample to Kaplansky's zero-divisor conjecture (`TorsionFreeZeroDivisors`; scope document 196) | **NOT DONE** (first sentence of Theorem 1.1 closed 3/3, "Kaplansky's conjecture is false" 3/3; the "Moreover" clause (finite two-dimensional K(G,1)) closed for reader B; A (higher homotopy groups vanish) and C (simplicial complex) not closable in Mathlib; replay O-zerodiv dispatched; **run 2026-12-02T0028Z: reader C's two closures do not hold at OpenAI's pin**: there `IsMulTorsionFree` means unique roots (injective n-th powers), stronger than torsion-free for non-abelian groups, so C's readings elaborated at the pin are stronger claims than the frozen one (replay job 140662988828 failed on exactly those lines); C's first sentence and "conjecture false" are open at the pin (1/3 → 2/3 per claim at the pin); O-zerodiv re-dispatched with A and B only, `runs/2026-12-02T0028Z/O/zerodiv/ClosurePin.lean`) | none at statement level; the frozen classifying space (finite CW complex, cells in dimensions ≤ 2 with a 2-cell, contractible covering space, π₁ ≅ G) is a K(G,1) as the paper means it |
| O46 | Uniformly bounded components of Gaussian-prime graphs (`GaussianMoat`; scope document 028) | **NOT DONE** (Theorem 1.1, its "Consequently" and the negative answer to the moat question each closed 3/3; the frozen `dist` in ℂ proved equal to each reader's distance; replay O-moat dispatched) | none at statement level |
| O47 | Logarithmic and L_p Brunn–Minkowski inequalities (`LogBrunnMinkowski`; scope document 091) | **NOT DONE** (Theorem 1.1 closed 3/3: the frozen ℝ≥0∞ inequality carried to the readers' real volumes after proving the frozen Wulff body bounded, so `toReal` cannot hide an infinite volume; replay O-logbm dispatched) | Corollary 1.2 (symmetric L_p inequality) has no Lean statement and the scope document does not mention it: undisclosed, minor (the paper derives it from Theorem 1.1 by a cited argument). The (B)-conjecture overstatement of the index (091) stands |
| O48 | Tingley's sphere-isometry problem (`TingleySphereIsometry`; scope document 322) | **NOT DONE** (Theorem 1.1 closed 3/3: the readers' spheres `Metric.sphere 0 1` transported to the frozen subtype `‖x‖ = 1`, the frozen T shown equal to each reader's radial map; replay O-tingley dispatched) | none at statement level |
| O49 | A superquadratic separation of sensitivity and block sensitivity (`SensitivitySeparation`; scope document 132) | **NOT DONE** (both sentences of Theorem 1.1 closed 3/3 from the frozen ratio bound; the abstract's "fixed α > 2, unbounded bs, bs ≥ s^α" closed 3/3 from the solution's own `fixed_power_separation`, which no comparator challenge freezes; replay O-sensitivity dispatched) | none: the α claim the index puts under the Lean link is a Lean theorem of the solution (disclosed in the scope document, at the all-zero input); it is not a comparator statement, so its statement was checked here by the closure, not by the comparator |
| O50 | The Gaussian propeller conjecture in every dimension (`GaussianPropeller`; scope document 096) | **NOT DONE** (the inequality closed 3/3 after proving, here, that Mathlib's `stdGaussian` on ℝ^d is Lebesgue measure with density (2π)^{-d/2}e^{-‖x‖²/2} (`stdGaussian_eq_withDensity`, by characteristic functions), the readers' Gaussian; reader A's integrability conjunct and reader C's partitions up to null sets included; the sharpness sentence not closed (sectors through `Complex.arg` vs `√3` inequalities differ on boundary rays); replay O-propeller dispatched) | none at statement level. To check at the replay: the paper takes the three-dimensional case from Heilman–Jagannath–Naor as an established input, and the solution's closure (47 files) names no such input and has no axiom or escape; standard axioms there would mean the Lean proves the cited case too |
| O51 | A factor-two approximation for shortest common superstring (`Superstring`; scope document 128) | **NOT DONE** (no closure: the encoding link needs composition of polynomial-time TM2 machines, absent from Mathlib, blocker recorded; replay O-superstring dispatched, frozen proof only) | none at statement level by reading: the frozen statement asks for a finite-alphabet TM2 machine polynomial in the bit length of an explicit encoding of the symbol labels, as the paper does |
| O52 | A torsion-free hyperbolic group that is neither residually finite nor linear (`TorsionFreeHyperbolic`; scope document 252) | **NOT DONE** (Theorem 1.1 closed for reader A: A's Cayley graph is `mulCayley`, connected ⇒ generating, A's geodesics are frozen geodesic walks, A's residual finiteness ⇒ Mathlib's; reader B's reading **proved false** in Lean (`B_false`): B read "within that distance of the other two sides" as near both sides, which on a degenerate triangle bounds all word lengths, so a torsion-free group satisfying it is trivial; C not closed; replay O-hyperbolic dispatched) | none for the Lean. Disclosed: non-linearity (Malcev's theorem, not in Mathlib). Source wording: the paper's one-line definition of thin triangles, read as "near each of the other two sides", is unsatisfiable by any nontrivial torsion-free group (proved); the standard reading (near their union) is the frozen one |
| O53 | Rigidity of the Turing degrees (`DegreeRigidity`; scope document 241) | **NOT DONE** (Theorem 1.1 closed 3/3, run 1628Z: `Set ℕ ≃ (ℕ → Bool)` by `decide (n ∈ A)` carries each reader's reducibility of characteristic functions to the frozen `Reduces` exactly, so each reader's degree poset is order-isomorphic to the frozen `Degree` and rigidity transfers (`transfer`); reader C's existential order on the quotient proved equal to reducibility of representatives; standard axioms locally; replay O-turing re-dispatched with the closure) | none at statement level |
| O54 | The Kadison–Ringrose cohomology conjecture (`KadisonRingrose`; scope document 295) | **NOT DONE** (Theorem 1.1 closed for readers A and B, run 1628Z: the frozen extra `[PartialOrder M] [StarOrderedRing M]` supplied by Mathlib's spectral order (so never vacuous; the conclusion does not mention it), each reader's differential proved equal to the frozen `differentialValue` as a function (Fin vs ℕ merge tests; B's ℤ-signs), degrees `n + 1`, `1 ≤ n` (A) and `n + 2` (B) matched; standard axioms locally; reader C (concrete bicommutant algebra) blocked: no `WStarAlgebra` instance for von Neumann algebras on H in Mathlib (`EXTERNAL_BLOCKERS.md`); replay O-hochschild re-dispatched with the closure) | none at statement level; degree one (Kadison–Sakai) disclosed as outside |
| O55 | Strong Kadison–Kastler stability (`StrongKadisonKastler`; scope document 289) | **NOT DONE** (Theorem 1.1 closed 3/3: readers A and B in run 1428Z (the frozen `hausdorffDist` of the unit balls proved at most the readers' max of sup-inf); reader C in run 1628Z: C's commutant is by definition Mathlib's `Set.centralizer`, so C's bicommutant `StarSubalgebra` is a Mathlib `VonNeumannAlgebra` with the same carrier and unit ball, and the frozen distance is at most C's `sSup`/`sInf` distance; C's `1 ∈ M` hypotheses unused, C's `H : Type` is universe 0; standard axioms locally; replay O-kadisonkastler re-dispatched with both closures) | none at statement level. Scan: one `opaque` (`cyclicCommonEmbeddingData`, a subtype whose value is given; its property is in its type, not an escape) |
| O56 | Positive lower density of large prime gaps (`PrimeGaps`; scope document 026) | **NOT DONE** (Theorem 1.1 and Corollary 1.2 closed 3/3 each, run 1628Z: readers B and C quantify over any increasing enumeration of the primes from index 1, proved equal to the frozen `Nat.nth Nat.Prime (n − 1)` there by Mathlib's uniqueness of `nth` and shown satisfiable; the frozen density, an `sSup` of eventual lower bounds, positive ⇒ the readers' real `liminf` positive (ratios bounded by 1, no junk); the frozen `n − 1` and `prime 0` never reached (indices from 1); standard axioms locally; replay O-primegaps dispatched) | none at statement level |
| O57 | Squarefree values of quartics and power-free values of polynomials (`PowerFreeValues`; scope document 020) | **NOT DONE** (Theorem 1.1 and Corollary 1.2 closed 3/3 each, run 1628Z: the frozen `allDegrees` is Corollary 1.2 (every d ≥ 4); B's and C's `ρ` (roots in `ZMod q`) proved equal to the frozen residue count; the frozen unconditional Euler product (`Multipliable`, `tprod`) gives B's `HasProd` and A's and C's limits of partial products over primes `< P`; the readers' "no fixed prime k-th power divisor" proved to imply the frozen `ρ_f(p^k) < p^k`; A's extra `a ≠ 0` redundant; standard axioms locally; replay O-powerfree dispatched) | none at statement level. To check at the replay: the Corollary rests in the paper on Browning's theorem for d ≥ 9 (cited input); the solution's closure (63 files, 23,269 lines, no escape) names no such input, so standard axioms there would mean the Lean proves the d ≥ 9 range too |
| O58 | An algebra of infinite little finitistic dimension (`LittleFinitistic` + `FinitisticAsymmetry`; scope document 198) | **NOT DONE** (Theorem 1.1 closed for readers A and B, Corollary 1.2 (all six clauses, both injective-generation sentences included) for readers A and B, run 1628Z: Mathlib's `projectiveDimension_{le,ge,ne_top}_iff` carry the frozen `WithBot ℕ∞` dimensions to the readers' `HasProjectiveDimensionLE/LT`; the paper's "finite-dimensional module" from the frozen "finitely generated" (`A` finite-dimensional); `= 0` gives reader A's attained `pd = 0` (since `⊥ < 0`); reader A's and B's injective generation equal to the frozen one; reader C not closed (its own resolution-based `pdFree`; no Mathlib link to Ext-based projective dimension; its corollary omits injective generation); replays O-finitistic, O-finitistic-asym dispatched) | none at statement level. The two challenges define a constant of the same name, `OAI.LittleFinitistic.littleFinitisticDimension`, elaborated through different `SupSet ℕ∞` paths; both are `WithBot.instSupSet`, the true supremum on `WithBot ℕ∞` (every set bounded), so no junk value, and closures of the two must live in separate modules |
| O59 | Generalized star height at most three (`GeneralizedStarHeight`; scope document 134) | **NOT DONE** (Theorem 1.1 closed 3/3, run 1628Z: each reader's expression type mapped constructor by constructor from the frozen `Expression`, language and height preserved (reader C's set-of-lists operations proved equal to Mathlib's `Language` ones, `kstar_def`, `mul_def`); regularity: A Mathlib's `IsRegular`, B the same proposition, C's explicit `foldl` automaton a Mathlib `DFA`; standard axioms locally; replay O-starheight dispatched) | none at statement level. The scope document links three papers (at most four, at most three, finite-monoid computations); the brief read the "at most three" paper |
| O60 | Ordinary two-point correlations of multiplicative functions (`OrdinaryTwoPointCorrelations` + `OrdinaryElliott`; scope document 007) | **NOT DONE** (Theorem 1.1, Theorem 1.2 and Corollary 1.3 closed 3/3 each against `OrdinaryTwoPointCorrelations`, and Theorem 1.2 3/3 against `OrdinaryElliott`, run 1628Z: Liouville `(-1)^Ω` = Mathlib's `liouville` at `n ≥ 1`; `p^{it}` as `(p : ℂ)^(t I)` = the frozen `exp(i t log p)`; the readers' "inf of D → ∞" gives the frozen "eventually K ≤ D²" (`M = |K| + 1`) and the frozen `sInf` form; reader A bounds `f` only at `n ≥ 1`, so for `OrdinaryElliott` (one-bounded at every `n`, including 0) its functions were set to 0 at 0, which changes no hypothesis or average; standard axioms locally; replays O-elliott-twopoint, O-elliott-oe dispatched) | none at statement level. **Reader B misread the distance**: it conjugates `χ(p)` but not `p^{it}` (the text conjugates the product); proved harmless here because B's distance at `t` is the true one at `−t` and the range `|t| ≤ N` is symmetric (`distB_eq`). The two challenges state nonpretentiousness differently (`sInf` of `√` over `[−N, N]` with primes in `[2, N]` vs "eventually `K ≤` squared distance for all `|t| ≤ N`" with primes `≤ N`); both are implied by each reader's reading |
| O61 | A cubic lower bound for border determinantal complexity of the permanent (`PermanentCubic` + `SmoothInitialForm`; scope document 108) | **NOT DONE** (Theorem 1.1 (explicit constants, and A's and B's existential form) and the exact-dc sentence closed 3/3, run 1628Z: every reader's `det(A₀ + Σ x_j A_j)` and `per_m` are the frozen ones; the border: C's coefficientwise sequences directly, A's and B's topological closures (product, induced) through sequences, the coefficient space `(ι →₀ ℕ) → ℂ` being first countable; standard axioms locally; `SmoothInitialForm` (a lemma of the paper's body) not read, its proof replayed only; replays O-permanent, O-permanent-initial dispatched) | none at statement level. Readers A and B note that "every admissible `n` satisfies the bound" is vacuous if no `n` is admissible; the frozen statement has the same form |
| O62 | Kadison's similarity problem (`KadisonSimilarity` + `UniformCommutator`; scope document 288) | **NOT DONE** (Theorem 1.1 closed 3/3, run 1628Z: boundedness `‖π a‖ ≤ c‖a‖` gives the frozen continuity; readers A's and C's `⋆`-homomorphism `ρ = S π(·) S⁻¹` built from the frozen unit (conjugation by a unit is an algebra homomorphism, the frozen identity makes it preserve `⋆`); Theorem 1.2 and Corollary 1.3 not closed (the frozen `scalarCommutatorNorm` is an operator norm on `P` as a submodule, the readers' `g_P` an `sSup`; C's own `ℓ²` operator norm); replays O-kadison (with the Theorem 1.1 closure) and O-kadison-commutator dispatched) | none at statement level. **Readers disagree on "the absolute constant C from Theorem 1.2"** in Corollary 1.3: A reads one `C` serving both, B and C read "every `C` valid for Theorem 1.2"; the frozen statement fixes an explicit `universalConstant` for the corollary. A's form follows from the frozen pair (take the larger constant; both bounds are monotone in `C`); B's and C's stronger form does not follow from the frozen statements (it needs the paper's Arveson argument). An ambiguity of the text, open as a judgment link. Scan: 4 `run_cmd modifyEnv` adding library-suggestion deny-list entries (benign), 84 instance-attribute removals, one `opaque` with a given value |
| O63 | The strong thin tree conjecture (`StrongThinTree` + `AlgorithmicThinTrees`; scope document 174) | **NOT DONE** (Theorem 1.1 closed 3/3, run 1628Z: the frozen spanning tree (meets every nonempty proper cut, no edge removable) proved to make the simple graph of its endpoint pairs minimally connected, hence a Mathlib tree, with no parallel tree edges and `|T| + 1 = |V|` (reader A's and readers B's, C's tree notions); readers' multigraphs on arbitrary finite types transported to the frozen `Fin n`, `Fin m` with cuts preserved both ways; standard axioms locally; `AlgorithmicThinTrees` (second paper, polynomial time) not read, proof replayed only; replays O-thintree, O-thintree-algo dispatched) | none at statement level |
| O64 | Brennan's conjecture and sharp inverse-square integral means (`Brennan` + `BrennanSharp`), and the strict inverse-first-power bound (`StrictMeans`, second paper, read as O64b); scope document 072 | **NOT DONE** (statements closed, run 1828Z, replays pending: Theorem 1.1 all four assertions ↔ for A, B, C (reader A's disk form with `ENNReal` powers equal to the frozen real powers because f′ ≠ 0 almost everywhere on the disk, `ae_deriv_ne_zero`; reader C's real `limsup`/`sSup` spectrum ↔ the frozen `EReal` one given the shared uniform bound); Corollary 1.2 A, B, C ↔ (reader A's inverse sentence for every left inverse φ, via the open Koebe domain); O64b main theorem 3/3 ↔ per conjunct (bounded class, `EReal` quarter, Kraetzer formula); replays O-brennan, O-brennan-sharp, O-brennan-strict now carry the closures) | none at statement level; readers B, C did not state the corollary's inverse sentence (reader coverage, not a mismatch) |
| O65 | Sharp projection-body inequalities and a counterexample to simplex maximization (`PettyProjectionVolume` + `ProjectionCounterexample` + `ProjectionVolume`; scope document 088) | **NOT DONE** (statements closed locally, run 1828Z; replays O-petty, O-projection-counter, O-projection-product dispatched, frozen proofs only: the closure imports all three challenges): Petty's inequality with equality case A ↔, B ↔ given B's extra claim that the projection body exists as a convex body (Cauchy/Minkowski, not in Mathlib; neither frozen statement asserts it), C ↔ given `HausdorffNormalization` (Mathlib's `μH[k]` = (2^k/κ_k)·Lebesgue on `EuclideanSpace ℝ (Fin k)`: true by the isodiametric inequality, a TODO in Mathlib, so C's normalisation is right but unproved here); product value 22355476/22020096 > 1 A ↔, B ↔ (with existence), C ↔ (with the normalisation); the counterexample challenge's Hausdorff shadow volume proved equal to the Lebesgue one (`pc_projectionVolume_eq`); exponential-excess corollary: no Lean statement, disclosed | none. Link between the product and counterexample challenges needs R_20(T_20) = c_20 ("verified below" in the paper), formalized in neither: recorded, not a mismatch (both challenges are separately proved). Arithmetic checked: 121·C(20,10) = 22355476, 21·2^20 = 22020096 |
| O66 | Exponential state costs for two-way automata (`TwoWayComplementation` + `TwoWayDeterminization` + `OneWayLiveness`; scope document 129) | **NOT DONE** (statements closed locally, run 1828Z; replays O-twoway-comp, O-twoway-det, O-liveness carry the closures): 16/16 reading theorems of A, B, C closed frozen → reading (readers' automaton models translated to OpenAI's `NMachine`/`DMachine` with state counts kept: endmarker fields, `Fin` positions, `Option` transitions, relation alphabets with left folds), reading → frozen for Theorem 1.1 against `complementation_lower_bound_finite`; no ↔ because the frozen statements are stronger (fixed c = 1/2, n₀ = 131; paper 2's automaton for both acceptance conventions) | none. `complementation_lower_bound_finite` omits "A_n recognizes L_H"; the conjunct is in `explicit_family_main` (same family), and the scope document promises only the lower bound: not a finding |
| O67 | Counterexamples to Sidorenko's conjecture and the forcing conjecture (`SidorenkoCounterexample`; scope document 161) | **NOT DONE** (Theorem 1.1 closed 3/3, run 2026-12-02T0028Z: every reader's table proved equal to the frozen `faces` by `decide`, the frozen pattern's 35 vertices, 66 edges (`frozen_edges`, kernel evaluation: the frozen exponent 66 is e(H)) and bipartition proved, readers' t and p equal to the frozen `homDensity`/`edgeDensity` (reader B's `Nat.card (H →g G)` by an equivalence); reader A's table caption (opposite faces) proved by `decide`; replay O-sidorenko dispatched) | **undisclosed coverage gap (minor)**: Corollary (i) (amplification: t(H,F) < c·p(F)^66 for every c > 0) and Corollary (ii) (injective supersaturation fails) have no Lean statement and scope document 161 is silent on them (it discloses only the forcing corollary as outside). Both are stated in the manuscript as consequences of Theorem 1.1 |
| O68 | Barnette's Hamiltonian-cycle conjecture (`BarnetteHamiltonian`; scope document 180) | **NOT DONE** (Theorem 1.1 closed 3/3, run 2026-12-02T0028Z: each reader's planarity (A: arcs in ℝ × ℝ per ordered pair; B: arcs in the Euclidean plane per unordered edge, either orientation; C: curves on [0,1] ⊆ ℝ) gives the frozen `PlaneEmbedding` through one bridge (`planar_of_curves`), A's chains avoiding the deleted set give the frozen induced connectivity, C's `encard` form gives it, cubic and 2-colouring forms bridged, and the frozen Mathlib Hamiltonian cycle gives A's cyclic listing `Fin n → V` and C's support conditions; replay O-barnette dispatched) | none at statement level |
| O69 | Smooth isometric immersions of closed surfaces into ℝ⁴ (`SurfaceImmersion`; scope document 333) | **NOT DONE** (Theorem 1.1 closed 3/3, run 2026-12-02T0028Z: the frozen statement's extra `SecondCountableTopology M` follows from compactness of a manifold modelled on ℝ² (`ChartedSpace.secondCountable_of_sigmaCompact`), so it is not weaker; reader A's remark (injective differential) proved outright; replay O-immersion dispatched: closure 1883 files with package SphereEversion) | none at statement level |
| O70 | Subpolynomial dimension reduction in L_p (`SubpolynomialLp`; scope document 094) | **NOT DONE** (run 2026-12-02T0028Z: reader B 3/3 (bounds for D > 1, exact bounds n ≥ 9, the limit for every choice of the least dimension); readers A and C: bounds and exact bounds closed, A's D > 1 limit and C's limit closed; each reader's admissibility proved equivalent to the frozen `GoodDimension.{0}` (A: `PiLp` targets; C: `MemLp` functions and integral distances carried to `Lp`); no d = 0 is admissible, from the frozen lower bound at D + 1 and monotonicity in D. **Open:** reader A's D = 1 limit and reader C's existence theorem at D = 1 assert that d_p(n,1) is attained for every n ≥ 2; the frozen statement asserts it for n ≥ 9 only, so they do not follow; replay O-lpdim dispatched) | none at statement level; the frozen statement leaves d_p(n,1) for 2 ≤ n ≤ 8 unattained-or-not (the manuscript's Theorem 1.1 too states the exact bounds for n ≥ 9 only, and its definition of d_p presumes the least d exists): reading coverage, not a mismatch |
| O71 | Foulkes' conjecture for sixth powers and quadratic stabilization (`FoulkesHowe`; scope document 210) | **NOT DONE** (run 2026-12-02T0428Z: **blocker fixed generally, reader A closed**: `runs/2026-12-02T0428Z/O/foulkes/closure/SymPowIso.lean` proves `Sym[K]^n M ≃ₗ` the span of n-fold products in `SymmetricAlgebra K M` over any field (injectivity through `equivMvPolynomial` of a basis; two listings of a monomial's variables differ by a permutation), with `symLift`, `symMap`, `symCongr`; `ClosureA.lean` closes reader A's Theorem 1.1 from the frozen existence, surjectivity and uniqueness (Φ : Sym^b(Sym^a V) ≃ SymPow b (SymPow a V)). Open: reader B (codomain R_b ⊆ (Sym V)^{⊗a}, needs the averaging identification Sym^a(W) ≅ (W^{⊗a})^{S_a} in characteristic 0) and reader C (polynomial model). Replay O-foulkes with both modules dispatched (run 46812699078).) Earlier: **NOT DONE** (run 2026-12-02T0028Z: 0 closures. Blocker: readers A and B write Sym^n with Mathlib's `SymmetricPower` (a quotient of the tensor power, with no lift and no link to `SymmetricAlgebra`), the frozen statement with the span of n-fold products in `SymmetricAlgebra`; a closure needs Sym^n V ≅ the degree-n part of the symmetric algebra, which Mathlib does not have. Reader C models V as ℂ^m with polynomials and states the equivalent form A_b = R_b; bridging it needs the paper's identification im μ = A_b. The frozen `foulkesFormula` was read against the manuscript by the orchestrator (one reader, judgment): μ(∏_j ∏_i v_{j,i}) = (a!)^(−b) Σ_{σ : Fin b → S_a} ∏_i ∏_j v_{j,σ_j(i)} is the averaging-multiplication-projection of the text, and the frozen theorem adds existence and uniqueness of that map; replay O-foulkes dispatched (frozen proof and readings at the pin)) | none found. The a = 1 case, vanishing on products, the equivariant embedding and the sixth-power comparison, which the scope document says are covered, are stated in the solution module (`Stabilization.lean`: `canonical_foulkes_howe_a_one`, `vanishing_on_products`, `foulkes_comparison_embedding`, `sixth_symmetric_power_comparison`) but have no comparator challenge, so their definitions (`IsGLEquivariantEmbedding`, `SymmetricMultilinearForm`) were never frozen or replayed |
| O72 | Average sensitivity of polynomial threshold functions (`GotsmanLinial`; scope document 127) | **DONE** (statement level; run 2026-12-02T0028Z: replay O-ptf run 46791151591 PASSED: match, axioms of every closure declaration, nanoda, leanchecker 4/4; pin drift: four direct differences, all Lean core implementations, meaning kept, `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`. Theorem 1.1 closed 3/3: reader A's cube `Fin n → ℤˣ` by an equivalence, reader C's finite set of ±1 points of ℝⁿ by the injective `cubeCoord`, reader B's polynomial by coefficients on subsets proved a Mathlib multilinear polynomial of total degree ≤ d with the same cube values; signs with sgn(0) = 1 match the frozen `thresholdSign`; replay O-ptf dispatched) | **undisclosed coverage gap (minor)**: the noise-sensitivity corollary (NS_η(sgn p) ≤ C d √η for polynomials of degree ≤ d, not necessarily multilinear) and the agnostic-learning corollary have no Lean statement; scope document 127 discloses only that exact extremizers are not addressed |
| O73 | Uniform sparsest cut: Goemans–Linial integrality gaps (`UniformSparsestCut`; scope document 117) | **NOT DONE** (Theorem 1.1 closed 3/3, run 2026-12-02T0028Z: readers A and B state OPT and GL as minima (`IsLeast`), so the closure proves both are attained, OPT over a finite set and GL by compactness (configurations translated to x₀ = 0 lie in the unit ball; a scaled two-cluster configuration is feasible); readers A and C take the points in an arbitrary real Hilbert space, so the closure proves any n points embed isometrically in ℝⁿ (orthonormal basis of their span, padded by zeros), OpenAI's form; replay O-sparsecut dispatched) | none at statement level (the frozen GL is an infimum; that it is attained is proved here, not assumed) |
| O74 | Power savings for planar halving lines and k-sets (`HalvingLines`; scope document 183) | **NOT DONE** (Theorem 1.1 closed 3/3, run 2026-12-02T0028Z: OpenAI's ordered index pairs i < j with both side counts (n − 2)/2 counted against the readers' unordered halving pairs (finsets, `Sym2`, card-two subsets) by explicit bijections; Mathlib `Collinear` proved to give OpenAI's nonzero orientation determinant. **Open (judgment link, tested):** Theorem 1.2 — OpenAI counts a switch at rank k as a pair i < j with exactly k − 1 points strictly below the line through them at its slope, the readers (and the text) define switches by the sweep of marked sets; not closed in Lean this run; an exact-arithmetic comparison of the two counts (`runs/2026-12-02T0028Z/O/halving/test/switch_check.py`) agrees on 5,895 (generic configuration, rank) cases with n ≤ 11 and 0 mismatches, and its negative control (OpenAI's `k − 1` replaced by `k`) gives 1,728 mismatches in 2,972: evidence, not a proof; replay O-halving dispatched) | k-set Corollary (k-dependent bound) has no Lean statement: recorded by the index check of run 2026-11-27T1248Z ("183: the k-dependent k-set bound") |
| O75 | An infinite finitely presented periodic group (`PeriodicGroup`; scope document 247) | **DONE** (statement level, PAPER 1 Theorem 1.1; run 2026-12-02T0028Z: replay O-burnside run 46794727868 PASSED (match, axioms of every closure declaration, nanoda, leanchecker 4/4); pin drift of the readings: no meaning-changing direct difference (`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`). PAPER 1 Theorem 1.1, both sentences, closed 5/5: each reader's Steinberg presentation proved isomorphic to OpenAI's (`PresentedGroup.equivPresentedGroup` along a generator equivalence, relator sets equal), infinite, finitely presented and periodic transported; PAPER 1's Corollary (property (T), nonamenability) and PAPER 2 have no frozen statement; scan: two `opaque` declarations with values and local attribute changes in the proof, none in the statement; replay O-burnside dispatched) | **undisclosed index overstatement (two readers: orchestrator and an independent Sonnet reader, run 2026-12-02T0028Z; correction of the index check's "disclosed" for 247):** CONTENTS item 247 presents, under its Lean link, "an infinite finitely presented residually finite group whose elements all have finite 2-power order" (the 5 October manuscript). The Lean states only periodicity (some finite order per element) for `St_12(R)`; residual finiteness and 2-power orders are in no challenge and no solution file of the family, and scope document 247 (which links only the 23 September paper) neither states nor disclaims them; it disclaims only the nil-algebra conclusions |
| O76 | A counterexample to Naimark's problem in ZFC (`Naimark`; scope document 297) | **DONE** (statement level; run 2026-12-02T0628Z: replay O-naimark run 46812699078 **PASSED** with the closure: match, axioms of every closure declaration, nanoda, leanchecker 4/4 (shard 4 lost its runner in attempt 1, passed in 6 min on re-run, attempt 2); drift: none) Earlier: **NOT DONE** (run 2026-12-02T0428Z: **closed 3/3** (`runs/2026-12-02T0428Z/O/naimark/closure/Closure.lean`, standard axioms locally): the frozen norm-one tracial state rescaled by τ(1) > 0 is a faithful tracial state with τ(1) = 1 in each reader's sense (so ‖τ‖ = τ(1) is not needed); reader A's set ideals made `TwoSidedIdeal`s; reader B's "some π a ≠ 0" and reversed intertwining, reader C's unital hand-written ⋆-homomorphisms packed; "not K(H)" proved from unital + infinite-dimensional for every universe (`not_iso_compacts`: φ(1) fixes rank-one operators, so id is compact, H finite-dimensional by Riesz, A ↪ B(H) finite-dimensional), which covers reader A's fourth universe that the frozen statement ties to `v`. Replay O-naimark with the closure dispatched (run 46812699078); DONE when it passes and the readings' drift (dispatched) is classified.) Earlier: **NOT DONE** (run 2026-12-02T0028Z: read 3/3; closures not attempted this run. Orchestrator's reading of the frozen statement (one reader, judgment): a unital `CStarAlgebra`, simple (closed two-sided ideals trivial), not finite-dimensional, a norm-one positive functional that is tracial and faithful, any two irreducible non-unital ⋆-representations on Hilbert spaces (in the universes `v`, `w` of the theorem) unitarily equivalent, and for no Hilbert space an injective ⋆-homomorphism onto the compact operators — Theorem 1.1 as the text states it; replay O-naimark dispatched) | none at statement level found by the orchestrator; prior art cited by the manuscript itself: Tanaka 2026 gives a ZFC construction with a faithful tracial state |
| O77 | Strict hot spots on smooth simply connected planar domains (`HotSpots`; scope document 369) | **NOT DONE** (run 2026-12-02T0028Z: read 3/3; no reading closes: all three readers take u in the weak (H¹) Neumann eigenspace and assert a smooth representative, while the frozen `InFirstNeumannEigenspace` *assumes* `ContDiffOn ℝ ∞ u (closure Ω)`; the closure needs boundary regularity of weak Neumann eigenfunctions on smooth domains, which is not in Mathlib or in the family's Lean; replay O-hotspots dispatched) | **undisclosed hypothesis (minor, mathematically harmless)**: scope document 369 says the Lean covers "every nonzero eigenfunction in the first positive Neumann eigenspace"; the Lean covers only eigenfunctions assumed C^∞ up to the boundary. Elliptic regularity makes every weak eigenfunction such a function, so no false claim follows, but that link rests on a classical theorem outside the formalization and the scope text does not say so |
| O78 | Counterexamples to the duality conjecture for metric entropy (`MetricEntropyDuality`; scope document 329) | **DONE** (statement level; run 2026-12-02T0428Z: every reading closed (A, B 3/3 in `runs/2026-12-02T0428Z/O/entropy/closure/ClosureAB.lean`, C 2/2 run 0028Z); replay O-entropy run 46811531044 PASSED with all closures (match, axioms of every closure declaration, nanoda, leanchecker 4/4); pin drift of `Readings.entropy`: no direct difference (`runs/2026-12-02T0428Z/drift/`).) Earlier: **NOT DONE** (run 2026-12-02T0028Z: reader C closed 2/2 (Theorem 1.1 with both covering numbers finite, and "the upper bound fails for every pair", the cube proved an origin-symmetric convex body); readers A and B work in `EuclideanSpace ℝ (Fin n)` with finset covers: closures need the transport along `EuclideanSpace.equiv` (inner product = OpenAI's `pairing`, covering numbers preserved), not written this run; replay O-entropy dispatched) | none at statement level (the frozen statement asserts both covering numbers attained, so its `sInf` is no junk value) |
| O79 | Boundedness and persistence of weakly reversible mass-action systems (`MassAction`; scope document 149) | **DONE** (statement level, Theorem 1.1; run 2026-12-02T0428Z: closed 3/3; replay O-massaction run 46815193545 **PASSED** (match, axioms of every closure declaration, nanoda, leanchecker 4/4); pin drift of `Readings.massaction`: no direct difference.) Earlier: **NOT DONE, replay pending** (run 2026-12-02T0428Z: Theorem 1.1 **closed 3/3**: networks, weak reversibility (reader B's `ReflTransGen` is `TransGen` since a reaction joins distinct complexes) and the field are the frozen ones; the readers' solutions have the derivative within [0, ∞) (one-sided at 0), the frozen ones the two-sided derivative at every t ≥ 0: a reader solution continued by its tangent line at 0 is a frozen solution, so the frozen bound covers it; scan: 71 files, no hits; replay O-massaction dispatched) | none at statement level. Index: CONTENTS 149 headlines the permanence conjecture with a common absorbing set for each compatibility class (the 5 October manuscript); the Lean bound depends on x⁰, which scope document 149 states ("may depend on … initial state"): disclosed, as recorded by the index check |
| O80 | Exponential decay in two-dimensional classical O(n) models (`ClassicalON`; scope document 215) | **DONE** (statement level, Theorem 1.1; run 2026-12-02T0628Z: replay O-classicalon run 46815193545 **PASSED**: leanchecker shard 1, lost with its runner in attempt 1, passed in 11 min on re-run (attempt 2), so 4/4) Earlier: **NOT DONE, leanchecker shard pending** (run 2026-12-02T0428Z: closed 3/3; replay O-classicalon run 46815193545: replay job **passed** (match: the 12,907-line solution's declarations agree with the challenge, axioms standard, nanoda), leanchecker shards 2-4 ok, shard 1 running at the end of the run; pin drift: decidability instances and `dite` only, kept. DONE when shard 1 passes.) Earlier: **NOT DONE, replay pending** (run 2026-12-02T0428Z: Theorem 1.1 **closed 3/3**: the readers' unordered neighbour edges (`Sym2`) and the frozen positively oriented edges are in bijection (exactly one positive orientation per neighbour pair), so interactions, partition functions and two-point functions agree; readers B and C write the Gibbs measure as a density exp H / Z, turned into the frozen quotient (`integral_gibbs`); sphere measure, product measure and distance are the frozen ones; reader B's `0 ≤ A` by `max A 0`. Corollary 1.2 (limsup over boxes) has no frozen statement. Scan: 117 files, 12,907 lines, no hits; replay O-classicalon dispatched) | none at statement level: the frozen statement is the all-temperature, volume-uniform exponential decay for n ≥ 3 that the manuscript claims (Polyakov's prediction). Coverage: Corollary 1.2 not stated (minor, a consequence). Index: CONTENTS 215 headlines the O(3) continuum limit and the O(4) mass asymptotic; the Lean states only the decay, as scope document 215 says ("infinite-volume limit and the separate O(4) spectral-gap claim are not included"): disclosed |
| O81 | The cotype–cotype conjecture under the approximation property (`Cotype`; scope document 326) | **DONE** (statement level, Theorem 1.1's equivalence under AP; run 2026-12-02T0428Z: closed 3/3; replay O-cotype run 46815193545 **PASSED** (match, axioms, nanoda, leanchecker 4/4); pin drift: `ite`, `instDecidableEqFin` only, kept. The readers' AP-free forward sentence has no frozen statement: coverage gap in the finding column.) Earlier: **NOT DONE, replay pending** (run 2026-12-02T0428Z: Theorem 1.1 (the equivalence under AP) **closed 3/3**: frozen sign `true ↦ −1` against the readers' `true ↦ 1` leaves the Rademacher projection (two signs) and the cotype norms unchanged; same averages (2^s sign vectors; reader B's power one half is the square root); frozen nonnegative constants from `max K 0`, reader A's s ≥ 1 from the zero projection at s = 0; reader A's AP implies the frozen AP. Not closed: the readers' "forward implication holds for every real Banach space, without an approximation hypothesis" (no frozen statement). Scan: 125 files, no hits; replay O-cotype dispatched) | **undisclosed coverage gap (minor)**: Theorem 1.1's sentence that K-convexity implies finite cotype of X and X* without AP, and Corollary 1.2 (cotype bounds give a uniform K(X) and metric-entropy duality with dimension-free constants) have no Lean statement; scope document 326 does not mention either (the first is classical, Maurey–Pisier) |
| O82 | Riesz transforms and uniform rectifiability in higher codimension (`RieszQuantitative`; scope document 081) | **DONE** (statement level, Theorem 1.3; run 2026-12-02T0628Z: replay O-riesz run 46817252545 **PASSED** with the closure (match, axioms, nanoda, leanchecker 4/4); drift: `SeminormedAddGroup.toESeminormedAddMonoid` missing at the pin, kept (presumed), `runs/2026-12-02T0628Z/drift/CLASSIFICATION.md`) Earlier: **NOT DONE, replay pending** (run 2026-12-02T0428Z: Theorem 1.3 **closed 3/3**, readers A and B in both forms (per measure, and θ, M chosen after d, n, C_AD, C_R); admissible radii and AD bounds are the frozen ones (C⁻¹rⁿ = rⁿ/C); the readers' Radon and Riesz hypotheses contain the frozen ones (they add integrability of the truncation integrands; reader C's indicator integral is the frozen set integral over an open set; a real C_R is read as `C_R.toNNReal`); readers B and C ask for a map on ℝⁿ Lipschitz on the ball, given by extending the frozen map on the ball subtype by 0; reader A's and C's uniform forms allow C_AD < 1, where the hypothesis is empty. Scan: 824 files, no hits; replay O-riesz dispatched) | none at statement level (the frozen Riesz hypothesis does not require the truncation integrals to converge, so it is weaker than the text's and the theorem stronger). Disclosed by scope document 081: the variation and principal-value corollary is not included |
| O83 | A smooth metric with no local isometric immersion into three-space (`IsometricImmersion`; scope document 334) | **NOT DONE** (run 2026-12-02T0428Z: read 3/3; **closures blocked**: the frozen statement is written with manifold calculus on the open square as an `Opens` subtype (`ContMDiff`, `mfderiv` with `𝓘(ℝ, Fin 2 → ℝ)`), the readers with `fderiv` of maps on ℝ² (A, C: `ℝ × ℝ`; B: `EuclideanSpace`). The bridge, "`mfderiv` of a map on an open subset of a normed space equals `fderiv` of any extension", is not in Mathlib, and its definitional route differs between our Mathlib (`tangentSpaceCastModel`) and the release pin, so a closure written here cannot be checked at the pin without that pin's Mathlib built locally (`EXTERNAL_BLOCKERS.md`). Orchestrator's reading of the frozen statement (one reader, judgment): Theorem A's first sentence (C^∞ positive definite g on (-1,1)², no C^∞ isometric immersion of any open U ∋ 0 inside the square); the second sentence (embeddings) follows. Scan: 446 files, no hits; proof replay O-isometric dispatched) | none at statement level found by the orchestrator. Coverage: the flat-jet corollary (g agrees with the Euclidean metric to every order at 0) has no Lean statement; scope document 334 does not mention it (minor) |
| O84 | Symmetry of semialgebraic bounded domains with compact quotient (`SymmetricDomains`; scope document 058) | **NOT DONE** (run 2026-12-02T0428Z: read 3/3; **closures not attempted**: the readers' smoothness is a holomorphic slice-chart (submanifold) condition, the frozen `IsSmooth` is "locally biholomorphic to an open subset of some ℂ^m" in the frozen weak sense (local holomorphic extensions); closing needs the holomorphic rank theorem (a holomorphic map with a holomorphic left inverse is an immersion, then the implicit function theorem), which Mathlib does not package for this use; holomorphy also differs (readers: `DifferentiableOn ℂ` extensions; frozen: `AnalyticOnNhd` extensions, equivalent on open sets of ℂ^N by Mathlib's `DifferentiableOn.analyticOnNhd`). Orchestrator's reading of the frozen statement (judgment): Theorem 1.1 as stated (relatively open, connected, bounded, semialgebraic in real and imaginary coordinates; discrete Γ acting properly and holomorphically with compact orbit space; conclusion smooth and biholomorphic to a bounded symmetric domain, zero-dimensional case included). Scan: 335 files, no hits; proof replay O-symdomains dispatched) | none at statement level found by the orchestrator. Index: CONTENTS 058 headlines the Kollár–Pardon classification of semialgebraic universal covers (the companion paper); the Lean states the bounded-domain theorem only — index overstatement already recorded by the index check (058) |
| O85 | A sharp threshold bound for monotone graph properties (`SharpThreshold`; scope document 186) | **DONE** (statement level, Theorem 1.1; run 2026-12-02T0628Z: replay O-threshold run 46820487210 **PASSED** with the closure (match, axioms, nanoda, leanchecker 4/4); drift: decidability instances, `ite`, `InfSet.sInf` kept) Earlier: **NOT DONE, replay pending** (run 2026-12-02T0428Z: Theorem 1.1 **closed 3/3** (`runs/2026-12-02T0428Z/O/threshold/closure/Closure.lean`): the readers' non-diagonal `Sym2` edges and the frozen two-element `Finset`s are in bijection (`s(a, b) ↦ {a, b}`) commuting with vertex permutations; a reader's property gives the frozen Boolean function, vertex invariant (one-way invariance of reader A gives both ways from σ and σ⁻¹), increasing and nontrivial; every reader's μ_p equals the frozen `graphMean`, so the quantile sets agree. Reader B's two auxiliary lemmas (the quantile set is nonempty and bounded below) have no frozen counterpart and are the reader's own. Scan: 78 files, no hits; replay O-threshold (with the closure) dispatched) | none at statement level: the frozen bound is the manuscript's, with the explicit constant 2^19 (nontrivial only for astronomically large n, as the manuscript's constant is "only a convenient explicit choice"). Index: CONTENTS 186 headlines hypergraph threshold widths and nonmonotone influence; the Lean states graphs only — index overstatement already recorded by the index check (186) |
| O86 | Finite congruence lattices: characterization and undecidability (`FiniteCongruenceGraph`; scope document 206) | **DONE** (statement level, Theorem 2.2 = Theorem 1.1(i) first sentence; run 2026-12-02T0628Z: **closed 3/3** (`runs/2026-12-02T0628Z/O/congruence/closure/Closure.lean`): representability through one generic congruence lattice `GCon` and `transport` along bijections of carriers and of operation indices (reader C's finite index type of operations, any finite carrier ↔ `Fin n`); the frozen witness (ordered seeds, `EqvGen` of marked pairs, colour `= ⊥ ↔ equal`) proved equivalent to every reader's (unordered `Sym2` edge sets, `fromRel` reachability or `ReflTransGen`, `p ≠ q → d ≠ 0` with zero diagonal) by `condF_iff` and relabelling `witness_equiv`; replay O-congruence run 46826761973 **PASSED** with the closure (match, axioms, nanoda, leanchecker 4/4); drift: none) Earlier: **NOT DONE** (run 2026-12-02T0428Z: read 3/3; closures not attempted (algebras, congruences and Γ_S via `SimpleGraph.fromRel` against the frozen `EqvGen` of marked ordered pairs). Scan: 2 files, 469 lines, no hits; proof replay O-congruence dispatched) | none at statement level found by the orchestrator (the frozen criterion has the three conditions of Theorem 2.2 with symmetric colours and zero diagonal). Disclosed by scope document 206: undecidability (Theorem 1.1(ii)–(iv)) is outside the Lean, although CONTENTS and the abstract headline "the finite lattice representation problem has a negative answer" |
| O87 | Unbounded violations of the square-root degree bound (`SquareRootDegree`; scope document 192) | **DONE** (statement level, Theorem 1.1, both displays; run 2026-12-02T0628Z: replay O-sqrtdeg run 46819028573 **PASSED** with the closure (match, axioms, nanoda, leanchecker 4/4); drift: decidability instances and `ite`, kept) Earlier: **NOT DONE, replay pending** (run 2026-12-02T0428Z: Theorem 1.1, both displays, **closed 3/3** (`runs/2026-12-02T0428Z/O/sqrtdeg/closure/Closure.lean`): readers A and B's ℤˣ cube and reader C's `true ↦ +1` cube carried to the frozen `true ↦ −1` cube by coordinatewise bijections that preserve every Fourier coefficient, so degrees and linear sums agree; Boolean and nonconstant preserved; the frozen `¬ BddAbove` gives the readers' "every M is exceeded". Scan: 21 files, no hits; replay O-sqrtdeg dispatched) | none at statement level |
| O88 | Nonsingular systems over arbitrary groups: the Kervaire theorem (`Kervaire`; scope document 256) | **NOT DONE, replay pending** (run 2026-12-02T0628Z: read 3/3 (brief de8886a, readings committed alone 53ddebf); Theorem 1.1 **closed 3/3**: every reading is the frozen statement after unfolding (`p` is `Monoid.Coprod.snd`, same normal closure and coefficient map); **Corollary 1.2 (the Kervaire conjecture), which has no Lean statement, derived from the frozen statement for all three readers** (`kervaire_of_frozen` in `runs/2026-12-02T0628Z/O/kervaire/closure/Closure.lean`: for p(w) = ±1 injectivity keeps a nontrivial A nontrivial; otherwise p mod \|p(w)\| kills w and sends t to 1 ≠ 0 in `ZMod`, with `ZMod 0 = ℤ`). Scan: 47 files, 11,273 lines, 2 hits, both `local notation` abbreviations for a matrix space and its skew-adjoint subspace (benign). Replay O-kervaire dispatched (run 46829527981); drift dispatched) | none at statement level. Coverage: the abstract's headline (the conjecture) has no Lean statement; scope document 256 presents the Lean as the injectivity "underlying the conjecture" (disclosed in substance); the gap is now closed by our derivation from the frozen statement |
| O89 | Hilbert's sixteenth problem for quintic Liénard systems (`QuinticLienard`; scope document 143) | **NOT DONE, replay pending; one judgment link open** (run 2026-12-02T0628Z: read 3/3; all three sentences of Theorem 1.1 **closed for readers A and C** (their solutions, periodic orbits and isolation (an open set around the orbit in which every periodic orbit is the orbit) are the frozen ones; reader C's `natDegree`, "no three distinct", "two distinct" follow). **Reader B** reads "isolated among periodic orbits" as a positive Hausdorff distance to every other periodic orbit: frozen ⇒ B proved (`lc_frozen_B`: the orbit is compact, a thickening lies in the frozen open set); B ⇒ frozen needs planar dynamics (a Hausdorff-close periodic orbit lies in a thin annulus and winds around it: Jordan curve theorem, the single equilibrium) not in Mathlib, so B's sentences are not closed. Referee (Sonnet, source and readings only): FAITHFUL-AC (A, C are the standard meaning), and the count cannot differ for this system; **the referee also asserted that the topological direction fails in general, which `lc_frozen_B` refutes** (a single-model judgment wrong on a checkable point). Scan: 146 files, 16,659 lines, no hits. Replay O-lienard dispatched) | none at statement level: the frozen statement is the manuscript's (degree ≤ 5 including F = 0, images counted once, no parity or sign restriction, exact maximum two) |
| O90 | The maximal triangular Hilbert transform at the symmetric point (`TriangularHilbert`; scope document 082) | **NOT DONE, replay pending** (run 2026-12-02T0628Z: read 3/3; Theorem 1.1 **closed 3/3**, and readers A and B's sentence before it (a.e. absolute convergence for all 0 < ε < R, a.e. measurability of B_*): at a frozen good point (integrable on the annuli 1/(n+2) < \|t\| < n+2) every truncation is absolutely convergent, so each reader's B_* (reader A: ∞ where not absolutely convergent; reader C: t⁻¹) equals the frozen supremum over `Endpoints` a.e., and the frozen `maximalNorm` is the L^{3/2} norm (`eLpNorm_32`). Not closed: reader C's literal `Measurable (B_*)` (the frozen statement and readers A, B say `AEMeasurable`; for arbitrary representatives the pointwise supremum need not be measurable: an over-reading); the Finite truncations lemma's continuity in (ε, R), independence of representatives and the 2 log(R/ε) bound; the joint principal value; the scalar Λ bound and its principal value. Scan: 105 files, 10,861 lines, no hits. Replay O-trihilbert dispatched) | none at statement level for Theorem 1.1. **Undisclosed coverage gaps (minor):** the abstract claims the joint a.e. and L^{3/2} principal value and "This also proves the conjectured scalar estimate at the symmetric point" (Thiele's problem); scope document 082 lists only the maximal estimate, the null set and measurability, and says nothing of the others; they have no Lean statement |
| O91 | Independent largest prime factors of consecutive integers: the joint Dickman law (`JointDickman`; scope document 012) | **NOT DONE, replay pending** (run 2026-12-02T0628Z: read 3/3 (brief 68f58c8, readings alone a845c7a); Theorem 1.1 and both orderings of Corollary 1.2 **closed 3/3** (`runs/2026-12-02T0628Z/O/dickman/closure/Closure.lean`): every reader's P⁺ is `Nat.maxPrimeFac` for n ≥ 2; `(1/X)·#` and reader C's `ncard` are the frozen `realDensity`; **the frozen ρ (an iterated-integral construction) is proved to be the Dickman–de Bruijn function**: `rho_eq`, any function with the text's properties equals it on [0,∞) (closes reader A's uniqueness), and `rho_isDick`, the construction is continuous on [0,∞), 1 on [0,1] and solves u ρ'(u) = −ρ(u−1) (closes reader A's existence; the readers' theorems, quantified over all such ρ, are not vacuous). Scan: 1,792 files, 176,462 lines (PrimeNumberTheoremAnd, StrongPNT), no hits. Replay O-dickman dispatched) | none at statement level. The text's further claim (the Erdős–Pomerance upper-tail independence conjecture via inclusion–exclusion) is not in the excerpt's theorems and has no Lean statement (minor, a consequence) |
| O92 | A counterexample to periodic tiling in dimension three (`PeriodicTilingThree`; scope document 155) | **NOT DONE, replay pending** (run 2026-12-02T0628Z: read 3/3; Theorem 1.1 (i) and (ii) and the minimality of dimension three **closed 3/3** (`runs/2026-12-02T0628Z/O/tiling/closure/Closure.lean`): A ⊕ F = G as the frozen bijectivity; finite index three ways; reader C's image invariance; **the readers' Euclidean tiling (cover up to a null set, pairwise null overlaps) proved equivalent to the frozen "a.e. point in exactly one translate" for every bounded measurable set of positive measure and any translation set** (`can_iff_ae`: such translation sets are countable, by volume in balls); full-rank lattices by three independent periods (B) or the closure of an independent triple (C) give the ℤ-span of a basis. Scan: 122 files, 16,899 lines, no hits. Replay O-tiling dispatched) | none at statement level. Note: the frozen minimality (`IsLeast … 3`) asserts that every finite tile of ℤ¹ and ℤ² has a periodic tiling (Newman; Bhattacharya), which the paper cites rather than proves; the replay's axiom check shows whether the Lean proves it or assumes it |
| O93 | The sharp terminal leave in random triangle removal (`TriangleRemoval`; scope document 188) | **NOT DONE** (run 2026-12-02T0628Z: read 3/3; closures not attempted: the frozen process uses `PMF.uniformOfFinset`, absent from this repository's Mathlib, so a closure cannot be compiled here (needs the pin's Mathlib or a shim); the readers' processes are a Markov chain on `Sym2` edge sets (A, B; B's expectations as integrals against `toMeasure` of the law of F_n) and a law on removal histories summed with `tsum` (C). Scan: 287 files, 33,800 lines, no hits. Replay O-triremoval (proof only) dispatched) | to be audited: the text names Joos–Kühn's early-prefix control as an external proof input, while the frozen statement has no hypothesis; the replay's axiom check decides whether that input is proved in Lean |
| O94 | A power improvement in the Heilbronn triangle lower bound (`HeilbronnTriangle`; scope document 191) | **NOT DONE (disclosed weaker Lean), replay pending** (run 2026-12-02T0628Z: read 3/3 (brief 6561cfc, readings alone 9838ba9). Theorem 1.1 (Δ(n) ≥ c₁n^{-2+η} for **every** n ≥ n₀) is **not closable**: the frozen `heilbronn_power_lower_bound` gives point sets only along an unbounded sequence of sizes, with the explicit η = 1/(100000·K) (scope document 191 discloses this). Closed: reader A's "the almost n^{-2} formulation is false" from the frozen `almost_n_minus_two_refuted` (`almost_false_A`: reader A's Δ(n) bounds every point set's minimum triangle; constant raised to max C 1); readers B and C's "in particular" and reader C's "fails at η/2" by the deduction alone (c₁n^{η/2} → ∞). Not closed: reader B's refutation (its Δ(n) is a relation, so it needs the maximum's existence, a compactness fact), reader A's existence of the maximum. Scan: 195 files, 24,275 lines, no hits. Replay O-heilbronn dispatched) | Disclosed by scope document 191: the Lean has an unbounded sequence of sizes, the paper every large n; the abstract's and CONTENTS' headline (refuting the almost-n^{-2} bound) is in the Lean |
| O95 | Donaldson's tamed-to-compatible conjecture on four-manifolds (`TamingCompatibility`; scope document 342) | **NOT DONE** (run 2026-12-02T0628Z: read 3/3; **closures not attempted**: the frozen statement defines smoothness and closedness of a two-form through pullbacks along every smooth map ℝ⁴ → X on open sets (`mfderiv`, `extDerivWithin`), the readers through charts (A: chart expressions with `tangentCoordChange`, closedness as the coordinate identity; B: chart pullbacks with `extDeriv`; C: pairing with smooth vector fields and the Cartan formula); the bridge is the manifold-calculus bridge already missing for O83. Corollary 1.2 (cones; b₂⁺ = 1) has no frozen statement and the excerpt does not define the intersection form; readers stated the cone identity only. Scan: 582 files, 83,060 lines, 1 hit, a `local notation` for the model with corners (benign). Replay O-taming (proof only) dispatched) | none found at statement level by the orchestrator's single reading (frozen: compact connected Hausdorff second-countable smooth 4-manifold, J smooth as a bundle map with J² = −1, taming symplectic form ⇒ compatible symplectic form, J fixed, no class prescribed — as Theorem 1.1); this is one reading, not a closure |
| O96 | Shareshian–Wachs elementary positivity (`ElementaryPositivity`; scope document 169) | **NOT DONE** (run 2026-12-02T0628Z: read 3/3; **closures not attempted**: the readers write χ_G in infinitely many variables (`MvPowerSeries ℕ+` or `ℕ`, coefficients ℕ[q], reader A ℤ[q]), the frozen statement an identity of polynomials in r variables for every r (`MvPolynomial (Fin r)`, `esymmPart`); the bridge is truncation to finitely many variables. The "deterministic terminating procedure" θ_G: readers A and B ask for a `Computable₂` function on encodings, reader C for any function; the frozen statement asks for the solution's Lean definition `elementaryPositivityWitness` (in the challenge a `def` with `sorry`, listed in `definition_names`), which is total but not asserted computable: readers A and B's reading is stronger. Scan: 549 files, 74,584 lines, 6 hits, all `local notation` abbreviations for polynomial rings and fraction fields (benign). Replay O-chromatic (proof only) dispatched; **watch its match step**: the challenge's `def … := by sorry` must be accepted as a definition the solution supplies, not compared by value) | none found at statement level by the orchestrator's single reading: the frozen expansion is the identity (main:witness) with θ in partitions of n and ginv the graph inversions; D_G^0 as the frozen `Nondescent` |
| O97 | A C¹ counterexample to the entropy conjecture (`C1EntropyCounterexample`; scope document 151) | **NOT DONE** (run 2026-12-02T0828Z: read 3/3 (brief 3f6d19e, readings committed alone 5fa6de9). Orchestrator's reading of the frozen `exists_C1_entropy_counterexample`: M is the unit circle times q+1 unit 2-spheres embedded in ℝ² × (ℝ³)^{q+1} (the paper's ℝ/100ℤ is diffeomorphic to the circle); C¹ is defined by local C¹ extensions to open sets of the ambient space (the standard notion for embedded submanifolds); h_top is Mathlib's `Dynamics.coverEntropy f univ` (uniform-structure definition; on a compact metric space it is Bowen's separated-set entropy, which the readers state); the eigenvector with eigenvalue 2 lives in Mathlib's real singular H₂; the spectral radius is an `sSup` over moduli of complex eigenvalues of every degree, and `log 2 ≤ log ρ` cannot hold through a junk `sSup` (an unbounded set gives `log 0 = 0`); noninvertibility and dim = 2q+3 ≥ 5 are stated. **Gap found by all three readers: Mathlib has no smooth manifold structure on a finite product** (`ModelPi`); fixed generally this run (`runs/2026-12-02T0828Z/O/c1entropy/closure/ManifoldPi.lean`: `isManifold_pi`, `boundaryless_pi`, standard axioms), which closes reader B's two manifold readings (`ClosureManifold.lean`). Main closures not attempted: the frozen challenge does not elaborate under this repository's Mathlib (typeclass timeout on `HasColimitsOfShape (Discrete J) (ModuleCat ℝ)` in `RealSingularHomology`), so a closure needs the pin's Mathlib; bridges needed: ambient-extension C¹ ⇒ `ContMDiff` for the sphere charts (Mathlib has `contMDiff_coe_sphere`, `ContMDiff.codRestrict_sphere`), unit circle ↔ `Circle`/`AddCircle 100`, `coverEntropy = 0` ⇒ Bowen entropy 0 in every compatible metric (s_f(n, ε) ≤ the dynamical net count at entourage ε/2, `netEntropy = coverEntropy`), and homology transport along the homeomorphism. Scan: 201 files, 22,878 lines, no hits. Replay O-c1entropy (proof only) dispatched, queued) | none found at statement level by the orchestrator's single reading; index: the paper (`preprints/A-C1-Counterexample-…/article.pdf`) is not a `formalization.yaml` source (the scope document links it) |
| O98 | The second Kahn–Kalai conjecture with an edge-count bound (`SecondKahnKalai`; scope document 176) | **NOT DONE, replay pending** (run 2026-12-02T0828Z: read 3/3; Theorem 1.1 (eq:stronger) and its "In particular" **closed 3/3** (`runs/2026-12-02T0828Z/O/kahnkalai/closure/Closure.lean`, standard axioms): Mathlib's `copyCount` is every reader's count of subgraphs isomorphic to F; the frozen Bernoulli sums over finsets of non-diagonal `Sym2 (Fin n)` are the readers' sums over `SimpleGraph (Fin n)` (`edgesEquiv`, weight p^{e(G)}(1−p)^{e(Gᶜ)}) and reader C's sums over subsets of the edges of K_n; the defining sets of p_c and p_E are equal (every `H.Subgraph`, the empty one included), reader B's `IsLeast` values are the `sInf`; `exp 1 ^ 50 = exp 50`. Not in Lean: p_E ≤ p_c (a remark before the theorem, read by all three), attainment and positivity of p_E (reader B): elementary remarks, minor coverage. Scan: 37 files, 6,753 lines, no hits. Replay O-kahnkalai dispatched with the closure, queued) | none |
| O99 | Polynomial removal fails for ordered binary matrices (`MatrixRemoval`; scope document 190) | **NOT DONE, replay pending** (run 2026-12-02T0828Z: read 3/3; "Consequently, no positive constants c, C give a polynomial removal bound for this fixed H" **closed 3/3** (`runs/2026-12-02T0828Z/O/matrixremoval/closure/Closure.lean`, standard axioms): every reader's 66 × 66 pattern is the frozen `fixedH` entry by entry (kernel evaluation over `List.finRange 66`, reader A's `Fin 2` entries through `Bool → Fin 2`); copies are the frozen count; the frozen `fixedMinEdits` is at most the Hamming distance to every H-free matrix, which gives each reader's distance bound (ℝ≥0∞, ℕ∞, and reader C's `sInf` in ℕ after proving the zero matrix H-free). **Theorem 1.1's explicit sequence (n_h = (386h+2)2^h, ε_h = (386h+2)^{-2}, N_H(A_h)/n_h^{132} ≤ ε_h 2^{-h}) has no Lean statement**: the frozen statement is only the negation of the conjecture; scope document 190 states the formal result as that negation and adds "The construction gives an explicit sequence of such matrices" without saying the sequence's bounds are formalized (minor coverage gap, undisclosed by omission). Scan: 61 files, 7,609 lines, no hits. Replay O-matrixremoval dispatched with the closure, queued) | minor: Theorem 1.1's explicit rates not formalized (the conjecture's negation is) |
| O100 | Koebe's circle-domain conjecture and removable-boundary rigidity (`KoebeCircleDomains`; scope document 071, two papers) | **NOT DONE** (run 2026-12-02T0828Z: read 3/3 (brief 26635a5, readings committed alone 1bc6fce; reader C read the repository root listing and `lakefile.toml` against the brief, recorded in `runs/2026-12-02T0828Z/O/READER_NOTES_O100_O102.md`; neither contains OpenAI's statements). Orchestrator's reading of the frozen statements: sphere `OnePoint ℂ` with charts z and 1/z (the chart at ∞ sends both ∞ and 0 to 0, harmless because conformality also asks continuity at the point and a derivative only near it); conformal at p = continuous at p and complex-differentiable in the chart with nonzero derivative (on an open set: holomorphic, locally injective); conformal equivalence = conformal bijection with conformal inverse; round closed disk = Möbius (GL₂(ℂ)) image of the closed unit disk (disks, exteriors with ∞, half-planes with ∞; radius positive), points separate; circle domain = open, connected (so nonempty), every complementary component a point or a round closed disk; conformally removable = compact and every homeomorphism homotopic to the identity (orientation-preserving on the sphere) conformal off E is Möbius; `koebe_circle_domain` for every open connected U (the whole sphere included); `removability_implies_rigidity` with `frontier U` removable. Each matches the papers' Theorem 1.1 as read; readers A and B drop "orientation-preserving" (their removability hypothesis is stronger, so the frozen theorem implies theirs directly). Closures not attempted this run: bridges needed are the readers' explicit disk families ↔ Möbius images of the unit disk, and their hand-written charts ↔ the frozen `chart`. Scan: 0 hits except 3 `local notation` abbreviations (benign). Replay O-koebe (proof only) dispatched, queued) | none found at statement level |
| O101 | Markov type characterizes superreflexivity (`MarkovType`; scope document 327) | **NOT DONE, replay pending** (run 2026-12-02T0828Z: read 3/3; Theorem 1.1 and the characterization **closed 3/3** (`runs/2026-12-02T0828Z/O/markov/closure/Closure.lean`, standard axioms): the frozen path sums equal the readers' sums π_i (P^t)_{ij} (`path_sum`, induction through `Fin.snocEquiv`); chains on any finite type are relabelled to `Fin m`; reader C's extra stationarity follows from detailed balance; norms as functions ↔ `Seminorm` with the same bounds. **Coverage finding**: scope document 327 says "Additional formalized consequences concern uniformly smooth renormings and reflexivity of finitely representable spaces" (Naor's question and the James–Enflo characterization, read by all three readers); the release proves them (`hasEquivalentUCNorm_iff_hasEquivalentUSNorm`, `hasEquivalentUCNorm_iff_reflexive_finitelyRepresentable` in `OAI/Analysis/MarkovType/ClassicalRenorming.lean`), but no comparator challenge states them; the two packaged equivalences in `ClassicalRenorming.lean` are outside the import closure of the solution module `OAI.Analysis.MarkovType.Main` (207 modules; reached only from `All.lean`), while their ingredients (`JamesEnflo.lean`, the Pisier renorming, `SmoothRenormed.lean`) are inside it. The release's checked guarantee (the comparator statement) does not cover them, and their definitions (`HasEquivalentUSNorm`, `FinitelyRepresentable`, `CanonicallyReflexive`) are unaudited (undisclosed coverage gap: presented as formalized; a later closure can import `ClassicalRenorming` and close the readers' Naor and James–Enflo readings against it). Scan: 207 files, 27,054 lines, no hits. Replay O-markov dispatched with the closure, queued) | coverage: Naor's answer and James–Enflo are proved in the release but stated in no challenge (the packaged equivalences are outside the replayed module's imports) |
| O102 | Hilbert transforms along Lipschitz directions (`LipschitzHilbert`; scope document 083) | **NOT DONE** (run 2026-12-02T0828Z: read 3/3. Orchestrator's reading of the frozen statements: `main` gives a ∈ (0, 1/2), C > 0 with, for every 1-Lipschitz unit field, the two-sided hard truncation bound for 0 < ε < a (interval integrals over [−a, −ε] and [ε, a]), the principal value as ∫₀^a of the symmetric quotient extended at 0 (equal to the limit of truncations for smooth f), its L² and weak-(2,2) bounds (λ^{-2}(C‖f‖₂)²), and L²-bounded extensions; Theorem 1.1 as read. `uniform_truncation` is a different scaled statement from the paper's sentence ("the same constant at outer length a_*/L_v"): every 0 < ε ≤ R ≤ 1/(10⁶K) for K-Lipschitz fields with its own constant; disclosed in scope document 083. The paper's sentence (readers A and B's scaled theorems) has no Lean statement; it follows from `main` by the scaling argument (minor coverage). Reader B reads Schwartz functions as real-valued (the frozen ones are complex: frozen ⇒ B needs the real-to-complex inclusion). **Reader A's Theorem 1.1, both displays, closed** (`runs/2026-12-02T0828Z/O/liphilbert/closure/Closure.lean`, standard axioms): the set integral over {ε < \|t\| < a} is the frozen pair of interval integrals; reader A's `MemLp` comes from the frozen L² extension (a.e. equal to an L² class); for 0 < ε < a the truncation is ∫_ε^a of the frozen principal value's integrand, which is continuous (slope of a differentiable function vanishing at 0), so the truncations converge at every point to the frozen `smoothPrincipalValue`, whose L² and weak-(2,2) bounds are reader A's. **Reader C closed the same way** (its principal value is a `limUnder`, pinned by the proved convergence); **reader B closed** through the complex inclusion of its real-valued Schwartz functions (`postcompCLM ofRealCLM`: its truncations are real parts of the frozen ones, the frozen principal value of a real function is real, measurability from the frozen L² extensions). **Theorem 1.1 closed 3/3.** Open: the scaled form at a_*/L_v (A, B, C; no Lean statement, follows by scaling). Scan: 3 `local notation` hits (benign). Replay O-liphilbert (proof only) dispatched, queued) | minor coverage: the scaled form at a_*/L_v |
| O103 | Threshold parallel repetition for entangled games (`EntangledGames`; scope document 277) | **NOT DONE — statement weaker than the paper's Theorem 1.1** (run 2026-12-02T0828Z: read 3/3 (brief 12ee9eb, readings committed alone 52db266). **All three readers state the paper's rate exp(−κ₀δ⁵k/(1+log d)) (Theorem 1.1, eq:main, and the abstract: "Its universal rate is proportional to δ⁵/(1+log(\|A\|\|B\|))"); the frozen `threshold_parallel_repetition` proves exp(−κ₀δ¹³k/(1+log d))**. For 0 < δ < 1 the frozen bound is the larger number, and no choice of constants closes the gap: `runs/2026-12-02T0828Z/O/entangled/closure/Gap.lean` (`frozen_rate_weaker`, standard axioms) proves that for every pair of positive constants there is δ ∈ (0, 1) at which the frozen bound exceeds the paper's for every k ≥ 1 and d ≥ 1. Disclosure: scope document 277 states the δ¹³ rate as what is formalized but does not say that the paper's δ⁵ theorem is not; `CONTENTS.md` item 277 gives no rate; the paper itself remarks (introduction, line 168) that "the weaker rate κ₀δ¹³/(1+log d) already follows from Theorem 1.1" and that the δ⁵ theorem uses Song's conditioning lemma (ECCC 2026) as an input. Otherwise the frozen statement says what the paper says (finite games with correlated μ, finite-dimensional pure-state strategies with POVMs as PSD matrices, joint POVMs on k-fold strings, ⌈(v+δ)k⌉₊ threshold, every strategy and the supremum, 0 < δ < 1 − v, k ≥ 1, `entangledValue` an `sSup` of a set bounded by 1). The cubic rate for fixed μ is outside the scope (disclosed). Closures of the readers' structure (games, strategies) not attempted: they would close only the δ¹³ form, which no reader states. Replay not yet dispatched) | **the Lean statement proves δ¹³, the paper's Theorem 1.1 and abstract claim δ⁵; the scope document gives δ¹³ without saying δ⁵ is not formalized** |
| O104 | Lech's multiplicity conjecture (`DuttaDomain`; scope document 194) | **NOT DONE (disclosed: Lech's conjecture itself has no Lean statement)** (run 2026-12-02T0828Z: read 3/3; the frozen `dutta_domain` is the paper's Corollary (Dutta multiplicity ≥ e(D) over complete Noetherian local domains of characteristic p, short complexes as cochain complexes of finite free modules in degrees −d … 0 with finite-length homology and H₀ ≠ 0, Frobenius by `extendScalars (iterateFrobenius)`, the Dutta limit as `Tendsto` plus `limUnder`), which scope document 194 says is all that is formalized ("The paper's full flat-local result in arbitrary characteristic is outside it"); `CONTENTS.md` item 194's Lean link sits under the headline "Lech's multiplicity conjecture" (an index-gate lead, see Index check). Closures not attempted (readers' matrix complexes vs `CochainComplex (ModuleCat R) ℤ`; Hilbert–Samuel multiplicity as a predicate vs the frozen definition). Replay not yet dispatched) | disclosed coverage: the conjecture is not formalized, only the Dutta corollary |
| O105 | Hardness of finding large independent sets in three-colorable graphs (`IndependentSets`; scope document 106) | **NOT DONE** (run 2026-12-02T0828Z: read 3/3 (all three readers use Mathlib's `Turing.TM2ComputableInPolyTime`, with their own encodings; NP-hardness rendered three ways); frozen statement not yet read by the orchestrator; closures not attempted. Replay not yet dispatched) | not yet examined |
| O106 | Counterexamples to Auslander–Reiten and Tachikawa's second conjecture (`AuslanderReiten`, `Tachikawa`; scope document 199, two papers) | **NOT DONE, replay pending** (run 2026-12-02T1228Z: read 3/3 (brief e7b19ab, readings committed alone 20c2ae7). **Tachikawa Theorem 1.1 closed 3/3**, with the sentence after it (Ext(M, M ⊕ A) = 0: a symmetric algebra is self-injective, proved by Baer's criterion) and the conjecture's failure; the frozen `SymmetricOver` pair of identities gives every reader's bimodule identity. **Auslander–Reiten Theorem 1.1 closed for readers B and C in full** (every sentence, persistence under every field extension, together), and for reader A **conditionally on one bridge** (`EightBridge`: R/J ≃ F⁸ ⇒ exactly eight isomorphism classes of simple modules; reader A states the eight simples, the frozen statement only the quotient; standard, not yet proved here). Links (`runs/2026-12-02T1228Z/O/ar/closure/Closure.lean`, 32 theorems, standard axioms): Ext is the same `Abelian.Ext` (Subsingleton ⇔ every element 0; Ext of products by `Ext.addEquivBiprod`); the frozen ℤ-indexed `TotallyAcyclicWitness` is each reader's Gorenstein-projective complex after reindexing n ↦ −n (A, B) and removing reader C's `HEq`; its Hom-exactness into every projective covers Hom(−, Λ); `Ring.jacobson` = reader B's `TwoSidedIdeal.jacobson ⊥` = reader C's 1 − xy-unit radical; any action with the pure-tensor formula equals reader B's `actHom`. Readers' "conjectures fail" (all Artin algebras; algebraically closed fields of characteristic two, through `AlgebraicClosure`) closed 3/3; generator formulation closed for A, B; reader C's generator reading (every module a quotient of a power of Z ⊕ Λ) open (missing: Λ^ι maps onto any module). Disclosed, not in Lean: the Tachikawa paper's persistence and its endomorphism-algebra corollaries (Nakayama, Auslander–Gorenstein, Wakamatsu, finitistic dimension), which CONTENTS item 199 also lists under the Lean link; the scope document discloses them. Scans: AR 732 files (459 `local notation` lines, nothing else), Tachikawa 31 files (one `local notation`). Replays (run 46893174782): **O-auslander PASSED match, standard axioms, nanoda (8.47 million export lines), and the 32 closure theorems compiled at the pin with standard axioms; O-tachikawa PASSED match, axioms, nanoda**; leanchecker shards pending) | none (disclosed gaps only) |
| O107 | Mutually unbiased bases in dimension six (`MUBSix`; scope document 266, two papers; `HadamardCubeFiber` a supporting lemma, not read) | **NOT DONE (disclosed weaker Lean), replay pending** (run 2026-12-02T1228Z: read 3/3. **Fourier vanishing, "no seven bases" and N(6) ≤ 5 closed 3/3** (`runs/2026-12-02T1228Z/O/mub/closure/Closure.lean`, 17 theorems, standard axioms): each reader's cubic matrix is the frozen `tao` entry by entry (exponent 2 ≡ −1 since ω³ = 1); reader A's `¬ HadamardEquiv T H` is the frozen orientation by symmetry of equivalence (proved); readers B and C act by π⁻¹ (frozen statement applied at π.symm); readers' coordinate bases become `OrthonormalBasis` of `EuclideanSpace ℂ (Fin 6)`. The paper's headline N(6) = 3 (computer-assisted, binary64) is **not in Lean** (disclosed: "does not establish the paper's upper bound of three"); CONTENTS item 266 headlines N(6) = 3 under the Lean link, with the disclosure in the linked document. **Our own proof that three MUBs exist in ℂ⁶** (`three_mub_exist`: standard basis and two tensor products of 2- and 3-dimensional MUBs) makes every reader's "N(6) = 3" provably equivalent to "no four MUBs in ℂ⁶" (`gap_*_N6_eq_three_iff`): the unchecked part of the claim is exactly that sentence. Readers' extra facts (T Hadamard, α balanced) proved directly. Scan: 3,381 files (2.8 million lines), no hits. Replay O-mub dispatched with the closure (run 46893174782, running)) | none (disclosed gap, stated exactly) |
| O108 | Counterexamples to Ryser's covering conjecture (`RyserCovering`, `RyserOddExtensions`, `BalancedRyser`; scope document 162, two papers) | **NOT DONE, replay pending** (run 2026-12-02T1228Z: read 3/3. **Every reading closed 3/3, 24 + 2 theorems** (`runs/2026-12-02T1228Z/O/ryser/closure/Closure.lean` against `RyserOddExtensions` and `BalancedRyser`; `Closure2.lean` against `RyserCovering`, which cannot be imported with `RyserOddExtensions`: same declaration names), standard axioms: the covering paper's Theorem 1.1 (every large prime s ≡ 2 mod 3, odd n ≥ n₀(s) ≥ 3) is `RyserOddExtensions` exactly; `RyserCovering` (one prime, prime degrees) is weaker, disclosed; the balanced paper's Theorem 1.1 (|V_i| = q + 1, every vertex in an edge, τ = q + 1) is `BalancedRyser`; ν = 1 proved from "intersecting"; reader B's parts-as-types model reached through the fibres of the part map. **Coverage finding (undisclosed, now closed by our proof):** both papers' Corollary 1.2 (Gyárfás's tree-cover conjecture false at r = s^n + 1 and r = q + 1; trees, connected monochromatic subgraphs, maximal components) has no Lean statement, the scope document does not mention it, and CONTENTS item 162 presents it under the Lean link ("also disproves Gyárfás's monochromatic tree-cover conjecture"). This run derived all nine tree-cover readings from the frozen hypergraph statements in Lean (the papers' transfer: vertices = edges of H, colour = a part where two edges agree; components of a fixed edge give the upper bound, a connected monochromatic set fixes one part's vertex for the lower bound), so the claim now rests on OpenAI's replayed hypergraph proofs and our closure, not on prose. Brief defects (ours): the excerpts cut the definition of "intersecting" mid-sentence and omitted the balanced paper's line "Since ν(H) = 1 …"; all three readers completed both the standard way and said so. Scans: 217/219 files (7 `local notation`), 698 files, no other hits. Replays: first attempt stopped at `BLOCKER: packages ['all']` (our replay script read Lean's `import all M` as a package; fixed generally this run, which also unblocked O-koebe); re-run 46895945909: **O-ryserodd and O-ryserfixed PASSED (match, standard axioms, nanoda, leanchecker 4/4, closures at the pin with standard axioms)**; O-ryserbalanced replay PASSED (run 46893174782), leanchecker pending. Coverage script: 24/31, the 7 uncovered are the readers' conjecture definitions (`def … : Prop`), each used in a closed refutation theorem. Pin drift of Readings.ryser dispatched (run 46915593749)) | coverage: tree-cover corollaries under the Lean link, in no challenge (closed by our proof) |
| O109 | The hyperinvariant-subspace problem and invariant projections for irrational rotations (`HyperinvariantSubspaces`, `BackwardIntertwiners`, `IrrationalRotation`, `FiniteFactor`, `ContinuousCircleWeight`, `ProductBrown`; scope document 293, two papers) | **NOT DONE, replay pending** (run 2026-12-02T1228Z: read 3/3 (brief 31735de, readings committed alone d8f7417). **The hyperinvariant-subspace claim closed 3/3** (`runs/2026-12-02T1228Z/O/hyper/closure/Closure.lean`, against both `OAI.Hyperinvariant.main_theorem` and `OAI.BackwardIntertwiners.direct_algebra_corollary`; standard axioms at the pin and under our Mathlib): every reader's Corollary (both sentences), abstract and negation of the problem: the frozen `TransitiveCommutant` is every reader's "no nonzero proper closed hyperinvariant subspace"; the frozen quasinilpotence `‖Tⁿ‖^(1/n) → 0` includes n = 0 (‖1‖⁰ = 1, immaterial to the limit; readers shift to n + 1); `commutant T ≠ ⊤` is "proper"; the induced topology is every reader's strong operator topology; the readers' existential problem is instantiated at ℓ²(ℕ), proved separable and infinite-dimensional; reader B's power bound ⇒ quasinilpotence proved outright. The construction theorem (thm:direct-model, items 1–4) has no frozen statement (minor coverage; the scope document describes only the corollary). **Rotation paper: not closed.** Readers A and B quantify over every cyclic tracial representation of the rotation relations; the frozen `prescribed_irrational_counterexample` uses one concrete model (L²(circle; ℓ²(ℤ)), U a shift, V the orbit multiplier, `vonNeumannGenerated {U, V}`); the bridge needs GNS uniqueness, `vonNeumannGenerated` = double commutant, and the continuous functional calculus transported (open, listed in `EXTERNAL_BLOCKERS.md`). The closure writer's reading of the frozen model (single reading, a judgment link): it is the group-measure-space representation (VU = e^{2πiθ}UV, vacuum moments δ, cyclic), and the frozen conclusion is stronger than the paper's Theorem (adds nonzero, quasinilpotent, determinant zero). Reader C's model omits cyclicity of the trace vector, so it admits a reducible representation in which a nontrivial central projection commutes with every T_f: reader C's rotation readings are false as written (argued, not proved in Lean: reader error). `ContinuousCircleWeight` states only some angle θ (weaker than "every irrational θ"), covered by `IrrationalRotation`. Scans not yet run. Replays O-hyperinvariant (with closure), O-backward, O-rotation, O-finitefactor, O-circleweight, O-productbrown dispatched, run 46915430675) | none so far |
| O110 | The complete Crouzeix conjecture (`DirectCrouzeix`, `CompleteCrouzeix`, `CrouzeixHilbert`, `HilbertCrouzeix`, `StructuralCrouzeix`; scope document 325, two papers) | **NOT DONE, replay pending** (run 2026-12-02T1228Z: read 3/3. **The matrix inequality ‖P[A]‖ ≤ 2 max over W(A) of ‖P(z)‖ (every n, m ≥ 1, every degree, Kronecker base first, l² operator norms) and the sharpness of the constant two closed 3/3** (`runs/2026-12-02T1228Z/O/crouzeix/closure/Closure.lean`, standard axioms at the pin and ours): the frozen `rangeMaximum` is an `sSup` over W(A), nonempty and compact for n ≥ 1, proved equal to an attained maximum (no junk value); `uniform_sharpness` (one constant for all n, m, d) gives every reader's optimality (reader A's with max(c, 0)). W(A) compact, convex, containing the spectrum closed 3/3 (matrix and Hilbert forms). **Hilbert-space Corollary: polynomial inequality closed for reader B** (sup over W(A) and max over its closure, and the abstract's first sentence in every universe, H = {0} and m = 0 included; `Closure2.lean`: x ↦ Σ x_j ⊗ e_j is an isometry from the readers' ℓ²-sum into the frozen completed tensor product and intertwines P[A]); readers A and C open on the same bridge (their tensor models' unfolding); the rational extension, the holomorphic extension and the Hilbert optimality are stated in the frozen `CrouzeixHilbert` (holomorphic calculus through one C¹ contour, rational through `RatFunc`, optimality by an explicit 2 × 2 example) but the readers' variants (common denominators, power series, circle cycles) are not yet bridged: open. No frozen statement weaker than the papers (H any `Type u`, no separability). `StructuralCrouzeix` (optimal similarity) not given to readers; it cannot be imported with `CompleteCrouzeix` (both declare `OAI.CompleteCrouzeix.numericalRange`). Replays O-crouzeixdirect and O-crouzeixhilbert (with closures), O-crouzeixcomplete, O-crouzeixsupport, O-crouzeixstructural dispatched, run 46915430675) | none so far |
| — | Integral points on character varieties (`CharacterVarietiesAllSeamsSupport`) | **NOT STARTED** | observation (orchestrator only, not a blind reading): the family's only challenge is a lemma about the release's own `Diagram` structures (it imports OAI modules), not a statement of Theorem 1.1 in Mathlib terms; queued for the protocol |

## O1. The Quasi-Riemann Hypothesis — NOT DONE

Run 2026-11-27T0628Z. Files: `runs/2026-11-27T0628Z/O/qrh/`.

**Claims** (TeX, verbatim excerpts in `sources/`): 30 Sep (paper.tex, sha256 42a5ee0f…): "Every
finite-order Hecke L-function over F = Q(√−3) has no zero in Re s > 7/8. The same holds for every
Dirichlet L-function, including ζ(s). A pole at s = 1 for a principal character is allowed."
5 Oct (paper2.tex, sha256 d9a8f15a…): the same with **11/12**, Dirichlet L-functions defined for
**primitive** characters, plus "this rules out the existence of Landau–Siegel zeros".

**Frozen Lean statements** (three challenges, one family): ζ ≠ 0 for Re s > 7/8; every
`DirichletCharacter ℂ q` (all moduli, imprimitive included), `LFunction χ s ≠ 0` for Re s > 7/8 unless
χ = 1 ∧ s = 1; the release's own `HeckeFamily.LFunction χ ≠ 0` for Re s > 7/8 unless residue = 1 ∧ s = 1.

**Blind readings** (brief 0cd0d4b first; readings b3038bb alone): 3 readers × (ζ, Dirichlet all
characters, Dirichlet primitive, Hecke over Q(√−3) via every holomorphic f on ℂ∖{1} equal to the ideal
series on Re s > 1). All three independently found the edition difference (7/8 vs 11/12; all vs
primitive characters; pole sentence only on 30 Sep).

**Closed** (`closure/ClosureZeta.lean`, `closure/ClosureDirichlet.lean`, standard axioms, checked
locally against this repository's Mathlib; in the release's pin by the replay): every reader's ζ
reading at 7/8 ⟺ frozen (s = 1 covered by Mathlib's ζ(1) ≠ 0); every reader's all-character Dirichlet
reading at 7/8 ⟺ frozen; every reader's 11/12 readings (ζ, primitive Dirichlet) ⇐ frozen.

**Not closed (the blocking link):** the Hecke conjunct of every reading. The frozen statement uses the
release's own `Character` (a `MulChar (𝓞 ⧸ 𝔪) ℂ` trivial on units, with a period) and `LFunction`
(a theta-lattice Mellin construction `π^s Γ(s)⁻¹ Λ(s) / 6`). The release's library contains the bridges
a closure needs (`LFunction_eq_series`/`LFunction_eq_ideal_tsum` for Re s > 1, `continuedLattice_hasSum`,
`continuedLattice_differentiableAt` for s ∉ {0, 1}, `normForm x y = x² − xy + y²` with
`normForm_eq_absNorm_span`); missing is the correspondence between the readers' ray-class characters and
the release's `Character` (class number one of ℤ[ω], units of order 6). `coverage.py`: 0/6 reading
theorems closed (each is a conjunction with the Hecke part).

**Proof:** closure of the solution modules: 2,925 modules, 486,558 lines; imports two outside packages
(PrimeNumberTheoremAnd, rellich-kondrachov) — `replay.sh` now requires such packages at the release
manifest's pinned revisions (general fix, this run). Escape scan (`scan/closure.txt`): no `sorry`,
`axiom`, `native_decide`, `implemented_by` in the 2,926 files of the release's own closure (2,884
custom-syntax lines, local notation); the outside packages' 3 imported modules are not scanned (the
replay's axiom check covers them). Replay lines `O-qrh-zeta`, `O-qrh-dirichlet`, `O-qrh-hecke`
dispatched (run id in the run README).

**Consistency with target R:** Alpöge's frozen `DirichletLNonvanishingRightOfHalf` would imply the
release's Dirichlet and ζ statements at 7/8 (one-line Lean implication; not needed for either verdict).

## O2. Catalan's constant is irrational — NOT DONE (statement DONE, proof pending)

Run 2026-11-27T0628Z. Files: `runs/2026-11-27T0628Z/O/catalan/` (brief 850f128, readings 8e422fa).
Claim (introduction.tex, sha256 dfef42bb…): G = β(2) = Σ (−1)^j/(2j+1)², "Catalan's constant is
irrational". Frozen: `Irrational (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2)`.
Readers A, B, C: 7 claim theorems (G irrational; β(2) irrational; L(2, χ₋₄) = G; L(2, χ₋₄) not rational;
L(2, χ₋₄) a real irrational). **All 7 closed** (`closure/Closure.lean`), including a proof here that
Mathlib's `LSeries` of `ZMod.χ₄` at 2 equals the frozen series (`catalan_LSeries`), so the statement is
about the constant the source names, by any of its three definitions. Each reader proved its series
summable (so `tsum` is not a junk 0). Replay line `O-catalan` dispatched.

## O3. Kaplansky direct finiteness in characteristic two — NOT DONE

Run 2026-11-27T0628Z. Files: `runs/2026-11-27T0628Z/O/kaplansky2/` (brief 850f128, readings 8e422fa).
Claim (01-introduction.tex, sha256 4abc0e82…): Theorem 1.1 (finite field of characteristic two,
finitely presented group with an element of odd prime order, a·b = 1 ≠ b·a in K[G]); and (lines 47–51)
"It gives a negative resolution of Gottschalk's conjecture for the group in Theorem 1.1", the transfer
"proved in full" in a later section. **Theorem 1.1: closed 3/3** (frozen ⟺ each reading; Fintype vs
Finite, "odd prime" vs "prime ≠ 2"). **Not closed: the Gottschalk consequence** — no comparator
challenge of this family states it (the odd-characteristic family's `OddKaplansky.MainClaim` does, with
`cellular b` injective and not surjective). A claim stated as proved with no Lean statement: reported, not
a mismatch of the Lean. Also not formalizable as stated: "specified by a terminating prescription"
(effectivity; reader A). Replay line `O-kaplansky2` dispatched.

## O4–O6 (run 2026-11-27T0628Z; brief 4fd330c, readings ee3c89e; files `runs/2026-11-27T0628Z/O/{plane5,ostmann,sqdiff}/`)

**O4, plane five-coloring.** Claim (introduction.tex, sha256 41222c5b…): "The Euclidean plane has no proper
five-coloring, even when arbitrary color classes are allowed. Consequently, 6 ≤ χ(ℝ²) ≤ 7." Frozen: no
`ℂ → Fin 5` with `‖p − q‖ = 1 → c p ≠ c q`. Closed (`closure/Closure.lean`, transport by the linear isometry
`Complex.orthonormalBasisOneI.repr` to `EuclideanSpace ℝ (Fin 2)`): each reader's no-five-coloring ⟺ frozen
(A with colours `Icc 1 5`, B with `dist`, C with `Fin 5`), and C's "no k < 6 works" ⇐ frozen. Uncovered
(5 of 9): every reading containing χ ≤ 7 — Isbell's seven-coloring, cited by the manuscript, not proved there
and not in any frozen statement. The solution closure is small: 70 files, 30,336 lines, no escape hits.

**O5, Ostmann.** Frozen: `A.Nontrivial → B.Nontrivial → ((A + B) ∆ primes).Infinite` on `Set ℕ`. 7/7 readings
closed (encard ≥ 2 ⟺ Nontrivial; explicit sumset = pointwise `+`; the "Equivalently" and intro forms follow).
The manuscript's Theorem 2.x ("two infinite summands") was outside the excerpt; its Lean counterpart, if any,
is not a headline. Closure: 4,358 files, 364,516 lines, imports PrimeNumberTheoremAnd and StrongPNT
(required at the manifest's revisions); 161 custom-syntax hits, no other.

**O6, square-difference-free sets.** Frozen: `∃ c C, 0 < c ∧ ∀ N ≥ 1, ∀ A ⊆ [1, N] (Finset ℤ),
square-difference-free → |A| ≤ C N^(1−c)`. 6/6 closed (A both ways on `Finset ℤ`; B, C on `Finset ℕ` via the
cast, frozen ⇒ reading; the "Equivalently" forms as contrapositives with the same constants). Closure: 81 files,
24,221 lines, no escape hits.

Escape scans of O2–O6 closures: `runs/2026-11-27T0628Z/O/scan/` (O2: 988 files, 574,902 lines, imports
PrimeNumberTheoremAnd; O3: 126 files; none with sorry/axiom/native_decide).

## O7–O9 (run 2026-11-27T0628Z; brief f0cdc21, readings 194ff62; files `runs/2026-11-27T0628Z/O/{smallcm,falconer,piexp}/`)

**O7, small Cohen–Macaulay modules — a coverage finding.** Claim (paper.tex, sha256 76d8de92…): Theorem 1.1, "There
exists a three-dimensional complete Noetherian normal local domain R containing ℂ, with residue field ℂ, such that
no nonzero finitely generated R-module has depth three", which "disproves the domain form of the small
Cohen–Macaulay module conjecture". The family's only comparator challenge, `OAI.SmallCM.candidate_ring_properties`,
states the existence of a ring with the listed ring-theoretic properties and nothing about modules. Its solution
(11 files, 7,844 lines) uses the paper's completed cone ring as the witness, but the *statement* is met by any
regular complete local ℂ-algebra of dimension 3 (ℂ⟦x,y,z⟧; classical, not proved here in Lean — Mathlib lacks
Krull dimension and completeness of multivariate power series). All 9 reading theorems of the three readers
(the theorem, the disproof of the conjecture, and the conjecture as a `Prop`) are UNCOVERED. What the release's
Lean certifies for this family is a support lemma, not the result.

**O8, Falconer.** Frozen: `∀ d ≥ 2, ∀ E compact ⊆ EuclideanSpace ℝ (Fin d), (d : ℝ≥0∞)/2 < dimH E →
0 < volume {r | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}`. 3/3 closed both ways. Closure: 2,384 files, 185,097 lines,
no escape hits.

**O9, π.** Frozen: the "more precisely" inequality (with `2 ≤ Q`) ∧ `sSup {ν > 0 | infinitely many r : ℚ with
den ≥ 2 and 0 < |π − r| < den^(−ν)} = 2` (real `sSup`). Closed for every reader: the inequality (readers A, C add
`0 < q`, implied) and μ(π) = 2 in each reader's form (A: `EReal` sSup and `IsLUB`; B: `EReal`; C: `ℝ≥0∞` iSup) —
a real `sSup` equal to 2 forces the set nonempty and bounded, and rationals of denominator ≥ 2 correspond to
coprime pairs (p, q), q ≥ 2 (`pairs_eq_image`, `SP_eq_SF`). Uncovered: the abstract's Flint–Hills corollary
(no Lean statement). Closure: 869 files, 94,948 lines, no escape hits.

## O10 (run 2026-11-27T0628Z; brief f3fee82, readings b1b49e5; files `runs/2026-11-27T0628Z/O/noncoord/`)

Claim (paper.tex, sha256 60993c0b…): Theorem 1.1 — for the explicit F of (eq:xyz)–(eq:F) in ℂ[h,u,v,w],
R/(F) ≅ ℂ^[3] and ∇F(2, 0, −1/2, 1/2) = 0, so F is not a coordinate; Corollary 1.2 — for every n ≥ 4 some
f ∈ ℂ[z₁,…,zₙ] has ℂ[z]/(f) ≅ ℂ^[n−1] and is not a coordinate. Frozen: Corollary 1.2 only. Closed: every
reader's corollary (A, C both ways; B, whose "coordinate" uses the first variable only, frozen ⇒ reading), and
reader C's identity x² + y³ = h·s. Uncovered: the readings of Theorem 1.1 (9 of 13). **Small-case test of the
manuscript (this run, Lean, standard axioms):** typed from the TeX, F has x² + y³ = h·s identically, F(P) = −1,
and each partial derivative of F vanishes at P (`deriv_h/u/v/w` via the exact cofactor identities
F(P + t eᵢ) = −1 + t²·Gᵢ(t), checked by `ring`) — the stated critical point is right. Solution closure:
15 files, 1,445 lines, no escape hits.

## O4 corrected; O11–O13 (run 2026-11-27T0628Z; brief 877840e, readings 0b756ff)

**O4, corrected.** The family has a second comparator challenge, `PlaneColoring.properColoring_seven` (a
seven-colouring of `EuclideanSpace ℝ (Fin 2)`, the cited Isbell bound; solution 9 files, 519 lines). With both
frozen statements every reading closes (`plane5/closure/ClosureBounds.lean`: A's χ as least colourable n, its
unpacked form and its Mathlib `chromaticNumber` form of the unit-distance graph, B's `IsLeast` form, C's
seven-colourability). `replay.sh` gained `@Module` EXTRA entries (an outside module copied and built with the
closure) so one closure can combine a family's two frozen statements on one replay line (`O-plane7`).

**O11, K_r-free graphs.** Frozen: `∀ r ≥ 4, ∃ c > 0, ∀ V G, G.CliqueFree r → 2 ≤ averageDegree G →
c n log d / d ≤ G.indepNum` (`averageDegree = 2|E|/n`). Closed frozen ⇒ each reading (A: own indepNum as a
`Finset.sup`, own edge count over `Sym2`, own K_r-freeness; B: an independent set of that size, `Nat.card` of
the edge set, an explicit `0 < n`; C: own α and K_r-freeness): edge counts and average degrees equal,
`CliqueFree` from each reader's form, Mathlib's `indepNum` realised by an independent set. Solution closure:
31 files, 5,539 lines, no escape hits — small for the claim (the log log d factor of Shearer's bound removed
for every r ≥ 4); the replay decides whether it checks.

**O13, simple amenable group.** Frozen: `∃ G, Infinite G ∧ Group.IsFinitelyPresented G ∧ IsSimpleGroup G ∧
FolnerAmenable G` (the source's Følner condition). Closed frozen ⇒ each reading (finite presentation via
`exists_mulEquiv_presentedGroup`; simplicity with and without nontriviality; the Følner sets with the readers'
symmetric differences). Solution closure: 550 files, 84,848 lines, 6 custom-syntax hits.

## O14–O16 (run 2026-11-27T0628Z; brief 3fe4368 with exact paths and "no wildcards" — no reader saw another family's
file this time; readings c0c63963; closures b810f86b)

**O14, sunflowers.** Frozen: `∀ r ≥ 3, ∃ C : ℕ, 1 ≤ C ∧ ∀ k α (F : Finset (Finset α)), (all k-sets) → C^k < |F| →
F has an r-sunflower` — uniform families, which is the Erdős–Rado sunflower conjecture. The manuscript states it for
sets of size *at most* k, with B_r = 2^{C H⁴ L^{5/2}}. Closed (`sunflower/closure/Closure.lean`, standard axioms):
reader C's bounded-size form from the uniform one by splitting F into its k + 1 layers (B = 2C); readers A and B's
forms over a possibly infinite `Set` of sets (finiteness part of the conclusion) from C's, since a set family whose
finite subfamilies are bounded is finite; reader A's `M_r(k) ≤ B_r^k` (a supremum in ℕ∞) the same way.
Uncovered: the three quantitative readings and reader C's quantitative `M_r(k)` bound — the explicit B_r is the
manuscript's own content beyond the conjecture and has no Lean statement. Solution closure: 7,272 files, 885,263
lines (external packages Lemmata, FixedPointTheorems); scan: 34 `admit` hits, all an identifier named `admit`
(scan_escapes.py now reports `admit` apart from `sorry`), 21 `partial def` metaprograms, no `debug.` options.

**O15, Littlewood polynomials.** Frozen: `∀ η > 0, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∃ ε (±1 reals), ∀ |z| = 1,
|∑ ε_k z^k| ≤ (1 + η)√N` — the manuscript's "Equivalently" form. Closed for every reader (frozen ⇒ reading).
The headline "lim m_N = 1" needs also m_N ≥ 1, which the source gives as known (orthogonality, ‖P‖₂² = N) and
which no frozen statement carries; first recorded as uncovered (3/6), then closed the same run
(`littlewood/closure/ClosureLimit.lean`, standard axioms): ∑_{j<N} |P(ω^j)|² = N² at the N-th roots of unity, so
some e(j/N) has |P| ≥ √N, hence each reader's m_N ≥ 1 (reader A's `inf'` over `ℤˣ` signs and `⨆` over ℝ;
reader B's `⨅` over a subtype; reader C's `sInf`/`sSup` over images); with the upper bound from the frozen
statement, a squeeze gives the limit. 6/6. Solution closure: 24 files, 9,315 lines, no escape hits.

**O16, dyadic Erdős similarity.** Frozen: for 0 < η < 1 a compact E ⊆ [0, 1] of measure > 1 − η with
x + s·2^{−n} ∉ E for some n ≥ 1, for every x and s ≠ 0. Closed frozen ⇒ each reading, both forms (5/5). Solution
closure: 75 files, 8,455 lines, no escape hits.

## Replays read at 09:18Z (runs 45961122008, 45963613011, 45966220553, 45969890573)

- PASSED (match, axioms, nanoda): O-kaplansky2, O-plane5, O-plane7 (coverage COMPLETE), O-piexp, O-cliquefree
  (coverage COMPLETE), O-noncoord. Leanchecker shards: kaplansky2 3/4 OK, plane5 3/4 OK, others pending.
- O-catalan, O-ostmann: the solution's build failed (PrimeNumberTheoremAnd's `Catalan.Consequences` and the
  modules above it). Both jobs ran before replay.sh applied OpenAI's `patches/<pkg>-lean4341.patch` (2cb101a);
  re-dispatched. Their leanchecker shards failed on the same build (bad imports), not on a check.
- O-sqdiff: match and axioms PASSED; nanoda aborted (`thread 'thread_0' has overflowed its stack`). Ours, not
  the proof's: replay.sh now gives nanoda's worker threads 1 GiB; re-dispatched. Leanchecker shards 2 and 4 OK.
- O-smallcm: match and axioms PASSED; the blind readings do not elaborate under OpenAI's Mathlib pin
  (`IsLocalRing.depth` is newer). The verdict does not depend on them (no closure exists); re-dispatched without.
  General lesson: a reading written against our Mathlib may not compile at an outside pin — the replay line then
  checks the readings under our pin only, and says so.

## O17–O19 (run 2026-11-27T0628Z; brief 9c41e72, readings 990145b; files `runs/2026-11-27T0628Z/O/{llogl,unitdist,finfty}/`)

**O17, Fourier series in L log L.** Claim (01-introduction.tex, 61ad5332…): for every complex f ∈ L log L(𝕋),
𝕋 = ℝ/2πℤ with dμ = dx/2π, S_N f → f off a measurable null set, along the full sequence. Frozen: the same on
`AddCircle (2π)` with `haarAddCircle`, Mathlib's `fourierCoeff` and `fourier`, hypotheses `AEStronglyMeasurable`
and integrability of ‖f‖ log(2 + ‖f‖). Closed frozen ⇒ each reading (`llogl/closure/Closure.lean`): A's
(ofReal 2π)⁻¹ • volume and B's ofReal(1/2π) • volume equal `haarAddCircle` (`volume_eq_smul_haarAddCircle`);
A's character, the descent of t ↦ e^{ikt}, equals `fourier k`; the readers' lower-integral hypothesis gives the
frozen `Integrable`. Solution closure: 156 files, 29,665 lines, no escape hits — small for the claim (the L log L
endpoint of Carleson–Hunt, open since Kolmogorov's L¹ counterexample); the replay decides.

**O18, unit distances.** Claim (00-introduction.tex, 25a795fb…): absolute 0 < C, 1 ≤ β < 4/3 with u(n) ≤ C n^β
for all n; equivalently u(n) = O(n^{4/3−δ}). Frozen: the bound, u as the `sSup` of `Sym2` unit pairs. Closed
for every reader, both forms (6/6): a bijection between 2-element unit subsets and `Sym2` unit pairs (A, C), set
equality (B); big-O with δ = 4/3 − β. Solution closure: 40 files, 28,113 lines, no escape hits.

**O19, universal F∞ group.** Claim (introduction.tex, 069ab99e…): Theorem 1.1, an F∞ group into which every
finitely presented group embeds; Corollary 1.2, f.g. G embeds iff recursively presented. Frozen: Theorem 1.1
with `HasTypeFInfinity` (Hausdorff, connected, CW structure on univ with finitely many cells per dimension,
π₁ ≃* H, a surjective covering from a contractible space). Closed: every reader's Theorem 1.1 (readers B and C
ask less of the cover, A also continuity; A and C's own finite presentations give Mathlib's
`Group.IsFinitelyPresented`). Uncovered: Corollary 1.2 (4 readings). Solution closure: 50 files, 19,991 lines, 5
custom-syntax hits.

## O20–O22 (run 2026-11-27T0628Z; brief 893ed69, readings 1e43daa; files `runs/2026-11-27T0628Z/O/{mahler,ramsey,hadamard}/`)

**O20, symmetric Mahler.** Claim (introduction.tex, 64a324e8…): for n ≥ 1 and every origin-symmetric convex
body K ⊂ ℝⁿ, |K||K°| ≥ 4ⁿ/n!, with equality iff K is a linear Hanner body. Frozen: the inequality, on
`Fin n → ℝ` with a coordinate polar, as `toReal` products. Closed for every reader (frozen ⇒ reading): A in
`Fin n → ℝ` directly; B and C in `EuclideanSpace` via the volume-preserving `EuclideanSpace.equiv`, under which
their inner-product polar is the coordinate polar; the frozen real bound gives the readers' ℝ≥0∞ bound
(`ofReal a.toReal ≤ a`). Uncovered: the equality case (3 readings). Solution closure: 229 files, 21,379 lines,
5 custom-syntax hits.

**O21, Euclidean Ramsey.** Claim (01-introduction.tex, 55d8307a…): the Classification theorem (A is Ramsey iff a
matrix P over F ⊗_ℚ F satisfies the tensor evaluation identities and m_F(P_αβ) = δ_αβ), and in prose: subtransitive
sets are Ramsey; ≤ 5 points on a circle are Ramsey; finite Ramsey sets are spherical (cited, EGMRSS). Frozen:
three challenges, each on enumerations `Fin s → ℝ^d`; they cannot be imported together (each redeclares
`Congruent` and `Ramsey`), so the closures are split by challenge. Closed: (iii) for every reader, (ii) for
reader B (`enum`/`ofSet`/`toSet` carry a set's Ramsey property to an injective enumeration's and back).
Uncovered: the Classification (3 readings), (i) (3), (ii) for A and C (stated for circles in ℝ^m; a closure needs
a congruence of the circle into the plane — not attempted this run). Coverage prints 4/13: reader B's
`HasTensorMatrix` is a `def … : Prop` counted as a reading; the claims are 4/12. Solution closures: 39 files,
7,653 lines, no escape hits (all three).

**O22, circulant Hadamard.** Claim (introduction.tex, 54c2d276…): for n > 0 a real circulant Hadamard matrix of
order n exists iff n ∈ {1, 4} (Ryser's conjecture); corollary: for n > 1 a Barker sequence of length n exists iff
n ∈ {2, 3, 4, 5, 7, 11, 13}. Frozen: Theorem 1.1 (`Fin n` subtraction) and the even Barker case (separate
challenge; the two cannot be imported together). Closed: every reader's Theorem 1.1 (both directions of the
existence statements: A asks the signs of h, given by the first row; B and C index by `ZMod n`, carried by
`ZMod.finEquiv`). Uncovered: Corollary 1.2 (3). Solution closures (both): 73 files, 9,773 lines, no escape hits.

## Replays read at 10:25Z

- PASSED (match, standard axioms, nanoda): O-catalan (with the dependency patch; 7/7 COMPLETE), O-falconer (3/3
  COMPLETE), O-falconer-planar, O-kaplansky2-fg, O-smallcm (proof only), O-dyadic (5/5 COMPLETE), O-littlewood
  (6/6 COMPLETE; leanchecker 4/4 → **O15 DONE**), O-llogl (3/3), O-unitdist (6/6), O-finfty (3/7). Leanchecker
  4/4: O-noncoord, O-littlewood; 3/4 with the 4th lost to "the hosted runner lost communication": O-kaplansky2,
  O-plane5 (re-dispatched); O-sqdiff shards 1 and 3 lost the same way.
- **O-amenable: our closure failed at OpenAI's Mathlib pin** (`IsSimpleGroup.eq_bot_or_eq_top_of_normal` takes
  the normality explicitly there, as an instance in ours): A_thm and C_thm printed `sorryAx` and the job failed —
  the gate held. Fixed to elaborate at both pins (`first | … hN | …`); re-dispatched. General lesson: closures are
  written against our Mathlib and judged at the outside pin; only the replay at the pin counts.
- O-qrh-*: every earlier failure predates the dependency patches (RellichKondrachov type mismatches, a lake
  cache fetch); the patched runs are still going.

## O23–O25 (run 2026-11-27T0628Z; brief c5c91a5, readings 1d9fc2b; files `runs/2026-11-27T0628Z/O/{jacobsthal,singlefold,latticecov}/`)

**O23, Jacobsthal.** Claim (introduction.tex, 94390ede…): h(k) ≤ C k²/(log log 3k)² for every k ≥ 1, h(k) = sup of
Jacobsthal's j(n) over ω(n) ≤ k; it answers Jacobsthal's question h(k) ≪ k². Frozen: some m with the covering
property for every n with ω(n) ≤ k and m ≤ C k²/(log log 3k)². Closed for every reader (their j(n) ≤ m as m is
admissible; sup ≤ m), both forms; the quadratic one from the same frozen statement since log log 3k ≥ log log 3 > 0
(e < 3). The family's second challenge (`erdos_970_quadratic`) cannot be imported with the first; replayed alone.
Solution closure: 819 files, 152,494 lines (PrimeNumberTheoremAnd, StrongPNT, AbsorptionCutoff), 55
custom-syntax hits.

**O24, single-fold representations.** Claim (main.tex, 1872e660…): every r.e. S ⊆ ℕⁿ (n ≥ 1) has m ≥ 1 and
P ∈ ℤ[A, W] with exactly one witness w ∈ ℕ^m on S and none off S (Matiyasevich's single-fold conjecture); corollary:
undecidability of solvability under an at-most-one-solution promise. Frozen: Theorem 1.1 (`REPred`, existence iff
membership, witness uniqueness at every input). Closed for every reader (A and C count with `encard`, B with
`∃!`). Uncovered: the Corollary (3). Solution closure: 28 files, 7,598 lines, 4 custom-syntax hits — small for the
claim; the replay decides.

**O25, lattice covering.** Claim (overview.tex, 99f45ea7…): an absolute C with, for n ≥ 2 and every convex body K,
a full-rank lattice Λ with K + Λ = ℝⁿ and vol K / det Λ ≤ C n log n. Frozen: the same with Mathlib's `IsZLattice`
and `ZLattice.covolume`. Closed for every reader: A (Λ = Aℤⁿ, det A ≠ 0) and C (ℤ-span of a linearly independent
family) from a ℤ-basis of L indexed by `Fin n` (rank n) and `covolume_eq_det`; B in `EuclideanSpace` by pulling L
back along the volume-preserving `EuclideanSpace.equiv` (`covolume_comap`). Solution closure: 41 files, 25,913
lines, no escape hits.

## O26–O28 (run 2026-11-27T0628Z; brief 6a2ff84, readings e0665a9; files `runs/2026-11-27T0628Z/O/{steinitz,doubling,siegel}/`)

**O26, Steinitz–Bergström.** Claims (introduction.tex, 84a36d95…): signed prefixes ≤ C√d (1.1); zero-sum orderings
≤ C√d (1.2); "the constant in Theorem 1.1 also suffices here". Frozen: one C with both. Closed: 1.1, 1.2 and the
common-constant form for every reader (8). Uncovered: the "every constant" reading (3; A, B and C each wrote it).
Solution closure: 29 files, 15,082 lines, no escape hits.

**O27, doubling Hilbert subset.** Claims (main.tex, 3eac74d0…): a subset of real ℓ₂ with doubling constant ≤ 76800
and no bi-Lipschitz embedding into any ℝ^k at any distortion (the Lang–Plaut question, negative); a compact
obstruction with universal doubling constant in every infinite-dimensional real Banach space (stated in prose,
Section 8). Frozen: both, as two challenges (open balls; scale a > 0, distortion D ≥ 1). Closed for readers A and C
(an embedding at distortion D < 1 is one at distortion 1). Not closed: reader B (closed balls) — the source's
"balls" is ambiguous; the Lean takes open balls. Solution closures: 28 files, 4,664 lines, no escape hits.

**O28, Landau–Siegel zeros.** Claim (paper.tex, b011ba9c…): an absolute c > 0 with (1 − β) log q ≥ c for every real
zero β ∈ (0,1) of every primitive nonprincipal real Dirichlet L-function of conductor q ≥ 3. Frozen: the same with
Mathlib's `DirichletCharacter.LFunction` (the continuation — pinned in target R by the identity theorem), real
values as zero imaginary parts. Closed for every reader, and reader A's conductor form (4/4). Solution closure:
306 files, 69,818 lines (PrimeNumberTheoremAnd), 56 custom-syntax hits. The claim is one of the central open
problems of analytic number theory; the replay decides whether the proof checks.

## Correction, 11:07Z: two "no Lean statement" findings withdrawn (our error)

The O20 and O21 findings sent to Alexander at 10:30Z ("Mahler: equality case has no Lean statement";
"Euclidean Ramsey: the Classification theorem has no Lean statement") were **wrong**. Each family has further
comparator challenges that I had not listed: I mapped families to challenges by taking the challenges near the
current size threshold, not by the solution module's directory. Listing every challenge by solution directory
(`OAI.<Area>.<Family>.*`) shows:

| family | challenges | missed |
|---|---|---|
| O20 Mahler | `MahlerConjecture`, `SymmetricMahlerEquality` | the equality case (Hanner bodies) |
| O21 Euclidean Ramsey | `EuclideanRamsey` (Classification), `…Spherical`, `…Circle`, `…Transitive`, `…Nine`, `…Quadratic` | the headline and two consequences |
| O5 Ostmann | `OstmannPrimes`, `OstmannComplete` (inverse Goldbach; no two infinite summands) | further claims (O5's readings closed 7/7 against `OstmannPrimes`) |
| O15 Littlewood | `AsymptoticallyMinimalLittlewood`, `LittlewoodFiniteFlatness` | a second statement (O15's readings closed 6/6 against the first) |

Every other "no Lean statement" finding (O3 Gottschalk, O7 small CM, O9 Flint–Hills, O10 explicit F, O14 explicit
B_r, O19 Corollary 1.2, O22 Barker lengths, O24 Corollary, O26 every-constant form) was re-checked against the full
list by solution directory and a keyword search of all 425 challenge files (Gottschalk, surjunctive, Flint, Hills,
Barker, Hanner, recursively, REPred, Higman, Steinitz, …): no further challenge states those claims.
General fix: `scripts/external/family_challenges.py` lists a family's challenges by solution directory; a coverage
verdict cites its output.

After the correction (11:14Z): reader A's equality case closed against `symmetric_mahler_equality`
(`mahler/closure/ClosureEquality.lean`: A's Hanner polytopes equal the frozen ones by induction both ways; the
`ℝ≥0∞` equation is the frozen real one since 0 < vol K < ∞); reader B's Classification closed against
`EuclideanRamsey.classification` (`ramsey/closure/ClosureClassification.lean`: B's criterion indexed by `Fin (d+1)`
is the frozen one indexed by `Option (Fin d)` under `finSuccEquiv`; the frozen extra hypothesis 1 ≤ d follows from
two distinct points). Not yet: B and C's equality case, A and C's Classification (their coefficient fields are
other terms for the same field; the tensor-ring transport is not written). Replay lines added for every missed
challenge (O-mahler-eq, O-ramsey-class, O-ramsey-nine, O-ramsey-quad, O-ostmann-complete, O-littlewood-flat).

## O29–O31 (run 2026-11-27T0628Z; brief 0aae0c4, readings fbb30b3; files `runs/2026-11-27T0628Z/O/{ramsey5,henon,sepquot}/`; `family_challenges.py`: one challenge each)

**O29, r(5,t).** Claim (introduction.tex, d7ffbe8e…): ∃ C > 0, ∀ ε > 0, eventually t⁴/(log t)^{3+ε} ≤ r(5,t) ≤ C t⁴/(log t)³;
hence (4 log t − log r(5,t))/log log t → 3. Frozen: both, with `ramsey` = sInf over `SimpleGraph (Fin n)`. Closed for
every reader: each reader's r(s,t) equals the frozen `ramsey` (A, C: cliques/independent sets of given cardinality;
B: `¬CliqueFree` of G and Gᶜ via `isNClique_compl`). Solution closure: 482 files, 73,678 lines, no escape hits.

**O30, Hénon–Lane–Emden.** Claim (01-introduction.tex, 6f100de2…): no positive u, v ∈ C²(ℝⁿ∖{0}) ∩ C(ℝⁿ) solving
−Δu = |x|^A v^p, −Δv = |x|^B u^q off 0 when (n+A)/(p+1) + (n+B)/(q+1) > n − 2 (n ≥ 2, p, q > 0); corollary: the
unweighted Lane–Emden conjecture. Frozen: Theorem 1.1 (`Laplacian.laplacian`, `ContDiffOn ℝ 2` off 0, continuity).
Closed for every reader, both: the corollary follows in Lean from the frozen theorem (A = B = 0, the hypothesis
times n, |x|⁰ = 1). Solution closure: 96 files, 12,709 lines, no escape hits.

**O31, separable quotient problem.** Claim (introduction.tex, 743da2df…): ZFC proves (i) 𝔠 real-valued measurable ⇒
SQ_𝔽 and (ii) CH ⇒ ¬SQ_𝔽; hence independence relative to a measurable cardinal. Frozen: (ii) only. Closed: reader
A's (ii). Not closed: (i) for every reader (no Lean statement); (ii) for B (stated for every `RCLike 𝕜`) and C
(a type equal to ℝ or ℂ with an arbitrary `RCLike` instance) — true readings, but transporting the frozen ℝ/ℂ
statement along an `RCLike` isomorphism is not written; coverage also lists reader A's `CH` definition. Solution
closure: 51 files, 14,178 lines, 2 custom-syntax hits.

## O32–O34 (run 2026-11-27T0628Z; brief 08b11e5, readings 9c11aab; files `runs/2026-11-27T0628Z/O/{boonehigman,cancellation,c0absorb}/`; one challenge each)

**O32, Boone–Higman.** Claim (introduction.tex, 48b68815…): a finitely generated group has decidable word problem
iff it embeds in a finitely presented simple group. Frozen: the same (`ComputablePred` on words for some finite
generating family; `Group.IsFinitelyPresented`, `IsSimpleGroup`; universe-polymorphic). Closed at universe 0: B, C
(C's decider is a total `Computable` Bool function — `ComputablePred.computable_iff`), A's "some family" form (A's
finite presentations and simplicity converted both ways). Not closed: A's "every generating family" variant and A's
statement for G in higher universes (A puts H in `Type`). The simplicity conversions are written to elaborate at
both Mathlib pins (`IsSimpleGroup.eq_bot_or_eq_top_of_normal` changed signature). Solution closure: 47 files,
37,197 lines, 6 custom-syntax hits.

**O33, affine cancellation.** Claim (01-introduction.tex, 73508976…): A = ℂ[p,s,u,F,J]/(H) is a 4-dimensional domain
with A[w] ≅ ℂ[5 variables] and A ≇ ℂ[4 variables] (Zariski cancellation fails over ℂ in dimension 4); corollary:
H is a coordinate of P[w] but not of P. Frozen: Theorem 1.1 (plus finite type). Every reader wrote the same
variables in the same order: their A is the frozen A by `rfl`. Closed: Theorem 1.1 (A's four parts and conjunction,
B, C). Uncovered: Corollary 1.2 (3). Solution closure: 55 files, 5,573 lines, no escape hits.

**O34, c₀ absorption.** Claim (01-introduction.tex, 13bfea3a…): a separable real Banach Z with no closed subspace
isomorphic to c₀ and an onto bi-Lipschitz Z ⊕_∞ c₀ → Z (Kalton's Problem 2, negative). Frozen: with "no
bounded-below linear map c₀ → Z", plus further properties. Closed: reader C (a closed copy of c₀ would give such a
map). Not closed: A and B (c₀ as a subspace of ℓ^∞; the isometry with `C₀(ℕ, ℝ)` is not written). Solution closure:
34 files, 7,918 lines, no escape hits.

## Replays read at 12:00Z

PASSED (match, standard axioms, nanoda): O-amenable (3/3 COMPLETE, with the fixed closure), O-ostmann (7/7
COMPLETE), O-qrh-dirichlet, O-qrh-hecke, O-mahler (3/6), O-hadamard (3/6), O-barker, O-ramsey-sph, O-ramsey-circle,
O-ramsey-trans; leanchecker shards queued behind the runner limit. O-sqdiff's re-run lost its runner ("received a
shutdown signal", exit 143) after match and axioms — infrastructure; re-dispatched. Queued: R-sernau-grh/compact
(dedicated re-run for the leanchecker shards), O23–O34 lines and the missed challenges.

## O35–O37 (run 2026-11-27T0628Z; brief 4494e17, readings 3f45e7b; files `runs/2026-11-27T0628Z/O/{oddkaplansky,borsuk,matroid}/`)

**O35, Kaplansky in odd characteristic.** Claim (01-introduction.tex, 726e3c3b…): with m = C(1200, 600) and p the
least h > 1 dividing (m!)² + 1, p is an odd prime and there are a field of order p⁴, a finitely generated group
with torsion and a, b ∈ K[G] with ab = 1 ≠ ba. Frozen: the same (p = `Nat.minFac`, both numbers `@[irreducible]`;
plus characteristic p and an injective non-surjective cellular map). Closed for every reader (4/4): `Nat.find`
(A), `sInf` (B, C) and A's least-integer form all equal `minFac` for any n ≥ 2; the frozen m is reached by `unseal`
and `rfl` on the identical term — generating `sourceM`'s equation lemma, or stating C(1200,600) inside `rw`,
exceeds the recursion limit (a trap for closures: nothing about the huge numbers may be reduced). Solution closure:
138 files, 18,517 lines, 12 custom-syntax and 2 `partial` hits.

**O36, Borsuk in dimension nine.** Claim (introduction.tex, 379065fa…): X = {uuᵀ : ‖u‖ = 1}, in the 9-dimensional
trace-one hyperplane of Sym₄(ℝ) with the Frobenius metric, is compact of diameter √2 and not coverable by ten
subsets of smaller diameter. Frozen: the same in `EuclideanSpace ℝ (Fin 4 × Fin 4)`. Readers work with `Matrix`
and the Frobenius norm (A: Mathlib's scoped instance; B, C: written by hand); closures need the isometry between the
two and are not written this run. The readers' second theorem (a set in ℝ⁹) is not stated in the Lean. Solution
closure: 269 files, 78,964 lines, 148 custom-syntax hits.

**O37, infinite matroids.** Claim (01-introduction.tex, 8abfb85a…): a countably infinite E with two self-dual
matroids, no independent covering, no packing/covering partition; Corollary 1.4: both partitional, intersection
fails. Frozen: `main` and `partitional_intersection_counterexample` (second challenge). Readers use Mathlib's
`Matroid`; B writes contraction onto C as `M ／ (E \ C)`, A and C as (M✶ ↾ C)✶ like the frozen one; closures not
written this run. Solution closures: 33 files, 4,477 lines, no escape hits.

O37 update (`matroid/closure/Closure.lean`): every reader's Theorem 1.1 closed against `main` — a reader's
partition gives the frozen `HasPackingCovering` (closure of S in M ↾ P equal to P with S ⊆ P is `Spanning`; reader
B's contraction M ／ (E \ C) is the frozen (M✶ ↾ C)✶ when C ⊆ E, by `dual_delete_dual` and `delete_eq_restrict`);
reader A's "the conjecture is false" follows. 6/12; the six Corollary 1.4 readings await a closure against
`InfiniteMatroidCorollaries`.

## Correction 2, run 2026-11-27T1248Z: every gap re-checked against OpenAI's scope documents (PROMPT 11, "Target O correction")

**Method (general, `scripts/external/family_map.py`).** At the pin, `lean/formalization.yaml` does not link challenges to
papers: its `sources` list 186 papers and its `status.main_results` 225 challenges by config, with no paper id on any
result (Catalan's paper, for one, is not a source at all). The paper ↔ challenge link is in OpenAI's scope documents
`lean/docs/NNN.md` (248; linked from `CONTENTS.md` as "[Lean]"): each names its papers and lists its challenges under
"Comparator links" — 424 of the 425 challenges are linked (`MatrixFields` is not). `family_map.py` reads these documents:
a family is the challenge list of its scope document, whatever the names or directories, and the document's sentences
that limit coverage are printed as the DISCLOSED lines. `--contents` compares each CONTENTS item carrying a Lean link
with its document and flags an item whose headline belongs to a paper the document does not cover (26 leads over the
whole release, unread; two read here: 084 and 197). A gap is a finding only if **undisclosed**: the scope document,
`CONTENTS.md` or the paper presents it as formalized, or nothing says it is not. A result the paper cites rather than
proves is not a coverage gap of the formalization.

| # | earlier gap | challenges by scope document | class now |
|---|---|---|---|
| O1 | editions differ (7/8 vs 11/12) | 003: + `SiegelZeros` (= O28, another paper) | disclosed (CONTENTS 003); not a finding |
| O3 | Gottschalk consequence unstated | 197: + `GroupRingDeterminant` (another paper), `OddKaplansky` (= O35) | refutation of Gottschalk is in the family's Lean (`OddKaplansky`); char-2 G's own corollary unstated: undisclosed, minor |
| O3/O35 | — | 197 | **new, undisclosed (index):** "torsion-free … over 𝔽₂ … even without torsion" under the Lean link; no Lean statement says torsion-free or 𝔽₂; `KaplanskyFinitelyPresented.lean:10` asserts torsion |
| O7 | headline not stated | 195 | disclosed (`docs/195.md`, verbatim above); not a finding |
| O9 | Flint–Hills unstated | 017 | disclosed; not a finding |
| O10 | no Lean names F | 049: + `CommutingDerivations`, `StableCoordinateFour` (another paper) | **withdrawn: wrong** — `CommutingDerivations` names F; "F is not a coordinate" closed 3/3. R/(F) ≅ ℂ^[3] for the named F unstated: undisclosed, minor |
| O14 | explicit B_r unstated | 379 (seven papers) | disclosed ("remains unformalized"); not a finding |
| O16 | none | 084 | **new, undisclosed (index):** CONTENTS 084 and the document's title present the geometric case for every q ∈ (0,1); the Lean is the dyadic case only |
| O19 | Corollary 1.2 unstated | 250: + `BooneHigman` (= O32), `SimpleOvergroups` (another paper) | disclosed; not a finding |
| O21 | (withdrawn 11:07Z) | 172: **seven** challenges, + `GrahamSpherical` (missed) | kites' non-subtransitivity cited, not proved: not a gap |
| O22 | odd Barker lengths unstated | 179 | disclosed; not a finding |
| O24 | undecidability corollary unstated | 242 | disclosed; not a finding |
| O26 | every-constant form | 097 | not a gap (document states the one-constant form) |
| O31 | (i) unstated | 323 | disclosed; not a finding |
| O33 | stable-coordinate corollary unstated | 047 | disclosed; not a finding |
| O36 | ℝ⁹ unstated | 156 | not a gap (`projectorSet ⊆ traceOneSymmetric` is stated; ℝ⁹ transport is our link) |
| O15, O18, O20, O25, O29, O34 | — | further challenges belong to other papers of the same document (`PinnedDistances`, `GeneralMahler`, `SymmetricPolar`, `CoveringDensity`, `SharpLogRamsey`, `LipschitzEquivalence`), except O15's `LittlewoodFiniteFlatness` (already recorded) | unchanged |

**Corrected list.** Of the twelve "parts missing" or "headline missing" entries reported (O3, O7, O9, O10, O14, O19,
O22, O24, O26, O31, O33, O36), **none is an undisclosed mismatch in a Lean statement**: eight are disclosed scope limits
(O7, O9, O14, O19, O22, O24, O31, O33), two are not gaps (O26, O36), one was wrong (O10), and O3's is mostly covered
(Gottschalk is refuted in the family's Lean by `OddKaplansky`). What remains undisclosed: two **index** overstatements (CONTENTS 197:
torsion-free over 𝔽₂; CONTENTS 084: every ratio q) — the Lean link sits on a headline the Lean does not state, while the
scope text describes the Lean accurately — and two minor unstated corollaries (O3's G non-surjunctive; O10's
R/(F) ≅ ℂ^[3] for the named F). Referee (Sonnet, raw files only, adversarial): confirmed all five facts with file and line.

## Index check, run 2026-11-27T1248Z: CONTENTS headlines under a Lean link that no Lean statement states

`family_map.py --contents` flagged 26 of the 246 Lean-linked CONTENTS items (heuristic: the scope document's title is
closer to a paper the document does not formalize than to any it does). Each was read against its CONTENTS headline,
its scope text and the theorem statements of every challenge it links (197, 084, 150, 095, 207 here; the other 21 by a
Sonnet auditor given exact paths, spot-checked here on 058, 182, 184, 307, 365). **Not a defect of any Lean statement:**
every scope text describes its Lean accurately. The defect is in the index: the "[Lean]" link sits on a headline whose
main claim no linked Lean statement states, and the scope text never says that claim is outside.

| item | headline claim under the Lean link | what the Lean states | verdict |
|---|---|---|---|
| 197 | finitely presented **torsion-free** group, algebra over **𝔽₂** not directly finite | finite field of char 2; `KaplanskyFinitelyPresented.lean:10` asserts an element of odd prime order | overstatement (doc title too) |
| 084 | geometric case, **every q ∈ (0,1)** | q = 1/2 only (`DyadicAvoidance`) | overstatement (doc title too) |
| 150 | billiard flow **weakly mixing** | ergodic (`IrrationalTriangleBilliard.lean:108-117`: invariant sets have measure 0 or 1) | overstatement (doc title too) |
| 095 | hyperbolicity cones **not spectrahedral shadows** (no semidefinite lift; Projected Lax disproved) | cone ≠ PSD region of a linear pencil (`HyperbolicCones.lean:67`): not spectrahedral; no lift statement | overstatement (doc title too) |
| 207 | **ℓ¹**-Bass conjecture for every group | complex Bass trace over ℂ[G] (`BassTrace.lean`); no ℓ¹(G) | overstatement (doc title too) |
| 058 | Kollár–Pardon classification of semialgebraic universal covers | a bounded semialgebraic domain with cocompact proper action is a bounded symmetric domain (`SymmetricDomains.lean:47`) | overstatement |
| 082 | annular r-variation bounds, the symmetric L³×L³×L³ estimate | maximal hard-truncation estimate (`TriangularHilbert.lean:50`) | overstatement |
| 182 | every intersective polynomial h, and prime arguments | squares only, h(m) = m² (`SquareDifference.lean:10`) | overstatement |
| 184 | Alon–Krivelevich–Sudakov coloring O_F(Δ/log Δ) | only the K_r-free independence bound (`CliqueFreeLog.lean:11`) | overstatement |
| 186 | hypergraph threshold widths, nonmonotone influence | graphs only (`SharpThreshold.lean:51`) | overstatement |
| 218 | Ising universality, SLE₃ interface limits | a finite-graph likelihood-ratio bound (`BufferedIsing.lean:98`) | overstatement |
| 256 | Howie's conjecture (nonsingular systems over any group) | Kervaire-type injectivity for one unimodular relator (`Kervaire.lean:31`) | overstatement |
| 262 | **finite-matrix** potentials and **all equality cases** | scalar W, sharp constant, attainment (`LiebThirring.lean:82`) | overstatement |
| 307 | **maximal** coarse assembly not rationally injective | the reduced (ordinary) assembly (`CoarseAssembly.lean:6629`); reduced failure does not imply maximal failure (μ_red = λ ∘ μ_max) | overstatement |
| 337 | Cartan–Hadamard isoperimetry in manifolds, equality case | CAT(0) filling inequality, optimal constant (`SharpCAT0Filling.lean:135`) | overstatement |
| 356 | Gigli's characterization of Alexandrov curvature | a weak-Hessian transfer lemma in RCD(K,N) (`WeakHessian.lean:220`) | overstatement |
| 365 | joint metric and connection recovery from one boundary patch | only the scalar-conductivity nonuniqueness companion (`Conductivity.lean:77`) | overstatement |
| 149, 009, 066, 210, 247, 260, 347, 363 | — | scope text says the remainder is outside (149 only implicitly) | disclosed |
| ~~247~~ (in the row above) | residual finiteness and 2-power orders (headline of the 5 October manuscript) | periodic `St_12(R)` only (`PeriodicGroup.lean`, `Periodic`) | **corrected run 2026-12-02T0028Z: overstatement, undisclosed** — the scope text's "remainder is outside" covers only the nil-algebra and radical-algebra conclusions; the 247 entry above stays for the record (row O75) |
| 109 | — | the Lean bound n(log n)^{1/2+o(1)} is stronger than the headline's | matches |

**17 of the 246 Lean-linked CONTENTS items** (two in our families: 184 = O11's document, 182 = O6's) put the Lean link on a
headline the Lean does not state, five of them with the unformalized claim in the scope document's own title. The
heuristic finds only items whose document title points at another paper; the other 220 items are unchecked for this
pattern (next step: every item, auditor batches).

### Index check, second pass: the other 44 items that bundle papers the Lean document does not cover

Three Sonnet auditors (exact paths, no web, briefs identical to the first pass), one reader per item; checked here
against the challenge files: 143, 076, 271, 251, 015.

- **Index overstatements (26):**
  - **143:** "Resolves the uniform boundedness assertion in Hilbert's sixteenth problem" for every real planar polynomial
    field. The Lean is the quintic Liénard family only: at most 2 limit cycles, and 2 attained
    (`QuinticLienard.lean:39-42`).
  - **076 (O15's document):** "ultraflat … merit factors tend to infinity, disproving Turyn's conjecture". The Lean has
    the max bound and L^p flatness only.
  - **271:** "Bloch's T^{3/2} law with its exact coefficient". The Lean has spontaneous magnetization only
    (`Heisenberg.lean:206`).
  - **251:** "equivalent to strong Ulam stability". The Lean has Dixmier's problem only.
  - **015:** quartic and sextic packets. The Lean has prime degree only.
  - **033:** Campana, Popa.
  - **039:** Seshadri constants in dimension ≥ 3 and in characteristic p. The Lean has surfaces.
  - **090:** Riesz, Coulomb and sphere energies.
  - **104:** deterministic quasipolynomial algorithms. The Lean has one randomized algorithm.
  - **114:** integer polymatroids. The Lean has equal-rank matroids.
  - **116:** positive characteristic.
  - **119:** the Hellinger conjecture (auditor moderately confident).
  - **122:** the decoder upper bounds. The Lean has lower bounds only.
  - **175:** graph decompositions.
  - **211:** LQG for q ≤ 4, Liouville Brownian motion, spectra. The Lean has q > 4 only.
  - **212:** no bigeodesics.
  - **215:** the O(3) continuum limit.
  - **220:** finite-range-dependent environments.
  - **222:** jamming and bi-orthogonal disorder.
  - **227:** autocorrelation limits (minor).
  - **263:** Z + CM binding and first-ionization bounds.
  - **289:** the counterexamples. The Lean has the positive stability result.
  - **291:** equivariant Jiang–Su stability.
  - **348:** the nonnegative-curvature classification and the L² gap. The Lean has positive curvature.
  - **361:** the ℝ³ metric for every large k.
  - **378:** the E^NP circuit lower bound (minor: the ETH disproof itself matches).
- **Disclosed (13):** 032, 117, 157, 206, 229, 235, 237, 240, 261, 267, 290, 353, 359.
- **Matches (4):** 003, 107, 342, 376.
- **Unsure (1):** 238 (the Ω(log N) lower bound).

**Total over both passes: 43 of the 246 Lean-linked CONTENTS items carry the Lean link on a headline claim that no linked
Lean statement states, and their scope text does not say so.** That count includes 2 minor items and 1 moderately
confident one. The other 176 items have one paper each and the same document; they are not yet audited for a headline
stronger than the Lean.

**What this means.** In about one in six items, the claim a reader of the index sees next to "[Lean]" is not the claim
the Lean checks. The scope documents are accurate, but they list what is formalized and rarely what is not. The
general gate: for each item, require an explicit line for every headline claim, either "stated in Lean (challenge,
theorem)" or "not formalized".

Second readers (Opus, two auditors, same brief, independent of the first): **all 28 single-reader overstatements of the
second pass and of the first pass's auditor-only items confirmed** (082, 186, 218, 256, 262, 337, 356, 033, 039, 090,
104, 114, 116, 119, 122, 175, 211, 212, 215, 220, 222, 227, 263, 289, 291, 348, 361, 378); 238 resolved as MATCHES
(Θ(log N) is stated: `ThorpRemaining.lean:543`). Every one of the 43 now rests on two readers, or on one reader plus a check
of the challenge files here. Readers note two implications counted as stated: Kervaire from the unimodular-relator
injectivity (256) and the symmetric trilinear estimate from the maximal bound by Hölder (082).

### Index check, third pass: the remaining 176 single-paper items (eight Sonnet first readers, two Opus second readers on every non-match)

- **Index overstatements (8):** both readers agree on each.
  - **047:** the Dolgachev–Weisfeiler fibrations. The Lean states only ring-level cancellation.
  - **079:** maximal Bochner–Riesz, paraboloid and cone restriction, Schrödinger smoothing, Nikodym.
  - **091:** the B-conjecture.
  - **180:** the Pfaffian three-edge-path form. The Lean states planar Barnette.
  - **183:** the k-dependent k-set bound. The Lean states one uniform n^{4/3−ε} bound under extra genericity.
  - **230:** finiteness of the gauge measure, i.e. Schramm's exact gauge. The Lean states positivity only.
  - **299:** the Dadarlat–Toms answer, borderline: the Lean states only the criterion.
  - **350:** growth faster than λ^{1/2+ε₀} in dimension five. The Lean states only an unbounded ratio.
- **Minor (11):** a sharpness remark, a standard corollary, or a consequence through a cited theorem: 072, 089, 097 (O26's document: Θ(√d) needs a lower bound the Lean lacks), 162, 172 (O21: the LRW disproof rests on LRW's own cited non-subtransitivity), 246, 273, 274, 297, 303, 326.
- **Disclosed (33):** 017, 027, 052, 087, 088, 096, 103, 126, 131, 152, 159, 161, 179, 191, 194, 195, 199, 242, 244, 252, 266, 269, 272, 276, 280, 281, 287, 301, 312, 323, 367, 371, 373.
- **Matches:** every other item.
- **Scope documents that contradict their own links (they understate the Lean; not overstatements):**
  - 087 says "the nonsymmetric Mahler conjecture … not included" but links `GeneralMahler`.
  - 167 says "the separate unit-distance power-saving theorem is not included" but links `PlanarUnitDistances`.
  - 243 says "witnessed-symmetric-choice … not included" but links `WitnessedChoice`.
  - 052 is inconsistent on integrability.

**Final count, all 246 Lean-linked CONTENTS items read by two readers:**

- **51 overstate the Lean.** Their headline under "[Lean]" makes a main claim that no linked Lean statement states or
  obviously implies, and the scope text does not say so.
- 11 have a minor version of the same gap.
- 54 disclose their gaps.
- The other 130 match.

The single most consequential is item 143: "Resolves the uniform boundedness assertion in Hilbert's sixteenth
problem", where the Lean covers quintic Liénard systems only.

Limits of this verdict:

- It judges the index, not the proofs.
- Each "overstatement" says only that the Lean does not state the headline. It does not say the headline is false.
- Every judgment is a reading by model readers. Two readers agree on each verdict, but none of these verdicts is
  closed in Lean.


## O38–O40 (run 2026-11-27T1317Z; brief d66b2e9, readings committed alone; files `runs/2026-11-27T1317Z/O/{fixedpoint,anderson,erdosap}/`)
`family_map.py` first (one challenge each; scope documents 328, 261, 159). Readers A (Opus), B (Sonnet), C (Haiku);
reader C ran one `ls` of the brief's directory (family names only). Closures compiled locally against the frozen
statements (standard axioms): O38 3/3 Theorem 1.1, O39 3/3 conclusion (i), O40 3/3 Corollary 1.2. Escape scans
(`scan/`): O38 86 files, no hits; O39 1 file, no hits; O40 4,774 files with 11,722 `local notation` lines and no other
hits. Readers' remaining claims (O38 Corollary 1.2; O39 (ii)–(iv); O40 Theorem 1.1, threshold) have no Lean
statement: disclosed for O39 and O40, not mentioned for O38's corollary.


## O41–O43 (run 2026-11-27T1317Z; brief c15d791, readings committed alone; files `runs/2026-11-27T1317Z/O/{hadwiger,listhadwiger,rokhlin}/`)
Closures compiled locally against the frozen statements, standard axioms: O41 3/3 "Hadwiger's conjecture is false";
O42 3/3 Theorem 1.1; O43 1/3 explicit Theorem 1.1. Scans: O41 288 files, O42 53 files, no hits; O43 13 files,
32 `local notation`/syntax lines, no other hits. Both frozen junk-value risks were checked rather than assumed: the
Hadwiger number is an `sSup` (bounded: proved) and the list chromatic number an `sInf` (nonempty: proved by Hall).

## O44–O46 (run 2026-11-27T1428Z; brief 0ed6b5c, readings committed alone at 2dc1534; files `runs/2026-11-27T1428Z/O/{seymour,zerodiv,moat}/`)
Families chosen by `family_map.py`, smallest challenge first among the unread ones; 066 (bounded klt complements, 37
lines) was skipped for now: its only challenge is a supporting lemma stated with the release's own definitions
(`closedChartFieldRetraction`, `normalizedWeights`), and the scope document says the headline is outside the Lean.
Closures compiled locally against the frozen statements (our Mathlib), standard axioms: O44 3/3 both directions;
O45 3/3 Theorem 1.1 and 3/3 "conjecture false", 1/3 "Moreover"; O46 3/3 on each of its three claims. Scans: O44 43
files, O46 41 files, no hits; O45 123 files, 204 `local notation` lines and no other hits.
Brief defect (ours): the O44 excerpt ended one line before the directed-triangle sentence; readers A and B wrote
that theorem from memory and said so, C left it out. Those two are not readings and were not closed. Reader C
wrote torsion-freeness as Mathlib's `IsMulTorsionFree` (equal powers of commuting elements are equal); it is
proved equivalent to the frozen "no nontrivial element of finite order" for groups (`tf_iff_mulTorsionFree`).

## O47–O49 (run 2026-11-27T1428Z; brief 7bfe069, readings committed alone at 9426459; files `runs/2026-11-27T1428Z/O/{logbm,tingley,sensitivity}/`)
Closures compiled locally against the frozen statements (our Mathlib), standard axioms: O47 3/3 Theorem 1.1;
O48 3/3; O49 3/3 on each sentence of Theorem 1.1. O49's abstract claim (fixed exponent) is closed 3/3 against
`OAI.Paper320.fixed_power_separation` in a separate module that imports the solution instead of the challenge
(`ClosureAlpha.lean`); locally it was compiled against a stub of that theorem's statement copied from the source
(sorry in the stub only), so its axioms are standard only once the replay builds it on the real solution.
Scans: O47 one file of 24,490 lines with 57 `local notation` lines; O48 67 files and O49 42 files, no hits.
Reader C wrote its files under `O47/`, `O48/`, `O49/` instead of the brief's family names; moved unchanged before
the readings commit.

## O50–O52 (run 2026-11-27T1428Z; brief 44efa61, readings committed alone at 54a69e1; files `runs/2026-11-27T1428Z/O/{propeller,superstring,hyperbolic}/`)
Closures: O52 reader A closed and reader B refuted (`B_false`); O50's inequality closed 3/3 after the density
theorem for `stdGaussian` was proved here (the blocker recorded first, then fixed in the same run); standard axioms,
locally. O51 has no closure: composition of polynomial-time TM2 machines (`EXTERNAL_BLOCKERS.md`). Scans: O50 47 files, 15 `local notation` lines, nothing else; O51 51 files and
O52 29 files, no hits.

## O53–O55 (run 2026-11-27T1428Z; brief 35bb25e, readings committed alone at 227bcf5; files `runs/2026-11-27T1428Z/O/{turing,hochschild,kadisonkastler}/`)
Closures: O55 readers A and B, standard axioms, locally; O53 3/3, O54 readers A, B and O55 reader C (run 2026-11-27T1628Z, `runs/2026-11-27T1628Z/O/{turing,hochschild}/Closure.lean`, `…/kadisonkastler/ClosureC.lean`); O54 reader C blocked (see the row). Scans: O53 974 files
and O54 372 files, no hits; O55 2,652 files, 191 `local notation`/syntax lines and one `opaque` with a given value.

## O56–O58 (run 2026-11-27T1628Z; brief 5dfa7d5, readings committed alone at 14b6065; files `runs/2026-11-27T1628Z/O/{primegaps,powerfree,finitistic}/`)
Order: the remaining challenges smallest first, families by `family_map.py`; 126 (perfect matching, superpolynomial
Lean vs exponential paper, disclosed) passed over for families whose whole headline is stated. Closures compiled
locally against the frozen statements (our Mathlib), standard axioms: O56 6/6, O57 6/6, O58 Theorem 1.1 2/3 and
Corollary 1.2 2/3 (reader C blocked, `EXTERNAL_BLOCKERS.md`). Scans: O56 56 files and O57 63 files, no hits; O58
588 files, 217 `local notation` lines, nothing else. Reader C reported one refused `grep` of Mathlib (it defined
projective dimension from the text instead).

## O59–O61 (run 2026-11-27T1628Z; brief da5a1fc, readings committed alone at 9a09d32; files `runs/2026-11-27T1628Z/O/{starheight,elliott,permanent}/`)
Closures compiled locally against the frozen statements (our Mathlib), standard axioms: O59 3/3; O60 9/9 against
`OrdinaryTwoPointCorrelations` and 3/3 against `OrdinaryElliott` (Theorem 1.2); O61 8/8. The O60 closures are one
module of lemmas (frozen theorems as hypotheses) and one instantiation module per challenge, so the replay of one
challenge never meets the other's `sorry`. Scans: O59 37 files, O60 2,167 files (with PrimeNumberTheoremAnd and
StrongPNT), no hits; O61 51 files, 12 `local notation` lines. Readers A and B each report one refused Bash `grep`
of Mathlib (they used the Grep tool instead).

## O62–O64 (run 2026-11-27T1628Z; brief 5b216ff, readings committed alone at fad688a; files `runs/2026-11-27T1628Z/O/{kadison,thintree,brennan}/`)
Closures compiled locally against the frozen statements (our Mathlib), standard axioms: O62 Theorem 1.1 3/3, O63
3/3; O64 not written. Scans: O62 1,472 files (see the row), O63 736 files with 28 `local notation` lines, O64 141
files, no hits. Re-scan of every earlier target-O and S solution with the two new patterns (meta commands,
instance-attribute removals): O-sunflower's closure has five `run_cmd liftTermElabM` blocks that build proof terms and
add them with `addDecl` (kernel-checked; not an escape); O-ostmann, O-jacobsthal, O-siegel and O-erdosap remove an
instance inside proof files (statement elaboration is fixed by the comparator); nothing else.



## O64–O66 (run 2026-11-27T1828Z; brief 52864f2, readings committed alone at 26cb697; files `runs/2026-11-27T1828Z/O/{brennan,strict,projection,automata}/`)
Closures written by Opus subagents (closure only; readers were blind) and compiled locally against the frozen
statements (our Mathlib), standard axioms only; O64 and O66 re-compiled independently by the orchestrator (17 and 21
theorems, `[propext, Classical.choice, Quot.sound]`). Scans: O65 103 files, O66 41 files, no hits. No statement
mismatch in the three families. Open links that rest on Mathlib gaps, not on OpenAI: the Hausdorff normalisation
(reader C, O65), the existence of the projection body as a convex body (reader B, O65), R_20(T_20) = c_20 (link between
two O65 challenges). Small-case checks: O65's exact value recomputed (121·184756 = 22355476, 21·1048576 = 22020096);
c_2 = 6 matches the triangle's |ΠK| = 6|K|.

## O67–O69 (run 2026-12-02T0028Z; brief `runs/2026-11-27T1828Z/O/BRIEF_O67_O69.md` committed by run 1828Z before any reader, readings committed alone at e843ed4; files `runs/2026-11-27T1828Z/O/{sidorenko,barnette,immersion}/`)
Readers A (Opus), B (Sonnet), C (Haiku), each alone; families mapped with `family_map.py` (one challenge each).
Closures written and compiled by the orchestrator locally against the frozen statements (our Mathlib), standard
axioms only: O67 Theorem 1.1 3/3 plus reader A's caption; O68 3/3; O69 3/3 plus reader A's remark. Scans: O67 35
files (one `local notation`), O68 31 files (none), O69 1883 files (four `local notation`), no other hits.
Reader C noted that the brief's line range 279-345 for the Sidorenko excerpt does not exist (the excerpt file has 158
lines; it contains the marked table): brief defect (ours), no effect on the readings (all three entered the same
22 faces, proved equal to the frozen table).
Disclosed gaps: O67's forcing corollary (scope document 161: "outside this statement"); O69 asks for an immersion,
not an embedding, and imposes no orientability (scope document 333, matching the manuscript's Theorem 1.1).
Undisclosed: O67's two amplification corollaries (row O67). Pin drift (`scripts/external/pin_drift.sh`, new this
run): reports in `runs/2026-12-02T0028Z/drift/`.

## O70–O72 (run 2026-12-02T0028Z; brief 38948f6 committed before any reader, readings committed alone at 11fa3ae; files `runs/2026-12-02T0028Z/O/{lpdim,foulkes,ptf}/`)
Families chosen by `family_map.py` scope documents, smallest challenge first among the 155 unread documents
(066 skipped as before: support lemma only). Readers A (Opus), B (Sonnet), C (Haiku), each alone. Closures written and
compiled locally by the orchestrator against the frozen statements (our Mathlib), standard axioms only: O70 10 theorems
(A 3/4, B 3/3, C 3/4 plus C's existence where the frozen statement gives it), O72 3/3, O71 none (Mathlib gap, row
O71). Scans: O70 44 files, O71 63 files, O72 22 files, no hits.

## O73–O75 (run 2026-12-02T0028Z; brief 32230c1 committed before any reader, readings committed alone at 2ce94bd; files `runs/2026-12-02T0028Z/O/{sparsecut,halving,burnside}/`)
Next three unread scope documents, smallest challenge first (117, 183, 247). The O75 brief included the 5 October
manuscript that CONTENTS item 247 lists, so readers stated its theorem; it has no Lean statement (row O75). Closures
compiled locally by the orchestrator, standard axioms: O73 3/3, O74 Theorem 1.1 3/3, O75 PAPER 1 Theorem 1.1 5/5.
Scans: O73 55 files (58 `local notation`), O74 47 files (none), O75 63 files (two `opaque` with values, 19 local
attribute changes, 5 `local notation`).

## O76–O78 (run 2026-12-02T0028Z; brief 95c6523 committed before any reader, readings committed alone at eee4522; files `runs/2026-12-02T0028Z/O/{naimark,hotspots,entropy}/`)
Next three unread scope documents, smallest challenge first (297, 369, 329). Scans: O76 16 files, O77 31 files (21
`local notation`), O78 52 files: no hits. Pin drift: all 74 Readings modules of the manifest at the start of this
batch (`runs/2026-12-02T0028Z/drift/`); these three families' readings are not yet in it.


## O79–O81 (run 2026-12-02T0428Z; brief 4f44b2b committed before any reader, readings committed alone at 1d0a1ab; files `runs/2026-12-02T0428Z/O/{massaction,classicalon,cotype}/`)
Families chosen by `family_map.py`, smallest challenge first among the unread ones, in the order run 2026-12-02T0028Z
named (149, 215, 326). Closures compiled locally against the frozen statements (our Mathlib), standard axioms: O79 3/3,
O80 3/3, O81 3/3 on Theorem 1.1. Scans: no hits (71, 117, 125 files). The three manuscripts claim resolutions of named
open problems (Feinberg–Anderson boundedness and persistence; Polyakov's all-temperature decay for O(n), n ≥ 3; the
cotype–cotype conjecture under AP); each frozen statement says what its manuscript's Theorem 1.1 says. Whether the
proofs check is the replay's question (dispatched).
Same run, earlier families: O71 reader A closed through the new general isomorphism `SymPowIso`; O76 closed 3/3;
O78 readers A and B closed and O-entropy replay PASSED.

## O82–O84 (run 2026-12-02T0428Z; brief 75cd223 committed before any reader, readings committed alone at 448bfb1; files `runs/2026-12-02T0428Z/O/{riesz,isometric,symdomains}/`)
Families 081, 334, 058 by `family_map.py` order after 149, 215, 326. O82 closed 3/3 locally (standard axioms). O83 and
O84: readings committed; closures blocked by definition bridges Mathlib lacks (manifold derivative on an open subset;
holomorphic rank theorem), recorded in `EXTERNAL_BLOCKERS.md`. Proof replays of all three dispatched.

## O85–O87 (run 2026-12-02T0428Z; brief cef804d committed before any reader, readings committed alone at 512adf4; files `runs/2026-12-02T0428Z/O/{threshold,congruence,sqrtdeg}/`)
Families 186, 206, 192. O85 3/3 and O87 3/3 closed locally (standard axioms); O86 read, closures not attempted.
Proof replays dispatched (O85 re-dispatched with its closure).

## O97–O99 (run 2026-12-02T0828Z; brief 3f6d19e committed before any reader, readings committed alone at 5fa6de9; files `runs/2026-12-02T0828Z/O/{c1entropy,kahnkalai,matrixremoval}/`)
Families 151, 176, 190 by the order run 2026-12-02T0628Z named; `family_map.py` output read before the brief (one
challenge each). Closures compiled locally against the frozen statements (our Mathlib), standard axioms: O98 3/3,
O99 3/3 (the conjecture's negation). O97: the three readers independently found that Mathlib cannot state their
manifold (no `IsManifold` for finite products); the general fix `ManifoldPi.lean` was built and closes reader B's
manifold readings; the frozen challenge needs the pin's Mathlib to elaborate. Scans: no hits (201, 37, 61 files).

## O100–O102 (run 2026-12-02T0828Z; brief 26635a5 committed before any reader, readings committed alone at 1bc6fce; files `runs/2026-12-02T0828Z/O/{koebe,markov,liphilbert}/`)
Families 071, 327, 083 (the order run 2026-12-02T0628Z named). O101 closed 3/3 locally (standard axioms). O100 and O102:
frozen statements read by the orchestrator and found to say what the papers' Theorem 1.1 says; closures need the
bridges listed in their rows. Finding (coverage): O101's scope document presents Naor's answer and James–Enflo as
formalized; they are proved in the release but no challenge states them, and the packaged equivalences are outside the replayed module's imports.

## O103–O105 (run 2026-12-02T0828Z; brief 12ee9eb committed before any reader, readings committed alone at 52db266; files `runs/2026-12-02T0828Z/O/{entangled,lech,indepsets}/`)
Families 277, 194, 106 (`family_map.py`, the order run 2026-12-02T0628Z named). **Finding (O103): the Lean statement
proves the exponent δ¹³, the paper's Theorem 1.1 and abstract claim δ⁵**; proved that no constants close the gap
(`Gap.lean`). O104: disclosed (Lech's conjecture itself unformalized). O105: read only.



## O106–O108 (run 2026-12-02T1228Z; brief e7b19ab committed before any reader, readings committed alone at 20c2ae7; files `runs/2026-12-02T1228Z/O/{ar,mub,ryser}/`)
Families 199, 266, 162: the three smallest unread challenges by `family_map.py` scope documents (126 passed over as before). Excerpts written by the new `scripts/external/make_excerpt.py`. Closures written by Opus subagents (closure only; readers were blind) and compiled twice locally against the frozen statements (our Mathlib), standard axioms: O106 32 theorems (Tachikawa 3/3; AR B, C full, A conditional on `EightBridge`), O107 17 (Fourier, no-seven and N(6) ≤ 5 3/3; N(6) ≥ 3 proved), O108 26 (3/3 on every reading, tree-cover corollaries by our own transfer proof). No statement mismatch. Index check: items 199 and 266 list disclosed gaps under the Lean link; item 162 lists the tree-cover disproof, undisclosed in the scope document (row O108).

## O109–O110 (run 2026-12-02T1228Z; brief 31735de committed before any reader, readings committed alone at d8f7417; files `runs/2026-12-02T1228Z/O/{hyper,crouzeix}/`)
Families 293 and 325 (next smallest unread after 090, taken first because their headlines are named open problems: the hyperinvariant-subspace problem and the complete Crouzeix conjecture). Closures by Opus subagents, compiled at OpenAI's pin (pin environment of `pin_env.sh`) and under our Mathlib. No statement mismatch. The hyperinvariant claim and the matrix Crouzeix inequality with its sharpness say what the papers say (3/3); the rotation paper and the Hilbert-space extensions stay open on model bridges.
