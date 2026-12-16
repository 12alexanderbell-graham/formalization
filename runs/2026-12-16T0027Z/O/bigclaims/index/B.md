# Index gate, families 382–385, reader B (run 2026-12-16T0027Z)

Source: `/home/claude/ext/oai` at d8a83e95f, read only. For each family I read the `CONTENTS.md` paragraph (anchors
`family-382` … `family-385`, lines 9326, 9405, 9439, 9455), `lean/docs/38N.md` (the Scope prose and the Comparator
links table), and the cited theorem statements in `lean/ComparatorChallenges/*.lean` along with the definitions they
use. I did not judge any proof. For 385 I also read each preprint's README and abstract, only to find which paper
each headline claim comes from, because the scope document's exclusion is worded by paper ("the other three
papers"). I grepped `lean/OAI/` only where the brief asks.

Verdicts: STATED, DISCLOSED, UNDISCLOSED GAP, WEAKER, or N/A (a definition or a remark about method, not a theorem
claim).

## 382. Arithmetic tensor geometry, periods and transcendence

| # | headline claim (verbatim) | verdict | evidence |
|---|---|---|---|
| 1 | "Proves Schanuel’s conjecture over ℂ" | STATED | `Schanuel.lean:40-41` `schanuel`: ℚ-linearly independent `z : Fin n → ℂ` ⇒ `n ≤ trdeg ℚ (adjoin ℚ (range z ∪ range (cexp ∘ z)))` |
| 2 | "and its *p*-adic analogue for every prime." | STATED | `PadicSchanuel.lean:29-32` `trdeg_ge_rationalRank`: every prime `p` and `z : Fin n → ℂ_[p]` with `‖z i‖ < p^(-1/(p-1))` give rationalRank z ≤ trdeg. The convergence-disk restriction is the usual form of the *p*-adic conjecture, and the Scope prose states it |
| 3 | "In particular, *e* and π are algebraically independent." | STATED | `AlgebraicIndependenceEPi.lean:31-32` `AlgebraicIndependent ℚ ![e, π]` |
| 4 | "The complex case also implies the four exponentials conjecture." | STATED | `FourExponentials.lean:39-41` `four_exponentials_conjecture` (ℚ-independent pairs in ℂ ⇒ some `exp (x i * y j)` is transcendental). The strong form is at `ComplexFourExponentials.lean:12-14` |
| 5 | "The first-order theory of the real exponential field is decidable, answering Tarski’s question." | DISCLOSED | 382.md Scope: "They also do not state decidability of the real exponential field" |
| 6 | "The numbers π, ζ(3), ζ(5), … are algebraically independent," | STATED | `HoffmanBasis.lean:56-59` `algebraicIndependent_pi_oddZeta` over ℚ̄ (this is stronger than independence over ℚ) |
| 7 | "and Zagier’s dimension formula holds for multiple zeta values." | STATED | `ZagierMZV.lean:96-97` `zagier_conjecture`: `finrank ℚ (mzvSpanOfWeight n) = zagierDim n` for every n. The Hoffman basis with dimensions given by `1/(1-X²-X³)` over ℚ and ℚ̄ is at `HoffmanBasis.lean:62-65` |
| 8a | "The Mumford–Tate conjecture holds for abelian varieties … over finitely generated subfields of ℂ." | DISCLOSED | 382.md Scope: "The Comparator statements do not cover … the Mumford–Tate conjecture for abelian varieties." |
| 8b | "… and 1-motives over finitely generated subfields of ℂ." | UNDISCLOSED GAP (partial, minor) | No linked statement covers 1-motives, and the exclusion sentence names only abelian varieties. Because the abelian-variety case is already excluded, a reader can infer the more general case is missing too, but no sentence says so |
| 9a | "The conjectures of Leopoldt … hold for every number field and every prime." | STATED | `PadicLogarithms.lean:79-84` `leopoldt`: for every number field F, prime p and fundamental-unit system ε, the matrix `(log σ(ε i))` (σ : F →ₐ[ℚ] ℂ_[p]) has rank `Units.rank F`. This is equivalent to injectivity of E⊗ℚ_p → F⊗ℚ_p, i.e. Leopoldt |
| 9b | "The conjectures of … Gross–Kuz’min hold for every number field and every prime." | STATED | `PadicLogarithms.lean:93-104` `grossKuzmin_localNormLog`: for every F and p, the ℚ_p-span of the normalized-log local norms of p-units (units of 𝓞_F[1/p]) is exactly the sum-zero hyperplane in ⊕_{v∣p} ℚ_p. This is the local-norm formulation that the Scope prose also uses. I took it to be the recognized equivalent form and did not check that equivalence further |

## 383. Diophantine problems

| # | headline claim (verbatim) | verdict | evidence |
|---|---|---|---|
| 1 | "Proves the *abc* conjecture over every number field" | STATED | `SharpHigherABC.lean:50-63` `sharp_higher_abc`. Take n = 2 (then `P = 1`, so there is no exceptional hypersurface), b = 1 and E = F (the ratio field is F and `charge F F = 0`). Any nonzero a₀+a₁+a₂ = 0 in F then satisfies `tupleHeight a ≤ (1+ε)·radical a + C·cost u F`, with C uniform in F. The integer case is `ClassicalABC.lean:46-66` |
| 2 | "and an effective form of Vojta’s truncated height conjecture." | STATED | `TruncatedVojta.lean:282-292` `truncated_height_inequality`: smooth proper integral X/K, normal-crossings D, big A, degree ≤ r, a proper closed Z ⊇ D, and `h_{K+D} ≤ d(x) + N^{(1)}_D(x) + ε h_A + C`. Effectivity is `EffectiveVojta.lean:1047-1052` `solve_correct`: one partial recursive function returns a patch and polynomial cutting out a closed Z ≠ univ, plus a constant C > 0. Coverage of all problems by encodings is at :1040 |
| 3 | "For coprime positive integers with *a* + *b* = *c*, the least constant *K*<sub>ε</sub> in *c* ≤ *K*<sub>ε</sub> rad(*abc*)<sup>1+ε</sup> is computable for rational ε > 0." | STATED | `EffectiveABC.lean:79-82` `optimal_multiplier` says `optimum δ` is the least element of `multipliers δ` (C with c ≤ C·rad^{1+δ} for all coprime positive a+b=c). `EffectiveABC.lean:96-103` `primrec_optimum` gives primitive recursive functions for `optimum(p/q)^q` exactly and for `⌊optimum·2^n⌋` |
| 4 | "The papers also prove Lang’s geometric conjecture" | **UNDISCLOSED GAP** (scope prose claims Lean, no comparator statement) | 383.md Scope: "Lean proves Lang’s geometric conjecture: … the positive-dimensional subvarieties not of general type have proper closed union." No Comparator row states it, and the only linked statements that use the locus (`TruncatedVojta.lean:382-393`, `:406-423`) never assert `E π D` closed or `≠ univ`. The OAI library does contain it: `geometric_and_arithmetic_setup : Setup` (`lean/OAI/NumberTheory/Vojta/Main.lean:20`), through `Setup.projective → ProjectiveFacts.geometric → GeometricFacts.pair → PairFacts` (`lean/OAI/NumberTheory/Vojta/Statements.lean:549-552`, `closed : IsClosed (E π D)`, `ne_univ : E π D ≠ Set.univ`). It also contains `Geometry.exceptional_valid : ExceptionalLocusTheorem` (`lean/OAI/NumberTheory/Vojta/Geometry/HeightAndFiniteness.lean:27`) |
| 5 | "and strong Bombieri–Lang over finitely generated fields of characteristic zero." | STATED but **WEAKER** | `TruncatedVojta.lean:406-423` `strong_bombieri_lang`. It proves finiteness of K′-points (D = ∅) and of integral sections whose image lies in `good := (E π D)ᶜ`, but no Comparator statement says `E π D` is a proper closed subset (see row 4). On its own the linked statement is consistent with `E π D = X`, in which case it is vacuous. Strong Bombieri–Lang asserts finiteness outside a proper Zariski-closed set. The statement says that only together with Lang's geometric conjecture, which is missing (row 4) |
| 6 | "On smooth projective curves of genus at least two, the number of rational points is bounded in terms of the genus and the number field alone." | DISCLOSED | 383.md Scope: "The finiteness statement does not give a bound for curves in terms of the genus and number field alone." |
| 7 | "A third paper proves effective Zilber–Pink for complex mixed Shimura varieties." | STATED | `EffectiveZilberPink.lean:1003-1011` `computable_degree_bound`: for a fixed projective immersion there is a computable F such that the optimal subvarieties of Y form a finite set with total degree ≤ F(deg Y). This is the finiteness of optimal subvarieties in Habegger–Pila form, made effective. `EffectiveZilberPink.lean:1015-1026` `computable_optimal_listing` gives the algorithmic listing over ℚ̄ |

## 384. The extended Riemann hypothesis for Dedekind zeta functions

| # | headline claim (verbatim) | verdict | evidence |
|---|---|---|---|
| 1 | "Proves the Riemann hypothesis" | STATED | `ExtendedRiemannHypothesis.lean:58` `riemannHypothesis : RiemannHypothesis` (Mathlib) |
| 2 | "and extends it to every number field." / "Every zero of a Dedekind zeta function in the strip 0 < Re *s* < 1 has real part 1/2." | STATED | `ExtendedRiemannHypothesis.lean:110-111` `extended_riemann_hypothesis` for every number field K. It quantifies over every Z that is holomorphic on ℂ∖{1} and equals `dedekindZeta K` on Re s > 1 (`IsDedekindZeta`, :98-99) |
| 3 | "The same holds for Dirichlet *L*-functions" | STATED | `ExtendedRiemannHypothesis.lean:81-84` `generalized_riemann_hypothesis` covers primitive χ, and its trivial zeros are non-positive integers, outside the strip. The Scope prose says "for primitive Dirichlet characters". The imprimitive case differs only by Euler factors whose zeros lie on Re s = 0, and it is also covered by `HeckeArtin.lean:66-69` with K = ℚ and S the omitted primes. So this is not flagged as weaker |
| 4 | "and for finite-order Hecke *L*-functions over any number field." | STATED | `HeckeArtin.lean:66-69` `exists_heckeLFunction`: for every number field K and continuous finite-order idèle-class character χ, and any finite set S of omitted Euler factors, the meromorphic continuation is analytic in 0 < Re s < 1 and has no zero there off Re s = 1/2 |

## 385. Beal’s conjecture and powerful progressions

| # | headline claim (verbatim) | verdict | evidence |
|---|---|---|---|
| 1 | "Proves Beal’s conjecture. If x^i+y^j=z^k in positive integers with i,j,k ≥ 3, then the three bases have a common prime divisor." | STATED | `Beal.lean:22-26` `beal_conjecture`: A, B, C ≠ 0, x, y, z > 2 and A^x+B^y=C^z ⇒ `1 < Finset.gcd {A,B,C} id`, which is equivalent to a common prime divisor |
| 2 | "Equal exponents give Fermat’s Last Theorem." | STATED | `FermatLastTheorem.lean:22` `fermatLastTheorem : FermatLastTheorem` (Mathlib, all n ≥ 3) |
| 3 | "The papers also solve the positive Nagell–Ljunggren equation" | **UNDISCLOSED GAP** | No linked statement covers it. The result is in the *first* paper ("Beal’s conjecture and primes of order three", abstract: "We also solve the Nagell–Ljunggren equation in positive integers"). The scope's exclusion covers only "the main results of the other three papers", and its other sentence ("The Lean proof of Beal’s conjecture differs from the proof in the first paper") does not exclude it. Grepping `lean/OAI/` for nagell/ljunggren found no theorem |
| 4 | "and the signed rational Catalan equation." | **UNDISCLOSED GAP** | Same situation: it is in the first paper ("the signed Catalan equation over the rationals"), no linked statement covers it, and no scope sentence excludes it. Grepping `lean/OAI/` for catalan found nothing relevant (`ComparatorChallenges/Catalan.lean` is about Catalan's constant, is unrelated, and is not linked) |
| 5 | "A positive integer is powerful if every prime divisor occurs at least twice." | N/A | definition |
| 6 | "The Erdős–Mollin–Walsh conjecture follows" | DISCLOSED | 385.md Scope: "the formalization does not cover the main results of the other three papers". This is the main result of "The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions" (Theorem 1.1, d = 1). The disclosure is indirect: it names papers, not results |
| 7 | "from the stronger result that no three powerful integers form an arithmetic progression of step one or two." | DISCLOSED | the same sentence and the same paper (Theorem 1.1, "also excludes progressions of step two") |
| 8 | "The proofs use height inequalities from arithmetic tensor geometry." | N/A | remark about method. The Scope prose says "The Lean proof of Beal’s conjecture differs from the proof in the first paper" |

## Lines to report

- 382 #8b: the 1-motive half of the Mumford–Tate headline is an UNDISCLOSED GAP (partial, minor). The exclusion sentence names only "the Mumford–Tate conjecture for abelian varieties".
- 383 #4: "The papers also prove Lang’s geometric conjecture" is an UNDISCLOSED GAP. The scope prose claims Lean, and no comparator statement exists. The library has it as the `PairFacts.closed`/`ne_univ` fields of `geometric_and_arithmetic_setup` (`OAI/NumberTheory/Vojta/Main.lean:20`; `Statements.lean:549-552`) and as `Geometry.exceptional_valid` (`Geometry/HeightAndFiniteness.lean:27`).
- 383 #5: strong Bombieri–Lang is WEAKER. `TruncatedVojta.lean:406-423` proves finiteness only off `E π D`, and no comparator says `E π D` is a proper closed subset, so the linked statement is vacuous if `E π D = X`.
- 385 #3: the positive Nagell–Ljunggren equation is an UNDISCLOSED GAP (first paper; the exclusion covers only "the other three papers").
- 385 #4: the signed rational Catalan equation is an UNDISCLOSED GAP (first paper; same reason).
