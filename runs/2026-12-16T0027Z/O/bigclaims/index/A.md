# Index gate A: families 382-385 (oai d8a83e95f). Challenge dir = lean/ComparatorChallenges

## 382 (claims verbatim from CONTENTS.md family-382)
| # | Claim | Class | Evidence |
|---|---|---|---|
| 1 | "Proves Schanuel's conjecture over C" | STATED | Schanuel.lean:39-41 `schanuel` (n <= trdeg Q(z, exp z), z Q-lin. indep.) |
| 2 | "and its p-adic analogue for every prime" | STATED | PadicSchanuel.lean:29-32 `trdeg_ge_rationalRank` (all p; hypothesis ||z i|| < expRadius p; scope says "on the open disk of convergence", disclosed). Rank form, not "n <= trdeg for Q-lin. indep.", but equivalent (rank = n) |
| 3 | "In particular, e and pi are algebraically independent." | STATED | AlgebraicIndependenceEPi.lean:31-32 |
| 4 | "The complex case also implies the four exponentials conjecture." | STATED | FourExponentials.lean:39-41 `four_exponentials_conjecture` |
| 5 | "The first-order theory of the real exponential field is decidable, answering Tarski's question." | DISCLOSED | 382.md: "They also do not state decidability of the real exponential field" |
| 6 | "The numbers pi, zeta(3), zeta(5), ... are algebraically independent" | STATED | HoffmanBasis.lean:56-59 `algebraicIndependent_pi_oddZeta` (over algebraic closure of Q, stronger) |
| 7 | "Zagier's dimension formula holds for multiple zeta values." | STATED | ZagierMZV.lean:96-97 `zagier_conjecture`; also HoffmanBasis.lean:62-65 |
| 8a | "The Mumford-Tate conjecture holds for abelian varieties" | DISCLOSED | 382.md: "do not cover ... the Mumford-Tate conjecture for abelian varieties" |
| 8b | "... and 1-motives over finitely generated subfields of C" | UNDISCLOSED GAP | No linked statement; 382.md names only abelian varieties as excluded, never 1-motives. (OAI/.../MumfordTate has lemmas but no grep hit for a 1-motive theorem) |
| 9a | "The conjectures of Leopoldt ... hold for every number field and every prime." | STATED | PadicLogarithms.lean:79-84 `leopoldt` (any F, any p; rank of log matrix of fundamental units = unit rank) |
| 9b | "... and Gross-Kuz'min" | STATED (formulation note) | PadicLogarithms.lean:93-104 `grossKuzmin_localNormLog` (Q_p-span of local-norm log vectors of p-units = sum-zero hyperplane). The index says "Gross-Kuz'min conjecture"; Lean states the local-norm-span form named in scope prose. Whether that is the conjecture's usual formulation is not judged. |

## 383
| # | Claim | Class | Evidence |
|---|---|---|---|
| 1 | "Proves the abc conjecture over every number field" | STATED | SharpHigherABC.lean:50-63 `sharp_higher_abc`, n=2 (three terms, P=1), E=F any number field: h(a) <= (1+eps)(rad+0)+C*cost u F |
| 2 | "an effective form of Vojta's truncated height conjecture" | STATED | TruncatedVojta.lean:282-292 (bounded degree r); EffectiveVojta.lean:1040-1050 (computable exceptional set + constant) |
| 3 | "the least constant K_eps in c <= K_eps rad(abc)^(1+eps) is computable for rational eps > 0" | STATED | EffectiveABC.lean:86-103 `primrec_maximizers`, `primrec_optimum` (primitive recursive, stronger); :73-81 `optimal_multiplier` |
| 4 | "Lang's geometric conjecture" | UNDISCLOSED GAP | Scope prose: "Lean proves Lang's geometric conjecture: ... the positive-dimensional subvarieties not of general type have proper closed union." No comparator statement says the exceptional union is closed/proper: TruncatedVojta.lean defines `exceptionalUnion`/`E` (:318-331) but `height_bound_on_open` (:382-393) and `strong_bombieri_lang` (:406-423) only use E, never assert `IsClosed (E π D)` or `E ≠ univ`. Note: scope prose claims Lean, no comparator statement. Found in OAI: `exceptional_closed` (OAI/NumberTheory/Vojta/Geometry/Exceptional/BaseChange.lean:218) and `exceptional_ne_univ` (:223). |
| 5 | "strong Bombieri-Lang over finitely generated fields of characteristic zero" | STATED | TruncatedVojta.lean:406-423 `strong_bombieri_lang` (finiteness outside E, rational points if D empty, integral sections). Note: formulated as finiteness outside E, with E's closedness not stated (see 4) |
| 6 | "On smooth projective curves of genus at least two, the number of rational points is bounded in terms of the genus and the number field alone." | DISCLOSED | 383.md: "The finiteness statement does not give a bound for curves in terms of the genus and number field alone." |
| 7 | "A third paper proves effective Zilber-Pink for complex mixed Shimura varieties." | STATED | EffectiveZilberPink.lean:1003-1011 `computable_degree_bound`, :1015-1026 `computable_optimal_listing` (hypotheses `Mixed S special`, `CanonicalModel`) |

## 384
| # | Claim | Class | Evidence |
|---|---|---|---|
| 1 | "Proves the Riemann hypothesis" | STATED | ExtendedRiemannHypothesis.lean:58 `riemannHypothesis` |
| 2 | "extends it to every number field. Every zero of a Dedekind zeta function in the strip 0 < Re s < 1 has real part 1/2." | STATED | ExtendedRiemannHypothesis.lean:110-111 `extended_riemann_hypothesis` (all analytic continuations Z of dedekindZeta) |
| 3 | "The same holds for Dirichlet L-functions" | WEAKER | Lean: lines 81-84 `generalized_riemann_hypothesis`, hypothesis `hχ : χ.IsPrimitive`, conclusion for non-trivial zeros. Index: "Dirichlet L-functions" (all characters). Scope says "primitive Dirichlet characters" so the restriction is disclosed in scope, not in the index; imprimitive case differs only by Euler factors with zeros on Re s = 0 (outside the open strip), not stated. |
| 4 | "and for finite-order Hecke L-functions over any number field" | STATED | HeckeArtin.lean:66-69 `exists_heckeLFunction` (analytic in open strip, no zero/pole off Re s=1/2, for every S omitted, S=empty included) |

## 385
| # | Claim | Class | Evidence |
|---|---|---|---|
| 1 | "Proves Beal's conjecture ... common prime divisor" | STATED | Beal.lean:22-26 `beal_conjecture` (gcd{A,B,C}>1, exponents >2, positive; same content). Proof in OAI/NumberTheory/Beal/Main.lean:31 `conjecture` |
| 2 | "Equal exponents give Fermat's Last Theorem." | STATED | FermatLastTheorem.lean:22 `fermatLastTheorem` (Mathlib FermatLastTheorem) |
| 3 | "The papers also solve the positive Nagell-Ljunggren equation" | UNDISCLOSED GAP | No comparator row; 385.md excludes only "the main results of the other three papers", and Nagell-Ljunggren is in the first paper (Beal), which scope says Lean proof "differs" from but does not exclude. grep for Nagell/Ljunggren in lean/OAI, ComparatorChallenges, docs: no hit. |
| 4 | "and the signed rational Catalan equation" | UNDISCLOSED GAP | Same as 3 (abstract of first paper: signed Catalan over Q, only 9-8=1). ComparatorChallenges/Catalan.lean is Catalan's constant irrationality, unrelated. No statement found in OAI. |
| 5 | "The Erdos-Mollin-Walsh conjecture follows from the stronger result that no three powerful integers form an arithmetic progression of step one or two." | DISCLOSED | 385.md: "the formalization does not cover the main results of the other three papers" (EMW paper is the second listed) |
| 6 | "The proofs use height inequalities from arithmetic tensor geometry." | DISCLOSED (not a theorem claim) | 385.md: "The Lean proof of Beal's conjecture differs from the proof in the first paper" |
