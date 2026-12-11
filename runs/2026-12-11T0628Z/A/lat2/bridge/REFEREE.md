# Referee report: A5 paper 2 definitional bridges (run 2026-12-11T0628Z)

**VERDICT: NO DEFECT IN THE BRIDGES.** All 30 statements are correct and have the right hypotheses. Each one is
proved in its writer's module using only the standard axioms. The umbrella claim is still **false as worded**:
"the frozen statements and readings A and B agree on every mathematical object of the four claims, as these theorems
show". Three things break it:
(i) The theorems do not cover all objects. LWE attackers, oracle success functionals and the GapSVP circuit conditions
have no bridge (section 3).
(ii) Reader B's Corollary 18.2 is nearly vacuous (gapB_defect, section 4).
(iii) The frozen statement and the readings differ in several places that no bridge can settle (section 5).

Method: I checked the statements against `Bridge2Iface.lean` (by script; `Bridge2Final.lean` restates them verbatim)
and read the `#print axioms` lines in `/home/claude/lat-work/Closure/Bridge2*.log`: 30/30 use only
`[propext, Classical.choice, Quot.sound]`. Lean scratch `Scratch.R2N`
(`/tmp/claude-0/-home-claude-formalization/72e9e15a-ce65-5ef0-a5e8-b484c188d150/scratchpad/r2/R2N.lean`) compiled. It
pretty-printed the frozen numbers and confirmed the reader A gap fact (section 4).
Minor: `Bridge2Final.lean` has no olean in `lat-work`, so the assembled file itself was never compiled. The six modules
it imports were.

## 1. Defects in the bridges

None. Checks that came out clean:

- **Hypotheses are available where used.**
  - `HasIndependentColumns B`: the readers assume `B.det ≠ 0`. For square rational B the two are equivalent, and the
    writer's lemma `v1_linIndep` (Bridge2Basic.lean:44) shows the same equivalence through determinants.
  - `1 ≤ n` (nd/hsvp bridges): frozen has n ≥ 2; the readers have `C ≤ n` with `C > 0`, so n ≥ 1.
  - `0 < ε` (eta/cover bridges): both ε's are positive powers of positive numbers.
  - `L ≤ latticeOf B` (eta bridges): AllSublattices quantifies only over such L'.
  - `0 < d` (gap_A): it is in frozen's instance condition and in reader A's quantifier.
  - HNF instances: det H > 0 (`V5_det_pos`), so HasIndependentColumns holds for them.
- **Translations.**
  - `ev` is `WithLp.linearEquiv`. `subB L` is the span of a submodule's image, i.e. the image itself.
  - `rv`/`rvs` are coordinatewise casts. ℚ-independence equals ℝ-independence by determinants.
  - `zf` is the identity on `ZMod q = Fin q` (q ≥ 1).
  - None of these makes an equality hold for a wrong reason.
- **Numbers match how the claims use them.**
  - Theorem A, the cover bound: frozen `c = C*√βsq*√n`, `ε = (↑δ/(↑n*↑m))^C`. Reader A uses `C*β*√n*smoothing ε L'`;
    by left association this is exactly `c * smoothing ε L'`. Reader B is the same.
  - Theorem C: frozen `c = ↑C*↑n/↑α` and `ε = smoothingError = (↑δ/(↑n*↑m*log(2/↑α)))^C`. These match the readers'
    `(C*n/α)*η` and `(δ/(n m ln(2/α)))^C`.
  - The only difference: frozen C is a natural number with `npow`, the readers' C is real with `rpow`. They agree when
    C is a natural number; see J5.
- **Junk values.**
  - Real `tsum`: the frozen flatness is summable on discrete lattices (proved in eta_A/eta_B).
  - `sInf ∅`: λ_j for j > rank gives 0 on both sides.
  - Division `g/nd`: nd > 0.
  - Natural subtraction `n - 1` in A(b): n ≥ 2 on all three sides, and cvp_A/cvp_B are generic in the rank.
  - `rpow`: every base is positive.
  - `PMF.weighted`: falls back to a point mass if the total weight is 0 or ∞. rl_A/rl_B prove the normalized form, so
    the total weight is finite and nonzero.
  - In `lweTorusAt` (Probability.lean:156), `(a ⬝ᵥ s).val / q` is real division (`↑(a ⬝ᵥ s).val / ↑q`, checked with
    `#print`).
  - In `GapNumbersAdmissible`, `γ ≤ 1.1^m` is in ℚ, where 1.1 = 11/10 exactly.

## 2. gapB_defect and the GapSVP conditions

- Reader B's condition is at `B/reading.lean:609`: `(y = true → λ₁ ≤ d) ∧ (y = false → γ' d < λ₁)`.
  - On a gap instance (d < λ₁ ≤ γ'd) neither answer satisfies it. The paper (Section 1.1, excerpt.txt:79-81) says
    "both answers are correct".
  - gapB_defect (Iface:139) is the right test. The instance (I_{m+1}, 1/γ') has λ₁ = 1, d = 1/γ' < 1 ≤ γ'd.
- Reader A's condition is at `A/reading.lean:428-429,556-562`: `GapSVPcorrect` holds for both answers on a gap instance
  (checked in Lean, R2N.lean).
  - The output register has length 1, so the event `∃ ans, out = [ans] ∧ …` has probability 1 there.
  - **Reader A does not have the defect.**
  - gap_A bridges reader A's answer predicate to frozen `Promise.Answer`, which also accepts both answers outside the
    promise (Encodings.lean:247).

## 3. Coverage table

Key:
- **bridge** = covered by the named theorem(s).
- **syn** = the same formula up to casts or trivial identities (√n³ = n^{3/2}; 4·2^{-n} = 2^{2-n}; 1-2⁻¹^n =
  1-2^{-n}; ofReal of the same number).
- **NOT** = not covered.

| Object | Frozen (P02.lean) | Reader A / Reader B | Status |
|---|---|---|---|
| lattice B ℤ^n | latticeOf | latOf / latt | bridge lat_A, lat_B |
| instance condition | HasIndependentColumns | B.det ≠ 0 | NOT a bridge (standard equivalence, `v1_linIndep`) |
| λ_j | successiveMinimum | minimum / succMin | bridge min_A, min_B |
| Def 1.2 filtration | MinimaFiltration | ApproxFiltration / ApproxFilt | bridge filt_A, filt_B |
| η_ε, dual | smoothingParameter, dual | smoothing, dualSet / eta, dualIn | bridge eta_A, eta_B |
| A(a), C solution object | AllSublattices | SmoothCover (+ApproxFiltration) | bridge cover_A, cover_B (frozen C adds a filtration factor: J2) |
| A(a) factors γ, c, ε | :293 | A:583-585, B:631-633 | syn |
| A hypotheses (2≤n, 1≤m, 2≤q, 1≤β², δ∈(0,1], q ≥ Cβ√(n log n)) | :290 | A:568-569, B:621-622 | syn |
| A(b) CVP in rank n-1, factor Cβ√(n log2(nmβ/δ)) | :294 | A:603-605, B:646-650 | bridge cvp_A, cvp_B; factor syn |
| SIS solution | SIS n m q √βsq | SISsol / IsSISSol | bridge sis_A, sis_B |
| SIS uniform law and success functional | `success … (uniformLaw _)` | sisSuccess (A:440, B:487) | **NOT** (law equal through bijective zf; functional and decoding not bridged) |
| success thresholds 1-2^{-n} | `1 - 2⁻¹^n` | `1-2^(-n)` / `ofReal(1-2⁻¹^n)` | syn |
| 𝒲_n (weights, tent, S = 2^{14n}, HNF) | randomLattice, latticeWeight | Wweight, IsHNF / wnWeight, FiniteIdx, hnf | bridge rl_A, rlSupp_A, rl_B, rlSupp_B, hnfInj_B |
| success over 𝒲_n | `success … (randomLattice n)` | wSuccess / wnSuccess | **NOT** (law and predicates bridged, functional and HNF encoding not) |
| nd, HSVP_g | normalizedDet, HSVP | ndOf, HSVPsol / nd, HSVPGood | bridge nd_A, nd_B, hsvp_A, hsvp_B |
| HSVP±_g | HermiteSVPOrDual | HSVPpmSol / HSVPpmGood | bridge hsvpDual_A/B (bit true); bit false is HSVP by unfolding |
| SIVP | SIVP / IsSIVP | SIVPsol / SolvesSIVP | bridge sivp_A, sivp_B |
| SVP (B(b) "in particular") | SVP via P₂' | SVPsol (joint event) / absent | bridge svp_A; reader B omits it (J3) |
| SIVP solver (2/3 on every instance) | Reduces/ForSolvers/Solves | IsSIVPSolver | **NOT** |
| B factors C√n g, Cn^{3/2}√(log2 n)γ², Cn^{3/2}√(log2(n/δ))g² | :316-321 | A:622,633,655; B:664,678,692 | syn |
| B δ range | 4·2⁻¹^n ≤ δ ≤ 1 | 2^(2-n) ≤ δ ≤ 1 | syn |
| B rank range | n ≥ 2 | **C ≤ n** (both; paper says n ≥ C) | differs: J1 |
| B(a) query bound, non-adaptivity | ⌊Cn²/δ⌋, IgnoresAnswers | one batch, ≤ Cn²/δ / NonAdaptive, ⌈Kn²/δ⌉ | **NOT** (program level) |
| C hypotheses | AdmissibleNumbers :332 | same + 2 ≤ k (implied by n ≤ k) | syn |
| C conclusion factor C n √(log2(n m ln(2/α)/δ))/α | in AllSublattices | absent in both | differs: J2 |
| LWE law (uniform a, s; error variance α²/(2π); first p/d digits of b) and solver/distinguisher | AttacksLWE, lweTorusAt, lweTorus, finds, testAdvantage | lweAccept, unifAccept, IsLWESolver, IsLWEDistinguisher / lweLaw, uniLaw, IsDeltaSolver, IsDeltaDistinguisher | **NOT bridged** (by reading they agree: same variance, ⌊2^p·frac⌋ = ⌊2^p·(·)⌋ mod 2^p, uniform digits) |
| GapSVP answer predicate | Promise.Answer of GapSVP | GapSVPcorrect / B:609 | bridge gap_A; **reader B disagrees** (gapB_defect) |
| GapSVP circuit condition (bit bound, advice, 2/3) | SolvesGapSVP :270 | IsGapSVPCircuit A:556 / B:603 | **NOT** (bound (m+b₀+2)^deg vs φ(m+b₀); advice: J4) |
| Cor 18.2 hypotheses | GapNumbersAdmissible :362 | A:684-685 / Cor182Hyp B:612 | syn |
| Cor 18.2 factor C n √(m log2 m) γ | :372 | A:695, B:726 | syn (filtration: filt) |
| Cor 18.2 "in particular" | ∀c ∃M M', m = M·n, ∀ n ≥ 2 | ∃ m ≤ Kn for each (n, γ') | differs: J7 |
| order of the constants | see J5, J6 | | NOT bridgeable |

## 4. Consequence of gapB_defect

- Reader B's Corollary 18.2 (`B/reading.lean:714-730`) has the form `∀ G, ∃ φ M c e K, …`, so φ is chosen before n, m
  and γ'.
- The size of the bad instance is O(m²): `bitLen (matList I_{m+1}, γ'⁻¹)` = 24, 50, 82, 134, 188, 252, 326, 428 for
  m = 0..7 with γ' = 3/2 (#eval), and the bit length of 1/γ' equals that of γ'. So a choice such as φ(t) = 16(t+2)²
  makes φ(m + b₀) bound it for all m, γ'.
- With that φ, gapB_defect makes the hypothesis `IsGapSVPCircuit` false for **every γ' > 1**.
- What remains of part 1:
  - The γ' = 1 case: an exact-GapSVP circuit gives the filtration. This is satisfiable, so the claim is not empty there.
  - The purely arithmetic "in particular" conjunct.
- So reader B's Corollary 18.2 is nearly vacuous. The agreement on Corollary 18.2 rests on **reader A alone**:
  - gap_A plus syntactically equal numbers.
  - Two differences remain open: advice (J4) and the bit-bound shape.
- Reader A has no such defect (section 2).

## 5. Judgment items (no bridge can settle these)

- **J1, Theorem B rank.**
  - Frozen `∀ n ≥ 2` (P02:313). Both readers have `C ≤ n` (A:611,628,645; B:655,669,683), as the paper does
    (excerpt:304).
  - **Frozen is stronger.** It is defensible by the Part 2 remark that fixed ranks are solved exactly
    (excerpt:273-276).
- **J2, Theorem C conclusion.**
  - Frozen `AllSublattices` (P02:343-344) also asserts the filtration within `C n √(log2(nm ln(2/α)/δ))/α`, with the
    same C. Readers A (:677-678) and B (:711) assert only the cover, and the paper states the filtration only in a
    remark.
  - **Frozen is stronger.** It is still implied, after raising C to about C^{3/2}: the cover with L' = ℤx gives the
    factor (Cn/α)·η_ε(ℤ) = O(C^{3/2} n √(log X)/α) with X > 1.38, and every term is monotone in C.
- **J3, Theorem B(b) SVP.**
  - Frozen proves SVP with a separate program P₂' (:319). Reader A puts SVP in the same event as the filtration
    (:639). Reader B omits it.
  - Frozen ≥ B. Frozen ≈ A, since the filtration implies SVP (`Statement_minimaFiltrationSolves`).
- **J4, GapSVP circuit advice.**
  - Frozen allows advice σ ("The circuit may have advice", :368-371). Readers A (`advReg = []`, :557) and B
    (`D.adv = 0`, :604) forbid it.
  - **Frozen is stronger** (more circuits satisfy its hypothesis).
- **J5, the constant C.**
  - Frozen: `C : ℕ`. It is shared by A(a) and A(b), and by B(a), B(b), B(c) and the query bound. It is also the
    exponent of ε.
  - Readers: `C : ℝ`, `C > 0`, a separate C for each part, and in B a separate K for the queries.
  - Frozen implies the readers directly, because rpow at a natural number equals npow. A frozen C = 0 is false anyway:
    the factor 0 makes the problem unsolvable.
  - Readers to frozen needs two steps: round C up, and use monotonicity in C. ε decreases because the bases
    δ/(nm) ≤ 1/2 and δ/(nm ln(2/α)) < 1. η_ε increases, the factors increase, and the condition on q gets stronger.
    No one has proved this.
- **J6, gate set and constant order.**
  - Frozen: `∃ C (degree), ∀ 𝒢 standard, ∃ Q` (:340, :369-370). Reader B: `∀ G, ∃ C` (:695, :714). Reader A fixes one
    gate set.
  - **Frozen is stronger than B.** Frozen and A cannot be compared.
- **J7, Corollary 18.2 "in particular".**
  - Frozen takes m = M·n for every γ ≤ n^c (:373-375). Readers take some m ≤ K n for each (n, γ') (A:697, B:728).
  - **Frozen is stronger.** Frozen c ∈ ℕ against reader A's real c is equivalent.
- **J8, LWE attackers.**
  - Not bridged, though they agree by reading (table).
  - Open differences: solver output format ("after a leading one" in frozen; `secretBits` exact in A; prefix
    `SecretIs` in B), input register sizes (A: `Nat.size q`, B: `Nat.size (q-1)`), and the distinguisher rejecting
    unreadable output.
  - These are encoding-level, so outside this bridge set by design. They should still be listed as unbridged objects,
    not counted as covered.
