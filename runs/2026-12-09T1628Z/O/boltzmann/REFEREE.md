# Hostile referee: frozen `OAI.BoltzmannNonuniqueness.nonuniqueness` vs `thm:main` (run 2026-12-09T1628Z, target O, boltzmann)

Inputs read in full: `sources/excerpts.tex` (185 lines, cited `tex:<line>`),
`/home/claude/openai-math/lean/ComparatorChallenges/BoltzmannNonuniqueness.lean` (215 lines, cited `F:<line>`),
`A/reading.lean`, `B/reading.lean`, `C/reading.lean` (cited `A:`, `B:`, `C:`), Mathlib at the pin.
No OpenAI proof file (nothing under `lean/OAI`), review, forum or web page was read.

Lean evidence (scratch dir `bref/`, compiled with `mk_module.sh` against the frozen and reading oleans; all three
compile with no error, no `sorry`, standard axioms only; full source in the appendix so it survives the scratchpad):
- (R1) `BRef1.lean`: `relativeEntropy f = ∫ z, (f log(f/M) - f + M)` by `rfl` (the body is the whole sum);
  the frozen `F t =ᵐ[volume] G t` is a.e. on the uncurried phase space (`rfl`); reader B's `F₁ t =ᵐ[volume] F₂ t`
  is `∀ᵐ x : Tor, F₁ t x = F₂ t x`, a.e. in x only, with equality of whole velocity profiles (`rfl`);
  `readerC_mass_test_zero`: every test admitted by C's local mass clause is identically 0.
- (R2) `BRef2.lean`: `readerB_main_proved`, a complete proof of reader B's `reading_main`
  (checked to be that statement by `example : type_of% @ReaderBzB.reading_main := readerB_main_proved`),
  with the zero datum, F₁ = 0 and F₂ = indicator of {t > 0, v = 0}.
- (R3) `BRef3.lean`: `zero_datum_forces_zero` / `no_zero_datum_witness`: in the frozen statement the zero datum
  forces F(t) = 0 a.e. for every t ≥ 0 (energy inequality plus a.e. nonnegativity), so no frozen witness uses it.

## 1. Findings on the frozen statement

Verdict: **no mismatch**. One caveat (F14: distinctness is required inside the early interval, stronger than the
literal "two distinct solutions" and sound). Every Bochner-junk route listed in the brief is closed.

| # | Aspect | Severity | Evidence |
|---|---|---|---|
| F1 | Torus and phase measure | none | `Position := Fin 3 → AddCircle 1` (F:20): product of three Haar measures of total mass 1 (Mathlib `AddCircle.measure_univ`), so volume one as tex:92. `Phase := Position × Velocity` with the product volume, `Velocity := EuclideanSpace ℝ (Fin 3)` with Lebesgue. Space-time `ℝ × Phase`, restricted to `Ici 0` or `Icc 0 T` (F:140-141). |
| F2 | Collision geometry, `sphereArea` | none | F:28-34: a = ⟪v - w, ω⟫, v' = v - aω, w' = w + aω, kernel |a| (tex:26-27, 101-102). `sphereArea := volume.toSphere` (F:26); Mathlib `toSphere_apply'` (HaarToSphere.lean:65): σ(s) = 3·vol((0,1)·s), the cone formula for surface area, `toSphere_apply_univ`: total 3·vol(B) = 4π. Ordinary area measure as tex:35, 104. |
| F3 | `gain` / `loss` as real Bochner fiber integrals | none | F:36-45. Junk 0 on a non-integrable fiber is closed by `collision_fibers` (F:158-166): for every T ≥ 0, for a.e. (t,x,v) in [0,T]×Ω both fibers are `Integrable`. Everywhere `gain`/`loss` is used they sit under a space-time integral or `IntegrableOn` that is a.e.-insensitive: `gain_integrable`/`loss_integrable` (F:167-172, on `boundedTimes T`), `renormalizedIntegrand` (F:133-138) integrated over `nonnegativeTimes` = ⋃ₙ `boundedTimes n` (countable union of the a.e. sets), `StrongEarly.gain_integrable/loss_integrable` (F:199-202, on `boundedTimes T`). No pointwise use of `gain` remains. `collision_fibers` is not stronger than the paper: tex:154-155 (Q^±/(1+G) ∈ L¹ with Q^± ∈ [0,∞]) forces Q^± < ∞ a.e., and fiber measurability follows from space-time measurability through the collision change of variables (closure lemma S3). |
| F4 | loss = F ν_F with the 2π | none | F:42-45 integrates |a| F(v) F(w) over (w, ω) with area measure. Since ∫_{S²} |u·ω| dσ = 2π|u|, this is F(v)·2π∫|v-w|F(w)dw = F ν_F (tex:110, 116-117). Where F(x,v) = 0 the frozen fiber is 0 (paper: 0·ν, same). Proving the 2π identity is closure lemma S4 (not in Mathlib). |
| F5 | `energy`, `momentum`, `relativeEntropy` as Bochner integrals | none | F:76-81. `finite_each_time` (F:149) gives, for every t ≥ 0, a.e. nonnegativity, `AEStronglyMeasurable`, and `Integrable (entropyMoment (F t))`, i.e. ∫|F|(1+|v|²+|log F|) < ∞. Hence |v|²F, |v|F ≤ F(1+|v|²), F log F, F log M = -F(3/2 log 2π + |v|²/2) and M are all integrable: every one of these integrals is genuine, for F(t) and for f₀ (`datum`, F:146). A junk 0 cannot make momentum conservation, the energy inequality or the entropy inequality trivial. (R1) checks the parse of `relativeEntropy`. Its integrand is ≥ 0, so `ENNReal.ofReal` in F:188-190 truncates nothing. |
| F6 | `extendedEntropyProduction` | none | F:85-88: 0 at A = B = 0, (A-B)log(A/B) for A, B > 0, ⊤ otherwise. On the closed quadrant this is the lower-semicontinuous extension of tex:139 ((A-B)log(A/B) → +∞ when exactly one factor tends to 0, liminf 0 at the origin). Off-quadrant ⊤ only occurs where a value of F is negative, a null set of (x,v,v_*,ω) by a.e. nonnegativity and S3; it can only make 𝒟 larger, i.e. the inequality harder. |
| F7 | `entropyDissipation` | none | F:90-98: (1/4)∫⁻ over 𝕋³×ℝ³×ℝ³×S² of ofReal|a| times the extended integrand, ordered (x, v, v_*, ω), A = F'F_*', B = FF_* (tex:133-140). |a| = 0 with ⊤ gives 0 (null set). Lower-integral semantics of `∫⁻` is not exploitable: F is a.e. equal to a measurable function on space-time (F:147), 𝒟 is a.e.-invariant by S3, so s ↦ 𝒟(F s) is a.e. equal to a measurable map and `∫⁻ s in Icc 0 t` (F:189) is the true integral. |
| F8 | `Renormalization` | none | F:101-106: `ContDiffOn ℝ 1` on `Ici 0`, β(0) = 0, |derivWithin β (Ici 0) z| ≤ C/(1+z) for z ≥ 0, i.e. C¹([0,∞)) with the right derivative at 0 (tex:156-157). Values on (-∞,0) are only reached on null sets. |
| F9 | `KineticTest`, transport derivative | none | F:109-118: smooth on the lift ℝ×ℝ³×ℝ³ of (t,y,v) ↦ φ(t, π y, v) (periodic smoothness), vanishing for |t| > R or |v| > R. Restricted to t ≥ 0 this is the paper's class (tex:157-159); a paper test smooth up to t = 0 extends to ℝ (Seeley), so the classes agree on [0,∞). `transportDerivative` = fderiv of the lift at (t, representative of x, v) applied to (1, v, 0) = ∂_tφ + v·∇_xφ; the representative choice is irrelevant by periodicity (F:58-59). |
| F10 | `MassTest`, local mass | none | F:122-129, 179-184: tests φ(t,x) with no velocity cutoff, ∫_{t≥0}∫ F(∂_tφ + v·∇_xφ) + ∫ f₀ φ(0) = 0, which is ∂_tρ + ∇·j = 0 with initial density ∫F₀dv (tex:169-171) after Fubini (F|v| integrable by F5). The frozen file deliberately avoids C's trap (F:120-121). |
| F11 | Weak continuity, initial value | none | F:150-153: `F 0 =ᵐ f₀` (uncurried, (R1)); t ↦ ∫F(t)ψ continuous on [0,∞) for every Borel ψ with |ψ| ≤ C (tex:150-151). Integrals genuine (F5). |
| F12 | `uniform_moment` | none | F:154-155: for every T ≥ 0 a bound on ∫ entropyMoment (F t), t ∈ [0,T], a genuine integral by F5 (tex:152-153). |
| F13 | `StrongEarly` | none | F:194-202: 0 < T; `eLpNorm (F s - F t) 1 → 0` within [0,T] at every t ∈ [0,T] (a lintegral, no junk, no measurability needed); gain and loss `IntegrableOn` [0,T]×Ω, genuine by F3. Matches tex:78-80, same T for both solutions. |
| F14 | Distinctness at some t ∈ [0,T] | **caveat** (frozen stronger than the literal statement; sound) | F:208 `∃ t ∈ Icc 0 T, ¬(F t =ᵐ G t)`. tex:75-77 says only "two distinct global admissible solutions" (distinct in C_w([0,∞);L¹), some t ≥ 0). The remark tex:83-84 ("on the interval where their difference is established") supports the frozen choice. Frozen ⇒ literal is immediate; literal ⇒ frozen is false in general. All three readers chose the literal form, so no reader ⇒ frozen closure can go through at this clause (section 3). |
| F15 | a.e. vs everywhere nonnegativity | none | Datum and each slice are nonnegative a.e. (F:71, 149); tex:69, 147 say "nonnegative". Every clause is a.e.-insensitive in z for fixed t, and the space-time clauses are a.e.-insensitive too (S3 for the collision terms), so replacing F by its positive part changes nothing. Equivalent. |
| F16 | Extra clauses `spacetime_measurable`, `collision_fibers`, `renormalized_integrable`, `local_mass_integrable` | none | F:147-148, 158-166, 173-174, 179-181. All are implied by the paper's clauses: |β(z)| ≤ C z and |β'(G)|Q^± ≤ C Q^±/(1+G) with φ bounded and compactly supported in t and v give `renormalized_integrable`; F(1+|v|) on [0,R]×Ω from `uniform_moment` gives `local_mass_integrable`; F3 for `collision_fibers`. They only make the paper's integrals well defined. |
| F17 | Trivial pairs | none | Same function with different representatives: excluded, distinctness is uncurried a.e. on Ω ((R1)). Zero datum: excluded, (R3) proves it forces F(t) = 0 a.e. for both solutions. Negative densities: excluded by a.e. nonnegativity. Junk Bochner values: closed by F3, F5. Unconstrained t < 0: never enters (all clauses on t ≥ 0). |
| F18 | `run_cmd ... auxLemmasExt.setState env {}` (F:50) | none | Clears the auxiliary-lemma cache of the environment; no effect on any definition or on the statement. |

## 2. Per-reader differences (clause by clause)

"=" means same as frozen up to transport (lift ↔ `AddCircle`, `∫⁻` of a nonnegative function ↔ Bochner).
Severity in brackets when the reading differs from the paper.

| Clause | Frozen | A | B | C |
|---|---|---|---|---|
| Torus | `Fin 3 → AddCircle 1` (F:20) | lift `E = EuclideanSpace`, measure vol on [0,1)³ (A:21-43), F periodic (A:228) | `Fin 3 → UnitAddCircle` (B:10) = frozen | lift `Fin 3 → ℝ`, vol on [0,1)³ (C:11-24), F not periodic (only cube values enter) |
| Density object | `ℝ → Phase → ℝ`, `AEStronglyMeasurable` on t ≥ 0 (F:147) | `ℝ → E → E → ℝ`, Borel `Measurable` everywhere (A:226) [stronger, harmless] | curried, Borel `Measurable` (B:91) [stronger, harmless] | `ℝ → Xs × Vel → ℝ`, Borel `Measurable` (C:103) [stronger, harmless] |
| Nonnegativity | a.e., each t ≥ 0 | everywhere, t ≥ 0 (A:227) | everywhere, all t (B:91) | everywhere, t ≥ 0 (C:104) |
| Datum | a.e. nonneg, a.e.-measurable, `Integrable entropyMoment`, support a.e., R > 0 | everywhere, Borel, periodic, `∫⁻ < ⊤`, support everywhere, any R (A:118-122, 247) = | = (B:139-142) | = (C:148-151) |
| Initial value | `F 0 =ᵐ f₀` on Ω | = uncurried (A:164) | **curried**: a.e. x, all v (B:96) [stronger] | = (C:109) |
| Weak continuity | bounded Borel ψ on Ω | = (A:162-163) | = (B:94-95) | = (C:107-108) |
| Bounds on bounded intervals | Bochner, T ≥ 0 | `∫⁻ ≤ C < ⊤`, all T (A:165) | `∫⁻ ≤ ofReal C` (B:97-99) | `∫⁻ ≤ ofReal C` (C:110-112) |
| Q^± | real Bochner fibers + `collision_fibers` | `∫⁻` in ℝ≥0∞, Q⁻ = F·ν_F (A:65-74) | `∫⁻`, Q⁻ = F·ν_F (B:31-45) | `∫⁻`, Q⁻ = F·ν_F (C:43-54) |
| Q^±/(1+G) ∈ L¹ | Bochner `IntegrableOn` | `AEMeasurable` + `∫⁻ < ⊤` (A:185-193) | iterated `∫⁻ < ⊤` (B:101-105) | product `∫⁻ < ⊤` (C:114-118) |
| β class | C¹ on [0,∞), `derivWithin` | C¹ on ℝ, `deriv` (A:127-128) [narrower, equivalent by C¹ extension] | = (B:84-86) | C¹ on ℝ (C:120-121) [as A] |
| Kinetic test | lift smooth, 0 for |t|>R or |v|>R | smooth on ℝ×E×E, periodic, 0 for t ≥ T or |v| ≥ R (A:132-135) | lift smooth, 0 for t > T or |v| > R (B:75-77) | smooth, unit-shift periodic, 0 for t > R or |v| > R (C:90-93) |
| ∂_t + v·∇ | fderiv of lift at (t, rep x, v)(1,v,0) | fderiv (1,0,0) + (0,v,0) (A:145-148) | `deriv` in t + `deriv` along x + εv (B:109-110) | `deriv` + Σ vᵢ ∂ᵢ (C:96-98) |
| Renormalized equation | product Bochner, integrability stated | product Bochner, both integrands `Integrable` (A:171-180) | iterated Bochner ∫_{t>0}∫_Ω, integrability not stated but implied (B:106-112) | product Bochner, integrability implied (C:120-126) |
| Local mass | φ(t,x), no v cutoff | ρ, j Bochner, ψ(t,x), integrability stated (A:200-206) = | ρ, j, derivative along j (B:114-118) = | **vacuous**: `IsTest` (0 for |v| > R) plus v-independence forces φ ≡ 0 ((R1), C:128-131) [weaker than paper] |
| Momentum | Bochner, t ≥ 0 | = with `Integrable` (A:213-215) | = (B:119) | = (C:133) |
| Energy | Bochner | `∫⁻` (A:216-218) | `∫⁻` (B:120-122) | `∫⁻` (C:135-137) |
| ℋ_M | Bochner, `ofReal` | `∫⁻ ofReal` (A:87-89) | `∫⁻ ofReal` (B:56-57) | Bochner, `ofReal` (C:67-68) |
| 𝒟 integrand | 0 / formula / ⊤ | same cases (A:94-96) | `A = B → 0`, one zero → ⊤ (B:60-61), equal on the quadrant | same cases (C:73-76) |
| Entropy inequality | ofReal ℋ(F t) + ∫⁻𝒟 ≤ ofReal ℋ(f₀) | = (A:219-220) | = (B:123-124) | = (C:139-140) |
| Distinctness | ∃ t ∈ [0,T], uncurried | ∃ t ≥ 0, uncurried (A:250-251) [literal] | ∃ t ≥ 0, **curried** (B:144) [**vacuous**, (R2)] | ∃ t ≥ 0, uncurried (C:154) [literal] |
| Strong continuity | `eLpNorm 1` | `∫⁻ ofReal |·|` (A:232-235) = | = (B:127-130) | = (C:156-158) |
| Early gain/loss | Bochner `IntegrableOn` | `AEMeasurable` + `∫⁻ < ⊤` (A:238-242) | iterated `∫⁻ < ⊤` (B:133-135) | `∫⁻ < ⊤` (C:159-162) |
| **Reading vs paper** | caveat F14 | **faithful** (literal distinctness) | **vacuous, provable** | **weaker**: no local mass |

Reader B in detail (R2). `F₁ t =ᵐ[volume] F₂ t` with `F₁ t : Tor → Vel → ℝ` means: for a.e. x, the two velocity
profiles are equal at every v. Take F₀ = 0, F₁ = 0, F₂(t,x,v) = 1 if t > 0 and v = 0, else 0. F₂ = 0 a.e. on Ω at
every time, so every integral clause of B holds for it (gain vanishes off {v_* = -v}, ν vanishes, 𝒟 vanishes off
{v_* = -v}), yet F₂(1, x, ·) ≠ 0 as a function for every x, so B's distinctness holds. B's statement is thus an
existence statement for the vacuum, not a nonuniqueness theorem. All other B clauses are faithful.

Reader C in detail (R1). C writes local mass with its kinetic test class plus `∀ t x v w, φ t x v = φ t x w`
(C:128). `IsTest` makes φ vanish for |v| > R, so v-independence makes φ ≡ 0 and the clause says 0 + 0 = 0. C has no
local mass conservation. Not shown vacuous as a whole (the renormalized equation, conservation and dissipation
clauses remain), but strictly weaker than the paper.

Reader A: faithful to the literal theorem. Its only paper-level choice that differs from the frozen file is
distinctness at some t ≥ 0 (A:278-280 says so explicitly).

## 3. Closure plan

Shape: both sides are `∃ datum, ∃ F G T, ...`. Frozen ⇒ reader: take the frozen witness, build reader objects
(lift F to `E`/`Xs` by F_r(t,y,v) := F̃(t, π y, v), with F̃ a good representative), prove each reader clause.
Reader ⇒ frozen: descend (F(t, x̄, v) := F_r(t, rep x̄, v)) and prove each frozen clause, including
`collision_fibers`, `renormalized_integrable`, `local_mass_integrable`, `spacetime_measurable`.

Status by direction:

| Direction | Status |
|---|---|
| frozen ⇒ B | **closed now**: B is provable outright (R2); `fun _ => BRef2.readerB_main_proved`. |
| B ⇒ frozen | impossible by transport: B is a theorem about the vacuum, so this would be a proof of the frozen theorem. |
| frozen ⇒ C | closable; lemmas S1-S7, S9a, S10, S13, S14; local mass is trivial (C's test is 0). |
| C ⇒ frozen | blocked twice: C has no local mass (frozen `local_mass` underivable) and distinctness is ∃ t ≥ 0. |
| frozen ⇒ A | closable; as frozen ⇒ C plus S11 (A states integrability) and S12 (Fubini for ρ, j). |
| A ⇒ frozen | closable for every clause except distinctness (A gives t ≥ 0, frozen needs t ∈ [0,T]). Recommend closing A ⇒ frozen′ where frozen′ is the frozen statement with `∃ t, 0 ≤ t ∧ ¬(F t =ᵐ G t)`; frozen ⇒ frozen′ is one line. Then frozen = A + "difference inside the early interval", which is exactly caveat F14. |

Lemmas (S = shared):

| Lemma | Content | Used by | Mathlib at pin | Difficulty |
|---|---|---|---|---|
| S1 torus transport | y ↦ π y is measure preserving from vol on [0,1)³ to vol on `Position`; `torusRepresentative ∘ π = id` on [0,1)³; A also needs `EuclideanSpace` ↔ `Fin 3 → ℝ` | A, C both ways | `AddCircle.measurePreserving_mk` (Periodic.lean:91, on Ioc, Ico differs by a null set), `measurePreserving_pi` (Pi.lean:907), `Measure.restrict_pi_pi`, `PiLp.volume_preserving_toLp`, `AddCircle.equivIco` | routine |
| S2 phase / space-time transport | products of S1 with id on t, v, v_*, ω | A, C | `MeasurePreserving.prod`, `integral_map`, `lintegral_map` | routine |
| S3 collision null sets | for fixed ω, (v,w) ↦ (v',w') is a linear involution of ℝ³×ℝ³, so |det| = 1 and it preserves Lebesgue; hence f =ᵐ g on Ω gives equal Q^± fibers for a.e. (x,v) and equal 𝒟; also fiber measurability from space-time measurability | all frozen ⇒ reader (representative change); reader ⇒ frozen `collision_fibers` | `Measure.map_linearMap_addHaar_eq_smul_addHaar`, `LinearMap.det_comp`, Fubini/Tonelli | moderate |
| S4 sphere identity | ∫_{S²} |u·ω| dσ(ω) = 2π|u| | Q⁻ = F ν_F for A, B, C, both ways | not present. Ingredients: polar coordinates `measurePreserving_homeomorphUnitSphereProd` (HaarToSphere.lean:142) and either an explicit computation or `stdGaussian_map` (Gaussian/Multivariate.lean:126) for the law of ⟨u, X⟩ | **real analysis**, about 200-300 lines; the main computation |
| S5 fiber identification | where a fiber is integrable and a.e. ≥ 0, ofReal (Bochner) = `∫⁻ ofReal`; loss fiber = F(v)·2π∫|v-w|F by Tonelli + S4; Q⁺/(1+G), Q⁻/(1+G) and early gain/loss integrability transfer | A, C both ways | `ofReal_integral_eq_lintegral_ofReal`, `integrable_toReal_of_lintegral_ne_top`, `lintegral_prod` | routine given S3, S4 |
| S6 good representative | from weak continuity on [0,∞) and L¹ slices: a Borel jointly measurable F̃ ≥ 0 with F̃ t =ᵐ F t for EVERY t ≥ 0 (A, B, C all demand Borel `Measurable` and every-time clauses; frozen only gives space-time a.e. measurability, which fixes slices for a.e. t only). Construction in the lift: F̃(t,z) = limsup_n ⨍_{B(z,1/n)} F(t); each average is continuous in t (weak continuity with ψ = indicator of the projected ball) and measurable in z, so jointly measurable; for each t the averages converge a.e. (Lebesgue differentiation); then positive part | frozen ⇒ A, C | present: `IsUnifLocDoublingMeasure.ae_tendsto_average` (DensityTheorem.lean:159; vol on E×E is add-Haar, hence doubling), `measurable_uncurry_of_continuous_of_measurable` (StronglyMeasurable/Basic.lean:1262) | **real analysis**, about 250-400 lines; Mathlib has every ingredient |
| S7 datum representative | measurable version of f₀, positive part, times the indicator of |v| ≤ R; `Integrable entropyMoment` ↔ `∫⁻ < ⊤`; R ≤ 0 → max R 1 | A, C both ways | `AEStronglyMeasurable.mk`, `hasFiniteIntegral_iff_ofReal` | routine |
| S8 moments | from `finite_each_time`: |v|F, |v|²F, F log(F/M) - F + M integrable; ofReal of the integral = `∫⁻`; energy, ℋ_M, momentum transfer | all, both ways | `Integrable.mono'`, `Real.log_div`, `integral_eq_lintegral_of_nonneg_ae` | routine |
| S9 β classes | (a) C¹(ℝ) β is a `Renormalization`, `derivWithin (Ici 0) = deriv` there. (b) a `Renormalization` extends to C¹(ℝ) by β(z) = β'(0)z for z < 0, values on [0,∞) unchanged | (a) frozen ⇒ A, C; (b) A, C ⇒ frozen; B identical | `DifferentiableAt.derivWithin`, `uniqueDiffOn_Ici`, `HasDerivWithinAt.union`, `contDiff_one_iff_deriv` | (a) routine, (b) routine to moderate |
| S10 test classes | reader test → `KineticTest`/`MassTest`: multiply by χ(t) = `Real.smoothTransition (t+2)` (1 on t ≥ -1, 0 on t ≤ -2), descend by periodicity (`torusRepresentative (π y) - y ∈ ℤ³`); frozen test → reader test by composing with π. Transport derivative = reader's ∂_t + v·∇ at points of [0,1)³ with t ≥ 0 (A: same function and point; B: two `deriv`s; C: `deriv` + Σ vᵢ ∂ᵢ) | all | `Real.smoothTransition.contDiff`, `fderiv` chain rule, `HasFDerivAt.comp` | routine to moderate |
| S11 integrability of weak-form integrands | |β(z)| ≤ C z (mean value), |β'(G)|Q^± ≤ C Q^±/(1+G), φ and Dφ bounded with compact t, v support; F(1+|v|) on [0,R]×Ω | A ⇒ frozen (`renormalized_integrable`, `local_mass_integrable`), frozen ⇒ A (A states integrability) | `Convex.norm_image_sub_le_of_norm_derivWithin_le`, `Integrable.mono'`, `integrableOn_Icc_iff` | routine to moderate |
| S12 local mass Fubini | ∫∫∫ F(∂_tψ + v·∇ψ) = ∫∫ (ρ∂_tψ + j·∇ψ), plus A's integrability of its (t,x) integrands | A both ways | `integral_prod`, `ContinuousLinearMap.integral_comp_comm` | moderate |
| S13 entropy pieces | `dissIntegrand`/`dd`/`dlog` = `extendedEntropyProduction` on [0,∞)²; `HM = ofReal relativeEntropy`; 1/4 = 4⁻¹ | all | case split; `ofReal_integral_eq_lintegral_ofReal` | routine |
| S14 strong continuity | `eLpNorm f 1 = ∫⁻ ofReal |f|` | all | `eLpNorm_one_eq_lintegral_enorm`, `Real.enorm_eq_ofReal_abs` | routine |

Cheapest reader to close first. Frozen ⇒ B is already closed, but it carries no information (B is vacuous).
Among informative closures, **frozen ⇒ C** is cheapest: positions are `Fin 3 → ℝ`, matching the `AddCircle` pi
directly; no periodicity of F to prove; local mass is the zero test; C's unguarded Bochner integrals only need
a.e. equality of integrands (`integral_congr_ae`), not integrability. Then **frozen ⇒ A** (adds S11, S12,
`EuclideanSpace` positions) and **A ⇒ frozen′** (no S6, since A's F is already Borel). The bottlenecks are S6
(good representative) and S4 (the 2π identity); S3 is needed by every direction. Order: S1, S2, S7, S8, S13, S14
(routine), S3, S4, S5, S6, S9, S10, then per reader S11, S12.

Repeated pattern worth a brief-level rule: a.e. equality of a curried density, `F t =ᵐ[volume] G t` with
`F t : X → Y → ℝ`, is a.e. in X only and makes distinctness vacuous (reader B); the frozen file and readers A, C
uncurry it. Also, a "test independent of v" combined with a test class that has a velocity cutoff is the zero
test (reader C).

## Appendix: compiled referee checks (scratch `bref/`, imports the frozen and reading oleans)

### BRef1.lean
```lean
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Readings.BoltzmannB
import Readings.BoltzmannC

open MeasureTheory Set Filter

namespace BRef1

/-- Frozen: the body of `relativeEntropy` is the whole `F log(F/M) - F + M` (parse check). -/
example (f : OAI.BoltzmannNonuniqueness.Density) :
    OAI.BoltzmannNonuniqueness.relativeEntropy f =
      ∫ z, (f z * Real.log (f z / OAI.BoltzmannNonuniqueness.maxwellian z.2) - f z +
        OAI.BoltzmannNonuniqueness.maxwellian z.2) := rfl

/-- Frozen: distinctness and the initial condition are a.e. on the uncurried phase space. -/
example (F G : OAI.BoltzmannNonuniqueness.Evolution) (t : ℝ) :
    (F t =ᵐ[volume] G t) = ∀ᵐ z : OAI.BoltzmannNonuniqueness.Phase, F t z = G t z := rfl

/-- Reader B: `F₁ t =ᵐ[volume] F₂ t` is a.e. in the torus variable only, with equality of whole
velocity profiles. -/
example (F₁ F₂ : ReaderBzB.Dens) (t : ℝ) :
    (F₁ t =ᵐ[volume] F₂ t) = ∀ᵐ x : ReaderBzB.Tor, F₁ t x = F₂ t x := rfl

/-- Reader C: the local mass clause only admits the zero test (a velocity-independent test that
vanishes for large `|v|` vanishes everywhere). -/
theorem readerC_mass_test_zero (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ)
    (hφ : ReaderBzC.IsTest φ) (hv : ∀ t x v w, φ t x v = φ t x w) : ∀ t x v, φ t x v = 0 := by
  obtain ⟨-, -, R, hR⟩ := hφ
  intro t x v
  obtain ⟨w, hw⟩ : ∃ w : ReaderBzC.Vel, R < ‖w‖ := by
    obtain ⟨u, hu⟩ := exists_norm_eq ReaderBzC.Vel (by positivity : (0 : ℝ) ≤ |R| + 1)
    exact ⟨u, by rw [hu]; linarith [le_abs_self R]⟩
  rw [hv t x v w]
  exact hR t x w (Or.inr hw)

end BRef1
```

### BRef2.lean (reader B is provable)
```lean
import Readings.BoltzmannB

/-! Referee check: reader B's `reading_main` is provable with the zero datum, because its
distinctness `¬ (F₁ t =ᵐ[volume] F₂ t)` is a.e. in the torus variable only (equality of whole
velocity profiles), so two solutions that agree a.e. on phase space count as distinct. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BRef2
open ReaderBzB

instance : IsFiniteMeasure σ := by unfold σ; infer_instance
instance : SFinite σ := inferInstance
instance : SFinite (volume : Measure Vel) := inferInstance
instance sf2 : SFinite ((volume : Measure Vel).prod σ) := Measure.prod.instSFinite
instance sf3 : SFinite ((volume : Measure Vel).prod ((volume : Measure Vel).prod σ)) :=
  Measure.prod.instSFinite

open Classical in
/-- The zero density, switched to `1` on the null set `{v = 0}` at the times in `S`. -/
noncomputable def Fz (S : Set ℝ) : Dens := fun t _ v => if t ∈ S ∧ v = 0 then 1 else 0

lemma ae_vel_ne (u : Vel) : ∀ᵐ v : Vel, v ≠ u := by
  simp [ae_iff, measure_singleton]

lemma ae_phase_ne : ∀ᵐ p : Tor × Vel, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_vel_ne 0)

lemma Fz_eq_zero_of_ne (S : Set ℝ) (t : ℝ) (x : Tor) {v : Vel} (hv : v ≠ 0) : Fz S t x v = 0 := by
  simp [Fz, hv]

lemma Fz_nonneg (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : 0 ≤ Fz S t x v := by
  unfold Fz; split_ifs <;> norm_num

lemma vp_add_wp (v w : Vel) (n : Sph) : vp v w n + wp v w n = v + w := by
  simp only [vp, wp]; abel

lemma prod_zero_of_sum_ne (S : Set ℝ) (t : ℝ) (x : Tor) {a b : Vel} (h : a + b ≠ 0) :
    Fz S t x a * Fz S t x b = 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; simp [ha] at h
    simp [Fz_eq_zero_of_ne S t x hb]
  · simp [Fz_eq_zero_of_ne S t x ha]

lemma gain_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : gain (Fz S t x) v = 0 := by
  unfold gain
  have h1 : ∀ᵐ q : Vel × Sph ∂((volume : Measure Vel).prod σ), q.1 ≠ -v :=
    Measure.quasiMeasurePreserving_fst.ae (ae_vel_ne (-v))
  rw [← lintegral_zero (μ := (volume : Measure Vel).prod σ)]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with q hq
  have hs : vp v q.1 q.2 + wp v q.1 q.2 ≠ 0 := by
    rw [vp_add_wp]; intro h; apply hq; rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  have := prod_zero_of_sum_ne S t x hs
  rw [← ENNReal.ofReal_mul (Fz_nonneg _ _ _ _), this]
  simp

lemma nu_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : nu (Fz S t x) v = 0 := by
  unfold nu
  have : (∫⁻ w : Vel, ENNReal.ofReal (‖v - w‖ * Fz S t x w)) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure Vel))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_vel_ne 0] with w hw
    simp [Fz_eq_zero_of_ne S t x hw]
  rw [this, mul_zero]

lemma Qp_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : Qp (Fz S) t x v = 0 := gain_Fz S t x v

lemma Qm_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : Qm (Fz S) t x v = 0 := by
  simp [Qm, nu_Fz]

lemma Qr_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : Qr (Fz S) t x v = 0 := by
  simp [Qr, Qp_Fz, Qm_Fz]

lemma Dis_Fz (S : Set ℝ) (t : ℝ) : Dis (Fz S t) = 0 := by
  unfold Dis
  have h2 : ∀ᵐ r : Vel × (Vel × Sph) ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod σ)),
      r.2.1 ≠ -r.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun v =>
      Measure.quasiMeasurePreserving_fst.ae (ae_vel_ne (-v)))
    exact (measurableSet_eq_fun measurable_snd.fst measurable_fst.neg).compl
  have h3 : ∀ᵐ z : Tor × (Vel × (Vel × Sph)) ∂((volume : Measure Tor).prod
      ((volume : Measure Vel).prod ((volume : Measure Vel).prod σ))), z.2.2.1 ≠ -z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae h2
  have : (∫⁻ z : Tor × Vel × Vel × Sph,
      ENNReal.ofReal |aa z.2.1 z.2.2.1 z.2.2.2| *
        dd (Fz S t z.1 (vp z.2.1 z.2.2.1 z.2.2.2) * Fz S t z.1 (wp z.2.1 z.2.2.1 z.2.2.2))
           (Fz S t z.1 z.2.1 * Fz S t z.1 z.2.2.1)
      ∂((volume : Measure Tor).prod ((volume : Measure Vel).prod
        ((volume : Measure Vel).prod σ)))) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure Tor).prod ((volume : Measure Vel).prod
        ((volume : Measure Vel).prod σ)))]
    refine lintegral_congr_ae ?_
    filter_upwards [h3] with z hz
    have hs : z.2.1 + z.2.2.1 ≠ 0 := by
      intro h; apply hz; rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have hs' : vp z.2.1 z.2.2.1 z.2.2.2 + wp z.2.1 z.2.2.1 z.2.2.2 ≠ 0 := by
      rw [vp_add_wp]; exact hs
    rw [prod_zero_of_sum_ne S t z.1 hs, prod_zero_of_sum_ne S t z.1 hs']
    simp [dd]
  rw [this, mul_zero]

lemma uncurry_ae_zero (S : Set ℝ) (t : ℝ) :
    (fun p : Tor × Vel => Fz S t p.1 p.2) =ᵐ[volume] fun _ => 0 := by
  filter_upwards [ae_phase_ne] with p hp
  exact Fz_eq_zero_of_ne S t p.1 hp

lemma measurable_Fz (S : Set ℝ) (hS : MeasurableSet S) :
    Measurable (fun q : ℝ × Tor × Vel => Fz S q.1 q.2.1 q.2.2) := by
  unfold Fz
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_fst hS).inter (measurableSet_eq_fun measurable_snd.snd measurable_const)

/-- Every `Fz S` with `0 ∉ S` is admissible for the zero datum in reader B's sense. -/
theorem admissible_Fz (S : Set ℝ) (hS : MeasurableSet S) (h0 : (0 : ℝ) ∉ S) :
    Admissible (fun _ _ => 0) (Fz S) := by
  have hint : ∀ t (g : Tor × Vel → ℝ), (∫ p : Tor × Vel, Fz S t p.1 p.2 * g p) = 0 := by
    intro t g
    rw [← integral_zero (Tor × Vel) ℝ]
    refine integral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  refine ⟨fun t x v => Fz_nonneg S t x v, measurable_Fz S hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- integrable slices
    intro t _
    exact (integrable_zero _ _ _).congr (uncurry_ae_zero S t).symm
  · -- weak continuity
    intro g _ _
    have : (fun t => ∫ p : Tor × Vel, Fz S t p.1 p.2 * g p) = fun _ => 0 := funext fun t => hint t g
    rw [this]; exact continuousOn_const
  · -- initial datum (curried a.e.)
    refine ae_of_all _ fun x => ?_
    funext v; simp [Fz, h0]
  · -- uniform bound
    intro T
    refine ⟨0, fun t _ => ?_⟩
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, ← lintegral_zero (μ := (volume : Measure (Tor × Vel)))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  · -- (ii) integrability of Q^± / (1 + G)
    intro T
    simp [Qp_Fz, Qm_Fz]
  · -- renormalized equation
    intro β hβ φ _
    have hβ0 : β 0 = 0 := hβ.2.1
    have hin : ∀ t, (∫ p : Tor × Vel,
        (M p.2 * β (Gf (Fz S) t p.1 p.2) *
            (deriv (fun s => φ s p.1 p.2) t +
              deriv (fun ε : ℝ => φ t (shift p.1 p.2 ε) p.2) 0) +
          derivWithin β (Ici 0) (Gf (Fz S) t p.1 p.2) * Qr (Fz S) t p.1 p.2 * φ t p.1 p.2)) = 0 := by
      intro t
      rw [← integral_zero (Tor × Vel) ℝ]
      refine integral_congr_ae ?_
      filter_upwards [ae_phase_ne] with p hp
      simp [Gf, Fz_eq_zero_of_ne S t p.1 hp, Qr_Fz, hβ0]
    simp only [hin, integral_zero, zero_div, hβ0, mul_zero, zero_mul, add_zero]
  · -- local mass
    intro ψ _
    have hρ : ∀ t x, (∫ v : Vel, Fz S t x v) = 0 := by
      intro t x
      rw [← integral_zero Vel ℝ]
      refine integral_congr_ae ?_
      filter_upwards [ae_vel_ne 0] with v hv
      simp [Fz_eq_zero_of_ne S t x hv]
    have hj : ∀ t x, (∫ v : Vel, Fz S t x v • v) = 0 := by
      intro t x
      rw [← integral_zero Vel Vel]
      refine integral_congr_ae ?_
      filter_upwards [ae_vel_ne 0] with v hv
      simp [Fz_eq_zero_of_ne S t x hv]
    have hpt : ∀ t x, ((∫ v : Vel, Fz S t x v) * deriv (fun s => ψ s x) t +
        deriv (fun ε : ℝ => ψ t (x + proj (ε • (∫ v : Vel, Fz S t x v • v).ofLp))) 0) = 0 := by
      intro t x
      rw [hρ, hj]
      have : (fun ε : ℝ => ψ t (x + proj (ε • (0 : Vel).ofLp))) = fun _ => ψ t x := by
        funext ε
        have : proj (ε • (0 : Vel).ofLp) = 0 := by
          funext i; simp [proj]
        rw [this, add_zero]
      rw [this, deriv_const]; simp
    simp [hpt]
  · -- momentum
    intro t _
    rw [show (∫ p : Tor × Vel, (fun _ _ => (0 : ℝ)) p.1 p.2 • p.2) = 0 by simp]
    rw [← integral_zero (Tor × Vel) Vel]
    refine integral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  · -- energy
    intro t _
    refine lintegral_mono_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  · -- entropy
    intro t _
    simp only [Dis_Fz, lintegral_zero, add_zero]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]

lemma strongCont_Fz (S : Set ℝ) (T : ℝ) : StrongCont (Fz S) T := by
  intro t _
  have : (fun s => ∫⁻ p : Tor × Vel, ENNReal.ofReal |Fz S s p.1 p.2 - Fz S t p.1 p.2|) =
      fun _ => 0 := by
    funext s
    rw [← lintegral_zero (μ := (volume : Measure (Tor × Vel)))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne _ _ p.1 hp]
  rw [this]; exact tendsto_const_nhds

lemma gainLossInt_Fz (S : Set ℝ) (T : ℝ) : GainLossInt (Fz S) T := by
  simp [GainLossInt, Qp_Fz, Qm_Fz]

theorem readerB_main_proved :
    ∃ F₀ : Tor → Vel → ℝ,
      Measurable (fun p : Tor × Vel => F₀ p.1 p.2) ∧ (∀ x v, 0 ≤ F₀ x v) ∧
      (∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ x v = 0) ∧
      (∫⁻ p : Tor × Vel,
        ENNReal.ofReal (F₀ p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (F₀ p.1 p.2)|))) < ⊤ ∧
      ∃ F₁ F₂ : Dens, Admissible F₀ F₁ ∧ Admissible F₀ F₂ ∧
        (∃ t, 0 ≤ t ∧ ¬ (F₁ t =ᵐ[volume] F₂ t)) ∧
        ∃ T₀ : ℝ, 0 < T₀ ∧ StrongCont F₁ T₀ ∧ StrongCont F₂ T₀ ∧
          GainLossInt F₁ T₀ ∧ GainLossInt F₂ T₀ := by
  refine ⟨fun _ _ => 0, measurable_const, fun _ _ => le_rfl, ⟨0, fun _ _ _ => rfl⟩, by simp,
    Fz ∅, Fz (Ioi 0), admissible_Fz ∅ MeasurableSet.empty (by simp),
    admissible_Fz (Ioi 0) measurableSet_Ioi (by simp), ⟨1, zero_le_one, ?_⟩, 1, one_pos,
    strongCont_Fz _ _, strongCont_Fz _ _, gainLossInt_Fz _ _, gainLossInt_Fz _ _⟩
  intro h
  obtain ⟨x, hx⟩ := h.exists
  have := congrFun hx 0
  simp [Fz] at this

/-- The proved statement is reader B's `reading_main` statement. -/
example : type_of% @ReaderBzB.reading_main := readerB_main_proved

#print axioms readerB_main_proved

end BRef2
```

### BRef3.lean (zero datum is unique in the frozen statement)
```lean
import ComparatorChallenges.BoltzmannNonuniqueness

/-! Referee check: in the frozen statement the zero datum admits only the zero solution (up to
null sets at each time), so the trivial "two solutions of the vacuum" route is closed, and the
frozen distinctness is a.e. on the uncurried phase space. -/

open MeasureTheory Set Filter

namespace BRef3
open OAI.BoltzmannNonuniqueness

lemma ae_snd_ne : ∀ᵐ z : Phase, z.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (by simp [ae_iff, measure_singleton] : ∀ᵐ v : Velocity, v ≠ 0)

theorem zero_datum_forces_zero (F : Evolution) (h : AdmissibleGlobal (fun _ => 0) F)
    (t : ℝ) (ht : 0 ≤ t) : F t =ᵐ[volume] fun _ => 0 := by
  obtain ⟨hnn, hmeas, hmom⟩ := h.finite_each_time t ht
  have he := h.energy_inequality t ht
  have h0 : energy (fun _ : Phase => (0 : ℝ)) = 0 := by simp [energy]
  rw [h0] at he
  set g : Phase → ℝ := fun z => ‖z.2‖ ^ 2 * F t z with hg
  have gmeas : AEStronglyMeasurable g volume :=
    ((continuous_snd.norm.pow 2).aestronglyMeasurable).mul hmeas
  have gint : Integrable g := by
    refine Integrable.mono' hmom.norm gmeas ?_
    filter_upwards [hnn] with z hz
    simp only [hg, entropyMoment, norm_mul, Real.norm_eq_abs, abs_of_nonneg hz]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z.2‖ ^ 2 + |Real.log (F t z)|),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z.2‖ ^ 2)]
    nlinarith [abs_nonneg (Real.log (F t z)), sq_nonneg ‖z.2‖]
  have gnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [hnn] with z hz
    exact mul_nonneg (by positivity) hz
  have hint0 : ∫ z, g z = 0 := le_antisymm he (integral_nonneg_of_ae gnn)
  have gz := (integral_eq_zero_iff_of_nonneg_ae gnn gint).1 hint0
  filter_upwards [gz, ae_snd_ne] with z hz hv
  have : ‖z.2‖ ^ 2 ≠ 0 := by positivity
  simpa [hg, this] using hz

/-- Hence no frozen witness can use the zero datum. -/
theorem no_zero_datum_witness (F G : Evolution) (T : ℝ)
    (hF : AdmissibleGlobal (fun _ => 0) F) (hG : AdmissibleGlobal (fun _ => 0) G) :
    ¬ ∃ t ∈ Icc 0 T, ¬ (F t =ᵐ[volume] G t) := by
  rintro ⟨t, ht, hne⟩
  exact hne ((zero_datum_forces_zero F hF t ht.1).trans (zero_datum_forces_zero G hG t ht.1).symm)

#print axioms no_zero_datum_witness

end BRef3
```
