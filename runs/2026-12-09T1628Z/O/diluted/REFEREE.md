# Hostile referee: frozen `OAI.DilutedSpinGlass.mezard_parisi` vs `main:theorem` (run 2026-12-09T1628Z, target O, diluted)

Inputs read in full: `sources/excerpts.tex` (abstract + section 2, 151 lines),
`/home/claude/openai-math/lean/ComparatorChallenges/DilutedSpin.lean` (154 lines, cited as `F:<line>`),
`A/reading.lean`, `B/reading.lean`, `C/reading.lean` (cited `A:`, `B:`, `C:`), Mathlib at the pin.
No OpenAI proof file, review or web page was read.

Lean evidence: `/tmp/claude-0/-home-claude-formalization/198662f6-9139-5692-97fa-b9a006193c95/scratchpad/referee/R1.lean`
imports the frozen file and compiles at the pin with no `sorry` and no error (proof of (R1a) is copied in the appendix
so that it survives the scratchpad). It checks:
(R1a) `logMean_abs_le`: `|g| ≤ c` and positive exponents give `|logMean r g m eta| ≤ c` for every `r`, whether the
Bochner integrals inside are genuine or junk 0;
(R1b) `‖θ‖ = Finset.univ.sup' _ (fun s => |θ s|)` for `θ : Interaction p`;
(R1c) the sigma-field on `Hierarchy 0` is `Real.measurableSpace` (`rfl`);
(R1d) the sigma-field on `Hierarchy (r+1)` is `borel (ProbabilityMeasure (Hierarchy r))` (`rfl`);
(R1e) `∫ k, f k ∂poissonMeasure r = ∑' k, Poisson weight • f k` with no integrability hypothesis (`integral_poissonMeasure`).

## 1. Findings on the frozen statement

Verdict: **no mismatch found**. One caveat (F10) about junk values that cannot occur but whose absence is not
provable from Mathlib at the pin for all depths.

| # | Aspect | Severity | Evidence |
|---|---|---|---|
| F1 | Model data: joint law of (θ, a, b, f) instead of "there exists a representation" | none | `Model.disorder : ProbabilityMeasure (InteractionSample p)` (F:19-25) is the joint law of θ with its witnesses; `pressure`, `edge`, `siteLog` only use `.1` (F:56, F:87, F:92, F:137), so the model depends only on the θ-marginal. Paper (tex:36-48) asks for a representation on some space. Frozen ⇒ paper: take Ω = `InteractionSample p`, coordinates as witnesses. Paper ⇒ frozen: push the coupling forward, `disorder := P.map (θ', a, b, f)`; every hypothesis transfers (all are statements about the joint law). Equivalent. Nothing forces `a` (tex:54-55, F:37 only `0 < a`). |
| F2 | a.s. vs sure, placement of the quantifier over s | none | F:36-39: one `∀ᵐ` containing `0 < a` and `∀ s, (identity ∧ strict bound)`. Paper tex:38-43: bound "a.s." for every spin tuple, identity for every tuple. `{-1,1}^p` is finite, so `∀ᵐ ∀ s` ↔ `∀ s ∀ᵐ`; a sure identity is recovered by modifying θ', a, b on a null set (law and independence unchanged). |
| F3 | Independence: f iid, b independent of f | none | F:40-47: `iIndepFun` of the p coordinates of f, `IdentDistrib` for every pair, `IndepFun b f` (f as the whole tuple). Matches tex:44-45. |
| F4 | Positivity with finite moments | none | F:48-51: `Integrable ((-b)^n)` and `0 ≤ ∫ (-b)^n` for n ≥ 1; tex:47-49 says "interpreted as finite real expectations". Same `b` as in the representation. |
| F5 | Integrability, B(θ) as sup norm | none | F:33-35 `Integrable ‖z.1‖` and `Integrable |h|`. (R1b) proves `‖θ‖ = max_s |θ s|` (Pi sup norm). Measurability is automatic (continuous). Matches tex:16-19. |
| F6 | F_N | none | F:64-72: `∫ k ∂poissonMeasure (α N)`, `Measure.pi` of N(k) copies of the joint law and N copies of the field, then the uniform average over all `indices : Fin k → Fin p → Fin N` (sum over all index functions divided by the card N^(pk)): independent uniform indices with replacement (tex:20-33). `logWeight` (F:54-56) is `Σ_j θ_j(σ∘indices j) + Σ_i h_i σ_i` = -H_N; `logPartition` takes `log Σ_σ exp`, argument > 0. `/ N` outside. N = 0 gives 0 (division by 0), irrelevant for `atTop`. The Poisson integral equals the weighted series unconditionally (R1e). Every inner integrand is continuous in (θ, h) and bounded by `N log 2 + Σ_j ‖θ_j‖ + Σ_i |h_i|`, integrable under F5, so no Bochner junk. |
| F7 | q, C, U, position of ε | none | F:74-87: `q x s = e^{x s}/(2 cosh x)`, `edge` = C_θ, `message` = U_θ with `appendSpin` putting ε in the LAST slot (F:81-82, `l.val < p-1` else ε), as tex:71-72 `θ(s_1..s_{p-1}, ε)`. `siteLog` (F:89-92) is `log((Σ_ε exp(hε + Σ_j U_{θ_j}(x^j; ε)))/2)` = log V_s; edge integrand `log (edge θ x)` = log V_e. All `log` arguments are sums of positive terms. |
| F8 | Hierarchy, topology, sigma-field | none | F:96-102: `Hierarchy 0 = ℝ`, `Hierarchy (r+1) = ProbabilityMeasure (Hierarchy r)` with Mathlib's weak topology and, by the local instance, the Borel sigma-field of that topology (R1d), not Mathlib's Giry sigma-field. Literal reading of tex:79-81. ζ ranges over `Hierarchy (r+1)` = 𝓜_{r+1} (F:140). |
| F9 | Chain, labels, T_d nesting, log form | none | `logMean` (F:107-113): `logMean (r+1) g m η = log(∫ exp(m_0 · logMean r g (tail m) x) d⊗_i η_i(x)) / m_0`. With g = log V this is log T_0 V: the outer exponent is `m 0` = m_1, the inner one m_r, the integration at each level is over the next level of ALL labels jointly with law ⊗_ω η^ω (Markov chain, tex:83-110), and the disorder is a fixed argument of g. `trialLog` (F:117-120) draws η_0^ω iid ζ. Labels: `Fin k × Fin (p-1)` for V_s, `ι` of size p for V_e, separate expectations (tex:92, 125-126). Log-exp form = power form whenever the integrals are genuine (then the integral is > 0). |
| F10 | Bochner junk inside `logMean`, `trialLog`, `functional` | **caveat** (not reachable; non-reachability not provable at the pin for depth ≥ 3) | If an integrand were not AEStronglyMeasurable, the integral would be 0, `logMean` would be `log 0 / m = 0`, i.e. T_d V silently replaced by 1 on that set of η: the value of 𝓑_r would move in no fixed direction (it is a different functional, neither systematically easier nor false). Not reachable: every integrand is bounded (R1a) and, mathematically, measurable, since every `Hierarchy r` is Polish and the nested maps are continuous / Giry-measurable. But a Lean proof of measurability needs `Hierarchy r` separable metrizable at every level, and Mathlib at the pin has metrizability of `ProbabilityMeasure X` (LevyProkhorovMetric.lean:688-699) but NO separability or second countability of `ProbabilityMeasure X`. With what is present, the portmanteau route (Portmanteau.lean:326, needs `HasOuterApproxClosed` of the base) covers ζ ∈ `Hierarchy (r+1)` for r ≤ 2 only. The frozen statement is faithful; this is a closure cost (L5). |
| F11 | r = 0 | none | `logMean 0 g _ x = g x`, `trialLog 0 ζ` integrates g against ⊗ ζ with ζ ∈ `Hierarchy 1` = P(ℝ); `Exponents` on `Fin 0` is vacuous (F:109, F:117-124). Matches tex:129-131. |
| F12 | Exponents | none | F:123-124 `StrictMono m ∧ ∀ i, 0 < m i ∧ m i < 1` = 0 < m_1 < … < m_r < 1. |
| F13 | 𝓑_r | none | F:127-137 `log 2 + (∫ k ∂Po(αp), ∫ θ's ∂⊗, ∫ h, trialLog (siteLog)) − α·(p−1)·∫ θ, trialLog (log edge)`, integrals parenthesized; `(p - 1 : ℕ)` is safe since p ≥ 2. Matches tex:123-127 with k ~ Poisson(αp) and fresh θ, θ_j, h. |
| F14 | Φ_r as real `sInf`, `⨅ r` in ℝ | none | Set nonempty (Dirac ζ; e.g. m_i = (i+1)/(r+1)). Bounded below junk-robustly: (R1a) plus `integral_undef`, `norm_integral_le_integral_norm`, `integral_mono_of_nonneg` give `|𝓑_r| ≤ log 2 + E|h| + αp·E B + α(p−1)·E B` for every ζ, m, r, junk or not. So `sInf` and `⨅ r` (range bounded below, ℕ nonempty) are genuine infima, never the junk 0. |
| F15 | `Real.log` of 0 or negative | none | `log Z`, `log edge`, `message`, `siteLog` have positive arguments; `log` in `logMean` sees 0 only in the unreachable junk case of F10. |
| F16 | Convergence | none | `Tendsto (pressure M) atTop (𝓝 (variationalValue M))` in ℝ: asserts existence of a finite limit and equality with the (finite) infimum; tex:142-145. |
| F17 | Vacuity | none | θ = 0, a = 1, b = 0, f = 0, h = 0 is admissible (identity 1 = 1, bound 0 < 1, independence trivial, moments 0). Even p, p ≥ 2, α > 0 present (F:30-32). |

## 2. Per-reader differences (aspect by aspect)

"=" means same as frozen up to a routine rewrite; otherwise the difference and its severity (all reading-side only:
none changes the mathematical content).

| Aspect | Frozen | A | B | C |
|---|---|---|---|---|
| Disorder data | joint law of (θ,a,b,f) (F:24) | marginal `μθ` + ∃ coupling on some Ω (A:50-61) | marginal + `∃ R : Representation` structure (B:26-52, 200) | marginal + ∃ coupling (C:134-144) |
| Identity, a > 0 | a.s., inside one `∀ᵐ` (F:36-39) | a.s. per s (A:57-60) | `∀ᵐ ∀ s` (B:40-43) | SURE for identity and a > 0 (C:138-139); bound a.s. per s |
| Independence | `iIndepFun`, `IdentDistrib`, `IndepFun b f` | = (A:55-56) | = (B:44-46) | `iIndepFun`; `map` equality; `Indep (comap b) (⨆ comap f_ℓ)` (C:141-143) |
| Moments | separate integrable + `0 ≤ ∫` | = (A:61) | = (B:51-52) | = (C:144) |
| Integrability | `Integrable ‖θ‖`, `Integrable |h|` | `∫⁻ ofReal B + ∫⁻ ofReal |h| < ∞`, B as `sup'` (A:28-36) | `Integrable Bnorm` (`sup'`) (B:18-19, 199) | `Integrable Bsup` (`⨆` in ℝ) (C:41, 132) |
| α | `ℝ≥0`, `0 < α` | `ℝ`, `0 < α`, `toNNReal` | `ℝ`, own Poisson weight `poissonW` | `ℝ`, `poissonPMFReal ∘ toNNReal` |
| F_N | `∫ k ∂Po`, iterated ∫θ ∫h, index average, `/N` | joint law with `infinitePi` sequences, `Finset.range M`, `unifFin`, defined for N ≥ 1 only (A:84-95) | `∑' M` weight × ∫ over product (θs, idx ~ ⊗ unif, h) (B:75-87) | `∑' M` weight × ∫θs ∫hs `(1/N)^(pM) Σ_idx` (C:97-101); closest to frozen |
| N = 0 | value 0, irrelevant | sequence `n ↦ F_{n+1}` (A:236) | value 0 | value 0 |
| Hierarchy type | `TopCat` recursion, Borel of weak (F:96-102) | bundle `Lv`, Borel of weak (A:119-137) | bundle `Lvl`, `PM` with Borel of weak (B:94-127) | sigma type, Mathlib GIRY sigma-field, no topology (C:22-30) |
| T_d form | log-exp, Bochner (F:107-113) | power form in `ℝ≥0∞`, lintegral, ENNReal rpow (A:166-171) | power form, Real rpow, Bochner (B:164-168) | power form, Real rpow, Bochner (C:70-79) |
| Exponent indexing | `Fin r → ℝ`, `m 0` outermost | `Fin r`, `Fin.tail`, `e 0` outermost | `ℕ → ℝ`, stage n+1 uses `m (r-n)`, m 1 outermost, `Adm` on 1..r | `ℕ → ℝ`, `m 1` outermost then shift, `Adm` on 1..r |
| Site term integration | ∫k ∫θs ∫h ∫η | one joint ∫ over (k, θ sequence, h, η over ℕ × Fin(p−1) labels via `infinitePi`) of `log (T0Vs).toReal` (A:187-198, 219) | ∑' k × ∫ over (θs, h) product of ∫η | ∑' k × ∫h ∫θs ∫η (h outermost) |
| Edge term | ∫θ ∫η | joint ∫ over (θ, η) (A:201-208) | ∫θ ∫η | ∫θ ∫η |
| α(p−1) | `((p-1:ℕ):ℝ)` | `(p:ℝ) - 1` | `(p:ℝ) - 1` | `(p:ℝ) - 1` |
| Φ_r | `sInf` in ℝ | `⨅` in EReal (A:224-226) | `sInf` in ℝ (B:191-192) | `⨅ ζ, ⨅ m : subtype` in ℝ (C:121-122) |
| inf over r | `⨅ r` in ℝ | `⨅ r` in EReal | `⨅ r` in ℝ | `⨅ r` in ℝ |
| Conclusion | `Tendsto F (𝓝 inf)` | `∃ L : ℝ, Tendsto F_{n+1} (𝓝 L) ∧ ↑L = inf` (A:236-237) | = frozen form (B:201) | `∃ L, Tendsto F (𝓝 L) ∧ L = inf` (C:145-146) |
| Extra claims | none | separate `reading_wellposed` (A:245-259), not part of the comparison | none | none |

Reader findings: none of A, B, C misreads the paper. All three put ε last, m_1 outermost, Poisson(αN) and
Poisson(αp), indices with replacement, positive-sign pressure. C's Giry sigma-field is a reading-side difference
that is equivalent only through Giry = Borel on Polish spaces (L7 below).

## 3. Closure plan (reader ⇔ frozen, both directions)

Shape of each equivalence: for a reader instance (μθ, μh, α, coupling) build the frozen model
`M := ⟨α, P.map (θ',a,b,f), μh⟩` and conversely from `M` build the reader instance (μθ := marginal of
`M.disorder`, Ω := `InteractionSample p`). Then prove pointwise `pressure M N = F_reader N` (N ≥ 1) and
`phi M r = Φ_reader r` for all r. The two directions of the theorem equivalence differ only in L1; L2 to L10 are
equalities used in both.

| Lemma | Content | Readers | Mathlib at pin | Difficulty |
|---|---|---|---|---|
| L1 model bridge | coupling ↔ joint law; hypotheses transfer by `Measure.map` and back by coordinate projections | A, B, C | present: `ae_map_iff`, `integrable_map_measure`, `iIndepFun_iff_map_fun_eq_pi_map` (Independence/Basic.lean:859), `IndepFun.comp`, `IdentDistrib.comp`, `ae_all_iff` | easy-medium |
| L1c sure vs a.s. | modify θ', a, b on a measurable null set (θ' := 0, a := 1, b := 0) to get C's sure identity and a > 0 | C | present: `exists_measurable_superset_of_null`, `Measure.map_congr`, `IndepFun` / `iIndepFun` stable under a.e. equality (via `ae_eq` congruence) | easy |
| L1d independence forms | `Indep (comap b) (⨆ ℓ comap f_ℓ)` ↔ `IndepFun b (fun ω ℓ => f ℓ ω)`; `map` equality ↔ `IdentDistrib` | C | present: `MeasurableSpace.pi` = `⨆ comap eval`, `MeasurableSpace.comap_iSup`, `comap_comp` | easy |
| L2 integrability forms | `‖θ‖` = `sup'` (done, R1b) = `⨆` (ciSup on finite type); lintegral < ∞ ↔ `Integrable` | A (lintegral), B, C | present: `Finset.measurable_sup'`, `hasFiniteIntegral_iff_ofReal`, `ENNReal.add_lt_top` | easy |
| L3 F_N bridge | `∫ k ∂Po = ∑' weight •` (R1e, done); `Measure.pi` of the marginal (`Measure.pi_map_pi`, Pi.lean:385); index average = integral against ⊗ uniform (`integral_fintype`, `Measure.pi_pi`); iterated vs product integral; A: marginal of `infinitePi` on first M coordinates (`infinitePi_map_restrict`, ProductMeasure.lean:374) and N+1 shift (`tendsto_add_atTop_iff_nat`) | A (hardest), B, C (C nearly literal) | present | easy (C), medium (B), medium (A) |
| L4 junk-robust bounds | `logMean_abs_le` (done, R1a); bound on `functional`; nonempty + `BddBelow` of the Φ_r set and of `range phi` | frozen side, shared | present: `integral_undef`, `norm_integral_le_integral_norm`, `integral_mono_of_nonneg`; Poisson first moment not packaged (derive from `hasSum_one_poissonMeasure` / exp series) | easy |
| L5 non-junk at every depth | for every r, g continuous bounded in (x, parameters): `x ↦ logMean r g m x` and the reader analogues are measurable on `(ι → level r)`, jointly in (θ, h); hence integrable and the inner integrals are > 0 | A, B, C (shared core) | ABSENT: separability / second countability of `ProbabilityMeasure X` for separable metrizable X (only metrizability is present, LevyProkhorovMetric.lean:688-699; the tool `SeparableSpace.exists_measurable_partition_diam_le` is present at :540). With it: continuity route via `ProbabilityMeasure.continuous_pi` (FiniteMeasurePi.lean:90), `continuous_integral_boundedContinuousFunction`, `Pi.borelSpace`. Giry route also needs "Giry ⊆ Borel(weak)" (absent as a lemma; provable from `ProbabilityMeasure.le_liminf_measure_open_of_tendsto` + Dynkin, needs `HasOuterApproxClosed` of the base, i.e. again metrizability of lower levels) and a finite product kernel (only binary `measurable_fun_prod`, ProbabilityMeasure.lean:283). Without separability: provable only for r ≤ 2. | medium-hard (separability of P(X) is the one real gap, est. 150-300 lines) |
| L6 log-exp ↔ power form | by induction, given L5: B, C `Tpm = exp ∘ logMean` (`Real.rpow_def_of_pos`, `Real.log_rpow`); A `nestT = ofReal ∘ exp ∘ logMean` (`ENNReal.ofReal_rpow_of_nonneg`, `ofReal_integral_eq_lintegral_ofReal`, `ENNReal.toReal_ofReal`). Without L5 it is false in the junk case (power form gives 0, log form gives exp 0 = 1 at the next level) | A, B, C | present | easy given L5 |
| L7 hierarchy transport | A, B: by induction a `Homeomorph` that is also a `MeasurableEquiv` between `Hierarchy r` and `Lev r` / `Msg r`, pushing ζ forward (`ProbabilityMeasure.map`, `ProbabilityMeasure.continuous_map` ProbabilityMeasure.lean:672, homeomorphisms are Borel measurable); C: additionally Giry = Borel(weak) at every level, then a `MeasurableEquiv` by induction | A, B (medium); C (hard) | A, B: present. C: ABSENT (Giry = Borel; needs second countability of P(X), i.e. the same separability gap as L5, plus Giry ⊆ Borel) | medium (A, B), hard (C) |
| L8 exponent reindex | `Fin r → ℝ` StrictMono in (0,1) ↔ `ℕ → ℝ` with `Adm r` on 1..r; B/C values depend only on m 1..r | B, C | present (`Fin.strictMono_iff_lt_succ`) | easy |
| L9 integration order | B: product over (θs, h) vs iterated (`integral_prod`); C: swap ∫h and ∫θs (`integral_integral_swap`); A: joint `siteLaw` with `infinitePi` labels over ℕ × Fin(p−1), marginal to `Fin k × Fin (p−1)`, Poisson part as series; all need joint measurability from L5 and integrability from L4 | A, B, C | present | medium (A), easy-medium (B, C) |
| L10 inf / limit form | A: coe ℝ → EReal commutes with inf of a nonempty bounded-below family (generic `Monotone.map_csInf_of_continuousAt`), shift N+1; C: nested `⨅` ↔ `sInf` (`ciInf` lemmas), `∃ L` wrapper | A, C (B literal) | present (no EReal-specific lemma found; generic one suffices) | easy |

Shared across readers: L4, L5, L6 (one proof parametrised by the form), L1 core, L3 Poisson/pi pieces. Reader-specific:
A: L2 lintegral, L3 `infinitePi`, L6 ENNReal, L9 joint law, L10 EReal. B: L8, L9 product. C: L1c, L1d, L7 Giry = Borel, L8, L9 swap.

Order of attack: L4 (frozen side, mostly done) → separability of `ProbabilityMeasure X` → L5 → L6 → L7 (A, B) → L1/L3/L8-L10 per reader → C's Giry = Borel last. Cheapest full closure: B (closest form, no Giry, no `infinitePi`), then C's F_N (literal) but C's hierarchy is the most expensive piece of the whole plan.

## Appendix: compiled proof of (R1a) (frozen file imported, local instances of the frozen file activated)

```lean
attribute [local instance] instMeasurableSpaceCarrier_challenge instBorelSpaceCarrier_challenge

theorem logMean_abs_le {ι : Type} [Fintype ι] : ∀ (r : ℕ) (g : (ι → ℝ) → ℝ) (m : Fin r → ℝ)
    (c : ℝ), 0 ≤ c → (∀ x, |g x| ≤ c) → (∀ i, 0 < m i) → ∀ eta, |logMean r g m eta| ≤ c
  | 0, g, m, c, _, hg, _, eta => by simpa [logMean] using hg eta
  | r + 1, g, m, c, hc, hg, hm, eta => by
    have ih := logMean_abs_le r g (fun i => m i.succ) c hc hg (fun i => hm _)
    have hm0 := hm 0
    simp only [logMean]
    have h1 : ∀ i, IsProbabilityMeasure ((eta i).toMeasure) := fun i => (eta i).2
    have : IsProbabilityMeasure (Measure.pi (fun i => (eta i).toMeasure)) :=
      Measure.pi.instIsProbabilityMeasure _
    set μ := Measure.pi (fun i => (eta i).toMeasure) with hμ
    set F := fun x : ι → Hierarchy r => Real.exp (m 0 * logMean r g (fun i => m i.succ) x)
    have hF : ∀ x, Real.exp (-(m 0 * c)) ≤ F x ∧ F x ≤ Real.exp (m 0 * c) := by
      intro x
      have := abs_le.1 (ih x)
      constructor <;> apply Real.exp_le_exp.2 <;> nlinarith [this.1, this.2]
    by_cases hint : Integrable F μ
    · have lo : Real.exp (-(m 0 * c)) ≤ ∫ x, F x ∂μ := by
        have := integral_mono (integrable_const _) hint (fun x => (hF x).1)
        simpa using this
      have hi : ∫ x, F x ∂μ ≤ Real.exp (m 0 * c) := by
        have := integral_mono hint (integrable_const _) (fun x => (hF x).2)
        simpa using this
      have hpos : 0 < ∫ x, F x ∂μ := lt_of_lt_of_le (Real.exp_pos _) lo
      have l1 : -(m 0 * c) ≤ Real.log (∫ x, F x ∂μ) := by
        rw [Real.le_log_iff_exp_le hpos]; exact lo
      have l2 : Real.log (∫ x, F x ∂μ) ≤ m 0 * c := by
        rw [Real.log_le_iff_le_exp hpos]; exact hi
      rw [abs_le]; constructor
      · rw [le_div_iff₀ hm0]; nlinarith
      · rw [div_le_iff₀ hm0]; nlinarith
    · rw [integral_undef hint]; simp [hc]
```
