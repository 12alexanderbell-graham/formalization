import Readings.logconcave
import ComparatorChallenges.LogConcaveQuery

/-!
# Closure of family `logconcave` (O120) against `ComparatorChallenges/LogConcaveQuery.lean`

Frozen statement: `OAI.LogConcaveSampling.exact_source_main` = (upper) `∀ ε > 0, ∃ C, ∀ d ≥ 2,
Q(d) ≤ C d^ε` ∧ (lower) `∃ c > 0, ∃ d₀ ≥ 2, ∀ d ≥ d₀, c log d ≤ Q(d)` ∧ `gammaStar = 0`, with
`Q(d) = queryComplexity d : ℕ∞` the `sInf` of the budgets `q` with `CanSample d q` (`⊤` if none),
compared through `ENat.toENNReal`. All 16 reading theorems (A: 5, B: 6, C: 5) are
closed; no gap, no open bridge.

## Bridges proved here

* Class. `admissible_iff`: frozen `Admissible V` (Hessian as `⟪v, D(∇V)(x) v⟫`) ↔ reader A's
  `InClass d V` (Hessian as `fderiv (fderiv V) x v v`) via `inner_fderiv_gradient`
  (`∇V = toDual.symm ∘ DV`, no differentiability needed). Reader B's `IsClassV` is A's `InClass`
  by definition (`admissible_iff_B`); reader C's `VClass` (`iteratedFDeriv ℝ 2 V x ![v,v]`) via
  `iteratedFDeriv_two_apply` (`admissible_iff_C`).
* Gibbs law. `targetLawA_eq`: reader A's `withDensity (e^{-V}/Z)` (Bochner `Z`) is the frozen
  `gibbs V` for admissible `V` (uses reader A's own proved lemmas `integrable_gibbs`, `Z_pos`);
  reader B's `piV` and reader C's `targetLaw` are `gibbs` by `rfl`. `gibbs_isProb`.
* TV. Frozen `TVAtMost` is reader B's `TVLe` by definition; reader A's `TVWithin` uses
  `P (X ⁻¹' B)`, equal to `(P.map X) B` since the run is measurable; reader C's `tvDist` (a real
  `⨆`) is `≤ ε` iff every term is, for probability measures (`tvDist_le_of`, `le_tvDist`; the
  `⨆` is bounded by 2 so no junk value).
* Algorithms. Frozen `OracleAlgorithm Ω d q` (query `i` sees the whole zero-padded `Fin q`
  transcript, seed `Ω : Type`, `Measurable (A.run V)` demanded in `CanSample`). The frozen
  measurability conjunct is automatic for admissible `V` (`measurable_run`: `V`, `∇V`
  continuous, induction on the history), so it neither strengthens nor weakens the class.
  Each reader's class embeds both ways, with the same seed universe `Type` and the same seed law:
  - reader A (`Fin k`-indexed partial histories, `Fin.snoc`): `toA` pads with zeros, `ofA`
    restricts; run equalities `toA_run`, `ofA_run` (uses `history_zero_above`: unfilled frozen
    entries are `0`);
  - reader B (`ℕ`-indexed histories, seed space and law bundled in `Alg`): `toB`, `ofB`
    (`extB` extends by `(0,0)`); `toB_result`, `ofB_run`;
  - reader C (full `Fin q` response vector plus a causality field, `exec` writes by `if`):
    `toC` masks entries `≥ k` (`maskC`, so causality holds), `ofC` forgets causality;
    `toC_run`, `ofC_run`.
  Hence `achievableA_iff`, `feasibleB_iff`, `achievableC_iff`: each reader's feasibility
  predicate is equivalent to the frozen `CanSample d q`, so each reader's `Q(d)` is the frozen one.
* `qc_attained`: if `queryComplexity d ≠ ⊤` then its `toNat` is the least `q` with
  `CanSample d q`; the frozen upper bound forces `≠ ⊤` for `d ≥ 2` (`qc_ne_top`), so
  `Qn d := (queryComplexity d).toNat` realises every reader's `IsQ`/`IsLeast` for `d ≥ 2`.
  `tendsto_ratio`: `log Qn(d) / log d → 0` (upper bound for the `limsup`, lower bound `Q ≥ 1`
  eventually for the sign), which closes all `limsup` readings (A and C in `EReal` with the
  `⊥` branch eventually unused, B in `ℝ` with its boundedness conjuncts).

## Links (reader theorem → frozen conjuncts used)

Reader A
* `readingUpperBound` → closed (`closure_A_readingUpperBound`): upper conjunct + `achievableA_iff`.
* `readingLowerBound` → closed: lower conjunct + `achievableA_iff`.
* `readingLowerBoundAllAlgorithms` → closed: from the previous closure (same content unfolded).
* `readingGammaInf` (`IsGLB {γ | GoodExponent γ} 0`) → closed: upper conjunct (every `γ > 0` is
  a good exponent with `e ≡ 0`).
* `readingGammaLimsup` → closed: upper + lower conjuncts (`tendsto_ratio`), `isQA`.

Reader B
* `readingPartitionFinitePos` → closed (`0 < Z < ⊤`; no frozen statement needed: proved from
  `partition_pos`, `partition_ne_top`, i.e. reader A's integrability lemma).
* `readingUpper`, `readingLower`, `readingLowerArbitrary` → closed via `feasibleB_iff`.
* `readingGammaInf` → closed (`0` itself is in the set: upper conjunct).
* `readingGammaLimsup` → closed (`tendsto_ratio`).

Reader C
* `reading_upper_bound`, `reading_lower_bound` (for any `Qf` with `IsQ Qf`; `Qf d = Qn d` for
  `d ≥ 2` by `Qf_eq`) → closed.
* `reading_lower_bound_arbitrary` → closed via `achievableC_iff`.
* `reading_gamma_inf_zero` → closed (upper conjunct).
* `reading_gamma_limsup_zero` → closed (`tendsto_ratio`).

## Finding

The third frozen conjunct `gammaStar = 0` is implied by the first one alone
(`exponentBound_zero`, `gammaStar_eq_zero_of_upper` use only `exact_source_main.1`): the
exponent `0` satisfies `ExponentBound`. On its own it would be weak (`sInf ∅ = 0` in `ℝ`), but
inside the conjunction it adds nothing. No reading needed it. The frozen statement matches the
three readings exactly (same class, same law, same algorithm model up to the bridges above, same
`1/10`, same quantifier order); readers' extra conjuncts (existence of `Q(d)` for `d ≥ 2`, `Q ≥ 1`
eventually, boundedness) follow from the frozen upper and lower bounds.
-/

namespace LogConcaveClosure

open MeasureTheory Filter Topology
open OAI.LogConcaveSampling

noncomputable section

/-! ## 1. The class of potentials -/

lemma inner_fderiv_gradient {d : ℕ} (V : Point d → ℝ) (x v : Point d) :
    inner ℝ v (fderiv ℝ (gradient V) x v) = fderiv ℝ (fderiv ℝ V) x v v := by
  have hg : gradient V = (InnerProductSpace.toDual ℝ (Point d)).symm ∘ fderiv ℝ V := rfl
  rw [hg, LinearIsometryEquiv.comp_fderiv, real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- The frozen class `Admissible` is reader A's `InClass` (and reader B's `IsClassV`, which is
the same definition). -/
lemma admissible_iff {d : ℕ} (V : Point d → ℝ) : Admissible V ↔ ReaderA.InClass d V := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun x v => ?_⟩
    have := h4 x v
    rw [inner_fderiv_gradient] at this
    exact this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun x v => ?_⟩
    rw [inner_fderiv_gradient]
    exact h4 x v

lemma admissible_iff_B {d : ℕ} (V : Point d → ℝ) : Admissible V ↔ ReaderB.IsClassV d V :=
  admissible_iff V

/-- Reader C's class (second derivative as `iteratedFDeriv ℝ 2`) is the frozen class. -/
lemma admissible_iff_C {d : ℕ} (V : Point d → ℝ) : Admissible V ↔ V ∈ ReaderC.VClass d := by
  have key : ∀ x v : Point d, iteratedFDeriv ℝ 2 V x ![v, v] = fderiv ℝ (fderiv ℝ V) x v v := by
    intro x v; rw [iteratedFDeriv_two_apply]; simp
  rw [admissible_iff]
  simp only [ReaderC.VClass, Set.mem_setOf_eq, ReaderA.InClass, ReaderA.hess, key]

/-! ## 2. The Gibbs law -/

lemma partition_eq {d : ℕ} {V : Point d → ℝ} (hV : Admissible V) :
    partition V = ENNReal.ofReal (ReaderA.Z V) := by
  unfold partition gibbsDensity ReaderA.Z
  rw [ofReal_integral_eq_lintegral_ofReal (ReaderA.integrable_gibbs ((admissible_iff V).1 hV))
    (Eventually.of_forall fun x => (Real.exp_pos _).le)]

lemma partition_pos {d : ℕ} {V : Point d → ℝ} (hV : Admissible V) : 0 < partition V := by
  rw [partition_eq hV]; exact ENNReal.ofReal_pos.2 (ReaderA.Z_pos ((admissible_iff V).1 hV))

lemma partition_ne_top {d : ℕ} {V : Point d → ℝ} (hV : Admissible V) : partition V ≠ ⊤ := by
  rw [partition_eq hV]; exact ENNReal.ofReal_ne_top

lemma gibbs_isProb {d : ℕ} {V : Point d → ℝ} (hV : Admissible V) :
    IsProbabilityMeasure (gibbs V) := by
  constructor
  rw [gibbs, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (partition_pos hV).ne' (partition_ne_top hV)

/-- Reader A's target law (density `e^{-V}/Z_V` with a Bochner `Z_V`) is the frozen `gibbs V`. -/
lemma targetLawA_eq {d : ℕ} {V : Point d → ℝ} (hV : Admissible V) :
    ReaderA.targetLaw V = gibbs V := by
  have hZ := ReaderA.Z_pos ((admissible_iff V).1 hV)
  have hfun : (fun x : Point d => ENNReal.ofReal (Real.exp (-V x) / ReaderA.Z V)) =
      (partition V)⁻¹ • gibbsDensity V := by
    funext x
    rw [partition_eq hV, Pi.smul_apply, smul_eq_mul, gibbsDensity, ENNReal.ofReal_div_of_pos hZ,
      div_eq_mul_inv, mul_comm]
  rw [ReaderA.targetLaw, hfun, withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (partition_pos hV).ne')]
  rfl

/-- Reader B's `piV` and reader C's `targetLaw` are the frozen `gibbs` by definition. -/
lemma piV_eq {d : ℕ} (V : Point d → ℝ) : ReaderB.piV d V = gibbs V := rfl

lemma targetLawC_eq {d : ℕ} (V : Point d → ℝ) : ReaderC.targetLaw V = gibbs V := rfl

/-! ## 3. Total variation -/

lemma tvDist_le_of {d : ℕ} {μ ν : Measure (Point d)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : TVAtMost μ ν ε) : ReaderC.tvDist μ ν ≤ ε := by
  unfold ReaderC.tvDist
  exact Real.iSup_le (fun B => Real.iSup_le (fun hB => h B hB) hε) hε

lemma le_tvDist {d : ℕ} {μ ν : Measure (Point d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (B : Set (Point d)) (hB : MeasurableSet B) :
    |(μ B).toReal - (ν B).toReal| ≤ ReaderC.tvDist μ ν := by
  unfold ReaderC.tvDist
  have hbdd : BddAbove (Set.range fun B : Set (Point d) =>
      ⨆ (_ : MeasurableSet B), |(μ B).toReal - (ν B).toReal|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨B', rfl⟩
    refine Real.iSup_le (fun _ => ?_) (by norm_num)
    have h1 : (μ B').toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have h2 : (ν B').toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have h3 : 0 ≤ (μ B').toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (ν B').toReal := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  calc |(μ B).toReal - (ν B).toReal|
      = ⨆ (_ : MeasurableSet B), |(μ B).toReal - (ν B).toReal| := by rw [ciSup_pos hB]
    _ ≤ _ := le_ciSup hbdd B

lemma tvAtMost_of_tvDist {d : ℕ} {μ ν : Measure (Point d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (h : ReaderC.tvDist μ ν ≤ ε) : TVAtMost μ ν ε :=
  fun B hB => (le_tvDist B hB).trans h

/-! ## 4. Frozen algorithms: histories and measurability -/

section Frozen

variable {Ω : Type} [MeasurableSpace Ω] {d q : ℕ}

lemma history_zero (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) :
    A.history V ω 0 = 0 := rfl

lemma history_succ_of_lt (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) (n : ℕ)
    (hn : n < q) :
    A.history V ω (n + 1) = Function.update (A.history V ω n) ⟨n, hn⟩
      (firstOrderReply V (A.query ⟨n, hn⟩ (ω, A.history V ω n))) := by
  simp only [OracleAlgorithm.history]; rw [dif_pos hn]

lemma history_succ_of_ge (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) (n : ℕ)
    (hn : ¬ n < q) : A.history V ω (n + 1) = A.history V ω n := by
  simp only [OracleAlgorithm.history]; rw [dif_neg hn]

/-- Entries of the frozen transcript not yet filled are `0`. -/
lemma history_zero_above (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) :
    ∀ (n : ℕ) (j : Fin q), n ≤ j.val → A.history V ω n j = 0
  | 0, j, _ => rfl
  | n + 1, j, hj => by
    have hn : n < q := by have := j.isLt; omega
    rw [history_succ_of_lt A V ω n hn, Function.update_of_ne]
    · exact history_zero_above A V ω n j (by omega)
    · intro h; have := congrArg Fin.val h; simp at this; omega

lemma measurable_history (A : OracleAlgorithm Ω d q) {V : Point d → ℝ}
    (hV : Measurable (firstOrderReply V)) : ∀ n, Measurable (fun ω => A.history V ω n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_history A hV n
    by_cases hn : n < q
    · have hq : Measurable (fun ω => firstOrderReply V (A.query ⟨n, hn⟩ (ω, A.history V ω n))) :=
        hV.comp ((A.query_measurable _).comp (measurable_id.prodMk ih))
      simp_rw [history_succ_of_lt A V _ n hn]
      refine measurable_pi_iff.mpr (fun j => ?_)
      by_cases hj : j = ⟨n, hn⟩
      · subst hj; simpa using hq
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp ih
    · simp_rw [history_succ_of_ge A V _ n hn]; exact ih

lemma measurable_reply {V : Point d → ℝ} (hV : Admissible V) :
    Measurable (firstOrderReply V) := by
  have h1 : Continuous V := hV.smooth.continuous
  have h2 : Continuous (gradient V) := by
    have : Continuous (fderiv ℝ V) := hV.smooth.continuous_fderiv (by norm_num)
    exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp this
  exact (h1.prodMk h2).measurable

/-- For an admissible potential, the frozen `Measurable (A.run V)` is automatic. -/
lemma measurable_run (A : OracleAlgorithm Ω d q) {V : Point d → ℝ} (hV : Admissible V) :
    Measurable (A.run V) :=
  A.output_measurable.comp (measurable_id.prodMk (measurable_history A (measurable_reply hV) q))

end Frozen

/-! ## 5. Consequences of the frozen theorem -/

lemma qc_le_of_canSample {d q : ℕ} (h : CanSample d q) : queryComplexity d ≤ q :=
  sInf_le ⟨q, h, rfl⟩

lemma qc_attained {d : ℕ} (h : queryComplexity d ≠ ⊤) :
    IsLeast {q | CanSample d q} (queryComplexity d).toNat := by
  classical
  have hne : ∃ q, CanSample d q := by
    by_contra hc
    push_neg at hc
    apply h
    unfold queryComplexity
    rw [sInf_eq_top]
    rintro _ ⟨q, hq, rfl⟩
    exact absurd hq (hc q)
  have hqc : queryComplexity d = (Nat.find hne : ℕ∞) := by
    apply le_antisymm (qc_le_of_canSample (Nat.find_spec hne))
    apply le_sInf
    rintro _ ⟨q, hq, rfl⟩
    show ((Nat.find hne : ℕ) : ℕ∞) ≤ (q : ℕ∞)
    exact_mod_cast Nat.find_min' hne hq
  rw [hqc, ENat.toNat_coe]
  exact ⟨Nat.find_spec hne, fun q hq => Nat.find_min' hne hq⟩

/-- `Q(d)` as a natural number (the frozen `queryComplexity`, finite for `d ≥ 2`). -/
def Qn (d : ℕ) : ℕ := (queryComplexity d).toNat

lemma upper (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 2 ≤ d →
    queryComplexity d ≠ ⊤ ∧ (Qn d : ℝ) ≤ C * (d : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := exact_source_main.1 ε hε
  refine ⟨max C 0, le_max_right _ _, fun d hd => ?_⟩
  have h := hC d hd
  have hne : queryComplexity d ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  refine ⟨hne, ?_⟩
  rw [← ENat.coe_toNat hne, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h
  have hd' : (0 : ℝ) ≤ (d : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h with h' | h'
  · exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd')
  · exact h'.trans (mul_nonneg (le_max_right _ _) hd')

lemma qc_ne_top {d : ℕ} (hd : 2 ≤ d) : queryComplexity d ≠ ⊤ :=
  ((upper 1 one_pos).choose_spec.2 d hd).1

lemma isLeast_Qn {d : ℕ} (hd : 2 ≤ d) : IsLeast {q | CanSample d q} (Qn d) :=
  qc_attained (qc_ne_top hd)

lemma lower : ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ,
    CanSample d q → c * Real.log d ≤ q := by
  obtain ⟨c, hc, d₀, hd₀, h⟩ := exact_source_main.2.1
  refine ⟨c, hc, d₀, hd₀, fun d hd q hq => ?_⟩
  have h1 := (h d hd).trans (ENat.toENNReal_le.2 (qc_le_of_canSample hq))
  rw [ENat.toENNReal_coe, ENNReal.ofReal_le_iff_le_toReal (ENNReal.natCast_ne_top q)] at h1
  simpa using h1

lemma eventually_le_rpow (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ d : ℕ in atTop, (Qn d : ℝ) ≤ (d : ℝ) ^ γ := by
  obtain ⟨C, -, hC⟩ := upper (γ / 2) (by positivity)
  have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (γ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C, eventually_ge_atTop 2] with d hd hd2
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  calc (Qn d : ℝ) ≤ C * (d : ℝ) ^ (γ / 2) := (hC d hd2).2
    _ ≤ (d : ℝ) ^ (γ / 2) * (d : ℝ) ^ (γ / 2) :=
        mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hdpos.le _)
    _ = (d : ℝ) ^ γ := by rw [← Real.rpow_add hdpos]; congr 1; ring

lemma eventually_one_le : ∀ᶠ d : ℕ in atTop, 1 ≤ Qn d := by
  obtain ⟨c, hc, d₀, hd₀, h⟩ := lower
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hd2 : 2 ≤ d := hd₀.trans hd
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have := h d hd _ (isLeast_Qn hd2).1
  have : (0 : ℝ) < Qn d := lt_of_lt_of_le (mul_pos hc hlog) this
  exact_mod_cast this

lemma tendsto_ratio :
    Tendsto (fun d : ℕ => Real.log (Qn d) / Real.log d) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_one_le, eventually_ge_atTop 2] with d h1 h2
    have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have : 0 ≤ Real.log (Qn d) := Real.log_nonneg (by exact_mod_cast h1)
    exact lt_of_lt_of_le ha (div_nonneg this hlog.le)
  · intro a ha
    filter_upwards [eventually_one_le, eventually_ge_atTop 2, eventually_le_rpow (a / 2) (by positivity)]
      with d h1 h2 h3
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hQ : (0 : ℝ) < Qn d := by exact_mod_cast (by omega : 0 < Qn d)
    have : Real.log (Qn d) ≤ a / 2 * Real.log d := by
      rw [← Real.log_rpow hdpos]; exact Real.log_le_log hQ h3
    rw [div_lt_iff₀ hlog]
    nlinarith

/-- Finding: the frozen third conjunct `gammaStar = 0` follows from the first conjunct alone
(the exponent `0` itself satisfies `ExponentBound`). -/
theorem exponentBound_zero : ExponentBound 0 := by
  refine ⟨le_rfl, fun ε hε => ?_⟩
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1
    ((eventually_le_rpow ε hε).and (eventually_ge_atTop 2))
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := hd₀ d hd
  rw [← ENat.coe_toNat (qc_ne_top h2), ENat.toENNReal_coe, zero_add, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h1

theorem gammaStar_eq_zero_of_upper : gammaStar = 0 :=
  IsLeast.csInf_eq ⟨exponentBound_zero, fun _ hγ => hγ.1⟩

/-! ## 6. Reader A's algorithms vs the frozen ones -/

section BridgeA

variable {Ω : Type} [MeasurableSpace Ω] {d q : ℕ}

/-- Pad a partial response list with zeros to a frozen transcript. -/
def padA {k : ℕ} (h : Fin k → ReaderA.Resp d) : Transcript d q :=
  fun j => if hj : j.val < k then h ⟨j.val, hj⟩ else 0

lemma measurable_padA {k : ℕ} : Measurable (padA (d := d) (q := q) (k := k)) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  by_cases hj : j.val < k
  · simp only [padA, hj, dite_true]; exact measurable_pi_apply _
  · simp only [padA, hj, dite_false]; exact measurable_const

lemma padA_self (h : Fin q → ReaderA.Resp d) : padA (q := q) h = h := by
  funext j; simp [padA]

/-- A frozen algorithm as a reader-A algorithm (query `k` sees the zero-padded transcript). -/
def toA (A : OracleAlgorithm Ω d q) : ReaderA.Algorithm d q Ω where
  query k ω h := if hk : k < q then A.query ⟨k, hk⟩ (ω, padA h) else 0
  query_meas k := by
    by_cases hk : k < q
    · simp only [hk, dite_true]
      exact (A.query_measurable _).comp (measurable_fst.prodMk (measurable_padA.comp measurable_snd))
    · simp only [hk, dite_false]; exact measurable_const
  output ω h := A.output (ω, h)
  output_meas := A.output_measurable

lemma toA_history (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) :
    ∀ n, n ≤ q → padA ((toA A).history V ω n) = A.history V ω n
  | 0, _ => by funext j; simp [padA, history_zero]
  | n + 1, hn => by
    have hnq : n < q := by omega
    have ih := toA_history A V ω n (by omega)
    have hq : (toA A).query n ω ((toA A).history V ω n) = A.query ⟨n, hnq⟩ (ω, A.history V ω n) := by
      show (if hk : n < q then A.query ⟨n, hk⟩ (ω, padA ((toA A).history V ω n)) else 0) = _
      rw [dif_pos hnq, ih]
    rw [history_succ_of_lt A V ω n hnq]
    funext j
    simp only [ReaderA.Algorithm.history, padA]
    rcases lt_trichotomy j.val n with hj | hj | hj
    · have h1 : j.val < n + 1 := by omega
      rw [dif_pos h1, Function.update_of_ne (by intro h; rw [h] at hj; simp at hj)]
      have := congrFun ih j
      simp only [padA, dif_pos hj] at this
      rw [← this]
      simp [Fin.snoc, hj]
    · have h1 : j.val < n + 1 := by omega
      rw [dif_pos h1]
      have hj' : j = ⟨n, hnq⟩ := Fin.ext hj
      subst hj'
      rw [Function.update_self]
      simp [Fin.snoc, ReaderA.oracle, firstOrderReply, hq]
    · rw [dif_neg (by omega), Function.update_of_ne (by intro h; rw [h] at hj; simp at hj)]
      exact (history_zero_above A V ω n j hj.le).symm

lemma toA_run (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) : (toA A).run V = A.run V := by
  funext ω
  have := toA_history A V ω q le_rfl
  rw [padA_self] at this
  show A.output (ω, (toA A).history V ω q) = A.output (ω, A.history V ω q)
  rw [this]

/-- A reader-A algorithm as a frozen algorithm (query `i` reads the first `i` entries). -/
def ofA (A : ReaderA.Algorithm d q Ω) : OracleAlgorithm Ω d q where
  query i p := A.query i.val p.1 (fun j : Fin i.val => p.2 ⟨j.val, lt_trans j.isLt i.isLt⟩)
  query_measurable i := (A.query_meas i.val).comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr (fun (j : Fin i.val) =>
      (measurable_pi_apply (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin q)).comp measurable_snd)))
  output p := A.output p.1 p.2
  output_measurable := A.output_meas

lemma ofA_history (A : ReaderA.Algorithm d q Ω) (V : Point d → ℝ) (ω : Ω) :
    ∀ n (hn : n ≤ q) (j : Fin n),
      (ofA A).history V ω n ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ = A.history V ω n j
  | 0, _, j => j.elim0
  | n + 1, hn, j => by
    have hnq : n < q := by omega
    have ih := ofA_history A V ω n (by omega)
    have hq : (ofA A).query ⟨n, hnq⟩ (ω, (ofA A).history V ω n) =
        A.query n ω (A.history V ω n) := by
      simp only [ofA]; congr 1; funext j; exact ih j
    rw [history_succ_of_lt (ofA A) V ω n hnq]
    by_cases hj : j.val < n
    · rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      rw [ih ⟨j.val, hj⟩]
      simp only [ReaderA.Algorithm.history]
      simp [Fin.snoc, hj, Fin.castLT]
    · have hj' : j.val = n := by omega
      have he : (⟨j.val, lt_of_lt_of_le j.isLt hn⟩ : Fin q) = ⟨n, hnq⟩ := Fin.ext hj'
      rw [he, Function.update_self, hq]
      simp only [ReaderA.Algorithm.history]
      simp [Fin.snoc, hj, firstOrderReply, ReaderA.oracle]

lemma ofA_run (A : ReaderA.Algorithm d q Ω) (V : Point d → ℝ) : (ofA A).run V = A.run V := by
  funext ω
  have : (ofA A).history V ω q = A.history V ω q := by
    funext j; exact ofA_history A V ω q le_rfl j
  show A.output ω ((ofA A).history V ω q) = A.output ω (A.history V ω q)
  rw [this]

end BridgeA

/-- Reader A's feasibility is the frozen `CanSample`. -/
theorem achievableA_iff (d q : ℕ) : ReaderA.Achievable d q ↔ CanSample d q := by
  constructor
  · rintro ⟨Ω, mΩ, P, hP, A, h⟩
    refine ⟨Ω, mΩ, P, hP, ofA A, fun V hV => ⟨measurable_run _ hV, fun B hB => ?_⟩⟩
    have := h V ((admissible_iff V).1 hV) B hB
    simp only [Measure.real]
    rw [Measure.map_apply (measurable_run _ hV) hB, ofA_run, ← targetLawA_eq hV]
    exact this
  · rintro ⟨Ω, mΩ, μ, hμ, A, h⟩
    refine ⟨Ω, mΩ, μ, hμ, toA A, fun V hV => fun B hB => ?_⟩
    have hV' := (admissible_iff V).2 hV
    have := (h V hV').2 B hB
    simp only [Measure.real] at this
    rw [Measure.map_apply (h V hV').1 hB, ← targetLawA_eq hV'] at this
    rw [toA_run]; exact this

/-! ## 7. Reader B's algorithms vs the frozen ones -/

section BridgeB

variable {d q : ℕ}

/-- Extend a frozen transcript by `(0, 0)` to reader B's `ℕ`-indexed history. -/
def extB (t : Transcript d q) : ℕ → ℝ × ReaderB.E d :=
  fun n => if hn : n < q then t ⟨n, hn⟩ else (0, 0)

lemma measurable_extB : Measurable (extB (d := d) (q := q)) := by
  refine measurable_pi_iff.mpr (fun n => ?_)
  by_cases hn : n < q
  · simp only [extB, hn, dite_true]; exact measurable_pi_apply _
  · simp only [extB, hn, dite_false]; exact measurable_const

def ofB (B : ReaderB.Alg d) (q : ℕ) : OracleAlgorithm B.Ω d q where
  query i p := B.query i.val p.1 (extB p.2)
  query_measurable i :=
    (B.query_meas i.val).comp (measurable_fst.prodMk (measurable_extB.comp measurable_snd))
  output p := B.output p.1 (extB p.2)
  output_measurable :=
    B.output_meas.comp (measurable_fst.prodMk (measurable_extB.comp measurable_snd))

lemma ofB_history (B : ReaderB.Alg d) (V : Point d → ℝ) (ω : B.Ω) :
    ∀ n, n ≤ q → extB ((ofB B q).history V ω n) = B.history V ω n
  | 0, _ => by
    funext j; simp only [extB, history_zero, ReaderB.Alg.history]; split_ifs <;> rfl
  | n + 1, hn => by
    have hnq : n < q := by omega
    have ih := ofB_history B V ω n (by omega)
    have hq : (ofB B q).query ⟨n, hnq⟩ (ω, (ofB B q).history V ω n) =
        B.query n ω (B.history V ω n) := by
      show B.query n ω (extB ((ofB B q).history V ω n)) = _
      rw [ih]
    rw [history_succ_of_lt (ofB B q) V ω n hnq]
    funext j
    simp only [ReaderB.Alg.history]
    by_cases hjn : j = n
    · subst hjn
      simp only [extB, dif_pos hnq, Function.update_self, hq]
      rfl
    · rw [Function.update_of_ne hjn]
      have := congrFun ih j
      rw [← this]
      simp only [extB]
      split_ifs with hj
      · rw [Function.update_of_ne (by intro h; apply hjn; have := congrArg Fin.val h; simpa using this)]
      · rfl

lemma ofB_run (B : ReaderB.Alg d) (V : Point d → ℝ) : (ofB B q).run V = B.result q V := by
  funext ω
  show B.output ω (extB ((ofB B q).history V ω q)) = B.output ω (B.history V ω q)
  rw [ofB_history B V ω q le_rfl]

/-- A frozen algorithm with its seed law as a reader-B algorithm. -/
def toB (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleAlgorithm Ω d q) : ReaderB.Alg d where
  Ω := Ω
  P := μ
  query n ω h := if hn : n < q then A.query ⟨n, hn⟩ (ω, fun j => h j.val) else 0
  output ω h := A.output (ω, fun j => h j.val)
  query_meas n := by
    by_cases hn : n < q
    · simp only [hn, dite_true]
      exact (A.query_measurable _).comp (measurable_fst.prodMk (measurable_pi_iff.mpr
        (fun (j : Fin q) => (measurable_pi_apply j.val).comp measurable_snd)))
    · simp only [hn, dite_false]; exact measurable_const
  output_meas := A.output_measurable.comp (measurable_fst.prodMk (measurable_pi_iff.mpr
        (fun (j : Fin q) => (measurable_pi_apply j.val).comp measurable_snd)))

lemma toB_history (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) :
    ∀ n, n ≤ q → (fun j : Fin q => (toB Ω μ A).history V ω n j.val) = A.history V ω n
  | 0, _ => by funext j; rfl
  | n + 1, hn => by
    have hnq : n < q := by omega
    have ih := toB_history Ω μ A V ω n (by omega)
    have hq : (toB Ω μ A).query n ω ((toB Ω μ A).history V ω n) =
        A.query ⟨n, hnq⟩ (ω, A.history V ω n) := by
      show (if hk : n < q then A.query ⟨n, hk⟩ (ω, fun j => (toB Ω μ A).history V ω n j.val)
        else 0) = _
      rw [dif_pos hnq, ih]
    rw [history_succ_of_lt A V ω n hnq]
    funext j
    simp only [ReaderB.Alg.history]
    by_cases hj : j.val = n
    · have hj' : j = ⟨n, hnq⟩ := Fin.ext hj
      subst hj'
      simp only [Function.update_self, hq]
      rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (by rw [h]))]
      exact congrFun ih j

lemma toB_result (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) : (toB Ω μ A).result q V = A.run V := by
  funext ω
  have := toB_history Ω μ A V ω q le_rfl
  show A.output (ω, fun j => (toB Ω μ A).history V ω q j.val) = A.output (ω, A.history V ω q)
  rw [this]

end BridgeB

/-- Reader B's feasibility is the frozen `CanSample`. -/
theorem feasibleB_iff (d q : ℕ) : ReaderB.Feasible d q ↔ CanSample d q := by
  constructor
  · rintro ⟨B, h⟩
    refine ⟨B.Ω, B.mΩ, B.P, B.hP, ofB B q, fun V hV => ⟨measurable_run _ hV, ?_⟩⟩
    rw [ofB_run]
    exact h V ((admissible_iff_B V).1 hV)
  · rintro ⟨Ω, mΩ, μ, hμ, A, h⟩
    refine ⟨toB Ω μ A, fun V hV => ?_⟩
    have hV' := (admissible_iff_B V).2 hV
    show TVAtMost (μ.map ((toB Ω μ A).result q V)) (gibbs V) (1 / 10)
    rw [toB_result]
    exact (h V hV').2

/-! ## 8. Reader C's algorithms vs the frozen ones -/

section BridgeC

variable {S : Type} [MeasurableSpace S] {d q : ℕ}

/-- Mask the entries `≥ k` of a response vector (makes any frozen query causal). -/
def maskC (k : ℕ) (r : Fin q → ℝ × ReaderC.E d) : Transcript d q :=
  fun j => if j.val < k then r j else 0

lemma measurable_maskC (k : ℕ) : Measurable (maskC (d := d) (q := q) k) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  by_cases hj : j.val < k
  · simp only [maskC, hj, ↓reduceIte]; exact measurable_pi_apply _
  · simp only [maskC, hj, ↓reduceIte]; exact measurable_const

def toC (A : OracleAlgorithm S d q) : ReaderC.Alg d q S where
  query k s r := if hk : k < q then A.query ⟨k, hk⟩ (s, maskC k r) else 0
  output s r := A.output (s, r)
  query_causal k s r r' h := by
    by_cases hk : k < q
    · simp only [hk, dite_true]
      congr 2
      funext j
      simp only [maskC]
      split_ifs with hj
      · exact h j hj
      · rfl
    · simp only [hk, dite_false]
  query_measurable k := by
    by_cases hk : k < q
    · simp only [hk, dite_true]
      exact (A.query_measurable _).comp
        (measurable_fst.prodMk ((measurable_maskC k).comp measurable_snd))
    · simp only [hk, dite_false]; exact measurable_const
  output_measurable := A.output_measurable

lemma toC_exec (A : OracleAlgorithm S d q) (V : Point d → ℝ) (s : S) :
    ∀ n, n ≤ q → ReaderC.exec (toC A) V s n = A.history V s n
  | 0, _ => rfl
  | n + 1, hn => by
    have hnq : n < q := by omega
    have ih := toC_exec A V s n (by omega)
    have hmask : maskC n (A.history V s n) = A.history V s n := by
      funext j
      simp only [maskC]
      split_ifs with hj
      · rfl
      · exact (history_zero_above A V s n j (by omega)).symm
    have hq : (toC A).query n s (ReaderC.exec (toC A) V s n) =
        A.query ⟨n, hnq⟩ (s, A.history V s n) := by
      show (if hk : n < q then A.query ⟨n, hk⟩ (s, maskC n (ReaderC.exec (toC A) V s n))
        else 0) = _
      rw [dif_pos hnq, ih, hmask]
    rw [history_succ_of_lt A V s n hnq]
    funext j
    simp only [ReaderC.exec]
    by_cases hj : j.val = n
    · have hj' : j = ⟨n, hnq⟩ := Fin.ext hj
      subst hj'
      rw [if_pos rfl, Function.update_self, hq]
      rfl
    · rw [if_neg hj, Function.update_of_ne (fun h => hj (by rw [h])), ih]

lemma toC_run (A : OracleAlgorithm S d q) (V : Point d → ℝ) :
    (fun s => (toC A).output s (ReaderC.exec (toC A) V s q)) = A.run V := by
  funext s
  show A.output (s, ReaderC.exec (toC A) V s q) = A.output (s, A.history V s q)
  rw [toC_exec A V s q le_rfl]

def ofC (A : ReaderC.Alg d q S) : OracleAlgorithm S d q where
  query i p := A.query i.val p.1 p.2
  query_measurable i := A.query_measurable i.val
  output p := A.output p.1 p.2
  output_measurable := A.output_measurable

lemma ofC_history (A : ReaderC.Alg d q S) (V : Point d → ℝ) (s : S) :
    ∀ n, n ≤ q → (ofC A).history V s n = ReaderC.exec A V s n
  | 0, _ => rfl
  | n + 1, hn => by
    have hnq : n < q := by omega
    have ih := ofC_history A V s n (by omega)
    rw [history_succ_of_lt (ofC A) V s n hnq]
    funext j
    simp only [ReaderC.exec]
    by_cases hj : j.val = n
    · have hj' : j = ⟨n, hnq⟩ := Fin.ext hj
      subst hj'
      rw [Function.update_self, if_pos rfl, ← ih]
      rfl
    · rw [if_neg hj, Function.update_of_ne (fun h => hj (by rw [h])), ih]

lemma ofC_run (A : ReaderC.Alg d q S) (V : Point d → ℝ) :
    (ofC A).run V = fun s => A.output s (ReaderC.exec A V s q) := by
  funext s
  show A.output s ((ofC A).history V s q) = _
  rw [ofC_history A V s q le_rfl]

end BridgeC

/-- Reader C's feasibility is the frozen `CanSample`. -/
theorem achievableC_iff (d q : ℕ) : ReaderC.Achievable d q ↔ CanSample d q := by
  constructor
  · rintro ⟨S, mS, μ, hμ, A, h⟩
    refine ⟨S, mS, μ, hμ, ofC A, fun V hV => ⟨measurable_run _ hV, ?_⟩⟩
    obtain ⟨hm, htv⟩ := h V ((admissible_iff_C V).1 hV)
    have := gibbs_isProb hV
    have : IsProbabilityMeasure (μ.map (fun s => A.output s (ReaderC.exec A V s q))) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [ofC_run]
    exact tvAtMost_of_tvDist htv
  · rintro ⟨S, mS, μ, hμ, A, h⟩
    refine ⟨S, mS, μ, hμ, toC A, fun V hV => ?_⟩
    have hV' := (admissible_iff_C V).2 hV
    refine ⟨?_, ?_⟩
    · rw [toC_run]; exact (h V hV').1
    · unfold ReaderC.outputLaw
      rw [toC_run]
      exact tvDist_le_of (by norm_num) (h V hV').2

/-! ## 9. Reader A -/

lemma isQA {d : ℕ} (hd : 2 ≤ d) : ReaderA.IsQ d (Qn d) := by
  have h := isLeast_Qn hd
  exact ⟨(achievableA_iff d _).2 h.1, fun q hq => h.2 ((achievableA_iff d q).1 hq)⟩

theorem closure_A_readingUpperBound : type_of% @ReaderA.readingUpperBound := by
  intro ε hε
  obtain ⟨C, -, hC⟩ := upper ε hε
  exact ⟨C, fun d hd => ⟨Qn d, (achievableA_iff d _).2 (isLeast_Qn hd).1, (hC d hd).2⟩⟩

theorem closure_A_readingLowerBound : type_of% @ReaderA.readingLowerBound := by
  obtain ⟨c, hc, d₀, -, h⟩ := lower
  exact ⟨c, hc, d₀, fun d hd _ q hq => h d hd q ((achievableA_iff d q).1 hq)⟩

theorem closure_A_readingLowerBoundAllAlgorithms :
    type_of% @ReaderA.readingLowerBoundAllAlgorithms := by
  obtain ⟨c, hc, d₀, h⟩ := closure_A_readingLowerBound
  exact ⟨c, hc, d₀, fun d hd hd2 q Ω mΩ P hP A hA => h d hd hd2 q ⟨Ω, mΩ, P, hP, A, hA⟩⟩

theorem closure_A_readingGammaInf : type_of% @ReaderA.readingGammaInf := by
  refine ⟨fun γ hγ => hγ.1, fun b hb => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hmem : ReaderA.GoodExponent (b / 2) := by
    refine ⟨by linarith, fun _ => 0, tendsto_const_nhds, ?_⟩
    filter_upwards [eventually_le_rpow (b / 2) (by linarith), eventually_ge_atTop 2] with d h1 h2
    exact ⟨Qn d, (achievableA_iff d _).2 (isLeast_Qn h2).1, by simpa using h1⟩
  have := hb hmem
  linarith

theorem closure_A_readingGammaLimsup : type_of% @ReaderA.readingGammaLimsup := by
  refine ⟨Qn, fun d hd => isQA hd, ?_⟩
  apply Tendsto.limsup_eq
  have h1 : Tendsto (fun d : ℕ => ((Real.log (Qn d) / Real.log d : ℝ) : EReal)) atTop
      (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.2 tendsto_ratio
  rw [EReal.coe_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_one_le] with d hd
  rw [if_neg (by omega)]

/-! ## 10. Reader B -/

theorem closure_B_readingPartitionFinitePos : type_of% @ReaderB.readingPartitionFinitePos := by
  intro d V hV
  have hV' : Admissible V := (admissible_iff_B V).2 hV
  exact ⟨partition_pos hV', lt_top_iff_ne_top.2 (partition_ne_top hV')⟩

lemma isQB {d : ℕ} (hd : 2 ≤ d) : ReaderB.IsQ d (Qn d) := by
  have h := isLeast_Qn hd
  exact ⟨(feasibleB_iff d _).2 h.1, fun q hq => h.2 ((feasibleB_iff d q).1 hq)⟩

theorem closure_B_readingUpper : type_of% @ReaderB.readingUpper := by
  intro ε hε
  obtain ⟨C, -, hC⟩ := upper ε hε
  exact ⟨C, fun d hd => ⟨Qn d, (feasibleB_iff d _).2 (isLeast_Qn hd).1, (hC d hd).2⟩⟩

theorem closure_B_readingLower : type_of% @ReaderB.readingLower := by
  obtain ⟨c, hc, d₀, -, h⟩ := lower
  exact ⟨c, hc, d₀, fun d hd q hq => h d hd q ((feasibleB_iff d q).1 hq)⟩

theorem closure_B_readingLowerArbitrary : type_of% @ReaderB.readingLowerArbitrary := by
  obtain ⟨c, hc, d₀, h⟩ := closure_B_readingLower
  exact ⟨c, hc, d₀, fun d hd q A hA => h d hd q ⟨A, hA⟩⟩

theorem closure_B_readingGammaInf : type_of% @ReaderB.readingGammaInf := by
  refine ⟨Qn, fun d hd => isQB hd, IsLeast.isGLB ⟨?_, fun γ hγ => hγ.1⟩⟩
  refine ⟨le_rfl, fun δ hδ => ?_⟩
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 (eventually_le_rpow δ hδ)
  exact ⟨d₀, fun d hd => by rw [zero_add]; exact hd₀ d hd⟩

theorem closure_B_readingGammaLimsup : type_of% @ReaderB.readingGammaLimsup :=
  ⟨Qn, fun _ hd => isQB hd, eventually_one_le, tendsto_ratio.isBoundedUnder_le,
    tendsto_ratio.limsup_eq⟩

/-! ## 11. Reader C -/

lemma setC_eq (d : ℕ) : {q | ReaderC.Achievable d q} = {q | CanSample d q} :=
  Set.ext fun q => achievableC_iff d q

lemma Qf_eq {Qf : ℕ → ℕ} (hQ : ReaderC.IsQ Qf) {d : ℕ} (hd : 2 ≤ d) : Qf d = Qn d := by
  have h := hQ d hd
  rw [setC_eq] at h
  exact h.unique (isLeast_Qn hd)

theorem closure_C_reading_upper_bound : type_of% @ReaderC.reading_upper_bound := by
  intro Qf hQ ε hε
  obtain ⟨C, hC0, hC⟩ := upper ε hε
  exact ⟨C, hC0, fun d hd => by rw [Qf_eq hQ hd]; exact (hC d hd).2⟩

theorem closure_C_reading_lower_bound : type_of% @ReaderC.reading_lower_bound := by
  intro Qf hQ
  obtain ⟨c, hc, d₀, hd₀, h⟩ := lower
  exact ⟨c, hc, d₀, hd₀, fun d hd => by
    rw [Qf_eq hQ (hd₀.trans hd)]; exact h d hd _ (isLeast_Qn (hd₀.trans hd)).1⟩

theorem closure_C_reading_lower_bound_arbitrary :
    type_of% @ReaderC.reading_lower_bound_arbitrary := by
  obtain ⟨c, hc, d₀, hd₀, h⟩ := lower
  exact ⟨c, hc, d₀, hd₀, fun d hd q hq => h d hd q ((achievableC_iff d q).1 hq)⟩

theorem closure_C_reading_gamma_inf_zero : type_of% @ReaderC.reading_gamma_inf_zero := by
  intro Qf hQ
  refine ⟨fun γ hγ => hγ.1, fun b hb => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hmem : b / 2 ∈ {γ : ℝ | 0 ≤ γ ∧ ReaderC.Admissible Qf γ} := by
    refine ⟨by linarith, fun _ => 0, tendsto_const_nhds, ?_⟩
    filter_upwards [eventually_le_rpow (b / 2) (by linarith), eventually_ge_atTop 2] with d h1 h2
    rw [Qf_eq hQ h2]; simpa using h1
  have := hb hmem
  linarith

theorem closure_C_reading_gamma_limsup_zero : type_of% @ReaderC.reading_gamma_limsup_zero := by
  intro Qf hQ
  apply Tendsto.limsup_eq
  have h1 : Tendsto (fun d : ℕ => ((Real.log (Qn d) / Real.log d : ℝ) : EReal)) atTop
      (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.2 tendsto_ratio
  rw [EReal.coe_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_one_le, eventually_ge_atTop 2] with d hd hd2
  rw [ReaderC.logRatio, Qf_eq hQ hd2, if_pos hd]

end

end LogConcaveClosure

#print axioms LogConcaveClosure.exponentBound_zero
#print axioms LogConcaveClosure.gammaStar_eq_zero_of_upper
#print axioms LogConcaveClosure.achievableA_iff
#print axioms LogConcaveClosure.feasibleB_iff
#print axioms LogConcaveClosure.achievableC_iff
#print axioms LogConcaveClosure.closure_A_readingUpperBound
#print axioms LogConcaveClosure.closure_A_readingLowerBound
#print axioms LogConcaveClosure.closure_A_readingLowerBoundAllAlgorithms
#print axioms LogConcaveClosure.closure_A_readingGammaInf
#print axioms LogConcaveClosure.closure_A_readingGammaLimsup
#print axioms LogConcaveClosure.closure_B_readingPartitionFinitePos
#print axioms LogConcaveClosure.closure_B_readingUpper
#print axioms LogConcaveClosure.closure_B_readingLower
#print axioms LogConcaveClosure.closure_B_readingLowerArbitrary
#print axioms LogConcaveClosure.closure_B_readingGammaInf
#print axioms LogConcaveClosure.closure_B_readingGammaLimsup
#print axioms LogConcaveClosure.closure_C_reading_upper_bound
#print axioms LogConcaveClosure.closure_C_reading_lower_bound
#print axioms LogConcaveClosure.closure_C_reading_lower_bound_arbitrary
#print axioms LogConcaveClosure.closure_C_reading_gamma_inf_zero
#print axioms LogConcaveClosure.closure_C_reading_gamma_limsup_zero
