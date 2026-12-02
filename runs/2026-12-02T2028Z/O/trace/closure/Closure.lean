import Readings.trace
import ComparatorChallenges.TraceReconstruction

/-!
# Closure of family `trace` (O119) against `ComparatorChallenges/TraceReconstruction.lean`

Frozen statements used (by name, never retyped):
* `OAI.TraceReconstruction.quantitative_sample_lower_bound` (Theorem 1.1),
* `OAI.TraceReconstruction.superpolynomial_one_trace` (Theorem 1.2, display),
* `OAI.TraceReconstruction.superpolynomial_sample_complexity` (Theorem 1.2, last sentence).

Bridges (all proved below, for deletion probability `q ∈ [0,1]` where needed):
* `traceMass_eq_finset`: the frozen mask-indexed trace law equals the readers' sum over retained
  sets `S` with weight `(1-q)^|S| q^|Sᶜ|` (reindexing by `maskEquiv : Mask n ≃ Finset (Fin n)`);
  hence `ReaderA.traceLaw = traceMass`, `ReaderC.deletionLaw = traceMass`,
  `ReaderB.traceMass = ofReal ∘ traceMass`, `ReaderC.traceLaw = ofReal ∘ traceMass`.
* `succ_bridge`: the readers' success probability (a `tsum` over tuples of traces of the product of
  trace laws) equals `ofReal` of the frozen `reconstructionSuccess` (a finite sum over tuples of
  masks), for the real estimator `toReal ∘ K`.
* `budget_of`: a reader's feasible budget (PMF / normalized `ℝ≥0∞` estimator, `ofReal s ≤ success`)
  gives the frozen `SufficientBudget` (only this direction is needed for lower bounds);
  `sC_le`: hence the frozen `sampleComplexity n q s ≤ ` each reader's `T` (coerced `ℕ∞ → ℝ≥0∞`).
* `TV_A_eq`, `TV_B_eq`, `TV_C_eq`: the readers' TV (a `tsum` over all finite words) equals the
  frozen `traceTV` (a finite sum over `traceSpace n`, outside of which trace laws vanish);
  `minTV_A`, `minTV_B`: the readers' `iInf` over pairs `x ≠ y` equals the frozen `minTraceTV`
  (`sInf` of the same set); for reader C (`ℝ≥0∞`-valued infimum, `⊤` at `n = 0`)
  `minPairTV ≤ ofReal minTraceTV` for `n ≥ 1` via attainment of the finite minimum.
* `frozen_in_particular`: the "in particular" form `∃ C > 0, ∃ N ≥ 3, ∀ n ≥ N,
  n^{C log log n} ≤ sampleComplexity n q s` derived from Theorem 1.1 along the sequence
  `n_k = k`, `q_k = q` with `c = 1/(8 log 2)`, `C = c/2` (a few lines from the stated part).
* `frozen_last`: `∀ M, eventually ofReal (M n^A) ≤ sampleComplexity` from the frozen `/ → ⊤`.

Links (reader theorem → frozen theorem):
* `ReaderA.reading_thm_1_1` → `quantitative_sample_lower_bound` + `sC_le`: closed.
* `ReaderA.reading_thm_1_1_in_particular` → `quantitative_sample_lower_bound` (via
  `frozen_in_particular`) + `sC_le`: closed.
* `ReaderA.reading_thm_1_2` → `superpolynomial_one_trace` + `minTV_A`: closed.
* `ReaderA.reading_thm_1_2_last` → `superpolynomial_sample_complexity` (via `frozen_last`)
  + `sC_le`: closed.
* `ReaderB.readingMainBound` → `quantitative_sample_lower_bound` + `sC_le`: closed.
* `ReaderB.readingInParticular` → `quantitative_sample_lower_bound` (via
  `frozen_in_particular`) + `sC_le`: closed.
* `ReaderB.readingMinTV` → `superpolynomial_one_trace` + `minTV_B`: closed.
* `ReaderB.readingTOverPoly` → `superpolynomial_sample_complexity` + `sC_le` (monotone in the
  numerator, `tendsto_nhds_top_mono`): closed.
* `ReaderC.reading_trace_thm11_main` → `quantitative_sample_lower_bound` + `sC_le`: closed.
* `ReaderC.reading_trace_thm11_in_particular` → `quantitative_sample_lower_bound` (via
  `frozen_in_particular`) + `sC_le`: closed.
* `ReaderC.reading_trace_thm12_limit` → `superpolynomial_one_trace` + `TV_C_eq` (squeeze in
  `ℝ≥0∞`): closed.
-/

namespace TraceClosure

open OAI.TraceReconstruction
open Filter Topology
open scoped ENNReal

/-- Product of a two-valued function over `Fin n` by membership in `S`. -/
lemma prod_ite_mem_pow {M : Type*} [CommMonoid M] {n : ℕ} (S : Finset (Fin n)) (a b : M) :
    (∏ i, if i ∈ S then a else b) = a ^ S.card * b ^ Sᶜ.card := by
  rw [Finset.prod_ite]
  simp [Finset.prod_const, Finset.compl_eq_univ_sdiff,
    Finset.filter_not]

/-- Masks (true = retained) are the same as retained sets. -/
def maskEquiv (n : ℕ) : Mask n ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter (fun i => a i = true)
  invFun S i := decide (i ∈ S)
  left_inv a := by funext i; simp
  right_inv S := by ext i; simp

lemma traceMass_eq_finset (q : ℝ) {n : ℕ} (x : Word n) (w : Trace) :
    traceMass q x w = ∑ S : Finset (Fin n),
      if ((List.finRange n).filter (fun i => decide (i ∈ S))).map x = w then
        (1 - q) ^ S.card * q ^ Sᶜ.card else 0 := by
  unfold traceMass
  refine Fintype.sum_equiv (maskEquiv n) _ _ (fun a => ?_)
  have h1 : (List.finRange n).filter (fun i => decide (i ∈ maskEquiv n a))
      = (List.finRange n).filter (fun i => a i) := by
    congr 1; funext i; simp [maskEquiv]
  have h2 : maskWeight q a = (1 - q) ^ (maskEquiv n a).card * q ^ (maskEquiv n a)ᶜ.card := by
    unfold maskWeight
    rw [← prod_ite_mem_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [maskEquiv]
  rw [h1, h2]
  rfl

lemma maskWeight_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : Mask n) :
    0 ≤ maskWeight q a :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma traceMass_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Word n) (w : Trace) :
    0 ≤ traceMass q x w :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact maskWeight_nonneg hq0 hq1 a
    · exact le_rfl

lemma traceLaw_A (q : ℝ) {n : ℕ} (x : Word n) (w : Trace) :
    ReaderA.traceLaw q x w = traceMass q x w := by
  rw [traceMass_eq_finset]
  rfl

lemma deletionLaw_C (q : ℝ) {n : ℕ} (x : Word n) (w : Trace) :
    ReaderC.deletionLaw q n x w = traceMass q x w := by
  rw [traceMass_eq_finset, ReaderC.deletionLaw, Finset.sum_filter]
  simp only [ReaderC.keptWord, Finset.compl_eq_univ_sdiff]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h <;> simp [h]

lemma traceMass_B {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} (x : Word n) (w : Trace) :
    ReaderB.traceMass q x w = ENNReal.ofReal (traceMass q x w) := by
  have h1q : 0 ≤ 1 - q := by linarith
  rw [traceMass_eq_finset, ENNReal.ofReal_sum_of_nonneg (fun S _ => by
    split_ifs
    · exact mul_nonneg (pow_nonneg h1q _) (pow_nonneg hq0 _)
    · exact le_rfl)]
  unfold ReaderB.traceMass ReaderB.survivors
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prod_ite_mem_pow]
  split_ifs
  · rw [mul_one, ENNReal.ofReal_mul (pow_nonneg h1q _), ENNReal.ofReal_pow h1q,
      ENNReal.ofReal_pow hq0]
  · simp

/-- The readers' success probability is the frozen one. -/
lemma succ_bridge {n m : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (K : (Fin m → Trace) → Word n → ℝ≥0∞) (hK : ∀ z y, K z y ≠ ⊤) (x : Word n) :
    ∑' ws : Fin m → Trace, (∏ j, ENNReal.ofReal (traceMass q x (ws j))) * K ws x
      = ENNReal.ofReal (reconstructionSuccess q (fun z y => (K z y).toReal) x) := by
  classical
  have hw : ∀ a : Mask n, 0 ≤ maskWeight q a := maskWeight_nonneg hq0 hq1
  have hR : ENNReal.ofReal (reconstructionSuccess q (fun z y => (K z y).toReal) x)
      = ∑ a : Fin m → Mask n, (∏ j, ENNReal.ofReal (maskWeight q (a j))) *
          K (fun j => traceOfMask x (a j)) x := by
    unfold reconstructionSuccess
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hw _) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => hw _),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => hw _), ENNReal.ofReal_toReal (hK _ _)]
  rw [hR]
  have hL : ∀ ws : Fin m → Trace, (∏ j, ENNReal.ofReal (traceMass q x (ws j))) * K ws x
      = ∑ a : Fin m → Mask n, if ws = (fun j => traceOfMask x (a j)) then
          (∏ j, ENNReal.ofReal (maskWeight q (a j))) * K (fun j => traceOfMask x (a j)) x
          else 0 := by
    intro ws
    have hj : ∀ j, ENNReal.ofReal (traceMass q x (ws j)) = ∑ b : Mask n,
        if traceOfMask x b = ws j then ENNReal.ofReal (maskWeight q b) else 0 := by
      intro j
      unfold traceMass
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by
        split_ifs
        · exact hw b
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    simp_rw [hj]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_ite_zero]
    by_cases h : ws = (fun j => traceOfMask x (a j))
    · subst h; simp
    · have h' : ¬ ∀ j ∈ Finset.univ, traceOfMask x (a j) = ws j := fun h' =>
        h (funext fun j => (h' j (Finset.mem_univ j)).symm)
      rw [if_neg h', if_neg h, zero_mul]
  simp_rw [hL]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact tsum_ite_eq _ _

/-- A reader's feasible budget is a frozen sufficient budget. -/
lemma budget_of {n m : ℕ} {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s)
    (K : (Fin m → Trace) → Word n → ℝ≥0∞) (hK : ∀ z y, K z y ≠ ⊤)
    (hsum : ∀ z, ∑ y, K z y = 1)
    (hsucc : ∀ x, ENNReal.ofReal s ≤
      ∑' ws : Fin m → Trace, (∏ j, ENNReal.ofReal (traceMass q x (ws j))) * K ws x) :
    SufficientBudget n q s m := by
  refine ⟨fun z y => (K z y).toReal, ⟨fun _ _ => ENNReal.toReal_nonneg, fun z => ?_⟩,
    fun x => ?_⟩
  · rw [← ENNReal.toReal_sum (fun y _ => hK z y), hsum z, ENNReal.toReal_one]
  · have h := hsucc x
    rw [succ_bridge q hq0 hq1 K hK x, ENNReal.ofReal_le_ofReal_iff'] at h
    exact h.resolve_right (not_le.mpr hs)

lemma sC_le {n : ℕ} {q s : ℝ} (P : ℕ → Prop) (h : ∀ m, P m → SufficientBudget n q s m) :
    sampleComplexity n q s ≤ (((⨅ (m : ℕ) (_ : P m), (m : ℕ∞)) : ℕ∞) : ℝ≥0∞) := by
  simp only [ENat.toENNReal_iInf, ENat.toENNReal_coe]
  exact le_iInf₂ fun m hm => sInf_le ⟨m, h m hm, rfl⟩

lemma sC_le_A {n : ℕ} {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s) :
    sampleComplexity n q s ≤ ((ReaderA.T q s n : ℕ∞) : ℝ≥0∞) := by
  unfold ReaderA.T
  refine sC_le _ fun m ⟨E, hE⟩ => budget_of hq0 hq1 hs (fun z y => E z y)
    (fun z y => PMF.apply_ne_top _ _) (fun z => by have h := (E z).tsum_coe; rwa [tsum_fintype] at h)
    (fun x => ?_)
  have := hE x
  simpa only [ReaderA.successProb, traceLaw_A] using this

lemma sC_le_B {n : ℕ} {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s) :
    sampleComplexity n q s ≤ ((ReaderB.T q s n : ℕ∞) : ℝ≥0∞) := by
  unfold ReaderB.T
  refine sC_le _ fun m ⟨E, hE⟩ => budget_of hq0 hq1 hs E.out
    (fun z y => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((E.sum_one z) ▸ Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ y)))
    E.sum_one (fun x => ?_)
  have := hE x
  simpa only [ReaderB.successProb, traceMass_B hq0 hq1] using this

lemma sC_le_C {n : ℕ} {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s) :
    sampleComplexity n q s ≤ ENat.toENNReal (ReaderC.sampleComplexity q s n) := by
  unfold ReaderC.sampleComplexity
  refine sC_le _ fun m ⟨E, hE⟩ => budget_of hq0 hq1 hs (fun z y => E z y)
    (fun z y => PMF.apply_ne_top _ _) (fun z => by have h := (E z).tsum_coe; rwa [tsum_fintype] at h)
    (fun x => ?_)
  have := hE x
  simpa only [ReaderC.successProb, ReaderC.traceLaw, deletionLaw_C] using this

/-- "In particular" of Theorem 1.1, derived from the frozen sequence form. -/
lemma frozen_in_particular (q s : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ENNReal.ofReal ((n : ℝ) ^ (C * Real.log (Real.log n))) ≤ sampleComplexity n q s := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq0 : 0 < q := hq.1
  set c : ℝ := 1 / (8 * Real.log 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 / (4 * Real.log 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun k : ℕ => q ^ 3 * Real.log (k : ℝ)) atTop atTop :=
    hlog.const_mul_atTop (by positivity)
  have H := quantitative_sample_lower_bound s c hs ⟨hc0, hc1⟩ (fun k => k) (fun _ => q)
    tendsto_id (fun _ => hq) hscale
  have H2 : ∀ᶠ k : ℕ in atTop, -6 * Real.log q ≤ Real.log (Real.log k) :=
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (H.and (H2.and (eventually_ge_atTop 3)))
  refine ⟨c / 2, by positivity, N, (hN N le_rfl).2.2, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have h1' : ENNReal.ofReal ((n : ℝ) ^ (c * Real.log (q ^ 3 * Real.log n)))
      ≤ sampleComplexity n q s := h1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  apply Real.rpow_le_rpow_of_exponent_le hn1
  rw [Real.log_mul (by positivity) hlogn.ne', Real.log_pow]
  have hlq : Real.log q < 0 := Real.log_neg hq.1 hq.2
  push_cast
  nlinarith [mul_nonneg hc0.le
    (show 0 ≤ 3 * Real.log q + Real.log (Real.log n) / 2 by linarith)]

/-- Theorem 1.2 last sentence, in the "eventually `M n^A ≤`" form. -/
lemma frozen_last (q s : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (A : ℝ) (hA : 0 < A) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (M * (n : ℝ) ^ A) ≤ sampleComplexity n q s := by
  have H := superpolynomial_sample_complexity q hq s hs A hA
  filter_upwards [H.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top : ENNReal.ofReal M < ⊤)),
    eventually_ge_atTop 1] with n hn hn1
  have hpos : 0 < (n : ℝ) ^ A :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) A
  rw [ENNReal.ofReal_mul' hpos.le]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hn.le

lemma mem_traceSpace {n : ℕ} {w : Trace} (h : w.length ≤ n) : w ∈ traceSpace n := by
  unfold traceSpace
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨⟨w.length, by omega⟩, w.get, List.ofFn_get w⟩

lemma traceMass_eq_zero {n : ℕ} (q : ℝ) (x : Word n) {w : Trace} (hw : w ∉ traceSpace n) :
    traceMass q x w = 0 := by
  unfold traceMass
  refine Finset.sum_eq_zero fun a _ => ite_eq_right_iff.mpr fun h => absurd h ?_
  rintro rfl
  apply hw
  apply mem_traceSpace
  unfold traceOfMask
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma TV_A_eq (q : ℝ) {n : ℕ} (x y : Word n) :
    ReaderA.TV (ReaderA.traceLaw q x) (ReaderA.traceLaw q y) = traceTV q x y := by
  unfold ReaderA.TV traceTV
  simp only [traceLaw_A]
  have hz : ∀ w ∉ traceSpace n, |traceMass q x w - traceMass q y w| = 0 := fun w hw => by
    simp [traceMass_eq_zero q _ hw]
  rw [show (∑' w, |traceMass q x w - traceMass q y w|)
      = ∑ w ∈ traceSpace n, |traceMass q x w - traceMass q y w| from tsum_eq_sum hz, one_div]

lemma TV_B_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} (x y : Word n) :
    ReaderB.TV (ReaderB.traceMass q x) (ReaderB.traceMass q y) = traceTV q x y := by
  unfold ReaderB.TV traceTV
  simp only [traceMass_B hq0 hq1, ENNReal.toReal_ofReal (traceMass_nonneg hq0 hq1 _ _)]
  have hz : ∀ w ∉ traceSpace n, |traceMass q x w - traceMass q y w| = 0 := fun w hw => by
    simp [traceMass_eq_zero q _ hw]
  rw [show (∑' w, |traceMass q x w - traceMass q y w|)
      = ∑ w ∈ traceSpace n, |traceMass q x w - traceMass q y w| from tsum_eq_sum hz]

lemma minTV_eq_sInf {n : ℕ} (q : ℝ) :
    (⨅ p : {p : Word n × Word n // p.1 ≠ p.2}, traceTV q p.1.1 p.1.2) = minTraceTV n q := by
  unfold minTraceTV
  rw [← sInf_range]
  congr 1
  ext t
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
    exact ⟨x, y, hxy, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨⟨(x, y), hxy⟩, rfl⟩

lemma minTV_A (q : ℝ) (n : ℕ) : ReaderA.minTV q n = minTraceTV n q := by
  unfold ReaderA.minTV
  simp only [TV_A_eq]
  exact minTV_eq_sInf q

lemma minTV_B {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    ReaderB.minTV q n = minTraceTV n q := by
  unfold ReaderB.minTV
  simp only [TV_B_eq hq0 hq1]
  exact minTV_eq_sInf q

lemma ofReal_absdiff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a - ENNReal.ofReal b + (ENNReal.ofReal b - ENNReal.ofReal a)
      = ENNReal.ofReal |a - b| := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add,
      ← ENNReal.ofReal_sub _ ha, abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero,
      ← ENNReal.ofReal_sub _ hb, abs_of_nonneg (by linarith)]

lemma TV_C_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} (x y : Word n) :
    ReaderC.tvDist (ReaderC.traceLaw q n x) (ReaderC.traceLaw q n y)
      = ENNReal.ofReal (traceTV q x y) := by
  unfold ReaderC.tvDist traceTV ReaderC.traceLaw
  simp only [deletionLaw_C]
  have key : ∀ w, ENNReal.ofReal (traceMass q x w) - ENNReal.ofReal (traceMass q y w)
      + (ENNReal.ofReal (traceMass q y w) - ENNReal.ofReal (traceMass q x w))
      = ENNReal.ofReal |traceMass q x w - traceMass q y w| := fun w =>
    ofReal_absdiff (traceMass_nonneg hq0 hq1 _ _) (traceMass_nonneg hq0 hq1 _ _)
  simp_rw [key]
  have hz : ∀ w ∉ traceSpace n, ENNReal.ofReal |traceMass q x w - traceMass q y w| = 0 :=
    fun w hw => by simp [traceMass_eq_zero q _ hw]
  rw [show (∑' w, ENNReal.ofReal |traceMass q x w - traceMass q y w|)
      = ∑ w ∈ traceSpace n, ENNReal.ofReal |traceMass q x w - traceMass q y w|
      from tsum_eq_sum hz,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ENNReal.ofReal_mul (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

lemma minPairTV_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ReaderC.minPairTV q n ≤ ENNReal.ofReal (minTraceTV n q) := by
  have hne : {t | ∃ x y : Word n, x ≠ y ∧ t = traceTV q x y}.Nonempty :=
    ⟨_, fun _ => true, fun _ => false, fun h => by simpa using congrFun h ⟨0, hn⟩, rfl⟩
  have hfin : {t | ∃ x y : Word n, x ≠ y ∧ t = traceTV q x y}.Finite :=
    (Set.finite_range (fun p : Word n × Word n => traceTV q p.1 p.2)).subset
      (by rintro t ⟨x, y, _, rfl⟩; exact ⟨(x, y), rfl⟩)
  obtain ⟨x0, y0, hxy, heq⟩ := hne.csInf_mem hfin
  unfold minTraceTV
  rw [heq]
  unfold ReaderC.minPairTV
  exact iInf₂_le_of_le x0 y0 (iInf_le_of_le hxy (TV_C_eq hq0 hq1 x0 y0).le)

end TraceClosure

section Closures

open OAI.TraceReconstruction TraceClosure
open Filter Topology
open scoped ENNReal

theorem closure_A_reading_thm_1_1 : type_of% @ReaderA.reading_thm_1_1 := by
  intro s c hs0 hs1 hc0 hc1 n q hn hq hql
  filter_upwards [quantitative_sample_lower_bound s c ⟨hs0, hs1⟩ ⟨hc0, hc1⟩ n q hn hq hql]
    with k hk
  exact hk.trans (sC_le_A (hq k).1.le (hq k).2.le hs0)

theorem closure_A_reading_thm_1_1_in_particular :
    type_of% @ReaderA.reading_thm_1_1_in_particular := by
  intro q s hq hs0 hs1
  obtain ⟨C, hC, N, hN3, hN⟩ := frozen_in_particular q s hq ⟨hs0, hs1⟩
  exact ⟨C, hC, N, hN3, fun n hn => (hN n hn).trans (sC_le_A hq.1.le hq.2.le hs0)⟩

theorem closure_A_reading_thm_1_2 : type_of% @ReaderA.reading_thm_1_2 := by
  intro q hq A hA
  have h : (fun n : ℕ => (n : ℝ) ^ A * ReaderA.minTV q n)
      = fun n : ℕ => (n : ℝ) ^ A * minTraceTV n q := by
    funext n; rw [minTV_A]
  rw [h]
  exact superpolynomial_one_trace q hq A hA

theorem closure_A_reading_thm_1_2_last : type_of% @ReaderA.reading_thm_1_2_last := by
  intro q s hq hs0 hs1 A hA M
  filter_upwards [frozen_last q s hq ⟨hs0, hs1⟩ A hA M] with n hn
  exact hn.trans (sC_le_A hq.1.le hq.2.le hs0)

theorem closure_B_readingMainBound : type_of% @ReaderB.readingMainBound := by
  intro s c hs0 hs1 hc0 hc1 n q hn hq hqn
  filter_upwards [quantitative_sample_lower_bound s c ⟨hs0, hs1⟩ ⟨hc0, hc1⟩ n q hn
    (fun k => ⟨(hq k).1, (hq k).2⟩) hqn] with k hk
  exact hk.trans (sC_le_B (hq k).1.le (hq k).2.le hs0)

theorem closure_B_readingInParticular : type_of% @ReaderB.readingInParticular := by
  intro q s hq0 hq1 hs0 hs1
  obtain ⟨C, hC, N, hN3, hN⟩ := frozen_in_particular q s ⟨hq0, hq1⟩ ⟨hs0, hs1⟩
  exact ⟨C, hC, N, hN3, fun n hn => (hN n hn).trans (sC_le_B hq0.le hq1.le hs0)⟩

theorem closure_B_readingMinTV : type_of% @ReaderB.readingMinTV := by
  intro q hq0 hq1 A hA
  have h : (fun n : ℕ => (n : ℝ) ^ A * ReaderB.minTV q n)
      = fun n : ℕ => (n : ℝ) ^ A * minTraceTV n q := by
    funext n; rw [minTV_B hq0.le hq1.le]
  rw [h]
  exact superpolynomial_one_trace q ⟨hq0, hq1⟩ A hA

theorem closure_B_readingTOverPoly : type_of% @ReaderB.readingTOverPoly := by
  intro q s hq0 hq1 hs0 hs1 A hA
  exact tendsto_nhds_top_mono
    (superpolynomial_sample_complexity q ⟨hq0, hq1⟩ s ⟨hs0, hs1⟩ A hA)
    (Eventually.of_forall fun n => ENNReal.div_le_div_right (sC_le_B hq0.le hq1.le hs0) _)

theorem closure_C_reading_trace_thm11_main : type_of% @ReaderC.reading_trace_thm11_main := by
  intro s hs0 hs1 c hc0 hc1 N Q hN hQ hQN
  filter_upwards [quantitative_sample_lower_bound s c ⟨hs0, hs1⟩ ⟨hc0, hc1⟩ N Q hN hQ hQN]
    with k hk
  exact hk.trans (sC_le_C (hQ k).1.le (hQ k).2.le hs0)

theorem closure_C_reading_trace_thm11_in_particular :
    type_of% @ReaderC.reading_trace_thm11_in_particular := by
  intro q hq s hs0 hs1
  obtain ⟨C, hC, N, -, hN⟩ := frozen_in_particular q s hq ⟨hs0, hs1⟩
  exact ⟨C, hC, N, fun n hn => (hN n hn).trans (sC_le_C hq.1.le hq.2.le hs0)⟩

theorem closure_C_reading_trace_thm12_limit : type_of% @ReaderC.reading_trace_thm12_limit := by
  intro q hq A hA
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ A * minTraceTV n q)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal (superpolynomial_one_trace q hq A hA))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => by simp) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hA.le, ENNReal.ofReal_natCast]
  gcongr
  exact minPairTV_le hq.1.le hq.2.le hn

end Closures

#print axioms closure_A_reading_thm_1_1
#print axioms closure_A_reading_thm_1_1_in_particular
#print axioms closure_A_reading_thm_1_2
#print axioms closure_A_reading_thm_1_2_last
#print axioms closure_B_readingMainBound
#print axioms closure_B_readingInParticular
#print axioms closure_B_readingMinTV
#print axioms closure_B_readingTOverPoly
#print axioms closure_C_reading_trace_thm11_main
#print axioms closure_C_reading_trace_thm11_in_particular
#print axioms closure_C_reading_trace_thm12_limit
