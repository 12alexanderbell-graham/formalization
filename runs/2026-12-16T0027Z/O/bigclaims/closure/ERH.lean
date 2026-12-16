import Mathlib
import Readings.BigA
import Readings.BigB
import Readings.BigC
import ComparatorChallenges.ExtendedRiemannHypothesis

/-!
# Closure ERH (run 2026-12-16T0027Z, families 382–385)

Readers' `reading_erh` (A, B, C) against OpenAI's frozen
`OAI.NumberTheory.ERH.extended_riemann_hypothesis` (ComparatorChallenges/ExtendedRiemannHypothesis.lean).

* The readers' series `∑_{𝔞 ≠ 0} N𝔞^{-s}` equals Mathlib's `NumberField.dedekindZeta K s` for
  `Re s > 1` (`seriesA_eq`, `seriesB_eq`, `seriesC_eq`), proved here (summability via the class number
  formula, as in OpenAI's library).
* frozen ⇒ reading needs the existence of a continuation, which the frozen statement does not give:
  hypothesis `CriticalLineExists`, the verbatim type of the library theorem
  `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` (Main.lean, line 16).
* reading ⇒ frozen: for A and B with no hypothesis (their existence conjunct supplies a meromorphic
  continuation, which rules out an essential singularity of the frozen `Z` at `1`); for C with
  `CriticalLineExists` (C has no existence conjunct).
-/

namespace TargetO.BigERH

open NumberField Filter Topology

universe u

section series

variable (K : Type u) [Field K] [NumberField K]

/-- `N(I)^(-s)`, the term of the Dedekind zeta series at the ideal `I` (`0` at `I = ⊥`). -/
noncomputable def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)

noncomputable abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

variable {K} {s : ℂ}

-- Copied from OpenAI's library, `OAI.NumberTheory.Transcendence.Artin.Dedekind.lsum`
-- (OAI/NumberTheory/Transcendence/Arith/Artin/AnalyticDedekind.lean, line 28), for `K : Type u`.
lemma lsum (hs : 1 < s.re) : LSeriesSummable (fun n => (count K n : ℂ)) s := by
  obtain ⟨x, hx, hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => (count K n : ℂ)) x := by
    by_contra hn
    exact right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))

-- Copied from OpenAI's library, `OAI.NumberTheory.Transcendence.Artin.Dedekind.weight_sum`
-- (same file, line 41), for `K : Type u`.
lemma weight_hasSum (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ)^(-s)) := by
    funext ⟨n,I⟩; change ((I.val.absNorm : ℕ) : ℂ)^_ = _
    rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => (count K n : ℂ)) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ)^(-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ)^(-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  exact tsum_congr fun n => by rw [hf]; simp [g]

lemma hasSum_ne_bot (hs : 1 < s.re) :
    HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
      (dedekindZeta K s) := by
  have hz : -s ≠ 0 := by intro h; rw [neg_eq_zero] at h; subst h; norm_num at hs
  refine (hasSum_subtype_iff_of_support_subset (s := {I : Ideal (𝓞 K) | I ≠ ⊥}) ?_).mpr
    (weight_hasSum hs)
  intro I hI
  simp only [Function.mem_support] at hI
  show I ≠ ⊥
  rintro rfl
  exact hI (by simp [weight, Complex.zero_cpow hz])

/-- Reader B's series is Mathlib's `dedekindZeta` on `Re s > 1`. -/
theorem seriesB_eq (hs : 1 < s.re) : ReaderBigB.dedekindSeries K s = dedekindZeta K s :=
  (hasSum_ne_bot hs).tsum_eq

/-- Reader A's series (with `Nat.card (𝓞 K ⧸ 𝔞)`) is Mathlib's `dedekindZeta` on `Re s > 1`. -/
theorem seriesA_eq (hs : 1 < s.re) : ReaderBigA.dedekindSeries K s = dedekindZeta K s := by
  rw [← (hasSum_ne_bot hs).tsum_eq, ReaderBigA.dedekindSeries]
  exact tsum_congr fun I => by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

end series

theorem seriesC_eq {K : Type} [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    ReaderBigC.dedekindSeries K s = dedekindZeta K s :=
  (hasSum_ne_bot hs).tsum_eq


section transport

-- Copied from OpenAI's library (`OAI.NumberTheory.ERH.dedekindZeta_eq`, private,
-- OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean, line 231).
theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

/-- Every number field (any universe) has the Dedekind zeta series of a number field in `Type`
(its image in `ℂ`), as in OpenAI's proof of `extended_riemann_hypothesis`. -/
theorem exists_small (K : Type u) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), dedekindZeta K = dedekindZeta L := by
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let hN : NumberField ι.fieldRange := NumberField.of_ringEquiv _ _ e
  exact ⟨ι.fieldRange, inferInstance, hN, dedekindZeta_eq e⟩

end transport

/-- The exact type of OpenAI's library theorem
`OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
(OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean, line 16), copied verbatim. It is used
only for what the frozen statement does not give: the existence of a continuation. -/
def CriticalLineExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem exists_g (H : CriticalLineExists) (K : Type u) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s := by
  obtain ⟨L, _, _, hL⟩ := exists_small K
  obtain ⟨g, hg, -, heq, -⟩ := H L
  exact ⟨g, hg, fun s hs => by rw [hL]; exact heq s hs⟩

/-- The continuation `g(s)/(s-1)`. -/
noncomputable def zOf (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)

lemma zOf_isDedekindZeta {K : Type u} [Field K] [NumberField K] {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (heq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) :
    OAI.NumberTheory.ERH.IsDedekindZeta K (zOf g) := by
  refine ⟨?_, fun s hs => ?_⟩
  · intro z hz
    exact ((hg z).div (differentiableAt_id.sub_const 1)
      (sub_ne_zero.mpr hz)).differentiableWithinAt
  · have h1 : s - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; subst h; norm_num at hs
    rw [zOf, heq s hs, mul_div_cancel_left₀ _ h1]

lemma zOf_meromorphic {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    MeromorphicOn (zOf g) Set.univ := by
  intro z _
  have hga : AnalyticAt ℂ g z := hg.analyticAt z
  unfold zOf
  fun_prop

/-- Identity principle: a function meromorphic on a preconnected `U ∋ 2` that vanishes on
`Re s > 1` has order `⊤` at every point of `U`. -/
lemma order_top {U : Set ℂ} (hU : IsPreconnected U) (h2 : (2 : ℂ) ∈ U) {D : ℂ → ℂ}
    (hD : MeromorphicOn D U) (h : ∀ s : ℂ, 1 < s.re → D s = 0) {z : ℂ} (hz : z ∈ U) :
    meromorphicOrderAt D z = ⊤ := by
  refine hD.meromorphicOrderAt_eq_top_of_isPreconnected hU h2 hz ?_
  rw [meromorphicOrderAt_eq_top_iff]
  have : ∀ᶠ w in 𝓝 (2 : ℂ), 1 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact (this.filter_mono nhdsWithin_le_nhds).mono fun w hw => h w hw

lemma eventuallyEq_of_agree {F G : ℂ → ℂ} (hF : MeromorphicOn F Set.univ)
    (hG : MeromorphicOn G Set.univ) (h : ∀ s : ℂ, 1 < s.re → F s = G s) (z : ℂ) :
    F =ᶠ[𝓝[≠] z] G := by
  have := order_top isPreconnected_univ (Set.mem_univ 2) (hF.sub hG)
    (fun s hs => by simp [h s hs]) (Set.mem_univ z)
  rw [meromorphicOrderAt_eq_top_iff] at this
  exact this.mono fun w hw => by simpa [sub_eq_zero] using hw

lemma eq_zero_of_order_pos {Z : ℂ → ℂ} {s : ℂ} (hZ : AnalyticAt ℂ Z s)
    (h : 0 < meromorphicOrderAt Z s) : Z s = 0 := by
  by_contra hne
  rw [hZ.meromorphicOrderAt_eq, (hZ.analyticOrderAt_eq_zero).mpr hne] at h
  simp at h

lemma order_pos_of_eq_zero {Z : ℂ → ℂ} {s : ℂ} (hZ : AnalyticAt ℂ Z s) (h : Z s = 0) :
    0 < meromorphicOrderAt Z s := by
  rw [hZ.meromorphicOrderAt_eq]
  have h0 : analyticOrderAt Z s ≠ 0 := hZ.analyticOrderAt_ne_zero.mpr h
  by_cases ht : analyticOrderAt Z s = ⊤
  · rw [ht]; simp
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hn] at h0 ⊢
    have : 0 < n := by rcases n with _ | n <;> simp_all
    simp [this]

/-- If some `F` meromorphic on `ℂ` agrees on `Re s > 1` with `Z`, holomorphic on `ℂ \ {1}`,
then `Z` is meromorphic on `ℂ` (it has no essential singularity at `1`). -/
lemma meromorphic_of_exists {F Z : ℂ → ℂ} (hF : MeromorphicOn F Set.univ)
    (hZ : DifferentiableOn ℂ Z {1}ᶜ) (h : ∀ s : ℂ, 1 < s.re → F s = Z s) :
    MeromorphicOn Z Set.univ := by
  have hZa : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ Z z := fun z hz =>
    hZ.analyticAt (isOpen_compl_singleton.mem_nhds hz)
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (1 : ℂ)).isPreconnected
  have hD : MeromorphicOn (F - Z) {1}ᶜ := fun z hz => (hF z trivial).sub (hZa z hz).meromorphicAt
  have key : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ F z → F z = Z z := by
    intro z hz hFz
    have ht := order_top hU (by norm_num) hD (fun s hs => by simp [h s hs]) hz
    rw [(hFz.sub (hZa z hz)).meromorphicOrderAt_eq, ENat.map_eq_top_iff, analyticOrderAt_eq_top]
      at ht
    exact sub_eq_zero.mp ht.self_of_nhds
  intro z _
  by_cases hz : z = 1
  · subst hz
    refine (hF 1 trivial).congr ?_
    filter_upwards [(hF 1 trivial).eventually_analyticAt, self_mem_nhdsWithin] with w hw hw1
    exact key w hw1 hw
  · exact (hZa z hz).meromorphicAt

/-- Frozen ERH for `K`, plus the library's continuation, gives the strip claim for every
meromorphic continuation `F` (zeros as positive order). -/
lemma strip_of_frozen (H : CriticalLineExists) {K : Type u} [Field K] [NumberField K]
    (hK : OAI.NumberTheory.ERH.ExtendedRiemannHypothesis K) {F : ℂ → ℂ}
    (hF : MeromorphicOn F Set.univ) (hFs : ∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hpos : 0 < meromorphicOrderAt F s) :
    s.re = 1 / 2 := by
  obtain ⟨g, hg, heq⟩ := exists_g H K
  have hZ := zOf_isDedekindZeta hg heq
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  have hE := eventuallyEq_of_agree hF (zOf_meromorphic hg)
    (fun w hw => by rw [hFs w hw, hZ.2 w hw]) s
  rw [meromorphicOrderAt_congr hE] at hpos
  exact hK _ hZ s h0 h1
    (eq_zero_of_order_pos (hZ.1.analyticAt (isOpen_compl_singleton.mem_nhds hs1)) hpos)

lemma exists_cont (H : CriticalLineExists) (K : Type u) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s := by
  obtain ⟨g, hg, heq⟩ := exists_g H K
  exact ⟨zOf g, zOf_meromorphic hg, (zOf_isDedekindZeta hg heq).2⟩

/-- The strip claim for every meromorphic continuation, plus the existence of one, gives the
frozen ERH for `K`. -/
lemma frozen_of_strip {K : Type u} [Field K] [NumberField K]
    (hex : ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s)
    (hR : ∀ F : ℂ → ℂ, MeromorphicOn F Set.univ → (∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < meromorphicOrderAt F s → s.re = 1 / 2) :
    OAI.NumberTheory.ERH.ExtendedRiemannHypothesis K := by
  intro Z hZ s h0 h1 hs
  obtain ⟨F, hF, hFs⟩ := hex
  have hZm := meromorphic_of_exists hF hZ.1 (fun w hw => by rw [hFs w hw, hZ.2 w hw])
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  exact hR Z hZm hZ.2 s h0 h1
    (order_pos_of_eq_zero (hZ.1.analyticAt (isOpen_compl_singleton.mem_nhds hs1)) hs)

/-! ## Reader A -/

/-- frozen ⇒ reading A (universe `u`), given the library's continuation. -/
theorem ERH_closes_A (H : CriticalLineExists) :
    type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} →
      type_of% @ReaderBigA.reading_erh.{u} := by
  intro hfz K _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hFs⟩ := exists_cont H K
    exact ⟨F, hF, fun s hs => by rw [hFs s hs, seriesA_eq hs]⟩
  · rintro F ⟨hF, hFs⟩ s h0 h1 hpos
    exact strip_of_frozen H (hfz K) hF (fun w hw => by rw [hFs w hw, seriesA_eq hw]) h0 h1 hpos

/-- reading A ⇒ frozen (universe `u`), no hypothesis. -/
theorem A_implies_ERH :
    type_of% @ReaderBigA.reading_erh.{u} →
      type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} := by
  intro hA K _ _
  obtain ⟨⟨F, hF, hFs⟩, hR⟩ := hA K
  refine frozen_of_strip ⟨F, hF, fun s hs => by rw [hFs s hs, seriesA_eq hs]⟩ ?_
  intro G hG hGs s h0 h1 hpos
  exact hR G ⟨hG, fun w hw => by rw [hGs w hw, seriesA_eq hw]⟩ s h0 h1 hpos

/-! ## Reader B -/

/-- frozen ⇒ reading B (universe `u`), given the library's continuation. -/
theorem ERH_closes_B (H : CriticalLineExists) :
    type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} →
      type_of% @ReaderBigB.reading_erh.{u} := by
  intro hfz K _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hFs⟩ := exists_cont H K
    exact ⟨F, hF, fun s hs => by rw [hFs s hs, seriesB_eq hs]⟩
  · rintro F ⟨hF, hFs⟩ s h0 h1 hpos
    exact strip_of_frozen H (hfz K) hF (fun w hw => by rw [hFs w hw, seriesB_eq hw]) h0 h1 hpos

/-- reading B ⇒ frozen (universe `u`), no hypothesis. -/
theorem B_implies_ERH :
    type_of% @ReaderBigB.reading_erh.{u} →
      type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} := by
  intro hB K _ _
  obtain ⟨⟨F, hF, hFs⟩, hR⟩ := hB K
  refine frozen_of_strip ⟨F, hF, fun s hs => by rw [hFs s hs, seriesB_eq hs]⟩ ?_
  intro G hG hGs s h0 h1 hpos
  exact hR G ⟨hG, fun w hw => by rw [hGs w hw, seriesB_eq hw]⟩ s h0 h1 hpos

/-! ## Reader C -/

/-- frozen (at `Type`) ⇒ reading C, given the library's continuation. -/
theorem ERH_closes_C (H : CriticalLineExists) :
    type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{0} →
      type_of% @ReaderBigC.reading_erh := by
  intro hfz K _ _ F hF hFs z h0 h1 hpos
  exact strip_of_frozen H (hfz K) hF (fun w hw => by rw [hFs w hw, seriesC_eq hw]) h0 h1 hpos

/-- reading C (fields in `Type`) ⇒ frozen in every universe, given the library's continuation
(transport to the image of `K` in `ℂ`). -/
theorem C_implies_ERH (H : CriticalLineExists) :
    type_of% @ReaderBigC.reading_erh →
      type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} := by
  intro hC K _ _
  obtain ⟨L, _, _, hKL⟩ := exists_small K
  have hL : OAI.NumberTheory.ERH.ExtendedRiemannHypothesis L :=
    frozen_of_strip (exists_cont H L) fun G hG hGs s h0 h1 hpos =>
      hC L G hG (fun w hw => by rw [hGs w hw, seriesC_eq hw]) s h0 h1 hpos
  intro Z hZ s h0 h1 hs
  exact hL Z ⟨hZ.1, fun w hw => by rw [hZ.2 w hw, hKL]⟩ s h0 h1 hs

/-! ## Non-vacuity -/

/-- The frozen statement is not vacuous: given the library theorem, every number field has a
`Z` with `IsDedekindZeta K Z` (namely `g(s)/(s-1)`). -/
theorem ERH_premise_satisfiable (H : CriticalLineExists) (K : Type u) [Field K] [NumberField K] :
    ∃ Z : ℂ → ℂ, OAI.NumberTheory.ERH.IsDedekindZeta K Z := by
  obtain ⟨g, hg, heq⟩ := exists_g H K
  exact ⟨zOf g, zOf_isDedekindZeta hg heq⟩

/-- Reader C's universal claim is not vacuous: given the library theorem, every `K : Type` has a
meromorphic `F` equal to C's series on `Re s > 1`. -/
theorem C_premise_satisfiable (H : CriticalLineExists) (K : Type) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      ∀ s : ℂ, 1 < s.re → F s = ReaderBigC.dedekindSeries K s := by
  obtain ⟨F, hF, hFs⟩ := exists_cont H K
  exact ⟨F, hF, fun s hs => by rw [hFs s hs, seriesC_eq hs]⟩

end TargetO.BigERH

#print axioms TargetO.BigERH.ERH_closes_A
#print axioms TargetO.BigERH.A_implies_ERH
#print axioms TargetO.BigERH.ERH_closes_B
#print axioms TargetO.BigERH.B_implies_ERH
#print axioms TargetO.BigERH.ERH_closes_C
#print axioms TargetO.BigERH.C_implies_ERH
#print axioms TargetO.BigERH.ERH_premise_satisfiable
#print axioms TargetO.BigERH.C_premise_satisfiable
#print axioms TargetO.BigERH.seriesA_eq
#print axioms TargetO.BigERH.seriesB_eq
#print axioms TargetO.BigERH.seriesC_eq
#print axioms TargetO.BigERH.meromorphic_of_exists
