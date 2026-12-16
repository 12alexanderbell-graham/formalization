import Mathlib
import Readings.CurveB
import Closure.CurveAssemblyBSub
import Closure.CurveAbvEmbed

/-!
Closure for reader B's `reading_subspace_projective` (run 2026-12-16T1227Z, target O, curve
periods) against OpenAI's frozen statement
`OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace` (run 2026-12-16T1627Z).
-/

namespace TargetO.CurveProjB

open ReaderCurveB NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.CurvePeriods (FinitePrime primeBelow localDegree finiteAbs
  logHeight)

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

universe u

lemma iSup_rpow {n : ℕ} [NeZero n] (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) {r : ℝ} (hr : 0 ≤ r) :
    (⨆ j, f j ^ r) = (⨆ j, f j) ^ r := by
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := f)
  apply le_antisymm
  · exact ciSup_le fun j => Real.rpow_le_rpow (hf j) (le_ciSup (Set.finite_range f).bddAbove j) hr
  · rw [← hj0]
    exact le_ciSup (f := fun j => f j ^ r) (Set.finite_range _).bddAbove j0

lemma iSup_nonneg' {n : ℕ} (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) : 0 ≤ ⨆ j, f j :=
  Real.iSup_nonneg hf

section Lemmas

variable {K : Type} [Field K] [NumberField K]

lemma localDegree_pos (v : FinitePrime K) : 0 < localDegree v := by
  unfold localDegree
  exact Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

/-- The `(p)`-adic valuation of `ℚ` at a height one prime of `ℤ`. -/
lemma int_valuation_ratCast (v₀ : HeightOneSpectrum ℤ) (q : ℚ) (hq : q ≠ 0) :
    v₀.valuation ℚ q = WithZero.exp (-padicValRat (Ideal.absNorm v₀.asIdeal) q) := by
  set p := Ideal.absNorm v₀.asIdeal with hpdef
  have hspan : v₀.asIdeal = Ideal.span {(p : ℤ)} :=
    (Int.ideal_span_absNorm_eq_self v₀.asIdeal).symm
  have hint : ∀ r : ℤ, r ≠ 0 → v₀.intValuation r = WithZero.exp (-(padicValInt p r : ℤ)) := by
    intro r hr
    rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v₀ hr,
      padicValInt.of_ne_one_ne_zero]
    congr 3
    apply multiplicity_eq_of_emultiplicity_eq
    apply le_antisymm <;> rw [emultiplicity_le_emultiplicity_iff] <;> intro n hn
    · rw [hspan, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hn
      exact hn
    · rw [hspan, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
      exact hn
  conv_lhs => rw [← Rat.num_div_den q]
  have h1 : ((q.num : ℚ)) = algebraMap ℤ ℚ q.num := (eq_intCast _ _).symm
  have h2 : ((q.den : ℚ)) = algebraMap ℤ ℚ (q.den : ℤ) := by simp
  rw [map_div₀, h1, h2, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    hint _ (Rat.num_ne_zero.mpr hq), hint _ (by exact_mod_cast q.den_ne_zero), ← WithZero.exp_sub]
  congr 1
  simp only [padicValRat, padicValInt, Int.natAbs_natCast]
  ring

/-- A finite place of `K` restricted to `ℚ` is `|·|_p ^ (e f)`. -/
lemma finitePlace_ratCast (w : FinitePlace K) (q : ℚ) :
    w (q : K) = (padicNorm (primeBelow (FinitePlace.equivHeightOneSpectrum w)).val q : ℝ) ^
      (localDegree (FinitePlace.equivHeightOneSpectrum w) : ℝ) := by
  set v := FinitePlace.equivHeightOneSpectrum w with hv
  have hw : w = FinitePlace.equivHeightOneSpectrum.symm v := (Equiv.symm_apply_apply _ _).symm
  have hf := localDegree_pos v
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [Rat.cast_zero, map_zero, padicNorm.zero]
    rw [Real.zero_rpow (by exact_mod_cast hf.ne')]
  let P : Ideal ℤ := v.asIdeal.under ℤ
  have hPne : P ≠ ⊥ := Ideal.under_ne_bot ℤ v.ne_bot
  let v₀ : HeightOneSpectrum ℤ := ⟨P, inferInstance, hPne⟩
  have : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  have h1 := HeightOneSpectrum.valuation_liesOver K v₀ v (q : ℚ)
  rw [hw, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def, ← eq_ratCast (algebraMap ℚ K) q, ← h1,
    int_valuation_ratCast v₀ q hq,
    Ideal.ramificationIdx'_eq_ramificationIdx v₀.asIdeal v.asIdeal hPne, map_pow,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
    ← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal v.asIdeal,
    padicNorm.eq_zpow_of_nonzero hq]
  simp
  have hu : ∀ (m : ℤ) (h : WithZero.exp m ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = m :=
    fun m h => rfl
  rw [hu]
  change ((((Ideal.absNorm v₀.asIdeal : ℕ) : ℝ) ^ _) ^ _) ^ _ =
    ((((Ideal.absNorm v₀.asIdeal : ℕ) : ℝ) ^ _) ^ _)⁻¹
  simp only [localDegree, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
  congr 1
  have hp : padicValRat (Ideal.absNorm v₀.asIdeal) q = padicValRat ((primeBelow v : ℕ)) q := rfl
  push_cast
  rw [hp]
  ring

lemma finsum_sum_elim {α β : Type*} (f : α → ℝ) (g : β → ℝ) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) :
    ∑ᶠ v : α ⊕ β, Sum.elim f g v = ∑ᶠ a, f a + ∑ᶠ b, g b := by
  classical
  rw [finsum_eq_sum _ hf, finsum_eq_sum _ hg,
    finsum_eq_sum_of_support_subset (s := hf.toFinset.disjSum hg.toFinset)]
  · rw [Finset.sum_disjSum]
    rfl
  · intro v hv
    cases v <;> simpa using hv

lemma sup_mulSupport_finite {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    (Function.mulSupport fun w : FinitePlace K => ⨆ i, w (x i)).Finite := by
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : NeZero n := ⟨fun h => by subst h; exact Fin.elim0 i0⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    fun i hi => FinitePlace.hasFiniteMulSupport (K := K) hi) ?_
  intro w hw
  by_contra hc
  simp only [Set.mem_iUnion, Function.mem_mulSupport, Set.mem_setOf_eq, not_exists,
    not_not] at hc
  apply hw
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hi : x i = 0
    · rw [hi, map_zero]
      exact zero_le_one
    · exact (hc i hi).le
  · rw [← hc i0 hi0]
    exact le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove i0

/-- The frozen log height is the log of reader B's absolute multiplicative height. -/
lemma exp_logHeight {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) (r : ℝ) :
    Real.exp (-r * logHeight x) = absHeight K x ^ (-r) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hinf : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hi0) (le_ciSup (f := fun i => v (x i))
      (Set.finite_range _).bddAbove i0)
  have hfp : ∀ w : FinitePlace K, 0 < ⨆ i, w (x i) := fun w =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi0) (le_ciSup (f := fun i => w (x i))
      (Set.finite_range _).bddAbove i0)
  have hms := sup_mulSupport_finite x hx
  have hfprod : 0 < ∏ᶠ w : FinitePlace K, ⨆ i, w (x i) := by
    rw [finprod_eq_prod _ hms]
    exact Finset.prod_pos fun w _ => hfp w
  have hrel : 0 < relHeight K x :=
    mul_pos (Finset.prod_pos fun v _ => pow_pos (hinf v) _) hfprod
  have hH : 0 < absHeight K x := Real.rpow_pos_of_pos hrel _
  -- the log of the sup at finite places has finite support
  let Lg : FinitePlace K → ℝ := fun w => Real.log (⨆ i, w (x i))
  have hLg : (Function.support Lg).Finite := by
    refine hms.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [Lg, h1, Real.log_one]
  have hG : ∀ v : FinitePrime K, (localDegree v : ℝ) / Module.finrank ℚ K *
      Real.log (⨆ i, finiteAbs v (x i)) =
      1 / Module.finrank ℚ K * Lg (FinitePlace.equivHeightOneSpectrum.symm v) := by
    intro v
    have hf : (0 : ℝ) < localDegree v := by exact_mod_cast localDegree_pos v
    have h2 : (⨆ i, finiteAbs v (x i)) =
        (⨆ i, (FinitePlace.equivHeightOneSpectrum.symm v) (x i)) ^ (localDegree v : ℝ)⁻¹ := by
      unfold finiteAbs
      have : NeZero n := ⟨fun h => by subst h; exact Fin.elim0 i0⟩
      exact iSup_rpow _ (fun _ => (FinitePlace.equivHeightOneSpectrum.symm v).val.nonneg _)
        (inv_nonneg.mpr hf.le)
    rw [h2, Real.log_rpow (hfp _)]
    simp only [Lg]
    field_simp
  have hlog : logHeight x = Real.log (absHeight K x) := by
    unfold logHeight
    rw [finsum_sum_elim _ _ (Set.toFinite _)]
    · rw [finsum_congr hG, ← mul_finsum,
        finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := Lg),
        finsum_eq_sum_of_fintype]
      have hrel_eq : relHeight K x = (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) *
          ∏ᶠ w : FinitePlace K, ⨆ i, w (x i) := rfl
      rw [absHeight, Real.log_rpow hrel, hrel_eq, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hinf v) _).ne'
        hfprod.ne', Real.log_prod (fun v _ => (pow_pos (hinf v) _).ne'),
        Real.log_finprod hfp, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Real.log_pow]
        show (v.mult : ℝ) / Module.finrank ℚ K * Real.log (⨆ i, v (x i)) =
          1 / Module.finrank ℚ K * ((v.mult : ℝ) * Real.log (⨆ i, v (x i)))
        ring
    · have : (Function.support fun v : FinitePrime K => (localDegree v : ℝ) /
          Module.finrank ℚ K * Real.log (⨆ i, finiteAbs v (x i))) ⊆
          FinitePlace.equivHeightOneSpectrum.symm ⁻¹' Function.support Lg := by
        intro v hv
        rw [Function.mem_support, hG] at hv
        exact right_ne_zero_of_mul hv
      exact (hLg.preimage
        (FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)).subset this
  rw [hlog, Real.rpow_def_of_pos hH, mul_comm]

end Lemmas

/-- A positive power `a ^ (1/c)` of an absolute value on `ℚ̄` restricting to `|·|_p ^ c` on `ℚ`
is again an absolute value (`a` is non-archimedean, being bounded on `ℕ`). -/
lemma abv_rpow (p : ℕ) [Fact p.Prime] (a : AbsoluteValue Qbar ℝ) (c : ℝ) (hc0 : 0 < c)
    (ha : ∀ q : ℚ, a (q : Qbar) = (padicNorm p q : ℝ) ^ c) :
    ∃ b : AbsoluteValue Qbar ℝ, ∀ y, b y = a y ^ c⁻¹ := by
  have hnat : ∀ m : ℕ, ‖((m : WithAbs a))‖ ≤ 1 := fun m => by
    change a (m : Qbar) ≤ 1
    have := ha (m : ℚ)
    push_cast at this
    rw [this]
    exact Real.rpow_le_one (by exact_mod_cast padicNorm.nonneg _)
      (by exact_mod_cast padicNorm.of_nat m) hc0.le
  have hu : IsUltrametricDist (WithAbs a) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one hnat
  have hmax : ∀ x y : Qbar, a (x + y) ≤ max (a x) (a y) := fun x y =>
    IsUltrametricDist.norm_add_le_max (WithAbs.toAbs a x) (WithAbs.toAbs a y)
  have hr : 0 < c⁻¹ := inv_pos.mpr hc0
  refine ⟨{ toFun := fun y => a y ^ c⁻¹
            map_mul' := fun x y => by
              simp only [map_mul]
              exact Real.mul_rpow (a.nonneg x) (a.nonneg y)
            nonneg' := fun x => Real.rpow_nonneg (a.nonneg x) _
            eq_zero' := fun x => by
              rw [Real.rpow_eq_zero (a.nonneg x) hr.ne', a.eq_zero]
            add_le' := fun x y => by
              show a (x + y) ^ c⁻¹ ≤ a x ^ c⁻¹ + a y ^ c⁻¹
              calc a (x + y) ^ c⁻¹ ≤ (max (a x) (a y)) ^ c⁻¹ :=
                    Real.rpow_le_rpow (a.nonneg _) (hmax x y) hr.le
                _ ≤ a x ^ c⁻¹ + a y ^ c⁻¹ := by
                  rcases le_total (a x) (a y) with hxy | hxy
                  · rw [max_eq_right hxy]
                    linarith [Real.rpow_nonneg (a.nonneg x) c⁻¹]
                  · rw [max_eq_left hxy]
                    linarith [Real.rpow_nonneg (a.nonneg y) c⁻¹] }, fun y => rfl⟩

/-- Linear independence of the rows of a square matrix is preserved by a ring hom of fields. -/
lemma li_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (M : Fin n → Fin n → K) (h : LinearIndependent K M) :
    LinearIndependent L (Matrix.of fun i j => f (M i j)).row := by
  have h' : LinearIndependent K (Matrix.of M).row := h
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h' ⊢
  have : (Matrix.of fun i j => f (M i j)) = f.mapMatrix (Matrix.of M) := rfl
  rw [this, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero f).mpr h'.ne_zero)

/-- Universe gap (left open): the frozen `projective_subspace` quantifies over `K : Type` only
(its `FinitePrime`, `localDegree`, `finiteAbs`, `logHeight` are `Type`-only), while reader B's
`reading_subspace_projective` quantifies over `K : Type*`.  Reader B's reading for `K : Type u`
follows from the one for `K : Type` by transport along `e : K ≃+* ι(K) ⊆ ℚ̄` (infinite and finite
places, `mult`, `finrank`, heights and subspaces all transport along `e`).  Caveat: the
`InfinitePlace.embedding` chosen for `v'` on `ι(K)` may be the conjugate of `v.embedding ∘ e⁻¹`;
then the transported matrix is `conj (A v)`, so this route also uses that reader B's `F` is
closed under complex conjugation (true: conjugate the curve, path and forms), not proved here. -/
lemma reading_univ (h0 : type_of% @ReaderCurveB.reading_subspace_projective.{0}) :
    type_of% @ReaderCurveB.reading_subspace_projective.{u} := by
  sorry

theorem proj_closes_B0
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace) :
    type_of% @ReaderCurveB.reading_subspace_projective.{0} := by
  classical
  intro K _ _ n hn A hAF hAreal hAli Sf B hBli ι abv habv ε hε
  have : NeZero n := ⟨by omega⟩
  have hDpos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let S : Finset (FinitePrime K) := Sf.map (FinitePlace.equivHeightOneSpectrum (K := K)).toEmbedding
  have hmemS : ∀ v : S, (FinitePlace.equivHeightOneSpectrum (K := K)).symm v.val ∈ Sf := by
    intro v
    obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp v.2
    rw [← hwv, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact hw
  have hfpos : ∀ v : FinitePrime K, (0 : ℝ) < localDegree v := fun v => by
    exact_mod_cast localDegree_pos v
  have hemb : ∀ v : S, ∃ j : Qbar →+* PadicAlgCl (primeBelow v.val).val, ∀ y,
      ‖j y‖ = abv ((FinitePlace.equivHeightOneSpectrum (K := K)).symm v.val) y ^
        ((Module.finrank ℚ K : ℝ) / localDegree v.val) := by
    intro v
    have H : ∀ q : ℚ, abv ((FinitePlace.equivHeightOneSpectrum (K := K)).symm v.val) (q : Qbar) =
        (padicNorm (primeBelow v.val).val q : ℝ) ^
          ((localDegree v.val : ℝ) / Module.finrank ℚ K) := by
      intro q
      have := habv _ (hmemS v) (q : K)
      rw [map_ratCast] at this
      rw [this, finitePlace_ratCast, Equiv.apply_symm_apply,
        ← Real.rpow_mul (by exact_mod_cast padicNorm.nonneg q), mul_one_div]
    obtain ⟨b, hb⟩ := abv_rpow (primeBelow v.val).val _ _ (div_pos (hfpos _) hDpos) H
    obtain ⟨j, hj⟩ := TargetO.CurveAbvEmbed.abv_eq_norm_embedding _ b (fun q => by
      rw [hb, H q, ← Real.rpow_mul (by exact_mod_cast padicNorm.nonneg q),
        mul_inv_cancel₀ (div_pos (hfpos _) hDpos).ne', Real.rpow_one])
    exact ⟨j, fun y => by rw [hj, hb, inv_div]⟩
  choose j hj using hemb
  have hτ : ∀ (v : S) (x : K), ‖((j v).comp ι) x‖ = finiteAbs v.val x := by
    intro v x
    rw [RingHom.comp_apply, hj, habv _ (hmemS v)]
    unfold finiteAbs
    have h0 : 0 ≤ (FinitePlace.equivHeightOneSpectrum.symm v.val) x :=
      (FinitePlace.equivHeightOneSpectrum.symm v.val).val.nonneg x
    rw [← Real.rpow_mul h0]
    show _ = (FinitePlace.equivHeightOneSpectrum.symm v.val) x ^ _
    have hf := (hfpos v.val).ne'
    have hD := hDpos.ne'
    congr 1
    field_simp
  obtain ⟨U, hU, hx⟩ := h S (Fin n) (by simpa using hn) (fun v => v.embedding)
    (fun v => (j v).comp ι) (fun v x => v.norm_embedding_eq x) hτ A
    (fun v => Matrix.of fun i k => j v (B ((FinitePlace.equivHeightOneSpectrum (K := K)).symm v.val) i k))
    hAli (fun v => li_map (j v) _ (hBli _ (hmemS v)))
    (fun v i k => TargetO.CurveAssemblyBSub.F_le (hAF v i k))
    (fun v i k => ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).algHom (j v).toRatAlgHom))
    ε hε
  refine ⟨U, hU, fun x hx0 hlt => hx x hx0 ?_⟩
  rw [exp_logHeight x hx0, Fintype.card_fin]
  refine lt_of_eq_of_lt ?_ hlt
  congr 1
  · refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
    rw [Real.div_rpow (norm_nonneg _) (iSup_nonneg' _ fun _ => apply_nonneg _ _)]
    rfl
  · have hw0 : ∀ (w : FinitePlace K) (y : K), 0 ≤ w y := fun w y => w.val.nonneg y
    have hterm : ∀ v : S, (∏ i, (‖(Matrix.of fun i k => j v (B (FinitePlace.equivHeightOneSpectrum.symm v.val) i k)).mulVec
          (fun k => ((j v).comp ι) (x k)) i‖ / ⨆ k, finiteAbs v.val (x k)) ^
          ((localDegree v.val : ℝ) / Module.finrank ℚ K)) =
        ∏ i, abv (FinitePlace.equivHeightOneSpectrum.symm v.val) (∑ k, B (FinitePlace.equivHeightOneSpectrum.symm v.val) i k * ι (x k)) /
          (⨆ k, (FinitePlace.equivHeightOneSpectrum.symm v.val) (x k)) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
      intro v
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : (Matrix.of fun i k => j v (B (FinitePlace.equivHeightOneSpectrum.symm v.val) i k)).mulVec
          (fun k => ((j v).comp ι) (x k)) i = j v (∑ k, B (FinitePlace.equivHeightOneSpectrum.symm v.val) i k * ι (x k)) := by
        simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have h2 : (⨆ k, finiteAbs v.val (x k)) =
          (⨆ k, (FinitePlace.equivHeightOneSpectrum.symm v.val) (x k)) ^ (localDegree v.val : ℝ)⁻¹ := by
        unfold finiteAbs
        exact iSup_rpow _ (fun _ => hw0 _ _) (inv_nonneg.mpr (hfpos _).le)
      have hs := iSup_nonneg' _ fun k => hw0 (FinitePlace.equivHeightOneSpectrum.symm v.val) (x k)
      have ha := (abv (FinitePlace.equivHeightOneSpectrum.symm v.val)).nonneg (∑ k, B (FinitePlace.equivHeightOneSpectrum.symm v.val) i k * ι (x k))
      rw [h1, h2, hj, Real.div_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hs _),
        ← Real.rpow_mul ha, ← Real.rpow_mul hs]
      have hf := (hfpos v.val).ne'
      have hD := hDpos.ne'
      rw [show (Module.finrank ℚ K : ℝ) / localDegree v.val *
          (localDegree v.val / Module.finrank ℚ K) = 1 by field_simp,
        show (localDegree v.val : ℝ)⁻¹ * (localDegree v.val / Module.finrank ℚ K) =
          1 / Module.finrank ℚ K by field_simp, Real.rpow_one]
    rw [Finset.prod_congr rfl fun v _ => hterm v]
    rw [Finset.prod_coe_sort S (fun v => ∏ i, abv (FinitePlace.equivHeightOneSpectrum.symm v) (∑ k, B (FinitePlace.equivHeightOneSpectrum.symm v) i k * ι (x k)) /
      (⨆ k, (FinitePlace.equivHeightOneSpectrum.symm v) (x k)) ^ (1 / (Module.finrank ℚ K : ℝ)))]
    rw [Finset.prod_map]
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

theorem proj_closes_B (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace) :
    type_of% @ReaderCurveB.reading_subspace_projective :=
  reading_univ (proj_closes_B0 h)

end TargetO.CurveProjB

#print axioms TargetO.CurveProjB.proj_closes_B0
#print axioms TargetO.CurveProjB.proj_closes_B
