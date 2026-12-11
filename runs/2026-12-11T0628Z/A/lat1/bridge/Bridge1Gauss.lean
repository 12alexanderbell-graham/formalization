import Closure.Bridge1Defs

/-! # A5 paper 1 (Part 1) bridges: the discrete Gaussian (writer W4, run 2026-12-11T0628Z)

`samples_A`, `samples_B`: Anthropic's frozen `Samples (gaussian G Σ c) ε (probOf p)` against reader A's `statDist` and
reader B's `tvd`. Parts: (iv) `g4_TV`, sets versus half the `ℓ¹` distance for two laws on one type; (i)
`g4_summable`, the Gaussian weights are summable over `ℤ^m` (rational positive definiteness gives a real quadratic
lower bound, compared with a product of one-dimensional theta sums); (ii) `g4_wA`, `g4_wB`, the readers' weights are
the frozen ones; (iii) `g4_inj`, `g4_dualA`, `g4_dualB`, `dualVector` is a bijection onto the readers' dual sets. -/

open QL QL.P01 Matrix

namespace Bridge1


lemma g4_posPart {α : Type*} (g : α → ℝ) (hg : Summable g) (h0 : ∑' x, g x = 0) :
    ∑' x, max (g x) 0 = (∑' x, |g x|) / 2 := by
  have hp : Summable (fun x => max (g x) 0) :=
    hg.abs.of_nonneg_of_le (fun x => le_max_right _ _) (fun x => max_le (le_abs_self _) (abs_nonneg _))
  have hn : Summable (fun x => max (-g x) 0) :=
    hg.abs.of_nonneg_of_le (fun x => le_max_right _ _) (fun x => max_le (neg_le_abs _) (abs_nonneg _))
  have e1 : ∑' x, g x = ∑' x, max (g x) 0 - ∑' x, max (-g x) 0 := by
    rw [← hp.tsum_sub hn]; congr 1; funext x; rw [max_zero_sub_max_neg_zero_eq_self]
  have e2 : ∑' x, |g x| = ∑' x, max (g x) 0 + ∑' x, max (-g x) 0 := by
    rw [← hp.tsum_add hn]; congr 1; funext x; rw [max_zero_add_max_neg_zero_eq_abs_self]
  linarith

lemma g4_realTV {α : Type*} (g : α → ℝ) (hg : Summable g) (h0 : ∑' x, g x = 0) (ε : ℝ) :
    (∀ S : Set α, |∑' x : S, g x| ≤ ε) ↔ (∑' x, |g x|) / 2 ≤ ε := by
  constructor
  · intro h
    have hS := h {x | 0 < g x}
    rw [tsum_subtype] at hS
    have : ({x | 0 < g x} : Set α).indicator g = fun x => max (g x) 0 := by
      funext x
      by_cases hx : 0 < g x
      · simp [Set.indicator, hx, hx.le]
      · simp [Set.indicator, hx, le_of_not_gt hx]
    rw [this, g4_posPart g hg h0] at hS
    exact (le_abs_self _).trans hS
  · intro h S
    rw [tsum_subtype]
    have hp : Summable (fun x => max (g x) 0) :=
      hg.abs.of_nonneg_of_le (fun x => le_max_right _ _) (fun x => max_le (le_abs_self _) (abs_nonneg _))
    have hn : Summable (fun x => max (-g x) 0) :=
      hg.abs.of_nonneg_of_le (fun x => le_max_right _ _) (fun x => max_le (neg_le_abs _) (abs_nonneg _))
    have hI := hg.indicator S
    have h1 : ∑' x, S.indicator g x ≤ ∑' x, max (g x) 0 :=
      Summable.tsum_le_tsum (fun x => by
        by_cases hx : x ∈ S <;> simp [Set.indicator, hx]) hI hp
    have h2 : ∑' x, -S.indicator g x ≤ ∑' x, max (-g x) 0 :=
      Summable.tsum_le_tsum (fun x => by
        by_cases hx : x ∈ S <;> simp [Set.indicator, hx]) hI.neg hn
    have h0' : ∑' x, -g x = 0 := by rw [tsum_neg, h0, neg_zero]
    have e3 := g4_posPart (fun x => -g x) hg.neg h0'
    simp only [abs_neg] at e3
    rw [g4_posPart g hg h0] at h1
    rw [e3, tsum_neg] at h2
    rw [abs_le]; constructor <;> linarith

open scoped ENNReal in
lemma g4_absE (a b : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    (ENNReal.ofReal a - ENNReal.ofReal b) + (ENNReal.ofReal b - ENNReal.ofReal a) = ENNReal.ofReal |a - b| := by
  rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, abs_of_nonpos (by linarith), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (p := b - a) (by linarith), add_zero, abs_of_nonneg (by linarith)]

open scoped ENNReal in
lemma g4_TV {α : Type*} (p : α → ℝ≥0∞) (hp : ∑' x, p x = 1) (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw : Summable w) (hW : 0 < ∑' x, w x) (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ S : Set α, |(∑' x : S, p x).toReal - (∑' x : S, w x) / ∑' x, w x| ≤ ε) ↔
      (∑' x, ((p x - ENNReal.ofReal (w x / ∑' y, w y)) + (ENNReal.ofReal (w x / ∑' y, w y) - p x))) / 2
        ≤ ENNReal.ofReal ε := by
  set W := ∑' y, w y with hWdef
  have hpt : ∀ x, p x ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (by rw [hp]; exact ENNReal.one_ne_top)
  have hps : Summable (fun x => (p x).toReal) := ENNReal.summable_toReal (by rw [hp]; exact ENNReal.one_ne_top)
  have hp1 : ∑' x, (p x).toReal = 1 := by rw [← ENNReal.tsum_toReal_eq hpt, hp]; rfl
  have hds : Summable (fun x => w x / W) := hw.div_const W
  set g : α → ℝ := fun x => (p x).toReal - w x / W with hg
  have hgs : Summable g := hps.sub hds
  have hg0 : ∑' x, g x = 0 := by
    rw [hg, hps.tsum_sub hds, tsum_div_const, hp1, div_self hW.ne', sub_self]
  have lhs : ∀ S : Set α, (∑' x : S, p x).toReal - (∑' x : S, w x) / W = ∑' x : S, g x := by
    intro S
    rw [ENNReal.tsum_toReal_eq (f := fun x : S => p x) (fun x => hpt x), ← tsum_div_const]
    exact ((hps.subtype S).tsum_sub (hds.subtype S)).symm
  have rhs : ∀ x, ((p x - ENNReal.ofReal (w x / W)) + (ENNReal.ofReal (w x / W) - p x)) = ENNReal.ofReal |g x| := by
    intro x
    conv_lhs => rw [← ENNReal.ofReal_toReal (hpt x)]
    exact g4_absE _ _ (div_nonneg (hw0 x) hW.le) ENNReal.toReal_nonneg
  simp_rw [lhs, rhs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => abs_nonneg _) hgs.abs,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hε]
  exact g4_realTV g hgs hg0 ε


/-! ## (i) Summability -/


lemma g4_castQuad {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (q : Fin m → ℚ) :
    (fun i => (q i : ℝ)) ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun i => (q i : ℝ)) = ((q ⬝ᵥ A *ᵥ q : ℚ) : ℝ) := by
  simp [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]

lemma g4_quad_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) (x : Fin m → ℝ) :
    (r • x) ⬝ᵥ M *ᵥ (r • x) = r ^ 2 * (x ⬝ᵥ M *ᵥ x) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- A rational positive definite matrix is positive definite over `ℝ`, with a uniform bound. -/
lemma g4_realPos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (hA : A.PosDef) (x : Fin m → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x := by
  set AR := A.map (Rat.cast : ℚ → ℝ)
  have hcont : Continuous fun x : Fin m → ℝ => x ⬝ᵥ AR *ᵥ x := by fun_prop
  have hdense : DenseRange (fun q : Fin m → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hnn : ∀ x : Fin m → ℝ, 0 ≤ x ⬝ᵥ AR *ᵥ x := by
    intro x
    refine hdense.induction_on (p := fun x => 0 ≤ x ⬝ᵥ AR *ᵥ x) x
      (isClosed_le continuous_const hcont) ?_
    intro q
    show 0 ≤ (fun i => (q i : ℝ)) ⬝ᵥ AR *ᵥ (fun i => (q i : ℝ))
    rw [g4_castQuad]
    have := hA.posSemidef.dotProduct_mulVec_nonneg q
    simp only [star_trivial] at this
    exact_mod_cast this
  have hherm : AR.IsHermitian := hA.isHermitian.map _ (fun _ => by simp)
  have hpsd : AR.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hherm (fun x => by
    simpa only [star_trivial] using hnn x)
  rcases (hnn x).lt_or_eq with h | h
  · exact h
  exfalso
  have hk : AR *ᵥ x = 0 := by
    rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial]; exact h.symm
  have hdetR : AR.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, hk⟩
  have hdet : A.det = 0 := by
    have : ((A.det : ℚ) : ℝ) = AR.det := (Rat.castHom ℝ).map_det A
    rw [hdetR] at this; exact_mod_cast this
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have := hA.dotProduct_mulVec_pos hv
  rw [hAv, dotProduct_zero] at this
  exact lt_irrefl _ this

lemma g4_realBound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (hA : A.PosDef) :
    ∃ μ > 0, ∀ x : Fin m → ℝ, μ * ‖x‖ ^ 2 ≤ x ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x := by
  set AR := A.map (Rat.cast : ℚ → ℝ)
  have hcont : Continuous fun x : Fin m → ℝ => x ⬝ᵥ AR *ᵥ x := by fun_prop
  by_cases hS : (Metric.sphere (0 : Fin m → ℝ) 1).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hS hcont.continuousOn
    have hx0ne : x0 ≠ 0 := by
      rintro rfl; simp at hx0
    refine ⟨_, g4_realPos A hA x0 hx0ne, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 : x0 ⬝ᵥ AR *ᵥ x0 ≤ (‖x‖⁻¹ • x) ⬝ᵥ AR *ᵥ (‖x‖⁻¹ • x) := hmin hu
    rw [g4_quad_smul] at h1
    have h2 : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ AR *ᵥ x)) = x ⬝ᵥ AR *ᵥ x := by
      field_simp
    calc x0 ⬝ᵥ AR *ᵥ x0 * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ AR *ᵥ x)) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ AR *ᵥ x := by rw [mul_comm]; exact h2
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    exfalso; apply hS
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']

lemma g4_sum1 (a : ℝ) (ha : 0 < a) : Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos ha Real.pi_pos) 0).congr (fun n => ?_)
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1; field_simp

lemma g4_sumProd (m : ℕ) (a : ℝ) (ha : 0 < a) :
    Summable (fun n : Fin m → ℤ => Real.exp (-a * ∑ i, ((n i : ℝ)) ^ 2)) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ => ℤ)).summable_iff]
    have := Summable.mul_of_nonneg (g4_sum1 a ha) ih (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
    refine this.congr (fun z => ?_)
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    rw [← Real.exp_add]; ring_nf

lemma g4_summable {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (hA : A.PosDef) (t : Fin m → ℚ) :
    Summable (fun n : Fin m → ℤ =>
      Real.exp (-Real.pi * ((((fun i => (n i : ℚ)) - t) ⬝ᵥ A *ᵥ ((fun i => (n i : ℚ)) - t) : ℚ) : ℝ))) := by
  obtain ⟨μ, hμ, hb⟩ := g4_realBound A hA
  set B := ‖(fun i => (t i : ℝ))‖
  set a := Real.pi * μ / (2 * (m + 1))
  have ha : 0 < a := by positivity
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((g4_sumProd m a ha).mul_left (Real.exp (Real.pi * μ * B ^ 2)))
  rw [← Real.exp_add, Real.exp_le_exp, ← g4_castQuad]
  set nr : Fin m → ℝ := fun i => (n i : ℝ)
  set x : Fin m → ℝ := fun i => ((((fun i => (n i : ℚ)) - t) i : ℚ) : ℝ)
  have hx : x = nr - fun i => (t i : ℝ) := by
    funext i; simp [x, nr]
  have h1 := hb x
  have h2 : ‖nr‖ ≤ ‖x‖ + B := by
    rw [hx]; calc ‖nr‖ = ‖(nr - fun i => (t i : ℝ)) + fun i => (t i : ℝ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h3 : ∑ i, (n i : ℝ) ^ 2 ≤ (m + 1) * ‖nr‖ ^ 2 := by
    have : ∀ i, (n i : ℝ) ^ 2 ≤ ‖nr‖ ^ 2 := by
      intro i
      have := norm_le_pi_norm nr i
      rw [Real.norm_eq_abs] at this
      calc (n i : ℝ) ^ 2 = |(n i : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖nr‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    calc ∑ i, (n i : ℝ) ^ 2 ≤ ∑ _i : Fin m, ‖nr‖ ^ 2 := Finset.sum_le_sum (fun i _ => this i)
      _ = m * ‖nr‖ ^ 2 := by simp
      _ ≤ (m + 1) * ‖nr‖ ^ 2 := by nlinarith [sq_nonneg ‖nr‖]
  have h4 : ‖nr‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * B ^ 2 := by
    nlinarith [norm_nonneg nr, norm_nonneg x, norm_nonneg (fun i => (t i : ℝ)), sq_nonneg (‖x‖ - B)]
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h5 : a * ∑ i, (n i : ℝ) ^ 2 ≤ Real.pi * μ * ‖x‖ ^ 2 + Real.pi * μ * B ^ 2 := by
    have : a * ∑ i, (n i : ℝ) ^ 2 ≤ a * ((m + 1) * ‖nr‖ ^ 2) := mul_le_mul_of_nonneg_left h3 ha.le
    have e : a * ((m + 1) * ‖nr‖ ^ 2) = Real.pi * μ / 2 * ‖nr‖ ^ 2 := by
      simp only [a]; field_simp
    rw [e] at this
    have hpμ : 0 < Real.pi * μ := by positivity
    nlinarith
  have h6 : Real.pi * μ * ‖x‖ ^ 2 ≤ Real.pi * (x ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ x) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  linarith


/-! ## (ii), (iii) Algebra -/


section
variable {m : ℕ} (G : Square m)

lemma g4_sym (hG : IsGramMatrix G) : (G.map (Int.cast : ℤ → ℚ))ᵀ = G.map Int.cast := by
  have h := (show (G.map (Int.cast : ℤ → ℚ)).PosDef from hG).1
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

lemma g4_unit (hG : IsGramMatrix G) : IsUnit (G.map (Int.cast : ℤ → ℚ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (show (G.map (Int.cast : ℤ → ℚ)).PosDef from hG).isUnit

lemma g4_invT (hG : IsGramMatrix G) (v : Fin m → ℚ) :
    (G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ v = v ᵥ* (G.map (Int.cast : ℤ → ℚ))⁻¹ := by
  rw [← vecMul_transpose, transpose_nonsing_inv, g4_sym G hG]

lemma g4_mulVec_eq (hG : IsGramMatrix G) (v : Fin m → ℚ) :
    (G.map (Int.cast : ℤ → ℚ)) *ᵥ v = v ᵥ* (G.map (Int.cast : ℤ → ℚ)) := by
  rw [← vecMul_transpose, g4_sym G hG]

lemma g4_D_iff (hG : IsGramMatrix G) (n : Fin m → ℤ) (y : Fin m → ℚ) :
    dualVector G n = y ↔ y ᵥ* (G.map (Int.cast : ℤ → ℚ)) = fun i => (n i : ℚ) := by
  constructor
  · rintro rfl
    unfold dualVector
    rw [g4_invT G hG, vecMul_vecMul, nonsing_inv_mul _ (g4_unit G hG), vecMul_one]
  · intro h
    unfold dualVector
    rw [g4_invT G hG, ← h, vecMul_vecMul, mul_nonsing_inv _ (g4_unit G hG), vecMul_one]

lemma g4_inj (hG : IsGramMatrix G) : Function.Injective (dualVector G) := by
  intro a b h
  have ha := (g4_D_iff G hG a (dualVector G b)).mp h
  have hb := (g4_D_iff G hG b (dualVector G b)).mp rfl
  rw [ha] at hb
  funext i
  exact_mod_cast congrFun hb i

lemma g4_bilA (y x : Fin m → ℚ) :
    ReaderLat1A.bil (ReaderLat1A.Gq G) y x = (y ᵥ* (G.map (Int.cast : ℤ → ℚ))) ⬝ᵥ x := by
  simp only [ReaderLat1A.bil, ReaderLat1A.Gq, vecMul, dotProduct, Finset.sum_mul, Matrix.map_apply]
  rw [Finset.sum_comm]

lemma g4_dualA (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    y ∈ ReaderLat1A.dualSet (ReaderLat1A.Gq G) ↔ ∃ n, dualVector G n = y := by
  constructor
  · intro hy
    have : ∀ i, ∃ z : ℤ, (y ᵥ* (G.map (Int.cast : ℤ → ℚ))) i = z := by
      intro i
      obtain ⟨z, hz⟩ := hy (ReaderLat1A.zq (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      refine ⟨z, ?_⟩
      rw [g4_bilA] at hz
      rw [← hz]
      have e : ReaderLat1A.zq (Pi.single i (1 : ℤ)) = Pi.single i 1 := by
        funext j; by_cases hj : j = i
        · subst hj; simp [ReaderLat1A.zq]
        · simp [ReaderLat1A.zq, hj]
      rw [e, dotProduct_single, mul_one]
    choose z hz using this
    exact ⟨z, (g4_D_iff G hG z y).mpr (funext hz)⟩
  · rintro ⟨n, rfl⟩ x ⟨v, rfl⟩
    refine ⟨n ⬝ᵥ v, ?_⟩
    rw [g4_bilA, (g4_D_iff G hG n _).mp rfl]
    simp [dotProduct, ReaderLat1A.zqHom, ReaderLat1A.zq]

lemma g4_dualB (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    ReaderLat1B.InDual G y ↔ ∃ n, dualVector G n = y := by
  have hmv : (ReaderLat1B.Gq G).mulVec y = y ᵥ* (G.map (Int.cast : ℤ → ℚ)) := g4_mulVec_eq G hG y
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, (g4_D_iff G hG z y).mpr (funext fun i => by rw [← hmv]; exact hz i)⟩
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, by rw [hmv, (g4_D_iff G hG n _).mp rfl]⟩

lemma g4_qform (hG : IsGramMatrix G) (Sigma : Square m ℚ) (c : Fin m → ℚ) (n : Fin m → ℤ) :
    form G (dualVector G n - c) (Sigma⁻¹ *ᵥ (dualVector G n - c)) =
      ((fun i => (n i : ℚ)) - (G.map (Int.cast : ℤ → ℚ)) *ᵥ c) ⬝ᵥ
        ((G.map (Int.cast : ℤ → ℚ)) * Sigma)⁻¹ *ᵥ ((fun i => (n i : ℚ)) - (G.map (Int.cast : ℤ → ℚ)) *ᵥ c) := by
  set Gq := G.map (Int.cast : ℤ → ℚ)
  set e := (fun i => (n i : ℚ)) - Gq *ᵥ c
  have he : dualVector G n - c = Gq⁻¹ *ᵥ e := by
    rw [mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ (g4_unit G hG), one_mulVec]; rfl
  rw [he]
  unfold form
  rw [dotProduct_mulVec, g4_invT G hG e, vecMul_vecMul, nonsing_inv_mul _ (g4_unit G hG), vecMul_one,
    ← g4_invT G hG e, mulVec_mulVec, Matrix.mul_inv_rev]

end

lemma g4_inv_map {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) :
    (S.map (Rat.cast : ℚ → ℝ))⁻¹ = (S⁻¹).map Rat.cast := by
  rw [inv_def, inv_def]
  have h1 : (S.map (Rat.cast : ℚ → ℝ)).adjugate = S.adjugate.map Rat.cast :=
    ((Rat.castHom ℝ).map_adjugate S).symm
  have h2 : (S.map (Rat.cast : ℚ → ℝ)).det = ((S.det : ℚ) : ℝ) := ((Rat.castHom ℝ).map_det S).symm
  rw [h1, h2, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  ext i j
  simp

lemma g4_wA {m : ℕ} (G : Square m) (Sigma : Square m ℚ) (c y : Fin m → ℚ) :
    ReaderLat1A.gWeight (ReaderLat1A.Gq G) Sigma c y =
      Real.exp (-Real.pi * ((form G (y - c) (Sigma⁻¹ *ᵥ (y - c)) : ℚ) : ℝ)) := by
  unfold ReaderLat1A.gWeight
  have hS : ReaderLat1A.toR Sigma = Sigma.map Rat.cast := rfl
  rw [hS, g4_inv_map]
  congr 2
  simp [ReaderLat1A.bilR, ReaderLat1A.toR, ReaderLat1A.qv, ReaderLat1A.Gq, form, dotProduct, mulVec,
    Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, mul_assoc]

lemma g4_wB {m : ℕ} (G : Square m) (Sigma : Square m ℚ) (c y : Fin m → ℚ) (hy : ReaderLat1B.InDual G y) :
    ReaderLat1B.gaussW G Sigma c y =
      Real.exp (-Real.pi * ((form G (y - c) (Sigma⁻¹ *ᵥ (y - c)) : ℚ) : ℝ)) := by
  unfold ReaderLat1B.gaussW ReaderLat1B.SigInv
  rw [if_pos hy, g4_inv_map]
  congr 2
  simp only []
  rw [← mulVec_mulVec]
  simp [ReaderLat1B.Gr, form, dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]


/-! ## The frozen side and the two readers -/

lemma g4_wsum {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ)
    (hS : (G.map Int.cast * Sigma).PosDef) (c : Fin m → ℚ) :
    Summable (fun n : Fin m → ℤ =>
      Real.exp (-Real.pi * ((form G (dualVector G n - c) (Sigma⁻¹ *ᵥ (dualVector G n - c)) : ℚ) : ℝ))) := by
  refine (g4_summable _ hS.inv ((G.map (Int.cast : ℤ → ℚ)) *ᵥ c)).congr (fun n => ?_)
  rw [g4_qform G hG]

lemma g4_frozen {m : ℕ} (G : Square m) (Sigma : Square m ℚ) (c : Fin m → ℚ) (ε : ℚ)
    (p : (Fin m → ℤ) → ENNReal) (hp : ∑' n, p n = 1) :
    Samples (gaussian G Sigma c) ε (probOf p) ↔
      ∀ S : Set (Fin m → ℤ), |(∑' x : S, p x).toReal -
        (∑' x : S, Real.exp (-Real.pi * ((form G (dualVector G x - c) (Sigma⁻¹ *ᵥ (dualVector G x - c)) : ℚ) : ℝ)))
          / ∑' x, Real.exp (-Real.pi * ((form G (dualVector G x - c) (Sigma⁻¹ *ᵥ (dualVector G x - c)) : ℚ) : ℝ))|
            ≤ (ε : ℝ) := by
  have h1 : probOf p Set.univ = 1 := by simp [probOf, tsum_univ, hp]
  simp only [Samples, h1, true_and]
  rfl

lemma g4_pushA {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (p : (Fin m → ℤ) → ENNReal) (n : Fin m → ℤ) :
    pushA G p (dualVector G n) = p n := by
  unfold pushA
  simp_rw [(g4_inj G hG).eq_iff]
  exact tsum_ite_eq n p

lemma g4_pushA0 {m : ℕ} (G : Square m) (p : (Fin m → ℤ) → ENNReal) (y : Fin m → ℚ)
    (hy : ∀ n, dualVector G n ≠ y) : pushA G p y = 0 := by
  unfold pushA
  simp [hy]

theorem samples_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ)
    (hS : (G.map Int.cast * Sigma).PosDef) (c : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε)
    (p : (Fin m → ℤ) → ENNReal) (hp : ∑' n, p n = 1) :
    Samples (gaussian G Sigma c) ε (probOf p) ↔
      ReaderLat1A.statDist (pushA G p) (ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c) ≤ ENNReal.ofReal ε := by
  have hinj := g4_inj G hG
  set w : (Fin m → ℤ) → ℝ := fun n =>
    Real.exp (-Real.pi * ((form G (dualVector G n - c) (Sigma⁻¹ *ᵥ (dualVector G n - c)) : ℚ) : ℝ)) with hwdef
  have hw0 : ∀ n, 0 ≤ w n := fun n => (Real.exp_pos _).le
  have hws : Summable w := g4_wsum G hG Sigma hS c
  have hW : 0 < ∑' n, w n := hws.tsum_pos hw0 0 (Real.exp_pos _)
  refine (g4_frozen G Sigma c ε p hp).trans
    ((g4_TV p hp w hw0 hws hW ε (by exact_mod_cast hε.le)).trans ?_)
  have hmass : ReaderLat1A.gMass (ReaderLat1A.Gq G) Sigma c = ENNReal.ofReal (∑' n, w n) := by
    classical
    unfold ReaderLat1A.gMass
    rw [← hinj.tsum_eq (f := fun y => if y ∈ ReaderLat1A.dualSet (ReaderLat1A.Gq G) then
      ENNReal.ofReal (ReaderLat1A.gWeight (ReaderLat1A.Gq G) Sigma c y) else 0)]
    · rw [ENNReal.ofReal_tsum_of_nonneg hw0 hws]
      congr 1; funext n
      rw [if_pos ((g4_dualA G hG _).mpr ⟨n, rfl⟩), g4_wA]
    · intro y hy
      by_contra hn
      apply hy
      have h2 : y ∉ ReaderLat1A.dualSet (ReaderLat1A.Gq G) := fun h => hn ((g4_dualA G hG y).mp h)
      simp only [if_neg h2]
  have hd : ∀ n, ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c (dualVector G n) =
      ENNReal.ofReal (w n / ∑' y, w y) := by
    intro n
    unfold ReaderLat1A.discGauss
    rw [if_pos ((g4_dualA G hG _).mpr ⟨n, rfl⟩), g4_wA, hmass, ENNReal.ofReal_div_of_pos hW]
  have hsum : ∑' y, ((pushA G p y - ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c y) +
      (ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c y - pushA G p y)) =
      ∑' n, ((p n - ENNReal.ofReal (w n / ∑' y, w y)) + (ENNReal.ofReal (w n / ∑' y, w y) - p n)) := by
    rw [← hinj.tsum_eq (f := fun y => (pushA G p y - ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c y) +
      (ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c y - pushA G p y))]
    · congr 1; funext n
      simp only [g4_pushA G hG p n, hd n]
    · intro y hy
      by_contra hn
      apply hy
      have h1 : ∀ n, dualVector G n ≠ y := fun n h => hn ⟨n, h⟩
      have h2 : y ∉ ReaderLat1A.dualSet (ReaderLat1A.Gq G) := fun h => hn ((g4_dualA G hG y).mp h)
      simp only [g4_pushA0 G p y h1, ReaderLat1A.discGauss, if_neg h2, tsub_zero, add_zero]
  unfold ReaderLat1A.statDist
  rw [hsum]

theorem samples_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ)
    (hS : (G.map Int.cast * Sigma).PosDef) (c : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε)
    (p : (Fin m → ℤ) → ENNReal) (hp : ∑' n, p n = 1) :
    Samples (gaussian G Sigma c) ε (probOf p) ↔
      ReaderLat1B.tvd (pushB G p) (ReaderLat1B.gaussLaw G Sigma c) ≤ ENNReal.ofReal ε := by
  have hinj := g4_inj G hG
  set w : (Fin m → ℤ) → ℝ := fun n =>
    Real.exp (-Real.pi * ((form G (dualVector G n - c) (Sigma⁻¹ *ᵥ (dualVector G n - c)) : ℚ) : ℝ)) with hwdef
  have hw0 : ∀ n, 0 ≤ w n := fun n => (Real.exp_pos _).le
  have hws : Summable w := g4_wsum G hG Sigma hS c
  have hW : 0 < ∑' n, w n := hws.tsum_pos hw0 0 (Real.exp_pos _)
  refine (g4_frozen G Sigma c ε p hp).trans
    ((g4_TV p hp w hw0 hws hW ε (by exact_mod_cast hε.le)).trans ?_)
  have hgw : ∀ n, ReaderLat1B.gaussW G Sigma c (dualVector G n) = w n := fun n =>
    g4_wB G Sigma c _ ((g4_dualB G hG _).mpr ⟨n, rfl⟩)
  have hgw0 : ∀ y, (∀ n, dualVector G n ≠ y) → ReaderLat1B.gaussW G Sigma c y = 0 := by
    intro y hy
    unfold ReaderLat1B.gaussW
    rw [if_neg (fun h => by obtain ⟨n, hn⟩ := (g4_dualB G hG y).mp h; exact hy n hn)]
  have hZ : ∑' z, ReaderLat1B.gaussW G Sigma c z = ∑' n, w n := by
    rw [← hinj.tsum_eq (f := ReaderLat1B.gaussW G Sigma c)]
    · simp only [hgw]
    · intro y hy
      by_contra hn
      exact hy (hgw0 y (fun n h => hn ⟨n, h⟩))
  have hsum : ∑' o, ((pushB G p o - ReaderLat1B.gaussLaw G Sigma c o) +
      (ReaderLat1B.gaussLaw G Sigma c o - pushB G p o)) =
      ∑' n, ((p n - ENNReal.ofReal (w n / ∑' y, w y)) + (ENNReal.ofReal (w n / ∑' y, w y) - p n)) := by
    rw [← (Option.some_injective _).tsum_eq (f := fun o => (pushB G p o - ReaderLat1B.gaussLaw G Sigma c o) +
      (ReaderLat1B.gaussLaw G Sigma c o - pushB G p o))]
    · rw [← hinj.tsum_eq (f := fun y => (pushB G p (some y) - ReaderLat1B.gaussLaw G Sigma c (some y)) +
        (ReaderLat1B.gaussLaw G Sigma c (some y) - pushB G p (some y)))]
      · congr 1; funext n
        simp only [pushB, ReaderLat1B.gaussLaw, g4_pushA G hG p n, hgw n, hZ]
      · intro y hy
        by_contra hn
        apply hy
        have h1 : ∀ n, dualVector G n ≠ y := fun n h => hn ⟨n, h⟩
        simp only [pushB, ReaderLat1B.gaussLaw, g4_pushA0 G p y h1, hgw0 y h1, zero_div,
          ENNReal.ofReal_zero, tsub_zero, add_zero]
    · intro o ho
      cases o with
      | none => exact absurd (by simp [pushB, ReaderLat1B.gaussLaw]) ho
      | some y => exact ⟨y, rfl⟩
  unfold ReaderLat1B.tvd
  rw [hsum]

end Bridge1

#print axioms Bridge1.samples_A
#print axioms Bridge1.samples_B
