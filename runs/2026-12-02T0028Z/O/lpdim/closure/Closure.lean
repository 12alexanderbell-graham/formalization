import Readings.lpdim
import ComparatorChallenges.SubpolynomialLp

/-! # Target O, family O70 (scope document 094): subpolynomial dimension reduction in `L_p`. Closures of the
three blind readings against the frozen comparator statement `OAI.SubpolynomialLp.source_main` at universe 0
(run 2026-12-02T0028Z).

Bridges: each reader's "d is admissible" is proved equivalent to the frozen `GoodDimension.{0}` (reader A: targets in
`PiLp`, norm by `PiLp.norm_eq_sum`; reader B: same `ℓ_p` formula, an extra instance binder; reader C: points of `L_p`
as functions with `MemLp` and distances as integrals, carried to `Lp` by `MemLp.toLp`); a least admissible `d` is
the frozen `dimension` (`Nat.sInf`); admissibility is monotone in `D`, so with the frozen lower bound at `D + 1`
no `d = 0` is admissible for `n ≥ 2`. Not closable from the frozen statement: reader A's `D = 1` limit and reader C's
existence theorem at `D = 1`, which assert that `d_p(n,1)` is attained for every `n ≥ 2`; the frozen statement asserts
it for `n ≥ 9` only (`validation/EXTERNAL_O.md`, row O70). -/

open MeasureTheory Filter Topology
open OAI.SubpolynomialLp

namespace TargetO.LpDim

abbrev Good (p : ℝ) (n : ℕ) (D : ℝ) (d : ℕ) : Prop := GoodDimension.{0} p n D d
noncomputable abbrev dim (p : ℝ) (n : ℕ) (D : ℝ) : ℕ := dimension.{0} p n D

abbrev Frozen := type_of% @source_main.{0}

theorem good_mono {p : ℝ} {n : ℕ} {D D' : ℝ} {d : ℕ} (h : Good p n D d) (hDD : D ≤ D') :
    Good p n D' d := by
  intro Ω mΩ μ x hx
  obtain ⟨y, s, hs, H⟩ := h Ω mΩ μ x hx
  refine ⟨y, s, hs, fun i j => ⟨(H i j).1, (H i j).2.trans ?_⟩⟩
  have hn0 : 0 ≤ ‖x i - x j‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have : 0 ≤ s * ‖x i - x j‖ := mul_nonneg hs.le hn0
  calc D * s * ‖x i - x j‖ = D * (s * ‖x i - x j‖) := by ring
    _ ≤ D' * (s * ‖x i - x j‖) := mul_le_mul_of_nonneg_right hDD this
    _ = D' * s * ‖x i - x j‖ := by ring

theorem dim_le {p : ℝ} {n : ℕ} {D : ℝ} {d : ℕ} (h : Good p n D d) : dim p n D ≤ d :=
  Nat.sInf_le h

/-- From the frozen statement: for `n ≥ 2` and `D ≥ 1`, `d = 0` is not admissible. -/
theorem not_good_zero (hF : Frozen) {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {n : ℕ} (hn : 2 ≤ n) {D : ℝ}
    (hD : 1 ≤ D) : ¬ Good p n D 0 := by
  intro h0
  obtain ⟨C, hC⟩ := (hF p hp hp2).1 (D + 1) (by linarith)
  have hlow := (hC n hn).2.1
  have h2 : dimension.{0} p n (D + 1) = 0 := Nat.le_zero.mp (dim_le (good_mono h0 (by linarith)))
  rw [h2] at hlow
  have hpos : 0 < Real.log (n : ℝ) / Real.log (1 + 2 * (D + 1)) := by
    apply div_pos
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    · exact Real.log_pos (by linarith)
  norm_num at hlow
  linarith

/-- A least admissible `d` is the frozen `dimension`. -/
theorem least_eq_dim {p : ℝ} {n : ℕ} {D : ℝ} {d : ℕ} (hd : Good p n D d)
    (hle : ∀ d', Good p n D d' → d ≤ d') : d = dim p n D := by
  have hm : Good p n D (dim p n D) := Nat.sInf_mem (s := {d' : ℕ | GoodDimension.{0} p n D d'}) ⟨d, hd⟩
  exact le_antisymm (hle _ hm) (dim_le hd)

/-! ## Reader A -/

theorem normA (p : ℝ) (hp : 1 < p) {d : ℕ} (y z : ReaderA.Ellp p d) :
    ‖y - z‖ = coordinateDistance p (fun a => y a) (fun a => z a) := by
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  rw [PiLp.norm_eq_sum (by rw [hpt]; linarith), hpt]
  simp [coordinateDistance, Real.norm_eq_abs]

theorem admA_iff (p : ℝ) (hp : 1 < p) (n : ℕ) (D : ℝ) (d : ℕ) :
    ReaderA.Admissible p n D d ↔ Good p n D d := by
  constructor
  · intro h Ω mΩ μ x hx
    obtain ⟨y, s, hs, H⟩ := @h Ω mΩ μ x hx
    refine ⟨fun i a => y i a, s, hs, fun i j => ?_⟩
    rw [← normA p hp]; exact H i j
  · intro h Ω _ μ x hx
    obtain ⟨y, s, hs, H⟩ := h Ω _ μ x hx
    refine ⟨fun i => WithLp.toLp _ (y i), s, hs, fun i j => ?_⟩
    rw [normA p hp]; exact H i j

theorem closure_A_bounds (hF : Frozen) : type_of% @ReaderA.readingMainBounds := by
  intro p hp hp2 D hD
  obtain ⟨C, hC⟩ := (hF p hp hp2).1 D hD
  refine ⟨C, fun n hn => ⟨fun d hd => (hC n hn).2.1.trans ?_,
    dim p n D, (admA_iff p hp n D _).2 (hC n hn).1, (hC n hn).2.2⟩⟩
  exact_mod_cast dim_le ((admA_iff p hp n D d).1 hd)

theorem closure_A_exact (hF : Frozen) : type_of% @ReaderA.readingExactBounds := by
  intro p hp hp2 n hn
  have h := (hF p hp hp2).2.1 n hn
  exact ⟨fun d hd => h.2.1.trans (dim_le ((admA_iff p hp n 1 d).1 hd)),
    dim p n 1, (admA_iff p hp n 1 _).2 h.1, h.2.2⟩

theorem closure_A_limitGt (hF : Frozen) : type_of% @ReaderA.readingLimitGt := by
  intro p hp hp2 D hD
  obtain ⟨C, hC⟩ := (hF p hp hp2).1 D hD
  refine ⟨fun n => dim p n D, fun n hn => ⟨⟨(admA_iff p hp n D _).2 (hC n hn).1,
      fun d hd => dim_le ((admA_iff p hp n D d).1 hd)⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (dim p n D) with h0 | h0
    · exact absurd (h0 ▸ (hC n hn).1) (not_good_zero hF hp hp2 hn hD.le)
    · exact h0
  · have := (hF p hp hp2).2.2 D hD.le
    rwa [if_pos hD] at this

/-! ## Reader B -/

theorem embB_iff (p : ℝ) (hp : 1 < p) (n : ℕ) (D : ℝ) (d : ℕ) :
    ReaderB.Embeds p D n d ↔ Good p n D d := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [ENNReal.one_le_ofReal]; linarith⟩
  constructor
  · intro h Ω mΩ μ x hx
    exact @h Ω mΩ μ hfact x hx
  · intro h Ω _ μ _ x hx
    exact h Ω _ μ x hx

theorem closure_B_bounds (hF : Frozen) : type_of% @ReaderB.readingBoundsD := by
  intro p hp hp2 D hD
  obtain ⟨C, hC⟩ := (hF p hp hp2).1 D hD
  refine ⟨C, fun n hn => ⟨fun d hd => (hC n hn).2.1.trans ?_,
    dim p n D, (embB_iff p hp n D _).2 (hC n hn).1, (hC n hn).2.2⟩⟩
  exact_mod_cast dim_le ((embB_iff p hp n D d).1 hd)

theorem closure_B_exact (hF : Frozen) : type_of% @ReaderB.readingExact := by
  intro p hp hp2 n hn
  have h := (hF p hp hp2).2.1 n hn
  have hfl : ⌊((n : ℝ) - 1) / 4⌋₊ = (n - 1) / 4 := by
    rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp]
    exact Nat.floor_div_eq_div (n - 1) 4
  refine ⟨fun d hd => ?_, dim p n 1, (embB_iff p hp n 1 _).2 h.1, h.2.2⟩
  rw [hfl]
  exact_mod_cast h.2.1.trans (dim_le ((embB_iff p hp n 1 d).1 hd))

theorem closure_B_limit (hF : Frozen) : type_of% @ReaderB.readingLimit := by
  intro p hp hp2 D hD dd hdd
  have heq : ∀ n, 2 ≤ n → dd n = dim p n D := fun n hn =>
    least_eq_dim ((embB_iff p hp n D _).1 (hdd n hn).1)
      (fun d' h' => (hdd n hn).2 ((embB_iff p hp n D d').2 h'))
  refine ⟨fun n hn => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (dd n) with h0 | h0
    · exact absurd ((embB_iff p hp n D _).1 (h0 ▸ (hdd n hn).1)) (not_good_zero hF hp hp2 hn hD)
    · exact h0
  · have hT := (hF p hp hp2).2.2 D hD
    have htarget : (if 1 < D then (0 : ℝ) else 2) = (if D = 1 then (2 : ℝ) else 0) := by
      by_cases h1 : D = 1
      · subst h1; simp
      · rw [if_pos (lt_of_le_of_ne hD (Ne.symm h1)), if_neg h1]
    rw [htarget] at hT
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [heq n hn]

/-! ## Reader C -/

theorem lpDist_eq (p : ℝ) (hp : 1 < p) {α : Type} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ReaderC.lpDist p μ f g = ‖hf.toLp f - hg.toLp g‖ := by
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  rw [← MemLp.toLp_sub, Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top (hf.sub hg),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _), hpt]
  simp [ReaderC.lpDist, ReaderC.lpNorm, Real.norm_eq_abs, one_div]

theorem embC_iff (p : ℝ) (hp : 1 < p) (n : ℕ) (D : ℝ) (d : ℕ) :
    ReaderC.HasEmbeddingDim p D n d ↔ Good p n D d := by
  haveI hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [ENNReal.one_le_ofReal]; linarith⟩
  constructor
  · intro h Ω mΩ μ X hX
    have hm : ∀ i, MemLp (X i : Ω → ℝ) (ENNReal.ofReal p) μ := fun i => Lp.memLp (X i)
    have hd : ∀ i j, ReaderC.lpDist p μ (X i) (X j) = ‖X i - X j‖ := fun i j => by
      rw [lpDist_eq p hp μ (hm i) (hm j), Lp.toLp_coeFn, Lp.toLp_coeFn]
    obtain ⟨s, hs, y, H⟩ := @h Ω mΩ μ (fun i => (X i : Ω → ℝ)) hm (fun i j hij => by
      rw [hd]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hij)))
    refine ⟨y, s, hs, fun i j => ?_⟩
    have := H i j
    rw [hd] at this
    exact this
  · intro h α _ μ x hx hpos
    let X : Fin n → Lp ℝ (ENNReal.ofReal p) μ := fun i => (hx i).toLp (x i)
    have hd : ∀ i j, ReaderC.lpDist p μ (x i) (x j) = ‖X i - X j‖ := fun i j => lpDist_eq p hp μ (hx i) (hx j)
    have hX : Function.Injective X := by
      intro i j hij
      by_contra hne
      have := hpos i j hne
      rw [hd, hij, sub_self, norm_zero] at this
      exact lt_irrefl _ this
    obtain ⟨y, s, hs, H⟩ := h α _ μ X hX
    refine ⟨s, hs, y, fun i j => ?_⟩
    rw [hd]
    exact H i j

theorem isDpC_iff (p : ℝ) (hp : 1 < p) (n : ℕ) (D : ℝ) (d : ℕ) :
    ReaderC.IsDp p D n d ↔ Good p n D d ∧ d = dim p n D := by
  constructor
  · rintro ⟨hd, hle⟩
    have hg := (embC_iff p hp n D d).1 hd
    exact ⟨hg, least_eq_dim hg (fun d' h' => hle d' ((embC_iff p hp n D d').2 h'))⟩
  · rintro ⟨hg, rfl⟩
    exact ⟨(embC_iff p hp n D _).2 hg, fun d' h' => dim_le ((embC_iff p hp n D d').1 h')⟩

theorem closure_C_bounds (hF : Frozen) : type_of% @ReaderC.reading_lpdim_thm1_bounds := by
  intro p D hp hp2 hD
  obtain ⟨C, hC⟩ := (hF p hp hp2).1 D hD
  refine ⟨C, fun n hn d hd => ?_⟩
  obtain ⟨-, rfl⟩ := (isDpC_iff p hp n D d).1 hd
  exact ⟨(hC n hn).2.1, (hC n hn).2.2⟩

theorem closure_C_exact (hF : Frozen) : type_of% @ReaderC.reading_lpdim_exact := by
  intro p hp hp2 n hn d hd
  obtain ⟨-, rfl⟩ := (isDpC_iff p hp n 1 d).1 hd
  exact ⟨((hF p hp hp2).2.1 n hn).2.1, ((hF p hp hp2).2.1 n hn).2.2⟩

theorem closure_C_limit (hF : Frozen) : type_of% @ReaderC.reading_lpdim_limit := by
  intro p hp hp2 D hD dfun hdfun
  refine ((hF p hp hp2).2.2 D hD).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [((isDpC_iff p hp n D _).1 (hdfun n hn)).2]

/-- Reader C's existence theorem where the frozen statement gives it: `D > 1`, or `D = 1` and `n ≥ 9`. -/
theorem closure_C_exists_partial (hF : Frozen) (p D : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (hD : 1 ≤ D) (n : ℕ)
    (hn : 2 ≤ n) (h9 : 1 < D ∨ 9 ≤ n) : ∃ d : ℕ, ReaderC.IsDp p D n d := by
  refine ⟨dim p n D, (isDpC_iff p hp n D _).2 ⟨?_, rfl⟩⟩
  rcases h9 with h | h
  · obtain ⟨C, hC⟩ := (hF p hp hp2).1 D h
    exact (hC n hn).1
  · have hD1 : D = 1 ∨ 1 < D := by rcases eq_or_lt_of_le hD with h' | h' <;> [left; right] <;> linarith
    rcases hD1 with rfl | h'
    · exact ((hF p hp hp2).2.1 n h).1
    · obtain ⟨C, hC⟩ := (hF p hp hp2).1 D h'
      exact (hC n hn).1

end TargetO.LpDim

#print axioms TargetO.LpDim.closure_A_bounds
#print axioms TargetO.LpDim.closure_A_exact
#print axioms TargetO.LpDim.closure_A_limitGt
#print axioms TargetO.LpDim.closure_B_bounds
#print axioms TargetO.LpDim.closure_B_exact
#print axioms TargetO.LpDim.closure_B_limit
#print axioms TargetO.LpDim.closure_C_bounds
#print axioms TargetO.LpDim.closure_C_exact
#print axioms TargetO.LpDim.closure_C_limit
#print axioms TargetO.LpDim.closure_C_exists_partial
