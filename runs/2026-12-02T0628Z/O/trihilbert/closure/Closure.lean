import Readings.trihilbert
import ComparatorChallenges.TriangularHilbert

/-! # Target O, family O90 (scope document 082): Theorem 1.1 of readers A, B, C, and the a.e. convergence and
measurability sentence of readers A and B, closed against the frozen statement
`OAI.TriangularHilbert.main_estimate` (run 2026-12-02T0628Z).

Links. At a frozen good point (integrable on the countable annuli `1/(n+2) < |t| < n+2`) every truncation with
`0 < ε < R` is absolutely convergent (`good_int`), so the readers' maximal functions (a supremum over `0 < ε < R`
in `[0, ∞]`; reader A puts `∞` where a truncation is not absolutely convergent, reader C writes `t⁻¹` for `1/t`)
equal the frozen supremum over `Endpoints` there, hence almost everywhere. The frozen `maximalNorm` is the
`L^{3/2}` norm written out (`eLpNorm_32`, using the frozen a.e. measurability), so each reader's norm of `B_*`
equals it.

Not closed (no frozen counterpart): reader C's `Measurable (B_*)` (the frozen statement and readers A, B have
`AEMeasurable`; for arbitrary representatives of `L^3` classes the pointwise supremum need not be measurable); the
Finite truncations lemma (continuity in `(ε, R)`, independence of representatives, the `2 log(R/ε)` bound); the joint
principal value; the scalar bound for `Λ_{ε,R}` and its principal value. -/

open OAI.TriangularHilbert MeasureTheory Filter
open scoped ENNReal NNReal

namespace TargetO.TriHilbert

theorem annulus_sub {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    ∃ n : ℕ, annulus ε R ⊆ annulus (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ε) R)
  refine ⟨n, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 : 1 / ε < (n : ℝ) + 2 := by linarith [le_max_left (1 / ε) R]
    have : 1 / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at h1
      linarith
    exact this.trans ht.1
  · have : R < (n : ℝ) + 2 := by linarith [le_max_right (1 / ε) R]
    exact ht.2.trans this

theorem good_int {F G : Plane → ℂ} {z : Plane} (h : GoodPoint F G z) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    IntegrableOn (integrand F G z) (annulus ε R) := by
  obtain ⟨n, hn⟩ := annulus_sub hε hR
  exact (h n).mono_set hn

/-- The frozen supremum, without the good-point guard. -/
noncomputable def S (F G : Plane → ℂ) (z : Plane) : ℝ≥0∞ :=
  ⨆ E : Endpoints, ENNReal.ofReal ‖truncation F G E z‖

theorem maximal_eq {F G : Plane → ℂ} {z : Plane} (h : GoodPoint F G z) : maximal F G z = S F G z := by
  unfold maximal
  rw [if_pos h]
  rfl

/-- A supremum over `0 < ε < R` equals the supremum over `Endpoints`. -/
theorem sup_eq (f : ℝ → ℝ → ℝ≥0∞) :
    (⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε ∧ ε < R), f ε R) = ⨆ E : Endpoints, f E.lower E.upper := by
  apply le_antisymm
  · exact iSup₂_le fun ε R => iSup_le fun h => le_iSup_of_le ⟨ε, R, h.1, h.2⟩ le_rfl
  · exact iSup_le fun E => le_iSup₂_of_le E.lower E.upper (le_iSup_of_le ⟨E.lower_pos, E.lower_lt_upper⟩ le_rfl)

theorem eLpNorm_32 (f : Plane → ℝ≥0∞) (hf : AEMeasurable f volume) (p : ℝ≥0∞) (hp : p.toReal = 3 / 2) :
    eLpNorm f p volume = (∫⁻ z, f z ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have hpt : p ≠ ⊤ := by intro h; rw [h] at hp; norm_num at hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable, hp]
  simp only [enorm_eq_self]
  norm_num

/-! ## The readers' maximal functions equal the frozen one almost everywhere -/

theorem bstarB (F G : Plane → ℂ) (z : Plane) : ReaderB.Bstar F G z = S F G z := by
  unfold ReaderB.Bstar S
  rw [sup_eq (fun ε R => ‖ReaderB.Btrunc ε R F G z‖ₑ)]
  congr 1
  funext E
  rw [ofReal_norm_eq_enorm]
  rfl

theorem bstarC (F G : Plane → ℂ) (z : Plane) : ReaderC.Bstar F G z = S F G z := by
  unfold ReaderC.Bstar S
  have : (⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R), ENNReal.ofReal ‖ReaderC.B ε R F G z‖) =
      ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε ∧ ε < R), ENNReal.ofReal ‖ReaderC.B ε R F G z‖ := by
    congr 1; funext ε; congr 1; funext R
    apply le_antisymm
    · exact iSup_le fun h1 => iSup_le fun h2 => le_iSup_of_le ⟨h1, h2⟩ le_rfl
    · exact iSup_le fun h => le_iSup_of_le h.1 (le_iSup_of_le h.2 le_rfl)
  rw [this, sup_eq (fun ε R => ENNReal.ofReal ‖ReaderC.B ε R F G z‖)]
  congr 1
  funext E
  congr 3
  unfold ReaderC.B truncation integrand
  congr 1
  funext t
  rw [div_eq_mul_inv]
  push_cast
  rfl

theorem bstarA {F G : Plane → ℂ} {z : Plane} (h : GoodPoint F G z) : ReaderA.Bstar F G z = S F G z := by
  unfold ReaderA.Bstar S
  rw [sup_eq (fun ε R => ReaderA.BtruncAbs ε R F G z)]
  congr 1
  funext E
  unfold ReaderA.BtruncAbs
  rw [if_pos (show ReaderA.AbsConv F G E.lower E.upper z from good_int h E.lower_pos E.lower_lt_upper),
    ofReal_norm_eq_enorm]
  rfl

/-! ## Closures -/

theorem closure_A (hF : type_of% @main_estimate) :
    (type_of% @ReaderA.reading_absConv_and_measurable) ∧ (type_of% @ReaderA.reading_thm_main) := by
  obtain ⟨C, hC⟩ := hF
  have key : ∀ F G : Plane → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      ReaderA.Bstar F G =ᵐ[volume] maximal F G := fun F G hF hG =>
    (hC F G hF hG).1.mono fun z hz => by rw [bstarA hz, maximal_eq hz]
  refine ⟨fun F G hF hG => ⟨?_, ?_⟩, ⟨C, fun F G hF hG => ?_⟩⟩
  · exact (hC F G hF hG).1.mono fun z hz ε R hε hR => good_int hz hε hR
  · exact (hC F G hF hG).2.1.congr (key F G hF hG).symm
  · obtain ⟨-, hm, hb⟩ := hC F G hF hG
    rw [eLpNorm_32 _ (hm.congr (key F G hF hG).symm) _ (by norm_num), lintegral_congr_ae
      ((key F G hF hG).mono fun z hz => by rw [hz])]
    exact hb

theorem closure_B (hF : type_of% @main_estimate) :
    (type_of% @ReaderB.readingBstarMeasurable) ∧ (type_of% @ReaderB.readingThm11) := by
  obtain ⟨C, hC⟩ := hF
  have key : ∀ F G : Plane → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      ReaderB.Bstar F G =ᵐ[volume] maximal F G := fun F G hF hG =>
    (hC F G hF hG).1.mono fun z hz => by rw [bstarB, maximal_eq hz]
  refine ⟨fun F G hF hG => (hC F G hF hG).2.1.congr (key F G hF hG).symm, ⟨C, fun F G hF hG => ?_⟩⟩
  obtain ⟨-, hm, hb⟩ := hC F G hF hG
  unfold ReaderB.p32
  rw [eLpNorm_32 _ (hm.congr (key F G hF hG).symm) _ (by rw [ENNReal.toReal_ofReal (by norm_num)]),
    lintegral_congr_ae ((key F G hF hG).mono fun z hz => by rw [hz])]
  exact hb

theorem closure_C (hF : type_of% @main_estimate) : type_of% @ReaderC.reading_trihilbert_thm1_1 := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun F G hF hG => ?_⟩
  obtain ⟨hg, -, hb⟩ := hC F G hF hG
  unfold ReaderC.lpNorm32
  rw [lintegral_congr_ae (hg.mono fun z hz => by rw [bstarC, ← maximal_eq hz])]
  exact hb

end TargetO.TriHilbert

#print axioms TargetO.TriHilbert.closure_A
#print axioms TargetO.TriHilbert.closure_B
#print axioms TargetO.TriHilbert.closure_C
