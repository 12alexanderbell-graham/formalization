import Readings.liphilbert
import ComparatorChallenges.LipschitzHilbert

/-! # Target O, family O102 (scope document 083): reader A's truncated display of Theorem 1.1 closed against the
frozen statement `OAI.LipschitzHilbert.main` (run 2026-12-02T0828Z).

Links.
* **Truncation.** Reader A's set integral over `{t | ε < |t| ∧ |t| < a}` of `f(x − t v(x))/t` is the frozen
  `twoSidedTruncation` (interval integrals over `[−a, −ε]` and `[ε, a]` of `t⁻¹ • f(x − t v(x))`) for `0 < ε < a`:
  the set is the disjoint union of two open intervals, the integrand is continuous on their closures, and an
  interval integral over `Ioc` equals the one over `Ioo`.
* **`MemLp`.** Reader A also asks the truncation to be in L²; the frozen statement's bounded L² extension `T` agrees
  a.e. with the truncation on Schwartz functions, so the truncation is a.e. equal to an L² class.
* **Constants.** The frozen `C : ℝ≥0` with `0 < C`; reader A's `ENNReal.ofReal C` is `(C : ℝ≥0∞)`.
The principal-value display (readers A, B, C) and the scaled form (A, B) are not closed here. -/

open MeasureTheory Set OAI.LipschitzHilbert

namespace TargetO.LipHilbert

theorem set_split (ε a : ℝ) (hε : 0 < ε) :
    {t : ℝ | ε < |t| ∧ |t| < a} = Ioo (-a) (-ε) ∪ Ioo ε a := by
  ext t
  simp only [mem_setOf_eq, mem_union, mem_Ioo]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    constructor
    · intro h; right; exact h
    · rintro (h | h)
      · linarith [h.2]
      · exact h
  · rw [abs_of_neg ht]
    constructor
    · intro h; left; constructor <;> linarith [h.1, h.2]
    · rintro (h | h)
      · constructor <;> linarith [h.1, h.2]
      · linarith [h.1]

theorem kernel_cont (v : Plane → Plane) (hv : Continuous v) (f : SchwartzMap Plane ℂ) (x : Plane) (s : Set ℝ)
    (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (fun t : ℝ => f (x - t • v x) / (t : ℂ)) s := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (f.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
  · exact Complex.continuous_ofReal.continuousOn
  · intro t ht; exact_mod_cast hs t ht

theorem trunc_eq (v : Plane → Plane) (hv : Continuous v) (f : SchwartzMap Plane ℂ) (ε a : ℝ) (hε : 0 < ε)
    (hεa : ε < a) (x : Plane) :
    ReaderA.truncHilbert v a ε (f : Plane → ℂ) x = twoSidedTruncation v ε a f x := by
  have hK : ∀ t : ℝ, directionalKernel v f x t = f (x - t • v x) / (t : ℂ) := by
    intro t
    simp only [directionalKernel, sample, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hint1 : IntegrableOn (fun t : ℝ => f (x - t • v x) / (t : ℂ)) (Ioo (-a) (-ε)) volume :=
    ((kernel_cont v hv f x (Icc (-a) (-ε)) fun t ht => by linarith [ht.2]).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ => f (x - t • v x) / (t : ℂ)) (Ioo ε a) volume :=
    ((kernel_cont v hv f x (Icc ε a) fun t ht => by linarith [ht.1]).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  unfold ReaderA.truncHilbert twoSidedTruncation
  rw [set_split ε a hε, setIntegral_union ?_ measurableSet_Ioo hint1 hint2]
  · simp only [hK]
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hεa.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  · rw [Set.disjoint_left]
    rintro t ht1 ht2
    linarith [ht1.2, ht2.1]

theorem closure_A_truncated (hF : type_of% @main) : type_of% @ReaderA.reading_liphilbert_thm_1_1_truncated := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, hC, hS⟩ := hF
  refine ⟨a, C, ha0, ha1, C.2, fun v hvU hv1 => ?_⟩
  obtain ⟨h1, -, -, h4, -⟩ := hS v hv1 hvU.1
  intro f ε hε hεa
  have heq : ReaderA.truncHilbert v a ε (f : Plane → ℂ) = twoSidedTruncation v ε a f :=
    funext (trunc_eq v hv1.continuous f ε a hε hεa)
  rw [heq, ENNReal.ofReal_coe_nnreal]
  refine ⟨?_, h1 ε hε hεa f⟩
  obtain ⟨T, -, hT⟩ := h4 ε hε hεa
  exact (Lp.memLp (T (f.toLp 2 volume))).ae_eq (hT f)

end TargetO.LipHilbert

#print axioms TargetO.LipHilbert.closure_A_truncated
