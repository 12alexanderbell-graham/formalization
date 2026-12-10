import Readings.classicalon
import ComparatorChallenges.ClassicalON
import Closure.ClassicalON

/-! # Target O, family O80: Corollary 1.2 (first display, the limsup over boxes) of readers A, B, C (run 2026-12-10T0228Z).

Row O80 recorded "Corollary 1.2 (limsup over boxes) has no frozen statement" (minor coverage). It needs no new
mathematics: once `L ≥ max(|x₁|, |x₂|)`, both `0` and `x` lie in the box `Λ_L`, so Theorem 1.1's bound applies to every
term of the sequence after finitely many, which gives boundedness and the `limsup` bound. Readers A and C are closed
from OpenAI's frozen statement `OAI.ClassicalON.main` through run 2026-12-02T0428Z's closures (`closure_A`,
`closure_C`); reader B's corollary assumes Theorem 1.1's bound as a hypothesis and is proved outright. -/

open Filter

namespace TargetO.ClassicalONCor

/-- A real sequence whose absolute value is eventually at most `c`: bounded above, `limsup ≤ c`. -/
theorem abs_limsup_le {f : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ L in atTop, |f L| ≤ c) :
    IsBoundedUnder (· ≤ ·) atTop (fun L => |f L|) ∧ limsup (fun L => |f L|) atTop ≤ c :=
  ⟨isBoundedUnder_of_eventually_le h,
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun L => abs_nonneg (f L)) h⟩

/-- `x` lies in `[-L, L]²` once `L ≥ max(|x₁|, |x₂|)`. -/
theorem mem_box {x : ℤ × ℤ} {L : ℕ} (hL : max x.1.natAbs x.2.natAbs ≤ L) :
    -(L : ℤ) ≤ x.1 ∧ x.1 ≤ L ∧ -(L : ℤ) ≤ x.2 ∧ x.2 ≤ L := by
  have h1 : |x.1| ≤ (L : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (le_max_left _ _).trans hL
  have h2 : |x.2| ≤ (L : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (le_max_right _ _).trans hL
  exact ⟨(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_le.1 h2).1, (abs_le.1 h2).2⟩

theorem dist2_comm_A (x y : ℤ × ℤ) : ReaderA.dist2 x y = ReaderA.dist2 y x := by
  unfold ReaderA.dist2; congr 1; push_cast; ring

theorem dist2_comm_C (x y : ℤ × ℤ) : ReaderC.dist2 x y = ReaderC.dist2 y x := by
  unfold ReaderC.dist2; congr 1; push_cast; ring

theorem closure_A_cor (hF : type_of% @OAI.ClassicalON.main) : type_of% @ReaderA.reading_cor_limsup := by
  intro n hn β hβ
  obtain ⟨A, m, hm, hD⟩ := TargetO.ClassicalON.closure_A hF n hn β hβ
  refine ⟨A, m, hm, hD, fun x => abs_limsup_le ?_⟩
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with L hL
  obtain ⟨a1, a2, a3, a4⟩ := mem_box hL
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ (ReaderA.box L).V := by
    simp only [ReaderA.box, Finset.mem_product, Finset.mem_Icc]; omega
  have hx : x ∈ (ReaderA.box L).V := by
    simp only [ReaderA.box, Finset.mem_product, Finset.mem_Icc]; omega
  obtain ⟨hlo, hhi⟩ := hD (ReaderA.box L) (ReaderA.constStrength β) (fun _ _ => ⟨hβ.le, le_rfl⟩) _ h0 x hx
  rw [abs_of_nonneg hlo, dist2_comm_A]
  exact hhi

theorem closure_B_cor : type_of% @ReaderB.readingCorollary := by
  intro n hn β hβ A m h x
  refine abs_limsup_le ?_
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with L hL
  obtain ⟨a1, a2, a3, a4⟩ := mem_box hL
  have hmem : (0 : ℤ × ℤ) ∈ (ReaderB.box L).V ∧ x ∈ (ReaderB.box L).V := by
    simp only [ReaderB.box, Finset.mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero]; omega
  unfold ReaderB.boxCorr
  rw [dif_pos hmem]
  obtain ⟨hlo, hhi⟩ := h (ReaderB.box L) (fun _ => β) (fun _ _ => ⟨hβ.le, le_rfl⟩) ⟨0, hmem.1⟩ ⟨x, hmem.2⟩
  rw [abs_of_nonneg hlo]
  have hd : ReaderB.dist2 (0 : ℤ × ℤ) x = ReaderB.dist2 x 0 := by
    unfold ReaderB.dist2; congr 1; push_cast; ring
  simpa [hd] using hhi

theorem closure_C_cor (hF : type_of% @OAI.ClassicalON.main) : type_of% @ReaderC.reading_O80_cor12_limsup := by
  intro n hn β hβ
  obtain ⟨A, m, hm, hT⟩ := TargetO.ClassicalON.closure_C hF n hn β hβ
  refine ⟨A, m, hm, hT, fun G hG x => ?_⟩
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with L hL
  obtain ⟨a1, a2, a3, a4⟩ := mem_box hL
  have h0 : (0 : ReaderC.Z2) ∈ (G L).V := by
    rw [(hG L).1]; simp only [Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero]; omega
  have hx : x ∈ (G L).V := by
    rw [(hG L).1]; simp only [Finset.mem_product, Finset.mem_Icc]; omega
  obtain ⟨hlo, hhi⟩ := hT (G L) (fun _ => β) (fun _ _ => ⟨hβ.le, le_rfl⟩) 0 x h0 hx
  rw [abs_of_nonneg hlo]
  exact ENNReal.ofReal_le_ofReal hhi

end TargetO.ClassicalONCor

#print axioms TargetO.ClassicalONCor.closure_A_cor
#print axioms TargetO.ClassicalONCor.closure_B_cor
#print axioms TargetO.ClassicalONCor.closure_C_cor
