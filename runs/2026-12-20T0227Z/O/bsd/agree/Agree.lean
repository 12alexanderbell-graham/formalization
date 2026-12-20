import Readings.BSDA
import Readings.BSDB
import Readings.BSDC

/-!
# Agreement of the three BSD blind readings on their elementary parts (run 2026-12-20T0227Z)

Item 2 of the external-test protocol: every disagreement between readers that is a Lean fact is proved.
Here: the point counts `N_p` (A: residues `0 ≤ x, y < p` with a divisibility; B, C: `Nat.card` of solutions in
`ZMod p × ZMod p`) agree for every `p > 0`; the omitted primes agree; the Taylor forms of A and B agree.
-/

namespace TargetO.BSDAgree

open Filter Topology

/-- B's and C's point counts are literally the same expression. -/
theorem Np_B_eq_C (a b : ℤ) (p : ℕ) : ReaderBSDB.Np a b p = ReaderBSDC.Np a b p := rfl

/-- A's count (residues in `range p` and a divisibility) equals C's (`Nat.card` over `ZMod p`), for `p > 0`. -/
theorem Np_A_eq_C (a b : ℤ) (p : ℕ) [NeZero p] : ReaderBSDA.Np a b p = ReaderBSDC.Np a b p := by
  classical
  unfold ReaderBSDA.Np ReaderBSDC.Np
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun xy => ⟨((xy.1.1 : ZMod p), (xy.1.2 : ZMod p)), ?_⟩
      invFun := fun q => ⟨(q.1.1.val, q.1.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨⟨x, y⟩, hxy⟩ := xy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hxy.2
    push_cast at h
    linear_combination h
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    linear_combination q.2
  · rintro ⟨⟨x, y⟩, hxy⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
    ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt hxy.1.1, Nat.mod_eq_of_lt hxy.1.2]
  · rintro ⟨q, hq⟩
    ext <;> simp

/-- The omitted primes agree: `p ∣ 2Δ` for A's, B's and C's discriminants (they differ by sign only). -/
theorem disc_A (a b : ℤ) : ReaderBSDA.disc a b = - ReaderBSDB.disc a b := by
  simp [ReaderBSDA.disc, ReaderBSDB.disc]

theorem disc_C (a b : ℤ) : ReaderBSDC.cubicDisc a b = - ReaderBSDB.disc a b := by
  simp [ReaderBSDC.cubicDisc, ReaderBSDB.disc]; ring

theorem good_A_iff_B (a b : ℤ) (p : ℕ) :
    (p.Prime ∧ ¬ (p : ℤ) ∣ 2 * ReaderBSDA.disc a b) ↔ (p.Prime ∧ ¬ (p : ℤ) ∣ 2 * ReaderBSDB.disc a b) := by
  rw [disc_A, mul_neg, dvd_neg]

theorem good_C_iff_B (a b : ℤ) (p : ℕ) :
    ReaderBSDC.goodPrime a b p ↔ (p.Prime ∧ ¬ (p : ℤ) ∣ 2 * ReaderBSDB.disc a b) := by
  rw [ReaderBSDC.goodPrime, disc_C, mul_neg, dvd_neg]

/-- A's Taylor form and B's leading-term form agree for every function (no analyticity hypothesis). -/
theorem taylor_A_iff_B (F : ℂ → ℂ) (r : ℕ) : ReaderBSDA.TaylorLeading F r ↔ ReaderBSDB.LeadingTerm F r := by
  constructor
  · rintro ⟨c, hc, h, hh, hev⟩
    refine ⟨fun s => c + (s - 1) * h s, ?_, by simpa using hc, ?_⟩
    · exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hh)
    · filter_upwards [hev] with s hs
      rw [hs]; ring
  · rintro ⟨G, hG, hG1, hev⟩
    refine ⟨G 1, hG1, dslope G 1, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hG
      exact hp.has_fpower_series_dslope_fslope.analyticAt
    · filter_upwards [hev] with s hs
      have := sub_smul_dslope G 1 s
      rw [smul_eq_mul] at this
      rw [hs]
      linear_combination (-(s - 1) ^ r) * this

end TargetO.BSDAgree

#print axioms TargetO.BSDAgree.Np_A_eq_C
#print axioms TargetO.BSDAgree.good_A_iff_B
#print axioms TargetO.BSDAgree.good_C_iff_B
#print axioms TargetO.BSDAgree.taylor_A_iff_B
