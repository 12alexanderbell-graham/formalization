import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Closure.BClosureA2
import Closure.BClosureB2
import Closure.DB2Basic
import Closure.DB2Cons
import Closure.DB2Coll
import Closure.DB2Renorm
import Closure.DB2Mass

/-!
# O160: reader B2's reading is equivalent to frozen′ (run 2026-12-09T1828Z)

As for reader A (`BClosureA2`): B2's solution descends to the torus by `repX`, and every field of
`AdmissibleGlobal` and `StrongEarly` holds; the converse reuses `readerB2_of_frozen`'s construction
with distinctness at the given `t ≥ 0`.
-/

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness

namespace ClosureBz.ClosureB2b

theorem admissibleGlobal_of {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hD : ReaderBzB2.DatumOK F₀) (hAd : ReaderBzB2.Admissible F₀ FB) :
    AdmissibleGlobal (fun z : Phase => F₀ (ClosureBz.Torus.repX z.1, z.2))
      (fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)) where
  datum := DB2Basic.datum hD
  spacetime_measurable := DB2Basic.spacetime_measurable hAd
  finite_each_time := DB2Basic.finite_each_time hAd
  initial := DB2Basic.initial hAd
  weak_continuity := DB2Basic.weak_continuity hAd
  uniform_moment := DB2Basic.uniform_moment hAd
  collision_fibers := DB2Coll.collision_fibers hAd
  gain_integrable := DB2Coll.gain_integrable hAd
  loss_integrable := DB2Coll.loss_integrable hAd
  renormalized_integrable := DB2Renorm.renormalized_integrable hAd
  renormalized_equation := DB2Renorm.renormalized_equation hAd
  local_mass_integrable := DB2Mass.local_mass_integrable hAd
  local_mass := DB2Mass.local_mass hD hAd
  momentum_conservation := DB2Cons.momentum_conservation hD hAd
  energy_inequality := DB2Cons.energy_inequality hD hAd
  entropy_inequality := DB2Cons.entropy_inequality hD hAd

theorem strongEarly_of {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) {T : ℝ} (hT : 0 < T) (hS : ReaderBzB2.StrongL1On FB T)
    (hGL : ReaderBzB2.GainLossInt FB T) :
    StrongEarly T (fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)) where
  positive_time := hT
  strong_continuity := DB2Cons.strong_cont hAd T hT hS
  gain_integrable := DB2Coll.early_gain_integrable hAd hGL
  loss_integrable := DB2Coll.early_loss_integrable hAd hGL

/-- **O160, reader B2 ⇒ frozen′.** -/
theorem frozenPrime_of_readerB2 : ClosureB2.ReaderB2Stmt → ClosureA2.FrozenPrime := by
  rintro ⟨F₀, hD, F₁, F₂, h1, h2, hd, T, hT, hs1, hs2, hg1, hg2⟩
  exact ⟨_, (DB2Basic.datum_clauses hD).2, _, _, T, admissibleGlobal_of hD h1,
    admissibleGlobal_of hD h2, strongEarly_of h1 hT hs1 hg1, strongEarly_of h2 hT hs2 hg2,
    DB2Cons.distinct' hd⟩

/-- **O160, frozen′ ⇒ reader B2.** -/
theorem readerB2_of_frozenPrime : ClosureA2.FrozenPrime → ClosureB2.ReaderB2Stmt := by
  rintro ⟨f₀, hb, F, G, T, hAF, hAG, hSF, hSG, t, ht, hne⟩
  obtain ⟨g₀, hgm, hg0, hgR, hgf⟩ := Pieces.datum_rep hAF.datum hb
  obtain ⟨Ft, hFm, hF0, hFe⟩ := Good.good_rep hAF
  obtain ⟨Gt, hGm, hG0, hGe⟩ := Good.good_rep hAG
  exact ⟨_, B2Head.datumOK hAF hgm hg0 hgR hgf, _, _,
    ClosureB2.admissibleB2_of hAF hFm hF0 hFe hgf, ClosureB2.admissibleB2_of hAG hGm hG0 hGe hgf,
    B2Head.distinct hFe hGe t ⟨t, ⟨ht, le_rfl⟩, hne⟩, T, hSF.positive_time,
    B2Head.strong hFm hFe T hSF, B2Head.strong hGm hGe T hSG,
    B2Coll.gainLossInt hAF hFm hF0 hFe T hSF, B2Coll.gainLossInt hAG hGm hG0 hGe T hSG⟩

/-- **O160: reader B2's reading is equivalent to frozen′** (as reader A's is). -/
theorem readerB2_iff_frozenPrime : ClosureB2.ReaderB2Stmt ↔ ClosureA2.FrozenPrime :=
  ⟨frozenPrime_of_readerB2, readerB2_of_frozenPrime⟩

/-- Summary: the two informative blind readings are equivalent to each other and to frozen′, and
the frozen statement implies all of them (and reader C's). -/
theorem summary :
    (ClosureA.ReaderAStmt ↔ ClosureA2.FrozenPrime) ∧ (ClosureB2.ReaderB2Stmt ↔ ClosureA2.FrozenPrime) ∧
      (ClosureC.FrozenStmt → ClosureA2.FrozenPrime) ∧ (ClosureC.FrozenStmt → ClosureC.ReaderCStmt) :=
  ⟨ClosureA2.readerA_iff_frozenPrime, readerB2_iff_frozenPrime, ClosureA2.frozenPrime_of_frozen,
    ClosureC.readerC_of_frozen⟩

end ClosureBz.ClosureB2b

#print axioms ClosureBz.ClosureB2b.readerB2_iff_frozenPrime
#print axioms ClosureBz.ClosureB2b.summary
