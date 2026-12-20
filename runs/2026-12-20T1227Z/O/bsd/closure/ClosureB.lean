import Mathlib
import Readings.BSDB
import Closure.BSDClosureAShort
/-!
# O176, BSD: reader B's rank claim (`reading_bsd_rank`) from OpenAI's `MainStatement` (run 2026-12-20T1227Z)

Reader B's data are reader A's up to presentation: the same curve, `disc_B = -disc_A` (same primes omitted),
`N_p` counted in `ZMod p` (equal to reader A's count, `Np_B_eq`), the continuation defined through `tprod` (equal to
the `HasProd` value where the product converges), and the leading term as `F = (s - 1)^r G`, `G 1 ≠ 0`.
So B's continuations are A's (`isContinuation_B_iff`), and `closure_A_rank` gives B's claim.
-/
namespace BSDClosure
open WeierstrassCurve Filter Topology

theorem Np_B_eq (a b : ℤ) (p : ℕ) [Fact p.Prime] : ReaderBSDB.Np a b p = ReaderBSDA.Np a b p := by
  rw [Np_eq_NpW, NpW_eq, ReaderBSDB.Np]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun xy => ?_)
  rw [Affine.equation_iff]
  simp [shortW]

theorem dvd_disc_B_iff (a b : ℤ) (p : ℕ) :
    (p : ℤ) ∣ 2 * ReaderBSDB.disc a b ↔ (p : ℤ) ∣ 2 * ReaderBSDA.disc a b := by
  have : 2 * ReaderBSDA.disc a b = -(2 * ReaderBSDB.disc a b) := by
    simp only [ReaderBSDA.disc, ReaderBSDB.disc]; ring
  rw [this, dvd_neg]

def goodEquivB (a b : ℤ) : ReaderBSDB.GoodPrimes a b ≃ ReaderBSDA.GoodPrimes a b :=
  Equiv.subtypeEquivRight fun n => and_congr_right fun _ => not_congr (dvd_disc_B_iff a b n)

theorem eulerFactor_B_eq (a b : ℤ) (p : ReaderBSDB.GoodPrimes a b) (s : ℂ) :
    ReaderBSDB.eulerFactor a b p.1 s = ReaderBSDA.eulerFactor a b p.1 s := by
  haveI : Fact p.1.Prime := ⟨p.2.1⟩
  unfold ReaderBSDB.eulerFactor ReaderBSDA.eulerFactor ReaderBSDB.ap ReaderBSDA.ap
  rw [Np_B_eq]

theorem hasProd_B_iff (a b : ℤ) (s v : ℂ) :
    HasProd (fun p : ReaderBSDB.GoodPrimes a b => ReaderBSDB.eulerFactor a b p.1 s) v ↔
      HasProd (fun p : ReaderBSDA.GoodPrimes a b => ReaderBSDA.eulerFactor a b p.1 s) v := by
  have : (fun p : ReaderBSDB.GoodPrimes a b => ReaderBSDB.eulerFactor a b p.1 s) =
      (fun p : ReaderBSDA.GoodPrimes a b => ReaderBSDA.eulerFactor a b p.1 s) ∘ goodEquivB a b :=
    funext fun p => eulerFactor_B_eq a b p s
  rw [this, Equiv.hasProd_iff]

theorem leadingTerm_iff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 1) (r : ℕ) :
    ReaderBSDB.LeadingTerm F r ↔ ReaderBSDA.TaylorLeading F r := by
  rw [ReaderBSDA.taylorLeading_iff hF, hF.analyticOrderAt_eq_natCast, ReaderBSDB.LeadingTerm]
  simp only [smul_eq_mul]

/-- **Reader B, `reading_bsd_rank`, from OpenAI's `MainStatement`.** -/
theorem closure_B_rank (hmain : OAI.NumberTheory.BSD.MainStatement) (a b : ℤ) (h : ReaderBSDB.disc a b ≠ 0) :
    (∃ F, ReaderBSDB.IsContinuation a b F) ∧
      ∀ F, ReaderBSDB.IsContinuation a b F →
        ∃ r : ℕ, ReaderBSDB.rank a b h = (r : Cardinal) ∧ ReaderBSDB.LeadingTerm F r := by
  have hA : ReaderBSDA.disc a b ≠ 0 := by
    intro h0; apply h; have : ReaderBSDB.disc a b = -ReaderBSDA.disc a b := by
      simp only [ReaderBSDA.disc, ReaderBSDB.disc]; ring
    rw [this, h0, neg_zero]
  obtain ⟨⟨Λ, hΛ⟩, hall⟩ := closure_A_rank hmain a b hA
  -- `Λ` is a continuation in B's sense
  have hB : ∀ s : ℂ, 3 / 2 < s.re → Λ s = ReaderBSDB.Lprod a b s := fun s hs =>
    (((hasProd_B_iff a b s (Λ s)).2 (hΛ.2 s hs)).tprod_eq).symm
  refine ⟨⟨Λ, hΛ.1, hB⟩, fun F hF => ?_⟩
  have heq : F = Λ := eq_of_eqOn_halfPlane hF.1 hΛ.1 (3 / 2) fun s hs => by rw [hF.2 s hs, hB s hs]
  subst heq
  obtain ⟨r, hr, hT⟩ := hall F hΛ
  exact ⟨r, hr, (leadingTerm_iff (hF.1.analyticAt 1) r).2 hT⟩

end BSDClosure
