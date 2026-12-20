import Mathlib
import Readings.BSDC
import Closure.BSDClosureB
/-!
# O176, BSD: reader C's rank claim from OpenAI's `MainStatement` and Mordell–Weil for `E(ℚ)/E(ℚ)_tors`
(run 2026-12-20T1227Z)

Reader C's claim has one conjunct beyond BSD: `Module.Finite ℤ (C(ℚ) ⧸ torsion)` (finite generation, Mordell's
theorem, which the source states as known background, not as part of the conjecture). Neither Mathlib at the pin nor
OpenAI's O-bsd build states it (no module of the build that mentions `WeierstrassCurve.Affine.Point` mentions
`Module.Finite`, `AddGroup.FG`, `AddMonoid.FG` or `Submodule.torsion`; `.ilean` search). So it is a named hypothesis
`MordellWeilQuot` here. Everything else of reader C follows from `MainStatement`: the continuation is reader A's
(C's ordered partial products converge to the same value, `tendsto_partialL`), C's rank `finrank ℤ (E/tors)` equals
the cardinal rank (`mwRank_eq`, no finite generation needed: rank `E/tors` = rank `E` over the domain ℤ).
-/
namespace BSDClosure
open WeierstrassCurve Filter Topology

/-- Mordell–Weil for the torsion-free quotient (named bridge, outside the frozen statement and the library). -/
def MordellWeilQuot : Prop :=
  ∀ (a b : ℤ) [(ReaderBSDC.wmodel a b).IsElliptic],
    Module.Finite ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b) ⧸ Submodule.torsion ℤ (ReaderBSDC.CQ (ReaderBSDC.wmodel a b)))

theorem Np_C_eq (a b : ℤ) (p : ℕ) [Fact p.Prime] : ReaderBSDC.Np a b p = ReaderBSDA.Np a b p := by
  rw [← Np_B_eq]; rfl

theorem cubicDisc_eq (a b : ℤ) : ReaderBSDC.cubicDisc a b = ReaderBSDA.disc a b := by
  simp only [ReaderBSDC.cubicDisc, ReaderBSDA.disc]; ring

theorem eulerFactor_C_eq (a b : ℤ) (p : ℕ) (hp : p.Prime) (s : ℂ) :
    ReaderBSDC.eulerFactor a b p s = ReaderBSDA.eulerFactor a b p s := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold ReaderBSDC.eulerFactor ReaderBSDA.eulerFactor ReaderBSDC.apCoeff ReaderBSDA.ap
  rw [Np_C_eq]

/-- C's ordered partial products converge to the `HasProd` value of reader A's product. -/
theorem tendsto_partialL (a b : ℤ) (s v : ℂ)
    (h : HasProd (fun p : ReaderBSDA.GoodPrimes a b => ReaderBSDA.eulerFactor a b p.1 s) v) :
    Tendsto (fun N : ℕ => ReaderBSDC.partialL a b N s) atTop (𝓝 v) := by
  classical
  let P : ℕ → Prop := fun n => n.Prime ∧ ¬ ((n : ℤ) ∣ 2 * ReaderBSDA.disc a b)
  have h' : HasProd (fun n : ℕ => if P n then ReaderBSDA.eulerFactor a b n s else 1) v := by
    have hs : HasProd ((fun n : ℕ => ReaderBSDA.eulerFactor a b n s) ∘ ((↑) : {n | P n} → ℕ)) v := h
    rw [hasProd_subtype_iff_mulIndicator] at hs
    convert hs using 1
    funext n; simp [Set.mulIndicator, P]
  refine h'.tendsto_prod_nat.congr fun N => ?_
  rw [ReaderBSDC.partialL, Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ fun n hn => ?_
  · ext n; simp [ReaderBSDC.goodPrime, P, cubicDisc_eq]
  · simp only [Finset.mem_filter] at hn
    exact (eulerFactor_C_eq a b n hn.2.1 s).symm

theorem rank_quot_torsion (M : Type) [AddCommGroup M] :
    Module.rank ℤ (M ⧸ Submodule.torsion ℤ M) = Module.rank ℤ M := by
  have h := rank_quotient_add_rank_of_isDomain (R := ℤ) (Submodule.torsion ℤ M)
  have h0 : Module.rank ℤ (Submodule.torsion ℤ M) = 0 := by
    rw [rank_eq_zero_iff]
    rintro ⟨x, hx⟩
    obtain ⟨⟨c, hc⟩, hcx⟩ := (Submodule.mem_torsion_iff x).1 hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    ext; simpa using hcx
  rw [h0, add_zero] at h
  exact h

/-- **Reader C, `reading_bsd_rank`, from `MainStatement` and `MordellWeilQuot`.** -/
theorem closure_C_rank (hmain : OAI.NumberTheory.BSD.MainStatement) (hMW : MordellWeilQuot) :
    type_of% @ReaderBSDC.reading_bsd_rank := by
  intro a b hE
  have hA : ReaderBSDA.disc a b ≠ 0 := by
    intro h0
    have hΔ : (ReaderBSDA.shortCurve a b).Δ = 0 := by rw [ReaderBSDA.shortCurve_Δ, h0]; simp
    exact (hE.isUnit.ne_zero) (by simpa [ReaderBSDC.wmodel, ReaderBSDA.shortCurve] using hΔ)
  obtain ⟨⟨Λ, hΛ⟩, hall⟩ := closure_A_rank hmain a b hA
  refine ⟨⟨Λ, hΛ.1, fun s hs => tendsto_partialL a b s (Λ s) (hΛ.2 s hs)⟩, fun F hF => ⟨hMW a b, ?_⟩⟩
  have heq : F = Λ := eq_of_eqOn_halfPlane hF.1 hΛ.1 (3 / 2) fun s hs =>
    tendsto_nhds_unique (hF.2 s hs) (tendsto_partialL a b s (Λ s) (hΛ.2 s hs))
  subst heq
  obtain ⟨r, hr, c, hc, g, hg, hev⟩ := hall F hΛ
  have hmw : ReaderBSDC.mwRank (ReaderBSDC.wmodel a b) = r := by
    unfold ReaderBSDC.mwRank
    apply Module.finrank_eq_of_rank_eq
    rw [rank_quot_torsion]
    exact hr
  rw [hmw]
  exact ⟨c, hc, g, hg, hev⟩

end BSDClosure
