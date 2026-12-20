import Mathlib
import Closure.BSDClosureC
/-!
# O176, BSD: the readers' "L(C,1) = 0 ⇔ C(ℚ) infinite" claims from `MainStatement` and finiteness of torsion
(run 2026-12-20T1227Z)

`L(1) = 0 ⇔ rank ≥ 1` follows from `MainStatement` (order of vanishing = rank). `rank ≥ 1 ⇒ C(ℚ)` infinite needs
nothing more; `C(ℚ)` infinite ⇒ rank ≥ 1 needs the torsion subgroup of `E(ℚ)` to be finite (a theorem: reduction
modulo good primes, or Mordell–Weil), which neither Mathlib at the pin nor OpenAI's O-bsd build states (`.ilean`
search, see `ClosureC.lean`). It is the named hypothesis `TorsionFinite` here.
-/
namespace BSDClosure
open WeierstrassCurve Filter Topology

/-- `E(ℚ)_tors` is finite (named bridge, outside the frozen statement and the library). -/
def TorsionFinite : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Set.Finite {P : E.toAffine.Point | IsOfFinAddOrder P}

theorem rank_ne_zero_iff_infinite {M : Type} [AddCommGroup M] (hfin : Set.Finite {x : M | IsOfFinAddOrder x})
    (r : ℕ) (hr : Module.rank ℤ M = r) : r ≠ 0 ↔ Infinite M := by
  constructor
  · intro h0
    have hne : Module.rank ℤ M ≠ 0 := by rw [hr]; exact_mod_cast h0
    rw [Ne, rank_eq_zero_iff] at hne
    push_neg at hne
    obtain ⟨x, hx⟩ := hne
    refine Infinite.of_injective (fun n : ℤ => n • x) fun m n hmn => ?_
    by_contra hne'
    simp only at hmn
    have : (m - n) • x = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hmn
    exact hx (m - n) (sub_ne_zero.2 hne') this
  · intro hinf h0
    subst h0
    have hall : ∀ x : M, IsOfFinAddOrder x := by
      intro x
      have h0' : Module.rank ℤ M = 0 := by rw [hr]; simp
      obtain ⟨a, ha, hax⟩ := rank_eq_zero_iff.1 h0' x
      exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, ha, hax⟩
    have : Set.Finite (Set.univ : Set M) := by
      convert hfin using 1; ext x; simp [hall x]
    exact (Set.infinite_univ (α := M)) this

theorem order_eq_of_taylorLeading {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) {r : ℕ}
    (h : ReaderBSDA.TaylorLeading Λ r) : (Λ 1 = 0 ↔ r ≠ 0) := by
  rw [ReaderBSDA.taylorLeading_iff (hΛ.analyticAt 1)] at h
  have h1 := (hΛ.analyticAt 1).analyticOrderAt_eq_zero
  rw [h, Nat.cast_eq_zero] at h1
  rw [Ne, h1, not_not]

/-- **Reader A, `reading_bsd_weak`, from `MainStatement` and `TorsionFinite`.** -/
theorem closure_A_weak (hmain : OAI.NumberTheory.BSD.MainStatement) (hT : TorsionFinite) :
    type_of% @ReaderBSDA.reading_bsd_weak := by
  intro a b hΔ
  obtain ⟨hex, hall⟩ := closure_A_rank hmain a b hΔ
  refine ⟨hex, fun Λ hΛ => ?_⟩
  obtain ⟨r, hr, hT'⟩ := hall Λ hΛ
  haveI : (ReaderBSDA.shortCurve a b).IsElliptic := ⟨isUnit_iff_ne_zero.2 (shortCurve_Δ_ne_zero a b hΔ)⟩
  rw [order_eq_of_taylorLeading hΛ.1 hT']
  exact rank_ne_zero_iff_infinite (hT _) r hr

/-- **Reader B, `reading_bsd_weak`, from `MainStatement` and `TorsionFinite`.** -/
theorem closure_B_weak (hmain : OAI.NumberTheory.BSD.MainStatement) (hT : TorsionFinite) :
    type_of% @ReaderBSDB.reading_bsd_weak := by
  intro a b h
  obtain ⟨hex, hall⟩ := closure_B_rank hmain a b h
  refine ⟨hex, fun F hF => ?_⟩
  obtain ⟨r, hr, hL⟩ := hall F hF
  have hT' := (leadingTerm_iff (hF.1.analyticAt 1) r).1 hL
  haveI := ReaderBSDB.isElliptic_curve a b h
  rw [order_eq_of_taylorLeading hF.1 hT']
  exact rank_ne_zero_iff_infinite (hT _) r hr

/-- **Reader C, `reading_bsd_weak`, from `MainStatement`, `MordellWeilQuot` and `TorsionFinite`.** -/
theorem closure_C_weak (hmain : OAI.NumberTheory.BSD.MainStatement) (hMW : MordellWeilQuot) (hT : TorsionFinite) :
    type_of% @ReaderBSDC.reading_bsd_weak := by
  intro a b hE
  obtain ⟨hex, hall⟩ := closure_C_rank hmain hMW a b
  refine ⟨hex, fun F hF => ?_⟩
  obtain ⟨hfin, c, hc, g, hg, hev⟩ := hall F hF
  have hT' : ReaderBSDA.TaylorLeading F (ReaderBSDC.mwRank (ReaderBSDC.wmodel a b)) := ⟨c, hc, g, hg, hev⟩
  rw [order_eq_of_taylorLeading hF.1 hT']
  refine rank_ne_zero_iff_infinite (hT _) _ ?_
  rw [← rank_quot_torsion, ReaderBSDC.mwRank, Module.finrank_eq_rank]

end BSDClosure
