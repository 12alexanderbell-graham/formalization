import Mathlib
import Closure.BSDClosureA
/-!
# O176, BSD: reader A's short-model claim (`reading_bsd_rank`) from OpenAI's `MainStatement`
(run 2026-12-20T1227Z)

The short model `y² = x³ + ax + b` over `ℤ` is an integral model of reader A's curve with `φ = 1`; its discriminant is
`16 · disc a b`, so its primes `p ∤ 2Δ` are reader A's `p ∤ 2 disc`, its `N_p` is reader A's, and reader A's
`IsContinuation a b` is `IsContinuationW` of the short model. Then `closure_A_minimal_model` applies.
-/
namespace BSDClosure
open WeierstrassCurve ReaderBSDA

def shortW (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, a, b⟩

theorem shortW_Δ (a b : ℤ) : (shortW a b).Δ = 16 * disc a b := by
  simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, disc]
  ring

theorem shortW_baseChange (a b : ℤ) : (shortW a b).baseChange ℚ = shortCurve a b := by
  simp only [shortW, shortCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  simp

theorem dvd_two_disc_iff (a b : ℤ) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ 2 * (shortW a b).Δ ↔ (p : ℤ) ∣ 2 * disc a b := by
  rw [shortW_Δ]
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  constructor
  · intro h
    have h' : (p : ℤ) ∣ 2 ^ 5 * disc a b := by
      have : (2 : ℤ) * (16 * disc a b) = 2 ^ 5 * disc a b := by ring
      rwa [this] at h
    rcases hpp.dvd_or_dvd h' with h2 | h2
    · exact dvd_mul_of_dvd_left (hpp.dvd_of_dvd_pow h2) _
    · exact dvd_mul_of_dvd_right h2 _
  · intro h
    have : (2 : ℤ) * (16 * disc a b) = 16 * (2 * disc a b) := by ring
    rw [this]; exact dvd_mul_of_dvd_right h _

theorem Np_eq_NpW (a b : ℤ) (p : ℕ) : Np a b p = NpW (shortW a b) p := by
  unfold Np NpW
  congr 1
  refine Finset.filter_congr fun xy _ => ?_
  simp only [shortW]
  ring_nf

theorem eulerFactor_eq (a b : ℤ) (p : ℕ) (s : ℂ) : eulerFactor a b p s = eulerFactorW (shortW a b) p s := by
  unfold eulerFactor eulerFactorW ap apW
  rw [Np_eq_NpW]

/-- Reader A's good primes are those of the short integral model. -/
def goodEquiv (a b : ℤ) : GoodPrimes a b ≃ GoodPrimesW (shortW a b) :=
  Equiv.subtypeEquivRight fun n => and_congr_right fun hp => not_congr (dvd_two_disc_iff a b n hp).symm

theorem hasProd_iff (a b : ℤ) (s v : ℂ) :
    HasProd (fun p : GoodPrimes a b => eulerFactor a b p.1 s) v ↔
      HasProd (fun p : GoodPrimesW (shortW a b) => eulerFactorW (shortW a b) p.1 s) v := by
  have : (fun p : GoodPrimes a b => eulerFactor a b p.1 s) =
      (fun p : GoodPrimesW (shortW a b) => eulerFactorW (shortW a b) p.1 s) ∘ goodEquiv a b :=
    funext fun p => eulerFactor_eq a b p.1 s
  rw [this, Equiv.hasProd_iff]

theorem isContinuation_iff (a b : ℤ) (Λ : ℂ → ℂ) :
    IsContinuation a b Λ ↔ IsContinuationW (shortW a b) Λ :=
  and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => hasProd_iff a b s (Λ s)

theorem shortCurve_Δ_ne_zero (a b : ℤ) (hΔ : disc a b ≠ 0) : (shortCurve a b).Δ ≠ 0 := by
  rw [shortCurve_Δ]; exact mul_ne_zero (by norm_num) (by exact_mod_cast hΔ)

/-- **Reader A, item 1 (`reading_bsd_rank`), from OpenAI's `MainStatement`.** -/
theorem closure_A_rank (hmain : OAI.NumberTheory.BSD.MainStatement) (a b : ℤ) (hΔ : disc a b ≠ 0) :
    (∃ Λ : ℂ → ℂ, IsContinuation a b Λ) ∧
      ∀ Λ : ℂ → ℂ, IsContinuation a b Λ →
        ∃ r : ℕ, rank a b = r ∧ TaylorLeading Λ r := by
  obtain ⟨h1, h2⟩ := closure_A_minimal_model hmain (shortCurve a b) (shortCurve_Δ_ne_zero a b hΔ) (shortW a b) 1
    (by rw [one_smul, shortW_baseChange])
  refine ⟨?_, fun Λ hΛ => h2 Λ ((isContinuation_iff a b Λ).1 hΛ)⟩
  obtain ⟨Λ, hΛ⟩ := h1
  exact ⟨Λ, (isContinuation_iff a b Λ).2 hΛ⟩

end BSDClosure
