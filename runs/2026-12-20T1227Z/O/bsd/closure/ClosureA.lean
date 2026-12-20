import Mathlib
import Readings.BSDA
import Closure.BSDFactors
import OAI.NumberTheory.BSD.Statement
/-!
# O176, BSD: reader A's three claims from OpenAI's library statement `MainStatement` (run 2026-12-20T1227Z)

`OAI.NumberTheory.BSD.MainStatement` (proved in OpenAI's library as `OAI.NumberTheory.BSD.RADCOM.main`, on which the
frozen `weakBSD` rests): every elliptic curve `E` over `ℚ` has exactly one entire `L` equal on `Re s > 3/2` to the
Euler product over ALL primes of Mathlib's local factors, and for it `analyticOrderAt L 1 = rank E(ℚ)` (cardinal).
Reader A states BSD with the incomplete product over `p ∤ 2Δ` of an integral model and `N_p` counted by hand. Here
each claim of reader A is derived from `MainStatement` (an explicit hypothesis here; `ClosureAMain.lean` applies it
to `RADCOM.main`). The bridge: at `p ∤ 2Δ_W` the two local factors are equal (`localFactor_good`); the finitely many
other factors are entire in `s`, nonzero on `Re s > 3/2` and at `s = 1` (`Factors.lean`), so reader A's continuation
is `L · c` with `c` entire and `c 1 ≠ 0`.
-/
namespace BSDClosure
open WeierstrassCurve Polynomial OAI.NumberTheory Filter Topology

theorem cpow_one_sub_two_mul (q : ℕ) (hq : q ≠ 0) (s : ℂ) :
    (q : ℂ) ^ (1 - 2 * s) = q * ((q : ℂ) ^ (-s)) ^ 2 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hq', Complex.cpow_one, sq, ← Complex.cpow_add _ _ hq']
  congr 2; ring

/-- At a prime `q ∤ 2Δ_W`, OpenAI's local factor of `E` is reader A's Euler factor of the integral model `W`. -/
theorem localFactor_good (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (φ : VariableChange ℚ)
    (hW : φ • E = W.baseChange ℚ) (q : Nat.Primes) (hq : ¬ ((q : ℕ) : ℤ) ∣ 2 * W.Δ) (s : ℂ) :
    EllipticRank.localFactor E s q = ReaderBSDA.eulerFactorW W q s := by
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hq' : ¬ ((q : ℕ) : ℤ) ∣ W.Δ := fun h => hq (dvd_mul_of_dvd_right h 2)
  unfold EllipticRank.localFactor ReaderBSDA.eulerFactorW ReaderBSDA.apW
  simp only
  rw [localPolynomial_of_iso W q E φ hW hq', eval_quad, card_point_mod W q hq',
    cpow_one_sub_two_mul q q.2.ne_zero]
  push_cast; ring_nf

/-- The omitted primes of reader A: `q ∣ 2Δ_W`. -/
noncomputable def badSet (W : WeierstrassCurve ℤ) : Finset Nat.Primes :=
  (Nat.primeFactors (2 * W.Δ).natAbs).subtype Nat.Prime

theorem mem_badSet (W : WeierstrassCurve ℤ) (hW : W.Δ ≠ 0) (q : Nat.Primes) :
    q ∈ badSet W ↔ ((q : ℕ) : ℤ) ∣ 2 * W.Δ := by
  refine Iff.trans (Finset.mem_subtype (a := (q : Subtype Nat.Prime))) ?_
  rw [Nat.mem_primeFactors, Int.natCast_dvd]
  have h2 : (2 * W.Δ).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]; exact mul_ne_zero two_ne_zero hW
  exact ⟨fun h => h.2.1, fun h => ⟨q.2, h, h2⟩⟩

/-- OpenAI's local polynomial of `E` at `q`. -/
noncomputable def poly (E : WeierstrassCurve ℚ) (q : Nat.Primes) : ℤ[X] :=
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  localPolynomial ℤ_[(q : ℕ)] (E.baseChange ℚ_[(q : ℕ)])

theorem poly_shape (E : WeierstrassCurve ℚ) (q : Nat.Primes) :
    ∃ a b : ℤ, poly E q = 1 - C a * X + C b * X ^ 2 ∧ ((b = (q : ℕ) ∧ |a| ≤ (q : ℕ)) ∨ (b = 0 ∧ |a| ≤ 1)) := by
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  exact localPolynomial_shape (q : ℕ) _

theorem localFactor_eq_inv (E : WeierstrassCurve ℚ) (s : ℂ) (q : Nat.Primes) :
    EllipticRank.localFactor E s q = ((poly E q).eval₂ (Int.castRingHom ℂ) (((q : ℕ) : ℂ) ^ (-s)))⁻¹ := rfl

theorem eval_poly_ne_zero (E : WeierstrassCurve ℚ) (q : Nat.Primes) (s : ℂ) (hs : 3 / 2 < s.re) :
    (poly E q).eval₂ (Int.castRingHom ℂ) (((q : ℕ) : ℂ) ^ (-s)) ≠ 0 := by
  obtain ⟨a, b, hP, hab⟩ := poly_shape E q
  rw [hP]; exact eval_ne_zero_of_re _ q.2.two_le a b hab s hs

theorem eval_poly_one_ne_zero (E : WeierstrassCurve ℚ) (q : Nat.Primes) :
    (poly E q).eval₂ (Int.castRingHom ℂ) (((q : ℕ) : ℂ) ^ (-(1 : ℂ))) ≠ 0 := by
  obtain ⟨a, b, hP, hab⟩ := poly_shape E q
  rw [hP]; exact eval_one_ne_zero _ q.2.two_le a b hab

/-- The correction: the omitted factors' polynomials, `c(s) = ∏_{q ∣ 2Δ} P_q(q^{-s})`. -/
noncomputable def corr (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ) (s : ℂ) : ℂ :=
  ∏ q ∈ badSet W, (poly E q).eval₂ (Int.castRingHom ℂ) (((q : ℕ) : ℂ) ^ (-s))

theorem corr_differentiable (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ) : Differentiable ℂ (corr E W) := by
  unfold corr
  exact Differentiable.fun_finsetProd fun q _ => differentiable_eval_cpow _ (by exact_mod_cast q.2.ne_zero)

theorem corr_one_ne_zero (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ) : corr E W 1 ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q _ => eval_poly_one_ne_zero E q

theorem W_Δ_ne_zero (E : WeierstrassCurve ℚ) (hE : E.Δ ≠ 0) (W : WeierstrassCurve ℤ) (φ : VariableChange ℚ)
    (hW : φ • E = W.baseChange ℚ) : W.Δ ≠ 0 := by
  have h := congrArg WeierstrassCurve.Δ hW
  rw [variableChange_Δ, WeierstrassCurve.baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Units.ne_zero _)))

/-- Reader A's incomplete product converges to `L · c` on `Re s > 3/2`, for `L` OpenAI's L-function. -/
theorem hasProd_reader (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ) (φ : VariableChange ℚ)
    (hW : φ • E = W.baseChange ℚ) (hWΔ : W.Δ ≠ 0) (L : ℂ → ℂ) (hL : EllipticRank.IsLFunction E L)
    (s : ℂ) (hs : 3 / 2 < s.re) :
    HasProd (fun p : ReaderBSDA.GoodPrimesW W => ReaderBSDA.eulerFactorW W p.1 s) (L s * corr E W s) := by
  classical
  have hf := hL.2 s hs
  have hne : ∀ q ∈ badSet W, EllipticRank.localFactor E s q ≠ 0 := fun q _ => by
    rw [localFactor_eq_inv]; exact inv_ne_zero (eval_poly_ne_zero E q s hs)
  have h1 := hasProd_compl_div hf (badSet W) hne
  have hval : L s / ∏ q ∈ badSet W, EllipticRank.localFactor E s q = L s * corr E W s := by
    simp only [localFactor_eq_inv, Finset.prod_inv_distrib, div_inv_eq_mul, corr]
  rw [hval] at h1
  let e : ReaderBSDA.GoodPrimesW W ≃ {b : Nat.Primes // b ∉ badSet W} :=
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, fun h => p.2.2 ((mem_badSet W hWΔ _).1 h)⟩
      invFun := fun b => ⟨b.1.1, b.1.2, fun h => b.2 ((mem_badSet W hWΔ _).2 h)⟩
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have h2 := e.hasProd_iff.2 h1
  convert h2 using 1
  funext p
  exact (localFactor_good W E φ hW ⟨p.1, p.2.1⟩ p.2.2 s).symm

/-- **Reader A, item 3 (`reading_bsd_minimal_model`), from OpenAI's `MainStatement`.** -/
theorem closure_A_minimal_model (hmain : BSD.MainStatement) (E : WeierstrassCurve ℚ) (hE : E.Δ ≠ 0)
    (W : WeierstrassCurve ℤ) (φ : VariableChange ℚ) (hW : φ • E = W.baseChange ℚ) :
    (∃ Λ : ℂ → ℂ, ReaderBSDA.IsContinuationW W Λ) ∧
      ∀ Λ : ℂ → ℂ, ReaderBSDA.IsContinuationW W Λ →
        ∃ r : ℕ, Module.rank ℤ E.toAffine.Point = r ∧ ReaderBSDA.TaylorLeading Λ r := by
  haveI : E.IsElliptic := ⟨isUnit_iff_ne_zero.2 hE⟩
  have hWΔ := W_Δ_ne_zero E hE W φ hW
  obtain ⟨⟨L, hL, -⟩, hord⟩ := hmain E inferInstance
  obtain ⟨r, hr1, hr2⟩ := hord L hL
  have hΛ : ReaderBSDA.IsContinuationW W (fun s => L s * corr E W s) :=
    ⟨hL.1.mul (corr_differentiable E W), fun s hs => hasProd_reader E W φ hW hWΔ L hL s hs⟩
  refine ⟨⟨_, hΛ⟩, fun Λ' hΛ' => ⟨r, hr2, ?_⟩⟩
  have heq : Λ' = fun s => L s * corr E W s :=
    eq_of_eqOn_halfPlane hΛ'.1 hΛ.1 (3 / 2) fun s hs => (hΛ'.2 s hs).unique (hΛ.2 s hs)
  rw [ReaderBSDA.taylorLeading_iff (hΛ'.1.analyticAt 1), heq,
    analyticOrderAt_mul_of_ne_zero (hL.1.analyticAt 1) ((corr_differentiable E W).analyticAt 1)
      (corr_one_ne_zero E W), hr1]

end BSDClosure
