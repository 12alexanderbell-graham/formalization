import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinFock

/-! # Target O, Laughlin family: reader C's `thm:fock` against the frozen `OAI.LaughlinFock.thm_fock`
(run 2026-12-09T0428Z).

Frozen statement taken with `type_of%`, never retyped. Reader C defined `H_Q` from the source's `eq:fockH` with the
pair coefficients of `lem:pair` (taken on trust, as its comment says). The closure proves that its Fock matrix IS the
frozen `hamiltonian` (same sign convention for the annihilators, same coefficients: the frozen `√2 · (… / √2)` is
reader C's coefficient), and then that the two statements are equivalent (the frozen threshold is an integer `≥ 1`,
reader C's a natural `≥ 2`). What this does NOT cover: that `lem:pair`'s vectors span pair spin `Q - 1`; that link is
the probe `../probe/probe.py` (exact for `Q ≤ 20`) and readers A and B's Casimir definitions. -/

open scoped Matrix ComplexOrder

namespace TargetO.LaughlinFock

theorem cAnn_eq (Q : ℕ) (j : Fin (Q + 1)) :
    ReaderLC.cAnn j = OAI.LaughlinFock.annihilator Q j := by
  ext A B
  simp only [ReaderLC.cAnn, OAI.LaughlinFock.annihilator, ReaderLC.fsign]
  split_ifs with h
  · congr 2
    rw [Finset.filter_erase]
    exact Finset.erase_eq_of_notMem (by simp)
  · rfl

theorem coef_eq (Q p : ℕ) (i j : Fin (Q + 1)) (hij : i < j) :
    ReaderLC.sphereCoef Q p i j = OAI.LaughlinFock.pairCoefficient Q p i j := by
  have hij' : (i : ℕ) < j := hij
  simp only [ReaderLC.sphereCoef, OAI.LaughlinFock.pairCoefficient,
    OAI.LaughlinFock.tensorPairCoefficient, OAI.Laughlin.pairCoefficient, hij', true_and]
  split_ifs
  · have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  · simp

theorem pair_eq (Q p : ℕ) :
    ReaderLC.Bop (fun i j : Fin (Q + 1) => ((ReaderLC.sphereCoef Q p i.1 j.1 : ℝ) : ℂ)) =
      OAI.LaughlinFock.pairAnnihilator Q p := by
  unfold ReaderLC.Bop OAI.LaughlinFock.pairAnnihilator
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [Complex.star_def, Complex.conj_ofReal, coef_eq Q p i j h, cAnn_eq, cAnn_eq]
  · rfl

theorem ham_eq (Q : ℕ) : ReaderLC.sphereH Q = OAI.LaughlinFock.hamiltonian Q := by
  unfold ReaderLC.sphereH OAI.LaughlinFock.hamiltonian
  rw [Finset.sum_range (fun p => (OAI.LaughlinFock.pairAnnihilator Q p)ᴴ * OAI.LaughlinFock.pairAnnihilator Q p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pair_eq]

theorem gammaStar_eq : ReaderLC.gammaStar = OAI.LaughlinFock.gammaStar := by
  unfold ReaderLC.gammaStar OAI.LaughlinFock.gammaStar; rfl

theorem ineq_iff (Q : ℕ) (γ : ℝ) :
    ((ReaderLC.sphereH Q) * (ReaderLC.sphereH Q) - (γ : ℂ) • ReaderLC.sphereH Q).PosSemidef ↔
      OAI.LaughlinFock.FockInequality Q γ := by
  rw [ham_eq, OAI.LaughlinFock.FockInequality, Complex.coe_smul]

theorem C_fock : (type_of% @OAI.LaughlinFock.thm_fock) ↔ (type_of% @ReaderLC.reading_fock) := by
  constructor
  · intro h γ h0 h1
    obtain ⟨Qγ, hQ1, hQ⟩ := h γ h0 (gammaStar_eq ▸ h1)
    refine ⟨max Qγ.toNat 2, le_max_right _ _, fun Q hQ' => ?_⟩
    rw [ineq_iff]
    have := hQ (Q : ℤ) (by have := le_max_left Qγ.toNat 2; omega)
    simpa using this
  · intro h γ h0 h1
    obtain ⟨Qγ, hQ2, hQ⟩ := h γ h0 (gammaStar_eq.symm ▸ h1)
    refine ⟨(Qγ : ℤ), by omega, fun Q hQ' => ?_⟩
    rw [← ineq_iff]
    exact hQ Q.toNat (by omega)

end TargetO.LaughlinFock

#print axioms TargetO.LaughlinFock.ham_eq
#print axioms TargetO.LaughlinFock.C_fock
