import Readings.Lat4A
import QLStatement.P04.Turing
import Fwd4.PtcD
import Fwd4.PtcE
import Rev4.Compose

/-! # W4 (run 2026-12-11T1428Z): reader A's `PolyTimeComputable` gives Anthropic's `FP unary`

Route (`QL.fp_iff_turing`): the `TM2` function `outT ∘ simW M ∘ tau ∘ g₁`, where
* `g₁` (`Fwd4.PtcE.fp_clock`, Anthropic's `Poly` combinators): from `1^n`, the pair `(encNat n, 1^((n+2)^c))`;
* `tau` (`Rev4.tau`): Anthropic's string of the pair to `selfDelim (encNat n) ++ 1^((n+2)^c)`;
* `simW M` (`Fwd4.PtcS`, a copy of run 1228Z's simulator with a clock: one clock bit per step of `M`, coins and
  oracle answers `false`; at the halt it writes the work tape's cells): halts on every input in linear time;
* `outT` (`Fwd4.PtcS.δL`): a finite-state translator of the work tape's content (`encNat v` / `encRat r`) into
  `true :: QL.bitsOf v`. -/

namespace Fwd4

open ReaderLat4A

namespace PtcF

/-- A polynomial with natural coefficients is at most `(m + 1)^c` for `m ≥ 1`. -/
theorem poly_le_pow (R : Polynomial ℕ) : ∃ c : ℕ, ∀ m : ℕ, 1 ≤ m → R.eval m ≤ (m + 1) ^ c := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, fun m hm => ?_⟩
    rw [Polynomial.eval_add, pow_succ]
    have h1 : (m + 1) ^ a ≤ (m + 1) ^ (max a b) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : (m + 1) ^ b ≤ (m + 1) ^ (max a b) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3 := ha m hm
    have h4 := hb m hm
    nlinarith
  | monomial n a =>
    refine ⟨a + n, fun m hm => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have h1 : a ≤ (m + 1) ^ a := (Nat.lt_pow_self (by omega : 1 < m + 1)).le
    have h2 : m ^ n ≤ (m + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    exact Nat.mul_le_mul h1 h2

open PtcS in
theorem fp_of_outputs {β : Type} [QL.Enc β] (f : ℕ → List Bool) (val : ℕ → β) (M : POTM)
    (P : Polynomial ℕ) (hM : ∀ n, outputsWithin M (encNat n) (f n) (P.eval n) (initCfg M)) (q₀ : CQ)
    (hval : ∀ n, Rev4.TauM.runT δc finc q₀ (f n) = true :: QL.bitsOf (val n)) : QL.FP QL.unary val := by
  obtain ⟨c, hc⟩ := poly_le_pow P
  obtain ⟨g₁, ⟨M₁⟩, hg₁⟩ := QL.fp_iff_turing.1 (PtcE.fp_clock c)
  obtain ⟨Mτ⟩ := Rev4.tau_poly
  obtain ⟨Ms⟩ := simW_poly M
  obtain ⟨Mo⟩ := out_poly q₀
  refine QL.fp_iff_turing.2 ⟨Rev4.TauM.runT δL finL (some (q₀, none)) ∘ simW M ∘ Rev4.tau ∘ g₁,
    ⟨TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly M₁ Mτ) Ms) Mo⟩,
    fun n => ?_⟩
  obtain ⟨junk, hj⟩ := hg₁ n
  have e1 : Rev4.tau (g₁ (QL.bitsOf (QL.unary n))) =
      selfDelim (encNat n) ++ List.replicate ((n + 2) ^ c) true := by
    rw [← Rev4.tau_spec (encNat n) (List.replicate ((n + 2) ^ c) true) junk]
    exact congrArg Rev4.tau hj.symm
  have hsplit := Rev4.splitSD_selfDelim (encNat n) (List.replicate ((n + 2) ^ c) true)
  have hN : P.eval n ≤ (List.replicate ((n + 2) ^ c) true).length := by
    rw [List.length_replicate]
    exact (eval_mono_nat P (Nat.le_succ n)).trans (hc (n + 1) (by omega))
  obtain ⟨c', hc1, hc2⟩ := crun_ok M (encNat n) (f n) (P.eval n) (initCfg M) _ (hM n) hN
  obtain ⟨C, hC, hW⟩ := simW_spec M (selfDelim (encNat n) ++ List.replicate ((n + 2) ^ c) true) c'
    (by rw [hsplit]; exact hc1)
  have hcont : content C = f n := by
    rw [← hc2]
    exact content_congr C c'.work fun i => hC i
  have e : (Rev4.TauM.runT δL finL (some (q₀, none)) ∘ simW M ∘ Rev4.tau ∘ g₁) (QL.bitsOf (QL.unary n)) =
      true :: QL.bitsOf (val n) := by
    simp only [Function.comp_apply]
    rw [e1, hW, raw_eq, lift_run, hcont, hval]
  rw [e]

end PtcF

theorem fp_nat_of_ptc (q : ℕ → ℕ) (h : PolyTimeComputable (fun n => encNat (q n))) : QL.FP QL.unary q := by
  obtain ⟨M, P, hM⟩ := h
  exact PtcF.fp_of_outputs (fun n => encNat (q n)) q M P hM .n0 fun n => PtcS.run_nat (q n)

theorem fp_rat_of_ptc (b : ℕ → ℚ) (h : PolyTimeComputable (fun n => encRat (b n))) : QL.FP QL.unary b := by
  obtain ⟨M, P, hM⟩ := h
  exact PtcF.fp_of_outputs (fun n => encRat (b n)) b M P hM .a0 fun n => PtcS.run_rat (b n)

end Fwd4

#print axioms Fwd4.fp_nat_of_ptc
#print axioms Fwd4.fp_rat_of_ptc
