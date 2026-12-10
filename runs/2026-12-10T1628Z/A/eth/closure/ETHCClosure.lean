import Closure.ETHCTrans
import Closure.ETHCBounds
import Closure.TM2ComposeP

/-!
# Frozen `ETHIsFalse` implies reader C's "ETH is false" (run 2026-12-10T1628Z, project eth)

For `δ > 0`: take `δ' < δ` with `InTime 3 δ'` (frozen machine `M`, constant `c`), and compose the
translator `ETHCTrans.tmT` (reader C's word → `encClauses 3 (toFrozen I)`, at most
`30 (n+1)² (m+1)` steps) with `M` (`TM2Compose.comp`, symbol conversion `M.inputAlphabet.invFun`).
With `m ≤ (2n+1)³` the composite runs within `300 (n+1)⁵ + c·2^{δ' n} ≤ (300 A + c + 1)·2^{δ n}`
steps, where `(n+1)⁵ ≤ A·2^{δ n}`. Its one-bit output is `[b]` with `b = true ↔ Satisfiable`,
which is reader C's `encDec I` by `ETHCTrans.sat_iff`.
-/

open Turing

namespace ETHCClosure

open ETHCTrans

theorem steps_le (n m : ℕ) (hm : m ≤ (2 * n + 1) ^ 3) :
    30 * (n + 1) ^ 2 * (m + 1) + 2 * (n + 1 + m * (3 * (Nat.size n + 1)) + 1) ≤
      300 * (n + 1) ^ 5 := by
  have hs : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hm' : m + 1 ≤ 8 * (n + 1) ^ 3 := by nlinarith
  have h1 : 30 * (n + 1) ^ 2 * (m + 1) ≤ 30 * (n + 1) ^ 2 * (8 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_left _ hm'
  have h2 : m * (3 * (Nat.size n + 1)) ≤ (8 * (n + 1) ^ 3) * (3 * (n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : 1 ≤ n + 1 := by omega
  have h4 : (n + 1) ^ 4 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right h3 (by norm_num)
  have h5 : (n + 1) ≤ (n + 1) ^ 5 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right h3 (by norm_num)
  have h6 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have e1 : 30 * (n + 1) ^ 2 * (8 * (n + 1) ^ 3) = 240 * (n + 1) ^ 5 := by ring
  have e2 : (8 * (n + 1) ^ 3) * (3 * (n + 1)) = 24 * (n + 1) ^ 4 := by ring
  omega

def outputs_map_id {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))}
    {t : ℕ} (h : TM2OutputsInTime tm l o t) (f : tm.Γ tm.k₀ → tm.Γ tm.k₀) (hf : ∀ x, f x = x) :
    TM2OutputsInTime tm (l.map f) o t := by
  have key : ∀ l' : List (tm.Γ tm.k₀), l'.map f = l' := by
    intro l'
    induction l' with
    | nil => rfl
    | cons x l' ih => rw [List.map_cons, hf, ih]
  rw [key]; exact h

/-- **The frozen statement implies reader C's reading of "ETH is false".** -/
theorem C_eth_of (h : MainResults.ETHIsFalse) : ¬ ReaderETHC.ETH := by
  rintro ⟨δ, hδ, hno⟩
  obtain ⟨δ', hδ'δ, M, c, hfin, hdec⟩ := ETHCBounds.exists_inTime_lt h hδ
  obtain ⟨A, hA, hAb⟩ := ETHCBounds.poly_le_exp 5 hδ
  apply hno
  refine ⟨TM2Compose.comp tmT M.tm M.inputAlphabet.invFun, Equiv.refl Bool, M.outputAlphabet, ?_,
    300 * A + c + 1, by positivity, ?_⟩
  · intro k
    rcases k with k | k | u
    · exact (inferInstance : Finite Bool)
    · exact hfin k
    · exact hfin M.tm.k₀
  · intro I hI
    have hI3 : ∀ C ∈ I.clauses, C.length ≤ 3 := fun C hC => (hI.1 C hC).2
    obtain ⟨t₁, ht₁, ⟨h₁⟩⟩ := tmT_outputs I hI3
    obtain ⟨b, hb, ⟨h₂⟩⟩ := hdec I.n (toFrozen I) (isKCNF_toFrozen I hI)
    have hbd : b = decide (0 < ReaderETHC.countSat I) := by
      have := hb.trans (sat_iff I)
      exact Bool.eq_iff_iff.2 (this.trans decide_eq_true_iff.symm)
    subst hbd
    have h₁' : TM2OutputsInTime tmT ((ReaderETHC.encInst I).map (Equiv.refl Bool).symm)
        (some (MainResults.encClauses 3 (toFrozen I))) t₁ := by
      exact outputs_map_id h₁ _ (fun _ => rfl)
    have hcomp := TM2Compose.outputsInTime M.inputAlphabet.invFun _ _ _ t₁ _ h₁' h₂
    refine ⟨TM2Compose.TM2OutputsInTime.mono hcomp ?_⟩
    -- the time bound
    have hm := clauses_length_le I hI
    have hsteps := steps_le I.n I.clauses.length hm
    show t₁ + 2 * ((MainResults.encClauses 3 (toFrozen I) : List Bool).length + 1) +
      ⌊(c : ℝ) * (2 : ℝ) ^ ((δ' : ℝ) * (I.n : ℝ))⌋₊ ≤ ⌈(300 * A + c + 1) * (2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊
    rw [encClauses_length]
    obtain ⟨t₂, ht₂def⟩ : ∃ t₂, t₂ = ⌊(c : ℝ) * (2 : ℝ) ^ ((δ' : ℝ) * (I.n : ℝ))⌋₊ := ⟨_, rfl⟩
    rw [← ht₂def]
    have hP : t₁ + 2 * (I.n + 1 + I.clauses.length * (3 * (Nat.size I.n + 1)) + 1) ≤ 300 * (I.n + 1) ^ 5 := by omega
    have hPr : ((t₁ + 2 * (I.n + 1 + I.clauses.length * (3 * (Nat.size I.n + 1)) + 1) : ℕ) : ℝ) ≤
        300 * A * (2 : ℝ) ^ (δ * I.n) := by
      have := hAb I.n
      calc ((t₁ + 2 * (I.n + 1 + I.clauses.length * (3 * (Nat.size I.n + 1)) + 1) : ℕ) : ℝ)
          ≤ ((300 * (I.n + 1) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hP
        _ = 300 * ((I.n : ℝ) + 1) ^ 5 := by push_cast; ring
        _ ≤ 300 * (A * (2 : ℝ) ^ (δ * I.n)) := by linarith
        _ = 300 * A * (2 : ℝ) ^ (δ * I.n) := by ring
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((δ' : ℝ) * (I.n : ℝ)) := by positivity
    have hle : (2 : ℝ) ^ ((δ' : ℝ) * (I.n : ℝ)) ≤ (2 : ℝ) ^ (δ * I.n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hδ'δ.le (Nat.cast_nonneg I.n))
    have ht₂ : (t₂ : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ (δ * I.n) := by
      have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg c) h2pos)
      rw [← ht₂def] at this
      calc (t₂ : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((δ' : ℝ) * (I.n : ℝ)) := this
        _ ≤ (c : ℝ) * (2 : ℝ) ^ (δ * I.n) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c)
    have h2δ : (0 : ℝ) ≤ (2 : ℝ) ^ (δ * I.n) := by positivity
    have htot : ((t₁ + 2 * (I.n + 1 + I.clauses.length * (3 * (Nat.size I.n + 1)) + 1) + t₂ : ℕ) : ℝ) ≤
        (300 * A + c + 1) * (2 : ℝ) ^ (δ * I.n) := by
      push_cast at hPr ⊢
      nlinarith
    have := htot.trans (Nat.le_ceil _)
    exact_mod_cast this

end ETHCClosure

#print axioms ETHCClosure.C_eth_of
