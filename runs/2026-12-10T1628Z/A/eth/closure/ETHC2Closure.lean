import Closure.ETHCTrans
import Closure.ETHC2Drop
import Closure.EthPad
import Closure.EthBounds
import Closure.TM2ComposeP

/-!
# Reader C's Theorem 2 from the frozen Main Theorem, given a translator (run 2026-12-10T1628Z)

`C_thm2_of_translator`: for any `Translator` (a machine with finite alphabets that maps reader C's
word `encInst I` of a 3-CNF to the frozen word `encInput 3 (padT (toFrozen I))` within
`K (n+1)^d` steps), `MainResults.MainTheorem` implies reader C's Theorem 2 (the type of
`ReaderETHC.reading_thm_2`). The composite is translator ; frozen machine (k = 3, n + 4 variables)
; `ETHC2Drop.dropTM` (drop the last 4 output bits). The translator itself is the open part.
-/

open Turing

namespace ETHC2Closure

open ETHCTrans

/-- What the Theorem 2 translator must do. -/
structure Translator where
  tm : FinTM2
  eIn : tm.Γ tm.k₀ ≃ Bool
  eOut : tm.Γ tm.k₁ ≃ Bool
  fin : ∀ k, Finite (tm.Γ k)
  K : ℕ
  d : ℕ
  outputs : ∀ I : ReaderETHC.Inst, ReaderETHC.IsKCNF 3 I →
    Nonempty (TM2OutputsInTime tm ((ReaderETHC.encInst I).map eIn.symm)
      (some ((MainResults.encInput 3 (ClosureETH.padT (toFrozen I))).map eOut.symm))
      (K * (I.n + 1) ^ d))

def outputs_cast {tm : FinTM2} {l l' : List (tm.Γ tm.k₀)} {o o' : Option (List (tm.Γ tm.k₁))}
    {t : ℕ} (h : TM2OutputsInTime tm l o t) (hl : l = l') (ho : o = o') :
    TM2OutputsInTime tm l' o' t := hl ▸ ho ▸ h

theorem numSat_toFrozen (I : ReaderETHC.Inst) :
    MainResults.numSat (toFrozen I) = ReaderETHC.countSat I := by
  classical
  have hS : ∀ a : Fin I.n → Bool,
      ReaderETHC.Sat I a ↔ ∀ C ∈ toFrozen I, ∃ l ∈ C, a l.1 = l.2 := by
    intro a
    simp [ReaderETHC.Sat, toFrozen, pr]
    exact forall₂_congr fun C _ => exists_congr fun l => and_congr_right fun _ => eq_comm
  rw [ReaderETHC.countSat, Nat.card_eq_fintype_card, Fintype.card_subtype, MainResults.numSat]
  exact congrArg Finset.card (Finset.filter_congr fun a _ => (hS a).symm)

theorem encInput_length {n : ℕ} (ψ : MainResults.CNF n) :
    (MainResults.encInput 3 ψ).length = 3 + 1 + (n + 1 + ψ.length * (3 * (Nat.size n + 1))) := by
  rw [MainResults.encInput, List.length_append, List.length_cons, encClauses_eq, List.length_append,
    List.length_cons, flatMap_fz_length, List.length_replicate, List.length_replicate]
  omega

theorem toFrozen_length (I : ReaderETHC.Inst) : (toFrozen I).length = I.clauses.length := by
  simp [toFrozen]

theorem steps2_le (n m S : ℕ) (hm : m ≤ (2 * n + 1) ^ 3) (hS : S ≤ n + 4) :
    2 * (3 + 1 + (n + 4 + 1 + (m + 4 + n) * (3 * (S + 1))) + 1) + 2 * (n + 4 + 1 + 1) +
      (2 * (n + 1) + 10) ≤ 500 * (n + 1) ^ 4 := by
  have h3 : 1 ≤ n + 1 := by omega
  have hc : (n + 1) ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right h3 (by norm_num)
  have hm' : m + 4 + n ≤ 12 * (n + 1) ^ 3 := by nlinarith
  have h2 : (m + 4 + n) * (3 * (S + 1)) ≤ (12 * (n + 1) ^ 3) * (15 * (n + 1)) :=
    Nat.mul_le_mul hm' (by omega)
  have e : (12 * (n + 1) ^ 3) * (15 * (n + 1)) = 180 * (n + 1) ^ 4 := by ring
  have h5 : (n + 1) ≤ (n + 1) ^ 4 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  omega

/-- **Given a translator, the frozen Main Theorem implies reader C's Theorem 2.** -/
theorem C_thm2_of_translator (T : Translator) (h : MainResults.MainTheorem) :
    ∀ δ : ℝ, 0 < δ →
      ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
        (∀ k, Finite (tm.Γ k)) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ I : ReaderETHC.Inst, ReaderETHC.IsKCNF 3 I →
            ReaderETHC.HaltsWithOutput tm eIn eOut (ReaderETHC.encInst I)
              (ReaderETHC.encOut I (ReaderETHC.countSat I))
              ⌈C * (2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊ := by
  intro δ hδ
  obtain ⟨M, C, hfin, hM⟩ := h
  obtain ⟨cM, hcM⟩ := ClosureETH.timeMin_three_le C hδ
  obtain ⟨ad, had⟩ := ClosureETH.pow_le_exp T.d hδ
  obtain ⟨a4, ha4⟩ := ClosureETH.pow_le_exp 4 hδ
  let c1 : T.tm.Γ T.tm.k₁ → M.tm.Γ M.tm.k₀ := fun s => M.inputAlphabet.invFun (T.eOut s)
  let c2 : (TM2Compose.comp T.tm M.tm c1).Γ (TM2Compose.comp T.tm M.tm c1).k₁ →
      ETHC2Drop.dropTM.Γ ETHC2Drop.dropTM.k₀ := fun s => M.outputAlphabet s
  refine ⟨TM2Compose.comp (TM2Compose.comp T.tm M.tm c1) ETHC2Drop.dropTM c2, T.eIn,
    Equiv.refl Bool, ?_, ((T.K * ad : ℕ) : ℝ) + 500 * a4 + cM + 1, by positivity, ?_⟩
  · intro k
    rcases k with (k | k | u) | k | u
    · exact T.fin k
    · exact hfin k
    · exact hfin M.tm.k₀
    · exact (inferInstance : Finite Bool)
    · exact (inferInstance : Finite Bool)
  · intro I hI
    have hφ : MainResults.IsKCNF 3 (toFrozen I) := isKCNF_toFrozen I hI
    have hψ := ClosureETH.padT_isKCNF (by norm_num) hφ
    have hlen : 2 ≤ (ClosureETH.padT (toFrozen I)).length := by
      rw [ClosureETH.padT_length]; omega
    obtain ⟨h₂⟩ := hM 3 (I.n + 4) (ClosureETH.padT (toFrozen I)) (by norm_num) hψ hlen (by omega)
      (ClosureETH.padT_allOccur _)
    obtain ⟨h₁⟩ := T.outputs I hI
    have e1 : ((MainResults.encInput 3 (ClosureETH.padT (toFrozen I))).map T.eOut.symm).map c1 =
        (MainResults.encInput 3 (ClosureETH.padT (toFrozen I))).map M.inputAlphabet.invFun := by
      rw [List.map_map]
      congr 1
      funext x
      simp [c1]
    have h₂' := outputs_cast h₂ e1.symm rfl
    have hA := TM2Compose.outputsInTime c1 _ _ _ _ _ h₁ h₂'
    have hcnt : MainResults.numSat (ClosureETH.padT (toFrozen I)) = ReaderETHC.countSat I := by
      rw [ClosureETH.padT_numSat, numSat_toFrozen]
    have hlt : ReaderETHC.countSat I < 2 ^ (I.n + 1) := by
      rw [← numSat_toFrozen]; exact ClosureETH.numSat_lt _
    have hz : (((MainResults.binary (I.n + 4) (MainResults.numSat (ClosureETH.padT (toFrozen I)))).map
        M.outputAlphabet.invFun).map (fun s => M.outputAlphabet s) : List Bool) =
        MainResults.binary I.n (ReaderETHC.countSat I) ++
          (MainResults.binary (I.n + 4) (ReaderETHC.countSat I)).drop (I.n + 1) := by
      simp only [List.map_map, Function.comp_def, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
        List.map_id']
      rw [hcnt, ← ClosureETH.binary_take hlt, List.take_append_drop]
    obtain ⟨hD⟩ := ETHC2Drop.dropTM_outputs (MainResults.binary I.n (ReaderETHC.countSat I))
      ((MainResults.binary (I.n + 4) (ReaderETHC.countSat I)).drop (I.n + 1))
      (by simp [MainResults.binary])
    have hD' := outputs_cast (tm := ETHC2Drop.dropTM) hD hz.symm rfl
    have hB := TM2Compose.outputsInTime (M₁ := TM2Compose.comp T.tm M.tm c1)
      (M₂ := ETHC2Drop.dropTM) c2 _ _ _ _ _ hA hD'
    have ho : (some (MainResults.binary I.n (ReaderETHC.countSat I)) : Option (List Bool)) =
        some ((ReaderETHC.encOut I (ReaderETHC.countSat I)).map (Equiv.refl Bool).symm) := by
      simp [ReaderETHC.encOut, ReaderETHC.bitsFixed, MainResults.binary]
    refine ⟨TM2Compose.TM2OutputsInTime.mono (outputs_cast hB rfl ho) ?_⟩
    -- the time bound
    simp only [List.length_map, MainResults.binary, List.length_range]
    erw [List.length_map]
    simp only [List.length_map, List.length_range]
    rw [encInput_length, ClosureETH.padT_length, toFrozen_length]
    have hm : I.clauses.length ≤ (2 * I.n + 1) ^ 3 := clauses_length_le I hI
    have hS : Nat.size (I.n + 4) ≤ I.n + 4 := Nat.size_le.2 Nat.lt_two_pow_self
    have hP := steps2_le I.n I.clauses.length (Nat.size (I.n + 4)) hm hS
    have hMt := hcM I.n (I.clauses.length + 4 + I.n)
    generalize MainResults.timeMin C 3 (I.clauses.length + 4 + I.n) (I.n + 4) = tM at hMt ⊢
    have hT := had I.n
    have h4 := ha4 I.n
    have h2δ : (0 : ℝ) ≤ (2 : ℝ) ^ (δ * I.n) := by positivity
    have hR : ((T.K * (I.n + 1) ^ T.d + 500 * (I.n + 1) ^ 4 + tM : ℕ) : ℝ) ≤
        (((T.K * ad : ℕ) : ℝ) + 500 * a4 + cM + 1) * (2 : ℝ) ^ (δ * I.n) := by
      push_cast
      have hK := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) T.K)
      nlinarith
    have hN : T.K * (I.n + 1) ^ T.d + 500 * (I.n + 1) ^ 4 + tM ≤
        ⌈(((T.K * ad : ℕ) : ℝ) + 500 * a4 + cM + 1) * (2 : ℝ) ^ (δ * I.n)⌉₊ := by
      have := hR.trans (Nat.le_ceil _)
      exact_mod_cast this
    omega

end ETHC2Closure

#print axioms ETHC2Closure.C_thm2_of_translator
