import Closure.ETHC1Assemble

/-!
# Reader C's Theorem 1 machine with the finer exponent `Eref` (run 2026-12-10T2028Z, project eth)

The machine is the one of `ETHC1Assemble.C_thm1_of`: `tmTr1 ; M ; ETHC2Drop.dropTM` with `M` the
frozen machine of `MainResults.MainTheorem`. The difference is the time bound: instead of reader C's
exponent `expo` (which is `≥ Eref`), the run time `t` plus a polynomial slack `N^20`
(`N = n + m + k' + 2`, `k'` the longest clause length) is bounded by `A · 2^{B·(Eref k n m + 1)}`.
The slack is there so that a front-end translator and an output stripper composed around the machine
can be absorbed later (readers A and B).

The time: `main_time` gives `t ≤ timeMin + N^27`, and `N^27 + N^20 ≤ N^28` for `N ≥ 2`;
`ClosureETH.thm1_bound C 28` bounds `timeMin + N^28` by `2^{C'(Eref + 1)}` when `n ≥ 1`. The junk
case `n = 0` (then `m ≤ 1`, `k' = 1`) is the constant `Jc28 C`. `A = 2^C' + Jc28 C`, `B = C'`.
-/

open Turing ETHCTrans ETHC1Assemble

namespace ETHC1Strong

/-- The constant for the junk case `n = 0`, with exponent 28. -/
noncomputable def Jc28 (C : ℕ) : ℕ :=
  MainResults.timeMin C 1 4 4 + MainResults.timeMin C 1 5 4 + 4 ^ 28

theorem junk_time28 (C n m k' : ℕ) (hn : n = 0) (hm : m ≤ 1) (hk : k' = 1) :
    MainResults.timeMin C k' (m + 4) (n + 4) + (n + m + k' + 2) ^ 28 ≤ Jc28 C := by
  subst hn hk
  rw [Jc28]
  have h34 : 3 ^ 28 ≤ 4 ^ 28 := Nat.pow_le_pow_left (by norm_num) 28
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · subst h0
    rw [show (0 : ℕ) + 4 = 4 from rfl]
    omega
  · subst h1
    rw [show (1 : ℕ) + 4 = 5 from rfl, show (0 : ℕ) + 4 = 4 from rfl]
    omega

theorem pow_slack (N : ℕ) (hN : 2 ≤ N) : N ^ 27 + N ^ 20 ≤ N ^ 28 := by
  have h1 : N ^ 20 ≤ N ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : N ^ 28 = N * N ^ 27 := by ring
  have h3 : 2 * N ^ 27 ≤ N * N ^ 27 := Nat.mul_le_mul_right _ hN
  omega

theorem final_bound28 (C C' : ℕ)
    (hC' : ∀ k k' n m : ℕ, 1 ≤ k' → k' ≤ k → k' ≤ 2 * n → n ≤ k' * m → m ≤ (2 * n + 1) ^ k' →
      (MainResults.timeMin C k' (m + 4) (n + 4) : ℝ) + ((n + m + k' + 2 : ℕ) : ℝ) ^ 28 ≤
        (2 : ℝ) ^ ((C' : ℝ) * (ClosureETH.Eref k n m + 1)))
    (k : ℕ) (I : ReaderETHC.Inst) (hI : ReaderETHC.IsKCNF k I) (hA : ReaderETHC.AllOccur I) :
    ((MainResults.timeMin C (ETHC1Max.kmax I) (I.clauses.length + 4) (I.n + 4) +
        (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 28 : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ C' + (Jc28 C : ℝ)) *
        (2 : ℝ) ^ ((C' : ℝ) * (ClosureETH.Eref k I.n I.clauses.length + 1)) := by
  have hE0 := ClosureETH.Eref_nonneg k I.n I.clauses.length
  set E := ClosureETH.Eref k I.n I.clauses.length
  have hC0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg C'
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((C' : ℝ) * (E + 1)) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ C' + (Jc28 C : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ C' := one_le_pow₀ one_le_two
    have : (0 : ℝ) ≤ (Jc28 C : ℝ) := Nat.cast_nonneg _
    linarith
  by_cases hn : I.n = 0
  · obtain ⟨hm, hk⟩ := junk I k hI hn
    have hJ := junk_time28 C I.n I.clauses.length _ hn hm hk
    have hJ' : ((MainResults.timeMin C (ETHC1Max.kmax I) (I.clauses.length + 4) (I.n + 4) +
        (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 28 : ℕ) : ℝ) ≤ (Jc28 C : ℝ) :=
      Nat.cast_le.mpr hJ
    have h2 : (Jc28 C : ℝ) ≤ (2 : ℝ) ^ C' + (Jc28 C : ℝ) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ C' := by positivity
      linarith
    exact hJ'.trans (h2.trans (le_mul_of_one_le_right (by positivity) hP1))
  · have hn1 : 1 ≤ I.n := by omega
    have hk1 := k_pos I k hI hA hn1
    have hlen : ∀ C ∈ I.clauses, C.length ≤ k := fun C hC => (hI.1 C hC).2
    have hkk := kmax_le I k hk1 hlen
    have hk2 := kmax_le_two_n I k hI hn1
    have hnm := n_le_km I hA (ETHC1Max.kmax I) (len_le_kmax I)
    have hφK := isKCNF_toFrozen' I (ETHC1Max.kmax I) (len_le_kmax I) hI.2
    have hm := ClosureETH.length_le_of_isKCNF hφK
    rw [ETHC2Closure.toFrozen_length] at hm
    have hb := hC' k (ETHC1Max.kmax I) I.n I.clauses.length (one_le_kmax I) hkk hk2 hnm hm
    rw [Nat.cast_add, Nat.cast_pow]
    exact hb.trans (le_mul_of_one_le_left (by positivity) hA1)

/-- **Reader C's Theorem 1 machine, with the finer exponent `Eref` and slack `N^20`.** -/
theorem C_thm1_strong (h : MainResults.MainTheorem) :
    ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
      (∀ k, Finite (tm.Γ k)) ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ (k : ℕ) (I : ReaderETHC.Inst), ReaderETHC.IsKCNF k I → ReaderETHC.AllOccur I →
          ∃ t : ℕ, ReaderETHC.HaltsWithOutput tm eIn eOut (ReaderETHC.encInst I)
              (ReaderETHC.encOut I (ReaderETHC.countSat I)) t ∧
            (t : ℝ) + ((I.n + I.clauses.length + ETHC1Max.kmax I + 2 : ℕ) : ℝ) ^ 20 ≤
              A * (2 : ℝ) ^ (B * (ClosureETH.Eref k I.n I.clauses.length + 1)) := by
  obtain ⟨M, C, hfin, hM⟩ := h
  obtain ⟨C', hC'⟩ := ClosureETH.thm1_bound C 28
  let c1 : tmTr1.Γ tmTr1.k₁ → M.tm.Γ M.tm.k₀ := fun s => M.inputAlphabet.invFun s
  let c2 : (TM2Compose.comp tmTr1 M.tm c1).Γ (TM2Compose.comp tmTr1 M.tm c1).k₁ →
      ETHC2Drop.dropTM.Γ ETHC2Drop.dropTM.k₀ := fun s => M.outputAlphabet s
  refine ⟨TM2Compose.comp (TM2Compose.comp tmTr1 M.tm c1) ETHC2Drop.dropTM c2, Equiv.refl Bool,
    Equiv.refl Bool, ?_, (2 : ℝ) ^ C' + (Jc28 C : ℝ), (C' : ℝ), by positivity, by positivity, ?_⟩
  · intro k
    rcases k with (k | k | u) | k | u
    · exact tmTr1_fin k
    · exact hfin k
    · exact hfin M.tm.k₀
    · exact (inferInstance : Finite Bool)
    · exact (inferInstance : Finite Bool)
  · intro k I hI hA
    have key : ∀ T : ℕ, T ≤ MainResults.timeMin C (ETHC1Max.kmax I) (I.clauses.length + 4) (I.n + 4) +
        (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 27 →
        (T : ℝ) + ((I.n + I.clauses.length + ETHC1Max.kmax I + 2 : ℕ) : ℝ) ^ 20 ≤
          ((2 : ℝ) ^ C' + (Jc28 C : ℝ)) *
            (2 : ℝ) ^ ((C' : ℝ) * (ClosureETH.Eref k I.n I.clauses.length + 1)) := by
      intro T hT
      have hs := pow_slack (I.n + I.clauses.length + ETHC1Max.kmax I + 2) (by omega)
      have hN : T + (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 20 ≤
          MainResults.timeMin C (ETHC1Max.kmax I) (I.clauses.length + 4) (I.n + 4) +
            (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 28 := by omega
      rw [← Nat.cast_pow, ← Nat.cast_add]
      exact le_trans (Nat.cast_le.mpr hN) (final_bound28 C C' hC' k I hI hA)
    have hk1 : 1 ≤ ETHC1Max.kmax I := one_le_kmax I
    have hφK := isKCNF_toFrozen' I (ETHC1Max.kmax I) (len_le_kmax I) hI.2
    have hψ := ClosureETH.pad4_isKCNF hk1 hφK
    have hlen : 2 ≤ (ClosureETH.pad4 (toFrozen I)).length := by
      rw [ClosureETH.pad4_length]; omega
    obtain ⟨h₂⟩ := hM (ETHC1Max.kmax I) (I.n + 4) (ClosureETH.pad4 (toFrozen I)) hk1 hψ hlen (by omega)
      (ClosureETH.pad4_allOccur (allOccur_toFrozen I hA))
    obtain ⟨t₁, ht₁, ⟨h₁⟩⟩ := tr1_outputs I
    have e1 : (MainResults.encInput (ETHC1Max.kmax I) (ClosureETH.pad4 (toFrozen I))).map c1 =
        (MainResults.encInput (ETHC1Max.kmax I) (ClosureETH.pad4 (toFrozen I))).map
          M.inputAlphabet.invFun := rfl
    have h₂' := ETHC2Closure.outputs_cast h₂ e1.symm rfl
    have hA' := TM2Compose.outputsInTime c1 _ _ _ _ _ h₁ h₂'
    have hcnt : MainResults.numSat (ClosureETH.pad4 (toFrozen I)) = ReaderETHC.countSat I := by
      rw [ClosureETH.pad4_numSat, ETHC2Closure.numSat_toFrozen]
    have hlt : ReaderETHC.countSat I < 2 ^ (I.n + 1) := by
      rw [← ETHC2Closure.numSat_toFrozen]; exact ClosureETH.numSat_lt _
    have hz : (((MainResults.binary (I.n + 4) (MainResults.numSat (ClosureETH.pad4 (toFrozen I)))).map
        M.outputAlphabet.invFun).map (fun s => M.outputAlphabet s) : List Bool) =
        MainResults.binary I.n (ReaderETHC.countSat I) ++
          (MainResults.binary (I.n + 4) (ReaderETHC.countSat I)).drop (I.n + 1) := by
      simp only [List.map_map, Function.comp_def, Equiv.invFun_as_coe, Equiv.apply_symm_apply,
        List.map_id']
      rw [hcnt, ← ClosureETH.binary_take hlt, List.take_append_drop]
    obtain ⟨hD⟩ := ETHC2Drop.dropTM_outputs (MainResults.binary I.n (ReaderETHC.countSat I))
      ((MainResults.binary (I.n + 4) (ReaderETHC.countSat I)).drop (I.n + 1))
      (by simp [MainResults.binary])
    have hD' := ETHC2Closure.outputs_cast (tm := ETHC2Drop.dropTM) hD hz.symm rfl
    have hB := TM2Compose.outputsInTime (M₁ := TM2Compose.comp tmTr1 M.tm c1)
      (M₂ := ETHC2Drop.dropTM) c2 _ _ _ _ _ hA' hD'
    have ho : (some (MainResults.binary I.n (ReaderETHC.countSat I)) : Option (List Bool)) =
        some ((ReaderETHC.encOut I (ReaderETHC.countSat I)).map (Equiv.refl Bool).symm) := by
      simp [ReaderETHC.encOut, ReaderETHC.bitsFixed, MainResults.binary]
    refine ⟨_, ⟨ETHCClosure.outputs_map_id (ETHC2Closure.outputs_cast hB rfl ho) _ (fun _ => rfl)⟩,
      key _ ?_⟩
    have hS : Nat.size (I.n + 4) ≤ I.n + 4 := Nat.size_le.2 Nat.lt_two_pow_self
    refine le_trans (main_time I.n I.clauses.length (ETHC1Max.kmax I) (Nat.size (I.n + 4)) _ _ _ t₁ _
      hk1 hS ?_ ?_ ?_ ht₁) ?_
    · exact (encInput_length_k _ _).trans (by rw [ClosureETH.pad4_length, ETHC2Closure.toFrozen_length])
    · exact (List.length_map _).trans (by simp [MainResults.binary])
    · simp [MainResults.binary]
    · rw [ClosureETH.pad4_length, ETHC2Closure.toFrozen_length]

end ETHC1Strong

#print axioms ETHC1Strong.C_thm1_strong
