import Challenge
import Closure.ETHABCompose
import Closure.ETHAFront
import Closure.ETHABInst
import Closure.ETHStrip
import Closure.ETHC1Strong
import Closure.ETHC2Assemble
import Closure.ETHCClosure

/-!
# Reader A's three readings from the frozen statements (run 2026-12-10T2028Z, project eth)

Reader A's machines are `idTM Sym ; ETHAFront.tmA ; M'` (`ETHABCompose.pre`), where `M'` is reader C's
machine (ETH) or reader C's machine followed by `ETHStrip.stripTM` (Theorems 2 and 1, whose counts
reader C writes in `n + 1` bits and reader A as `Nat.bits`).

* `A_eth_of`: C's ETH machine at the same `δ`; the front end and the composition overheads are
  `≤ 250000 (n+1)^8` (3-CNFs have `m ≤ (2n+1)^3` clauses), absorbed by `ClosureETH.pow_le_exp 8`.
* `A_thm2_of`: the same with C's Theorem 2 machine and the strip.
* `A_thm1_of`: C's Theorem 1 machine with the finer exponent (`ETHC1Strong.C_thm1_strong`): its
  slack `N^20` (`N = n + m + kmax + 2`) absorbs the front end, the strip and the overheads
  (`≤ 2000 N^6`); then `A · 2^{B (Eref + 1)} ≤ 2^{(B + c)(exponentOne + 1)}` with `A ≤ 2^c`, since
  `Eref k n m ≤ exponentOne k n m` (`Eref_le_exponentOne`).
-/

open Turing

namespace ETHAAssemble

set_option linter.unusedSectionVars false

/-! ## Generic lemmas -/

theorem map_eq_self {α : Type} (f : α → α) (hf : ∀ x, f x = x) (l : List α) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, hf, ih]

theorem map_map_eq {α β γ : Type} (f : α → β) (g : β → γ) (h : α → γ) (hfg : ∀ x, g (f x) = h x)
    (l : List α) : (l.map f).map g = l.map h := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.map_cons, List.map_cons, hfg, ih]

/-! ## The front end in front of a Bool machine -/

/-- The letter map from the front end's output alphabet to `M`'s input alphabet. -/
noncomputable def cM (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) : ETHAFront.tmA.Γ ETHAFront.tmA.k₁ → M.Γ M.k₀ :=
  fun x => eIn.symm (Sum.elim (fun _ => false) id x)

/-- `idTM Sym ; tmA ; M`. -/
noncomputable abbrev preA (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) : FinTM2 :=
  ETHABCompose.pre ReaderETHA.Sym ETHAFront.tmA Sum.inl M (cM M eIn)

noncomputable def inA (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) :
    (preA M eIn).Γ (preA M eIn).k₀ ≃ ReaderETHA.Sym :=
  ETHABCompose.inEquiv _ _ _ _ _

theorem preA_fin (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (hM : ∀ k, Finite (M.Γ k)) :
    ∀ k, Finite ((preA M eIn).Γ k) :=
  ETHABCompose.pre_fin _ _ _ _ _ (fun _ => (inferInstance : Finite ETHAFront.G)) hM

theorem front_run (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (n : ℕ)
    (L : List (List (ReaderETHA.Literal n))) (z : List (M.Γ M.k₁)) (tM : ℕ)
    (hM : TM2OutputsInTime M ((ReaderETHC.encInst (ETHAFront.toC n L)).map eIn.symm) (some z) tM) :
    ∃ tF ≤ 100 * (n + (ReaderETHA.encode n L).length + 1) ^ 2,
      Nonempty (TM2OutputsInTime (preA M eIn) (ReaderETHA.encode n L) (some z)
        (1 + 2 * ((ReaderETHA.encode n L).length + 1) + tF +
          2 * ((ReaderETHC.encInst (ETHAFront.toC n L)).length + 1) + tM)) := by
  obtain ⟨tF, htF, ⟨hF⟩⟩ := ETHAFront.tmA_outputs n L
  have e : ((ReaderETHC.encInst (ETHAFront.toC n L)).map Sum.inr).map (cM M eIn) =
      (ReaderETHC.encInst (ETHAFront.toC n L)).map eIn.symm :=
    map_map_eq (β := ETHAFront.tmA.Γ ETHAFront.tmA.k₁) Sum.inr (cM M eIn) eIn.symm (fun _ => rfl) _
  have hM' := ETHC2Closure.outputs_cast hM e.symm rfl
  have h := ETHABCompose.pre_outputs ReaderETHA.Sym ETHAFront.tmA Sum.inl M (cM M eIn) _ _ _ _ _ hF hM'
  have e2 : (List.map (β := ETHAFront.tmA.Γ ETHAFront.tmA.k₁) Sum.inr
      (ReaderETHC.encInst (ETHAFront.toC n L))).length =
      (ReaderETHC.encInst (ETHAFront.toC n L)).length := List.length_map _
  refine ⟨tF, htF, ⟨TM2Compose.TM2OutputsInTime.mono h (le_of_eq ?_)⟩⟩
  omega

/-! ## The strip behind a Bool machine -/

noncomputable abbrev withStrip (M : FinTM2) (eOut : M.Γ M.k₁ ≃ Bool) : FinTM2 :=
  TM2Compose.comp M ETHStrip.stripTM (fun s => eOut s)

theorem withStrip_fin (M : FinTM2) (eOut : M.Γ M.k₁ ≃ Bool) (hM : ∀ k, Finite (M.Γ k)) :
    ∀ k, Finite ((withStrip M eOut).Γ k) := by
  intro k
  rcases k with k | k | u
  · exact hM k
  · exact (inferInstance : Finite Bool)
  · exact (inferInstance : Finite Bool)

theorem bitsFixed_length (w c : ℕ) : (ReaderETHC.bitsFixed w c).length = w := by
  simp [ReaderETHC.bitsFixed]

theorem withStrip_run (M : FinTM2) (eOut : M.Γ M.k₁ ≃ Bool) (x : List (M.Γ M.k₀)) (w c tM : ℕ)
    (hc : c < 2 ^ w)
    (hM : TM2OutputsInTime M x (some ((ReaderETHC.bitsFixed w c).map eOut.symm)) tM) :
    ∃ tS ≤ 3 * w + 5,
      Nonempty (TM2OutputsInTime (withStrip M eOut) x (some (Nat.bits c)) (tM + 2 * (w + 1) + tS)) := by
  obtain ⟨tS, htS, ⟨hS⟩⟩ := ETHStrip.stripTM_outputs w c hc
  have e : ((ReaderETHC.bitsFixed w c).map eOut.symm).map (fun s => eOut s) =
      ReaderETHC.bitsFixed w c := by
    rw [List.map_map]; exact map_eq_self _ (fun _ => by simp) _
  have hS' := ETHC2Closure.outputs_cast (tm := ETHStrip.stripTM) hS e.symm rfl
  have h := TM2Compose.outputsInTime (M₁ := M) (M₂ := ETHStrip.stripTM) (fun s => eOut s) x _ _ _ _
    hM hS'
  refine ⟨tS, htS, ⟨TM2Compose.TM2OutputsInTime.mono h (le_of_eq ?_)⟩⟩
  rw [List.length_map, bitsFixed_length]

/-! ## Time arithmetic -/

theorem poly8 (n m w y tF s : ℕ) (hm : m ≤ (2 * n + 1) ^ 3) (hw : w ≤ (n + 1) * (m + 1) * (3 + 3))
    (hy : y ≤ n + 1 + m * (3 * (n + 2) + 1)) (htF : tF ≤ 100 * (n + w + 1) ^ 2)
    (hs : s ≤ 2 * (n + 1 + 1) + (3 * (n + 1) + 5)) :
    1 + 2 * (w + 1) + tF + 2 * (y + 1) + s ≤ 250000 * (n + 1) ^ 8 := by
  obtain ⟨X, hX⟩ : ∃ X, X = n + 1 := ⟨_, rfl⟩
  rw [← hX] at hw hs ⊢
  have hX1 : 1 ≤ X := by omega
  have hm' : m + 1 ≤ 8 * X ^ 3 := by
    have : (2 * n + 1) ^ 3 < (2 * X) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have e : (2 * X) ^ 3 = 8 * X ^ 3 := by ring
    omega
  have hX4 : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one _).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hX8 : X ^ 4 ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hw' : w ≤ 48 * X ^ 4 := by
    have h1 : X * (m + 1) * (3 + 3) ≤ X * (8 * X ^ 3) * 6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm')
    have e : X * (8 * X ^ 3) * 6 = 48 * X ^ 4 := by ring
    exact hw.trans (h1.trans e.le)
  have hnw : n + w + 1 ≤ 49 * X ^ 4 := by omega
  have htF' : tF ≤ 240100 * X ^ 8 := by
    have h1 : (n + w + 1) ^ 2 ≤ (49 * X ^ 4) ^ 2 := Nat.pow_le_pow_left hnw 2
    have e : (49 * X ^ 4) ^ 2 = 2401 * X ^ 8 := by ring
    have h2 := Nat.mul_le_mul_left 100 (h1.trans e.le)
    omega
  have hy' : y ≤ 57 * X ^ 4 := by
    have h1 : m * (3 * (n + 2) + 1) ≤ (8 * X ^ 3) * (7 * X) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e : (8 * X ^ 3) * (7 * X) = 56 * X ^ 4 := by ring
    omega
  omega

theorem real8 (T P n c' : ℕ) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hP : P ≤ 250000 * (n + 1) ^ 8)
    (hc' : ((n : ℝ) + 1) ^ 8 ≤ c' * (2 : ℝ) ^ (δ * n))
    (hT : T ≤ P + ⌈C * (2 : ℝ) ^ (δ * (n : ℝ))⌉₊) :
    (T : ℝ) ≤ (250000 * c' + C + 1) * (2 : ℝ) ^ (δ * n) := by
  have hT' : (T : ℝ) ≤ ((P + ⌈C * (2 : ℝ) ^ (δ * (n : ℝ))⌉₊ : ℕ) : ℝ) := by exact_mod_cast hT
  refine hT'.trans ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hδ.le (Nat.cast_nonneg n))
  have hP' : (P : ℝ) ≤ 250000 * ((n : ℝ) + 1) ^ 8 := by exact_mod_cast hP
  have hceil : (⌈C * (2 : ℝ) ^ (δ * (n : ℝ))⌉₊ : ℝ) < C * (2 : ℝ) ^ (δ * n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  push_cast
  nlinarith

theorem poly20 (n m K w y tF s : ℕ) (hK : 1 ≤ K) (hw : w ≤ (n + 1) * (m + 1) * (K + 3))
    (hy : y ≤ n + 1 + m * (K * (n + 2) + 1)) (htF : tF ≤ 100 * (n + w + 1) ^ 2)
    (hs : s ≤ 2 * (n + 1 + 1) + (3 * (n + 1) + 5)) :
    1 + 2 * (w + 1) + tF + 2 * (y + 1) + s ≤ (n + m + K + 2) ^ 20 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + m + K + 2 := ⟨_, rfl⟩
  rw [← hN]
  have hN3 : 3 ≤ N := by omega
  have hw' : w ≤ 2 * N ^ 3 := by
    have : (n + 1) * (m + 1) * (K + 3) ≤ N * N * (2 * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have e : N * N * (2 * N) = 2 * N ^ 3 := by ring
    omega
  have hN1 : N ≤ N ^ 3 := by
    calc N = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hy' : y ≤ 3 * N ^ 3 := by
    have h1 : m * (K * (n + 2) + 1) ≤ N * (N * N + 1) :=
      Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul (show K ≤ N by omega) (show n + 2 ≤ N by omega); omega)
    have e : N * (N * N + 1) = N ^ 3 + N := by ring
    omega
  have hnw : n + w + 1 ≤ 3 * N ^ 3 := by omega
  have htF' : tF ≤ 900 * N ^ 6 := by
    have : (n + w + 1) ^ 2 ≤ (3 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hnw 2
    have e : (3 * N ^ 3) ^ 2 = 9 * N ^ 6 := by ring
    omega
  have hN6 : N ^ 3 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h20 : 2000 * N ^ 6 ≤ N ^ 20 := by
    have h14 : 3 ^ 14 ≤ N ^ 14 := Nat.pow_le_pow_left hN3 14
    have e : N ^ 20 = N ^ 14 * N ^ 6 := by ring
    rw [e]
    have : 2000 ≤ N ^ 14 := le_trans (by norm_num) h14
    exact Nat.mul_le_mul_right _ this
  omega

theorem logb_ge_one {x : ℕ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 (x : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  exact_mod_cast hx

theorem lgDen_eq {x : ℕ} (hx : 2 ≤ x) : ReaderETHA.lgDen x = Real.logb 2 x :=
  max_eq_right (logb_ge_one hx)

/-- The reference exponent is at most reader A's exponent (in fact equal). -/
theorem Eref_le_exponentOne (k n m : ℕ) : ClosureETH.Eref k n m ≤ ReaderETHA.exponentOne k n m := by
  unfold ClosureETH.Eref ReaderETHA.exponentOne
  apply min_le_min
  · split_ifs with h
    · rw [lgDen_eq (by omega)]; rfl
    · interval_cases n <;> simp [ReaderETHA.lgDen]
  · split_ifs with h
    · rw [lgDen_eq h]; rfl
    · interval_cases m <;> simp [ReaderETHA.lgDen]

theorem exp_bound (A B : ℝ) (hB : 0 ≤ B) (c : ℕ) (hc : A ≤ 2 ^ c) (E E' : ℝ) (hE : 0 ≤ E)
    (hEE : E ≤ E') (x : ℝ) (hx : x ≤ A * (2 : ℝ) ^ (B * (E + 1))) :
    x ≤ (2 : ℝ) ^ ((B + c) * (E' + 1)) := by
  have h1 : (2 : ℝ) ^ (B * (E + 1)) ≤ (2 : ℝ) ^ (B * (E' + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (by linarith) hB)
  have h2 : A ≤ (2 : ℝ) ^ ((c : ℝ) * (E' + 1)) := by
    refine hc.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (Nat.cast_nonneg c) (by linarith))
  have hpos : 0 ≤ (2 : ℝ) ^ (B * (E + 1)) := by positivity
  rw [add_mul, Real.rpow_add (by norm_num), mul_comm ((2 : ℝ) ^ (B * (E' + 1)))]
  calc x ≤ A * (2 : ℝ) ^ (B * (E + 1)) := hx
    _ ≤ (2 : ℝ) ^ ((c : ℝ) * (E' + 1)) * (2 : ℝ) ^ (B * (E' + 1)) :=
        mul_le_mul h2 h1 hpos (by positivity)

/-! ## ETH -/

theorem A_eth_of (h : MainResults.ETHIsFalse) : ¬ ReaderETHA.ETH := by
  rintro ⟨δ, hδ, hno⟩
  have hC := ETHCClosure.C_eth_of h
  have hex : ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
      (∀ k, Finite (tm.Γ k)) ∧ ∃ C : ℝ, 0 < C ∧ ∀ I : ReaderETHC.Inst, ReaderETHC.IsKCNF 3 I →
        ReaderETHC.HaltsWithOutput tm eIn eOut (ReaderETHC.encInst I) (ReaderETHC.encDec I)
          ⌈C * (2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊ := by
    by_contra hne
    exact hC ⟨δ, hδ, hne⟩
  obtain ⟨M, eIn, eOut, hfin, C, hC0, hM⟩ := hex
  obtain ⟨c', hc'⟩ := ClosureETH.pow_le_exp 8 hδ
  apply hno
  refine ⟨preA M eIn, inA M eIn, eOut, 250000 * c' + C + 1, preA_fin M eIn hfin, ?_⟩
  intro n F hF L hL
  have hI := ETHABInst.A_isKCNF F hF L hL
  obtain ⟨hMI⟩ := hM _ hI
  obtain ⟨tF, htF, ⟨hrun⟩⟩ := front_run M eIn n L _ _ hMI
  have ho : (some ((ReaderETHC.encDec (ETHAFront.toC n L)).map eOut.symm) : Option _) =
      some ([decide (0 < ReaderETHA.numSat F)].map eOut.symm) := by
    simp [ReaderETHC.encDec, ETHABInst.A_count F L hL]
  unfold ReaderETHA.OutputsWithin
  refine ⟨_, ?_, ⟨ETHCClosure.outputs_map_id (ETHC2Closure.outputs_cast hrun rfl ho) _
    (fun _ => rfl)⟩⟩
  have hm := ETHCTrans.clauses_length_le _ hI
  have hK : ∀ c ∈ L, c.length ≤ 3 := by
    intro c hc
    have := (hI.1 (c.map ETHAFront.toLit) (List.mem_map_of_mem hc)).2
    calc c.length = (c.map ETHAFront.toLit).length := (List.length_map _).symm
      _ ≤ 3 := this
  have hw := ETHABInst.A_encode_len L hK
  have hy := ETHC1Assemble.encInst_length_le (ETHAFront.toC n L) 3 (fun C hC => (hI.1 C hC).2)
  have hlen : (ETHAFront.toC n L).clauses.length = L.length := by simp [ETHAFront.toC]
  rw [hlen] at hm hy
  have hn : (ETHAFront.toC n L).n = n := rfl
  rw [hn] at hm hy ⊢
  have hP := poly8 n L.length _ _ tF 0 hm hw hy htF (Nat.zero_le _)
  exact real8 _ _ n c' δ C hδ hC0 hP (hc' n) (by omega)

/-! ## Theorem 2 -/

theorem A_thm2_of (h : MainResults.MainTheorem) : type_of% @ReaderETHA.reading_thm_2 := by
  intro δ hδ
  obtain ⟨M, eIn, eOut, hfin, C, hC0, hM⟩ :=
    ETHC2Closure.C_thm2_of_translator ETHC2Assemble.translator h δ hδ
  obtain ⟨c', hc'⟩ := ClosureETH.pow_le_exp 8 hδ
  refine ⟨preA (withStrip M eOut) eIn, inA _ eIn, Equiv.refl Bool, 250000 * c' + C + 1,
    preA_fin (withStrip M eOut) eIn (withStrip_fin M eOut hfin), ?_⟩
  intro n F hF L hL
  have hI := ETHABInst.A_isKCNF F hF L hL
  obtain ⟨hMI⟩ := hM _ hI
  have hlt : ReaderETHC.countSat (ETHAFront.toC n L) < 2 ^ (n + 1) := by
    rw [← ETHC2Closure.numSat_toFrozen]; exact ClosureETH.numSat_lt _
  obtain ⟨tS, htS, ⟨hSrun⟩⟩ := withStrip_run M eOut _ (n + 1) _ _ hlt hMI
  obtain ⟨tF, htF, ⟨hrun⟩⟩ := front_run (withStrip M eOut) eIn n L _ _ hSrun
  unfold ReaderETHA.OutputsWithin
  refine ⟨_, ?_, ⟨ETHCClosure.outputs_map_id (ETHC2Closure.outputs_cast hrun rfl ?_) _
    (fun _ => rfl)⟩⟩
  rotate_left
  · rw [ETHABInst.A_count F L hL]
    exact congrArg some (map_eq_self _ (fun _ => rfl) _).symm
  have hm := ETHCTrans.clauses_length_le _ hI
  have hK : ∀ c ∈ L, c.length ≤ 3 := by
    intro c hc
    have := (hI.1 (c.map ETHAFront.toLit) (List.mem_map_of_mem hc)).2
    calc c.length = (c.map ETHAFront.toLit).length := (List.length_map _).symm
      _ ≤ 3 := this
  have hw := ETHABInst.A_encode_len L hK
  have hy := ETHC1Assemble.encInst_length_le (ETHAFront.toC n L) 3 (fun C hC => (hI.1 C hC).2)
  have hlen : (ETHAFront.toC n L).clauses.length = L.length := by simp [ETHAFront.toC]
  rw [hlen] at hm hy
  have hn : (ETHAFront.toC n L).n = n := rfl
  rw [hn] at hm hy ⊢
  have hP := poly8 n L.length _ _ tF (2 * (n + 1 + 1) + tS) hm hw hy htF (by omega)
  exact real8 _ _ n c' δ C hδ hC0 hP (hc' n) (by omega)

/-! ## Theorem 1 -/

theorem A_thm1_of (h : MainResults.MainTheorem) : type_of% @ReaderETHA.reading_thm_1 := by
  obtain ⟨M, eIn, eOut, hfin, A, B, hA, hB, hM⟩ := ETHC1Strong.C_thm1_strong h
  refine ⟨preA (withStrip M eOut) eIn, inA _ eIn, Equiv.refl Bool, B + (⌈A⌉₊ : ℕ),
    preA_fin (withStrip M eOut) eIn (withStrip_fin M eOut hfin), ?_⟩
  intro k n F hF hocc L hL
  have hI := ETHABInst.A_isKCNF F hF L hL
  have hAo := ETHABInst.A_allOccur F L hL hocc
  obtain ⟨tM, ⟨hMI⟩, htM⟩ := hM k _ hI hAo
  have hlt : ReaderETHC.countSat (ETHAFront.toC n L) < 2 ^ (n + 1) := by
    rw [← ETHC2Closure.numSat_toFrozen]; exact ClosureETH.numSat_lt _
  obtain ⟨tS, htS, ⟨hSrun⟩⟩ := withStrip_run M eOut _ (n + 1) _ _ hlt hMI
  obtain ⟨tF, htF, ⟨hrun⟩⟩ := front_run (withStrip M eOut) eIn n L _ _ hSrun
  unfold ReaderETHA.OutputsWithin
  refine ⟨_, ?_, ⟨ETHCClosure.outputs_map_id (ETHC2Closure.outputs_cast hrun rfl ?_) _
    (fun _ => rfl)⟩⟩
  rotate_left
  · rw [ETHABInst.A_count F L hL]
    exact congrArg some (map_eq_self _ (fun _ => rfl) _).symm
  have hK : ∀ c ∈ L, c.length ≤ ETHC1Max.kmax (ETHAFront.toC n L) := by
    intro c hc
    calc c.length = (c.map ETHAFront.toLit).length := (List.length_map _).symm
      _ ≤ _ := ETHC1Assemble.len_le_kmax (ETHAFront.toC n L) (c.map ETHAFront.toLit)
          (List.mem_map_of_mem hc)
  have hw := ETHABInst.A_encode_len L hK
  have hy := ETHC1Assemble.encInst_length_le (ETHAFront.toC n L) _
    (ETHC1Assemble.len_le_kmax (ETHAFront.toC n L))
  have hlen : (ETHAFront.toC n L).clauses.length = L.length := by simp [ETHAFront.toC]
  have hLF : L.length = F.card := hlen.symm.trans (ETHABInst.A_card F L hL)
  rw [hlen] at hy htM
  have hn : (ETHAFront.toC n L).n = n := rfl
  rw [hn] at hy htM
  have hP := poly20 n L.length (ETHC1Max.kmax (ETHAFront.toC n L)) _ _ tF (2 * (n + 1 + 1) + tS)
    (ETHC1Assemble.one_le_kmax _) hw hy htF (by omega)
  have hAc : A ≤ (2 : ℝ) ^ (⌈A⌉₊ : ℕ) := by
    have h1 : (⌈A⌉₊ : ℕ) ≤ 2 ^ ⌈A⌉₊ := Nat.lt_two_pow_self.le
    have h2 : ((⌈A⌉₊ : ℕ) : ℝ) ≤ ((2 ^ ⌈A⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact (Nat.le_ceil A).trans h2
  refine exp_bound A B hB _ hAc (ClosureETH.Eref k n L.length) _ (ClosureETH.Eref_nonneg _ _ _)
    (by rw [hLF]; exact Eref_le_exponentOne k n F.card) _ (le_trans ?_ htM)
  have hT : 1 + 2 * ((ReaderETHA.encode n L).length + 1) + tF +
      2 * ((ReaderETHC.encInst (ETHAFront.toC n L)).length + 1) + (tM + 2 * (n + 1 + 1) + tS) ≤
      tM + (n + L.length + ETHC1Max.kmax (ETHAFront.toC n L) + 2) ^ 20 := by omega
  exact_mod_cast hT


/-! ## The closures (the frozen statements are left unproved in `Challenge`; the replay supplies their proofs) -/

/-- **Reader A's "ETH is false", from the frozen statement.** -/
theorem closure_A_eth : type_of% @ReaderETHA.reading_eth_false := A_eth_of MainResults.ethIsFalse

/-- **Reader A's Theorem 2, from the frozen Main Theorem.** -/
theorem closure_A_thm2 : type_of% @ReaderETHA.reading_thm_2 := A_thm2_of MainResults.mainTheorem

/-- **Reader A's Theorem 1, from the frozen Main Theorem.** -/
theorem closure_A_thm1 : type_of% @ReaderETHA.reading_thm_1 := A_thm1_of MainResults.mainTheorem

end ETHAAssemble

#print axioms ETHAAssemble.A_eth_of
#print axioms ETHAAssemble.A_thm2_of
#print axioms ETHAAssemble.A_thm1_of
