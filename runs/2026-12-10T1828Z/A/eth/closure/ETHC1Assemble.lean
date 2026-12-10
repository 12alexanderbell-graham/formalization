import Challenge
import Closure.ETHC2Closure
import Closure.ETHC2Assemble
import Closure.ETHCClosure
import Closure.ETHC1Max
import Closure.ETHC1Trans
import Closure.ETHC1Units
import Closure.EthBounds
import Closure.EthPad
import Closure.ETHC2Drop
import Closure.TM2ComposeP

/-!
# Reader C's Theorem 1 from the frozen Main Theorem (run 2026-12-10T1828Z, project eth)

The machine is `tmTr1 ; M ; ETHC2Drop.dropTM`, where `M` is the frozen machine of
`MainResults.MainTheorem` and the translator `tmTr1` is three composed stack machines:
`ETHC1Max.maxTM` (prefix `1^k' 0`, `k'` = the longest clause length, at least 1),
`ETHC1Trans.trans1TM` (→ `encInput k'` of the formula lifted to `n + 4` variables) and
`ETHC1Units.unitsTM` (→ append the four unit clauses of `ClosureETH.pad4`). So the frozen machine
runs on `encInput k' (pad4 φ)` (`k' ≥ 1`, `n + 4 ≥ 4` variables, `m + 4 ≥ 2` clauses, every variable
occurs), and `dropTM` drops the four top bits of its output.

The time: the polynomial part is at most `(n + m + k' + 2)^27`; with the frozen time it is bounded by
`ClosureETH.thm1_bound` against `Eref k n m ≤ expo k n m` (reader C's exponent). The junk case
`n = 0` (then `m ≤ 1`, `k' = 1`) is a constant.
-/

open Turing ETHCTrans

namespace ETHC1Assemble

/-! ## Clause lengths -/

theorem le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0
  | [], x, h => by simp at h
  | a :: l, x, h => by
    simp only [List.foldr_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max l x h).trans (le_max_right _ _)

theorem foldr_max_le (k : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ k) → l.foldr max 0 ≤ k
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self)
      (foldr_max_le k l (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem len_le_kmax (I : ReaderETHC.Inst) : ∀ C ∈ I.clauses, C.length ≤ ETHC1Max.kmax I := by
  intro C hC
  exact (le_foldr_max _ _ (List.mem_map_of_mem hC)).trans (le_max_right _ _)

theorem one_le_kmax (I : ReaderETHC.Inst) : 1 ≤ ETHC1Max.kmax I := le_max_left _ _

theorem kmax_le (I : ReaderETHC.Inst) (k : ℕ) (hk : 1 ≤ k) (h : ∀ C ∈ I.clauses, C.length ≤ k) :
    ETHC1Max.kmax I ≤ k := by
  refine max_le hk (foldr_max_le k _ (fun x hx => ?_))
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
  exact h C hC

theorem flatMap_len_le {α β : Type} (f : α → List β) (w : ℕ) :
    ∀ L : List α, (∀ a ∈ L, (f a).length ≤ w) → (L.flatMap f).length ≤ L.length * w
  | [], _ => by simp
  | a :: L, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := flatMap_len_le f w L (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 := h a List.mem_cons_self
    omega

theorem encInst_length_le (I : ReaderETHC.Inst) (k : ℕ) (h : ∀ C ∈ I.clauses, C.length ≤ k) :
    (ReaderETHC.encInst I).length ≤ I.n + 1 + I.clauses.length * (k * (I.n + 2) + 1) := by
  have e : (ReaderETHC.encInst I).length = I.n + 1 + (I.clauses.flatMap ReaderETHC.encClause).length := by
    simp [ReaderETHC.encInst, ReaderETHC.unary]
    omega
  rw [e]
  have hs : Nat.size I.n ≤ I.n := Nat.size_le.2 Nat.lt_two_pow_self
  have := flatMap_len_le ReaderETHC.encClause (k * (I.n + 2) + 1) I.clauses (by
    intro C hC
    rw [ETHC1Max.clauseLen]
    have : C.length * (Nat.size I.n + 2) ≤ k * (I.n + 2) := Nat.mul_le_mul (h C hC) (by omega)
    omega)
  omega

/-! ## The frozen word of `pad4` -/

theorem fzk_unit {n k : ℕ} (hk : 1 ≤ k) (j : Fin 4) :
    ETHC1Trans.fzk k (n + 4) [(Fin.natAdd n j, true)] =
      (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + j.val + 1)) ++
        List.replicate ((k - 1) * (Nat.size (n + 4) + 1)) false := by
  rw [ETHC1Trans.fzk_eq _ k (by simpa using hk)]
  simp [posBits_some, ETHC2Gen.bf, ReaderETHC.bitsFixed, Nat.add_assoc]

theorem units_eq (n k : ℕ) (hk : 1 ≤ k) :
    (ClosureETH.unitClauses n).flatMap (ETHC1Trans.fzk k (n + 4)) = ETHC1Units.unitBits k n := by
  rw [ClosureETH.unitClauses, List.flatMap_map, ETHC1Units.unitBits]
  simp only [fzk_unit hk]
  exact ETHC2Assemble.flatMap_finRange 4 (fun j => (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + j + 1)) ++
    List.replicate ((k - 1) * (Nat.size (n + 4) + 1)) false)

theorem encInput_pad4 {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (φ : MainResults.CNF n) :
    MainResults.encInput k (ClosureETH.pad4 φ) =
      List.replicate k true ++ false :: (List.replicate (n + 4) true ++ false ::
        ((φ.map (List.map ClosureETH.liftLit)).flatMap (ETHC1Trans.fzk k (n + 4)) ++
          ETHC1Units.unitBits k n)) := by
  rw [ETHC1Trans.encInput_eq, ClosureETH.pad4, List.flatMap_append, units_eq n k hk]

theorem encInput_length_k {n : ℕ} (k : ℕ) (ψ : MainResults.CNF n) :
    (MainResults.encInput k ψ).length = k + 1 + (n + 1 + ψ.length * (k * (Nat.size n + 1))) := by
  rw [ETHC1Trans.encInput_eq]
  simp only [List.length_append, List.length_cons, List.length_replicate]
  rw [ETHC2Assemble.flatMap_len _ _ (k * (Nat.size n + 1)) (fun b _ => ETHC1Trans.fzk_length k b)]
  omega

/-! ## The translator -/

noncomputable abbrev tmA : FinTM2 := TM2Compose.comp ETHC1Max.maxTM ETHC1Trans.trans1TM (fun s => s)

/-- The translator: `maxTM ; trans1TM ; unitsTM`. -/
noncomputable abbrev tmTr1 : FinTM2 := TM2Compose.comp tmA ETHC1Units.unitsTM (fun s => s)

theorem tmTr1_fin : ∀ k, Finite (tmTr1.Γ k) := by
  intro k; rcases k with (k | k | u) | k | u <;> exact (inferInstance : Finite Bool)

theorem tr_time (n m k L S a b r t₁ t₂ t₃ : ℕ) (hk : 1 ≤ k) (hL : L ≤ n + 1 + m * (k * (n + 2) + 1))
    (hS : S ≤ n + 4) (ha : a = k + 1 + L) (hb : b = k + 1 + (n + 4 + 1 + m * (k * (S + 1))))
    (hr : r = m * (k * (S + 1))) (h1 : t₁ ≤ 1000 * (L + 1) ^ 2) (h2 : t₂ ≤ 1000 * (a + 1) ^ 3)
    (h3 : t₃ ≤ 1000 * (n + k + 1) ^ 2 + 4 * r + 1000) :
    t₁ + 2 * (a + 1) + t₂ + 2 * (b + 1) + t₃ ≤ 2 ^ 17 * (n + m + k + 2) ^ 9 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + m + k + 2 := ⟨_, rfl⟩
  rw [← hN]
  have hn : n ≤ N := by omega
  have hm : m ≤ N := by omega
  have hkN : k ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have q1 : k * (n + 2) ≤ N * N := Nat.mul_le_mul hkN (by omega)
  have q2 : m * (k * (n + 2) + 1) ≤ N * (N * N + 1) := Nat.mul_le_mul hm (by omega)
  have q3 : k * (S + 1) ≤ N * (3 * N) := Nat.mul_le_mul hkN (by omega)
  have q4 : m * (k * (S + 1)) ≤ N * (N * (3 * N)) := Nat.mul_le_mul hm q3
  have hnk : (n + k + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e1 : N * (N * N + 1) = N * N * N + N := by ring
  have e2 : N * (N * (3 * N)) = 3 * (N * N * N) := by ring
  have e0 : N ^ 2 = N * N := by ring
  rw [e1] at q2; rw [e2] at q4; rw [e0] at hnk
  have hNN : N ≤ N * N := Nat.le_mul_self N
  have hNNN : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ (by omega)
  have hL1 : L + 1 ≤ 3 * (N * N * N) := by omega
  have ha1 : a + 1 ≤ 4 * (N * N * N) := by omega
  have hsq : (L + 1) ^ 2 ≤ (3 * (N * N * N)) ^ 2 := Nat.pow_le_pow_left hL1 2
  have hcu : (a + 1) ^ 3 ≤ (4 * (N * N * N)) ^ 3 := Nat.pow_le_pow_left ha1 3
  have e3 : (3 * (N * N * N)) ^ 2 = 9 * ((N * N * N) * (N * N * N)) := by ring
  have e4 : (4 * (N * N * N)) ^ 3 = 64 * ((N * N * N) * (N * N * N) * (N * N * N)) := by ring
  have e5 : N ^ 9 = (N * N * N) * (N * N * N) * (N * N * N) := by ring
  rw [e3] at hsq; rw [e4] at hcu; rw [e5]
  have hP1 : 1 ≤ N * N * N := by omega
  generalize N * N * N = P at *
  have hPP : P ≤ P * P := Nat.le_mul_self P
  have hPPP : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ (by omega)
  generalize P * P * P = P3 at *
  generalize P * P = P2 at *
  generalize N * N = N2 at *
  subst ha hb hr
  omega

/-- **The translator**: reader C's word to the frozen word of `pad4` of the formula, `k = kmax`. -/
theorem tr1_outputs (I : ReaderETHC.Inst) :
    ∃ t ≤ 2 ^ 17 * (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 9,
      Nonempty (TM2OutputsInTime tmTr1 (ReaderETHC.encInst I)
        (some (MainResults.encInput (ETHC1Max.kmax I) (ClosureETH.pad4 (toFrozen I)))) t) := by
  have hk : 1 ≤ ETHC1Max.kmax I := one_le_kmax I
  obtain ⟨t₁, ht₁, ⟨h₁⟩⟩ := ETHC1Max.max_outputs I
  obtain ⟨t₂, ht₂, ⟨h₂⟩⟩ := ETHC1Trans.trans1_outputs I (ETHC1Max.kmax I) hk (len_le_kmax I)
  have h₂' := ETHC2Closure.outputs_cast (tm := ETHC1Trans.trans1TM) h₂ (List.map_id' _).symm rfl
  have hA := TM2Compose.outputsInTime (M₁ := ETHC1Max.maxTM) (M₂ := ETHC1Trans.trans1TM)
    (fun s => s) _ _ _ _ _ h₁ h₂'
  obtain ⟨t₃, ht₃, ⟨h₃⟩⟩ := ETHC1Units.units_outputs (ETHC1Max.kmax I) I.n hk
    (((toFrozen I).map (List.map ClosureETH.liftLit)).flatMap (ETHC1Trans.fzk (ETHC1Max.kmax I) (I.n + 4)))
  have h₃' := ETHC2Closure.outputs_cast (tm := ETHC1Units.unitsTM) h₃ (List.map_id' _).symm rfl
  have hB := TM2Compose.outputsInTime (M₁ := tmA) (M₂ := ETHC1Units.unitsTM) (fun s => s) _ _ _ _ _ hA h₃'
  rw [← encInput_pad4 _ hk] at hB
  refine ⟨_, ?_, ⟨hB⟩⟩
  have hS : Nat.size (I.n + 4) ≤ I.n + 4 := Nat.size_le.2 Nat.lt_two_pow_self
  have hL := encInst_length_le I (ETHC1Max.kmax I) (len_le_kmax I)
  have hrest : (((toFrozen I).map (List.map ClosureETH.liftLit)).flatMap
      (ETHC1Trans.fzk (ETHC1Max.kmax I) (I.n + 4))).length =
      I.clauses.length * (ETHC1Max.kmax I * (Nat.size (I.n + 4) + 1)) := by
    rw [ETHC2Assemble.flatMap_len _ _ _ (fun b _ => ETHC1Trans.fzk_length _ b), List.length_map,
      ETHC2Closure.toFrozen_length]
  rw [hrest] at ht₃
  have hy1 : (List.replicate (ETHC1Max.kmax I) true ++ false :: ReaderETHC.encInst I).length =
      ETHC1Max.kmax I + 1 + (ReaderETHC.encInst I).length := by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega
  exact tr_time I.n I.clauses.length (ETHC1Max.kmax I) _ (Nat.size (I.n + 4)) _ _ _ t₁ t₂ t₃ hk hL hS
    hy1 ((encInput_length_k _ _).trans (by rw [List.length_map, ETHC2Closure.toFrozen_length]))
    rfl ht₁ ht₂ ht₃

/-! ## Facts about reader C's instances -/

theorem isKCNF_toFrozen' (I : ReaderETHC.Inst) (k : ℕ) (hlen : ∀ C ∈ I.clauses, C.length ≤ k)
    (hnd : (I.clauses.map List.toFinset).Nodup) : MainResults.IsKCNF k (toFrozen I) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    simp only [toFrozen, List.mem_map] at hC
    obtain ⟨C, hC', rfl⟩ := hC
    simpa using hlen C hC'
  · have h1 : I.clauses.Nodup := List.Nodup.of_map _ hnd
    exact h1.map (List.map_injective_iff.2 pr_inj)

theorem allOccur_toFrozen (I : ReaderETHC.Inst) (hA : ReaderETHC.AllOccur I) :
    MainResults.AllOccur (toFrozen I) := by
  intro v
  obtain ⟨C, hC, l, hl, rfl⟩ := hA v
  exact ⟨C.map pr, List.mem_map_of_mem hC, pr l, List.mem_map_of_mem hl, rfl⟩

theorem kmax_le_two_n (I : ReaderETHC.Inst) (k : ℕ) (hI : ReaderETHC.IsKCNF k I) (hn : 1 ≤ I.n) :
    ETHC1Max.kmax I ≤ 2 * I.n := by
  refine max_le (by omega) (foldr_max_le _ _ (fun x hx => ?_))
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
  have hnd : (C.map pr).Nodup := (hI.1 C hC).1.map pr_inj
  have := hnd.length_le_card
  simp only [List.length_map, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

theorem n_le_km (I : ReaderETHC.Inst) (hA : ReaderETHC.AllOccur I) (k : ℕ)
    (hlen : ∀ C ∈ I.clauses, C.length ≤ k) : I.n ≤ k * I.clauses.length := by
  classical
  have hsub : (Finset.univ : Finset (Fin I.n)) ⊆
      (I.clauses.flatMap (fun C => C.map ReaderETHC.Lit.var)).toFinset := by
    intro v _
    obtain ⟨C, hC, l, hl, rfl⟩ := hA v
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map]
    exact ⟨C, hC, l, hl, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have h2 := flatMap_len_le (fun C => C.map ReaderETHC.Lit.var) k I.clauses
    (fun C hC => by simpa using hlen C hC)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  rw [Nat.mul_comm]
  omega

theorem k_pos (I : ReaderETHC.Inst) (k : ℕ) (hI : ReaderETHC.IsKCNF k I) (hA : ReaderETHC.AllOccur I)
    (hn : 1 ≤ I.n) : 1 ≤ k := by
  obtain ⟨C, hC, l, hl, -⟩ := hA ⟨0, hn⟩
  have h1 := List.length_pos_of_mem hl
  have h2 := (hI.1 C hC).2
  omega

theorem junk (I : ReaderETHC.Inst) (k : ℕ) (hI : ReaderETHC.IsKCNF k I) (hn : I.n = 0) :
    I.clauses.length ≤ 1 ∧ ETHC1Max.kmax I = 1 := by
  classical
  have hnil : ∀ C ∈ I.clauses, C = [] := by
    intro C _
    refine List.eq_nil_iff_forall_not_mem.2 (fun l _ => ?_)
    have := l.var.isLt
    omega
  refine ⟨?_, ?_⟩
  · have hsub : (I.clauses.map List.toFinset).toFinset ⊆ {∅} := by
      intro s hs
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
      rw [hnil C hC]
      simp
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hI.2, List.length_map, Finset.card_singleton] at h1
    exact h1
  · refine le_antisymm (max_le le_rfl ((foldr_max_le 0 _ (fun x hx => ?_)).trans (Nat.zero_le 1)))
      (one_le_kmax I)
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
    rw [hnil C hC]
    rfl

/-! ## The exponent -/

theorem Eref_le_expo (k n m : ℕ) : ClosureETH.Eref k n m ≤ ReaderETHC.expo k n m := by
  have ha : (if 2 ≤ n then (k : ℝ) ^ 2 * n * Real.logb 2 (Real.logb 2 n) / Real.sqrt (Real.logb 2 n)
      else 0) = (if 3 ≤ n then MainResults.expN k n else 0) := by
    by_cases h3 : 3 ≤ n
    · rw [if_pos (by omega), if_pos h3]; rfl
    · rw [if_neg h3]
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2]
        have : n = 2 := by omega
        subst this
        simp [Real.logb_self_eq_one]
      · rw [if_neg h2]
  simp only [ReaderETHC.expo, ClosureETH.Eref]
  rw [ha]
  by_cases hm : m ≤ 1
  · rw [if_pos hm]; exact min_le_left _ _
  · rw [if_neg hm, if_pos (show 2 ≤ m by omega)]; rfl

/-! ## The time -/

/-- The constant for the junk case `n = 0`. -/
noncomputable def Jc (C : ℕ) : ℕ := MainResults.timeMin C 1 4 4 + MainResults.timeMin C 1 5 4 + 4 ^ 27

theorem main_time (n m k S y3 z u t₁ tM : ℕ) (hk : 1 ≤ k) (hS : S ≤ n + 4)
    (hy3 : y3 = k + 1 + (n + 4 + 1 + (m + 4) * (k * (S + 1)))) (hz : z = n + 4 + 1) (hu : u = n + 1)
    (ht₁ : t₁ ≤ 2 ^ 17 * (n + m + k + 2) ^ 9) :
    t₁ + 2 * (y3 + 1) + tM + 2 * (z + 1) + (2 * u + 10) ≤ tM + (n + m + k + 2) ^ 27 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + m + k + 2 := ⟨_, rfl⟩
  rw [← hN] at ht₁ ⊢
  have hN2 : 2 ≤ N := by omega
  have q3 : k * (S + 1) ≤ N * (3 * N) := Nat.mul_le_mul (by omega) (by omega)
  have q4 : (m + 4) * (k * (S + 1)) ≤ (3 * N) * (N * (3 * N)) := Nat.mul_le_mul (by omega) q3
  have e2 : (3 * N) * (N * (3 * N)) = 9 * (N * N * N) := by ring
  rw [e2] at q4
  have hNN : N ≤ N * N := Nat.le_mul_self N
  have hNNN : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ (by omega)
  have e5 : N ^ 9 = (N * N * N) * (N * N * N) * (N * N * N) := by ring
  have e27 : N ^ 27 = N ^ 18 * ((N * N * N) * (N * N * N) * (N * N * N)) := by ring
  have h18 : 2 ^ 18 ≤ N ^ 18 := Nat.pow_le_pow_left hN2 18
  rw [e5] at ht₁
  rw [e27]
  have hP1 : 1 ≤ N * N * N := by omega
  generalize N * N * N = P at *
  have hPP : P ≤ P * P := Nat.le_mul_self P
  have hPPP : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ (by omega)
  generalize P * P * P = P3 at *
  have hM : 2 ^ 18 * P3 ≤ N ^ 18 * P3 := Nat.mul_le_mul_right _ h18
  generalize N ^ 18 * P3 = Q at *
  generalize P * P = P2 at *
  generalize N * N = N2 at *
  subst hy3 hz hu
  omega

theorem junk_time (C n m k' : ℕ) (hn : n = 0) (hm : m ≤ 1) (hk : k' = 1) :
    MainResults.timeMin C k' (m + 4) (n + 4) + (n + m + k' + 2) ^ 27 ≤ Jc C := by
  subst hn hk
  rw [Jc]
  have h34 : 3 ^ 27 ≤ 4 ^ 27 := Nat.pow_le_pow_left (by norm_num) 27
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · subst h0
    rw [show (0 : ℕ) + 4 = 4 from rfl]
    omega
  · subst h1
    rw [show (1 : ℕ) + 4 = 5 from rfl, show (0 : ℕ) + 4 = 4 from rfl]
    omega

theorem final_bound (C C' : ℕ)
    (hC' : ∀ k k' n m : ℕ, 1 ≤ k' → k' ≤ k → k' ≤ 2 * n → n ≤ k' * m → m ≤ (2 * n + 1) ^ k' →
      (MainResults.timeMin C k' (m + 4) (n + 4) : ℝ) + ((n + m + k' + 2 : ℕ) : ℝ) ^ 27 ≤
        (2 : ℝ) ^ ((C' : ℝ) * (ClosureETH.Eref k n m + 1)))
    (k : ℕ) (I : ReaderETHC.Inst) (hI : ReaderETHC.IsKCNF k I) (hA : ReaderETHC.AllOccur I) :
    MainResults.timeMin C (ETHC1Max.kmax I) (I.clauses.length + 4) (I.n + 4) +
        (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 27 ≤
      ⌈((2 : ℝ) ^ C' + (Jc C : ℝ)) *
        (2 : ℝ) ^ (((C' : ℝ) + 1) * ReaderETHC.expo k I.n I.clauses.length)⌉₊ := by
  by_cases hn : I.n = 0
  · obtain ⟨hm, hk⟩ := junk I k hI hn
    have hX : ReaderETHC.expo k I.n I.clauses.length = 0 := by
      simp [ReaderETHC.expo, hn, hm]
    rw [hX, mul_zero, Real.rpow_zero, mul_one]
    have hJ : MainResults.timeMin C (ETHC1Max.kmax I) (I.clauses.length + 4) (I.n + 4) +
        (I.n + I.clauses.length + ETHC1Max.kmax I + 2) ^ 27 ≤ Jc C := by
      exact junk_time C I.n I.clauses.length _ hn hm hk
    refine hJ.trans ?_
    have : (Jc C : ℝ) ≤ (2 : ℝ) ^ C' + (Jc C : ℝ) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ C' := by positivity
      linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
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
    have hE := Eref_le_expo k I.n I.clauses.length
    have hE0 := ClosureETH.Eref_nonneg k I.n I.clauses.length
    set E := ClosureETH.Eref k I.n I.clauses.length
    set X := ReaderETHC.expo k I.n I.clauses.length
    have hC0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg C'
    have h1 : (2 : ℝ) ^ ((C' : ℝ) * (E + 1)) ≤ (2 : ℝ) ^ C' * (2 : ℝ) ^ (((C' : ℝ) + 1) * X) := by
      have e : (C' : ℝ) * (E + 1) = (C' : ℝ) * E + (C' : ℝ) := by ring
      rw [e, Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      nlinarith
    have h2 : (2 : ℝ) ^ C' * (2 : ℝ) ^ (((C' : ℝ) + 1) * X) ≤
        ((2 : ℝ) ^ C' + (Jc C : ℝ)) * (2 : ℝ) ^ (((C' : ℝ) + 1) * X) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (0 : ℝ) ≤ (Jc C : ℝ) := Nat.cast_nonneg _
      linarith
    have h3 := (hb.trans h1).trans h2
    have h4 := h3.trans (Nat.le_ceil _)
    exact_mod_cast h4

/-! ## Assembly -/

/-- **The frozen Main Theorem implies reader C's Theorem 1.** -/
theorem C_thm1_of (h : MainResults.MainTheorem) : type_of% @ReaderETHC.reading_thm_1 := by
  obtain ⟨M, C, hfin, hM⟩ := h
  obtain ⟨C', hC'⟩ := ClosureETH.thm1_bound C 27
  let c1 : tmTr1.Γ tmTr1.k₁ → M.tm.Γ M.tm.k₀ := fun s => M.inputAlphabet.invFun s
  let c2 : (TM2Compose.comp tmTr1 M.tm c1).Γ (TM2Compose.comp tmTr1 M.tm c1).k₁ →
      ETHC2Drop.dropTM.Γ ETHC2Drop.dropTM.k₀ := fun s => M.outputAlphabet s
  refine ⟨TM2Compose.comp (TM2Compose.comp tmTr1 M.tm c1) ETHC2Drop.dropTM c2, Equiv.refl Bool,
    Equiv.refl Bool, ?_, (2 : ℝ) ^ C' + (Jc C : ℝ), (C' : ℝ) + 1, by positivity, by positivity, ?_⟩
  · intro k
    rcases k with (k | k | u) | k | u
    · exact tmTr1_fin k
    · exact hfin k
    · exact hfin M.tm.k₀
    · exact (inferInstance : Finite Bool)
    · exact (inferInstance : Finite Bool)
  · intro k I hI hA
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
    refine ⟨TM2Compose.TM2OutputsInTime.mono
      (ETHCClosure.outputs_map_id (ETHC2Closure.outputs_cast hB rfl ho) _ (fun _ => rfl)) ?_⟩
    have hS : Nat.size (I.n + 4) ≤ I.n + 4 := Nat.size_le.2 Nat.lt_two_pow_self
    refine le_trans (main_time I.n I.clauses.length (ETHC1Max.kmax I) (Nat.size (I.n + 4)) _ _ _ t₁ _
      hk1 hS ?_ ?_ ?_ ht₁) ?_
    · exact (encInput_length_k _ _).trans (by rw [ClosureETH.pad4_length, ETHC2Closure.toFrozen_length])
    · exact (List.length_map _).trans (by simp [MainResults.binary])
    · simp [MainResults.binary]
    · rw [ClosureETH.pad4_length, ETHC2Closure.toFrozen_length]
      exact final_bound C C' hC' k I hI hA

/-- **Reader C's Theorem 1, from the frozen Main Theorem.** -/
theorem closure_C_thm1 : type_of% @ReaderETHC.reading_thm_1 :=
  C_thm1_of MainResults.mainTheorem

end ETHC1Assemble

#print axioms ETHC1Assemble.closure_C_thm1
#print axioms ETHC1Assemble.C_thm1_of
