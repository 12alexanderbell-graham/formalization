import Challenge
import Closure.ETHC1Strong
import Closure.ETHABCompose
import Closure.ETHABInst
import Closure.ETHStrip

/-!
# Reader B's three readings from the frozen statements (run 2026-12-10T2028Z, project eth)

Reader B's machine is `idTM Sym ; tmB ; M ; stripTM`: reader B's word (4-symbol alphabet, `n` in
binary, any listing of the clause set) is translated by `ETHBFront.tmB` into reader C's Bool word
`encInst (toC n cs)`, reader C's machine `M` (closed in runs 1628Z/1828Z/2028Z) runs on it, and
`ETHStrip.stripTM` turns C's fixed-width output `bitsFixed w c` into B's `Nat.bits c`.

* `core_run`: the run of the composite and its time, for any C machine `M`.
* `overhead_le`: the front end, the composition overheads and the strip cost at most
  `1000 (n + m + K + 3)^6` steps (`m` clauses of at most `K` literals).
* ETH and Theorem 2: for 3-CNFs `m ≤ (2n+1)^3`, so the overhead is `≤ D (n+1)^18 ≤ D a 2^{δ n}`.
* Theorem 1: `N = 3`, `c = 2 ⌈A⌉₊ + 3 B` (`A`, `B` from `ETHC1Strong.C_thm1_strong`); the overhead is
  absorbed by the slack `N'^20` there, and `Eref ≥ 1/2` for `n, m ≥ 3` turns `A 2^{B (E+1)}` into
  `2^{c E}`.
-/

open Turing

namespace ETHBAssemble

set_option linter.unusedSectionVars false

/-! ## The composite machine -/

section Core

variable (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)

/-- Front-end output letters to `M`'s input letters (front-end outputs only `Sum.inr` letters). -/
def cM : ETHBFront.tmB.Γ ETHBFront.tmB.k₁ → M.Γ M.k₀ :=
  fun x => eIn.symm (Sum.elim (fun _ => false) id (x : ETHBFront.G))

/-- `idTM Sym ; tmB ; M`. -/
noncomputable abbrev pB : FinTM2 :=
  ETHABCompose.pre ReaderETHB.Sym ETHBFront.tmB (fun s => (Sum.inl s : ETHBFront.G)) M (cM M eIn)

/-- `idTM Sym ; tmB ; M ; stripTM`. -/
noncomputable abbrev full : FinTM2 :=
  TM2Compose.comp (pB M eIn) ETHStrip.stripTM (fun s => (eOut s : Bool))

theorem full_fin (hfin : ∀ k, Finite (M.Γ k)) : ∀ k, Finite ((full M eIn eOut).Γ k) := by
  intro k
  rcases k with k | k | u
  · exact ETHABCompose.pre_fin ReaderETHB.Sym ETHBFront.tmB _ M (cM M eIn)
      (fun _ => (inferInstance : Finite ETHBFront.G)) hfin k
  · exact (inferInstance : Finite Bool)
  · exact (inferInstance : Finite Bool)

/-- Reader B's algorithm built from reader C's machine `M`. -/
noncomputable def algo (hfin : ∀ k, Finite (M.Γ k)) : ReaderETHB.Algo where
  tm := full M eIn eOut
  inAlpha := ETHABCompose.inEquiv ReaderETHB.Sym ETHBFront.tmB
    (fun s => (Sum.inl s : ETHBFront.G)) M (cM M eIn)
  outAlpha := Equiv.refl Bool
  allFinite := fun k => ⟨@Fintype.ofFinite _ (full_fin M eIn eOut hfin k)⟩

theorem map_cM : ∀ l : List Bool,
    l.map eIn.symm = (l.map (Sum.inr : Bool → ETHBFront.G)).map (cM M eIn)
  | [] => rfl
  | _ :: l => congrArg₂ List.cons rfl (map_cM l)

/-- **The run of the composite.** -/
theorem core_run (hfin : ∀ k, Finite (M.Γ k)) (n : ℕ) (cs : List (List (ReaderETHB.Lit n)))
    (w c t : ℕ) (hc : c < 2 ^ w)
    (hM : ReaderETHC.HaltsWithOutput M eIn eOut (ReaderETHC.encInst (ETHBFront.toC n cs))
      (ReaderETHC.bitsFixed w c) t) :
    ∃ T : ℕ, T ≤ t + (1 + 2 * ((ETHBFront.wB n cs).length + 1) +
        100 * (n + (ETHBFront.wB n cs).length + 1) ^ 2 +
        2 * ((ReaderETHC.encInst (ETHBFront.toC n cs)).length + 1) + 2 * (w + 1) + (3 * w + 5)) ∧
      ReaderETHB.Runs (algo M eIn eOut hfin) (ETHBFront.wB n cs) (Nat.bits c) T := by
  obtain ⟨tF, htF, ⟨hF⟩⟩ := ETHBFront.tmB_outputs n cs
  obtain ⟨hM⟩ := hM
  have hM' : TM2OutputsInTime M
      (((ReaderETHC.encInst (ETHBFront.toC n cs)).map Sum.inr).map (cM M eIn))
      (some ((ReaderETHC.bitsFixed w c).map eOut.symm)) t :=
    ETHC2Closure.outputs_cast hM (map_cM M eIn _) rfl
  have hP := ETHABCompose.pre_outputs ReaderETHB.Sym ETHBFront.tmB
    (fun s => (Sum.inl s : ETHBFront.G)) M (cM M eIn) (ETHBFront.wB n cs) _ _ tF t hF hM'
  obtain ⟨tS, htS, ⟨hS⟩⟩ := ETHStrip.stripTM_outputs w c hc
  have e : ∀ l : List Bool, (l.map eOut.symm).map (fun s => (eOut s : Bool)) = l := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, Equiv.apply_symm_apply, ih]
  have hS' : TM2OutputsInTime ETHStrip.stripTM
      (((ReaderETHC.bitsFixed w c).map eOut.symm).map (fun s => (eOut s : Bool)))
      (some (Nat.bits c)) tS :=
    ETHC2Closure.outputs_cast hS (e _).symm rfl
  have hFull := TM2Compose.outputsInTime (M₁ := pB M eIn) (M₂ := ETHStrip.stripTM)
    (fun s => (eOut s : Bool)) _ _ _ _ _ hP hS'
  have hl : (ETHBFront.wB n cs) = (ETHBFront.wB n cs).map (Equiv.refl ReaderETHB.Sym).symm := by
    simp
  have ho : (some (Nat.bits c) : Option (List Bool)) =
      some ((Nat.bits c).map (Equiv.refl Bool).symm) := by simp
  refine ⟨_, ?_, ⟨ETHC2Closure.outputs_cast (tm := full M eIn eOut) hFull hl ho⟩⟩
  have h1 : ((ReaderETHC.encInst (ETHBFront.toC n cs)).map (Sum.inr : Bool → ETHBFront.G)).length =
      (ReaderETHC.encInst (ETHBFront.toC n cs)).length := List.length_map _
  have h2 : ((ReaderETHC.bitsFixed w c).map eOut.symm).length = w := by
    rw [List.length_map]; simp [ReaderETHC.bitsFixed]
  erw [h1, h2]
  omega

end Core

/-! ## Arithmetic -/

/-- The front end, the two composition overheads and the strip: `≤ 1000 (n + m + K + 3)^6`. -/
theorem overhead_le (n m K Lw Lc w : ℕ) (hw : w ≤ n + 1) (hLw : Lw ≤ (n + 1) * (m + 1) * (K + 3))
    (hLc : Lc ≤ n + 1 + m * (K * (n + 2) + 1)) :
    1 + 2 * (Lw + 1) + 100 * (n + Lw + 1) ^ 2 + 2 * (Lc + 1) + 2 * (w + 1) + (3 * w + 5) ≤
      1000 * (n + m + K + 3) ^ 6 := by
  obtain ⟨P, hP⟩ : ∃ P, P = n + m + K + 3 := ⟨_, rfl⟩
  rw [← hP]
  have hP1 : 1 ≤ P := by omega
  have hw3 : (n + 1) * (m + 1) * (K + 3) ≤ P * P * P :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hmK : m * (K * (n + 2) + 1) ≤ P * (P * P + 1) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  have e3 : P * P * P = P ^ 3 := by ring
  have e3' : P * (P * P + 1) = P ^ 3 + P := by ring
  have a3 : P ≤ P ^ 3 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 3 := Nat.pow_le_pow_right hP1 (by norm_num)
  have a6 : P ^ 3 ≤ P ^ 6 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hsq : (n + Lw + 1) ^ 2 ≤ (2 * P ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e6 : (2 * P ^ 3) ^ 2 = 4 * P ^ 6 := by ring
  omega

/-- For 3-CNFs (`m ≤ (2n+1)^3`, `K = 3`): `1000 (n + m + 6)^6 ≤ D (n+1)^18`. -/
theorem poly3 (n m : ℕ) (hm : m ≤ (2 * n + 1) ^ 3) :
    1000 * (n + m + 3 + 3) ^ 6 ≤ 7529536000 * (n + 1) ^ 18 := by
  have h1 : (2 * n + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have e1 : (2 * (n + 1)) ^ 3 = 8 * (n + 1) ^ 3 := by ring
  have h2 : n + 1 ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hP : n + m + 3 + 3 ≤ 14 * (n + 1) ^ 3 := by omega
  have h6 : (n + m + 3 + 3) ^ 6 ≤ (14 * (n + 1) ^ 3) ^ 6 := Nat.pow_le_pow_left hP 6
  have e6 : (14 * (n + 1) ^ 3) ^ 6 = 7529536 * (n + 1) ^ 18 := by ring
  omega

/-- The overhead of Theorem 1 fits in the slack `N^20` of `C_thm1_strong`. -/
theorem slack20 (N : ℕ) (hN : 3 ≤ N) : 1000 * (N + 1) ^ 6 ≤ N ^ 20 := by
  have h1 : (N + 1) ^ 6 ≤ (2 * N) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have e1 : (2 * N) ^ 6 = 64 * N ^ 6 := by ring
  have h14 : 3 ^ 14 ≤ N ^ 14 := Nat.pow_le_pow_left hN 14
  have e20 : N ^ 20 = N ^ 14 * N ^ 6 := by ring
  have h3 : (64000 : ℕ) * N ^ 6 ≤ N ^ 14 * N ^ 6 :=
    Nat.mul_le_mul_right _ (le_trans (by norm_num) h14)
  omega

/-- The real-number time bound for ETH and Theorem 2. -/
theorem time3 {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (a n T t X : ℕ)
    (ha : ((n : ℝ) + 1) ^ 18 ≤ a * (2 : ℝ) ^ (δ * n)) (hT : T ≤ t + X)
    (hX : X ≤ 7529536000 * (n + 1) ^ 18) (ht : t = ⌈C * (2 : ℝ) ^ (δ * n)⌉₊) :
    (T : ℝ) ≤ (7529536000 * a + C + 1) * (2 : ℝ) ^ (δ * n) := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hδ.le (Nat.cast_nonneg n))
  have ht' : (t : ℝ) < C * (2 : ℝ) ^ (δ * n) + 1 := by
    rw [ht]; exact Nat.ceil_lt_add_one (by positivity)
  have hX' : (X : ℝ) ≤ 7529536000 * (((n : ℝ) + 1) ^ 18) := by exact_mod_cast hX
  have hT' : (T : ℝ) ≤ t + X := by exact_mod_cast hT
  have hD : 7529536000 * (((n : ℝ) + 1) ^ 18) ≤ 7529536000 * (a * (2 : ℝ) ^ (δ * n)) :=
    mul_le_mul_of_nonneg_left ha (by norm_num)
  generalize (2 : ℝ) ^ (δ * n) = y at *
  have e : (7529536000 * (a : ℝ) + C + 1) * y = 7529536000 * (a * y) + C * y + y := by ring
  rw [e]
  linarith

/-- `Eref ≥ 1/2` once `n, m ≥ 3` and `k ≥ 1`. -/
theorem Eref_ge (k n m : ℕ) (hk : 1 ≤ k) (hn : 3 ≤ n) (hm : 3 ≤ m) :
    1 / 2 ≤ ClosureETH.Eref k n m := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have side : ∀ x : ℕ, 3 ≤ x → 0 < √(MainResults.lg x) ∧ √(MainResults.lg x) ≤ x := by
    intro x hx
    have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have h1 := ClosureETH.lg_ge_three_halves hx'
    have h2 := ClosureETH.lg_natCast_le x
    refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩⟩
  simp only [ClosureETH.Eref, hn, (show 2 ≤ m by omega), ite_true]
  apply le_min
  · obtain ⟨hs0, hs⟩ := side n hn
    have hL := ClosureETH.lglg_ge_half (show (3 : ℝ) ≤ n by exact_mod_cast hn)
    rw [MainResults.expN, le_div_iff₀ hs0]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : (n : ℝ) * (1 / 2) ≤ (k : ℝ) ^ 2 * n * MainResults.lg (MainResults.lg n) := by
      have := mul_le_mul hk2 (mul_le_mul_of_nonneg_left hL hn0) (by positivity) (by positivity)
      linarith
    linarith
  · obtain ⟨hs0, hs⟩ := side m hm
    rw [MainResults.expM, le_div_iff₀ hs0]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (m : ℝ) ≤ (k : ℝ) * m := le_mul_of_one_le_left hm0 hk'
    linarith

/-- `A 2^{B (E+1)} ≤ 2^{(2 ⌈A⌉₊ + 3 B) E}` for `E ≥ 1/2`. -/
theorem absorb (A B E : ℝ) (_hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 1 / 2 ≤ E) :
    A * (2 : ℝ) ^ (B * (E + 1)) ≤ (2 : ℝ) ^ ((2 * (⌈A⌉₊ : ℝ) + 3 * B) * E) := by
  have ha : A ≤ (2 : ℝ) ^ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ⌈A⌉₊ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A⌉₊)).le
    linarith
  have ha0 : (0 : ℝ) ≤ (⌈A⌉₊ : ℝ) := Nat.cast_nonneg _
  calc A * (2 : ℝ) ^ (B * (E + 1))
      ≤ (2 : ℝ) ^ ((⌈A⌉₊ : ℕ) : ℝ) * (2 : ℝ) ^ (B * (E + 1)) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (2 : ℝ) ^ ((⌈A⌉₊ : ℝ) + B * (E + 1)) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ ((2 * (⌈A⌉₊ : ℝ) + 3 * B) * E) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith

/-! ## Instance facts -/

theorem cs_len' {n k : ℕ} (cs : List (List (ReaderETHB.Lit n)))
    (hI : ∀ C ∈ (ETHBFront.toC n cs).clauses, C.length ≤ k) : ∀ c ∈ cs, c.length ≤ k := by
  intro c hc
  have := hI (c.map ETHBFront.toLit) (List.mem_map_of_mem hc)
  calc c.length = (c.map ETHBFront.toLit).length := (List.length_map _).symm
    _ ≤ k := this

theorem cs_len {n k : ℕ} (cs : List (List (ReaderETHB.Lit n)))
    (hI : ReaderETHC.IsKCNF k (ETHBFront.toC n cs)) : ∀ c ∈ cs, c.length ≤ k :=
  cs_len' cs (fun C hC => (hI.1 C hC).2)

theorem toC_len {n : ℕ} (cs : List (List (ReaderETHB.Lit n))) :
    (ETHBFront.toC n cs).clauses.length = cs.length := by simp [ETHBFront.toC]

/-- The machine on 3-CNFs, for ETH (`f = satBit`, width 1) and Theorem 2 (`f = count`, width
`n + 1`). -/
theorem solve3 (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)
    (hfin : ∀ k, Finite (M.Γ k)) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (f : ∀ n, ReaderETHB.CNF n → ℕ) (wd : ℕ → ℕ) (hwd : ∀ n, wd n ≤ n + 1)
    (hf : ∀ n (F : ReaderETHB.CNF n), f n F < 2 ^ wd n)
    (hM : ∀ n (F : ReaderETHB.CNF n) (cs : List (List (ReaderETHB.Lit n))),
      ReaderETHB.IsKCNF 3 F → (cs.map List.toFinset).Nodup → (∀ c ∈ cs, c.Nodup) →
      F = (cs.map List.toFinset).toFinset →
      ReaderETHC.HaltsWithOutput M eIn eOut (ReaderETHC.encInst (ETHBFront.toC n cs))
        (ReaderETHC.bitsFixed (wd n) (f n F)) ⌈C * (2 : ℝ) ^ (δ * n)⌉₊) :
    ∃ C' : ℝ, ∀ (n : ℕ) (F : ReaderETHB.CNF n) (w : List ReaderETHB.Sym),
      ReaderETHB.IsKCNF 3 F → ReaderETHB.Encodes F w →
      ∃ T : ℕ, ReaderETHB.Runs (algo M eIn eOut hfin) w (Nat.bits (f n F)) T ∧
        (T : ℝ) ≤ C' * (2 : ℝ) ^ (δ * n) := by
  obtain ⟨a, ha⟩ := ClosureETH.pow_le_exp 18 hδ
  refine ⟨7529536000 * a + C + 1, ?_⟩
  rintro n F w hF ⟨cs, h1, h2, h3, rfl⟩
  have hI := ETHABInst.B_isKCNF F hF cs h1 h2 h3
  have hlen := cs_len cs hI
  obtain ⟨T, hT, hR⟩ := core_run M eIn eOut hfin n cs (wd n) (f n F) _ (hf n F)
    (hM n F cs hF h1 h2 h3)
  refine ⟨T, hR, ?_⟩
  have hm := ETHCTrans.clauses_length_le _ hI
  rw [toC_len] at hm
  have hc := ETHC1Assemble.encInst_length_le (ETHBFront.toC n cs) 3
    (fun C hC => (hI.1 C hC).2)
  rw [toC_len] at hc
  have hw := ETHABInst.B_w_len cs hlen
  have ho := overhead_le n cs.length 3 _ _ (wd n) (hwd n) hw hc
  have hp := poly3 n cs.length hm
  exact time3 hδ hC a n T _ _ (ha n) hT (ho.trans hp) rfl

/-! ## The three readings -/

theorem count_lt {n : ℕ} (F : ReaderETHB.CNF n) : ReaderETHB.count F < 2 ^ (n + 1) := by
  have h1 : ReaderETHB.count F ≤ 2 ^ n := by
    unfold ReaderETHB.count
    calc Nat.card {a : Fin n → Bool // ReaderETHB.Sat a F} ≤ Nat.card (Fin n → Bool) :=
          Finite.card_subtype_le _
      _ = 2 ^ n := by simp
  have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem satBit_lt {n : ℕ} (F : ReaderETHB.CNF n) : ReaderETHB.satBit F < 2 ^ 1 := by
  unfold ReaderETHB.satBit; split_ifs <;> norm_num

theorem encDec_eq {n : ℕ} (F : ReaderETHB.CNF n) (cs : List (List (ReaderETHB.Lit n)))
    (h3 : F = (cs.map List.toFinset).toFinset) :
    ReaderETHC.encDec (ETHBFront.toC n cs) = ReaderETHC.bitsFixed 1 (ReaderETHB.satBit F) := by
  rw [ReaderETHC.encDec, ETHABInst.B_count F cs h3]
  unfold ReaderETHB.satBit
  split_ifs with h <;> simp [ReaderETHC.bitsFixed, h]

theorem B_eth_of (h : MainResults.ETHIsFalse) : ¬ ReaderETHB.ETH := by
  rintro ⟨δ, hδ, hno⟩
  apply hno
  have hC : ∃ (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool),
      (∀ k, Finite (tm.Γ k)) ∧ ∃ C : ℝ, 0 < C ∧ ∀ I : ReaderETHC.Inst, ReaderETHC.IsKCNF 3 I →
        ReaderETHC.HaltsWithOutput tm eIn eOut (ReaderETHC.encInst I) (ReaderETHC.encDec I)
          ⌈C * (2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊ := by
    by_contra hne
    exact ETHCClosure.C_eth_of h ⟨δ, hδ, hne⟩
  obtain ⟨M, eIn, eOut, hfin, C, hC0, hM⟩ := hC
  obtain ⟨C', hC'⟩ := solve3 M eIn eOut hfin hδ hC0 (fun _ F => ReaderETHB.satBit F) (fun _ => 1)
    (fun _ => by omega) (fun _ F => satBit_lt F) (fun n F cs hF h1 h2 h3 => by
      have := hM _ (ETHABInst.B_isKCNF F hF cs h1 h2 h3)
      rw [encDec_eq F cs h3] at this
      exact this)
  exact ⟨algo M eIn eOut hfin, C', hC'⟩

theorem B_thm2_of (h : MainResults.MainTheorem) : type_of% @ReaderETHB.reading_thm_2 := by
  intro δ hδ
  obtain ⟨M, eIn, eOut, hfin, C, hC0, hM⟩ :=
    ETHC2Closure.C_thm2_of_translator ETHC2Assemble.translator h δ hδ
  obtain ⟨C', hC'⟩ := solve3 M eIn eOut hfin hδ hC0 (fun _ F => ReaderETHB.count F)
    (fun n => n + 1) (fun _ => le_rfl)
    (fun _ F => count_lt F)
    (fun n F cs hF h1 h2 h3 => by
      have := hM _ (ETHABInst.B_isKCNF F hF cs h1 h2 h3)
      rw [ETHABInst.B_count F cs h3] at this
      exact this)
  exact ⟨algo M eIn eOut hfin, C', hC'⟩


theorem B_thm1_of (h : MainResults.MainTheorem) : type_of% @ReaderETHB.reading_thm_1 := by
  obtain ⟨M, eIn, eOut, hfin, A, B, hA, hB, hM⟩ := ETHC1Strong.C_thm1_strong h
  refine ⟨algo M eIn eOut hfin, 2 * (⌈A⌉₊ : ℝ) + 3 * B, 3, ?_⟩
  rintro k n F w hk hocc ⟨cs, h1, h2, h3, rfl⟩
  have hI := ETHABInst.B_isKCNF F hk cs h1 h2 h3
  have hAO := ETHABInst.B_allOccur F cs h3 hocc
  obtain ⟨t, hrun, hbd⟩ := hM k _ hI hAO
  have hlt : ReaderETHC.countSat (ETHBFront.toC n cs) < 2 ^ (n + 1) := by
    rw [ETHABInst.B_count F cs h3]; exact count_lt F
  obtain ⟨T, hT, hR⟩ := core_run M eIn eOut hfin n cs (n + 1) _ t hlt hrun
  rw [ETHABInst.B_count F cs h3] at hR
  refine ⟨T, hR, fun hn hm => ?_⟩
  have hcard := ETHABInst.B_card F cs h1 h3
  rw [toC_len] at hcard
  rw [← hcard] at hm ⊢
  have hK1 := ETHC1Assemble.one_le_kmax (ETHBFront.toC n cs)
  have hlenK := cs_len' cs (ETHC1Assemble.len_le_kmax (ETHBFront.toC n cs))
  have hw := ETHABInst.B_w_len cs hlenK
  have hc := ETHC1Assemble.encInst_length_le (ETHBFront.toC n cs) _
    (ETHC1Assemble.len_le_kmax (ETHBFront.toC n cs))
  rw [toC_len] at hc
  have ho := overhead_le n cs.length _ _ _ (n + 1) le_rfl hw hc
  have hs := slack20 (n + cs.length + ETHC1Max.kmax (ETHBFront.toC n cs) + 2) (by omega)
  rw [show n + cs.length + ETHC1Max.kmax (ETHBFront.toC n cs) + 2 + 1 =
    n + cs.length + ETHC1Max.kmax (ETHBFront.toC n cs) + 3 by omega] at hs
  have hTN : T ≤ t + (n + cs.length + ETHC1Max.kmax (ETHBFront.toC n cs) + 2) ^ 20 := by omega
  have hTr : ((T : ℕ) : ℝ) ≤
      ((t + (n + cs.length + ETHC1Max.kmax (ETHBFront.toC n cs) + 2) ^ 20 : ℕ) : ℝ) :=
    Nat.cast_le.2 hTN
  rw [Nat.cast_add, Nat.cast_pow] at hTr
  have hnn : (ETHBFront.toC n cs).n = n := rfl
  rw [toC_len, hnn] at hbd
  have hk1 : 1 ≤ k := ETHC1Assemble.k_pos (ETHBFront.toC n cs) k hI hAO (by show 1 ≤ n; omega)
  have hE := Eref_ge k n cs.length hk1 hn hm
  have hab := absorb A B _ hA hB hE
  have hmin : min (ReaderETHB.term1 k n) (ReaderETHB.term2 k cs.length) =
      ClosureETH.Eref k n cs.length := by
    simp only [ClosureETH.Eref, hn, show 2 ≤ cs.length by omega, ite_true]
    rfl
  rw [hmin]
  linarith

/-! ## The closures (the frozen statements are proved in `Challenge`; the replay supplies them) -/

theorem closure_B_eth : type_of% @ReaderETHB.reading_eth_false := B_eth_of MainResults.ethIsFalse
theorem closure_B_thm2 : type_of% @ReaderETHB.reading_thm_2 := B_thm2_of MainResults.mainTheorem
theorem closure_B_thm1 : type_of% @ReaderETHB.reading_thm_1 := B_thm1_of MainResults.mainTheorem

end ETHBAssemble

#print axioms ETHBAssemble.B_eth_of
#print axioms ETHBAssemble.B_thm2_of
#print axioms ETHBAssemble.B_thm1_of
#print axioms ETHBAssemble.closure_B_eth
#print axioms ETHBAssemble.closure_B_thm2
#print axioms ETHBAssemble.closure_B_thm1
