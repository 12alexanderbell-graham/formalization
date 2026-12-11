import C3.Compile
import C3.FPStr
import C3.Defs
import Closure.Bridge3Final

/-! # A5 paper 3: blind reader A's Theorem C from Anthropic's frozen `Theorem_C`, CONDITIONAL on `ParserHyp`
(run 2026-12-11T1828Z)

**Not a closure.** `ParserHyp` (the stub `fp_readerC` of `Iface.lean`) is false in general (writer X3, `Parse.lean`
docstring): reader A writes `t` in binary and the `j_i` unpadded, so its string can be exponentially shorter than the
frozen decoder's input (`N` residues of `ZMod (2^t)`, each with its modulus), and a frozen decoder polynomial in `t`
need not be polynomial in reader A's string. So this file proves only: frozen Theorem C + `ParserHyp` ⟹ reader A's
Theorem C. Everything else of the chain is proved (X1 `C3.machine_of_polyTimeStr`, X2 `C3.polyTimeStr_of_fp`, the
probability glue below); the open link is the time measure.

`thmC_A` proves reader A's `reading_thm_C` (`runs/2026-12-11T0028Z/A/lat3/A/reading.lean:676`) from the frozen
`QL.P03.Theorem_C`. The chain:
1. the frozen decoder `secret` is `FP`; `fp_readerC` (X3) gives an `FP` function `F` of reader A's input string that
   writes `outC (secret …)` on every `inputC k N q t a j z`; `polyTimeStr_of_fp` (X2) and `machine_of_polyTimeStr` (X1)
   make it a classical reader-A machine `M` with a polynomial time bound on every input;
2. reader A's constant is `C' = max |C| 1` (referee gap G3; `thmC_const` is the referee's witness `Ref3.thmC_const`,
   copied here): each hypothesis of reader A with `C'` gives the frozen one with `C`;
3. the frozen `Z` is reader A's `κ` read as rational vectors (`Bridge3.ZofA`); its support condition is reader A's by
   `Bridge3Final.sivpKernel_A` (glue G5);
4. `Bridge3.failA_eq`: reader A's failure probability is `failA` with `1 - successProb`; that is at most `failA` with
   the indicator that `secret` misses the secret (`M` outputs `outC (secret …)`, which reader A decodes to the secret
   when it is the secret: `decodeExact_outC`); and `Bridge3Final.failC_A` turns the latter into the frozen probability.
-/

open QL QL.Common QL.P03 ReaderLat3A Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace C3

/-- (Referee witness W3 of run 2026-12-11T1028Z, `Ref3.thmC_const`, copied.) The frozen constant `C : ℝ` has no sign;
with `C' = max |C| 1` each hypothesis of the reader (with `C'`) gives the frozen one (with `C`). -/
theorem thmC_const (C : ℝ) :
    0 < max |C| 1 ∧ ∀ (N k q p : ℕ) (α γ L : ℝ), 2 ≤ q → 0 < α → 1 ≤ γ →
      (max |C| 1 ≤ N → C ≤ N) ∧
      (max |C| 1 * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N) → C * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N)) ∧
      (max |C| 1 * γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α →
        C * γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α) ∧
      (max |C| 1 ≤ N → Real.logb 2 (max |C| 1 * N / α) ≤ p → Real.logb 2 (C * N / α) ≤ p) := by
  have hC1 : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  refine ⟨lt_of_lt_of_le one_pos (le_max_right _ _), fun N k q p α γ L hq hα hγ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; linarith
  · intro h
    have : C * Real.sqrt N ≤ max |C| 1 * Real.sqrt N := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
    linarith
  · intro h
    have hqpos : (0 : ℝ) < (q : ℝ) ^ ((k : ℝ) / N) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _
    have hx : 0 ≤ γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N) := by
      have := Real.sqrt_nonneg L; positivity
    have : C * (γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N)) ≤
        max |C| 1 * (γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N)) := mul_le_mul_of_nonneg_right hC1 hx
    nlinarith
  · intro hN h
    by_cases hC0 : C = 0
    · subst hC0; simp
    have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
    have hpos : 0 < |C| * N / α := by
      have := abs_pos.2 hC0; positivity
    have habs : Real.logb 2 (C * N / α) = Real.logb 2 (|C| * N / α) := by
      have e : |C * N / α| = |C| * N / α := by
        rw [abs_div, abs_mul, abs_of_pos hα, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
      simp only [Real.logb]
      rw [← Real.log_abs (C * N / α), e]
    rw [habs]
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) hpos ?_) h
    have : |C| ≤ max |C| 1 := le_max_left _ _
    have hNα : 0 ≤ (N : ℝ) / α := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right this hNα

/-! ## Reader A's decoder reads `outC` back -/

theorem foldl_natBits (n : ℕ) : ∀ (m acc : ℕ),
    ((List.range m).reverse.map (fun i => n.testBit i)).foldl (fun acc b => 2 * acc + b.toNat) acc =
      acc * 2 ^ m + n % 2 ^ m
  | 0, acc => by simp [Nat.mod_one]
  | m + 1, acc => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.foldl_cons, foldl_natBits n m, Nat.mod_pow_succ, Nat.toNat_testBit, pow_succ]
    ring

theorem natBits_length (n : ℕ) : (natBits n).length = n.size := by simp [natBits]

theorem decNat_encNat_append (n : ℕ) (l : List Bool) : decNat (encNat n ++ l) = some (n, l) := by
  have htw : ((encNat n ++ l).takeWhile id) = List.replicate n.size true := by
    rw [encNat, List.append_assoc, List.cons_append, List.takeWhile_append]
    have h1 : (List.replicate n.size true).takeWhile id = List.replicate n.size true :=
      List.takeWhile_eq_self_iff.2 (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl)
    rw [h1]
    simp
  simp only [decNat, htw, List.length_replicate]
  have hd : (encNat n ++ l).drop n.size = false :: (natBits n ++ l) := by
    rw [encNat, List.append_assoc, List.drop_append_of_le_length (by simp)]
    simp
  rw [hd]
  simp only [List.length_append, natBits_length, Nat.le_add_right, ↓reduceIte, Option.some.injEq,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [List.take_append_of_le_length (by rw [natBits_length]), List.take_of_length_le (by rw [natBits_length]),
      natBits, foldl_natBits, Nat.mod_eq_of_lt (Nat.lt_size_self _)]
    simp
  · rw [List.drop_append_of_le_length (by rw [natBits_length]), List.drop_of_length_le (by rw [natBits_length])]
    simp

theorem decMany_encNat (xs : List ℕ) (l : List Bool) :
    decMany decNat xs.length ((xs.map encNat).flatten ++ l) = some (xs, l) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [decMany, decNat_encNat_append, ih]

theorem decodeExact_outC {k q : ℕ} (s : Fin k → Fin q) :
    outputIsSecret k q s (outC (Bridge3.toZMod s)) := by
  unfold outputIsSecret outC decodeExact
  have hv : ∀ l, (Bridge3.toZMod s l).val = (s l : ℕ) := fun l => by
    have : NeZero q := ⟨by have := (s l).pos; omega⟩
    simp only [Bridge3.toZMod, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (s l).isLt
  have hl : (List.ofFn fun l => encNat (Bridge3.toZMod s l).val) =
      (List.ofFn fun l => (s l : ℕ)).map encNat := by
    rw [List.map_ofFn]; congr 1; funext l; simp [hv]
  have := decMany_encNat (List.ofFn fun l => (s l : ℕ)) []
  rw [List.length_ofFn, List.append_nil] at this
  rw [hl, this]

/-! ## Monotonicity of reader A's failure probability in the failure indicator -/

theorem failA_mono (k N q t : ℕ) (α : ℝ) (s : Fin k → Fin q)
    (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ))
    (f f' : (Fin N → Fin k → Fin q) → (Fin N → Fin (2 ^ t)) → (Fin N → Fin N → ℤ) → ℝ≥0∞)
    (h : ∀ a j z, f a j z ≤ f' a j z) :
    Bridge3.failA k N q t α s κ f ≤ Bridge3.failA k N q t α s κ f' := by
  unfold Bridge3.failA
  gcongr with a _ j _
  exact h _ _ _

/-! ## The assembly -/

/-- The stub `fp_readerC` of `Iface.lean` (false in general; see the module docstring). -/
def ParserHyp : Prop := ∀ (secret : SecretFn), SecretFP secret →
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (k N q t : ℕ) (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 1 ≤ q →
        F (inputC k N q t a j z) = outC (secret (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ)))

theorem thmC_A (hC : QL.P03.Theorem_C) (fp_readerC : ParserHyp) : type_of% @ReaderLat3A.reading_thm_C := by
  obtain ⟨C, secret, hsec, hprob⟩ := hC
  obtain ⟨F, hFfp, hFspec⟩ := fp_readerC (fun {N k q p} => @secret N k q p) hsec
  obtain ⟨M, cP, eP, hcl, hM⟩ := machine_of_polyTimeStr F (polyTimeStr_of_fp F hFfp)
  obtain ⟨hC'pos, hconst⟩ := thmC_const C
  refine ⟨max |C| 1, M, cP, eP, hC'pos, hcl, fun x => (hM x).1, ?_⟩
  intro N k q α γ ε hN hk hkN hq hqk hlogq hα hγ hε hε1 hbound t ht s κ hκ
  have : NeZero q := ⟨by omega⟩
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      norm_num at hkN; linarith
    · exact h0
  obtain ⟨c1, c2, c3, c4⟩ := hconst N k q t α γ (N * Real.log (N / ε)) hq hα hγ
  -- the frozen support condition, from reader A's
  have hsupp : ∀ A, ∀ z ∈ (Bridge3.ZofA κ A).support, IsSIVP γ (kernelLattice A) z := by
    intro A z hz
    unfold Bridge3.ZofA at hz
    rw [PMF.support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact (Bridge3Final.sivpKernel_A A γ z').2 (hκ _ z' hz')
  have hfr := hprob N k q t α γ ε (c1 hN) hk hkN hq (c2 hqk) hlogq hα hγ hε hε1 (c3 hbound) (c4 hN ht)
    (Bridge3.toZMod s) (Bridge3.ZofA κ) hsupp
  rw [Bridge3.failA_eq]
  refine le_trans (failA_mono k N q t α s κ _ (fun a j z =>
      if secret (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ)) = Bridge3.toZMod s then 0 else 1) ?_) ?_
  · intro a j z
    split_ifs with hg
    · have hF := hFspec k N q t a j z hk hN1 (by omega)
      have h1 := (hM (inputC k N q t a j z)).2 (outputIsSecret k q s)
        (by rw [hF, hg]; exact decodeExact_outC s)
      rw [h1, tsub_self]
    · exact tsub_le_self
  · rw [← Bridge3Final.failC_A α hα s κ (fun x => secret x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (2 : ℝ) ^ (-(N : ℝ) / 8) = (2 : ℝ) ^ (-N / 8 : ℝ) := by norm_num
    rw [e]
    linarith

example (hC : QL.P03.Theorem_C) (h : ParserHyp) : type_of% @ReaderLat3A.reading_thm_C := thmC_A hC h

end C3

#print axioms C3.thmC_A
