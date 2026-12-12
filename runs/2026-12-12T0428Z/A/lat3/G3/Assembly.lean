import G3.Inv
import G3.Parse
import G3.Prob
import G3.Sivp
import C3.FPStr
import C3.ThmCA

/-! # A: blind reader G's Theorem C from Anthropic's frozen `QL.P03.Theorem_C_detailed` (run 2026-12-12T0428Z).
Statement fixed: the reading's own type.

Reader G gives the algorithm the truncated `b_i` as rationals in lowest terms, without the number `d` of digits. The
plain frozen `Theorem_C` hands its decoder `d` (through `ZMod (2^d)`) and promises nothing at any other number of
digits, so it does not serve as a black box. The detailed form names the decoder, the inversion algorithm
`M.inversion`, and it reads the samples only as rationals (`inversion_congr`). The chain:
1. `M.inversion` is `FP` (the detailed statement); `fp_readerG` (P) gives an `FP` function `F` of reader G's word that
   writes `encSecretZ` of `M.inversion` on the samples written with `P = |w|` digits; `C3.polyTimeStr_of_fp` makes it
   reader G's polynomial-time `TM2` function (`Crypto.Complexity.TM2.PolyTimeStr` is reader G's `Nonempty
   (TM2ComputableInPolyTime id id f)`);
2. the constant is `max |C| 1` (`C3.thmC_const`);
3. `failProb_eq` (Q) writes reader G's failure probability as `Bridge3.failA`; on every outcome, `F` misses only if
   `M.inversion` at `d` digits misses (`inversion_congr`, `fracVec_samplesG`, `den_dvd_two_pow_length`); and
   `Bridge3Final.failC_A` turns that into the frozen probability, which the detailed statement bounds at `p = d`;
4. the support condition is `sivp_G` (S). -/

namespace G3

open QL QL.Common QL.P03 MeasureTheory
open scoped ENNReal

theorem encSecretZ_toZMod {k q : ℕ} (s : Fin k → Fin q) : encSecretZ (Bridge3.toZMod s) = ReaderLat3G.encSecret s := by
  unfold encSecretZ ReaderLat3G.encSecret Bridge3.toZMod
  congr 1; funext j
  congr 2
  exact ZMod.val_cast_of_lt (s j).isLt

theorem failA_mono {k N q t : ℕ} (α : ℝ) (s : Fin k → Fin q)
    (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ))
    (f g : (Fin N → Fin k → Fin q) → (Fin N → Fin (2 ^ t)) → (Fin N → Fin N → ℤ) → ℝ≥0∞)
    (h : ∀ a j z, f a j z ≤ g a j z) : Bridge3.failA k N q t α s κ f ≤ Bridge3.failA k N q t α s κ g := by
  unfold Bridge3.failA
  gcongr with a _ j _ z
  exact h a j z

theorem rows_samplesG {k N q t : ℕ} (P : ℕ) (a : Fin N → Fin k → Fin q) (b : Fin N → ℚ) (j : Fin N → Fin (2 ^ t)) :
    (samplesG P (rowsG a) b).1 = (Bridge3.toSamplesC a j).1 := by
  ext i r
  rfl

theorem thmC_G (hC : QL.P03.Theorem_C_detailed) : type_of% @ReaderLat3G.reading_thm_C := by
  obtain ⟨C, C', ⟨M, hfp⟩, hfinds, -⟩ := hC
  let secret : C3.SecretFn := fun {N k q p} y => M.inversion y.1 y.2
  have hsec : C3.SecretFP secret := hfp
  obtain ⟨F, hFfp, hFspec⟩ := fp_readerG secret hsec
  obtain ⟨hC'pos, hconst⟩ := C3.thmC_const C
  refine ⟨max |C| 1, hC'pos, F, C3.polyTimeStr_of_fp F hFfp, ?_⟩
  intro N k q α γ ε hN hk hkN hq hqk hlogq hα hγ hε hε1 hbound d hd s κ hκ
  have : NeZero q := ⟨by omega⟩
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      norm_num at hkN; linarith
    · exact h0
  obtain ⟨c1, c2, c3, c4⟩ := hconst N k q d α γ (N * Real.log (N / ε)) hq hα hγ
  let κ' : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ) := fun a => κ (rowsG a)
  let g : Samples (ZMod q) (ZMod (2 ^ d)) N k × (Fin N → RatVector N) → Fin k → ZMod q :=
    fun y => M.inversion y.1 y.2
  -- the support condition of the frozen `Z`
  have hsupp : ∀ A', ∀ z ∈ (Bridge3.ZofA κ' A').support, IsSIVP γ (kernelLattice A') z := by
    intro A' z hz
    rw [Bridge3.ZofA, PMF.support_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have h := sivp_G hq (rowsG (Bridge3.colsOf A')) γ hγ t (hκ _ t ht)
    have hA : (Matrix.of fun r i => ((((rowsG (Bridge3.colsOf A') r i : Fin q) : ℕ) : ZMod q))) = A' := by
      ext r i
      simp [rowsG, Bridge3.colsOf]
    rw [hA] at h
    exact h
  have hfr := hfinds N k q d α γ ε (c1 hN) hk hkN hq (c2 hqk) hlogq hα hγ hε hε1 (c3 hbound) (c4 hN hd) M
    (Bridge3.toZMod s) (Bridge3.ZofA κ') hsupp
  -- on every outcome, `F` misses only if the frozen decoder at `d` digits misses
  have hpt : ∀ a j z,
      (if F (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) = ReaderLat3G.encSecret s
        then (0 : ℝ≥0∞) else 1) ≤
      (if g (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ)) = Bridge3.toZMod s then 0 else 1) := by
    intro a j z
    by_cases hg : g (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ)) = Bridge3.toZMod s
    · rw [if_pos hg]
      have hb : ∀ i, 0 ≤ ((j i : ℕ) : ℚ) / 2 ^ d ∧ ((j i : ℕ) : ℚ) / 2 ^ d < 1 := by
        intro i
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        exact_mod_cast (j i).isLt
      have hF := hFspec k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z hk hN1 hq (fun i => (hb i).1)
      have hfrac : fracVec (samplesG (ReaderLat3G.encInput k N q (rowsG a)
          (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z).length (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d)).2 =
          fracVec (Bridge3.toSamplesC a j).2 := by
        rw [fracVec_samplesG _ _ _ hb (fun i => den_dvd_two_pow_length d (rowsG a) (fun i => (j i : ℕ)) z i)]
        funext i
        simp only [fracVec, Bridge3.toSamplesC]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (j i).isLt]
        push_cast; rfl
      have hinv := inversion_congr M (samplesG (ReaderLat3G.encInput k N q (rowsG a)
          (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z).length (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d))
        (Bridge3.toSamplesC a j) (zQ z) (rows_samplesG _ a _ j) hfrac
      rw [if_pos]
      rw [hF]
      show encSecretZ (M.inversion _ (zQ z)) = _
      rw [hinv]
      exact (congrArg encSecretZ hg).trans (encSecretZ_toZMod s)
    · rw [if_neg hg]
      split_ifs <;> simp
  have e2 : (2 : ℝ) ^ (-(N : ℝ) / 8) = (2 : ℝ) ^ (-N / 8 : ℝ) := by norm_num
  calc ReaderLat3G.failProb d α s κ F
      = Bridge3.failA k N q d α s κ' (fun a j z =>
          if F (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) =
            ReaderLat3G.encSecret s then 0 else 1) := failProb_eq hq d α hα s κ F
    _ ≤ Bridge3.failA k N q d α s κ' (fun a j z =>
          if g (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ)) = Bridge3.toZMod s then 0 else 1) :=
        failA_mono α s κ' _ _ hpt
    _ = ENNReal.ofReal (1 - ((lweTorusAt N q d α (Bridge3.toZMod s)).bind fun x =>
          (Bridge3.ZofA κ' (Matrix.transpose x.1)).map fun z => g (x, z)).prob {Bridge3.toZMod s}) :=
        (Bridge3Final.failC_A α hα s κ' g).symm
    _ ≤ ENNReal.ofReal (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [e2]
        have : 1 - (ε + (2 : ℝ) ^ (-N / 8 : ℝ)) ≤ ((lweTorusAt N q d α (Bridge3.toZMod s)).bind fun x =>
            (Bridge3.ZofA κ' (Matrix.transpose x.1)).map fun z => g (x, z)).prob {Bridge3.toZMod s} := hfr
        linarith

end G3

#print axioms G3.thmC_G
