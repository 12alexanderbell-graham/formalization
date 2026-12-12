import F3.Parse
import F3.Machine
import F3.Prob
import C3.FPStr
import C3.ThmCA

/-! # R4: blind reader F's Theorem C from Anthropic's frozen `QL.P03.Theorem_C` (run 2026-12-11T2228Z).
Statement fixed: the reading's own type.

The chain (model: run 1828Z's `C3.thmC_A`):
1. the frozen decoder `secret` is `FP`; `fp_readerF` (R1) gives an `FP` function `F` of reader F's word that writes
   `encSecret (secret …)` on every honest word; `C3.polyTimeStr_of_fp` and `machineF` (R2) make it a reader-F machine
   `M` halting within `p(|w|)` steps on every word and every coin string, with output `F w`;
2. the constant is `max |C| 1` (`C3.thmC_const`);
3. `hyps_B` (R3) puts reader F's probability space in reader B's form (`a = colsF ∘ A`), so that run 1028Z's
   `failC_B` (with the frozen `Z` the conditional law of `Z` given `a`, cast to rational vectors) and `condSIVP_B`
   apply; the support condition is `sivp_B` (R3) and `sivpKernel_B`;
4. `failFrac` of `M` is at most the indicator of `F w ≠ encSecret s` (`r4_failFrac`); the fibres of the word are
   measurable (`A`, `Z` discrete, the truncated integers `r4_j` measurable in `e`), so the failure sum is at most
   `P {F word ≠ encSecret s}`, which lies inside `{secret (sampleB …) ≠ s}`: reader F's digits are `digitsOf t` of
   reader B's truncated integers (`r4_j`, definitionally), and `samplesF t A (r4_j …) = sampleB t s (colsF A) e`. -/

namespace F3

open QL QL.Common QL.P03 MeasureTheory
open scoped ENNReal

/-- The truncated integers `⌊2^t b_i⌋₊` of reader F's word (its digits are `digitsOf t` of these). -/
noncomputable def r4_j {N k q : ℕ} (t : ℕ) (s : Fin k → ZMod q) (A : Matrix (Fin k) (Fin N) (ZMod q))
    (e0 : Fin N → ℝ) : Fin N → ℕ :=
  fun i => ⌊(2 : ℝ) ^ t * ReaderLat3F.bVal A s e0 i⌋₊

theorem r4_lt {N k q : ℕ} (t : ℕ) (s : Fin k → ZMod q) (A : Matrix (Fin k) (Fin N) (ZMod q))
    (e0 : Fin N → ℝ) (i : Fin N) : r4_j t s A e0 i < 2 ^ t := by
  unfold r4_j ReaderLat3F.bVal
  generalize (((ReaderLat3F.innerCol A s i).val : ℝ) / q + e0 i) = x
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hp : (0 : ℝ) < 2 ^ t := by positivity
  rw [Nat.floor_lt (mul_nonneg hp.le h0)]
  push_cast
  nlinarith

theorem r4_meas {N k q : ℕ} (t : ℕ) (s : Fin k → ZMod q) (A : Matrix (Fin k) (Fin N) (ZMod q)) :
    Measurable (r4_j t s A) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact Nat.measurable_floor.comp ((measurable_const_mul _).comp
    (measurable_fract.comp ((measurable_const_add _).comp (measurable_pi_apply i))))

theorem r4_samples {N k q : ℕ} [NeZero q] (t : ℕ) (s : Fin k → ZMod q) (A : Matrix (Fin k) (Fin N) (ZMod q))
    (e0 : Fin N → ℝ) : samplesF t A (r4_j t s A e0) = Bridge3.sampleB t s (colsF A) e0 := rfl

/-- A machine computing `F` within its time bound fails on `w` (for the output `o`) with fraction at most
the indicator of `F w ≠ o`. -/
theorem r4_failFrac (M : ReaderLat3F.Machine) (p : Polynomial ℕ) (F : List Bool → List Bool)
    (hM : ∀ w r : List Bool, r.length = p.eval w.length → M.OutputsWithin w r (p.eval w.length) (F w))
    (w o : List Bool) : M.failFrac p w o ≤ if F w = o then 0 else 1 := by
  classical
  unfold ReaderLat3F.Machine.failFrac
  split_ifs with h
  · subst h
    have hall : ∀ r : Fin (p.eval w.length) → Bool,
        M.OutputsWithin w (List.ofFn r) (p.eval w.length) (F w) := fun r =>
      hM w (List.ofFn r) List.length_ofFn
    simp [hall]
  · refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    calc _ ≤ ((Finset.univ : Finset (Fin (p.eval w.length) → Bool)).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_filter_le _ _
      _ = 2 ^ p.eval w.length := by simp

theorem thmC_F (hC : QL.P03.Theorem_C) : type_of% @ReaderLat3F.reading_thm_C := by
  obtain ⟨C, secret, hsec, hprob⟩ := hC
  obtain ⟨F, hFfp, hFspec⟩ := fp_readerF (fun {N k q p} => @secret N k q p) hsec
  obtain ⟨M, p, hpoly, hM⟩ := machineF F (C3.polyTimeStr_of_fp F hFfp)
  obtain ⟨hC'pos, hconst⟩ := C3.thmC_const C
  refine ⟨max |C| 1, hC'pos, M, p, hpoly, ?_⟩
  intro N k q α γ ε t s hN hk hkN hq hqk hlogq hα hγ hε hε1 hbound ht Ω _ P _ A e Z hAm he hZm hlaw hSIVP hCI
  have : NeZero q := ⟨by omega⟩
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      norm_num at hkN; linarith
    · exact h0
  obtain ⟨c1, c2, c3, c4⟩ := hconst N k q t α γ (N * Real.log (N / ε)) hq hα hγ
  obtain ⟨ha, hz, hae, hci⟩ := hyps_B α hα P A e Z hAm he hZm hlaw hCI
  -- the frozen decoder, on reader B's samples and integer vectors
  let g : Samples (ZMod q) (ZMod (2 ^ t)) N k × (Fin N → Fin N → ℤ) → Fin k → ZMod q :=
    fun y => secret (y.1, fun i l => (y.2 i l : ℚ))
  have hfail := Bridge3Final.failC_B α s P (fun ω => colsF (A ω)) e Z ha he hz hae hci g
  have hsupp' := Bridge3Final.condSIVP_B α γ P (fun ω => colsF (A ω)) e Z ha hz hae
    (Filter.Eventually.of_forall fun ω => sivp_B γ (A ω) (Z ω) (hSIVP ω))
  -- the frozen `Z`: the conditional law of `Z` given `a`, as rational vectors
  let Zf : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N) :=
    fun A' => (Bridge3.condLawB P (fun ω => colsF (A ω)) Z (fun i r => A' r i)).map fun t' i l => (t' i l : ℚ)
  have hsupp : ∀ A', ∀ z ∈ (Zf A').support, IsSIVP γ (kernelLattice A') z := by
    intro A' z hz'
    rw [PMF.support_map] at hz'
    obtain ⟨t', ht', rfl⟩ := hz'
    exact (Bridge3Final.sivpKernel_B A' γ t').2 (hsupp' _ t' ht')
  have hfr := hprob N k q t α γ ε (c1 hN) hk hkN hq (c2 hqk) hlogq hα hγ hε hε1 (c3 hbound) (c4 hN ht) s Zf hsupp
  have hbind : ((lweTorusAt N q t α s).bind fun x => (Zf (Matrix.transpose x.1)).map fun z => secret (x, z)) =
      (lweTorusAt N q t α s).bind fun x =>
        (Bridge3.condLawB P (fun ω => colsF (A ω)) Z (fun i => x.1 i)).map fun t' => g (x, t') := by
    congr 1; funext x; simp only [Zf, PMF.map_comp]; rfl
  rw [hbind] at hfr
  -- reader F's word
  let word : Ω → List Bool := fun ω =>
    ReaderLat3F.inputWord (A ω) (fun i => ReaderLat3F.truncDigits t (ReaderLat3F.bVal (A ω) s (e ω) i)) (Z ω)
  have hFw : ∀ ω, F (word ω) =
      ReaderLat3F.encSecret (g (Bridge3.sampleB t s (colsF (A ω)) (e ω), Z ω)) := by
    intro ω
    have h := hFspec N k q t (A ω) (r4_j t s (A ω) (e ω)) (Z ω) hk hN1 hq (r4_lt t s (A ω) (e ω))
    rw [r4_samples] at h
    exact h
  have hmeas : ∀ w, MeasurableSet (word ⁻¹' {w}) := by
    intro w
    have : Countable (Matrix (Fin k) (Fin N) (ZMod q)) :=
      inferInstanceAs (Countable (Fin k → Fin N → ZMod q))
    have hU : word ⁻¹' {w} = ⋃ (A0 : Matrix (Fin k) (Fin N) (ZMod q)) (Z0 : Fin N → Fin N → ℤ),
        {ω | A ω = A0} ∩ {ω | Z ω = Z0} ∩
          e ⁻¹' ((r4_j t s A0) ⁻¹' {j | ReaderLat3F.inputWord A0 (fun i => digitsOf t (j i)) Z0 = w}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro h; exact ⟨A ω, Z ω, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨A0, Z0, ⟨h1, h2⟩, h⟩
        subst h1; subst h2
        exact h
    rw [hU]
    exact MeasurableSet.iUnion fun A0 => MeasurableSet.iUnion fun Z0 =>
      ((hAm A0).inter (hZm Z0)).inter (he ((r4_meas t s A0) (Set.to_countable _).measurableSet))
  have e2 : (2 : ℝ) ^ (-(N : ℝ) / 8) = (2 : ℝ) ^ (-N / 8 : ℝ) := by norm_num
  calc (∑' w : List Bool, P {ω | word ω = w} * M.failFrac p w (ReaderLat3F.encSecret s))
      ≤ ∑' w, {w | F w ≠ ReaderLat3F.encSecret s}.indicator (fun w => P (word ⁻¹' {w})) w := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        refine (mul_le_mul' le_rfl (r4_failFrac M p F hM w _)).trans ?_
        by_cases h : F w = ReaderLat3F.encSecret s
        · rw [if_pos h, mul_zero]; exact zero_le
        · rw [if_neg h, mul_one, Set.indicator_of_mem (show w ∈ {w | F w ≠ ReaderLat3F.encSecret s} from h)]
          exact le_rfl
    _ = P (word ⁻¹' {w | F w ≠ ReaderLat3F.encSecret s}) := by
        rw [← tsum_subtype, tsum_measure_preimage_singleton (Set.to_countable _) (fun y _ => hmeas y)]
    _ ≤ P {ω | g (Bridge3.sampleB t s (colsF (A ω)) (e ω), Z ω) ≠ s} := by
        apply measure_mono
        intro ω hω hg
        apply hω
        show F (word ω) = ReaderLat3F.encSecret s
        rw [hFw ω]
        exact congrArg ReaderLat3F.encSecret hg
    _ = _ := hfail
    _ ≤ ENNReal.ofReal (ε + (2 : ℝ) ^ (-(N : ℝ) / 8)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [e2]
        linarith

end F3

#print axioms F3.thmC_F
