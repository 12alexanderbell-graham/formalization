import Mathlib
import OAI.Dynamics.SmoothObstruction.Main
import Closure.SmoothModelLib

/-!
# O128: zero entropy of OpenAI's word-hierarchy system, derived from its library

Scope document 152 discloses that the frozen `OAI.SmoothObstruction.main` states FINITE entropy and
that the paper's zero-entropy conclusion is outside the statement. This file derives zero entropy
for the frozen theorem's own witness (`WordHierarchy.actual_system` on `WordHierarchy.Extension`,
`wordMeasurableEquiv`), from OpenAI's library at its pin, for EVERY invariant probability measure:

* `rate_tendsto_zero`: the word-count rate `ell (S i) / length i` of the hierarchy tends to `0`
  (`rate (i+1) ≤ epsilon i / 100 * rate i`, from the library's `rounding` and `length` recursion);
* `cylinder_rate_zero`: a partition given by finitely many coordinates (symbols and phases) has
  block-entropy rate `0`: its `n`-name is a function of the level-`I` phase and of at most
  `(n + R) / L_I + R / L_I + 3` level-`I` words, so `H(name n) ≤ log L_I + M log |W_I|`;
* `rate_le_add_error`: `h(P) ≤ h(Q) + H(errorCode P Q)`, and `error_entropy_le` bounds
  `H(errorCode P Q)` by `negMulLog (1 - δ) + negMulLog δ + δ log |α|` (sharp, unlike the library's
  `error_entropy_bound`, which has `log 2` in place of the first two terms);
* `zero_rates`: every measurable finite partition has rate `0` (cylinder approximation, library
  `CylinderApproximation.approximate_partition`);
* `zeroEntropyStrengthening` (and `...Std`, with `StandardBorelSpace` of the witness): the frozen
  theorem with `ZeroKSRates` in place of `FiniteKSEntropy`, "missing facts 1 and 2" of the
  2026-12-03 closure (`Closure.SmoothModelLib`, a copy of `Closure.SmoothModel` against the library);
* so readers A and B (`reading_main`, `reading_main_value`, `readingMain`) close outright, and
  reader C's `reading_thm_1_1` rests only on the model bridge `ModelBridgeC` (non-Hausdorff models).

Standard axioms only (no `sorry`, `axiom`, `native_decide`).
-/

open MeasureTheory Filter Topology
open OAI.SmoothObstruction

noncomputable section

namespace SmoothZero

-- the library's `Option α` measurable structure (`⊤`), used by `errorCode` and its lemmas
attribute [local instance] PartitionEntropy.instMeasurableSpaceOption_oAI
  PartitionEntropy.instMeasurableSingletonClassOption_oAI

/-! ## General entropy lemmas -/

section General

variable {X : Type*} [MeasurableSpace X]

/-- A function taking all its values in a finite set `S` has entropy at most `log |S|`. -/
theorem entropy_le_log_card_of_mem {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → α}
    (hf : Measurable f) (S : Finset α) (hS : ∀ x, f x ∈ S) :
    PartitionEntropy.entropy μ f ≤ Real.log S.card := by
  classical
  have hm : ∀ a, a ∉ S → PartitionEntropy.mass μ f a = 0 := by
    intro a ha
    rw [PartitionEntropy.mass.eq_1]
    have : f ⁻¹' {a} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact ha (h ▸ hS x)
    simp [this]
  have hsum : ∑ a ∈ S, PartitionEntropy.mass μ f a = 1 := by
    rw [← PartitionEntropy.sum_mass μ hf]
    exact Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => hm a ha)
  unfold PartitionEntropy.entropy
  rw [FiniteEntropy.natEntropy.eq_1,
    ← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by rw [hm a ha]; simp)]
  have h := FiniteEntropy.sum_negMulLog_le_mass S (PartitionEntropy.mass μ f)
    (fun i _ => PartitionEntropy.mass_nonneg μ f i)
  rw [hsum] at h
  simpa using h

/-- The sharp bound on the entropy of the error code. -/
theorem error_entropy_le {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure X) [IsProbabilityMeasure μ] {P Q : X → α} (hP : Measurable P) (hQ : Measurable Q) :
    PartitionEntropy.entropy μ (PartitionEntropy.errorCode P Q) ≤
      Real.negMulLog (1 - μ.real {x | P x ≠ Q x}) + Real.negMulLog (μ.real {x | P x ≠ Q x}) +
        μ.real {x | P x ≠ Q x} * Real.log (Fintype.card α) := by
  classical
  have hE := PartitionEntropy.measurable_error hP hQ
  have hs := PartitionEntropy.sum_mass μ hE
  have he := PartitionEntropy.error_mass μ hP hQ
  rw [Fintype.sum_option] at hs
  have hnone : PartitionEntropy.mass μ (PartitionEntropy.errorCode P Q) none =
      1 - μ.real {x | P x ≠ Q x} := by linarith
  unfold PartitionEntropy.entropy
  rw [FiniteEntropy.natEntropy.eq_1, Fintype.sum_option, hnone]
  have h := FiniteEntropy.sum_negMulLog_le_mass Finset.univ
    (fun a => PartitionEntropy.mass μ (PartitionEntropy.errorCode P Q) (some a))
    (fun i _ => PartitionEntropy.mass_nonneg μ _ _)
  rw [he, Finset.card_univ] at h
  linarith

/-- The error bound tends to `0` with the error mass. -/
theorem error_bound_tendsto (c : ℝ) :
    Tendsto (fun t : ℝ => Real.negMulLog (1 - t) + Real.negMulLog t + t * c) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous fun t : ℝ => Real.negMulLog (1 - t) + Real.negMulLog t + t * c := by
    have := Real.continuous_negMulLog
    fun_prop
  simpa using h1.tendsto 0

end General

/-! ## Rates of block entropy -/

section Rates

variable {X : Type*} [MeasurableSpace X]

/-- `h(P) ≤ h(Q) + H(errorCode P Q)` for the limits of the block-entropy rates. -/
theorem rate_le_add_error {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P Q : X → α} (hP : Measurable P) (hQ : Measurable Q) {h k : ℝ}
    (hh : Tendsto (fun n : ℕ => PartitionEntropy.entropy μ (PartitionEntropy.name T P n) / n)
      atTop (𝓝 h))
    (hk : Tendsto (fun n : ℕ => PartitionEntropy.entropy μ (PartitionEntropy.name T Q n) / n)
      atTop (𝓝 k)) :
    h ≤ k + PartitionEntropy.entropy μ (PartitionEntropy.errorCode P Q) := by
  have hE := PartitionEntropy.measurable_error hP hQ
  obtain ⟨e, -, -, he⟩ := PartitionEntropy.exists_block_rate μ hT hE
  have heH := PartitionEntropy.block_rate_le_entropy μ hT hE he
  have hle : h ≤ k + e := by
    refine le_of_tendsto_of_tendsto' hh (hk.add he) fun n => ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (PartitionEntropy.names_error_le μ hT.measurable hP hQ n)
      (Nat.cast_nonneg n)
  linarith

end Rates

/-! ## The word-count rate tends to zero -/

theorem rate_succ_le (i : ℕ) :
    WordParameters.rate 40000 (i + 1) ≤
      WordParameters.epsilon i / 100 * WordParameters.rate 40000 i := by
  obtain ⟨hk, he⟩ := WordParameters.step_conditions WordParameters.initial_threshold i
  have hx := (WordParameters.one_step_growth hk he).1
  have hr := (WordParameters.rounding hx).2.1
  unfold WordParameters.rate
  rw [WordParameters.sequence.eq_2, WordParameters.length.eq_2]
  have hL : (0 : ℝ) < WordParameters.length 40000 i := by
    exact_mod_cast WordParameters.length_pos 40000 i
  have h2 : (0 : ℝ) < 2 ^ WordParameters.K (WordParameters.sequence 40000 i) := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold WordParameters.X at hr
  rw [div_le_iff₀ (by positivity)]
  calc WordParameters.ell (WordParameters.nextS i (WordParameters.sequence 40000 i))
      ≤ WordParameters.epsilon i / 100 * 2 ^ WordParameters.K (WordParameters.sequence 40000 i) *
          WordParameters.ell (WordParameters.sequence 40000 i) := hr
    _ = WordParameters.epsilon i / 100 *
          (WordParameters.ell (WordParameters.sequence 40000 i) /
            (WordParameters.length 40000 i : ℝ)) *
          ((WordParameters.length 40000 i : ℝ) *
            2 ^ WordParameters.K (WordParameters.sequence 40000 i)) := by
        field_simp

theorem rate_nonneg (i : ℕ) : 0 ≤ WordParameters.rate 40000 i := by
  unfold WordParameters.rate
  exact div_nonneg (WordParameters.ell_nonneg _) (Nat.cast_nonneg _)

theorem rate_le_pow (i : ℕ) :
    WordParameters.rate 40000 i ≤ WordParameters.rate 40000 0 * (1 / 100) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : WordParameters.epsilon i ≤ 1 := by
      unfold WordParameters.epsilon
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have h0 := rate_nonneg i
    calc WordParameters.rate 40000 (i + 1)
        ≤ WordParameters.epsilon i / 100 * WordParameters.rate 40000 i := rate_succ_le i
      _ ≤ 1 / 100 * WordParameters.rate 40000 i := by gcongr
      _ ≤ 1 / 100 * (WordParameters.rate 40000 0 * (1 / 100) ^ i) := by gcongr
      _ = WordParameters.rate 40000 0 * (1 / 100) ^ (i + 1) := by ring

theorem rate_tendsto_zero : Tendsto (fun i => WordParameters.rate 40000 i) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => WordParameters.rate 40000 0 * (1 / 100 : ℝ) ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (by norm_num)).const_mul (WordParameters.rate 40000 0)
  exact squeeze_zero rate_nonneg rate_le_pow h

/-! ## The level-`I` key of a point: its phase and the level-`I` words around the origin -/

section Key

/-- Level lengths of the hierarchy. -/
abbrev Lv (i : ℕ) : ℕ := WordParameters.length 40000 i
/-- The frozen theorem's space. -/
abbrev E : Type := ↥WordHierarchy.Extension
/-- The symbol alphabet. -/
abbrev A0 : Type := WordHierarchy.A 0

theorem Lv_dvd {i I : ℕ} (h : i ≤ I) : Lv i ∣ Lv I := by
  induction I, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ I _ ih => exact ih.trans (WordParameters.length_dvd 40000 I)

theorem Lv_pos (i : ℕ) : 0 < Lv i := WordParameters.length_pos 40000 i

instance (i : ℕ) : NeZero (Lv i) := ⟨(Lv_pos i).ne'⟩

theorem phase_val_mod {i I : ℕ} (h : i ≤ I) (x : E) :
    (x.val.2 I).val % Lv i = (x.val.2 i).val := by
  induction I, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  | succ I hiI ih =>
    rw [← ih, ← WordHierarchy.phase_mod I x]
    exact (Nat.mod_mod_of_dvd _ (Lv_dvd hiI)).symm

theorem phase_eq {i I : ℕ} (h : i ≤ I) {x y : E} (hxy : x.val.2 I = y.val.2 I) :
    x.val.2 i = y.val.2 i := by
  apply ZMod.val_injective
  rw [← phase_val_mod h x, ← phase_val_mod h y, hxy]

/-- Number of level-`I` blocks to the left of the origin's block. -/
def B (R I : ℕ) : ℕ := R / Lv I + 1
/-- Number of level-`I` blocks recorded for names of length `n`. -/
def M (n R I : ℕ) : ℕ := (n + R) / Lv I + R / Lv I + 3

/-- Start of the `k`-th recorded level-`I` block. -/
def start (R I : ℕ) (x : E) (k : ℕ) : ℤ :=
  -((x.val.2 I).val : ℤ) + ((k : ℤ) - B R I) * Lv I

/-- The key: the level-`I` phase and `M` consecutive level-`I` words. -/
def key (n R I : ℕ) (x : E) : ZMod (Lv I) × (Fin (M n R I) → Fin (Lv I) → A0) :=
  (x.val.2 I, fun k => PhaseDynamics.wordAt (WordParameters.length 40000) x.val I
    (start R I x k))

theorem key_mem (n R I : ℕ) (x : E) (k : Fin (M n R I)) :
    (key n R I x).2 k ∈ WordHierarchy.words I := by
  apply (x.property I).2 (start R I x k)
  unfold start
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_self]
  ring

theorem sym_eq {n R I : ℕ} {x y : E} (h : key n R I x = key n R I y) (u : ℤ)
    (hu1 : -(R : ℤ) ≤ u) (hu2 : u < n + R) : x.val.1 u = y.val.1 u := by
  have hp : x.val.2 I = y.val.2 I := congrArg Prod.fst h
  have hw := congrArg Prod.snd h
  have hL := Lv_pos I
  have haL : (x.val.2 I).val < Lv I := ZMod.val_lt _
  have hR : R < B R I * Lv I := by
    unfold B; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hL
  have hnR : n + R < (n + R) / Lv I * Lv I + Lv I := Nat.lt_div_mul_add hL
  set a := (x.val.2 I).val with ha
  have hnn : 0 ≤ u + a + (B R I * Lv I : ℕ) := by push_cast; omega
  set w := (u + a + (B R I * Lv I : ℕ)).toNat with hwdef
  have hw' : (w : ℤ) = u + a + (B R I * Lv I : ℕ) := Int.toNat_of_nonneg hnn
  have hwlt : w < M n R I * Lv I := by
    have : (w : ℤ) < ((M n R I * Lv I : ℕ) : ℤ) := by
      rw [hw']; unfold M B at *; push_cast at *
      nlinarith
    exact_mod_cast this
  have hk : w / Lv I < M n R I := (Nat.div_lt_iff_lt_mul hL).2 hwlt
  have hr : w % Lv I < Lv I := Nat.mod_lt _ hL
  have hdm0 := Nat.div_add_mod' w (Lv I)
  generalize w / Lv I = k at hk hdm0
  generalize hrr : w % Lv I = r at hr hdm0
  have hdm : (k : ℤ) * Lv I + r = w := by exact_mod_cast hdm0
  push_cast at hw'
  have hu : u = start R I x k + ((⟨r, hr⟩ : Fin (Lv I)) : ℕ) := by
    unfold start
    rw [← ha]
    linarith
  have hs : start R I x k = start R I y k := by unfold start; rw [hp]
  have e := congrFun (congrFun hw ⟨k, hk⟩) ⟨r, hr⟩
  simp only [key, PhaseDynamics.wordAt] at e
  calc x.val.1 u = x.val.1 (start R I x k + ((⟨r, hr⟩ : Fin (Lv I)) : ℕ)) := by rw [← hu]
    _ = y.val.1 (start R I y k + ((⟨r, hr⟩ : Fin (Lv I)) : ℕ)) := e
    _ = y.val.1 u := by rw [← hs, ← hu]

end Key

/-! ## Cylinder partitions have rate zero -/

section Cylinder

variable {q : ℕ} (J : Finset (ℤ ⊕ ℕ))
  (f : ((i : ↥J) → PhaseEntropy.Coordinate A0 (WordParameters.length 40000) i) → Fin (q + 1))

/-- The library's coordinates of a point of `E`. -/
def coords (x : E) : (i : ℤ ⊕ ℕ) → PhaseEntropy.Coordinate A0 (WordParameters.length 40000) i :=
  PhaseEntropy.coordinates (fun x : E => x.val.1) (fun x : E => x.val.2) x

/-- A cylinder partition: a function of finitely many coordinates. -/
def cyl (x : E) : Fin (q + 1) := f (J.restrict (coords x))

theorem name_eq {n R I : ℕ} (hR : ∀ t : ℤ, Sum.inl t ∈ J → |t| ≤ R)
    (hI : ∀ i : ℕ, Sum.inr i ∈ J → i ≤ I) {x y : E} (h : key n R I x = key n R I y) :
    PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n x =
      PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n y := by
  funext j
  rw [PartitionEntropy.name.eq_1, PartitionEntropy.name.eq_1]
  unfold cyl
  congr 1
  funext ⟨c, hc⟩
  rcases c with t | i
  · show ((⇑WordHierarchy.T)^[j.val] x).val.1 t = ((⇑WordHierarchy.T)^[j.val] y).val.1 t
    rw [WordHierarchy.actual_iterate_symbol, WordHierarchy.actual_iterate_symbol]
    have ht := abs_le.mp (hR t hc)
    have hj := j.isLt
    exact sym_eq h _ (by omega) (by omega)
  · show WordHierarchy.phase i ((⇑WordHierarchy.T)^[j.val] x) =
      WordHierarchy.phase i ((⇑WordHierarchy.T)^[j.val] y)
    rw [WordHierarchy.phase_iterate, WordHierarchy.phase_iterate]
    unfold WordHierarchy.phase
    rw [phase_eq (hI i hc) (congrArg Prod.fst h)]

theorem size_pos (I : ℕ) : 0 < WordHierarchy.size I := by
  have := WordHierarchy.alphabet_nonempty I
  exact Fintype.card_pos

theorem entropy_name_le (μ : Measure E) [IsProbabilityMeasure μ] (hQ : Measurable (cyl J f))
    {n R I : ℕ} (hR : ∀ t : ℤ, Sum.inl t ∈ J → |t| ≤ R) (hI : ∀ i : ℕ, Sum.inr i ∈ J → i ≤ I) :
    PartitionEntropy.entropy μ (PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n) ≤
      Real.log (Lv I) + (M n R I) * Real.log (WordHierarchy.size I) := by
  classical
  let K : Finset (ZMod (Lv I) × (Fin (M n R I) → Fin (Lv I) → A0)) :=
    Finset.univ ×ˢ Fintype.piFinset (fun _ => (WordHierarchy.words I).toFinset)
  have hK : ∀ x, key n R I x ∈ K := fun x => by
    simp only [K, Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Set.mem_toFinset]
    exact key_mem n R I x
  let g : ZMod (Lv I) × (Fin (M n R I) → Fin (Lv I) → A0) → (Fin n → Fin (q + 1)) := fun v =>
    if h : ∃ y, key n R I y = v then
      PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n h.choose else default
  have hg : ∀ x, PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n x = g (key n R I x) := by
    intro x
    have h : ∃ y, key n R I y = key n R I x := ⟨x, rfl⟩
    simp only [g, dif_pos h]
    exact (name_eq J f hR hI h.choose_spec).symm
  have hmem : ∀ x, PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n x ∈ K.image g := by
    intro x; rw [hg x]; exact Finset.mem_image_of_mem g (hK x)
  have hmeas := PartitionEntropy.measurable_name WordHierarchy.measurable_T hQ n
  have h1 := entropy_le_log_card_of_mem μ hmeas (K.image g) hmem
  have hcardK : K.card = Lv I * WordHierarchy.size I ^ M n R I := by
    simp only [K, Finset.card_product, Finset.card_univ, ZMod.card, Fintype.card_piFinset,
      Finset.prod_const, Fintype.card_fin]
    rw [← Set.ncard_eq_toFinset_card', WordHierarchy.words_card]
  have hS := size_pos I
  have hL := Lv_pos I
  have hlogK : Real.log K.card = Real.log (Lv I) + (M n R I) * Real.log (WordHierarchy.size I) := by
    rw [hcardK, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have hKpos : (1 : ℝ) ≤ K.card := by
    rw [hcardK]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : Real.log (K.image g).card ≤ Real.log K.card := by
    rcases Nat.eq_zero_or_pos (K.image g).card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hKpos
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Finset.card_image_le)
  linarith

/-- The block-entropy rate of a cylinder partition is at most the level-`I` word rate. -/
theorem cyl_rate_le_level (μ : Measure E) [IsProbabilityMeasure μ] (hQ : Measurable (cyl J f))
    {R I : ℕ} (hR : ∀ t : ℤ, Sum.inl t ∈ J → |t| ≤ R) (hI : ∀ i : ℕ, Sum.inr i ∈ J → i ≤ I) {k : ℝ}
    (hk : Tendsto (fun n : ℕ => PartitionEntropy.entropy μ
      (PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n) / n) atTop (𝓝 k)) :
    k ≤ Real.log (WordHierarchy.size I) / Lv I := by
  have hS := size_pos I
  have hL : (0 : ℝ) < Lv I := by exact_mod_cast Lv_pos I
  have hls : 0 ≤ Real.log (WordHierarchy.size I) := Real.log_nonneg (by exact_mod_cast hS)
  have hlL : 0 ≤ Real.log (Lv I) := Real.log_nonneg (by exact_mod_cast Lv_pos I)
  set ls := Real.log (WordHierarchy.size I)
  set c := Real.log (Lv I) + (2 * (R : ℝ) / Lv I + 3) * ls
  have hg : Tendsto (fun n : ℕ => ls / Lv I + c / n) atTop (𝓝 (ls / Lv I)) := by
    simpa using (tendsto_const_nhds (x := ls / (Lv I : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat c)
  refine le_of_tendsto_of_tendsto' hk hg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero, add_zero]; positivity
  have he := entropy_name_le J f μ hQ (n := n) hR hI
  have hM : ((M n R I : ℕ) : ℝ) ≤ ((n : ℝ) + R) / Lv I + R / Lv I + 3 := by
    unfold M
    push_cast
    have h1 : (((n + R) / Lv I : ℕ) : ℝ) ≤ ((n + R : ℕ) : ℝ) / Lv I := Nat.cast_div_le
    have h2 : ((R / Lv I : ℕ) : ℝ) ≤ (R : ℝ) / Lv I := Nat.cast_div_le
    push_cast at h1
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  calc PartitionEntropy.entropy μ (PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n)
      ≤ Real.log (Lv I) + (M n R I) * ls := he
    _ ≤ Real.log (Lv I) + (((n : ℝ) + R) / Lv I + R / Lv I + 3) * ls := by gcongr
    _ = (ls / Lv I + c / n) * n := by
        simp only [c]; field_simp; ring

/-- `log |W_I| / L_I` is the library's `rate` times `log 2`. -/
theorem level_rate_eq (I : ℕ) :
    Real.log (WordHierarchy.size I) / Lv I = WordParameters.rate 40000 I * Real.log 2 := by
  unfold WordParameters.rate
  rw [show (WordHierarchy.size I : ℝ) = Fintype.card (WordHierarchy.A I) from rfl,
    WordHierarchy.log_card I]
  simp only [WordHierarchy.S]
  ring

theorem cyl_rate_le_zero (μ : Measure E) [IsProbabilityMeasure μ] (hQ : Measurable (cyl J f))
    {k : ℝ} (hk : Tendsto (fun n : ℕ => PartitionEntropy.entropy μ
      (PartitionEntropy.name (⇑WordHierarchy.T) (cyl J f) n) / n) atTop (𝓝 k)) : k ≤ 0 := by
  let R : ℕ := J.sup (fun c => Sum.elim Int.natAbs (fun _ => 0) c)
  let I0 : ℕ := J.sup (fun c => Sum.elim (fun _ => 0) id c)
  have hR : ∀ t : ℤ, Sum.inl t ∈ J → |t| ≤ R := by
    intro t ht
    have := Finset.le_sup (f := fun c => Sum.elim Int.natAbs (fun _ => 0) c) ht
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  have hI : ∀ I, I0 ≤ I → ∀ i : ℕ, Sum.inr i ∈ J → i ≤ I := by
    intro I hI0 i hi
    have := Finset.le_sup (f := fun c => Sum.elim (fun _ => 0) id c) hi
    exact le_trans this hI0
  have hev : ∀ᶠ I in atTop, k ≤ WordParameters.rate 40000 I * Real.log 2 := by
    filter_upwards [eventually_ge_atTop I0] with I hI0
    rw [← level_rate_eq]
    exact cyl_rate_le_level J f μ hQ hR (hI I hI0) hk
  have ht : Tendsto (fun I => WordParameters.rate 40000 I * Real.log 2) atTop (𝓝 0) := by
    simpa using rate_tendsto_zero.mul_const (Real.log 2)
  exact ge_of_tendsto ht hev

end Cylinder

/-! ## Every invariant probability measure has zero entropy; the strengthened frozen theorem -/

section Zero

theorem zero_rates (μ : Measure E) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving (⇑WordHierarchy.T) μ μ) :
    SmoothmodelClosure.ZeroKSRates μ ⇑WordHierarchy.T := by
  intro q P hP
  obtain ⟨h, h0, -, hh⟩ := PartitionEntropy.exists_block_rate μ hT hP
  have hle : h ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhds_nhds.mp
      (error_bound_tendsto (Real.log (Fintype.card (Fin (q + 1))))) ε hε
    obtain ⟨J, f, hQ, hPQ⟩ := CylinderApproximation.approximate_partition coords μ
      (PhaseDynamics.extension_coordinate_space (A := A0) (WordParameters.length 40000)
        (WordParameters.length_dvd 40000) WordHierarchy.words) hP (δ := δ / 2) (by positivity)
    change Measurable (cyl J f) at hQ
    change μ.real {x | P x ≠ cyl J f x} ≤ δ / 2 at hPQ
    obtain ⟨k, -, -, hk⟩ := PartitionEntropy.exists_block_rate μ hT hQ
    have hk0 : k ≤ 0 := cyl_rate_le_zero J f μ hQ hk
    have h1 := rate_le_add_error μ hT hP hQ hh hk
    have h2 := error_entropy_le μ hP hQ
    have hd0 : 0 ≤ μ.real {x | P x ≠ cyl J f x} := measureReal_nonneg
    have h3 := hδb (x := μ.real {x | P x ≠ cyl J f x}) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]; linarith)
    rw [Real.dist_eq, sub_zero] at h3
    have h4 := (abs_lt.mp h3).2
    linarith
  have hz : h = 0 := le_antisymm hle h0
  subst hz
  have := hh.div_const (Real.log 2)
  rw [zero_div] at this
  refine this.congr fun n => ?_
  rw [blockEntropy_eq_nats]
  ring

/-- The frozen theorem with zero entropy in place of finite entropy (`ZeroEntropyStrengthening`,
"missing fact 1" of the 2026-12-03 closure), proved for the frozen theorem's own witness. -/
theorem zeroEntropyStrengthening : SmoothmodelClosure.ZeroEntropyStrengthening := by
  obtain ⟨μ, hstd, herg, -⟩ := WordHierarchy.actual_system
  refine ⟨E, inferInstance, (μ : Measure E), inferInstance, wordMeasurableEquiv, hstd, herg,
    zero_rates (μ : Measure E) herg.toMeasurePreserving, ?_⟩
  intro a
  rcases a with ⟨d, hmodel⟩ | ⟨d, hd, hmodel⟩
  · exact no_euclidean_model (μ : Measure E) herg.toMeasurePreserving d hmodel
  · exact no_halfspace_model (μ : Measure E) herg.toMeasurePreserving d hmodel

/-- Reader A's `reading_main`, closed outright. -/
theorem closure_A_reading_main : type_of% @ReaderA.reading_main :=
  SmoothmodelClosure.closure_A_reading_main zeroEntropyStrengthening

/-- Reader A's `reading_main_value`, closed outright. -/
theorem closure_A_reading_main_value : type_of% @ReaderA.reading_main_value :=
  SmoothmodelClosure.closure_A_reading_main_value zeroEntropyStrengthening

/-- Reader B's `readingMain`, closed outright. -/
theorem closure_B_readingMain : type_of% @ReaderB.readingMain :=
  SmoothmodelClosure.closure_B_readingMain zeroEntropyStrengthening

/-- The same with `StandardBorelSpace` of the witness (reader C's convention; "missing fact 2"). -/
theorem zeroEntropyStrengtheningStd : SmoothmodelClosure.ZeroEntropyStrengtheningStd := by
  obtain ⟨μ, hstd, herg, -⟩ := WordHierarchy.actual_system
  -- instance search does not find the product instances here (explicit terms elaborate)
  have : OpensMeasurableSpace (PhaseDynamics.Space A0 (WordParameters.length 40000)) :=
    Prod.opensMeasurableSpace
  have : StandardBorelSpace (PhaseDynamics.Space A0 (WordParameters.length 40000)) :=
    StandardBorelSpace.prod
  have : StandardBorelSpace E := MeasurableSet.standardBorel (IsClosed.measurableSet
    (PhaseDynamics.extension_closed (WordParameters.length 40000) (WordParameters.length_dvd 40000)
      WordHierarchy.words))
  refine ⟨E, inferInstance, (μ : Measure E), inferInstance, wordMeasurableEquiv, inferInstance,
    hstd, herg, zero_rates (μ : Measure E) herg.toMeasurePreserving, ?_⟩
  intro a
  rcases a with ⟨d, hmodel⟩ | ⟨d, hd, hmodel⟩
  · exact no_euclidean_model (μ : Measure E) herg.toMeasurePreserving d hmodel
  · exact no_halfspace_model (μ : Measure E) herg.toMeasurePreserving d hmodel

/-- Reader C's `reading_thm_1_1`, modulo only the model bridge (`ModelBridgeC`). -/
theorem closure_C_reading_thm_1_1 (MB : SmoothmodelClosure.ModelBridgeC) :
    type_of% @ReaderC.reading_thm_1_1 :=
  SmoothmodelClosure.closure_C_reading_thm_1_1 zeroEntropyStrengtheningStd MB

end Zero

end SmoothZero

#print axioms SmoothZero.entropy_le_log_card_of_mem
#print axioms SmoothZero.error_entropy_le
#print axioms SmoothZero.rate_le_add_error
#print axioms SmoothZero.rate_tendsto_zero
#print axioms SmoothZero.zero_rates
#print axioms SmoothZero.zeroEntropyStrengthening
#print axioms SmoothZero.closure_A_reading_main
#print axioms SmoothZero.closure_A_reading_main_value
#print axioms SmoothZero.closure_B_readingMain
#print axioms SmoothZero.zeroEntropyStrengtheningStd
#print axioms SmoothZero.closure_C_reading_thm_1_1
