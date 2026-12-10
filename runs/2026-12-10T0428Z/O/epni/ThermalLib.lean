import Readings.epni
import OAI.InformationTheory.PhotonNumber.Inequality
import Closure.EpniBaseLib
import Closure.EpniBridgeBLib
import Closure.EpniEntropyBLib
import Closure.EpniBridgeALib
import Closure.EpniCompactLib
import Closure.EpniThermalStatesLib

/-!
# O141 (`epni`), run 2026-12-10T0428Z: thermal states, thermal equality and the attenuator corollary

Closes, in OpenAI's library environment (no comparator-challenge import), the coverage-gap readings
of readers A and B about thermal states and Corollary cor:thermal-attenuator:

* A: `reading_output_wellDefined`, `reading_thermal_wellDefined`, `reading_epni_thermal_equality`,
  `reading_cor_thermal_attenuator_bound`, `..._minimum`, `..._attained`, `reading_abstract_attenuator`;
* B: `reading_thermal_equality`, `reading_cor_bound`, `reading_cor_minimum`, `reading_cor_attained`,
  `reading_abstract_minimum`.

Ingredients: the library's `beamOutput` / `output_eq` / `thermal_beamOutput` / `tendsto_beamOutput`
/ `thermalState_entropy` / `thermalState_energy` / `entropy_photon_number_inequality`; the earlier
closure bridges (`StateBridgeA`, `OutputBridgeA/B`, `EntropyBridgeA/B`, eigen-decompositions),
recompiled here against the library (`Closure.Epni*Lib`); and `Closure.EpniThermalStatesLib`
(thermal states for every `r ≥ 0` including the vacuum, and the thermal beam-splitter output for
`a, b ≥ 0` by continuity from the library's `a, b > 0` case).
-/

namespace EpniThermalLib

open OAI OAI.EntropyPhotonNumber Filter Topology

noncomputable section

variable {n : ℕ}

/-! ## Reader-side thermal states -/

theorem thW_formulaA (r : ℝ) (k : NumberIndex n) :
    (∏ j, r ^ (k j) / (r + 1) ^ (k j + 1) : ℝ) = QuantumTrace.thermalWeight n r k := by
  unfold QuantumTrace.thermalWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_pow, inv_mul_eq_div, div_div, ← pow_succ]

theorem thW_formulaB (r : ℝ) (k : NumberIndex n) :
    (∏ j, (1 / (r + 1)) * (r / (r + 1)) ^ (k j) : ℝ) = QuantumTrace.thermalWeight n r k := by
  unfold QuantumTrace.thermalWeight; simp only [one_div]

theorem A_thermal_iff {r : ℝ} (hr : 0 ≤ r) (τ : ReaderA.EPNI.Op n) :
    ReaderA.EPNI.IsThermal r τ ↔ τ = (thS n r hr).op := by
  constructor
  · intro h
    apply entry_ext
    intro k l
    rw [entry_thS]
    have := h k l
    simp only [thW_formulaA] at this
    exact this
  · rintro rfl k l
    have := entry_thS n hr k l
    simp only [thW_formulaA]
    exact this

theorem B_thermal_iff {r : ℝ} (hr : 0 ≤ r) (τ : Fock n →L[ℂ] Fock n) :
    ReaderB.Epni.IsThermal r τ ↔ τ = (thS n r hr).op := by
  constructor
  · intro h
    apply entry_ext
    intro k l
    rw [entry_thS]
    have := h k l
    simp only [thW_formulaB] at this
    exact this
  · rintro rfl k l
    have := entry_thS n hr k l
    simp only [thW_formulaB]
    exact this

/-! ## Reader-side outputs from the frozen output relation (converse of `OutputBridgeA/B`) -/

theorem A_output_of_frozen {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (SA SB SC : State n)
    (hC : IsBeamSplitterOutput η SA SB SC) : ReaderA.EPNI.IsBSOutput η SA.op SB.op SC.op := by
  intro k k'
  convert hC k k' using 1
  all_goals first
    | rfl
    | (funext l; exact EpniBridgeA.readerA_block η h0 h1 SA SB k k' l)

theorem B_output_of_frozen {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (SA SB SC : State n)
    (hC : IsBeamSplitterOutput η SA SB SC) : ReaderB.Epni.IsBSOutput η SA.op SB.op SC.op := by
  intro m m'
  convert hC m m' using 1
  all_goals first
    | rfl
    | (funext r; exact EpniOrtho.reader_tsum η h0 h1 SA SB m m' r)

/-! ## Energies and entropies of thermal states in the readers' terms -/

theorem A_isState (S : State n) : ReaderA.EPNI.IsState S.op :=
  EpniCompact.positiveTraceOneHasEigenDecomp n S

theorem A_energy_thS {r : ℝ} (hr : 0 ≤ r) :
    ReaderA.EPNI.energy (thS n r hr).op = ENNReal.ofReal (n * r) := by
  have hnn : ∀ k : NumberIndex n, 0 ≤ (totalNumber k : ℝ) * (entry (thS n r hr).op k k).re :=
    fun k => mul_nonneg (Nat.cast_nonneg _) (EpniClosure.diag_nonneg _ k)
  change ∑' k : NumberIndex n,
    ENNReal.ofReal ((totalNumber k : ℝ) * (entry (thS n r hr).op k k).re) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (thS_finiteEnergy n hr)]
  congr 1
  exact thS_energy n hr

theorem A_energy_thS_lt {r : ℝ} (hr : 0 ≤ r) : ReaderA.EPNI.energy (thS n r hr).op < ⊤ := by
  rw [A_energy_thS]; exact ENNReal.ofReal_lt_top

theorem A_entropy_thS {r : ℝ} (hr : 0 ≤ r) :
    ReaderA.EPNI.entropy (thS n r hr).op = ENNReal.ofReal (n * ReaderA.EPNI.g r) := by
  rw [EpniClosure.gA_eq, (EpniBridgeA.entropyBridgeA n (thS n r hr) (thS_finiteEnergy n hr)
    (A_isState _)).1, thS_entropy]

theorem thW_le_one {r : ℝ} (hr : 0 ≤ r) (k : NumberIndex n) :
    QuantumTrace.thermalWeight n r k ≤ 1 :=
  le_hasSum (hasSum_thW n hr) k (fun j _ => thW_nonneg n hr j)

theorem B_ent_thS {r : ℝ} (hr : 0 ≤ r) : ReaderB.Epni.Ent (thS n r hr).op (n * g r) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (EpniClosure.g_nonneg hr), NumberIndex n, inferInstance,
    fun k => numberBasis n k, QuantumTrace.thermalWeight n r, (numberBasis n).orthonormal,
    fun k => diagonalState_eigen _ _ _ k, thW_nonneg n hr, hasSum_thW n hr, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k => Real.negMulLog_nonneg (thW_nonneg n hr k) (thW_le_one hr k))
    (thS_negMulLog_summable n hr), thS_entropy_tsum n hr]

theorem B_isState (S : State n) : ReaderB.Epni.IsState S.op := ⟨S.positive, S.trace_one⟩

theorem B_fe_of {S : State n} (h : FiniteEnergy S) : ReaderB.Epni.FiniteEnergy S.op := by
  unfold ReaderB.Epni.FiniteEnergy
  refine h.congr fun k => ?_
  simp only [totalNumber, ReaderB.Epni.tot, Nat.cast_sum]
  rfl

theorem ofReal_mul_div (hn : 1 ≤ n) (y : ℝ) :
    ENNReal.ofReal (n * y) / (n : ENNReal) = ENNReal.ofReal y := by
  have h0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    mul_comm, ENNReal.mul_div_cancel_right h0 (ENNReal.natCast_ne_top n)]

theorem thermal_output_A {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ρC : ReaderA.EPNI.Op n)
    (hC : ReaderA.EPNI.IsBSOutput η (thS n a ha).op (thS n b hb).op ρC) :
    ρC = (thS n (η * a + (1 - η) * b)
      (add_nonneg (mul_nonneg h0 ha) (mul_nonneg (sub_nonneg.mpr h1) hb))).op := by
  obtain ⟨_, SC, hSC, hout⟩ := EpniBridgeA.outputBridgeA EpniCompact.positiveTraceOneHasEigenDecomp
    n η h0 h1 (thS n a ha) (thS n b hb) ρC (A_isState _) (A_isState _) hC
  rw [← hSC, output_eq (Set.mem_Icc.mpr ⟨h0, h1⟩) hout, thermal_out]

theorem thermal_output_B {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ρC : Fock n →L[ℂ] Fock n)
    (hC : ReaderB.Epni.IsBSOutput η (thS n a ha).op (thS n b hb).op ρC) :
    ρC = (thS n (η * a + (1 - η) * b)
      (add_nonneg (mul_nonneg h0 ha) (mul_nonneg (sub_nonneg.mpr h1) hb))).op := by
  obtain ⟨SC, hSC, hout⟩ := EpniOrtho.outputBridgeB n η h0 h1 (thS n a ha) (thS n b hb) ρC hC
  rw [← hSC, output_eq (Set.mem_Icc.mpr ⟨h0, h1⟩) hout, thermal_out]

end

end EpniThermalLib

namespace EpniClosure

open OAI OAI.EntropyPhotonNumber EpniThermalLib

/-! ## Reader A -/

theorem closure_A_thermal_wellDefined_lib : type_of% @ReaderA.EPNI.reading_thermal_wellDefined := by
  intro n r hr
  exact ⟨(thS n r hr).op, (A_thermal_iff hr _).2 rfl, A_isState _, A_energy_thS hr,
    A_entropy_thS hr, fun τ' h => (A_thermal_iff hr τ').1 h⟩

theorem closure_A_output_wellDefined_lib : type_of% @ReaderA.EPNI.reading_output_wellDefined := by
  intro n η hη0 hη1 ρA ρB hA hB
  let SA := EpniClosure.stateOfA EpniBridgeA.stateBridgeA ρA hA
  let SB := EpniClosure.stateOfA EpniBridgeA.stateBridgeA ρB hB
  refine ⟨(beamOutput η (Set.mem_Icc.mpr ⟨hη0, hη1⟩) SA SB).op,
    A_output_of_frozen hη0 hη1 SA SB _ (beamOutput_spec η _ SA SB), A_isState _, ?_⟩
  intro ρC' hC'
  obtain ⟨_, SC, hSC, hout⟩ := EpniBridgeA.outputBridgeA
    EpniCompact.positiveTraceOneHasEigenDecomp n η hη0 hη1 SA SB ρC' hA hB hC'
  rw [← hSC, output_eq (Set.mem_Icc.mpr ⟨hη0, hη1⟩) hout]

theorem closure_A_epni_thermal_equality_lib :
    type_of% @ReaderA.EPNI.reading_epni_thermal_equality := by
  intro n _ η hη0 hη1 rA rB hrA hrB τA τB ρC hτA hτB hC
  obtain rfl := (A_thermal_iff hrA τA).1 hτA
  obtain rfl := (A_thermal_iff hrB τB).1 hτB
  rw [thermal_output_A hη0 hη1 hrA hrB ρC hC]
  exact ⟨A_entropy_thS _, A_entropy_thS hrA, A_entropy_thS hrB⟩

theorem closure_A_cor_thermal_attenuator_bound_lib :
    type_of% @ReaderA.EPNI.reading_cor_thermal_attenuator_bound := by
  intro n hn NB hNB η hη0 hη1 ρ τ ρC hρ hE hτ hC
  obtain rfl := (A_thermal_iff hNB τ).1 hτ
  obtain ⟨fA, _, fC, ineq⟩ := EpniCompact.closure_A_thm_epni_uncond n hn η hη0 hη1 ρ
    (thS n NB hNB).op ρC hρ (A_isState _) hE (A_energy_thS_lt hNB) hC
  refine ⟨fA, fC, fun r hr hgr => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsC : 0 ≤ (ReaderA.EPNI.entropy ρC).toReal / n := div_nonneg ENNReal.toReal_nonneg hnR.le
  obtain ⟨hc0, hgc⟩ := EpniClosure.gInv_spec hsC
  have hgB : ReaderA.EPNI.g NB = (ReaderA.EPNI.entropy (thS n NB hNB).op).toReal / n := by
    rw [A_entropy_thS, ENNReal.toReal_ofReal (mul_nonneg hnR.le
      (by rw [EpniClosure.gA_eq]; exact EpniClosure.g_nonneg hNB)),
      mul_div_cancel_left₀ _ hnR.ne']
  have key := ineq r NB _ hr hgr hNB hgB hc0 (by rw [EpniClosure.gA_eq]; exact hgc)
  rw [EpniClosure.gA_eq]
  calc g (η * r + (1 - η) * NB) ≤ g (gInv ((ReaderA.EPNI.entropy ρC).toReal / n)) :=
        EpniClosure.g_strictMonoOn.monotoneOn
          (show η * r + (1 - η) * NB ∈ Set.Ici (0 : ℝ) from
            add_nonneg (mul_nonneg hη0 hr) (mul_nonneg (sub_nonneg.mpr hη1) hNB)) hc0 key
    _ = _ := hgc

theorem closure_A_cor_thermal_attenuator_attained_lib :
    type_of% @ReaderA.EPNI.reading_cor_thermal_attenuator_attained := by
  intro n hn s NB _ hNB η hη0 hη1 r hr hgr τr τ ρC hτr hτ hC
  obtain rfl := (A_thermal_iff hr τr).1 hτr
  obtain rfl := (A_thermal_iff hNB τ).1 hτ
  rw [thermal_output_A hη0 hη1 hr hNB ρC hC]
  refine ⟨A_isState _, A_energy_thS_lt hr, by rw [A_entropy_thS, hgr], ?_⟩
  rw [A_entropy_thS, ofReal_mul_div hn]

theorem closure_A_cor_thermal_attenuator_minimum_lib :
    type_of% @ReaderA.EPNI.reading_cor_thermal_attenuator_minimum := by
  intro n hn s NB hs hNB η hη0 hη1 r hr hgr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · simp only [Set.mem_setOf_eq]
    refine ⟨(thS n r hr).op, (thS n NB hNB).op,
      (beamOutput η (Set.mem_Icc.mpr ⟨hη0, hη1⟩) (thS n r hr) (thS n NB hNB)).op, A_isState _, A_energy_thS_lt hr,
      by rw [A_entropy_thS, hgr], (A_thermal_iff hNB _).2 rfl,
      A_output_of_frozen hη0 hη1 _ _ _ (beamOutput_spec _ _ _ _), ?_⟩
    rw [thermal_out, A_entropy_thS, ofReal_mul_div hn]
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨ρ, τ, ρC, hρ, hE, hS, hτ, hC, rfl⟩ := hx
    obtain ⟨_, fC, hb⟩ :=
      closure_A_cor_thermal_attenuator_bound_lib n hn NB hNB η hη0 hη1 ρ τ ρC hρ hE hτ hC
    have hgr' : ReaderA.EPNI.g r = (ReaderA.EPNI.entropy ρ).toReal / n := by
      rw [hS, ENNReal.toReal_ofReal (mul_nonneg hnR.le hs), mul_div_cancel_left₀ _ hnR.ne', hgr]
    calc ENNReal.ofReal (ReaderA.EPNI.g (η * r + (1 - η) * NB))
        ≤ ENNReal.ofReal ((ReaderA.EPNI.entropy ρC).toReal / n) :=
          ENNReal.ofReal_le_ofReal (hb r hr hgr')
      _ = ReaderA.EPNI.entropy ρC / n := by
          rw [ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_toReal fC.ne, ENNReal.ofReal_natCast]

theorem closure_A_abstract_attenuator_lib : type_of% @ReaderA.EPNI.reading_abstract_attenuator :=
  fun n hn s NB η hs hNB hη0 hη1 r hr hgr =>
    closure_A_cor_thermal_attenuator_minimum_lib n hn s NB hs hNB η hη0 hη1 r hr hgr

/-! ## Reader B -/

theorem closure_B_thermal_equality_lib : type_of% @ReaderB.Epni.reading_thermal_equality := by
  intro n hn η rA rB h0 h1 hrA hrB ρA ρB ρC hA hB hC sC tC SC gC
  obtain rfl := (B_thermal_iff hrA ρA).1 hA
  obtain rfl := (B_thermal_iff hrB ρB).1 hB
  obtain rfl := thermal_output_B h0 h1 hrA hrB ρC hC
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hE := EpniEntropyB.entropyBridgeB n _ sC SC.1 SC.2
  rw [thS_entropy] at hE
  have h2 : g tC = sC / n := gC.2
  have h3 : g tC = g (η * rA + (1 - η) * rB) := by
    rw [h2, ← hE, mul_div_cancel_left₀ _ hnR.ne']
  exact EpniClosure.g_strictMonoOn.injOn (show tC ∈ Set.Ici (0 : ℝ) from gC.1)
    (show η * rA + (1 - η) * rB ∈ Set.Ici (0 : ℝ) from
      add_nonneg (mul_nonneg h0 hrA) (mul_nonneg (sub_nonneg.mpr h1) hrB)) h3

theorem closure_B_cor_bound_lib : type_of% @ReaderB.Epni.reading_cor_bound := by
  intro n hn η N_B h0 h1 hN ρ τ ρC hρ eρ hτ hC s sC S SC t gt
  obtain rfl := (B_thermal_iff hN τ).1 hτ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsC : 0 ≤ sC / n := div_nonneg SC.1 hnR.le
  obtain ⟨hc0, hgc⟩ := EpniClosure.gInv_spec hsC
  have hgB : ReaderB.Epni.IsGinv (n * g N_B / n) N_B :=
    ⟨hN, by show g N_B = n * g N_B / n; rw [mul_div_cancel_left₀ _ hnR.ne']⟩
  have key := EpniEntropyB.closure_B_thm_epni_uncond n hn η h0 h1 ρ (thS n N_B hN).op ρC hρ
    (B_isState _) eρ (B_fe_of (thS_finiteEnergy n hN)) hC s (n * g N_B) sC S (B_ent_thS hN) SC
    t N_B (gInv (sC / n)) gt hgB ⟨hc0, hgc⟩
  show g (η * t + (1 - η) * N_B) ≤ sC / n
  calc g (η * t + (1 - η) * N_B) ≤ g (gInv (sC / n)) :=
        EpniClosure.g_strictMonoOn.monotoneOn
          (show η * t + (1 - η) * N_B ∈ Set.Ici (0 : ℝ) from
            add_nonneg (mul_nonneg h0 gt.1) (mul_nonneg (sub_nonneg.mpr h1) hN)) hc0 key
    _ = sC / n := hgc

theorem closure_B_cor_attained_lib : type_of% @ReaderB.Epni.reading_cor_attained := by
  intro n _ η N_B s h0 h1 hN _ t gt ρ τ ρC hρ hτ hC
  obtain rfl := (B_thermal_iff gt.1 ρ).1 hρ
  obtain rfl := (B_thermal_iff hN τ).1 hτ
  obtain rfl := thermal_output_B h0 h1 gt.1 hN ρC hC
  refine ⟨B_isState _, B_fe_of (thS_finiteEnergy n gt.1), ?_, B_ent_thS _⟩
  have e : (n : ℝ) * s = n * g t := by rw [← gt.2]; rfl
  rw [e]
  exact B_ent_thS gt.1

theorem closure_B_cor_minimum_lib : type_of% @ReaderB.Epni.reading_cor_minimum := by
  intro n hn η N_B s h0 h1 hN _ t gt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · simp only [ReaderB.Epni.feasible, Set.mem_setOf_eq]
    refine ⟨(thS n t gt.1).op, (thS n N_B hN).op,
      (beamOutput η (Set.mem_Icc.mpr ⟨h0, h1⟩) (thS n t gt.1) (thS n N_B hN)).op, B_isState _,
      B_fe_of (thS_finiteEnergy n gt.1), (B_thermal_iff hN _).2 rfl,
      B_output_of_frozen h0 h1 _ _ _ (beamOutput_spec _ _ _ _), ?_, ?_⟩
    · have e : (n : ℝ) * s = n * g t := by rw [← gt.2]; rfl
      rw [e]; exact B_ent_thS gt.1
    · rw [thermal_out]; exact B_ent_thS _
  · intro x hx
    simp only [ReaderB.Epni.feasible, Set.mem_setOf_eq] at hx
    obtain ⟨ρ, τ, ρC, hρ, eρ, hτ, hC, S, SC⟩ := hx
    have gt' : ReaderB.Epni.IsGinv (n * s / n) t :=
      ⟨gt.1, by rw [gt.2, mul_div_cancel_left₀ _ hnR.ne']⟩
    have := closure_B_cor_bound_lib n hn η N_B h0 h1 hN ρ τ ρC hρ eρ hτ hC (n * s) (n * x) S SC t gt'
    rwa [mul_div_cancel_left₀ _ hnR.ne'] at this

theorem closure_B_abstract_minimum_lib : type_of% @ReaderB.Epni.reading_abstract_minimum :=
  fun n hn η N_B s h0 h1 hN hs t gt => closure_B_cor_minimum_lib n hn η N_B s h0 h1 hN hs t gt

end EpniClosure

#print axioms EpniClosure.closure_A_output_wellDefined_lib
#print axioms EpniClosure.closure_A_thermal_wellDefined_lib
#print axioms EpniClosure.closure_A_epni_thermal_equality_lib
#print axioms EpniClosure.closure_A_cor_thermal_attenuator_bound_lib
#print axioms EpniClosure.closure_A_cor_thermal_attenuator_minimum_lib
#print axioms EpniClosure.closure_A_cor_thermal_attenuator_attained_lib
#print axioms EpniClosure.closure_A_abstract_attenuator_lib
#print axioms EpniClosure.closure_B_thermal_equality_lib
#print axioms EpniClosure.closure_B_cor_bound_lib
#print axioms EpniClosure.closure_B_cor_minimum_lib
#print axioms EpniClosure.closure_B_cor_attained_lib
#print axioms EpniClosure.closure_B_abstract_minimum_lib
