-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T0828Z/O/epni/closure/Closure.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import Readings.epni
import OAI.InformationTheory.PhotonNumber.Inequality

/-!
# Closure of family `epni` (O141) against `ComparatorChallenges/EntropyPhotonNumber.lean`

The frozen challenge has one theorem, `OAI.EntropyPhotonNumber.entropy_photon_number_inequality`:
for `n ≥ 1`, frozen `State`s `ρA ρB ρC` (positive bounded operator on `ℓ²(ℕⁿ)` with number-basis
diagonal `HasSum … 1`), `FiniteEnergy ρA`, `FiniteEnergy ρB`, `η ∈ [0,1]` and
`IsBeamSplitterOutput η ρA ρB ρC`, `η gInv(S(ρA)/n) + (1-η) gInv(S(ρB)/n) ≤ gInv(S(ρC)/n)`.
Scope document 273: the inequality only; the thermal-attenuator and broadcast consequences are
declared outside.

## Audit of the frozen statement (proved here)

* `frozen_gInv_genuine`: `g 0 = 0` (Lean's `log 0 = 0` is the printed `0 log 0 = 0`), `g`
  continuous, strictly increasing on `[0,∞)` (`g_strictMonoOn`, derivative `log(t+1) - log t`),
  onto `[0,∞)` (`log(t+1) ≤ g t`, `exists_g_eq`); the frozen `gInv` (`sInf` of the lower level
  cut) is the two-sided inverse on `[0,∞)` (`gInv_spec`, `gInv_g`, `gInv_eq_of_g_eq`), and
  `gInv s = 0` for `s ≤ 0`. No junk value from `gInv`.
* `frozen_hypotheses_satisfiable`: the vacuum `vac n = |0⟩⟨0|` is a frozen `State` with
  `FiniteEnergy`, and `IsBeamSplitterOutput η vac vac vac` holds for every `η`
  (`outputBlock_vac` computes the blocks). The hypotheses are not vacuous. (η = 1 with
  `ρC = ρA` not done.)
* `oneModeBeamCoefficient` encodes `c = √η a + √(1-η) b`, `d = -√(1-η) a + √η b`, as
  `⟨k,e|_{cd} |a,b⟩_{ab}`: `oneMode_one_photon` (a photon from A exits in C with amplitude `√η`,
  in D with `-√(1-η)`; from B: `√(1-η)`, `√η`), `oneMode_HOM` (`⟨1,1|1,1⟩ = 2η-1`, zero at
  `η = 1/2`: the Hong–Ou–Mandel dip, so the sign of the second row and the factorial
  normalisation are right), `oneMode_two_photon` (`|⟨1,1|_{cd}|2,0⟩|² = 2η(1-η)`).
* Junk in `entropy` (a `tsum`, value `0` when not summable): junk for `ρC` would only make the
  frozen inequality stronger (`gInv 0 = 0` on the right); junk for `ρA`/`ρB` would weaken it.
  Not proved here, named as Props: `EntropySummable` (finite energy ⇒ the `cfc` diagonal is
  summable: the paper's energy/entropy lemma) and `OutputFiniteEnergy` (passive mixing preserves
  total number, so `ρC` has finite energy). Both are mathematically true; the frozen theorem does
  not assume `FiniteEnergy ρC`, so it is not weakened by its absence. The `cfc` is not junk for
  a positive operator (self-adjoint ⇒ normal, `z ↦ -(re z) log (re z)` continuous): not proved.

## Bridges proved

* `gA_eq` (reader A's `g` via `negMulLog`), `gB_eq` (`rfl`), `gC_eq` (reader C's `xlogx`):
  all equal the frozen `g`; with `gInv_eq_of_g_eq`, every reader's relational `g⁻¹`
  (`0 ≤ t ∧ g t = s`) is `t = gInv s`.
* Reader B: `IsState ρ` is literally the frozen `State` fields (`stateOfB`), `FiniteEnergy` is
  the frozen one up to `Nat.cast_sum` (`finiteEnergy_of_B`).
* Reader A: finite `energy` (in `ℝ≥0∞`) gives the frozen `FiniteEnergy` (`finiteEnergy_of_A`,
  diagonal entries of a positive operator are `≥ 0`: `diag_nonneg`).

## Missing bridges (stated as named Props; readings proved modulo them)

* `EntropyBridgeB` / `EntropyBridgeA`: eigenvalue entropy `∑ -pᵢ log pᵢ` = frozen
  `cfc`-diagonal `tsum` (needs `cfc f ρ ψ = f(p) ψ` on eigenvectors, completeness of the
  eigenfamily, basis independence of the trace of a positive trace-class operator: none in
  Mathlib for `lp`). `EntropyBridgeA` also contains "finite energy ⇒ finite entropy".
* `OutputBridgeB` / `OutputBridgeA`: the readers' beam-splitter relations give a frozen
  `State` with `IsBeamSplitterOutput`. Core: the transpose identity
  `oneModeBeamCoefficient η k e a b = ReaderB.Epni.v1 η a b k e` (reader A: `bsAmp η k e a b`),
  i.e. orthogonality of the rotation on number states (`⟨k,e|_{cd}|a,b⟩ = ⟨a,b|_{ab}|k,e⟩_{cd}`
  for real amplitudes), reindexing (B: `tsum` over 4-tuples; A: `pairs`) to `SectorSplit`, and
  "the partial trace of a state is a state" (absent from Mathlib).
* `StateBridgeA`: reader A's `EigenDecomp` gives positivity and number-basis trace one.
* `OutputFiniteEnergy` (frozen side, see the audit).

## Links (reader theorem → status)

Reader A (`ReaderA.EPNI`)
* `reading_g_inverse`: closed, `closure_A_g_inverse` (proved directly, no frozen statement).
* `reading_thm_epni`: closed modulo `StateBridgeA`, `EntropyBridgeA`, `OutputBridgeA`,
  `OutputFiniteEnergy` (`closure_A_thm_epni`, uses `entropy_photon_number_inequality`). A is
  strictly stronger than the frozen theorem: it also asserts `S(ρA), S(ρB), S(ρC) < ∞`; that part
  has no frozen statement (it is the content of `EntropyBridgeA` + `OutputFiniteEnergy`).
* `reading_abstract_epni`: same, `closure_A_abstract_epni`.
* `reading_output_wellDefined`: open (c), no frozen statement (existence, uniqueness and
  state property of the partial trace; Mathlib has no partial trace on `lp`).
* `reading_thermal_wellDefined`: open (c), no frozen statement (thermal state, `S(τ_r) = n g(r)`,
  energy `n r`); auxiliary, not mentioned by document 273.
* `reading_epni_thermal_equality`: open (c), no frozen statement; the equality case for thermal
  inputs is neither claimed nor excluded by document 273 (undisclosed omission of a remark).
* `reading_cor_thermal_attenuator_bound`, `_minimum`, `_attained`, `reading_abstract_attenuator`:
  no frozen statement; disclosed as outside by document 273.

Reader B (`ReaderB.Epni`)
* `reading_thm_epni`: closed modulo `EntropyBridgeB`, `OutputBridgeB` (`closure_B_thm_epni`).
  B assumes real entropies `Ent ρ s` for all three states (finiteness of `S(ρC)` is a hypothesis,
  as for the frozen theorem's junk-free reading), so B is not stronger than the frozen theorem.
* `reading_abstract_epni`: same, `closure_B_abstract_epni`.
* `reading_thermal_equality`: open (c), no frozen statement (as reader A's).
* `reading_cor_bound`, `reading_cor_minimum`, `reading_cor_attained`, `reading_abstract_minimum`:
  no frozen statement; disclosed as outside by document 273.

Reader C (`ReaderC`)
* `reading_thm_epni`: gap proved, `gap_C_thm_epni`: the output relation `BSOut` is a universally
  quantified parameter, so the statement is false (`BSOut := True`, `η = 1`, `ρA = ρB` the
  maximally mixed state on `{|0⟩,|1⟩}` with entropy `log 2`, `ρC` the vacuum). Reader defect.
  Under the intended `BSOut` it would need: C's matrix `State` → bounded positive operator
  (absent), `HasEntropy` ↔ frozen `entropy` (as `EntropyBridgeB`), and `BSOut` := frozen
  `IsBeamSplitterOutput` through that bridge: open.
* `reading_cor_thermal_attenuator_bound`: gap proved, `gap_C_cor_bound` (`BSOut := True`);
  out of scope (disclosed).
* `reading_cor_thermal_attenuator_min`: gap proved, `gap_C_cor_min` (`BSOut := False`); out of
  scope (disclosed).

No reader states the broadcast capacity region (disclosed as outside by document 273).
-/

namespace EpniClosure

open OAI.EntropyPhotonNumber

/-! ## 1. `g` and `gInv`: `gInv` is the genuine inverse of `g` on `[0, ∞)` -/

theorem g_zero : g 0 = 0 := by simp [g]

theorem g_continuous : Continuous g := by
  have h1 : Continuous fun t : ℝ => (t + 1) * Real.log (t + 1) :=
    Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  exact h1.sub Real.continuous_mul_log

theorem log_le_g {t : ℝ} (ht : 0 ≤ t) : Real.log (t + 1) ≤ g t := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp [g]
  · have hl : Real.log t ≤ Real.log (t + 1) := Real.log_le_log h (by linarith)
    have : 0 ≤ t * (Real.log (t + 1) - Real.log t) := mul_nonneg h.le (by linarith)
    unfold g; nlinarith [this]

theorem g_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t :=
  (Real.log_nonneg (by linarith)).trans (log_le_g ht)

theorem g_strictMonoOn : StrictMonoOn g (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) g_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx : (0 : ℝ) < x := hx
  have h1 : HasDerivAt (fun t : ℝ => (t + 1) * Real.log (t + 1)) (Real.log (x + 1) + 1) x := by
    have h := (Real.hasDerivAt_mul_log (x := x + 1) (by linarith)).comp x
      ((hasDerivAt_id x).add_const 1)
    rw [mul_one] at h
    exact h
  have h3 : HasDerivAt g (Real.log (x + 1) + 1 - (Real.log x + 1)) x :=
    h1.sub (Real.hasDerivAt_mul_log hx.ne')
  rw [h3.deriv]
  have := Real.log_lt_log hx (by linarith : x < x + 1)
  linarith

theorem exists_g_eq {s : ℝ} (hs : 0 ≤ s) : ∃ t, 0 ≤ t ∧ g t = s := by
  have hT : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hgT : s ≤ g (Real.exp s - 1) := by
    have := log_le_g hT
    rwa [sub_add_cancel, Real.log_exp] at this
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hT g_continuous.continuousOn
    (show s ∈ Set.Icc (g 0) (g (Real.exp s - 1)) from ⟨by rw [g_zero]; exact hs, hgT⟩)
  exact ⟨t, ht.1, hgt⟩

theorem gInv_eq_of_g_eq {s t : ℝ} (ht : 0 ≤ t) (hgt : g t = s) : gInv s = t := by
  unfold gInv
  refine IsLeast.csInf_eq ⟨⟨ht, hgt.ge⟩, ?_⟩
  rintro u ⟨hu, hsu⟩
  by_contra h
  have := g_strictMonoOn (show u ∈ Set.Ici (0 : ℝ) from hu) (show t ∈ Set.Ici (0 : ℝ) from ht)
    (not_le.mp h)
  linarith

theorem gInv_g {t : ℝ} (ht : 0 ≤ t) : gInv (g t) = t := gInv_eq_of_g_eq ht rfl

theorem gInv_spec {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gInv s ∧ g (gInv s) = s := by
  obtain ⟨t, ht, hgt⟩ := exists_g_eq hs
  rw [gInv_eq_of_g_eq ht hgt]; exact ⟨ht, hgt⟩

theorem gInv_of_nonpos {s : ℝ} (hs : s ≤ 0) : gInv s = 0 := by
  unfold gInv
  exact IsLeast.csInf_eq ⟨⟨le_rfl, by rw [g_zero]; exact hs⟩, fun u hu => hu.1⟩

/-- Audit of the frozen `g`, `gInv`: `g 0 = 0` (with `Real.log 0 = 0`), `g` continuous, strictly
increasing on `[0,∞)`, onto `[0,∞)`; `gInv` (the `sInf` of the lower level cut) is its two-sided
inverse there, and `gInv s = 0` for `s ≤ 0` (never used: entropies are `≥ 0`). -/
theorem frozen_gInv_genuine :
    g 0 = 0 ∧ Continuous g ∧ StrictMonoOn g (Set.Ici 0) ∧
      (∀ s, 0 ≤ s → 0 ≤ gInv s ∧ g (gInv s) = s) ∧ (∀ t, 0 ≤ t → gInv (g t) = t) ∧
      (∀ s, s ≤ 0 → gInv s = 0) :=
  ⟨g_zero, g_continuous, g_strictMonoOn, fun _ hs => gInv_spec hs, fun _ ht => gInv_g ht,
    fun _ hs => gInv_of_nonpos hs⟩

/-! ### The readers' `g` -/

theorem gA_eq : ReaderA.EPNI.g = g := by
  funext t; simp only [ReaderA.EPNI.g, Real.negMulLog, g]; ring

theorem gB_eq : ReaderB.Epni.g = g := rfl

theorem xlogx_eq (x : ℝ) : ReaderC.xlogx x = x * Real.log x := by
  unfold ReaderC.xlogx; split_ifs with hx
  · simp [hx]
  · rfl

theorem gC_eq : ReaderC.gfun = g := by
  funext t; simp only [ReaderC.gfun, xlogx_eq, g]

/-- Reader A's `reading_g_inverse`, proved directly (no frozen statement needed). -/
theorem closure_A_g_inverse : type_of% @ReaderA.EPNI.reading_g_inverse := by
  intro s hs
  rw [gA_eq]
  obtain ⟨t, ht, hgt⟩ := exists_g_eq hs
  refine ⟨t, ⟨ht, hgt⟩, ?_⟩
  rintro r ⟨hr, hgr⟩
  rw [← gInv_eq_of_g_eq hr hgr, gInv_eq_of_g_eq ht hgt]

/-! ## 2. Frozen definitions: number basis, vacuum, non-vacuity of `IsBeamSplitterOutput` -/

theorem inner_numberKet {n : ℕ} (a b : NumberIndex n) :
    inner ℂ (numberKet a) (numberKet b) = if a = b then 1 else 0 := by
  simp [numberKet, lp.inner_single_left, Pi.single_apply]

theorem diag_nonneg {n : ℕ} (S : State n) (k : NumberIndex n) : 0 ≤ (entry S.op k k).re :=
  S.positive.re_inner_nonneg_right (numberKet k)

/-- The vacuum projector `|0⟩⟨0|`. -/
noncomputable def vacOp (n : ℕ) : Fock n →L[ℂ] Fock n :=
  InnerProductSpace.rankOne ℂ (numberKet (0 : NumberIndex n)) (numberKet 0)

theorem entry_vacOp {n : ℕ} (k l : NumberIndex n) :
    entry (vacOp n) k l = if k = 0 ∧ l = 0 then 1 else 0 := by
  simp only [entry, vacOp, InnerProductSpace.rankOne_apply, inner_smul_right, inner_numberKet]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl, eq_comm]

noncomputable def vac (n : ℕ) : State n where
  op := vacOp n
  positive := InnerProductSpace.isPositive_rankOne_self _
  trace_one := by
    have : (fun k : NumberIndex n => (entry (vacOp n) k k).re) = fun k => if k = 0 then 1 else 0 := by
      funext k; rw [entry_vacOp]; by_cases hk : k = 0 <;> simp [hk]
    rw [this]; exact hasSum_ite_eq 0 1

theorem entry_vac {n : ℕ} (k l : NumberIndex n) :
    entry (vac n).op k l = if k = 0 ∧ l = 0 then 1 else 0 := entry_vacOp k l

theorem vac_finiteEnergy (n : ℕ) : FiniteEnergy (vac n) := by
  have : (fun k : NumberIndex n => (totalNumber k : ℝ) * (entry (vac n).op k k).re) = fun _ => 0 := by
    funext k; rw [entry_vac]; by_cases hk : k = 0
    · subst hk; simp [totalNumber]
    · simp [hk]
  unfold FiniteEnergy; rw [this]; exact summable_zero

theorem oneMode_zero (η : ℝ) : oneModeBeamCoefficient η 0 0 0 0 = 1 := by
  simp [oneModeBeamCoefficient]

theorem outputBlock_vac (η : ℝ) {n : ℕ} (k l e : NumberIndex n) :
    outputBlock η (vac n) (vac n) k l e = if k = 0 ∧ l = 0 ∧ e = 0 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    have hz : ∀ a : SectorSplit (0 : NumberIndex n) 0, splitLeft a = 0 ∧ splitRight a = 0 := by
      intro a
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;>
      · have := (a j).isLt
        simp only [splitLeft, splitRight, Pi.zero_apply] at this ⊢
        omega
    have hterm : ∀ a b : SectorSplit (0 : NumberIndex n) 0,
        (beamCoefficient η 0 0 (splitLeft a) (splitRight a) : ℂ) *
          entry (vac n).op (splitLeft a) (splitLeft b) *
          entry (vac n).op (splitRight a) (splitRight b) *
          (beamCoefficient η 0 0 (splitLeft b) (splitRight b) : ℂ) = 1 := by
      intro a b
      rw [(hz a).1, (hz a).2, (hz b).1, (hz b).2, entry_vac]
      simp [beamCoefficient, oneMode_zero]
    let _ : Unique (SectorSplit (0 : NumberIndex n) 0) :=
      { default := fun _ => ⟨0, by simp⟩
        uniq := fun a => funext fun j => Fin.ext (by
          have := (a j).isLt
          simp only [Pi.zero_apply] at this
          show (a j : ℕ) = 0
          omega) }
    unfold outputBlock
    rw [Fintype.sum_unique, Fintype.sum_unique]
    exact hterm _ _
  · apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    rw [entry_vac, entry_vac]
    split_ifs with h1 h2
    · exfalso; apply h
      have key : ∀ j, k j = 0 ∧ e j = 0 ∧ l j = 0 := by
        intro j
        have h1a := congr_fun h1.1 j; have h1b := congr_fun h1.2 j
        have h2a := congr_fun h2.1 j; have h2b := congr_fun h2.2 j
        simp only [splitLeft, splitRight, Pi.zero_apply] at h1a h1b h2a h2b
        omega
      exact ⟨funext fun j => (key j).1, funext fun j => (key j).2.2, funext fun j => (key j).2.1⟩
    all_goals simp

/-- Non-vacuity of the frozen hypotheses: vacuum inputs, vacuum output, any `η`. -/
theorem vac_isBeamSplitterOutput (η : ℝ) (n : ℕ) :
    IsBeamSplitterOutput η (vac n) (vac n) (vac n) := by
  intro k l
  have hfun : outputBlock η (vac n) (vac n) k l =
      fun e => if k = 0 ∧ l = 0 ∧ e = 0 then (1 : ℂ) else 0 := funext (outputBlock_vac η k l)
  rw [hfun, entry_vac]
  by_cases h : k = 0 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h
    simpa using hasSum_ite_eq (0 : NumberIndex n) (1 : ℂ)
  · have : ∀ e : NumberIndex n, ¬ (k = 0 ∧ l = 0 ∧ e = 0) := fun e he => h ⟨he.1, he.2.1⟩
    rw [if_neg h]
    have h' : (fun e : NumberIndex n => (if k = 0 ∧ l = 0 ∧ e = 0 then (1 : ℂ) else 0)) =
        fun _ => 0 := funext fun e => if_neg (this e)
    rw [h']; exact hasSum_zero

theorem frozen_hypotheses_satisfiable (n : ℕ) (η : ℝ) :
    FiniteEnergy (vac n) ∧ IsBeamSplitterOutput η (vac n) (vac n) (vac n) :=
  ⟨vac_finiteEnergy n, vac_isBeamSplitterOutput η n⟩

/-! ### `oneModeBeamCoefficient` on one and two photons:
`⟨k,e|_{cd} |a,b⟩_{ab}` with `c = √η a + √(1-η) b`, `d = -√(1-η) a + √η b`. -/

theorem oneMode_one_photon (η : ℝ) :
    oneModeBeamCoefficient η 1 0 1 0 = Real.sqrt η ∧
    oneModeBeamCoefficient η 0 1 1 0 = -Real.sqrt (1 - η) ∧
    oneModeBeamCoefficient η 1 0 0 1 = Real.sqrt (1 - η) ∧
    oneModeBeamCoefficient η 0 1 0 1 = Real.sqrt η := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [oneModeBeamCoefficient, Finset.sum_range_succ]

/-- Hong–Ou–Mandel: `⟨1,1|_{cd}|1,1⟩_{ab} = 2η - 1`, zero at `η = 1/2`
(the factorial normalisation and the sign of the second row are right). -/
theorem oneMode_HOM {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    oneModeBeamCoefficient η 1 1 1 1 = 2 * η - 1 := by
  simp [oneModeBeamCoefficient, Finset.sum_range_succ]
  have a := Real.mul_self_sqrt h0
  have b := Real.mul_self_sqrt (by linarith : 0 ≤ 1 - η)
  nlinarith [a, b]

/-- Two photons in port A: the amplitude to find one photon in each output is
`-√2 √η √(1-η)`, probability `2η(1-η)` (binomial splitting). -/
theorem oneMode_two_photon {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    oneModeBeamCoefficient η 1 1 2 0 ^ 2 = 2 * η * (1 - η) := by
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have b := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - η by linarith)
  have c := Real.sq_sqrt h0
  simp [oneModeBeamCoefficient, Finset.sum_range_succ, Nat.factorial]
  first
  | (rw [inv_pow, a, b]; ring; done)
  | (simp only [mul_pow, div_pow, inv_pow, a, b, c]; ring; done)


/-! ## 3. Reader B: closed modulo two named bridges -/

/-- Reader B's `IsState` is literally the frozen `State` (same fields). -/
def stateOfB {n : ℕ} (ρ : Fock n →L[ℂ] Fock n) (h : ReaderB.Epni.IsState ρ) : State n :=
  ⟨ρ, h.1, h.2⟩

theorem finiteEnergy_of_B {n : ℕ} (S : State n) (h : ReaderB.Epni.FiniteEnergy S.op) :
    FiniteEnergy S := by
  have : (fun k : NumberIndex n => (totalNumber k : ℝ) * (entry S.op k k).re) =
      fun k => ReaderB.Epni.tot k * (ReaderB.Epni.ent S.op k k).re := by
    funext k; simp only [totalNumber, ReaderB.Epni.tot, Nat.cast_sum]; rfl
  unfold FiniteEnergy; rw [this]; exact h

/-- Missing bridge (entropy): for a state with an orthonormal eigenfamily whose eigenvalues sum
to one, the frozen `cfc`-diagonal entropy equals `∑ -pᵢ log pᵢ` (when that is finite).
Needs: `cfc f ρ ψᵢ = f(pᵢ) ψᵢ` for an eigenvector, completeness of the eigenfamily on the
support, and basis independence of the trace of the positive operator `cfc (-x log x) ρ`. -/
def EntropyBridgeB : Prop :=
  ∀ (n : ℕ) (S : State n) (s : ℝ), 0 ≤ s →
    ReaderB.Epni.IsEntropy S.op (ENNReal.ofReal s) → entropy S = s

/-- Missing bridge (output): reader B's output relation (matrix elements of `V`, `⟨p,q|V|k,l⟩`,
tsum over 4-tuples) determines a frozen state with the frozen output relation. Its core is
the transpose identity `oneModeBeamCoefficient η k e a b = ReaderB.Epni.v1 η a b k e`
(orthogonality of the passive rotation on number states), plus `ρC` being a state. -/
def OutputBridgeB : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 ≤ η → η ≤ 1 → ∀ (SA SB : State n) (ρC : Fock n →L[ℂ] Fock n),
    ReaderB.Epni.IsBSOutput η SA.op SB.op ρC →
      ∃ SC : State n, SC.op = ρC ∧ IsBeamSplitterOutput η SA SB SC

theorem closure_B_thm_epni (hE : EntropyBridgeB) (hO : OutputBridgeB) :
    type_of% @ReaderB.Epni.reading_thm_epni := by
  intro n hn η h0 h1 ρA ρB ρC hA hB eA eB hC sA sB sC SA SB SC tA tB tC gA gB gC
  obtain ⟨C, hCop, hCout⟩ := hO n η h0 h1 (stateOfB ρA hA) (stateOfB ρB hB) ρC hC
  have main := entropy_photon_number_inequality n hn (stateOfB ρA hA) (stateOfB ρB hB) C
    (finiteEnergy_of_B _ eA) (finiteEnergy_of_B _ eB) η ⟨h0, h1⟩ hCout
  have hSA : entropy (stateOfB ρA hA) = sA := hE n _ sA SA.1 SA.2
  have hSB : entropy (stateOfB ρB hB) = sB := hE n _ sB SB.1 SB.2
  have hSC : entropy C = sC := hE n C sC SC.1 (by rw [hCop]; exact SC.2)
  rw [hSA, hSB, hSC] at main
  rw [← gInv_eq_of_g_eq (s := sA / n) gA.1 gA.2, ← gInv_eq_of_g_eq (s := sB / n) gB.1 gB.2,
    ← gInv_eq_of_g_eq (s := sC / n) gC.1 gC.2]
  exact main

theorem closure_B_abstract_epni (hE : EntropyBridgeB) (hO : OutputBridgeB) :
    type_of% @ReaderB.Epni.reading_abstract_epni :=
  closure_B_thm_epni hE hO

/-! ## 4. Reader A: closed modulo named bridges -/

/-- Missing bridge: an `EigenDecomp` gives positivity and trace one in the number basis
(`⟨x,ρx⟩ = ∑ pᵢ |⟨ψᵢ,x⟩|²`; `∑_k ⟨k|ρ|k⟩ = ∑ pᵢ ‖ψᵢ‖² = 1` by Tonelli). -/
def StateBridgeA : Prop :=
  ∀ (n : ℕ) (ρ : ReaderA.EPNI.Op n), ReaderA.EPNI.IsState ρ →
    ρ.IsPositive ∧ HasSum (fun k => (ReaderA.EPNI.mel ρ k k).re) 1

/-- Missing bridge: for a finite-energy state, reader A's entropy (eigenvalue Shannon entropy in
`[0,∞]`) is finite and equals the frozen `cfc` entropy, which is `≥ 0`. Contains the paper's
lemma "finite energy ⇒ finite entropy" (so the frozen `tsum` is summable: no junk `0`). -/
def EntropyBridgeA : Prop :=
  ∀ (n : ℕ) (S : State n), FiniteEnergy S → ReaderA.EPNI.IsState S.op →
    ReaderA.EPNI.entropy S.op = ENNReal.ofReal (entropy S) ∧ 0 ≤ entropy S

/-- Missing bridge: reader A's output relation (`bsAmp`, `⟨m,m'|_{ab}|k,l⟩_{cd}`) gives a state
satisfying the frozen output relation (transpose identity
`oneModeBeamCoefficient η k l m m' = ReaderA.EPNI.bsAmp η k l m m'` plus reindexing
`pairs ↔ SectorSplit`, plus "the partial trace of a state is a state"). -/
def OutputBridgeA : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 ≤ η → η ≤ 1 → ∀ (SA SB : State n) (ρC : ReaderA.EPNI.Op n),
    ReaderA.EPNI.IsState SA.op → ReaderA.EPNI.IsState SB.op →
    ReaderA.EPNI.IsBSOutput η SA.op SB.op ρC →
      ReaderA.EPNI.IsState ρC ∧ ∃ SC : State n, SC.op = ρC ∧ IsBeamSplitterOutput η SA SB SC

/-- Missing fact on the frozen side (auditor question): passive mixing preserves total number,
so the output of finite-energy inputs has finite energy
(`Tr ρC N ≤ Tr (ρA ⊗ ρB)(N_a + N_b) = Tr ρA N + Tr ρB N`). -/
def OutputFiniteEnergy : Prop :=
  ∀ (n : ℕ) (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 → ∀ (SA SB SC : State n),
    FiniteEnergy SA → FiniteEnergy SB → IsBeamSplitterOutput η SA SB SC → FiniteEnergy SC

/-- Missing fact on the frozen side: the `entropy` `tsum` is summable for finite-energy states
(else its value is the junk `0`). Implied by `EntropyBridgeA`-type arguments. -/
def EntropySummable : Prop :=
  ∀ (n : ℕ) (S : State n), FiniteEnergy S →
    Summable fun k => (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re

def stateOfA (hS : StateBridgeA) {n : ℕ} (ρ : ReaderA.EPNI.Op n) (h : ReaderA.EPNI.IsState ρ) :
    State n :=
  ⟨ρ, (hS n ρ h).1, (hS n ρ h).2⟩

theorem finiteEnergy_of_A {n : ℕ} (S : State n) (h : ReaderA.EPNI.energy S.op < ⊤) :
    FiniteEnergy S := by
  have hnn : ∀ k, 0 ≤ (totalNumber k : ℝ) * (entry S.op k k).re :=
    fun k => mul_nonneg (Nat.cast_nonneg _) (diag_nonneg S k)
  have hs := ENNReal.summable_toReal h.ne
  unfold FiniteEnergy
  refine hs.congr (fun k => ?_)
  exact ENNReal.toReal_ofReal (hnn k)

theorem closure_A_thm_epni (hS : StateBridgeA) (hE : EntropyBridgeA) (hO : OutputBridgeA)
    (hF : OutputFiniteEnergy) : type_of% @ReaderA.EPNI.reading_thm_epni := by
  intro n hn η h0 h1 ρA ρB ρC hA hB hEA hEB hC
  obtain ⟨hCst, SC, hCop, hCout⟩ :=
    hO n η h0 h1 (stateOfA hS ρA hA) (stateOfA hS ρB hB) ρC hA hB hC
  have fA := finiteEnergy_of_A (stateOfA hS ρA hA) hEA
  have fB := finiteEnergy_of_A (stateOfA hS ρB hB) hEB
  have fC := hF n η ⟨h0, h1⟩ _ _ SC fA fB hCout
  have eA : ReaderA.EPNI.entropy ρA = ENNReal.ofReal (entropy (stateOfA hS ρA hA)) :=
    (hE n _ fA hA).1
  have eB : ReaderA.EPNI.entropy ρB = ENNReal.ofReal (entropy (stateOfA hS ρB hB)) :=
    (hE n _ fB hB).1
  have hCst' : ReaderA.EPNI.IsState SC.op := by rw [hCop]; exact hCst
  have eC : ReaderA.EPNI.entropy ρC = ENNReal.ofReal (entropy SC) := by
    rw [← hCop]; exact (hE n SC fC hCst').1
  have nA := (hE n _ fA hA).2
  have nB := (hE n _ fB hB).2
  have nC := (hE n SC fC hCst').2
  have main := entropy_photon_number_inequality n hn _ _ SC fA fB η ⟨h0, h1⟩ hCout
  refine ⟨by rw [eA]; exact ENNReal.ofReal_lt_top, by rw [eB]; exact ENNReal.ofReal_lt_top,
    by rw [eC]; exact ENNReal.ofReal_lt_top, ?_⟩
  intro rA rB rC hrA gA hrB gB hrC gC
  rw [eA, ENNReal.toReal_ofReal nA, gA_eq] at gA
  rw [eB, ENNReal.toReal_ofReal nB, gA_eq] at gB
  rw [eC, ENNReal.toReal_ofReal nC, gA_eq] at gC
  rw [← gInv_eq_of_g_eq hrA gA, ← gInv_eq_of_g_eq hrB gB, ← gInv_eq_of_g_eq hrC gC]
  exact main

theorem closure_A_abstract_epni (hS : StateBridgeA) (hE : EntropyBridgeA) (hO : OutputBridgeA)
    (hF : OutputFiniteEnergy) : type_of% @ReaderA.EPNI.reading_abstract_epni :=
  closure_A_thm_epni hS hE hO hF

/-! ## 5. Reader C: the output predicate `BSOut` is a universally quantified parameter, so the
reading theorems are provably false (instantiate `BSOut` by `True` or `False`). -/

/-- The coordinate equivalence `Idx 1 ≃ ℕ`. -/
abbrev e1 : ReaderC.Idx 1 ≃ ℕ := Equiv.funUnique (Fin 1) ℕ

theorem idx1_eq {k k' : ReaderC.Idx 1} : k = k' ↔ k 0 = k' 0 :=
  ⟨fun h => h ▸ rfl, fun h => funext fun j => by rw [Fin.fin_one_eq_zero j]; exact h⟩

theorem hasSum_idx1_single {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (m : ℕ) (a : α) :
    HasSum (fun k : ReaderC.Idx 1 => if k 0 = m then a else 0) a :=
  (e1.hasSum_iff (f := fun i : ℕ => if i = m then a else 0)).2 (hasSum_ite_eq m a)

/-- The one-mode diagonal state `∑ wᵢ |i⟩⟨i|` in reader C's model. -/
noncomputable def diagC (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) : ReaderC.State 1 where
  mat k k' := if k = k' then ((w (k 0) : ℝ) : ℂ) else 0
  herm k k' := by
    by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  psd s c := by
    have key : ∀ k ∈ s, (∑ k' ∈ s, starRingEnd ℂ (c k) *
        (if k = k' then ((w (k 0) : ℝ) : ℂ) else 0) * c k') =
        ((w (k 0) * Complex.normSq (c k) : ℝ) : ℂ) := by
      intro k hk
      simp only [mul_ite, ite_mul, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq s k, if_pos hk, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      ring
    rw [Finset.sum_congr rfl key, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => by
      rw [Complex.ofReal_re]; exact mul_nonneg (hw _) (Complex.normSq_nonneg _)
  trace_one := by
    have h2 : HasSum (fun k : ReaderC.Idx 1 => w (k 0)) 1 := e1.hasSum_iff.2 hs
    simpa using h2

/-- Basis vectors `|i⟩` of `ℓ²(ℕ¹)` as functions. -/
noncomputable def vC (i : ℕ) (k : ReaderC.Idx 1) : ℂ := if k 0 = i then 1 else 0

theorem diagC_spectral (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) :
    ReaderC.IsSpectralDecomp (diagC w hw hs) (fun i => w i) vC := by
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · intro i
    have : (fun k => ‖vC i k‖ ^ 2) = fun k : ReaderC.Idx 1 => if k 0 = i then (1 : ℝ) else 0 := by
      funext k; unfold vC; split_ifs <;> simp
    rw [this]; exact (hasSum_idx1_single i (1 : ℝ)).summable
  · intro i j
    have : (fun k => starRingEnd ℂ (vC i k) * vC j k) =
        fun k : ReaderC.Idx 1 => if k 0 = i then (if i = j then (1 : ℂ) else 0) else 0 := by
      funext k; unfold vC
      by_cases h1 : k 0 = i
      · by_cases h2 : i = j
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [this]; exact hasSum_idx1_single i _
  · intro i k
    have : (fun k' => (diagC w hw hs).mat k k' * vC i k') =
        fun k' => if k' = k then ((w i : ℝ) : ℂ) * vC i k else 0 := by
      funext k'
      show (if k = k' then ((w (k 0) : ℝ) : ℂ) else 0) * vC i k' = _
      by_cases h : k' = k
      · subst h; unfold vC; by_cases h' : k' 0 = i <;> simp [h']
      · simp [h, Ne.symm h]
    rw [this]; exact hasSum_ite_eq k _
  · intro k k'
    have : (fun i => ((w i : ℝ) : ℂ) * (vC i k * starRingEnd ℂ (vC i k'))) =
        fun i => if i = k 0 then (diagC w hw hs).mat k k' else 0 := by
      funext i
      show _ = if i = k 0 then (if k = k' then ((w (k 0) : ℝ) : ℂ) else 0) else 0
      unfold vC
      by_cases h1 : i = k 0
      · subst h1
        by_cases h2 : k = k'
        · subst h2; simp
        · have h3 : ¬ k' 0 = k 0 := fun h => h2 (idx1_eq.2 h.symm)
          simp [h2, h3]
      · have h3 : ¬ k 0 = i := fun h => h1 h.symm
        simp [h1, h3]
    rw [this]; exact hasSum_ite_eq _ _

noncomputable def w0 (i : ℕ) : ℝ := if i = 0 then 1 else 0
noncomputable def w1 (i : ℕ) : ℝ := if i < 2 then 1 / 2 else 0

theorem w0_nonneg (i : ℕ) : 0 ≤ w0 i := by unfold w0; split_ifs <;> norm_num
theorem w1_nonneg (i : ℕ) : 0 ≤ w1 i := by unfold w1; split_ifs <;> norm_num
theorem w0_sum : HasSum w0 1 := by unfold w0; exact hasSum_ite_eq (0 : ℕ) (1 : ℝ)
theorem w1_sum : HasSum w1 1 := by
  have h : HasSum w1 (∑ b ∈ Finset.range 2, w1 b) := hasSum_sum_of_ne_finset_zero
    (by intro b hb; rw [Finset.mem_range] at hb; simp [w1, hb])
  convert h using 1
  simp [Finset.sum_range_succ, w1]; norm_num

/-- Vacuum and the maximally mixed state on `{|0⟩, |1⟩}`, in reader C's model. -/
noncomputable def vacC : ReaderC.State 1 := diagC w0 w0_nonneg w0_sum
noncomputable def mixC : ReaderC.State 1 := diagC w1 w1_nonneg w1_sum

theorem vacC_entropy : ReaderC.HasEntropy vacC (ENNReal.ofReal 0) := by
  refine ⟨_, vC, diagC_spectral w0 w0_nonneg w0_sum, ?_⟩
  have : ∀ i, ENNReal.ofReal (-(ReaderC.xlogx (w0 i))) = 0 := by
    intro i; unfold w0; rw [xlogx_eq]; split_ifs <;> simp
  simp [this]

theorem mixC_entropy : ReaderC.HasEntropy mixC (ENNReal.ofReal (Real.log 2)) := by
  refine ⟨_, vC, diagC_spectral w1 w1_nonneg w1_sum, ?_⟩
  have hx : ∀ i, i < 2 → -(ReaderC.xlogx (w1 i)) = Real.log 2 / 2 := by
    intro i hi
    rw [xlogx_eq]; unfold w1
    rw [if_pos hi, one_div, Real.log_inv]; ring
  rw [tsum_eq_sum (s := Finset.range 2)
    (by intro b hb; rw [Finset.mem_range] at hb; simp [w1, hb, xlogx_eq])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hx 0 (by norm_num), hx 1 (by norm_num),
    ← ENNReal.ofReal_add (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
      (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
  congr 1; ring

theorem mixC_energy : ReaderC.energy mixC < ⊤ := by
  have h : ReaderC.energy mixC =
      ∑' m : ℕ, ENNReal.ofReal (w1 m) * ENNReal.ofReal (m : ℝ) := by
    unfold ReaderC.energy
    rw [← e1.tsum_eq]
    congr 1; funext k
    simp [mixC, diagC, ReaderC.numberOf]
    try rfl
  rw [h, tsum_eq_sum (s := Finset.range 2)
    (by intro b hb; rw [Finset.mem_range] at hb; simp [w1, hb])]
  simp [Finset.sum_range_succ]

theorem vacC_thermal : ReaderC.IsThermal 0 vacC := by
  intro k k'
  show (if k = k' then ((w0 (k 0) : ℝ) : ℂ) else 0) = _
  split_ifs with h
  · congr 1
    rw [Fin.prod_univ_one]; unfold w0
    by_cases h0 : k 0 = 0 <;> simp [h0]
  · rfl

theorem g_log_two : ∃ x : ℝ, 0 < x ∧ g x = Real.log 2 := by
  obtain ⟨x, hx0, hgx⟩ := exists_g_eq (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  refine ⟨x, ?_, hgx⟩
  rcases hx0.eq_or_lt with h | h
  · subst h; rw [g_zero] at hgx; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  · exact h

/-- Gap (b): reader C's `reading_thm_epni`, as a Lean statement (`BSOut` universally
quantified), is false: `BSOut := True`, `η = 1`, `ρA = ρB` maximally mixed on `{|0⟩,|1⟩}`
(entropy `log 2`), `ρC` the vacuum. -/
theorem gap_C_thm_epni : ¬ (type_of% @ReaderC.reading_thm_epni) := by
  intro H
  obtain ⟨x, hxpos, hgx⟩ := g_log_two
  have hG : ReaderC.IsGinv (Real.log 2 / ((1 : ℕ) : ℝ)) x :=
    ⟨hxpos.le, by simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
      by rw [gC_eq, hgx]; simp⟩
  have hG0 : ReaderC.IsGinv (0 / ((1 : ℕ) : ℝ)) 0 := ⟨le_rfl, by simp, by rw [gC_eq, g_zero]; simp⟩
  have := H (fun _ _ _ _ _ => True) 1 le_rfl 1 zero_le_one le_rfl mixC mixC vacC
    mixC_energy mixC_energy trivial (Real.log 2) (Real.log 2) 0 mixC_entropy mixC_entropy
    vacC_entropy x x 0 hG hG hG0
  norm_num at this
  linarith

/-- Gap (b): reader C's attenuator bound, as stated, is false (`BSOut := True`, `N_B = 0`,
`η = 1`, input maximally mixed, output vacuum). -/
theorem gap_C_cor_bound : ¬ (type_of% @ReaderC.reading_cor_thermal_attenuator_bound) := by
  intro H
  obtain ⟨x, hxpos, hgx⟩ := g_log_two
  have hG : ReaderC.IsGinv (Real.log 2 / ((1 : ℕ) : ℝ)) x :=
    ⟨hxpos.le, by simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
      by rw [gC_eq, hgx]; simp⟩
  have := H (fun _ _ _ _ _ => True) 1 le_rfl 1 0 zero_le_one le_rfl le_rfl vacC vacC_thermal
    mixC vacC mixC_energy trivial (Real.log 2) 0 mixC_entropy vacC_entropy x hG
  rw [gC_eq] at this
  norm_num [hgx] at this
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- Gap (b): reader C's attenuator minimum, as stated, is false (`BSOut := False`). -/
theorem gap_C_cor_min : ¬ (type_of% @ReaderC.reading_cor_thermal_attenuator_min) := by
  intro H
  obtain ⟨_, _, _, _, _, _, hF, _⟩ := H (fun _ _ _ _ _ => False) 1 le_rfl 0 1 0 le_rfl
    zero_le_one le_rfl le_rfl vacC vacC_thermal 0 ⟨le_rfl, le_rfl, by rw [gC_eq, g_zero]⟩
  exact hF

end EpniClosure

#print axioms EpniClosure.frozen_gInv_genuine
#print axioms EpniClosure.closure_A_g_inverse
#print axioms EpniClosure.frozen_hypotheses_satisfiable
#print axioms EpniClosure.oneMode_one_photon
#print axioms EpniClosure.oneMode_HOM
#print axioms EpniClosure.oneMode_two_photon
#print axioms EpniClosure.closure_B_thm_epni
#print axioms EpniClosure.closure_B_abstract_epni
#print axioms EpniClosure.closure_A_thm_epni
#print axioms EpniClosure.closure_A_abstract_epni
#print axioms EpniClosure.gap_C_thm_epni
#print axioms EpniClosure.gap_C_cor_bound
#print axioms EpniClosure.gap_C_cor_min
