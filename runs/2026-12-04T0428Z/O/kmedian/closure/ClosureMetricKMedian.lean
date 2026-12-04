import Readings.kmedian
import ComparatorChallenges.MetricKMedian

/-!
# Closure, family kmedian, module 1 of 4: challenge MetricKMedian (and reader C's encoding gaps)

The four challenges declare clashing names in pairs (`OAI.MetricKMedian.Instance` in MetricKMedian and
KMedianThreshold, `OAI.MetricKMedianRecovery.RationalMetricInput` in KMedianRecovery and
KMedianRefinedRecovery), so the closure is split into four modules, one per challenge. This module also holds
the reader C gaps, which need no frozen theorem.

Links in this module.
* `ReaderA.reading_threshold_main`: closed modulo the named encoding link `BridgeA_main` (a polynomial-time
  translation of reader A's instance encoding to `OAI.MetricKMedian.encodeInstance`), from
  `OAI.MetricKMedian.main_finite_work`; theorem `closure_A_threshold_main`. Cost and optimum agree exactly
  (`cost_toOAI_A`, `optimum_toOAI_A`, proved).
* `ReaderB.KMInst.reading_OPT_isLeast`: closed outright (`closure_B_OPT_isLeast`).
* `ReaderB.reading_threshold_main`: closed modulo the encoding link `BridgeB_main` (reader B's five-letter
  alphabet and field order), from `OAI.MetricKMedian.main_finite_work`; `closure_B_threshold_main`.
* `ReaderC.reading_threshold_main`: gap proved, the reading is FALSE (`gap_C_threshold_main`): the input
  encoding `encI` is a universally quantified parameter, and for the constant encoding no machine can output the
  indicator vectors of two instances with different point counts (TM2 outputs are unique,
  `tm2_output_unique`).
* `ReaderC.reading_threshold_corollary`: gap proved (`gap_C_threshold_corollary`): the reading implies that
  every NP language of reader C's model is in P of that model, so it holds only if its own hypothesis fails.
* `ReaderC.reading_global_application`: gap proved, FALSE (`gap_C_global_application`), same reason.
* `ReaderC.reading_refined_recovery`: gap proved, FALSE (`gap_C_refined_recovery`), same reason, on two
  normalized instances with a valid recovery witness (so the hypothesis is met, not vacuous).

Findings about the frozen statement MetricKMedian (proved here).
* `frozen_feasibleSets_nonempty`: the `else 0` branch of `optimum` is never taken; `frozen_optimum_le` and
  `frozen_optimum_attained`: `optimum` is the true minimum of `cost` over nonempty `S ⊆ F`, `|S| ≤ k`.
* `nearest_eq`: the `else 0` branch of `nearest` is never used by `Correct` (S is required nonempty) and
  `nearest` is the minimum distance.
* `tm2_output_unique`: Mathlib's `TM2OutputsInTime` determines the output (halted configurations do not step),
  so `TM2ComputableInPolyTime encodeInstance id algorithm` pins `algorithm` on every encoded instance.
-/

namespace KMedianClosure

/-! ## Determinism of TM2 outputs -/

theorem iterate_bind_none {σ : Type} (f : σ → Option σ) (k : ℕ) :
    (flip bind f)^[k] (none : Option σ) = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

theorem iterate_halted {σ : Type} (f : σ → Option σ) {b b' : σ} (hb : f b = none) (d : ℕ)
    (h : (flip bind f)^[d] (some b) = some b') : b = b' := by
  cases d with
  | zero => simpa using h
  | succ d =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f)^[d] (f b) = _ at h
    rw [hb, iterate_bind_none] at h
    cases h

theorem iterate_halt_unique {σ : Type} (f : σ → Option σ) {a b b' : σ}
    (hb : f b = none) (hb' : f b' = none) (n m : ℕ)
    (h1 : (flip bind f)^[n] (some a) = some b) (h2 : (flip bind f)^[m] (some a) = some b') :
    b = b' := by
  rcases le_total n m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, h1] at h2
    exact iterate_halted f hb d h2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, h2] at h1
    exact (iterate_halted f hb' d h1).symm

/-- A TM2 machine started on one input halts with at most one output. -/
theorem tm2_output_unique {tm : Turing.FinTM2} {l l' : List (tm.Γ tm.k₀)}
    {o o' : List (tm.Γ tm.k₁)} {t t' : ℕ} (h : Turing.TM2OutputsInTime tm l (some o) t)
    (h' : Turing.TM2OutputsInTime tm l' (some o') t') (hl : l = l') : o = o' := by
  subst hl
  have e1 : (flip bind tm.step)^[h.steps] (some (Turing.initList tm l)) =
      some (Turing.haltList tm o) := h.evals_in_steps
  have e2 : (flip bind tm.step)^[h'.steps] (some (Turing.initList tm l)) =
      some (Turing.haltList tm o') := h'.evals_in_steps
  have hb : ∀ s, tm.step (Turing.haltList tm s) = none := fun s => rfl
  have := iterate_halt_unique tm.step (hb o) (hb o') _ _ e1 e2
  have := congrArg (fun c : tm.Cfg => c.stk tm.k₁) this
  simpa [Turing.haltList] using this

/-! ## Reader C: the encoding is a universally quantified parameter (gaps proved) -/

def discC (n : ℕ) : Fin n → Fin n → ℚ := fun x y => if x = y then 0 else 1

theorem discC_symm (n : ℕ) (x y : Fin n) : discC n x y = discC n y x := by
  by_cases h : x = y
  · subst h; rfl
  · simp [discC, h, Ne.symm h]

theorem discC_zero (n : ℕ) (x y : Fin n) : discC n x y = 0 ↔ x = y := by
  by_cases h : x = y <;> simp [discC, h]

theorem discC_tri (n : ℕ) (x y z : Fin n) : discC n x z ≤ discC n x y + discC n y z := by
  unfold discC
  split_ifs <;> simp_all <;> norm_num

def C1 : ReaderC.KInst := ⟨1, fun _ _ => 0, ∅, {0}, 1⟩
def C2 : ReaderC.KInst := ⟨2, discC 2, ∅, Finset.univ, 1⟩

theorem C1_valid : ReaderC.KValid C1 :=
  ⟨⟨fun _ _ => rfl, fun x y => ⟨fun _ => @Subsingleton.elim (Fin 1) _ x y, fun _ => rfl⟩,
    fun _ _ _ => by simp [C1]⟩, le_rfl, by simp [C1]⟩

theorem C2_valid : ReaderC.KValid C2 :=
  ⟨⟨discC_symm 2, discC_zero 2, discC_tri 2⟩, le_rfl, by simp [C2]⟩

/-- For the constant input encoding, no machine satisfies reader C's `KAlg`, whatever the factor. -/
theorem not_KAlg_const (α : ℝ) : ¬ ReaderC.KAlg (fun _ => []) α := by
  rintro ⟨A, p, h⟩
  obtain ⟨S1, -, -, -, -, ⟨r1⟩⟩ := h C1 C1_valid
  obtain ⟨S2, -, -, -, -, ⟨r2⟩⟩ := h C2 C2_valid
  have := congrArg List.length (tm2_output_unique r1 r2 rfl)
  simp [ReaderC.encS, C1, C2] at this

/-- Gap: reader C's thm:main is false (at the constant encoding). -/
theorem gap_C_threshold_main : ¬ (type_of% @ReaderC.reading_threshold_main) :=
  fun h => not_KAlg_const _ (h (fun _ => []) 1 one_pos)

/-- Gap: reader C's corollary implies that NP is contained in P in reader C's own model, i.e. it can hold
only if its hypothesis `P ≠ NP` fails. -/
theorem gap_C_threshold_corollary :
    (type_of% @ReaderC.reading_threshold_corollary) →
      ∀ L : Set (List Bool), ReaderC.InNP L → ReaderC.InP L := by
  intro h
  by_contra hP
  exact not_KAlg_const _ ((h (fun _ => []) hP).2 (1 + 2 / Real.exp 1 + 1) (by linarith))

def G1 : ReaderC.RInst := ⟨1, fun _ _ => 0, ∅, {0}, 1⟩
def G2 : ReaderC.RInst := ⟨2, discC 2, ∅, Finset.univ, 1⟩

theorem G1_metric : ReaderC.RMetric G1 :=
  ⟨fun _ _ => rfl, fun x y => ⟨fun _ => @Subsingleton.elim (Fin 1) _ x y, fun _ => rfl⟩,
    fun _ _ _ => by simp [G1]⟩

theorem G2_metric : ReaderC.RMetric G2 := ⟨discC_symm 2, discC_zero 2, discC_tri 2⟩

/-- Gap: reader C's main:theorem reading is false (at the constant encoding `encR`). -/
theorem gap_C_global_application : ¬ (type_of% @ReaderC.reading_global_application) := by
  intro h
  obtain ⟨σ, -, h⟩ := h (fun _ => [])
  obtain ⟨A, p, q, hA⟩ := h 1 one_pos
  obtain ⟨S1, -, -, ⟨r1⟩⟩ := (hA G1 G1_metric le_rfl (by simp [G1])).1 (fun _ => false)
  obtain ⟨S2, -, -, ⟨r2⟩⟩ := (hA G2 G2_metric le_rfl (by simp [G2])).1 (fun _ => false)
  have := congrArg List.length (tm2_output_unique r1 r2 rfl)
  simp [ReaderC.encS', G1, G2] at this

/-- Normalized recovery instances on `n ≥ 2` points: client `0`, facility `1`, discrete metric. -/
def Rn (n : ℕ) (hn : 2 ≤ n) : ReaderC.RInst :=
  ⟨n, discC n, {⟨0, by omega⟩}, {⟨1, by omega⟩}, 1⟩

def f0 (n : ℕ) (hn : 2 ≤ n) : Fin (Rn n hn).n := ⟨0, show 0 < n by omega⟩
def f1 (n : ℕ) (hn : 2 ≤ n) : Fin (Rn n hn).n := ⟨1, show 1 < n by omega⟩

theorem Rn_norm (n : ℕ) (hn : 2 ≤ n) : ReaderC.NormRec 1 (Rn n hn) := by
  refine ⟨?_, discC_symm n, discC_zero n, discC_tri n, fun x y hxy => ⟨1, one_pos, ?_, by simp⟩⟩
  · show Disjoint ({⟨0, by omega⟩} : Finset (Fin n)) {⟨1, by omega⟩}
    rw [Finset.disjoint_singleton]
    intro h
    simp [Fin.ext_iff] at h
  · simp [Rn, discC]
    exact hxy

theorem Rn_RN (n : ℕ) (hn : 2 ≤ n) : ReaderC.RN (Rn n hn) = 2 := by
  simp [ReaderC.RN, Rn]

theorem Rn_Pc (n : ℕ) (hn : 2 ≤ n) :
    ReaderC.Pc (Rn n hn) (fun _ => f1 n hn) {f1 n hn} = 1 := by
  rw [ReaderC.Pc, Finset.sum_singleton]
  have hcl : ReaderC.Cl (Rn n hn) (fun _ => f1 n hn) (f1 n hn) = {f0 n hn} := by
    unfold ReaderC.Cl
    rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
    rfl
  rw [hcl, Finset.sum_singleton]
  simp [ReaderC.rd, Rn, discC, f0, f1, Fin.ext_iff]

theorem Rn_witness (n : ℕ) (hn : 2 ≤ n) (μ L0 : ℝ) (hμ : 0 ≤ μ) (hL0 : 0 ≤ L0) :
    ReaderC.RecWitness (Rn n hn) {f1 n hn} {f1 n hn} (fun _ => f1 n hn) {f1 n hn} id μ L0 := by
  refine ⟨fun _ hx => hx, rfl, ?_, subset_rfl, by rw [Rn_Pc]; norm_num, by simp,
    by simp, ?_, ?_⟩
  · intro p _
    refine ⟨by simp, fun i hi => ?_, fun i hi _ => ?_⟩
    · rw [Finset.mem_singleton] at hi; subst hi; exact le_rfl
    · rw [Finset.mem_singleton] at hi; subst hi; exact le_rfl
  · change ReaderC.Pc (Rn n hn) (fun _ => f1 n hn) {f1 n hn} ≤
      ReaderC.Pc (Rn n hn) (fun _ => f1 n hn) {f1 n hn} +
        μ * ReaderC.Pc (Rn n hn) (fun _ => f1 n hn) {f1 n hn}
    rw [Rn_Pc]; linarith
  · rw [Rn_RN]; simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hL0 (Real.log_nonneg (by norm_num))

/-- Gap: reader C's ref:recovery reading is false (at the constant encoding `encIn`), on instances where the
recovery hypothesis holds. -/
theorem gap_C_refined_recovery : ¬ (type_of% @ReaderC.reading_refined_recovery) := by
  intro h
  obtain ⟨A, p, q, hA⟩ := h (fun _ _ _ => []) 1 1 1 (1 / 12) one_pos one_pos (by norm_num)
    (le_min (by norm_num) (by norm_num))
  have h3 : 2 ≤ 3 := by decide
  have h1 := (hA (Rn 2 le_rfl) (Rn_norm 2 le_rfl) {f1 2 le_rfl} (Finset.singleton_nonempty _)
    (fun _ hx => hx)
    {f1 2 le_rfl} (fun _ => f1 2 le_rfl) {f1 2 le_rfl} id
    (Rn_witness 2 le_rfl _ _ (by norm_num) zero_le_one) (1 / 2) (by norm_num) (by norm_num)).1
    (fun _ => false)
  have h2 := (hA (Rn 3 h3) (Rn_norm 3 h3) {f1 3 h3} (Finset.singleton_nonempty _)
    (fun _ hx => hx) {f1 3 h3} (fun _ => f1 3 h3) {f1 3 h3} id
    (Rn_witness 3 h3 _ _ (by norm_num) zero_le_one) (1 / 2) (by norm_num)
    (by norm_num)).1 (fun _ => false)
  obtain ⟨S1, -, -, ⟨r1⟩⟩ := h1
  obtain ⟨S2, -, -, ⟨r2⟩⟩ := h2
  have hm : ReaderC.coinLen q (Rn 2 le_rfl) (1 / 2) = ReaderC.coinLen q (Rn 3 h3) (1 / 2) := by
    simp only [ReaderC.coinLen, Rn_RN]
  have := congrArg List.length (tm2_output_unique r1 r2 (by simp only [List.ofFn_const, hm]))
  simp [ReaderC.encS', Rn] at this

/-! ## The frozen statement MetricKMedian: its fallback branches are unreachable -/

open OAI.MetricKMedian in
theorem mem_feasibleSets (I : Instance) (S : Finset (Fin I.n)) :
    S ∈ feasibleSets I ↔ S ⊆ I.facilities ∧ S.Nonempty ∧ S.card ≤ I.k := by
  simp [feasibleSets, Finset.mem_filter, Finset.mem_powerset]

open OAI.MetricKMedian in
theorem frozen_feasibleSets_nonempty (I : Instance) : (feasibleSets I).Nonempty := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le I.k_pos I.k_le)
  exact ⟨{i}, (mem_feasibleSets I _).2
    ⟨Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i, by simpa using I.k_pos⟩⟩

open OAI.MetricKMedian in
theorem frozen_optimum_le (I : Instance) (S : Finset (Fin I.n)) (hS : S ∈ feasibleSets I) :
    optimum I ≤ cost I S := by
  unfold optimum
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hS)

open OAI.MetricKMedian in
theorem frozen_optimum_attained (I : Instance) : ∃ S ∈ feasibleSets I, cost I S = optimum I := by
  unfold optimum
  rw [dif_pos (frozen_feasibleSets_nonempty I)]
  obtain ⟨S, hS, he⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((feasibleSets I).image (cost I)) ((frozen_feasibleSets_nonempty I).image _))
  exact ⟨S, hS, he⟩

open OAI.MetricKMedian in
theorem nearest_eq (I : Instance) (j : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) :
    nearest I j S = ((S.inf' hS (I.distance j) : ℚ) : ℝ) := by
  unfold nearest
  rw [dif_pos hS]
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hS (I.distance j)
    rw [he]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  · apply Finset.le_min'
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact_mod_cast Finset.inf'_le _ hi

open OAI.MetricKMedian in
theorem cost_eq (I : Instance) (S : Finset (Fin I.n)) (hS : S.Nonempty) :
    cost I S = ((∑ j ∈ I.clients, S.inf' hS (I.distance j) : ℚ) : ℝ) := by
  rw [cost, Rat.cast_sum]
  exact Finset.sum_congr rfl (fun j _ => nearest_eq I j S hS)

open OAI.MetricKMedian in
theorem optimum_eq_of (I : Instance) (c : ℝ) (hlow : ∀ S ∈ feasibleSets I, c ≤ cost I S)
    (hwit : ∃ S ∈ feasibleSets I, cost I S = c) : optimum I = c := by
  obtain ⟨S0, hS0, hc⟩ := hwit
  apply le_antisymm
  · rw [← hc]; exact frozen_optimum_le I S0 hS0
  · obtain ⟨S, hS, he⟩ := frozen_optimum_attained I
    rw [← he]; exact hlow S hS

/-! ## Reader A, thm:main -/

/-- Reader A's admissible instance as a frozen instance (same points, distances, clients, facilities, k). -/
def toOAI_A (I : ReaderA.KMInst) (hI : I.Valid) : OAI.MetricKMedian.Instance where
  n := I.n
  distance := I.d
  clients := I.J
  facilities := I.F
  k := I.k
  distance_nonneg := hI.dist_nonneg
  distance_eq_zero := fun i j => ⟨hI.eq_of_dist_eq_zero i j, fun h => h ▸ hI.dist_self i⟩
  distance_symm := hI.dist_comm
  distance_triangle := fun i j h => hI.dist_triangle i j h
  k_pos := hI.k_pos
  k_le := hI.k_le

theorem cost_toOAI_A (I : ReaderA.KMInst) (hI : I.Valid) (S : Finset (Fin I.n)) (hS : S.Nonempty) :
    OAI.MetricKMedian.cost (toOAI_A I hI) S = ((I.cost S hS : ℚ) : ℝ) :=
  cost_eq (toOAI_A I hI) S hS

theorem optimum_toOAI_A (I : ReaderA.KMInst) (hI : I.Valid) :
    OAI.MetricKMedian.optimum (toOAI_A I hI) = ((I.OPT hI.k_pos hI.k_le : ℚ) : ℝ) := by
  apply optimum_eq_of
  · rintro (S : Finset (Fin I.n)) hS
    obtain ⟨hSF, hne, hk⟩ := (mem_feasibleSets (toOAI_A I hI) S).1 hS
    have memA : S ∈ I.feas := by
      unfold ReaderA.KMInst.feas
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr hSF, Finset.card_pos.mpr hne, hk⟩
    rw [cost_toOAI_A I hI S hne]
    have : I.OPT hI.k_pos hI.k_le ≤ I.cost S hne :=
      Finset.inf'_le (fun S : I.feas => I.cost S.1 (ReaderA.KMInst.nonempty_of_mem_feas S.2))
        (Finset.mem_attach I.feas ⟨S, memA⟩)
    exact_mod_cast this
  · obtain ⟨⟨S, hS⟩, -, he⟩ := Finset.exists_mem_eq_inf'
      (Finset.attach_nonempty_iff.mpr (I.feas_nonempty hI.k_pos hI.k_le))
      (fun S : I.feas => I.cost S.1 (ReaderA.KMInst.nonempty_of_mem_feas S.2))
    have hne := ReaderA.KMInst.nonempty_of_mem_feas hS
    simp only [ReaderA.KMInst.feas, Finset.mem_filter, Finset.mem_powerset] at hS
    refine ⟨S, (mem_feasibleSets (toOAI_A I hI) S).2 ⟨hS.1, hne, hS.2.2⟩, ?_⟩
    rw [cost_toOAI_A I hI S hne]
    exact congrArg (fun q : ℚ => (q : ℝ)) he.symm

/-- Encoding link for reader A (named bridge): a finite-alphabet polynomial-time machine on OpenAI's encoding
`encodeInstance` yields a machine of reader A's model computing the same output bits on reader A's encoding
`KMInst.enc` of every admissible instance. (Translation of self-delimited binary fields, polynomial time;
composition of TM2 computations.) -/
def BridgeA_main : Prop :=
  ∀ f : OAI.MetricKMedian.Instance → List Bool,
    (∃ P : Turing.TM2ComputableInPolyTime OAI.MetricKMedian.encodeInstance id f,
        ∀ k : P.tm.K, Finite (P.tm.Γ k)) →
      ∃ (M : ReaderA.Machine Bool Bool) (p : Polynomial ℕ), ∀ (I : ReaderA.KMInst) (hI : I.Valid),
        M.OutputsWithin I.enc (f (toOAI_A I hI)) (p.eval I.enc.length)

theorem closure_A_threshold_main (hB : BridgeA_main) : type_of% @ReaderA.reading_threshold_main := by
  intro ε hε
  obtain ⟨f, P, hfin, hc⟩ := OAI.MetricKMedian.main_finite_work ε hε
  obtain ⟨M, p, hM⟩ := hB f ⟨P, hfin⟩
  refine ⟨M, p, fun I hI => ?_⟩
  obtain ⟨S, hSF, hne, hk, hout, hcost⟩ := hc (toOAI_A I hI)
  refine ⟨S, hne, hSF, hk, ?_, ?_⟩
  · have := hM I hI
    rw [hout] at this
    exact this
  · rwa [cost_toOAI_A I hI S hne, optimum_toOAI_A] at hcost

/-! ## Reader B, the optimum and thm:main -/

theorem closure_B_OPT_isLeast : type_of% @ReaderB.KMInst.reading_OPT_isLeast := by
  intro I
  have hfin : I.costs.Finite :=
    (Set.finite_range (fun S : Finset (Fin I.n) =>
      if h : S.Nonempty then ((I.cost S h : ℚ) : ℝ) else 0)).subset
      (by rintro v ⟨S, hS, -, -, rfl⟩; exact ⟨S, by simp [hS]⟩)
  have hne : I.costs.Nonempty := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le I.k_pos I.k_le)
    exact ⟨_, {i}, Finset.singleton_nonempty i, Finset.singleton_subset_iff.mpr hi,
      by simpa using I.k_pos, rfl⟩
  exact ⟨hne.csInf_mem hfin, fun v hv => csInf_le hfin.bddBelow hv⟩

def toOAI_B (I : ReaderB.KMInst) : OAI.MetricKMedian.Instance where
  n := I.n
  distance := I.d
  clients := I.J
  facilities := I.F
  k := I.k
  distance_nonneg := fun x y => by
    by_cases h : x = y
    · subst h; rw [I.d_self]
    · exact (I.d_pos x y h).le
  distance_eq_zero := fun x y =>
    ⟨fun h => by_contra fun hne => (I.d_pos x y hne).ne' h, fun h => h ▸ I.d_self x⟩
  distance_symm := I.d_symm
  distance_triangle := fun x y z => I.d_tri x y z
  k_pos := I.k_pos
  k_le := I.k_le

theorem cost_toOAI_B (I : ReaderB.KMInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) :
    OAI.MetricKMedian.cost (toOAI_B I) S = ((I.cost S hS : ℚ) : ℝ) :=
  cost_eq (toOAI_B I) S hS

theorem optimum_toOAI_B (I : ReaderB.KMInst) : OAI.MetricKMedian.optimum (toOAI_B I) = I.OPT := by
  have hl := closure_B_OPT_isLeast I
  apply optimum_eq_of
  · intro S hS
    obtain ⟨hSF, hne, hk⟩ := (mem_feasibleSets _ S).1 hS
    rw [cost_toOAI_B I S hne]
    exact hl.2 ⟨S, hne, hSF, hk, rfl⟩
  · obtain ⟨S, hne, hSF, hk, he⟩ := hl.1
    exact ⟨S, (mem_feasibleSets (toOAI_B I) S).2 ⟨hSF, hne, hk⟩,
      by rw [cost_toOAI_B I S hne]; exact he⟩

theorem encSet_B {n : ℕ} (S : Finset (Fin n)) :
    ReaderB.encSet S = ReaderB.bitsSym (List.ofFn fun i => decide (i ∈ S)) := by
  unfold ReaderB.encSet ReaderB.bitsSym
  rw [List.ofFn_eq_map, List.map_map]
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [h]

/-- Encoding link for reader B (named bridge): reader B's input word `encKM` over the five-letter alphabet
translates in polynomial time to `encodeInstance`, and output bits to `b0/b1`. -/
def BridgeB_main : Prop :=
  ∀ f : OAI.MetricKMedian.Instance → List Bool,
    (∃ P : Turing.TM2ComputableInPolyTime OAI.MetricKMedian.encodeInstance id f,
        ∀ k : P.tm.K, Finite (P.tm.Γ k)) →
      ∃ (M : ReaderB.Machine) (p : Polynomial ℕ), ∀ I : ReaderB.KMInst,
        M.Outputs (ReaderB.encKM I) (ReaderB.bitsSym (f (toOAI_B I))) (p.eval (ReaderB.encKM I).length)

theorem closure_B_threshold_main (hB : BridgeB_main) : type_of% @ReaderB.reading_threshold_main := by
  intro ε hε
  obtain ⟨f, P, hfin, hc⟩ := OAI.MetricKMedian.main_finite_work ε hε
  obtain ⟨M, p, hM⟩ := hB f ⟨P, hfin⟩
  refine ⟨M, p, fun I => ?_⟩
  obtain ⟨S, hSF, hne, hk, hout, hcost⟩ := hc (toOAI_B I)
  refine ⟨S, hne, ?_, hSF, hk, ?_⟩
  · have := hM I
    rw [hout] at this
    rw [encSet_B (n := I.n) S]
    exact this
  · rwa [cost_toOAI_B I S hne, optimum_toOAI_B] at hcost

end KMedianClosure

#print axioms KMedianClosure.tm2_output_unique
#print axioms KMedianClosure.gap_C_threshold_main
#print axioms KMedianClosure.gap_C_threshold_corollary
#print axioms KMedianClosure.gap_C_global_application
#print axioms KMedianClosure.gap_C_refined_recovery
#print axioms KMedianClosure.frozen_feasibleSets_nonempty
#print axioms KMedianClosure.frozen_optimum_le
#print axioms KMedianClosure.frozen_optimum_attained
#print axioms KMedianClosure.nearest_eq
#print axioms KMedianClosure.closure_A_threshold_main
#print axioms KMedianClosure.closure_B_OPT_isLeast
#print axioms KMedianClosure.closure_B_threshold_main
