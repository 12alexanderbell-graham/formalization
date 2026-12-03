import Readings.selfsimilar
import ComparatorChallenges.SelfSimilar

/-!
# Closure, family `selfsimilar` (O148), part 1: challenge `SelfSimilar`

Frozen theorem used: `OAI.EntropyRateDimension.entropy_rate_dimension` (`entropy_rate_dimension`).
Bridges proved here: reader word maps = frozen `completeMap`/`wordAffine`; reader laws = `mapMass`;
reader entropies (`logb 2`, `negMulLog / log 2`, `shannonTerm`) = `walkEntropy`; reader `iInf` /
`IsGLB` forms = frozen `entropyRate` (`sInf (range …)`, bounded below by 0: `entropyRate_bdd`);
reader Lyapunov = frozen `lyapunov` (definitional); reader lower dimensions = frozen
`lowerHausdorffDimension` (`iInf_and`); `min 1 (ofReal x) = ofReal (min 1 x)`.
Without exact overlaps of equal length, `walkEntropy n = n H(p)/log 2` (`walkEntropy_of_inj`,
via `Real.negMulLog_mul` and `Fin.consEquiv`), so `entropyRate = H(p)/log 2` (`entropyRate_of_inj`).

Links (reader theorem → status):
* A `reading_main`, B `readingMain` → (a) from `entropy_rate_dimension`.
* C `thm_main` → (a) modulo `WalkEntropySubadditive` (C quantifies over `h` with the LIMIT form).
* A `reading_noOverlaps`, B `readingNoOverlaps`, C `cor_no_overlaps` (paper's general unequal-ratio
  `cor:no-overlaps`; no frozen statement states it, the scope doc names only the homogeneous case)
  → (a) from `entropy_rate_dimension` + `entropyRate_of_inj`.
* C `chi_pos` → (a) outright (`lyapunov_pos`).
* A `reading_hRW_limit`, B `readingHRW_limit`, C `rw_rate_exists`, C `rw_rate_lim_iff_inf` →
  (c) no frozen statement; proved modulo the named Prop `WalkEntropySubadditive`
  (`H(G_{m+n}) ≤ H(G_m) + H(G_n)`), via Mathlib's Fekete lemma `Subadditive.tendsto_lim`.
* A `reading_selfSimilar_existsUnique`, B `readingExistsUniqueMeasure`, C `self_similar_exists_unique`
  → (c) no frozen statement (Hutchinson existence: push-forward of the Bernoulli product measure
  under the coding map; uniqueness: contraction of the Markov operator in a Wasserstein metric;
  neither is in Mathlib). Nonvacuity of the frozen hypotheses for one system:
  `frozen_hypotheses_satisfiable` (Dirac mass, `x ↦ x/2`).
-/

open MeasureTheory Filter Topology

namespace ClosureSelfSimilar

open OAI.EntropyRateDimension

universe u

section Generic

variable {ι : Type u} [Fintype ι]

/-- The frozen `System` built from raw data. -/
def mkSys (r t p : ι → ℝ) (hr : ∀ i, 0 < |r i| ∧ |r i| < 1)
    (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) : System ι :=
  ⟨r, t, p, fun i => (hr i).1, fun i => (hr i).2, hp.1, hp.2⟩

lemma ofReal_min_one (x : ℝ) : ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := by
  rw [ENNReal.ofReal_mono.map_min, ENNReal.ofReal_one]

lemma sum_cons_equiv {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 1) → ι) → M) :
    ∑ w : Fin (n + 1) → ι, F w = ∑ a : ι, ∑ f : Fin n → ι, F (Fin.cons a f) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_prod_weight (p : ι → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ w : Fin n → ι, ∏ k, p (w k) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons_equiv]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one, hp]

/-- Entropy of the word distribution (natural log): `n H(p)`. -/
lemma sum_negMulLog_prod (p : ι → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ w : Fin n → ι, Real.negMulLog (∏ k, p (w k)) = n * ∑ i, Real.negMulLog (p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons_equiv]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.negMulLog_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ih, sum_prod_weight p hp]
    rw [hp]
    push_cast; ring

lemma walkEntropy_of_inj (S : System ι) (n : ℕ)
    (hinj : Function.Injective (S.completeMap (n := n))) :
    S.walkEntropy n = n * (∑ i, Real.negMulLog (S.weight i)) / Real.log 2 := by
  unfold System.walkEntropy System.mapSupport System.mapMass
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  congr 1
  rw [← sum_negMulLog_prod S.weight S.weight_sum n]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [Finset.sum_eq_single_of_mem w (by simp)
    (fun b hb hne => absurd (hinj (Finset.mem_filter.1 hb).2) hne)]
  rfl

lemma entropyRate_of_inj (S : System ι)
    (hinj : ∀ n, Function.Injective (S.completeMap (n := n))) :
    S.entropyRate = (∑ i, Real.negMulLog (S.weight i)) / Real.log 2 := by
  unfold System.entropyRate
  have : (fun n : ℕ => S.walkEntropy (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      fun _ => (∑ i, Real.negMulLog (S.weight i)) / Real.log 2 := by
    funext n
    rw [walkEntropy_of_inj S _ (hinj _)]
    have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, Set.range_const, csInf_singleton]

lemma lyapunov_pos [Nonempty ι] (S : System ι) : 0 < S.lyapunov := by
  unfold System.lyapunov
  rw [neg_pos]
  apply Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  apply mul_neg_of_pos_of_neg (S.weight_pos i)
  apply div_neg_of_neg_of_pos _ (Real.log_pos one_lt_two)
  exact Real.log_neg (S.ratio_pos i) (S.ratio_lt_one i)

/-- Nonvacuity of the frozen hypotheses: a Dirac mass is self-similar for `x ↦ x/2`. -/
theorem frozen_hypotheses_satisfiable :
    ∃ (S : System (Fin 1)) (μ : Measure ℝ), IsProbabilityMeasure μ ∧ S.SelfSimilar μ := by
  refine ⟨⟨fun _ => 1 / 2, fun _ => 0, fun _ => 1, fun _ => by norm_num, fun _ => by
    rw [abs_of_pos (by norm_num)]; norm_num, fun _ => one_pos, by simp⟩,
    Measure.dirac 0, inferInstance, ?_⟩
  unfold System.SelfSimilar System.affine
  rw [Fin.sum_univ_one, ENNReal.ofReal_one, one_smul, Measure.map_dirac]
  all_goals first | (simp; done) | fun_prop

lemma wordWeight_nonneg (S : System ι) {n : ℕ} (w : Fin n → ι) : 0 ≤ S.wordWeight w :=
  Finset.prod_nonneg fun j _ => (S.weight_pos _).le

lemma mapMass_nonneg (S : System ι) (n : ℕ) (g : ℝ × ℝ) : 0 ≤ S.mapMass n g := by
  unfold System.mapMass
  exact Finset.sum_nonneg fun w _ => wordWeight_nonneg S w

lemma mapMass_le_one (S : System ι) (n : ℕ) (g : ℝ × ℝ) : S.mapMass n g ≤ 1 := by
  unfold System.mapMass
  calc _ ≤ ∑ w : Fin n → ι, S.wordWeight w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun w _ _ => wordWeight_nonneg S w)
    _ = 1 := sum_prod_weight S.weight S.weight_sum n

lemma walkEntropy_nonneg (S : System ι) (n : ℕ) : 0 ≤ S.walkEntropy n := by
  unfold System.walkEntropy
  exact div_nonneg (Finset.sum_nonneg fun g _ =>
    Real.negMulLog_nonneg (mapMass_nonneg S n g) (mapMass_le_one S n g))
    (Real.log_nonneg one_le_two)

lemma entropyRate_bdd (S : System ι) :
    BddBelow (Set.range fun n : ℕ => S.walkEntropy (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (walkEntropy_nonneg S _) (Nat.cast_nonneg _)⟩

/-- **The missing fact (c)** behind every limit-form reading: subadditivity of the walk entropy
`H(G_{m+n}) ≤ H(G_m) + H(G_n)` (entropy of a function of an independent pair). No frozen
statement gives it; with it, Fekete's lemma (`Subadditive.tendsto_lim`) gives the limit form. -/
def WalkEntropySubadditive : Prop :=
  ∀ {ι : Type u} [Fintype ι] (S : System ι), Subadditive S.walkEntropy

lemma tendsto_of_subadd (S : System ι) (h : Subadditive S.walkEntropy) :
    Tendsto (fun n : ℕ => S.walkEntropy n / n) atTop (𝓝 S.entropyRate) := by
  have hb : BddBelow (Set.range fun n : ℕ => S.walkEntropy n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (walkEntropy_nonneg S _) (Nat.cast_nonneg _)⟩
  have : h.lim = S.entropyRate := by
    unfold Subadditive.lim System.entropyRate
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨k, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by omega, rfl⟩
  rw [← this]
  exact h.tendsto_lim hb

lemma tendsto_succ_of_subadd (S : System ι) (h : Subadditive S.walkEntropy) :
    Tendsto (fun n : ℕ => S.walkEntropy (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 S.entropyRate) :=
  (tendsto_add_atTop_iff_nat 1).2 (tendsto_of_subadd S h)

end Generic

/-! ## Reader A -/
section A

variable {ι : Type u} [Fintype ι]

lemma A_wordMapList (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p)
    (l : List ι) : ReaderA.wordMapList r t l = (mkSys r t p hr hp).wordAffine l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [ReaderA.wordMapList, System.wordAffine, ih]; rfl

lemma A_wordMap (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p)
    {n : ℕ} (w : Fin n → ι) : ReaderA.wordMap r t w = (mkSys r t p hr hp).completeMap w :=
  A_wordMapList r t p hr hp _

lemma A_lawG (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p)
    (n : ℕ) (g : ℝ × ℝ) : ReaderA.lawG r t p n g = (mkSys r t p hr hp).mapMass n g := by
  unfold ReaderA.lawG System.mapMass
  exact Finset.sum_congr (by ext; simp [A_wordMap r t p hr hp]) (fun _ _ => rfl)

lemma A_entropyG (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p)
    (n : ℕ) : ReaderA.entropyG r t p n = (mkSys r t p hr hp).walkEntropy n := by
  unfold ReaderA.entropyG System.walkEntropy System.mapSupport
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (by ext; simp [A_wordMap r t p hr hp]) (fun g _ => ?_)
  rw [A_lawG r t p hr hp, Real.negMulLog, Real.logb]
  ring

lemma A_hRW (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p) :
    ReaderA.hRW r t p = (mkSys r t p hr hp).entropyRate := by
  unfold ReaderA.hRW System.entropyRate iInf
  simp only [A_entropyG r t p hr hp]

lemma A_lyapunov (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p) :
    ReaderA.lyapunov r p = (mkSys r t p hr hp).lyapunov := rfl

theorem closure_A_hRW_limit (H : WalkEntropySubadditive.{u}) :
    type_of% @ReaderA.reading_hRW_limit.{u} := by
  intro ι _ _ r t p hr hp
  simp only [A_entropyG r t p hr hp, A_hRW r t p hr hp]
  exact tendsto_succ_of_subadd _ (H _)

theorem closure_A_main : type_of% @ReaderA.reading_main.{u} := by
  intro ι _ _ r t p hr hp μ hμ
  have := hμ.1
  have := entropy_rate_dimension (mkSys r t p hr hp) μ hμ.2
  rw [← ofReal_min_one, A_hRW r t p hr hp, A_lyapunov r t p hr hp]
  exact this

lemma A_inj (r t p : ι → ℝ) (hr : ReaderA.Contracting r) (hp : ReaderA.PosProbVec p)
    (hno : ¬ ReaderA.HasExactOverlap r t) (n : ℕ) :
    Function.Injective ((mkSys r t p hr hp).completeMap (n := n)) := by
  intro u v huv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim u v
  · by_contra hne
    exact hno ⟨n, hn, u, v, hne, by rw [A_wordMap r t p hr hp, A_wordMap r t p hr hp, huv]⟩

theorem closure_A_noOverlaps : type_of% @ReaderA.reading_noOverlaps.{u} := by
  intro ι _ _ r t p hr hno hp μ hμ
  rw [closure_A_main r t p hr hp μ hμ, A_hRW r t p hr hp,
    entropyRate_of_inj _ (A_inj r t p hr hp hno)]
  congr 3
  unfold ReaderA.entropyP
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mkSys, Real.negMulLog, Real.logb]
  ring

end A

/-! ## Reader B -/
section B

variable {ι : Type} [Fintype ι] [Nonempty ι]

def sysB (S : ReaderB.Sys ι) (P : ReaderB.ProbVec ι) : System ι :=
  ⟨S.r, S.t, P.p, S.r_ne, S.r_lt, P.pos, P.sum_one⟩

lemma B_wordMap (S : ReaderB.Sys ι) (P : ReaderB.ProbVec ι) {n : ℕ} (w : Fin n → ι) :
    S.wordMap w = (sysB S P).completeMap w := by
  unfold ReaderB.Sys.wordMap System.completeMap
  induction (List.ofFn w) with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, System.wordAffine, ih]; rfl

lemma B_lawG (S : ReaderB.Sys ι) (P : ReaderB.ProbVec ι) (n : ℕ) (g : ℝ × ℝ) :
    ReaderB.lawG S P n g = (sysB S P).mapMass n g := by
  unfold ReaderB.lawG System.mapMass
  exact Finset.sum_congr (by ext; simp [B_wordMap S P]) (fun _ _ => rfl)

lemma B_entropyG (S : ReaderB.Sys ι) (P : ReaderB.ProbVec ι) (n : ℕ) :
    ReaderB.entropyG S P n = (sysB S P).walkEntropy n := by
  unfold ReaderB.entropyG System.walkEntropy System.mapSupport
  rw [Finset.sum_div]
  refine Finset.sum_congr (by ext; simp [B_wordMap S P]) (fun g _ => ?_)
  rw [B_lawG S P]

lemma B_hRW (S : ReaderB.Sys ι) (P : ReaderB.ProbVec ι) :
    ReaderB.hRW S P = (sysB S P).entropyRate := by
  unfold ReaderB.hRW System.entropyRate iInf
  simp only [B_entropyG S P]

lemma B_lowerDimH (ν : Measure ℝ) : ReaderB.lowerDimH ν = lowerHausdorffDimension ν := by
  unfold ReaderB.lowerDimH lowerHausdorffDimension
  simp only [iInf_and]

theorem closure_B_hRW_limit (H : WalkEntropySubadditive.{0}) :
    type_of% @ReaderB.readingHRW_limit := by
  intro ι _ _ S P
  simp only [B_entropyG S P, B_hRW S P]
  exact tendsto_succ_of_subadd _ (H _)

theorem closure_B_main : type_of% @ReaderB.readingMain := by
  intro ι _ _ S P μ hμ
  have := hμ.1
  rw [B_lowerDimH, B_hRW]
  exact entropy_rate_dimension (sysB S P) μ hμ.2

lemma B_inj (S : ReaderB.Sys ι) (P : ReaderB.ProbVec ι) (hno : S.NoExactOverlaps) (n : ℕ) :
    Function.Injective ((sysB S P).completeMap (n := n)) := by
  intro u v huv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim u v
  · by_contra hne
    exact hno ⟨n, u, v, hn, hne, by rw [B_wordMap S P, B_wordMap S P, huv]⟩

theorem closure_B_noOverlaps : type_of% @ReaderB.readingNoOverlaps := by
  intro ι _ _ S hS P μ hμ
  rw [closure_B_main S P μ hμ, B_hRW, entropyRate_of_inj _ (B_inj S P hS)]
  unfold ReaderB.Hp
  rw [Finset.sum_div]
  rfl

end B

/-! ## Reader C -/
section C

variable {ι : Type} [Fintype ι]

lemma C_affWord (r t p : ι → ℝ) (hr : ReaderC.SelfSimilar.IsContr r)
    (hp : ReaderC.SelfSimilar.IsProbVec p) (l : List ι) :
    ReaderC.SelfSimilar.affWord r t l = (mkSys r t p hr hp).wordAffine l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [ReaderC.SelfSimilar.affWord, System.wordAffine, ih]; rfl

lemma C_wordMap (r t p : ι → ℝ) (hr : ReaderC.SelfSimilar.IsContr r)
    (hp : ReaderC.SelfSimilar.IsProbVec p) {n : ℕ} (w : Fin n → ι) :
    ReaderC.SelfSimilar.wordMap r t w = (mkSys r t p hr hp).completeMap w :=
  C_affWord r t p hr hp _

lemma C_HG (r t p : ι → ℝ) (hr : ReaderC.SelfSimilar.IsContr r)
    (hp : ReaderC.SelfSimilar.IsProbVec p) (n : ℕ) :
    ReaderC.SelfSimilar.HG r t p n = (mkSys r t p hr hp).walkEntropy n := by
  unfold ReaderC.SelfSimilar.HG ReaderC.SelfSimilar.entropy2 System.walkEntropy
    System.mapSupport
  rw [Finset.sum_div]
  refine Finset.sum_congr (by ext; simp [C_wordMap r t p hr hp]) (fun g _ => ?_)
  have hl : ReaderC.SelfSimilar.lawG r t p n g = (mkSys r t p hr hp).mapMass n g := by
    unfold ReaderC.SelfSimilar.lawG System.mapMass
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ => by
      simp only [C_wordMap r t p hr hp]; split_ifs <;> rfl
  rw [hl, ReaderC.SelfSimilar.shannonTerm]
  split_ifs with h0
  · rw [h0]; simp
  · rw [Real.negMulLog, Real.logb]; ring

lemma C_Hp (p : ι → ℝ) : ReaderC.SelfSimilar.Hp p = (∑ i, Real.negMulLog (p i)) / Real.log 2 := by
  unfold ReaderC.SelfSimilar.Hp ReaderC.SelfSimilar.entropy2
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ReaderC.SelfSimilar.shannonTerm
  split_ifs with h0
  · rw [h0]; simp
  · rw [Real.negMulLog, Real.logb]; ring

lemma C_dimHMeas (ν : Measure ℝ) : ReaderC.SelfSimilar.dimHMeas ν = lowerHausdorffDimension ν := by
  unfold ReaderC.SelfSimilar.dimHMeas lowerHausdorffDimension
  simp only [iInf_and]

/-- `chi_pos` holds outright (no frozen statement needed). -/
theorem closure_C_chi_pos : type_of% @ReaderC.SelfSimilar.chi_pos := by
  intro ι _ r p hr hp
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  exact lyapunov_pos (mkSys r 0 p hr hp)

lemma C_lim_iff (r t p : ι → ℝ) (hr : ReaderC.SelfSimilar.IsContr r)
    (hp : ReaderC.SelfSimilar.IsProbVec p) (h : ℝ) :
    ReaderC.SelfSimilar.IsRWRateLim r t p h ↔
      Tendsto (fun n : ℕ => (mkSys r t p hr hp).walkEntropy n / n) atTop (𝓝 h) := by
  unfold ReaderC.SelfSimilar.IsRWRateLim
  simp only [C_HG r t p hr hp]

lemma C_inf_iff (r t p : ι → ℝ) (hr : ReaderC.SelfSimilar.IsContr r)
    (hp : ReaderC.SelfSimilar.IsProbVec p) (h : ℝ) :
    ReaderC.SelfSimilar.IsRWRateInf r t p h ↔ h = (mkSys r t p hr hp).entropyRate := by
  unfold ReaderC.SelfSimilar.IsRWRateInf
  have hf : (fun n : ℕ => ReaderC.SelfSimilar.HG r t p (n + 1) / ((n : ℝ) + 1)) =
      fun n : ℕ => (mkSys r t p hr hp).walkEntropy (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    funext n; rw [C_HG r t p hr hp]; push_cast; rfl
  rw [hf]
  have hglb := isGLB_csInf (Set.range_nonempty _) (entropyRate_bdd (mkSys r t p hr hp))
  exact ⟨fun h1 => h1.unique hglb, fun h1 => h1 ▸ hglb⟩

/-- Under subadditivity, `IsRWRateLim h ↔ h = entropyRate`. -/
lemma C_lim_iff_eq (H : WalkEntropySubadditive.{0}) (r t p : ι → ℝ)
    (hr : ReaderC.SelfSimilar.IsContr r) (hp : ReaderC.SelfSimilar.IsProbVec p) (h : ℝ) :
    ReaderC.SelfSimilar.IsRWRateLim r t p h ↔ h = (mkSys r t p hr hp).entropyRate := by
  rw [C_lim_iff r t p hr hp]
  have hT := tendsto_of_subadd _ (H (mkSys r t p hr hp))
  exact ⟨fun h1 => tendsto_nhds_unique h1 hT, fun h1 => h1 ▸ hT⟩

theorem closure_C_rw_rate_exists (H : WalkEntropySubadditive.{0}) :
    type_of% @ReaderC.SelfSimilar.rw_rate_exists := by
  intro ι _ r t p hr hp
  exact ⟨_, (C_lim_iff_eq H r t p hr hp _).2 rfl, (C_inf_iff r t p hr hp _).2 rfl⟩

theorem closure_C_rw_rate_lim_iff_inf (H : WalkEntropySubadditive.{0}) :
    type_of% @ReaderC.SelfSimilar.rw_rate_lim_iff_inf := by
  intro ι _ r t p hr hp h
  rw [C_lim_iff_eq H r t p hr hp, C_inf_iff r t p hr hp]

theorem closure_C_thm_main (H : WalkEntropySubadditive.{0}) :
    type_of% @ReaderC.SelfSimilar.thm_main := by
  intro ι _ _ r t p hr hp μ hμ h hh
  have := hμ.1
  rw [(C_lim_iff_eq H r t p hr hp h).1 hh, C_dimHMeas]
  exact entropy_rate_dimension (mkSys r t p hr hp) μ hμ.2

lemma C_inj (r t p : ι → ℝ) (hr : ReaderC.SelfSimilar.IsContr r)
    (hp : ReaderC.SelfSimilar.IsProbVec p) (hno : ReaderC.SelfSimilar.NoExactOverlaps r t)
    (n : ℕ) : Function.Injective ((mkSys r t p hr hp).completeMap (n := n)) := by
  intro u v huv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim u v
  · by_contra hne
    exact hno ⟨n, hn, u, v, hne, by rw [C_wordMap r t p hr hp, C_wordMap r t p hr hp, huv]⟩

theorem closure_C_no_overlaps : type_of% @ReaderC.SelfSimilar.cor_no_overlaps := by
  intro ι _ _ r t p hr hp hno μ hμ
  have := hμ.1
  rw [C_dimHMeas, entropy_rate_dimension (mkSys r t p hr hp) μ hμ.2,
    entropyRate_of_inj _ (C_inj r t p hr hp hno), C_Hp]
  rfl

end C

end ClosureSelfSimilar

#print axioms ClosureSelfSimilar.frozen_hypotheses_satisfiable
#print axioms ClosureSelfSimilar.closure_A_main
#print axioms ClosureSelfSimilar.closure_A_noOverlaps
#print axioms ClosureSelfSimilar.closure_A_hRW_limit
#print axioms ClosureSelfSimilar.closure_B_main
#print axioms ClosureSelfSimilar.closure_B_noOverlaps
#print axioms ClosureSelfSimilar.closure_B_hRW_limit
#print axioms ClosureSelfSimilar.closure_C_thm_main
#print axioms ClosureSelfSimilar.closure_C_no_overlaps
#print axioms ClosureSelfSimilar.closure_C_chi_pos
#print axioms ClosureSelfSimilar.closure_C_rw_rate_exists
#print axioms ClosureSelfSimilar.closure_C_rw_rate_lim_iff_inf
