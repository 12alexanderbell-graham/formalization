import Readings.selfsimilar
import ComparatorChallenges.SelfSimilarCorollaries

/-!
# Closure, family `selfsimilar` (O148), part 2: challenge `SelfSimilarCorollaries`

Separate module because `SelfSimilar` and `SelfSimilarCorollaries` both declare
`OAI.EntropyRateDimension.System` etc. Frozen theorems used:
`OAI.EntropyRateDimension.Extensions.homogeneous_dimension_direct`, `OAI.CorSetReference.cor_set`.

Bridges proved here:
* `injective_of_sameLength` + `sameLength_of_fin`: the paper's `lem:overlap-lengths`. The readers'
  no-overlap hypothesis (distinct words of the SAME positive length) implies the frozen
  `NoExactOverlaps` (`Function.Injective wordAffine` on all lists, empty list included) and the
  frozen `cor_set` hypothesis (all nonempty lists, any lengths). The converse is trivial, so the
  frozen and the paper's no-overlap notions agree.
* `limits_eq_attractor`: the readers' "set of coding limits" (A, C) = frozen `attractor`
  (`range codingPoint`); the coding series is summable (geometric bound), so `tsum` is no junk.
* `invariant_eq_attractor`: every nonempty compact `K = ⋃ φ_i(K)` equals `range codingPoint`
  (reader B's attractor), proved outright (backward coding by `choose`, forward by closedness).
* `simDim_existsUnique`: `∃! s ≥ 0, Σ |r_i|^s = 1`, proved outright (strict antitonicity, IVT).

Links (reader theorem → status):
* A `reading_homogeneous`, B `readingHomogeneous`, C `cor_homogeneous` → (a) from
  `homogeneous_dimension_direct` (+ overlap-lengths bridge, base-2/natural log ratio identity).
* A `reading_set`, C `cor_set` → (a) from `cor_set` + `limits_eq_attractor`.
* B `readingSet` → (a) from `cor_set` + `invariant_eq_attractor`.
* A `reading_similarityDim_existsUnique`, B `readingExistsUniqueSimDim`, C `simDim_exists_unique`
  → (a) outright (also the `∃!` conjunct of `cor_set`, but that needs no-overlaps).
* B `readingExistsUniqueAttractor` → uniqueness (a) outright (`closure_B_attractor_unique`);
  existence (c), proved modulo the named Prop `AttractorExists` (compactness and invariance of
  `range codingPoint` without the no-overlap hypothesis: continuity of the coding map on the
  compact product space and the shift identity of the coding series; no frozen statement).
-/

open MeasureTheory Filter Topology

namespace ClosureSelfSimilar2

open OAI.EntropyRateDimension OAI.CorSetReference

universe u

section Generic

variable {ι : Type u} [Fintype ι]

/-- The frozen `System` (of the corollaries module) built from raw data. -/
def mkSys (r t p : ι → ℝ) (hr : ∀ i, 0 < |r i| ∧ |r i| < 1)
    (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) : System ι :=
  ⟨r, t, p, fun i => (hr i).1, fun i => (hr i).2, hp.1, hp.2⟩

lemma ofReal_min_one (x : ℝ) : ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := by
  rw [ENNReal.ofReal_mono.map_min, ENNReal.ofReal_one]

/-- The frozen `wordAffine` is the frozen `word` of `cor_set`. -/
lemma wordAffine_eq_word (S : System ι) (l : List ι) : S.wordAffine l = word S.ratio S.offset l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [System.wordAffine, word, List.foldr_cons, ih] at *

/-- Composition of `(slope, translation)` pairs. -/
def comp (f g : ℝ × ℝ) : ℝ × ℝ := (f.1 * g.1, f.1 * g.2 + f.2)

variable (r t : ι → ℝ)

lemma word_nil : word r t [] = (1, 0) := rfl

lemma word_cons (i : ι) (l : List ι) :
    word r t (i :: l) = (r i * (word r t l).1, r i * (word r t l).2 + t i) := rfl

lemma word_append (u v : List ι) : word r t (u ++ v) = comp (word r t u) (word r t v) := by
  induction u with
  | nil => simp only [List.nil_append, word_nil, comp]; ext <;> simp
  | cons i u ih => simp only [List.cons_append, word_cons, ih, comp]; ext <;> simp <;> ring

lemma word_slope_bounds (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (l : List ι) :
    0 < |(word r t l).1| ∧ |(word r t l).1| ≤ 1 ∧ (l ≠ [] → |(word r t l).1| < 1) := by
  induction l with
  | nil => simp [word_nil]
  | cons i l ih =>
    rw [word_cons, abs_mul]
    refine ⟨mul_pos (hr i).1 ih.1, ?_, fun _ => ?_⟩
    · exact (mul_le_mul (hr i).2.le ih.2.1 ih.1.le zero_le_one).trans (by rw [one_mul])
    · calc |r i| * |(word r t l).1| ≤ |r i| * 1 := mul_le_mul_of_nonneg_left ih.2.1 (abs_nonneg _)
        _ < 1 := by rw [mul_one]; exact (hr i).2

/-- **Lemma `lem:overlap-lengths`**: same-length injectivity of `word` implies injectivity on all
lists. -/
lemma injective_of_sameLength (hr : ∀ i, 0 < |r i| ∧ |r i| < 1)
    (hsame : ∀ u v : List ι, u.length = v.length → word r t u = word r t v → u = v) :
    Function.Injective (word r t) := by
  have key : ∀ u v : List ι, u.length < v.length → word r t u = word r t v → False := by
    intro u v hlt h
    have hcomm : u ++ v = v ++ u := hsame _ _ (by simp [Nat.add_comm])
      (by rw [word_append, word_append, h])
    have htake : v.take u.length = u := by
      have := congrArg (List.take u.length) hcomm
      rw [List.take_append_of_le_length hlt.le, List.take_left' rfl] at this
      exact this.symm
    set v' := v.drop u.length
    have hv : v = u ++ v' := by rw [← htake, List.take_append_drop]
    have hv' : v' ≠ [] := by
      intro h0; rw [h0, List.append_nil] at hv; rw [← hv] at hlt; exact lt_irrefl _ hlt
    rw [hv, word_append] at h
    have h1 := congrArg Prod.fst h
    simp only [comp] at h1
    have hne : (word r t u).1 ≠ 0 := abs_pos.1 (word_slope_bounds r t hr u).1
    have hc : (word r t v').1 = 1 := by
      have := mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
      exact this
    have := (word_slope_bounds r t hr v').2.2 hv'
    rw [hc, abs_one] at this
    exact lt_irrefl _ this
  intro u v h
  rcases lt_trichotomy u.length v.length with hl | hl | hl
  · exact (key u v hl h).elim
  · exact hsame u v hl h
  · exact (key v u hl h.symm).elim

/-- From the readers' "no two distinct words of the same positive length have the same map"
(stated on `Fin n → ι`) to same-length injectivity on lists. -/
lemma sameLength_of_fin
    (hfin : ∀ n : ℕ, 0 < n → ∀ u v : Fin n → ι, word r t (List.ofFn u) = word r t (List.ofFn v) →
      u = v) :
    ∀ u v : List ι, u.length = v.length → word r t u = word r t v → u = v := by
  intro u v hl h
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero (hl.symm.trans h0)]
  have hv : List.ofFn (fun k : Fin u.length => v.get (Fin.cast hl k)) = v :=
    List.ext_get (by simp [hl]) (fun i h1 h2 => by simp)
  have := hfin u.length hpos u.get (fun k => v.get (Fin.cast hl k))
    (by rw [List.ofFn_get, hv]; exact h)
  rw [← List.ofFn_get u, ← hv, this]

/-! ### Coding points: partial sums of the coding series -/

lemma word_ofFn (n : ℕ) : ∀ ω : ℕ → ι, word r t (List.ofFn fun k : Fin n => ω k) =
    (∏ j ∈ Finset.range n, r (ω j),
      ∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, r (ω j)) * t (ω k)) := by
  induction n with
  | zero => intro ω; simp [word_nil]
  | succ n ih =>
    intro ω
    rw [List.ofFn_succ]
    have := ih (fun m => ω (m + 1))
    simp only [Fin.val_zero, Fin.val_succ] at this ⊢
    rw [word_cons, this, Finset.prod_range_succ', Finset.sum_range_succ']
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, one_mul, Finset.mul_sum]
    ext
    · simp only; ring
    · simp only
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring

lemma exists_ratio_bound [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, |r i| ≤ ρ := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |r i|) Finset.univ_nonempty
  exact ⟨|r i0|, abs_nonneg _, (hr i0).2, fun i => hi0 i (Finset.mem_univ _)⟩

lemma abs_prod_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ i, |r i| ≤ ρ) (ω : ℕ → ι) (n : ℕ) :
    |∏ j ∈ Finset.range n, r (ω j)| ≤ ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, abs_mul, pow_succ]
    exact mul_le_mul ih (hρ _) (abs_nonneg _) (pow_nonneg hρ0 _)

lemma coding_hasSum [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (ω : ℕ → ι) :
    HasSum (fun n => (∏ j ∈ Finset.range n, r (ω j)) * t (ω n)) (codingPoint r t ω) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_ratio_bound r hr
  have hs : Summable fun n => (∏ j ∈ Finset.range n, r (ω j)) * t (ω n) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (f := fun n => (∑ i, |t i|) * ρ ^ n)
    · intro n
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul (Finset.single_le_sum (f := fun i => |t i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ _)) (abs_prod_le r ρ hρ0 hρ ω n) (abs_nonneg _)
        (Finset.sum_nonneg fun i _ => abs_nonneg _)
    · exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  exact hs.hasSum

lemma tendsto_partial_coding [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ => (word r t (List.ofFn fun k : Fin n => ω k)).2) atTop
      (𝓝 (codingPoint r t ω)) := by
  simp only [word_ofFn]
  exact (coding_hasSum r t hr ω).tendsto_sum_nat

/-- The set of all coding limits is the frozen `attractor` (`range codingPoint`). -/
lemma limits_eq_attractor [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) :
    {x | ∃ ω : ℕ → ι, Tendsto (fun n : ℕ => (word r t (List.ofFn fun k : Fin n => ω k)).2)
      atTop (𝓝 x)} = attractor r t := by
  ext x
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω, tendsto_nhds_unique (tendsto_partial_coding r t hr ω) hω⟩
  · rintro ⟨ω, rfl⟩
    exact ⟨ω, tendsto_partial_coding r t hr ω⟩

/-! ### Similarity dimension -/

lemma simDim_existsUnique [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) :
    ∃! s : ℝ, 0 ≤ s ∧ ∑ i, |r i| ^ s = 1 := by
  set f : ℝ → ℝ := fun s => ∑ i, |r i| ^ s
  have hanti : StrictAnti f := fun a b hab =>
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      Real.rpow_lt_rpow_of_exponent_gt (hr i).1 (hr i).2 hab
  have hcont : Continuous f :=
    continuous_finset_sum _ fun i _ => continuous_const.rpow continuous_id
      fun _ => Or.inl (hr i).1.ne'
  have hlim : Tendsto f atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ =>
      tendsto_rpow_atTop_of_base_lt_one |r i| (by linarith [(hr i).1]) (hr i).2
    simpa using this
  obtain ⟨S, hS, hS0⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop 0)).exists
  have hf0 : 1 ≤ f 0 := by
    simp only [f, Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hS0 hcont.continuousOn ⟨hS.le, hf0⟩
  exact ⟨s, ⟨hs.1, hfs⟩, fun s' hs' => hanti.injective (hs'.2.trans hfs.symm)⟩

/-! ### Uniqueness of the attractor: every nonempty compact invariant set is `range codingPoint` -/

lemma invariant_eq_attractor [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (K : Set ℝ)
    (hK : IsCompact K) (hKne : K.Nonempty) (hinv : K = ⋃ i, (fun x => r i * x + t i) '' K) :
    K = attractor r t := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_ratio_bound r hr
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1 hK.isBounded)
  have hρn : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  -- products times bounded points of `K` tend to `0`
  have hsmall : ∀ (ω : ℕ → ι) (y : ℕ → ℝ), (∀ n, y n ∈ K) →
      Tendsto (fun n => (∏ j ∈ Finset.range n, r (ω j)) * y n) atTop (𝓝 0) := by
    intro ω y hy
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hρn.mul_const C)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_prod_le r ρ hρ0 hρ ω n) (hC _ (hy n)) (abs_nonneg _)
      (pow_nonneg hρ0 _)
  apply Set.Subset.antisymm
  · -- backward coding: choose a preimage at each step
    intro x hx
    have hpre : ∀ y : K, ∃ i : ι, ∃ z : ℝ, z ∈ K ∧ r i * z + t i = y := by
      intro y
      have := hinv.subset y.2
      obtain ⟨_, ⟨i, rfl⟩, z, hz, hzy⟩ := this
      exact ⟨i, z, hz, hzy⟩
    choose ii zz hzK hzeq using hpre
    let y : ℕ → K := fun n => Nat.rec (motive := fun _ => K) ⟨x, hx⟩
      (fun _ yk => ⟨zz yk, hzK yk⟩) n
    let ω : ℕ → ι := fun n => ii (y n)
    have hy : ∀ n, ((y (n + 1) : K) : ℝ) = zz (y n) := fun n => rfl
    have hrep : ∀ n, x = (∏ j ∈ Finset.range n, r (ω j)) * (y n : ℝ) +
        ∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, r (ω j)) * t (ω k) := by
      intro n
      induction n with
      | zero => simp [y]
      | succ n ih =>
        rw [ih, Finset.prod_range_succ, Finset.sum_range_succ, hy, ← hzeq (y n)]
        ring
    refine ⟨ω, tendsto_nhds_unique (coding_hasSum r t hr ω).tendsto_sum_nat ?_⟩
    have h1 := (tendsto_const_nhds (x := x)).sub (hsmall ω (fun n => (y n : ℝ)) (fun n => (y n).2))
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    rw [hrep n]; ring
  · -- forward: images of a point of `K` under `φ_{ω|n}` stay in `K` and converge
    rintro _ ⟨ω, rfl⟩
    obtain ⟨y0, hy0⟩ := hKne
    have hstay : ∀ n, (∏ j ∈ Finset.range n, r (ω j)) * y0 +
        ∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, r (ω j)) * t (ω k) ∈ K := by
      intro n
      have := word_ofFn r t n ω
      have hl : ∀ l : List ι, (word r t l).1 * y0 + (word r t l).2 ∈ K := by
        intro l
        induction l with
        | nil => simpa [word_nil] using hy0
        | cons i l ih =>
          refine hinv.symm.subset (Set.mem_iUnion.2 ⟨i, _, ih, ?_⟩)
          simp only [word_cons]; ring
      have := hl (List.ofFn fun k : Fin n => ω k)
      rwa [word_ofFn] at this
    have hT := (hsmall ω (fun _ => y0) (fun _ => hy0)).add
      (coding_hasSum r t hr ω).tendsto_sum_nat
    rw [zero_add] at hT
    exact hK.isClosed.mem_of_tendsto hT (Eventually.of_forall hstay)

end Generic

/-- The frozen list-injectivity and the paper's same-length notion of "no exact overlaps" agree. -/
theorem noOverlaps_iff_sameLength {ι : Type u} [Fintype ι] (r t : ι → ℝ)
    (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) :
    Function.Injective (word r t) ↔
      ∀ u v : List ι, u.length = v.length → word r t u = word r t v → u = v :=
  ⟨fun h u v _ huv => h huv, injective_of_sameLength r t hr⟩

/-! ## Readers' word maps are the frozen `word` -/

lemma A_wordMapList {ι : Type u} [Fintype ι] (r t : ι → ℝ) (l : List ι) :
    ReaderA.wordMapList r t l = word r t l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [ReaderA.wordMapList, word_cons, ih]; rfl

lemma B_wordMap {ι : Type} [Fintype ι] [Nonempty ι] (S : ReaderB.Sys ι) {n : ℕ}
    (w : Fin n → ι) : S.wordMap w = word S.r S.t (List.ofFn w) := rfl

lemma C_affWord {ι : Type} [Fintype ι] (r t : ι → ℝ) (l : List ι) :
    ReaderC.SelfSimilar.affWord r t l = word r t l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [ReaderC.SelfSimilar.affWord, word_cons, ih]

/-! ## Similarity dimension (no frozen statement needed: proved outright) -/

theorem closure_A_similarityDim_existsUnique :
    type_of% @ReaderA.reading_similarityDim_existsUnique.{u} := by
  intro ι _ _ r hr
  exact simDim_existsUnique r hr

theorem closure_B_existsUniqueSimDim : type_of% @ReaderB.readingExistsUniqueSimDim := by
  intro ι _ _ S
  exact simDim_existsUnique S.r fun i => ⟨S.r_ne i, S.r_lt i⟩

theorem closure_C_simDim_exists_unique : type_of% @ReaderC.SelfSimilar.simDim_exists_unique := by
  intro ι _ _ r hr
  exact simDim_existsUnique r hr

/-! ## cor:set -/

theorem closure_A_set : type_of% @ReaderA.reading_set.{u} := by
  intro ι _ _ r t hr hno s hs
  have hinj : Function.Injective (word r t) := by
    refine injective_of_sameLength r t hr (sameLength_of_fin r t fun n hn u v h => ?_)
    by_contra hne
    exact hno ⟨n, hn, u, v, hne, by
      simp only [ReaderA.wordMap, A_wordMapList]; exact h⟩
  have hset : ReaderA.attractor r t = attractor r t := by
    rw [← limits_eq_attractor r t hr]
    simp only [ReaderA.attractor, ReaderA.wordMap, A_wordMapList]
  rw [hset, ← ofReal_min_one]
  exact (cor_set r t (fun i => (hr i).1) (fun i => (hr i).2)
    (fun u v _ _ h => hinj h)).2.2.2 s hs.1 hs.2

theorem closure_C_cor_set : type_of% @ReaderC.SelfSimilar.cor_set := by
  intro ι _ _ r t hr hno s hs
  have hinj : Function.Injective (word r t) := by
    refine injective_of_sameLength r t hr (sameLength_of_fin r t fun n hn u v h => ?_)
    by_contra hne
    exact hno ⟨n, hn, u, v, hne, by
      simp only [ReaderC.SelfSimilar.wordMap, C_affWord]; exact h⟩
  have hset : ReaderC.SelfSimilar.attractor r t = attractor r t := by
    rw [← limits_eq_attractor r t hr]
    simp only [ReaderC.SelfSimilar.attractor, ReaderC.SelfSimilar.wordMap, C_affWord]
  rw [hset]
  exact (cor_set r t (fun i => (hr i).1) (fun i => (hr i).2)
    (fun u v _ _ h => hinj h)).2.2.2 s hs.1 hs.2

theorem closure_B_set : type_of% @ReaderB.readingSet := by
  intro ι _ _ S hS K hK s hs
  have hr : ∀ i, 0 < |S.r i| ∧ |S.r i| < 1 := fun i => ⟨S.r_ne i, S.r_lt i⟩
  have hinj : Function.Injective (word S.r S.t) := by
    refine injective_of_sameLength _ _ hr (sameLength_of_fin _ _ fun n hn u v h => ?_)
    by_contra hne
    exact hS ⟨n, u, v, hn, hne, h⟩
  rw [invariant_eq_attractor S.r S.t hr K hK.1 hK.2.1 hK.2.2]
  exact (cor_set S.r S.t (fun i => (hr i).1) (fun i => (hr i).2)
    (fun u v _ _ h => hinj h)).2.2.2 s hs.1 hs.2

/-- Uniqueness half of `readingExistsUniqueAttractor` (outright). -/
theorem closure_B_attractor_unique {ι : Type} [Fintype ι] [Nonempty ι] (S : ReaderB.Sys ι)
    (K K' : Set ℝ) (hK : ReaderB.IsAttractor S K) (hK' : ReaderB.IsAttractor S K') : K = K' := by
  have hr : ∀ i, 0 < |S.r i| ∧ |S.r i| < 1 := fun i => ⟨S.r_ne i, S.r_lt i⟩
  rw [invariant_eq_attractor S.r S.t hr K hK.1 hK.2.1 hK.2.2,
    invariant_eq_attractor S.r S.t hr K' hK'.1 hK'.2.1 hK'.2.2]

/-- **Missing fact (c)** for the existence half of `readingExistsUniqueAttractor`: a nonempty
compact invariant set exists for every system, with or without exact overlaps. The natural
witness is `attractor r t = range codingPoint`; the frozen `cor_set` gives its compactness and
nonemptiness only under the no-overlap hypothesis, and gives no invariance. -/
def AttractorExists : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (S : ReaderB.Sys ι), ∃ K, ReaderB.IsAttractor S K

theorem closure_B_existsUniqueAttractor (H : AttractorExists) :
    type_of% @ReaderB.readingExistsUniqueAttractor := by
  intro ι _ _ S
  obtain ⟨K, hK⟩ := H S
  exact ⟨K, hK, fun K' hK' => closure_B_attractor_unique S K' K hK' hK⟩

/-! ## cor:homogeneous -/

lemma homog_ratio {ι : Type u} [Fintype ι] (S : System ι) (lam : ℝ) (hlam : 0 < lam)
    (hlam1 : lam < 1) (H : ℝ) (hH : H = (∑ i, Real.negMulLog (S.weight i)) / Real.log 2) :
    H / Real.logb 2 (1 / lam) = Extensions.symbolEntropy S / Real.log (1 / lam) := by
  rw [hH, Real.logb, Extensions.symbolEntropy,
    div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne']

theorem closure_A_homogeneous : type_of% @ReaderA.reading_homogeneous := by
  intro m hm lam h0 h1 t hno p hp μ hμ
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hr : ReaderA.Contracting (fun _ : Fin m => lam) := fun _ => by
    rw [abs_of_pos h0]; exact ⟨h0, h1⟩
  set S := mkSys (fun _ : Fin m => lam) t p hr hp
  have hinj : Function.Injective S.wordAffine := by
    have : S.wordAffine = word (fun _ : Fin m => lam) t := funext (wordAffine_eq_word S)
    rw [this]
    refine injective_of_sameLength _ t hr (sameLength_of_fin _ t fun n hn u v h => ?_)
    by_contra hne
    exact hno ⟨n, hn, u, v, hne, by simp only [ReaderA.wordMap, A_wordMapList]; exact h⟩
  have := hμ.1
  rw [ReaderA.measureDimH.eq_def, ← ofReal_min_one, homog_ratio S lam h0 h1 _ ?_]
  · exact Extensions.homogeneous_dimension_direct S h0 (fun _ => rfl) μ hμ.2 hinj
  · unfold ReaderA.entropyP
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S, mkSys, Real.negMulLog, Real.logb]
    ring

theorem closure_B_homogeneous : type_of% @ReaderB.readingHomogeneous := by
  intro m _ hm lam h0 h1 t P μ hnov hμ
  have hr : ∀ _ : Fin m, 0 < |lam| ∧ |lam| < 1 := fun _ => by
    rw [abs_of_pos h0]; exact ⟨h0, h1⟩
  set S := mkSys (fun _ : Fin m => lam) t P.p hr ⟨P.pos, P.sum_one⟩
  have hinj : Function.Injective S.wordAffine := by
    have : S.wordAffine = word (fun _ : Fin m => lam) t := funext (wordAffine_eq_word S)
    rw [this]
    refine injective_of_sameLength _ t hr (sameLength_of_fin _ t fun n hn u v h => ?_)
    by_contra hne
    exact hnov ⟨n, u, v, hn, hne, h⟩
  have := hμ.1
  have hdim : ReaderB.lowerDimH μ = lowerHausdorffDimension μ := by
    unfold ReaderB.lowerDimH lowerHausdorffDimension
    simp only [iInf_and]
  rw [hdim, homog_ratio S lam h0 h1 _ ?_]
  · exact Extensions.homogeneous_dimension_direct S h0 (fun _ => rfl) μ hμ.2 hinj
  · unfold ReaderB.Hp
    rw [Finset.sum_div]
    rfl

theorem closure_C_homogeneous : type_of% @ReaderC.SelfSimilar.cor_homogeneous := by
  intro m hm lam h0 h1 t hno p hp μ hμ
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hr : ReaderC.SelfSimilar.IsContr (fun _ : Fin m => lam) := fun _ => by
    rw [abs_of_pos h0]; exact ⟨h0, h1⟩
  set S := mkSys (fun _ : Fin m => lam) t p hr hp
  have hinj : Function.Injective S.wordAffine := by
    have : S.wordAffine = word (fun _ : Fin m => lam) t := funext (wordAffine_eq_word S)
    rw [this]
    refine injective_of_sameLength _ t hr (sameLength_of_fin _ t fun n hn u v h => ?_)
    by_contra hne
    exact hno ⟨n, hn, u, v, hne, by
      simp only [ReaderC.SelfSimilar.wordMap, C_affWord]; exact h⟩
  have := hμ.1
  have hdim : ReaderC.SelfSimilar.dimHMeas μ = lowerHausdorffDimension μ := by
    unfold ReaderC.SelfSimilar.dimHMeas lowerHausdorffDimension
    simp only [iInf_and]
  rw [hdim, homog_ratio S lam h0 h1 _ ?_]
  · exact Extensions.homogeneous_dimension_direct S h0 (fun _ => rfl) μ hμ.2 hinj
  · unfold ReaderC.SelfSimilar.Hp ReaderC.SelfSimilar.entropy2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ReaderC.SelfSimilar.shannonTerm
    split_ifs with h0
    · simp [S, mkSys, h0]
    · simp only [S, mkSys, Real.negMulLog, Real.logb]; ring

end ClosureSelfSimilar2

#print axioms ClosureSelfSimilar2.noOverlaps_iff_sameLength
#print axioms ClosureSelfSimilar2.closure_A_similarityDim_existsUnique
#print axioms ClosureSelfSimilar2.closure_B_existsUniqueSimDim
#print axioms ClosureSelfSimilar2.closure_C_simDim_exists_unique
#print axioms ClosureSelfSimilar2.closure_A_set
#print axioms ClosureSelfSimilar2.closure_B_set
#print axioms ClosureSelfSimilar2.closure_C_cor_set
#print axioms ClosureSelfSimilar2.closure_B_attractor_unique
#print axioms ClosureSelfSimilar2.closure_B_existsUniqueAttractor
#print axioms ClosureSelfSimilar2.closure_A_homogeneous
#print axioms ClosureSelfSimilar2.closure_B_homogeneous
#print axioms ClosureSelfSimilar2.closure_C_homogeneous
