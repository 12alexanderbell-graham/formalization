import Closure.SelfSimilarMain

/-!
# Closure, family `selfsimilar` (O148), part 3: Hutchinson's theorem (no frozen statement)

Everything here is proved outright (no frozen theorem used; the import is only for the readings,
`ClosureSelfSimilar.sum_cons_equiv` and `sum_prod_weight`).

* Coding map `coding r t ω = Σ_n r_{ω_0}⋯r_{ω_{n-1}} t_{ω_n}` on `ℕ → Sym ι` (`Sym ι` = `ι` with
  the discrete topology and σ-algebra): summable (geometric bound), continuous (`continuous_tsum`),
  shift identity `coding (i·ω) = r_i coding ω + t_i` (`coding_scons`).
* `range_coding_isAttractor`: `range coding` is compact (Tychonoff: `isCompact_range`), nonempty
  and `= ⋃ φ_i(range coding)`, with no overlap hypothesis. Hence `attractorExists`
  (the named Prop `AttractorExists` of `Closure2.lean`, restated verbatim since that module imports
  the other frozen challenge) and, with `invariant_eq_range` (copied from `Closure2.lean`'s
  `invariant_eq_attractor`), B's `readingExistsUniqueAttractor` outright.
* Existence (`exists_selfSimilar`): `μ = coding_# (Measure.infinitePi (symLaw p))`; the identity
  `μ = Σ p_i φ_i#μ` from `bern_split` (the Bernoulli measure is `Σ p_i (scons i)_#` of itself,
  checked on boxes via `Measure.eq_infinitePi`) and the shift identity.
* Uniqueness (`selfSimilar_unique`): iterating the identity on integrals,
  `∫ g dμ = Σ_{|w|=n} p_w ∫ g∘φ_w dμ` (`integral_iter`); for `g = exp(iξx)` (bounded, `|ξ|`-Lipschitz)
  `|∫ g dμ - Σ p_w g(φ_w 0)| ≤ ∫ min 2 (|ξ| ρⁿ |x|) dμ → 0` (dominated convergence), so two
  self-similar probability measures have the same characteristic function
  (`Measure.ext_of_charFun`).

Statements checked before proving: all three readings are true as written. C has no `[Nonempty ι]`
but its `IsProbVec` (`Σ p = 1`) forces it; measurability of `φ_i` is automatic; probability is part
of each reader's predicate, so no junk measure (e.g. `0`) satisfies it.

Links (reader theorem → status): A `reading_selfSimilar_existsUnique`, B `readingExistsUniqueMeasure`,
C `self_similar_exists_unique`, B `readingExistsUniqueAttractor` → outright (no frozen statement).
-/

open MeasureTheory Filter Topology

namespace ClosureHutchinson

universe u

/-- The symbol space `ι` with the discrete topology and the discrete σ-algebra. -/
def Sym (ι : Type u) : Type u := ι

section SymInst
variable {ι : Type u}
instance : TopologicalSpace (Sym ι) := ⊥
instance : DiscreteTopology (Sym ι) := ⟨rfl⟩
instance : MeasurableSpace (Sym ι) := ⊤
instance : DiscreteMeasurableSpace (Sym ι) := ⟨fun _ => trivial⟩
instance : BorelSpace (Sym ι) := ⟨borel_eq_top_of_discrete.symm⟩
instance [h : Finite ι] : Finite (Sym ι) := h
instance [h : Nonempty ι] : Nonempty (Sym ι) := h
end SymInst

section Coding

variable {ι : Type u} [Fintype ι] (r t : ι → ℝ)

/-- The coding map `ω ↦ Σ_n r_{ω_0} ⋯ r_{ω_{n-1}} t_{ω_n}`. -/
noncomputable def coding (ω : ℕ → Sym ι) : ℝ :=
  ∑' n, (∏ j ∈ Finset.range n, r (ω j)) * t (ω n)

/-- Prepend a symbol. -/
def scons (i : ι) (ω : ℕ → Sym ι) : ℕ → Sym ι
  | 0 => i
  | n + 1 => ω n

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

lemma term_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ i, |r i| ≤ ρ) (ω : ℕ → ι) (n : ℕ) :
    ‖(∏ j ∈ Finset.range n, r (ω j)) * t (ω n)‖ ≤ (∑ i, |t i|) * ρ ^ n := by
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun i => |t i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ _)) (abs_prod_le r ρ hρ0 hρ ω n) (abs_nonneg _)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)

lemma measurable_scons (i : ι) : Measurable (scons (ι := ι) i) := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

variable [Nonempty ι]

lemma coding_hasSum (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (ω : ℕ → Sym ι) :
    HasSum (fun n => (∏ j ∈ Finset.range n, r (ω j)) * t (ω n)) (coding r t ω) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_ratio_bound r hr
  have hs : Summable fun n => (∏ j ∈ Finset.range n, r (ω j)) * t (ω n) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (term_bound r t ρ hρ0 hρ ω)
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  exact hs.hasSum

/-- The shift identity of the coding series. -/
lemma coding_scons (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (i : ι) (ω : ℕ → Sym ι) :
    coding r t (scons i ω) = r i * coding r t ω + t i := by
  have h := (coding_hasSum r t hr ω).mul_left (r i)
  have h2 : HasSum (fun n => (∏ j ∈ Finset.range (n + 1), r (scons i ω j)) * t (scons i ω (n + 1)))
      (r i * coding r t ω + t i - (∑ k ∈ Finset.range 1,
        (∏ j ∈ Finset.range k, r (scons i ω j)) * t (scons i ω k))) := by
    simp only [Finset.sum_range_one, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [show t (scons i ω 0) = t i from rfl, add_sub_cancel_right]
    refine h.congr_fun fun n => ?_
    rw [Finset.prod_range_succ']
    simp only [scons]
    ring
  exact ((hasSum_nat_add_iff' 1).1 h2).unique (coding_hasSum r t hr _) |>.symm

lemma scons_head_tail (ω : ℕ → Sym ι) : scons (ι := ι) (ω 0) (fun n => ω (n + 1)) = ω := by
  funext n; cases n <;> rfl

lemma continuous_coding (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) : Continuous (coding r t) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_ratio_bound r hr
  refine continuous_tsum (fun n => ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
    (∑ i, |t i|)) (fun n ω => term_bound r t ρ hρ0 hρ ω n)
  refine (continuous_finsetProd _ fun j _ => ?_).mul ?_
  · exact (continuous_of_discreteTopology (f := fun x : Sym ι => r x)).comp (continuous_apply j)
  · exact (continuous_of_discreteTopology (f := fun x : Sym ι => t x)).comp (continuous_apply n)

lemma measurable_coding (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) : Measurable (coding r t) :=
  (continuous_coding r t hr).measurable

/-- The attractor `range coding` is nonempty, compact and invariant. -/
theorem range_coding_isAttractor (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) :
    IsCompact (Set.range (coding r t)) ∧ (Set.range (coding r t)).Nonempty ∧
      Set.range (coding r t) = ⋃ i, (fun x => r i * x + t i) '' Set.range (coding r t) := by
  refine ⟨isCompact_range (continuous_coding r t hr), Set.range_nonempty _, ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨ω 0, _, ⟨fun n => ω (n + 1), rfl⟩, ?_⟩
    have := coding_scons (ι := ι) r t hr (ω 0) (fun n => ω (n + 1))
    rw [scons_head_tail] at this
    exact this.symm
  · rintro ⟨i, _, ⟨ω, rfl⟩, rfl⟩
    exact ⟨scons i ω, coding_scons r t hr i ω⟩

end Coding

/-! ## The self-similar measure: existence -/

section Existence

variable {ι : Type u} [Fintype ι]

/-- A symbol as a point of `Sym ι`. -/
def toSym (i : ι) : Sym ι := i

/-- The weight law on the symbols. -/
noncomputable def symLaw (p : ι → ℝ) : Measure (Sym ι) :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (toSym i)

lemma symLaw_apply (p : ι → ℝ) (A : Set (Sym ι)) :
    symLaw p A = ∑ i, ENNReal.ofReal (p i) * A.indicator 1 (toSym i) := by
  simp only [symLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet A)]

lemma isProb_symLaw (p : ι → ℝ) (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) :
    IsProbabilityMeasure (symLaw p) := by
  constructor
  rw [symLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp.1 i).le), hp.2, ENNReal.ofReal_one]

/-- Splitting off the first coordinate of the Bernoulli measure. -/
lemma bern_split (p : ι → ℝ) [IsProbabilityMeasure (symLaw p)] :
    Measure.infinitePi (fun _ : ℕ => symLaw p) =
      ∑ i, ENNReal.ofReal (p i) • (Measure.infinitePi fun _ : ℕ => symLaw p).map (scons i) := by
  symm
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  -- reduce to `s = range (N+1)`
  set N := s.sup id
  set t' : ℕ → Set (Sym ι) := fun n => if n ∈ s then t n else Set.univ
  have hsN : s ⊆ Finset.range (N + 1) := fun n hn =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hpi : Set.pi (↑s) t = Set.pi (↑(Finset.range (N + 1))) t' := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, t']
    constructor
    · intro h n _; split_ifs with hn
      · exact h n hn
      · trivial
    · intro h n hn; have := h n (hsN hn); rwa [if_pos hn] at this
  have hprod : ∏ n ∈ s, symLaw p (t n) = ∏ n ∈ Finset.range (N + 1), symLaw p (t' n) := by
    rw [← Finset.prod_subset hsN (fun n _ hn => by simp only [t', if_neg hn, measure_univ])]
    exact Finset.prod_congr rfl fun n hn => by simp only [t', if_pos hn]
  rw [hpi, hprod]
  have hpre : ∀ i : ι, scons i ⁻¹' Set.pi (↑(Finset.range (N + 1))) t' =
      if toSym i ∈ t' 0 then Set.pi (↑(Finset.range N)) (fun k => t' (k + 1)) else ∅ := by
    intro i
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    split_ifs with hi
    · simp only [Set.mem_pi, Finset.coe_range, Set.mem_Iio]
      constructor
      · intro h k hk; exact h (k + 1) (by omega)
      · intro h n hn
        cases n with
        | zero => exact hi
        | succ k => exact h k (by omega)
    · simp only [Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨0, by omega, hi⟩
  have hmeas : ∀ n, MeasurableSet (t' n) := fun n => DiscreteMeasurableSpace.forall_measurableSet _
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_range_succ', symLaw_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_scons i) (MeasurableSet.pi (Finset.countable_toSet _)
    fun n _ => hmeas n), hpre i]
  split_ifs with hi
  · rw [Measure.infinitePi_pi _ (fun n _ => hmeas _), Set.indicator_of_mem hi, Pi.one_apply,
      mul_one, mul_comm]
  · simp only [measure_empty, Set.indicator_of_notMem hi, mul_zero]

variable [Nonempty ι]

theorem exists_selfSimilar (r t p : ι → ℝ) (hr : ∀ i, 0 < |r i| ∧ |r i| < 1)
    (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i) := by
  have := isProb_symLaw p hp
  have hc := measurable_coding r t hr
  refine ⟨(Measure.infinitePi (fun _ : ℕ => symLaw p)).map (coding r t),
    inferInstance, ?_⟩
  ext A hA
  have hφ : ∀ i, Measurable (fun x : ℝ => r i * x + t i) := fun i => by fun_prop
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply hc hA]
  conv_lhs => rw [bern_split p]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_scons i) (hc hA), Measure.map_apply (hφ i) hA,
    Measure.map_apply hc (hφ i hA)]
  congr 2
  ext ω
  simp only [Set.mem_preimage, coding_scons r t hr]

end Existence

/-! ## The self-similar measure: uniqueness -/

section Uniqueness

variable {ι : Type u} [Fintype ι] (r t : ι → ℝ)

/-- `φ_w = φ_{w 0} ∘ ⋯ ∘ φ_{w (n-1)}` as a function. -/
def wmap : (n : ℕ) → (Fin n → ι) → ℝ → ℝ
  | 0, _ => id
  | n + 1, w => fun x => r (w 0) * wmap n (Fin.tail w) x + t (w 0)

lemma wmap_cons (n : ℕ) (a : ι) (f : Fin n → ι) (x : ℝ) :
    wmap r t (n + 1) (Fin.cons a f) x = r a * wmap r t n f x + t a := by
  simp only [wmap, Fin.cons_zero, Fin.tail_cons]

lemma continuous_wmap : ∀ (n : ℕ) (w : Fin n → ι), Continuous (wmap r t n w) := by
  intro n
  induction n with
  | zero => intro w; exact continuous_id
  | succ n ih => intro w; exact (continuous_const.mul (ih _)).add continuous_const

lemma wmap_lip (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ i, |r i| ≤ ρ) :
    ∀ (n : ℕ) (w : Fin n → ι) (x y : ℝ), |wmap r t n w x - wmap r t n w y| ≤ ρ ^ n * |x - y| := by
  intro n
  induction n with
  | zero => intro w x y; simp [wmap]
  | succ n ih =>
    intro w x y
    simp only [wmap]
    rw [show r (w 0) * wmap r t n (Fin.tail w) x + t (w 0) -
        (r (w 0) * wmap r t n (Fin.tail w) y + t (w 0)) =
        r (w 0) * (wmap r t n (Fin.tail w) x - wmap r t n (Fin.tail w) y) by ring, abs_mul,
      pow_succ, mul_comm (ρ ^ n) ρ, mul_assoc]
    exact mul_le_mul (hρ _) (ih _ x y) (abs_nonneg _) hρ0

variable (p : ι → ℝ)

/-- A bounded continuous test function. -/
def Test (g : ℝ → ℂ) : Prop := Continuous g ∧ ∀ x, ‖g x‖ ≤ 1

lemma Test.integrable {g : ℝ → ℂ} (hg : Test g) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable g ν :=
  Integrable.of_bound hg.1.aestronglyMeasurable 1 (ae_of_all _ hg.2)

lemma Test.comp {g : ℝ → ℂ} (hg : Test g) (a b : ℝ) : Test (fun x => g (a * x + b)) :=
  ⟨hg.1.comp (by fun_prop), fun x => hg.2 _⟩

lemma integral_step (μ : Measure ℝ) [IsFiniteMeasure μ] (hp0 : ∀ i, 0 ≤ p i)
    (hμ : μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i))
    (g : ℝ → ℂ) (hg : Test g) :
    ∫ x, g x ∂μ = ∑ i, (p i : ℂ) * ∫ x, g (r i * x + t i) ∂μ := by
  have hφ : ∀ i, Measurable (fun x : ℝ => r i * x + t i) := fun i => by fun_prop
  calc ∫ x, g x ∂μ = ∫ x, g x ∂(∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i)) :=
        congrArg (fun m => ∫ x, g x ∂m) hμ
    _ = ∑ i, ∫ x, g x ∂(ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i)) :=
        integral_finsetSum_measure fun i _ =>
          (hg.integrable _).smul_measure ENNReal.ofReal_ne_top
    _ = ∑ i, (p i : ℂ) * ∫ x, g (r i * x + t i) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_smul_measure, integral_map (hφ i).aemeasurable
          hg.1.aestronglyMeasurable, ENNReal.toReal_ofReal (hp0 i), Complex.real_smul]

lemma integral_iter (μ : Measure ℝ) [IsFiniteMeasure μ] (hp0 : ∀ i, 0 ≤ p i)
    (hμ : μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i)) (n : ℕ) :
    ∀ g : ℝ → ℂ, Test g →
      ∫ x, g x ∂μ = ∑ w : Fin n → ι, ((∏ k, p (w k) : ℝ) : ℂ) * ∫ x, g (wmap r t n w x) ∂μ := by
  induction n with
  | zero => intro g hg; simp [wmap]
  | succ n ih =>
    intro g hg
    rw [integral_step r t p μ hp0 hμ g hg, ClosureSelfSimilar.sum_cons_equiv]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih _ (hg.comp (r a) (t a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [wmap_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    push_cast
    ring

/-- The error term `∫ min 2 (c ρⁿ |x|) dμ`. -/
noncomputable def errTerm (μ : Measure ℝ) (c ρ : ℝ) (n : ℕ) : ℝ :=
  ∫ x, min 2 (c * ρ ^ n * |x|) ∂μ

lemma errTerm_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] (c ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hc : 0 ≤ c) : Tendsto (errTerm μ c ρ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => min 2 (c * ρ ^ n * |x|)) (f := fun _ => (0 : ℝ)) (fun _ => 2)
    (fun n => (by fun_prop : Continuous fun x : ℝ => min 2 (c * ρ ^ n * |x|)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
        (mul_nonneg (mul_nonneg hc (pow_nonneg hρ0 _)) (abs_nonneg _)))]
      exact min_le_left _ _)
    (ae_of_all _ fun x => by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul c).mul_const |x|
      have := (tendsto_const_nhds (x := (2 : ℝ))).min this
      simpa using this)
  rw [integral_zero] at h
  exact h

/-- For a self-similar probability measure, `∫ g` is within `errTerm` of the word average. -/
lemma integral_approx (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1)
    (hμ : μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ i, |r i| ≤ ρ) (c : ℝ) (hc : 0 ≤ c)
    (g : ℝ → ℂ) (hg : Test g) (hlip : ∀ a b, ‖g a - g b‖ ≤ c * |a - b|) (n : ℕ) :
    ‖∫ x, g x ∂μ - ∑ w : Fin n → ι, ((∏ k, p (w k) : ℝ) : ℂ) * g (wmap r t n w 0)‖ ≤
      errTerm μ c ρ n := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp.1 i).le
  have hw0 : ∀ w : Fin n → ι, 0 ≤ ∏ k, p (w k) := fun w => Finset.prod_nonneg fun k _ => hp0 _
  have hint : Integrable (fun x : ℝ => min 2 (c * ρ ^ n * |x|)) μ :=
    Integrable.of_bound (by fun_prop : Continuous fun x : ℝ => min 2 (c * ρ ^ n * |x|)).aestronglyMeasurable 2
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
          (mul_nonneg (mul_nonneg hc (pow_nonneg hρ0 _)) (abs_nonneg _)))]
        exact min_le_left _ _)
  have hterm : ∀ w : Fin n → ι,
      ‖∫ x, g (wmap r t n w x) ∂μ - g (wmap r t n w 0)‖ ≤ errTerm μ c ρ n := by
    intro w
    have hgw : Test (fun x => g (wmap r t n w x)) :=
      ⟨hg.1.comp (continuous_wmap r t n w), fun x => hg.2 _⟩
    have e : ∫ x, g (wmap r t n w x) ∂μ - g (wmap r t n w 0) =
        ∫ x, (g (wmap r t n w x) - g (wmap r t n w 0)) ∂μ := by
      rw [integral_sub (hgw.integrable μ) (integrable_const _), integral_const]
      simp
    rw [e]
    refine norm_integral_le_of_norm_le hint (ae_of_all _ fun x => ?_)
    refine le_min ?_ ?_
    · calc _ ≤ ‖g (wmap r t n w x)‖ + ‖g (wmap r t n w 0)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hg.2 (wmap r t n w x), hg.2 (wmap r t n w 0)]
    · calc _ ≤ c * |wmap r t n w x - wmap r t n w 0| := hlip _ _
        _ ≤ c * (ρ ^ n * |x - 0|) :=
          mul_le_mul_of_nonneg_left (wmap_lip r t ρ hρ0 hρ n w x 0) hc
        _ = c * ρ ^ n * |x| := by rw [sub_zero]; ring
  rw [integral_iter r t p μ hp0 hμ n g hg, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ w : Fin n → ι, ‖((∏ k, p (w k) : ℝ) : ℂ) * ∫ x, g (wmap r t n w x) ∂μ -
        ((∏ k, p (w k) : ℝ) : ℂ) * g (wmap r t n w 0)‖ := norm_sum_le _ _
    _ ≤ ∑ w : Fin n → ι, (∏ k, p (w k)) * errTerm μ c ρ n := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 w)]
        exact mul_le_mul_of_nonneg_left (hterm w) (hw0 w)
    _ = errTerm μ c ρ n := by
        rw [← Finset.sum_mul, ClosureSelfSimilar.sum_prod_weight p hp.2 n, one_mul]

lemma integral_eq [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1)
    (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i))
    (hν : ν = ∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i * x + t i))
    (c : ℝ) (hc : 0 ≤ c) (g : ℝ → ℂ) (hg : Test g) (hlip : ∀ a b, ‖g a - g b‖ ≤ c * |a - b|) :
    ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_ratio_bound r hr
  have hb : ∀ n, ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ ≤ errTerm μ c ρ n + errTerm ν c ρ n := by
    intro n
    have h1 := integral_approx r t p μ hp hμ ρ hρ0 hρ c hc g hg hlip n
    have h2 := integral_approx r t p ν hp hν ρ hρ0 hρ c hc g hg hlip n
    set S := ∑ w : Fin n → ι, ((∏ k, p (w k) : ℝ) : ℂ) * g (wmap r t n w 0)
    calc _ = ‖(∫ x, g x ∂μ - S) - (∫ x, g x ∂ν - S)‖ := by ring_nf
      _ ≤ ‖∫ x, g x ∂μ - S‖ + ‖∫ x, g x ∂ν - S‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hlim := (errTerm_tendsto μ c ρ hρ0 hρ1 hc).add (errTerm_tendsto ν c ρ hρ0 hρ1 hc)
  rw [add_zero] at hlim
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim hb))

lemma exp_lip (ξ a b : ℝ) :
    ‖Complex.exp (ξ * a * Complex.I) - Complex.exp (ξ * b * Complex.I)‖ ≤ |ξ| * |a - b| := by
  have e : (ξ : ℂ) * a * Complex.I = ((ξ * b : ℝ) : ℂ) * Complex.I +
      Complex.I * ((ξ * (a - b) : ℝ) : ℂ) := by push_cast; ring
  have e2 : (ξ : ℂ) * b * Complex.I = ((ξ * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, e2, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc _ ≤ ‖ξ * (a - b)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul]

theorem selfSimilar_unique [Nonempty ι] (hr : ∀ i, 0 < |r i| ∧ |r i| < 1)
    (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i))
    (hν : ν = ∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i * x + t i)) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_apply_real, charFun_apply_real]
  refine integral_eq r t p hr hp μ ν hμ hν |ξ| (abs_nonneg ξ) _ ⟨by fun_prop, fun x => ?_⟩
    (exp_lip ξ)
  dsimp only
  rw [show (ξ : ℂ) * x * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

end Uniqueness

/-- **Hutchinson**: existence and uniqueness of the self-similar probability measure. -/
theorem selfSimilar_existsUnique {ι : Type u} [Fintype ι] [Nonempty ι] (r t p : ι → ℝ)
    (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (hp : (∀ i, 0 < p i) ∧ ∑ i, p i = 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x => r i * x + t i) := by
  obtain ⟨μ, h1, h2⟩ := exists_selfSimilar r t p hr hp
  exact ⟨μ, ⟨h1, h2⟩, fun ν ⟨hν1, hν2⟩ => selfSimilar_unique r t p hr hp ν μ hν2 h2⟩

/-! ## The attractor: uniqueness (every nonempty compact invariant set is `range coding`) -/

section AttractorUnique

variable {ι : Type u} [Fintype ι] (r t : ι → ℝ)

lemma wmap_seq (n : ℕ) : ∀ (ω : ℕ → ι) (y : ℝ), wmap r t n (fun k : Fin n => ω k) y =
    (∏ j ∈ Finset.range n, r (ω j)) * y +
      ∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, r (ω j)) * t (ω k) := by
  induction n with
  | zero => intro ω y; simp [wmap]
  | succ n ih =>
    intro ω y
    have h := ih (fun m => ω (m + 1)) y
    have ht : (Fin.tail fun k : Fin (n + 1) => ω k) = fun k : Fin n => ω (k + 1) := by
      funext k; simp [Fin.tail]
    simp only [wmap, ht, h, Fin.val_zero]
    rw [Finset.prod_range_succ', Finset.sum_range_succ']
    simp only [Finset.prod_range_succ', Finset.prod_range_zero, one_mul, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    have : ∀ k ∈ Finset.range n, r (ω 0) * ((∏ j ∈ Finset.range k, r (ω (j + 1))) * t (ω (k + 1))) =
        (∏ j ∈ Finset.range k, r (ω (j + 1))) * r (ω 0) * t (ω (k + 1)) := fun k _ => by ring
    rw [Finset.sum_congr rfl this]
    ring

variable [Nonempty ι]

lemma invariant_eq_range (hr : ∀ i, 0 < |r i| ∧ |r i| < 1) (K : Set ℝ)
    (hK : IsCompact K) (hKne : K.Nonempty) (hinv : K = ⋃ i, (fun x => r i * x + t i) '' K) :
    K = Set.range (coding r t) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_ratio_bound r hr
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1 hK.isBounded)
  have hρn : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hsmall : ∀ (ω : ℕ → ι) (y : ℕ → ℝ), (∀ n, y n ∈ K) →
      Tendsto (fun n => (∏ j ∈ Finset.range n, r (ω j)) * y n) atTop (𝓝 0) := by
    intro ω y hy
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hρn.mul_const C)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_prod_le r ρ hρ0 hρ ω n) (hC _ (hy n)) (abs_nonneg _)
      (pow_nonneg hρ0 _)
  apply Set.Subset.antisymm
  · intro x hx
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
  · rintro _ ⟨ω, rfl⟩
    obtain ⟨y0, hy0⟩ := hKne
    have hw : ∀ (n : ℕ) (w : Fin n → ι), wmap r t n w y0 ∈ K := by
      intro n
      induction n with
      | zero => intro w; exact hy0
      | succ n ih =>
        intro w
        exact hinv.symm.subset (Set.mem_iUnion.2 ⟨w 0, _, ih (Fin.tail w), rfl⟩)
    have hstay : ∀ n, (∏ j ∈ Finset.range n, r (ω j)) * y0 +
        ∑ k ∈ Finset.range n, (∏ j ∈ Finset.range k, r (ω j)) * t (ω k) ∈ K := by
      intro n
      have := hw n (fun k : Fin n => ω k)
      rwa [wmap_seq (ι := ι) r t n ω y0] at this
    have hT := (hsmall ω (fun _ => y0) (fun _ => hy0)).add
      (coding_hasSum r t hr ω).tendsto_sum_nat
    rw [zero_add] at hT
    exact hK.isClosed.mem_of_tendsto hT (Eventually.of_forall hstay)

end AttractorUnique

/-! ## Reader closures -/

/-- The named Prop of `Closure2.lean` (`ClosureSelfSimilar2.AttractorExists`), restated verbatim
(that module imports the other frozen challenge, so it cannot be imported next to this one). -/
def AttractorExists : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (S : ReaderB.Sys ι), ∃ K, ReaderB.IsAttractor S K

/-- `AttractorExists` holds outright: `range coding` is a nonempty compact invariant set. -/
theorem attractorExists : AttractorExists := by
  intro ι _ _ S
  exact ⟨Set.range (coding S.r S.t), range_coding_isAttractor S.r S.t fun i => ⟨S.r_ne i, S.r_lt i⟩⟩

theorem closure_B_existsUniqueAttractor_full :
    type_of% @ReaderB.readingExistsUniqueAttractor := by
  intro ι _ _ S
  have hr : ∀ i, 0 < |S.r i| ∧ |S.r i| < 1 := fun i => ⟨S.r_ne i, S.r_lt i⟩
  refine ⟨Set.range (coding S.r S.t), range_coding_isAttractor S.r S.t hr, fun K hK => ?_⟩
  exact invariant_eq_range S.r S.t hr K hK.1 hK.2.1 hK.2.2

theorem closure_A_selfSimilar_existsUnique_full :
    type_of% @ReaderA.reading_selfSimilar_existsUnique.{u} := by
  intro ι _ _ r t p hr hp
  exact selfSimilar_existsUnique r t p hr hp

theorem closure_B_existsUniqueMeasure_full : type_of% @ReaderB.readingExistsUniqueMeasure := by
  intro ι _ _ S P
  exact selfSimilar_existsUnique S.r S.t P.p (fun i => ⟨S.r_ne i, S.r_lt i⟩) ⟨P.pos, P.sum_one⟩

theorem closure_C_self_similar_exists_unique_full :
    type_of% @ReaderC.SelfSimilar.self_similar_exists_unique := by
  intro ι _ r t p hr hp
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  exact selfSimilar_existsUnique r t p hr hp

/-- Bridge to the frozen hypotheses: every frozen `System` has exactly one self-similar
probability measure, so `entropy_rate_dimension` is never vacuous. -/
theorem frozen_selfSimilar_existsUnique {ι : Type u} [Fintype ι] [Nonempty ι]
    (S : OAI.EntropyRateDimension.System ι) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ S.SelfSimilar μ :=
  selfSimilar_existsUnique S.ratio S.offset S.weight (fun i => ⟨S.ratio_pos i, S.ratio_lt_one i⟩)
    ⟨S.weight_pos, S.weight_sum⟩

end ClosureHutchinson

#print axioms ClosureHutchinson.frozen_selfSimilar_existsUnique
#print axioms ClosureHutchinson.range_coding_isAttractor
#print axioms ClosureHutchinson.invariant_eq_range
#print axioms ClosureHutchinson.exists_selfSimilar
#print axioms ClosureHutchinson.selfSimilar_unique
#print axioms ClosureHutchinson.selfSimilar_existsUnique
#print axioms ClosureHutchinson.attractorExists
#print axioms ClosureHutchinson.closure_B_existsUniqueAttractor_full
#print axioms ClosureHutchinson.closure_A_selfSimilar_existsUnique_full
#print axioms ClosureHutchinson.closure_B_existsUniqueMeasure_full
#print axioms ClosureHutchinson.closure_C_self_similar_exists_unique_full
