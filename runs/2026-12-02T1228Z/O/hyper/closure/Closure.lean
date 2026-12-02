import Readings.hyper
import ComparatorChallenges.HyperinvariantSubspaces
import ComparatorChallenges.BackwardIntertwiners

/-!
# Target O closure, family hyper (scope document 293)

Frozen hypotheses used here: `OAI.Hyperinvariant.main_theorem` (challenge HyperinvariantSubspaces)
and `OAI.BackwardIntertwiners.direct_algebra_corollary` (challenge BackwardIntertwiners). The two
frozen files declare disjoint namespaces (`OAI.Hyperinvariant` versus `OAI.Hyperinvariant233` and
`OAI.BackwardIntertwiners`) and are imported together. Both frozen claims unfold to the same
statement `Core H` below; every hyperinvariant closure is proved from `Core` and then stated twice,
once from each frozen theorem.

Links proved here.
* Quasinilpotence: the frozen limit runs over every natural number, including the index zero
  where the exponent is one divided by zero, that is zero, so the zero-th term is one; the readers
  shift the index by one. A limit along the shifted sequence is the same limit, so the two
  agree (`quasi_shift`). The reciprocal is written three ways by the readers (one over a cast sum,
  one over a cast of a natural sum, an inverse); all are equal by casting.
* Transitive commutant: the frozen `TransitiveCommutant` is word for word the readers' closed
  hyperinvariant condition (closed submodule invariant under every operator commuting with the
  operator forces bottom or top).
* Proper: the frozen `commutant T ≠ ⊤` (as a subalgebra) is equivalent to the readers' commutant
  set differing from the whole set of operators (subalgebra extensionality), and is literally
  reader B's statement.
* Strong operator topology: the frozen topology is induced by the evaluation map into the
  product of norm topologies; all three readers use the same induced topology (definitional).
* Unital algebra: the commutant set is the carrier of the frozen centralizer subalgebra.
* Negative answer to the problem: a frozen operator is nonscalar (nonzero and quasinilpotent; a
  scalar multiple of the identity has constant root sequence equal to the modulus of the scalar),
  and has no nonzero proper closed hyperinvariant subspace. The frozen theorem is applied at the
  square summable sequences over the naturals, which is separable (dense span of the countable
  standard Hilbert basis) and infinite dimensional (an infinite orthonormal family).
* The introduction's equivalence (readers A and B) is definitional and proved outright.
* Readers B and C, power bound: the square-type bound on the powers implies quasinilpotence, proved
  outright (the floor of the square of the successor over four is at least a quarter of the
  square; the roots are then dominated by a decaying exponential).

Not closed here (see the report).
* Construction-theorem items (reader A items one and two and the full theorem, reader B's full
  theorem): GAP, no frozen statement of the construction theorem exists.
* Rotation paper, readers A and B: OPEN. The frozen `prescribed_irrational_counterexample` is
  stated in one concrete model (square integrable maps from the circle into the square summable
  sequences over the integers, the shift and the orbit multiplier of the character, the generated
  von Neumann algebra); the readers quantify over every cyclic tracial representation. Missing
  links: the frozen pair is unitary, satisfies the rotation relation, and the constant vacuum is a
  cyclic trace vector; any two cyclic tracial representations are unitarily equivalent; the
  generated algebra, the functional calculus and projections transport along that equivalence;
  the frozen multiplier of a weight is the continuous functional calculus of the frozen second
  unitary; the generated algebra is the double commutant; the frozen circle integral of the
  negative logarithm equals the readers' integral over an interval of parameters.
* Rotation paper, reader C: READER ERROR (argued, not formalized). The reader's model asks for a
  tracial state but not for a cyclic trace vector, so the direct sum of the tracial
  representation with the irreducible representation on the square summable sequences (shift and
  diagonal of the characters along the orbit) is a model; the two summands are disjoint (a type
  two factor and the full operator algebra), so the projection onto the second summand lies in
  the double commutant, is neither zero nor one, and reduces every weighted rotation. Hence the
  reader's projection clause fails for every weight.
-/

namespace TargetO.Hyper

open Filter Topology

section Core

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The common unfolded content of both frozen full claims. -/
def Core : Prop :=
  ∃ T : H →L[ℂ] H, T ≠ 0 ∧
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
    (∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ A : H →L[ℂ] H, A * T = T * A → ∀ x ∈ K, A x ∈ K) → K = ⊥ ∨ K = ⊤) ∧
    Subalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) ≠ ⊤ ∧
    @IsClosed (H →L[ℂ] H)
      (TopologicalSpace.induced (fun A : H →L[ℂ] H => (fun x : H => A x)) inferInstance)
      (Subalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))

theorem core_of_hyper (h : OAI.Hyperinvariant.FullClaim (H := H)) : Core H := h

theorem core_of_backward (h : OAI.Hyperinvariant233.FullClaim (H := H)) : Core H := h

end Core

/-! ## Elementary bridges -/

section Bridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Shifting the index by one does not change the limit. -/
theorem quasi_shift (T : H →L[ℂ] H)
    (h : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖T ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have := (Filter.tendsto_add_atTop_iff_nat 1).2 h
  refine this.congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one]

theorem centralizer_carrier (T : H →L[ℂ] H) :
    (Subalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
      {A | A * T = T * A} := by
  ext A
  simp [Set.mem_centralizer_iff, eq_comm]

theorem centralizer_ne_univ (T : H →L[ℂ] H)
    (h : Subalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) ≠ ⊤) :
    {A : H →L[ℂ] H | A * T = T * A} ≠ Set.univ := by
  intro h'
  apply h
  rw [eq_top_iff]
  intro A _
  have : A ∈ {A : H →L[ℂ] H | A * T = T * A} := by rw [h']; trivial
  rw [← SetLike.mem_coe, centralizer_carrier]; exact this

/-- A nonzero quasinilpotent operator on a nontrivial space is not scalar. -/
theorem not_scalar [Nontrivial H] (T : H →L[ℂ] H) (h0 : T ≠ 0)
    (hq : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)) :
    ¬ ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  rintro ⟨c, rfl⟩
  have hc : ∀ n : ℕ, 1 ≤ n → ‖(c • (1 : H →L[ℂ] H)) ^ n‖ ^ (1 / (n : ℝ)) = ‖c‖ := by
    intro n hn
    rw [smul_pow, one_pow, norm_smul, norm_one, mul_one, norm_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg c)]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [mul_one_div_cancel this, Real.rpow_one]
  have hlim : Tendsto (fun n : ℕ => ‖(c • (1 : H →L[ℂ] H)) ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 ‖c‖) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hc n hn).symm
  have : ‖c‖ = 0 := tendsto_nhds_unique hlim hq
  apply h0
  rw [norm_eq_zero.1 this, zero_smul]

end Bridges

/-! ## A separable infinite-dimensional Hilbert space in `Type` -/

noncomputable abbrev L2N : Type := lp (fun _ : ℕ => ℂ) 2

theorem L2N_separable : TopologicalSpace.SeparableSpace L2N := by
  let b : HilbertBasis ℕ ℂ L2N := default
  have hs : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
  have hspan := hs.span (R := ℂ)
  have hcl := hspan.closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span] at hcl
  exact TopologicalSpace.isSeparable_univ_iff.1 (by simpa using hcl)

theorem L2N_infinite : ¬ FiniteDimensional ℂ L2N := by
  intro hfin
  let b : HilbertBasis ℕ ℂ L2N := default
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (M := L2N) _
    b.orthonormal.linearIndependent

instance : Nontrivial L2N := by
  let b : HilbertBasis ℕ ℂ L2N := default
  exact ⟨⟨b 0, 0, b.orthonormal.ne_zero 0⟩⟩

/-! ## Reader A from `Core` -/

section ReaderA

theorem A_cor_full_of_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (h : Core H) :
    ∃ S : H →L[ℂ] H, S ≠ 0 ∧ ReaderA.NormQuasinilpotent S ∧ ReaderA.NoNontrivialHyperinvariant S ∧
      ReaderA.IsProperSet (ReaderA.commutant S) ∧ ReaderA.IsStronglyClosed (ReaderA.commutant S) ∧
      ReaderA.IsUnitalComplexOperatorAlgebra (ReaderA.commutant S) ∧
      ReaderA.IsTransitive (ReaderA.commutant S) := by
  obtain ⟨T, h0, hq, htr, hne, hcl⟩ := h
  have hc : ReaderA.commutant T =
      (Subalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) :=
    (centralizer_carrier T).symm
  refine ⟨T, h0, quasi_shift T hq, ?_, ?_, ?_, ?_, ?_⟩
  · rintro M ⟨hM, hinv⟩
    exact htr M hM (fun A hA x hx => hinv A hA x hx)
  · exact centralizer_ne_univ T hne
  · rw [ReaderA.IsStronglyClosed, hc]; exact hcl
  · unfold ReaderA.IsUnitalComplexOperatorAlgebra; exact ⟨_, hc.symm⟩
  · intro M hM hinv
    exact htr M hM (fun A hA x hx => hinv A hA x hx)

theorem A_HSP_negative_of_core (h : Core L2N) : ¬ ReaderA.HyperinvariantSubspaceProblem := by
  intro hP
  obtain ⟨T, h0, hq, htr, -, -⟩ := h
  obtain ⟨M, ⟨hM, hinv⟩, hb, ht⟩ :=
    @hP L2N _ _ _ L2N_separable L2N_infinite T (not_scalar T h0 hq)
  rcases htr M hM (fun A hA x hx => hinv A hA x hx) with h' | h'
  · exact hb h'
  · exact ht h'

theorem closure_A_intro_noHyperinvariant_iff_transitive :
    type_of% @ReaderA.reading_intro_noHyperinvariant_iff_transitive := by
  intro H _ _ _ S
  constructor
  · intro h M hM hinv; exact h M ⟨hM, hinv⟩
  · rintro h M ⟨hM, hinv⟩; exact h M hM hinv

universe u

theorem closure_A_cor_full (hF : type_of% @OAI.Hyperinvariant.main_theorem.{u}) :
    type_of% @ReaderA.reading_cor_full.{u} := by
  intro H _ _ _ _ hinf
  exact A_cor_full_of_core (core_of_hyper H (hF H hinf))

theorem closure_A_cor_full' (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{u}) :
    type_of% @ReaderA.reading_cor_full.{u} := by
  intro H _ _ _ _ hinf
  exact A_cor_full_of_core (core_of_backward H (hF H hinf))

theorem closure_A_cor_sentence1 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{u}) :
    type_of% @ReaderA.reading_cor_sentence1.{u} := by
  intro H _ _ _ _ hinf
  obtain ⟨S, h0, hq, hn, -⟩ := closure_A_cor_full hF H hinf
  exact ⟨S, h0, hq, hn⟩

theorem closure_A_cor_sentence1' (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{u}) :
    type_of% @ReaderA.reading_cor_sentence1.{u} := by
  intro H _ _ _ _ hinf
  obtain ⟨S, h0, hq, hn, -⟩ := closure_A_cor_full' hF H hinf
  exact ⟨S, h0, hq, hn⟩

theorem closure_A_HSP_negative (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderA.reading_HSP_negative :=
  A_HSP_negative_of_core (@core_of_hyper L2N _ _ _ (@hF L2N _ _ _ L2N_separable L2N_infinite))

theorem closure_A_HSP_negative'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderA.reading_HSP_negative :=
  A_HSP_negative_of_core (@core_of_backward L2N _ _ _ (@hF L2N _ _ _ L2N_separable L2N_infinite))

theorem closure_A_backward_abstract (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderA.reading_backward_abstract :=
  ⟨closure_A_HSP_negative hF, fun H _ _ _ _ hinf => closure_A_cor_full hF H hinf⟩

theorem closure_A_backward_abstract'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderA.reading_backward_abstract :=
  ⟨closure_A_HSP_negative' hF, fun H _ _ _ _ hinf => closure_A_cor_full' hF H hinf⟩

end ReaderA

/-! ## Reader B from `Core` -/

section ReaderB

theorem B_cor_of_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (h : Core H) :
    ∃ S : H →L[ℂ] H, (S ≠ 0 ∧ ReaderB.IsNormQuasinilpotent S ∧ ReaderB.NoHyperinvariant S) ∧
      ReaderB.commutantAlg S ≠ ⊤ ∧
      ReaderB.IsSOTClosed (ReaderB.commutantAlg S : Set (H →L[ℂ] H)) ∧
      ReaderB.IsTransitive (ReaderB.commutantAlg S : Set (H →L[ℂ] H)) := by
  obtain ⟨T, h0, hq, htr, hne, hcl⟩ := h
  refine ⟨T, ⟨h0, ?_, ?_⟩, hne, hcl, ?_⟩
  · refine (quasi_shift T hq).congr (fun n => ?_)
    simp only [Nat.cast_add, Nat.cast_one]
  · rintro K ⟨hK, hinv⟩
    exact htr K hK (fun A hA x hx => hinv A hA x hx)
  · intro K hK hinv
    refine htr K hK (fun A hA x hx => hinv A ?_ x hx)
    rw [ReaderB.commutantAlg_carrier]; exact hA

theorem B_negative_of_core (h : Core L2N) : ¬ ReaderB.HyperinvariantSubspaceProblem := by
  intro hP
  obtain ⟨T, h0, hq, htr, -, -⟩ := h
  have hns : ReaderB.IsNonscalar T := fun c hc => not_scalar T h0 hq ⟨c, hc⟩
  obtain ⟨M, ⟨hM, hinv⟩, hb, ht⟩ := @hP L2N _ _ _ L2N_separable L2N_infinite T hns
  rcases htr M hM (fun A hA x hx => hinv A hA x hx) with h' | h'
  · exact hb h'
  · exact ht h'

theorem closure_B_noHyper_iff_transitive :
    type_of% @ReaderB.reading_noHyper_iff_transitive := by
  intro H _ _ S
  constructor
  · intro h M hM hinv; exact h M ⟨hM, hinv⟩
  · rintro h M ⟨hM, hinv⟩; exact h M hM hinv

theorem closure_B_backward_cor_sentence2 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderB.reading_backward_cor_sentence2 := by
  intro H _ _ _ _ hinf
  exact B_cor_of_core (core_of_hyper H (hF H hinf))

theorem closure_B_backward_cor_sentence2'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderB.reading_backward_cor_sentence2 := by
  intro H _ _ _ _ hinf
  exact B_cor_of_core (core_of_backward H (hF H hinf))

theorem closure_B_backward_abstract_commutant (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderB.reading_backward_abstract_commutant :=
  closure_B_backward_cor_sentence2 hF

theorem closure_B_backward_abstract_commutant'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderB.reading_backward_abstract_commutant :=
  closure_B_backward_cor_sentence2' hF

theorem closure_B_backward_cor_sentence1 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderB.reading_backward_cor_sentence1 := by
  intro H _ _ _ _ hinf
  obtain ⟨S, h1, -⟩ := closure_B_backward_cor_sentence2 hF H hinf
  exact ⟨S, h1⟩

theorem closure_B_backward_cor_sentence1'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderB.reading_backward_cor_sentence1 := by
  intro H _ _ _ _ hinf
  obtain ⟨S, h1, -⟩ := closure_B_backward_cor_sentence2' hF H hinf
  exact ⟨S, h1⟩

theorem closure_B_backward_abstract_construction
    (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderB.reading_backward_abstract_construction :=
  closure_B_backward_cor_sentence1 hF

theorem closure_B_backward_abstract_construction'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderB.reading_backward_abstract_construction :=
  closure_B_backward_cor_sentence1' hF

theorem closure_B_backward_negative_answer (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderB.reading_backward_negative_answer :=
  B_negative_of_core (@core_of_hyper L2N _ _ _ (@hF L2N _ _ _ L2N_separable L2N_infinite))

theorem closure_B_backward_negative_answer'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderB.reading_backward_negative_answer :=
  B_negative_of_core (@core_of_backward L2N _ _ _ (@hF L2N _ _ _ L2N_separable L2N_infinite))

end ReaderB

/-! ## Reader C from `Core` -/

section ReaderC

theorem C_commutant_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    ReaderC.commutantOf T = (Subalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) : Set _) := by
  rw [centralizer_carrier]
  ext A
  simp [ReaderC.commutantOf, ReaderC.setCommutant]

theorem C_of_core {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (h : Core H) :
    ∃ S : H →L[ℂ] H, S ≠ 0 ∧ ReaderC.IsNormQuasinilpotent S ∧
      (∀ K : Submodule ℂ H, ReaderC.IsClosedHyperinvariant K S → K = ⊥ ∨ K = ⊤) ∧
      ReaderC.commutantOf S ≠ Set.univ ∧ ReaderC.IsStronglyClosed (ReaderC.commutantOf S) ∧
      ReaderC.IsUnitalComplexAlg (ReaderC.commutantOf S) ∧
      ReaderC.IsTransitiveAlg (ReaderC.commutantOf S) := by
  obtain ⟨T, h0, hq, htr, hne, hcl⟩ := h
  have hc := C_commutant_eq T
  refine ⟨T, h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (quasi_shift T hq).congr (fun n => ?_)
    rw [one_div]
  · rintro K ⟨hK, hinv⟩
    refine htr K hK (fun A hA x hx => hinv A ?_ x hx)
    rw [hc, centralizer_carrier]; exact hA
  · rw [hc, centralizer_carrier]; exact centralizer_ne_univ T hne
  · rw [ReaderC.IsStronglyClosed, hc]; exact hcl
  · rw [hc]; unfold ReaderC.IsUnitalComplexAlg
    refine ⟨Subalgebra.one_mem _, fun A hA B hB => ⟨Subalgebra.add_mem _ hA hB,
      Subalgebra.mul_mem _ hA hB⟩, fun c A hA => Subalgebra.smul_mem _ hA c⟩
  · rintro K ⟨hK, hinv⟩
    refine htr K hK (fun A hA x hx => hinv A ?_ x hx)
    rw [hc, centralizer_carrier]; exact hA

theorem C_negation_of_core (h : Core L2N) : ¬ ReaderC.HyperinvariantSubspaceProblem := by
  intro hP
  obtain ⟨T, h0, hq, htr, -, -⟩ := h
  obtain ⟨M, hb, ht, hM, hinv⟩ :=
    @hP L2N _ _ _ (show ReaderC.SepInfDimHilb L2N from ⟨L2N_separable, L2N_infinite⟩) T (not_scalar T h0 hq)
  rcases htr M hM (fun A hA x hx => hinv A (by
      rw [C_commutant_eq, centralizer_carrier]; exact hA) x hx) with h' | h'
  · exact hb h'
  · exact ht h'

theorem closure_C_backward_abstract_2 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderC.reading_backward_abstract_2 := by
  rintro E _ _ _ ⟨hsep, hinf⟩
  obtain ⟨S, h0, hq, -, h⟩ := C_of_core (core_of_hyper E (@hF E _ _ _ hsep hinf))
  exact ⟨S, h0, hq, h⟩

theorem closure_C_backward_abstract_2'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderC.reading_backward_abstract_2 := by
  rintro E _ _ _ ⟨hsep, hinf⟩
  obtain ⟨S, h0, hq, -, h⟩ := C_of_core (core_of_backward E (@hF E _ _ _ hsep hinf))
  exact ⟨S, h0, hq, h⟩

theorem closure_C_backward_abstract_1 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderC.reading_backward_abstract_1 := by
  rintro E _ _ _ ⟨hsep, hinf⟩
  obtain ⟨S, h0, hq, h, -⟩ := C_of_core (core_of_hyper E (@hF E _ _ _ hsep hinf))
  exact ⟨S, h0, hq, h⟩

theorem closure_C_backward_abstract_1'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderC.reading_backward_abstract_1 := by
  rintro E _ _ _ ⟨hsep, hinf⟩
  obtain ⟨S, h0, hq, h, -⟩ := C_of_core (core_of_backward E (@hF E _ _ _ hsep hinf))
  exact ⟨S, h0, hq, h⟩

theorem closure_C_backward_cor_sentence_1 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderC.reading_backward_cor_sentence_1 :=
  closure_C_backward_abstract_1 hF

theorem closure_C_backward_cor_sentence_1'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderC.reading_backward_cor_sentence_1 :=
  closure_C_backward_abstract_1' hF

theorem closure_C_backward_cor_sentence_2 (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderC.reading_backward_cor_sentence_2 :=
  closure_C_backward_abstract_2 hF

theorem closure_C_backward_cor_sentence_2'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderC.reading_backward_cor_sentence_2 :=
  closure_C_backward_abstract_2' hF

theorem closure_C_HIP_negation (hF : type_of% @OAI.Hyperinvariant.main_theorem.{0}) :
    type_of% @ReaderC.reading_HIP_negation :=
  C_negation_of_core (@core_of_hyper L2N _ _ _ (@hF L2N _ _ _ L2N_separable L2N_infinite))

theorem closure_C_HIP_negation'
    (hF : type_of% @OAI.BackwardIntertwiners.direct_algebra_corollary.{0}) :
    type_of% @ReaderC.reading_HIP_negation :=
  C_negation_of_core (@core_of_backward L2N _ _ _ (@hF L2N _ _ _ L2N_separable L2N_infinite))

end ReaderC


/-! ## Power bound implies quasinilpotence (readers B and C), proved outright -/

section Power

open Filter Topology

theorem power_bound_quasi {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] H) (k : ℕ → ℝ) (hk : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 / 4 - 1 ≤ k n)
    (h : ∀ n : ℕ, 1 ≤ n → ‖S ^ n‖ ≤ Real.exp (-10 * k n)) :
    Tendsto (fun n : ℕ => ‖S ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have key : ∀ n : ℕ, ‖S ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      Real.exp (-((5 : ℝ) / 2 * ((n : ℝ) + 1) - 10)) := by
    intro n
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := h (n + 1) (by omega)
    have hk1 := hk (n + 1) (by omega)
    push_cast at hk1
    calc ‖S ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1))
        ≤ (Real.exp (-10 * k (n + 1))) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
      _ = Real.exp (-10 * k (n + 1) * ((1 : ℝ) / ((n : ℝ) + 1))) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (-((5 : ℝ) / 2 * ((n : ℝ) + 1) - 10)) := by
          apply Real.exp_le_exp.2
          rw [mul_one_div, div_le_iff₀ hm]
          have hn : (0 : ℝ) ≤ n := by positivity
          nlinarith
  have hup : Tendsto (fun n : ℕ => Real.exp (-((5 : ℝ) / 2 * ((n : ℝ) + 1) - 10))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (5 : ℝ) / 2 * ((n : ℝ) + 1) - 10) atTop atTop := by
      have h2 := Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < 5 / 2 by norm_num)
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      exact (tendsto_atTop_add_const_right atTop (-10 : ℝ) h2).congr (fun n => by ring)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => by positivity) key

theorem closure_B_power_bound_implies_quasinilpotent :
    type_of% @ReaderB.reading_power_bound_implies_quasinilpotent := by
  intro H _ _ S h
  have := power_bound_quasi S (fun n => (⌊((n : ℝ) + 1) ^ 2 / 4⌋₊ : ℝ)) (fun n _ => by
    have := Nat.lt_floor_add_one (((n : ℝ) + 1) ^ 2 / 4)
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith) h
  refine this.congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one]

theorem closure_C_backward_model_item2_consequence :
    type_of% @ReaderC.reading_backward_model_item2_consequence := by
  intro E _ _ _ S _ _ h
  have := power_bound_quasi S (fun n => (((n + 1) ^ 2 / 4 : ℕ) : ℝ)) (fun n _ => by
    have h4 : (n + 1) ^ 2 < 4 * ((n + 1) ^ 2 / 4) + 4 := by
      generalize (n + 1) ^ 2 = a; omega
    have h4' : (((n + 1) ^ 2 : ℕ) : ℝ) < 4 * (((n + 1) ^ 2 / 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast h4
    push_cast at h4'
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith) h
  refine this.congr (fun n => ?_)
  rw [one_div]

end Power

end TargetO.Hyper

#print axioms TargetO.Hyper.closure_A_intro_noHyperinvariant_iff_transitive
#print axioms TargetO.Hyper.closure_A_cor_full
#print axioms TargetO.Hyper.closure_A_cor_full'
#print axioms TargetO.Hyper.closure_A_cor_sentence1
#print axioms TargetO.Hyper.closure_A_cor_sentence1'
#print axioms TargetO.Hyper.closure_A_HSP_negative
#print axioms TargetO.Hyper.closure_A_HSP_negative'
#print axioms TargetO.Hyper.closure_A_backward_abstract
#print axioms TargetO.Hyper.closure_A_backward_abstract'
#print axioms TargetO.Hyper.closure_B_noHyper_iff_transitive
#print axioms TargetO.Hyper.closure_B_backward_cor_sentence1
#print axioms TargetO.Hyper.closure_B_backward_cor_sentence1'
#print axioms TargetO.Hyper.closure_B_backward_cor_sentence2
#print axioms TargetO.Hyper.closure_B_backward_cor_sentence2'
#print axioms TargetO.Hyper.closure_B_backward_abstract_construction
#print axioms TargetO.Hyper.closure_B_backward_abstract_construction'
#print axioms TargetO.Hyper.closure_B_backward_abstract_commutant
#print axioms TargetO.Hyper.closure_B_backward_abstract_commutant'
#print axioms TargetO.Hyper.closure_B_backward_negative_answer
#print axioms TargetO.Hyper.closure_B_backward_negative_answer'
#print axioms TargetO.Hyper.closure_C_backward_abstract_1
#print axioms TargetO.Hyper.closure_C_backward_abstract_1'
#print axioms TargetO.Hyper.closure_C_backward_abstract_2
#print axioms TargetO.Hyper.closure_C_backward_abstract_2'
#print axioms TargetO.Hyper.closure_C_backward_cor_sentence_1
#print axioms TargetO.Hyper.closure_C_backward_cor_sentence_1'
#print axioms TargetO.Hyper.closure_C_backward_cor_sentence_2
#print axioms TargetO.Hyper.closure_C_backward_cor_sentence_2'
#print axioms TargetO.Hyper.closure_C_HIP_negation
#print axioms TargetO.Hyper.closure_C_HIP_negation'
#print axioms TargetO.Hyper.closure_B_power_bound_implies_quasinilpotent
#print axioms TargetO.Hyper.closure_C_backward_model_item2_consequence
