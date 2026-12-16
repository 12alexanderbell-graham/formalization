import Mathlib

/-!
# The chart lemma for O175 readers B and C

Variables: `Sum.inl i` (the `n` solved coordinates), `Sum.inr (Sum.inl ())` (the free coordinate `t`),
`Sum.inr (Sum.inr ())` (`y`, the inverse of the minor). Relations are indexed by `Fin n ⊕ Unit`:
`Sum.inl i ↦ f i` and `Sum.inr () ↦ y * minor - 1`. The ideal is literally `Ideal.span (Set.range rels)`
(`chartIdeal_eq` shows it is the span of `range f ∪ {y * minor - 1}` as in the brief).
Hypothesis on `f`: `y` does not occur in any `f i`.

We build a submersive presentation (map = solved coordinates and `y`); its Jacobian determinant is
`minor * minor`, a unit in the quotient. Hence standard smooth of relative dimension `(n+2) - (n+1) = 1`.
-/

namespace TargetO.CurveChart

open MvPolynomial

variable {K : Type} [Field K] (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K)

/-- The `y` variable. -/
abbrev yv : Fin n ⊕ Unit ⊕ Unit := Sum.inr (Sum.inr ())

/-- The `n × n` minor of the Jacobian of `f` with respect to the solved coordinates. -/
noncomputable def minor : MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K :=
  (Matrix.of fun i j : Fin n => pderiv (Sum.inl j) (f i)).det

/-- The relations: `f i` and `y * minor - 1`. -/
noncomputable def rels : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K :=
  Sum.elim f (fun _ => X (yv n) * minor n f - 1)

noncomputable abbrev chartIdeal : Ideal (MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K) :=
  Ideal.span (Set.range (rels n f))

lemma chartIdeal_eq :
    chartIdeal n f = Ideal.span (Set.range f ∪ {X (Sum.inr (Sum.inr ())) * minor n f - 1}) := by
  simp only [chartIdeal, rels, Set.Sum.elim_range]
  congr 2
  ext x
  simp

abbrev Chart := MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K ⧸ chartIdeal n f

/-- The coordinates the presentation solves for: the `n` solved coordinates and `y`. -/
def solved : Fin n ⊕ Unit → Fin n ⊕ Unit ⊕ Unit := Sum.elim Sum.inl (fun _ => yv n)

lemma solved_injective : Function.Injective (solved n) := by
  rintro (a|a) (b|b) h <;> simp_all [solved]

/-- The embedding of the `y`-free variables. -/
def emb : Fin n ⊕ Unit → Fin n ⊕ Unit ⊕ Unit := Sum.elim Sum.inl (fun _ => Sum.inr (Sum.inl ()))

lemma emb_injective : Function.Injective (emb n) := by
  rintro (a|a) (b|b) h <;> simp_all [emb]

noncomputable def preP :
    Algebra.PreSubmersivePresentation K (Chart n f) (Fin n ⊕ Unit ⊕ Unit) (Fin n ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := rels n f) (solved n) (solved_injective n)

variable {n f}

lemma pderiv_y_rename (p : MvPolynomial (Fin n ⊕ Unit) K) :
    pderiv (yv n) (rename (emb n) p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  rcases a with a | a <;> simp [emb] at ha

lemma pderiv_y_minor (hf : ∀ i, yv n ∉ (f i).vars) : pderiv (yv n) (minor n f) = 0 := by
  have hg : ∀ i, ∃ q : MvPolynomial (Fin n ⊕ Unit) K, rename (emb n) q = f i := by
    intro i
    classical
    apply exists_rename_eq_of_vars_subset_range _ _ (emb_injective n)
    intro v hv
    rcases v with v | v | v
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr (), rfl⟩
    · exact absurd hv (hf i)
  choose g hg using hg
  have : minor n f = rename (emb n)
      (Matrix.of fun i j : Fin n => pderiv (Sum.inl j) (g i)).det := by
    rw [AlgHom.map_det]
    unfold minor
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply]
    rw [← hg i]
    exact (pderiv_rename (emb_injective n) (Sum.inl j) (g i))
  rw [this, pderiv_y_rename]

lemma jac_apply (i j : Fin n ⊕ Unit) :
    (preP n f).jacobiMatrix i j = pderiv (solved n i) (rels n f j) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

lemma jacobiMatrix_eq (hf : ∀ i, yv n ∉ (f i).vars) :
    (preP n f).jacobiMatrix = Matrix.fromBlocks
      (Matrix.of fun i j : Fin n => pderiv (Sum.inl i) (f j))
      (Matrix.of fun i (_ : Unit) => pderiv (Sum.inl i) (X (yv n) * minor n f - 1))
      0 (Matrix.of fun _ _ => minor n f) := by
  refine Matrix.ext ?_
  rintro (i|i) (j|j)
  · simp [jac_apply, rels, solved]
  · simp [jac_apply, rels, solved]
  · simp [jac_apply, rels, solved,
      pderiv_eq_zero_of_notMem_vars (hf j)]
  · simp [jac_apply, rels, solved,
      pderiv_y_minor hf]

lemma jacobiMatrix_det (hf : ∀ i, yv n ∉ (f i).vars) :
    (preP n f).jacobiMatrix.det = minor n f * minor n f := by
  rw [jacobiMatrix_eq hf, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun _ _ => minor n f)]
  congr 1
  rw [minor, ← Matrix.det_transpose]
  rfl

lemma y_mul_minor :
    (Ideal.Quotient.mk (chartIdeal n f) (X (yv n))) *
      Ideal.Quotient.mk (chartIdeal n f) (minor n f) = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (chartIdeal n f)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

lemma jacobian_isUnit (hf : ∀ i, yv n ∉ (f i).vars) : IsUnit (preP n f).jacobian := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, jacobiMatrix_det hf, map_mul]
  have h : IsUnit (Ideal.Quotient.mk (chartIdeal n f) (minor n f)) :=
    isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact y_mul_minor⟩
  exact h.mul h

noncomputable def chartPresentation (hf : ∀ i, yv n ∉ (f i).vars) :
    Algebra.SubmersivePresentation K (Chart n f) (Fin n ⊕ Unit ⊕ Unit) (Fin n ⊕ Unit) where
  __ := preP n f
  jacobian_isUnit := jacobian_isUnit hf

lemma chartPresentation_dimension (hf : ∀ i, yv n ∉ (f i).vars) :
    (chartPresentation hf).dimension = 1 := by
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit]
  omega

theorem chart_isStandardSmoothOfRelativeDimension (hf : ∀ i, yv n ∉ (f i).vars) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 K (Chart n f) :=
  (chartPresentation hf).isStandardSmoothOfRelativeDimension (chartPresentation_dimension hf)

theorem chart_smooth (hf : ∀ i, yv n ∉ (f i).vars) : Algebra.Smooth K (Chart n f) := by
  have := chart_isStandardSmoothOfRelativeDimension hf
  have : Algebra.IsStandardSmooth K (Chart n f) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  infer_instance

theorem chart_rank (hf : ∀ i, yv n ∉ (f i).vars) (P : PrimeSpectrum (Chart n f)) :
    Module.rankAtStalk (R := Chart n f) Ω[Chart n f⁄K] P = 1 := by
  have := chart_isStandardSmoothOfRelativeDimension hf
  have : Algebra.IsStandardSmooth K (Chart n f) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have : Nontrivial (Chart n f) := by
    refine ⟨⟨0, 1, fun h => P.isPrime.ne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one]
    rw [← h]
    exact P.asIdeal.zero_mem
  rw [Module.rankAtStalk_eq_finrank_of_free]
  have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := K) (S := Chart n f) 1
  simp only [Pi.natCast_apply]
  exact_mod_cast Module.finrank_eq_of_rank_eq (by exact_mod_cast h)

end TargetO.CurveChart
