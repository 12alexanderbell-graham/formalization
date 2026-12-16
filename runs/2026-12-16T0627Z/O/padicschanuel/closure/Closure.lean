import Mathlib
import Readings.PSchA
import Readings.PSchB
import Readings.PSchC
import ComparatorChallenges.PadicSchanuel

/-!
# Closures for round 5 (family 382): the full p-adic Schanuel theorem

`frozen ⇔ reading` for `reading_trdeg` and `reading_rank` of readers A, B, C; `frozen ⇒ reading`
for `reading_lindemann` (A, B, C) through `algIndep_of_trdeg`. The only bridges:
Mathlib's `NormedSpace.exp` on `ℂ_[p]` is, at every point, the tsum each reader wrote
(`exp_eq_A/B/C`, from `NormedSpace.exp_eq_tsum_rat`: the summands agree pointwise, so the tsums agree
whether or not the series is summable), and each reader's disc is the frozen
`‖z‖ < PadicComplex.expRadius p` (`memD_A/B/C`). Everything else (rational rank, the field
`ℚ(z, Ez)`, the Kähler form ω) is the frozen definition verbatim.
-/

open IntermediateField in
/-- In a field `Ω`, let `K = ℚ(S ∪ range e)` with every element of `S` algebraic over `ℚ`. If
`trdeg_ℚ K ≥ n` then `e : Fin n → Ω` is algebraically independent over `ℚ`. -/
theorem TargetO.PSch.algIndep_of_trdeg {Ω : Type*} [Field Ω] [CharZero Ω] {n : ℕ} (S : Set Ω) (e : Fin n → Ω)
    (hS : ∀ s ∈ S, IsAlgebraic ℚ s)
    (ht : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (S ∪ Set.range e))) :
    AlgebraicIndependent ℚ e := by
  set K := IntermediateField.adjoin ℚ (S ∪ Set.range e) with hK
  let x : Fin n → K := fun i => ⟨e i, subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)⟩
  let xs : Set K := Subtype.val ⁻¹' S
  set L' := IntermediateField.adjoin ℚ (Set.range x)
  -- K is generated over ℚ by `range x ∪ xs`
  have hgen : IntermediateField.adjoin ℚ (Set.range x ∪ xs) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [lift_adjoin, lift_top, Set.image_union]
    have h1 : Subtype.val '' Set.range x = Set.range e := by
      ext y; simp [x]
    have h2 : Subtype.val '' xs = S := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hy; exact ⟨⟨y, subset_adjoin _ _ (Or.inl hy)⟩, hy, rfl⟩
    rw [h1, h2, Set.union_comm]
  have hT : IntermediateField.adjoin L' xs = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [restrictScalars_adjoin, restrictScalars_top, eq_top_iff, ← hgen]
    apply adjoin_le_iff.mpr
    rintro w (⟨i, rfl⟩ | hw)
    · exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ ⟨i, rfl⟩))
    · exact subset_adjoin _ _ (Or.inr hw)
  have halgT : Algebra.IsAlgebraic L' (IntermediateField.adjoin L' xs) := by
    apply isAlgebraic_adjoin
    intro w hw
    have hw' : IsAlgebraic ℚ w := by
      have := hS w.1 hw
      exact (isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).mp (by simpa using this)
    exact (hw'.isIntegral).tower_top
  have halgK : Algebra.IsAlgebraic L' K := by
    rw [hT] at halgT
    exact (IntermediateField.topEquiv (F := L') (E := K)).isAlgebraic
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K :=
    (isAlgebraic_adjoin_iff_top (F := ℚ) (s := Set.range x) (S := K)).mp halgK
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := ℚ) x
    (by simpa [Cardinal.mk_fin] using ht)
  have hx := hb.1
  have := hx.map' (f := K.val) Subtype.val_injective
  exact this

open PadicComplex NormedSpace

namespace TargetO.PSch

variable {p : ℕ} [Fact p.Prime]

theorem exp_eq_tsum (z : ℂ_[p]) : NormedSpace.exp z = ∑' j : ℕ, z ^ j / (j.factorial : ℂ_[p]) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  refine tsum_congr fun j => ?_
  rw [Rat.smul_def, div_eq_inv_mul]; push_cast; rfl

theorem exp_eq_A (z : ℂ_[p]) : NormedSpace.exp z = ReaderPSchA.expP p z := by
  rw [exp_eq_tsum]; unfold ReaderPSchA.expP; congr 1; funext j; rw [div_eq_inv_mul]

theorem exp_eq_B (z : ℂ_[p]) : NormedSpace.exp z = ReaderPSchB.E p z := by
  rw [exp_eq_tsum]; rfl

theorem exp_eq_C (z : ℂ_[p]) : NormedSpace.exp z = ReaderPSchC.expP p z := by
  rw [exp_eq_tsum]; rfl

omit [Fact p.Prime] in
theorem radius_eq : PadicComplex.expRadius p = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  unfold PadicComplex.expRadius; rw [neg_div]

theorem memD_A (z : ℂ_[p]) : z ∈ ReaderPSchA.Dp p ↔ ‖z‖ < PadicComplex.expRadius p := by
  show ‖z‖ < _ ↔ _; unfold PadicComplex.expRadius; rfl

theorem memD_B (z : ℂ_[p]) : z ∈ ReaderPSchB.D p ↔ ‖z‖ < PadicComplex.expRadius p := by
  show ‖z‖ < _ ↔ _; rw [radius_eq]

theorem memD_C (z : ℂ_[p]) : z ∈ ReaderPSchC.Dp p ↔ ‖z‖ < PadicComplex.expRadius p := by
  show ‖z‖ < _ ↔ _; rw [radius_eq]

open OAI.NumberTheory.Transcendence.PadicSchanuel

theorem field_A {n : ℕ} (z : Fin n → ℂ_[p]) :
    ReaderPSchA.fieldZEz p z = IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (NormedSpace.exp ∘ z)) := by
  unfold ReaderPSchA.fieldZEz; congr 3; funext i; exact (exp_eq_A (z i)).symm

theorem field_B {n : ℕ} (z : Fin n → ℂ_[p]) :
    ReaderPSchB.fieldZE p z = IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (NormedSpace.exp ∘ z)) := by
  unfold ReaderPSchB.fieldZE; congr 3; funext i; exact (exp_eq_B (z i)).symm

theorem field_C {n : ℕ} (z : Fin n → ℂ_[p]) :
    ReaderPSchC.fieldZEz p z = IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (NormedSpace.exp ∘ z)) := by
  unfold ReaderPSchC.fieldZEz; congr 3; funext i; exact (exp_eq_C (z i)).symm

theorem omega_A (u : ℂ_[p]) : ReaderPSchA.omega p u = discrepancy u := by
  unfold ReaderPSchA.omega discrepancy ReaderPSchA.d; rw [exp_eq_A]

theorem omega_B (u : ℂ_[p]) : ReaderPSchB.omega p u = discrepancy u := by
  unfold ReaderPSchB.omega discrepancy; rw [exp_eq_B]

theorem omega_C (u : ℂ_[p]) : ReaderPSchC.omegaForm p u = discrepancy u := by
  unfold ReaderPSchC.omegaForm discrepancy; rw [exp_eq_C]

/-! ## Claim 1, trdeg, both directions -/

theorem trdeg_closes_A (h : type_of% @trdeg_ge_rationalRank) : type_of% @ReaderPSchA.reading_trdeg := by
  intro p _ n z hz
  rw [field_A]; exact h p n z fun i => (memD_A (z i)).1 (hz i)

theorem trdeg_of_A (h : type_of% @ReaderPSchA.reading_trdeg) : type_of% @trdeg_ge_rationalRank := by
  intro p _ n z hz
  have := h p n z fun i => (memD_A (z i)).2 (hz i)
  rwa [field_A] at this

theorem trdeg_closes_B (h : type_of% @trdeg_ge_rationalRank) : type_of% @ReaderPSchB.reading_trdeg := by
  intro p _ n z hz
  rw [field_B]; exact h p n z fun i => (memD_B (z i)).1 (hz i)

theorem trdeg_of_B (h : type_of% @ReaderPSchB.reading_trdeg) : type_of% @trdeg_ge_rationalRank := by
  intro p _ n z hz
  have := h p n z fun i => (memD_B (z i)).2 (hz i)
  rwa [field_B] at this

theorem trdeg_closes_C (h : type_of% @trdeg_ge_rationalRank) : type_of% @ReaderPSchC.reading_trdeg := by
  intro p _ n z hz
  rw [field_C]; exact h p n z fun i => (memD_C (z i)).1 (hz i)

theorem trdeg_of_C (h : type_of% @ReaderPSchC.reading_trdeg) : type_of% @trdeg_ge_rationalRank := by
  intro p _ n z hz
  have := h p n z fun i => (memD_C (z i)).2 (hz i)
  rwa [field_C] at this

/-! ## Claim 2, rank of the discrepancies, both directions -/

theorem rank_closes_A (h : type_of% @finrank_span_discrepancy) : type_of% @ReaderPSchA.reading_rank := by
  intro p _ n z hz
  have e : (fun i => _) = discrepancy ∘ z := funext fun i => omega_A (z i)
  rw [e]; exact h p n z fun i => (memD_A (z i)).1 (hz i)

theorem rank_of_A (h : type_of% @ReaderPSchA.reading_rank) : type_of% @finrank_span_discrepancy := by
  intro p _ n z hz
  have := h p n z fun i => (memD_A (z i)).2 (hz i)
  have e : (fun i => _) = discrepancy ∘ z := funext fun i => omega_A (z i)
  rwa [e] at this

theorem rank_closes_B (h : type_of% @finrank_span_discrepancy) : type_of% @ReaderPSchB.reading_rank := by
  intro p _ n z hz
  have e : (fun i => _) = discrepancy ∘ z := funext fun i => omega_B (z i)
  rw [e]; exact h p n z fun i => (memD_B (z i)).1 (hz i)

theorem rank_of_B (h : type_of% @ReaderPSchB.reading_rank) : type_of% @finrank_span_discrepancy := by
  intro p _ n z hz
  have := h p n z fun i => (memD_B (z i)).2 (hz i)
  have e : (fun i => _) = discrepancy ∘ z := funext fun i => omega_B (z i)
  rwa [e] at this

theorem rank_closes_C (h : type_of% @finrank_span_discrepancy) : type_of% @ReaderPSchC.reading_rank := by
  intro p _ n z hz
  have e : (fun i => _) = discrepancy ∘ z := funext fun i => omega_C (z i)
  rw [e]; exact h p n z fun i => (memD_C (z i)).1 (hz i)

theorem rank_of_C (h : type_of% @ReaderPSchC.reading_rank) : type_of% @finrank_span_discrepancy := by
  intro p _ n z hz
  have := h p n z fun i => (memD_C (z i)).2 (hz i)
  have e : (fun i => _) = discrepancy ∘ z := funext fun i => omega_C (z i)
  rwa [e] at this

/-! ## Claim 3, p-adic Lindemann–Weierstrass: frozen trdeg ⇒ reading (one direction; the reading is a
special case: algebraic `z` contribute nothing to the transcendence degree, `algIndep_of_trdeg`) -/

theorem lindemann_core (h : type_of% @trdeg_ge_rationalRank) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (z : Fin n → ℂ_[p]) (hz : ∀ i, ‖z i‖ < PadicComplex.expRadius p)
    (halg : ∀ i, IsAlgebraic ℚ (z i)) (hind : LinearIndependent ℚ z) :
    AlgebraicIndependent ℚ (NormedSpace.exp ∘ z) := by
  have hr : rationalRank z = n := by
    unfold rationalRank; rw [finrank_span_eq_card hind, Fintype.card_fin]
  have ht := h p n z hz
  rw [hr] at ht
  exact algIndep_of_trdeg (Set.range z) (NormedSpace.exp ∘ z) (by rintro _ ⟨i, rfl⟩; exact halg i) ht

theorem lindemann_closes_A (h : type_of% @trdeg_ge_rationalRank) :
    type_of% @ReaderPSchA.reading_lindemann := by
  intro p _ n z hz halg hind
  have key := lindemann_core h p n z (fun i => (memD_A (z i)).1 (hz i)) halg hind
  have e : (fun i => ReaderPSchA.expP p (z i)) = NormedSpace.exp ∘ z := funext fun i => (exp_eq_A (z i)).symm
  rw [e]; exact key

theorem lindemann_closes_B (h : type_of% @trdeg_ge_rationalRank) :
    type_of% @ReaderPSchB.reading_lindemann := by
  intro p _ n z hz halg hind
  have key := lindemann_core h p n z (fun i => (memD_B (z i)).1 (hz i)) halg hind
  have e : (fun i => ReaderPSchB.E p (z i)) = NormedSpace.exp ∘ z := funext fun i => (exp_eq_B (z i)).symm
  rw [e]; exact key

theorem lindemann_closes_C (h : type_of% @trdeg_ge_rationalRank) :
    type_of% @ReaderPSchC.reading_lindemann := by
  intro p _ n z hz halg hind
  have key := lindemann_core h p n z (fun i => (memD_C (z i)).1 (hz i)) halg hind
  have e : (fun i => ReaderPSchC.expP p (z i)) = NormedSpace.exp ∘ z := funext fun i => (exp_eq_C (z i)).symm
  rw [e]; exact key

end TargetO.PSch

#print axioms TargetO.PSch.trdeg_closes_A
#print axioms TargetO.PSch.trdeg_closes_B
#print axioms TargetO.PSch.trdeg_closes_C
#print axioms TargetO.PSch.trdeg_of_A
#print axioms TargetO.PSch.trdeg_of_B
#print axioms TargetO.PSch.trdeg_of_C
#print axioms TargetO.PSch.rank_closes_A
#print axioms TargetO.PSch.rank_closes_B
#print axioms TargetO.PSch.rank_closes_C
#print axioms TargetO.PSch.rank_of_A
#print axioms TargetO.PSch.rank_of_B
#print axioms TargetO.PSch.rank_of_C
#print axioms TargetO.PSch.lindemann_closes_A
#print axioms TargetO.PSch.lindemann_closes_B
#print axioms TargetO.PSch.lindemann_closes_C
