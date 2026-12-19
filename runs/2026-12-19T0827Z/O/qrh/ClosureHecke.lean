import Mathlib
import Readings.QRH
import Closure.QRHHeckeCore

/-! # Target O, O1 (quasi-RH): closures of the three blind readers' Hecke claims (run 2026-12-19T0827Z)

Frozen statement taken with `type_of%`, never retyped: `OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re`
(this module imports OpenAI's library, which restates the challenge's names; the replay checks the two agree).
Each reader's character satisfies `IdealChar` (`Closure.QRHHeckeCore`), so the frozen statement gives each reader's
`ReadingHecke` at 7/8 and, a fortiori, at 11/12.

The readers' headline theorems `reading_sep30`/`reading_oct5` are conjunctions of the Hecke, Dirichlet and ζ readings,
whose frozen statements are three different challenges (three replay lines). Here they are proved from the frozen Hecke
statement and the reader's own Dirichlet and ζ readings; those readings are proved equivalent to (or implied by) their
frozen statements on the lines O-qrh-dirichlet and O-qrh-zeta (`runs/2026-11-27T0628Z/O/qrh/closure/`). The coverage
gate therefore reports these conjunctions CONDITIONAL on this line; the composition across lines is the sentence above. -/

open OAI.SevenEighths.HeckeFamily

noncomputable section

namespace TargetO.QRHHecke

/-! ## Reader C -/

theorem idealChar_C {f : Ideal O} {η : Ideal O → ℂ} (h : ReaderC.QRHReadingC.IsHeckeChar f η) :
    IdealChar f η where
  zero I _ hI := h.zero_of_not_coprime I hI
  top := h.map_top
  mul a b _ _ _ _ := by rw [← Ideal.span_singleton_mul_span_singleton]; exact h.mul _ _
  ray a b ha hb hca hcb hab := h.ray_trivial _ _ a b hca hcb ha hb hca hcb hab (mul_comm _ _)

theorem principal_C {f : Ideal O} {η : Ideal O → ℂ} (h : ReaderC.QRHReadingC.IsHeckeChar f η)
    (hp : ∀ I : Ideal O, I ≠ ⊥ → I ⊔ f = ⊤ → η I = 1) : ReaderC.QRHReadingC.IsPrincipalHecke f η := by
  intro I hI
  by_cases h0 : I = ⊥
  · subst h0
    obtain ⟨n, hn, hpow⟩ := h.finite_order
    have h1 := hpow ⊥ hI
    have h2 : η ⊥ = η ⊥ * η ⊥ := by rw [← h.mul, Ideal.mul_bot]
    have hne : η ⊥ ≠ 0 := by intro h0; rw [h0, zero_pow hn.ne'] at h1; exact zero_ne_one h1
    have h3 : η ⊥ * η ⊥ = η ⊥ * 1 := by rw [mul_one]; exact h2.symm
    exact mul_left_cancel₀ hne h3
  · exact hp I h0 hI

theorem hecke_C (σ₀ : ℝ) (hσ : 7 / 8 ≤ σ₀) (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re) :
    ReaderC.QRHReadingC.ReadingHecke σ₀ := by
  intro f hf η hη L hL hcont hser s hs h1
  refine reading_of_frozen hfrozen (idealChar_C hη) hf hL (fun s hs => ?_) (by linarith)
    (fun h => ⟨fun hp => h1 h (principal_C hη hp), hcont (h1 h)⟩)
  convert hser s hs using 2 with I
  rw [Complex.cpow_neg, div_eq_mul_inv]

theorem sep30_C (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : ReaderC.QRHReadingC.ReadingDirichlet (7 / 8)) (hz : ReaderC.QRHReadingC.ReadingZeta (7 / 8)) :
    type_of% @ReaderC.QRHReadingC.reading_sep30 :=
  ⟨hecke_C _ le_rfl hfrozen, hd, hz⟩

theorem oct5_C (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : ReaderC.QRHReadingC.ReadingDirichletPrim (11 / 12)) (hz : ReaderC.QRHReadingC.ReadingZeta (11 / 12)) :
    type_of% @ReaderC.QRHReadingC.reading_oct5 :=
  ⟨hecke_C _ (by norm_num) hfrozen, hd, hz⟩

/-! ## Reader B (claims `F 1 ≠ 0` whenever `F` is continuous at 1: for the principal character no such `F` exists,
`not_continuousAt_principal`) -/

theorem idealChar_B {f : Ideal O} (η : ReaderB.HeckeChar f) : IdealChar f η.toFun where
  zero I hI hc := η.eq_zero_of_not_coprime I hI hc
  top := η.map_one
  mul a b ha hb _ _ := by
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact η.map_mul _ _ (by simpa using ha) (by simpa using hb)
  ray a b ha hb hca hcb hab := η.trivial_on_principal a b ha hb hca hcb hab

theorem hecke_B (σ₀ : ℝ) (hσ : 7 / 8 ≤ σ₀) (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re) :
    ReaderB.ReadingHecke σ₀ := by
  intro f hf η F hF hser s hs h1
  have hser' := fun s hs => hser s hs
  refine reading_of_frozen hfrozen (idealChar_B η) hf hF hser' (by linarith) (fun h => ?_)
  have hc : ContinuousAt F 1 := by
    rcases h1 with h1 | h1
    · exact absurd h h1
    · exact h1
  exact ⟨fun hp => not_continuousAt_principal (idealChar_B η) hf hF hser' hp hc, hc⟩

theorem sep30_B (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : ReaderB.ReadingDirichlet (7 / 8)) (hz : ReaderB.ReadingZeta (7 / 8)) :
    type_of% @ReaderB.reading_sep30 :=
  ⟨hecke_B _ le_rfl hfrozen, hd, hz⟩

theorem oct5_B (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : ReaderB.ReadingDirichletPrim (11 / 12)) (hz : ReaderB.ReadingZeta (11 / 12)) :
    type_of% @ReaderB.reading_oct5 :=
  ⟨hecke_B _ (by norm_num) hfrozen, hd, hz⟩

/-! ## Reader A (ray class group `I^𝔣 / P^𝔣_1` as a quotient of the Grothendieck group of coprime ideals) -/

section ReaderA
open ReaderA.QRHReadingA

variable {𝔣 : Ideal O}

theorem mem_coprimeIdeals_iff {I : Ideal O} : I ∈ coprimeIdeals 𝔣 ↔ I ≠ ⊥ ∧ I ⊔ 𝔣 = ⊤ := by
  show I ≠ ⊥ ∧ IsCoprime I 𝔣 ↔ _
  rw [Ideal.isCoprime_iff_sup_eq]

theorem extZero_of_mem (η : HeckeChar 𝔣) {I : Ideal O} (h : I ∈ coprimeIdeals 𝔣) :
    η.extZero I = ((η (rayClass ⟨I, h⟩) : ℂˣ) : ℂ) := by
  unfold HeckeChar.extZero; rw [dif_pos h]

theorem rayClass_mul (x y : coprimeIdeals 𝔣) : rayClass (x * y) = rayClass x * rayClass y := by
  unfold rayClass; rw [map_mul, QuotientGroup.mk_mul]

theorem span_mem {a : O} (ha : a ≠ 0) (hc : Ideal.span {a} ⊔ 𝔣 = ⊤) : Ideal.span {a} ∈ coprimeIdeals 𝔣 :=
  mem_coprimeIdeals_iff.mpr ⟨by simpa using ha, hc⟩

theorem rayClass_eq (h𝔣 : 𝔣 ≠ ⊥) {a b : O} (ha : Ideal.span {a} ∈ coprimeIdeals 𝔣)
    (hb : Ideal.span {b} ∈ coprimeIdeals 𝔣) (hab : a - b ∈ 𝔣) :
    rayClass ⟨_, ha⟩ = rayClass ⟨_, hb⟩ := by
  have hbu : IsUnit (Ideal.Quotient.mk 𝔣 b) := (isUnit_mk_iff b).mpr (mem_coprimeIdeals_iff.mp hb).2
  set w := lift h𝔣 (↑hbu.unit⁻¹ : O ⧸ 𝔣)
  have hmw : Ideal.Quotient.mk 𝔣 w = ↑hbu.unit⁻¹ := mk_lift h𝔣 _
  have hbw : Ideal.Quotient.mk 𝔣 (b * w) = 1 := by rw [map_mul, hmw]; exact hbu.mul_val_inv
  have hab' : Ideal.Quotient.mk 𝔣 a = Ideal.Quotient.mk 𝔣 b := Ideal.Quotient.eq.mpr hab
  have haw : Ideal.Quotient.mk 𝔣 (a * w) = 1 := by rw [map_mul, hab', ← map_mul, hbw]
  have hwc : Ideal.span {w} ∈ coprimeIdeals 𝔣 := by
    refine span_mem (lift_ne_zero h𝔣 _) ((isUnit_mk_iff w).mp ?_)
    rw [hmw]; exact Units.isUnit _
  have hA : Ideal.span {a * w} ∈ coprimeIdeals 𝔣 := by
    rw [← Ideal.span_singleton_mul_span_singleton]; exact (coprimeIdeals 𝔣).mul_mem ha hwc
  have hB : Ideal.span {b * w} ∈ coprimeIdeals 𝔣 := by
    rw [← Ideal.span_singleton_mul_span_singleton]; exact (coprimeIdeals 𝔣).mul_mem hb hwc
  have gA : Algebra.GrothendieckGroup.of (⟨_, hA⟩ : coprimeIdeals 𝔣) ∈ rayPrincipal 𝔣 :=
    Subgroup.subset_closure ⟨a * w, hA, by
      rw [← map_one (Ideal.Quotient.mk 𝔣)] at haw; exact Ideal.Quotient.eq.mp haw, rfl⟩
  have gB : Algebra.GrothendieckGroup.of (⟨_, hB⟩ : coprimeIdeals 𝔣) ∈ rayPrincipal 𝔣 :=
    Subgroup.subset_closure ⟨b * w, hB, by
      rw [← map_one (Ideal.Quotient.mk 𝔣)] at hbw; exact Ideal.Quotient.eq.mp hbw, rfl⟩
  have eA : (⟨_, hA⟩ : coprimeIdeals 𝔣) = ⟨_, ha⟩ * ⟨_, hwc⟩ :=
    Subtype.ext (Ideal.span_singleton_mul_span_singleton a w).symm
  have eB : (⟨_, hB⟩ : coprimeIdeals 𝔣) = ⟨_, hb⟩ * ⟨_, hwc⟩ :=
    Subtype.ext (Ideal.span_singleton_mul_span_singleton b w).symm
  rw [eA, map_mul] at gA; rw [eB, map_mul] at gB
  unfold rayClass
  rw [QuotientGroup.eq]
  set X := Algebra.GrothendieckGroup.of (⟨_, ha⟩ : coprimeIdeals 𝔣)
  set Y := Algebra.GrothendieckGroup.of (⟨_, hb⟩ : coprimeIdeals 𝔣)
  set W := Algebra.GrothendieckGroup.of (⟨_, hwc⟩ : coprimeIdeals 𝔣)
  have : X⁻¹ * Y = (X * W)⁻¹ * (Y * W) := by
    rw [mul_inv_rev, mul_comm W⁻¹ X⁻¹, mul_assoc, ← mul_assoc W⁻¹ Y W, mul_comm W⁻¹ Y, mul_assoc Y,
      inv_mul_cancel, mul_one]
  rw [this]
  exact (rayPrincipal 𝔣).mul_mem ((rayPrincipal 𝔣).inv_mem gA) gB

theorem idealChar_A (h𝔣 : 𝔣 ≠ ⊥) (η : HeckeChar 𝔣) : IdealChar 𝔣 η.extZero where
  zero I hI hc := by
    unfold HeckeChar.extZero
    rw [dif_neg (fun h => hc (mem_coprimeIdeals_iff.mp h).2)]
  top := by
    have h : (⊤ : Ideal O) ∈ coprimeIdeals 𝔣 := by rw [← Ideal.one_eq_top]; exact (coprimeIdeals 𝔣).one_mem
    rw [extZero_of_mem η h]
    have e : (⟨⊤, h⟩ : coprimeIdeals 𝔣) = 1 := Subtype.ext Ideal.one_eq_top.symm
    rw [e]; unfold rayClass; rw [map_one, QuotientGroup.mk_one, map_one, Units.val_one]
  mul a b ha hb hca hcb := by
    have hA := span_mem (𝔣 := 𝔣) ha hca; have hB := span_mem (𝔣 := 𝔣) hb hcb
    have hAB : Ideal.span {a * b} ∈ coprimeIdeals 𝔣 := by
      rw [← Ideal.span_singleton_mul_span_singleton]; exact (coprimeIdeals 𝔣).mul_mem hA hB
    rw [extZero_of_mem η hAB, extZero_of_mem η hA, extZero_of_mem η hB]
    have e : (⟨_, hAB⟩ : coprimeIdeals 𝔣) = ⟨_, hA⟩ * ⟨_, hB⟩ :=
      Subtype.ext (Ideal.span_singleton_mul_span_singleton a b).symm
    rw [e, rayClass_mul, map_mul, Units.val_mul]
  ray a b ha hb hca hcb hab := by
    have hA := span_mem (𝔣 := 𝔣) ha hca; have hB := span_mem (𝔣 := 𝔣) hb hcb
    rw [extZero_of_mem η hA, extZero_of_mem η hB, rayClass_eq h𝔣 hA hB hab]

theorem eq_one_A (η : HeckeChar 𝔣) (hp : ∀ I : Ideal O, I ≠ ⊥ → I ⊔ 𝔣 = ⊤ → η.extZero I = 1) : η = 1 := by
  apply QuotientGroup.monoidHom_ext
  apply Algebra.GrothendieckGroup.lift.symm.injective
  simp only [Algebra.GrothendieckGroup.lift_symm_apply]
  refine MonoidHom.ext fun x => ?_
  have hx := mem_coprimeIdeals_iff.mp x.2
  have := hp x.1 hx.1 hx.2
  rw [extZero_of_mem η x.2] at this
  show η (QuotientGroup.mk' _ (Algebra.GrothendieckGroup.of x)) = 1
  exact Units.ext this

theorem hecke_A (σ₀ : ℝ) (hσ : 7 / 8 ≤ σ₀) (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re) :
    ReadingHecke σ₀ := by
  intro 𝔣 h𝔣 η f hf hdiff hser s hs h1
  refine reading_of_frozen hfrozen (idealChar_A h𝔣 η) h𝔣 hf (fun s hs => hser s hs) (by linarith) (fun h => ?_)
  have hne : η ≠ 1 := fun h' => h1 h' h
  exact ⟨fun hp => hne (eq_one_A η hp), (hdiff hne).continuousAt⟩

theorem sep30_A (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : ReadingDirichlet (7 / 8)) (hz : ReadingZeta (7 / 8)) : type_of% @reading_sep30 :=
  ⟨hecke_A _ le_rfl hfrozen, hd, hz⟩

theorem oct5_A (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    (hd : ReadingDirichletPrim (11 / 12)) (hz : ReadingZeta (11 / 12)) : type_of% @reading_oct5 :=
  ⟨hecke_A _ (by norm_num) hfrozen, hd, hz⟩

end ReaderA

end TargetO.QRHHecke

#print axioms TargetO.QRHHecke.hecke_C
#print axioms TargetO.QRHHecke.sep30_C
#print axioms TargetO.QRHHecke.oct5_C
#print axioms TargetO.QRHHecke.hecke_B
#print axioms TargetO.QRHHecke.sep30_B
#print axioms TargetO.QRHHecke.oct5_B
#print axioms TargetO.QRHHecke.hecke_A
#print axioms TargetO.QRHHecke.sep30_A
#print axioms TargetO.QRHHecke.oct5_A
