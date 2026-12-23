import OAI.NumberTheory.ShaFiniteness
import Closure.ShaDecB

/-!
# O176 ShaFiniteness, reader B closed UNCONDITIONALLY from OpenAI's internal theorem (run 2026-12-23T0427Z)

Reader B (Sonnet, `runs/2026-12-23T0027Z/O/sha/B/reading.lean`) wrote Ш(E/ℚ) with the textbook local condition:
a class with one representative cocycle `c : G_ℚ → E(ℚ̄)` (locally constant, `Quot` of `cobRel`) whose restriction
`τ ↦ ι(c(res τ))` is a coboundary in `E(L̄)` at `L = ℝ` and every `L = ℚ_[p]`, with `ι = IsAlgClosed.lift`.
OpenAI's `OAI.NumberTheory.ShaFiniteness.main : MainStatement` proves finiteness of its internal `Sha E`, the kernel
of `Galois.localization` with the same textbook local condition (local points `E(K̄_v)`), standard axioms.

This module maps reader B's `Sha E` injectively into OpenAI's `Sha E` (same cocycles; reader B's `emb L` is OpenAI's
`Galois.embedding L` definitionally at `ℝ` and `ℚ_[p]`, checked by `rfl` in run 2026-12-23T0427Z's probe; reader B's
restriction is OpenAI's `resG` by `Galois.resG_spec` and `ReaderShaB.emb_res`), so reader B's claim follows from
`main` with no bridge (`LocalInj` is not needed).

Run 2026-12-23T0227Z's record said reader B's local points are not definitionally OpenAI's (another `ℚ`-algebra
structure on `ℚ̄_v`); at `ℝ` and `ℚ_[p]` they are (`example : ReaderShaB.Pts E ℝ = Galois.Points E (AlgebraicClosure ℝ)
:= rfl` elaborates), so no transport of points is needed.
-/

namespace ShaMainB
open OAI.NumberTheory.ShaFiniteness ReaderShaB WeierstrassCurve
open scoped Classical
noncomputable section

variable (E : WeierstrassCurve ℚ)

lemma mem_cocycles (c : Z1 E) : (c.1 : Gal(Qbar/ℚ) → Galois.Points E Qbar) ∈ Galois.cocycles E ℚ Qbar :=
  ⟨c.2.2, fun σ τ => c.2.1 σ τ⟩

/-- The class of reader B's cocycle in OpenAI's `H¹`. -/
def cls (c : Z1 E) : Galois.H1 E ℚ Qbar := QuotientAddGroup.mk ⟨c.1, mem_cocycles E c⟩

/-- Reader B's restriction is OpenAI's `resG` for OpenAI's embedding. -/
lemma resG_eq_real (σ : Field.absoluteGaloisGroup ℝ) :
    Galois.resG ℝ (Galois.embedding ℝ) σ = res ℝ σ := by
  apply AlgEquiv.ext
  intro x
  apply (emb ℝ).injective
  exact (Galois.resG_spec ℝ (Galois.embedding ℝ) σ x).trans (emb_res ℝ σ x).symm

lemma resG_eq_padic (p : ℕ) [Fact p.Prime] (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    Galois.resG ℚ_[p] (Galois.embedding ℚ_[p]) σ = res ℚ_[p] σ := by
  apply AlgEquiv.ext
  intro x
  apply (emb ℚ_[p]).injective
  exact (Galois.resG_spec ℚ_[p] (Galois.embedding ℚ_[p]) σ x).trans (emb_res ℚ_[p] σ x).symm

/-- OpenAI's local condition at `ℝ` on reader B's cocycle is reader B's `LocTriv ℝ`. -/
lemma loc_iff_real (c : Z1 E) :
    Galois.res E ℝ (Galois.embedding ℝ) (cls E c) = 0 ↔ LocTriv ℝ E c := by
  rw [cls, Galois.res, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, fun τ => ?_⟩
    have := congrArg (fun d : Galois.cocycles E ℝ (AlgebraicClosure ℝ) => d.1 τ) hP
    show Affine.Point.map (emb ℝ) (c.1 (res ℝ τ)) = _
    rw [← resG_eq_real]
    exact this.symm
  · rintro ⟨P, hP⟩
    refine ⟨P, Subtype.ext (funext fun τ => ?_)⟩
    have h2 := hP τ
    rw [← resG_eq_real τ] at h2
    exact h2.symm

/-- OpenAI's local condition at `ℚ_[p]` on reader B's cocycle is reader B's `LocTriv ℚ_[p]`. -/
lemma loc_iff_padic (p : ℕ) [Fact p.Prime] (c : Z1 E) :
    Galois.res E ℚ_[p] (Galois.embedding ℚ_[p]) (cls E c) = 0 ↔ LocTriv ℚ_[p] E c := by
  rw [cls, Galois.res, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, fun τ => ?_⟩
    have := congrArg (fun d : Galois.cocycles E ℚ_[p] (AlgebraicClosure ℚ_[p]) => d.1 τ) hP
    show Affine.Point.map (emb ℚ_[p]) (c.1 (res ℚ_[p] τ)) = _
    rw [← resG_eq_padic]
    exact this.symm
  · rintro ⟨P, hP⟩
    refine ⟨P, Subtype.ext (funext fun τ => ?_)⟩
    have h2 := hP τ
    rw [← resG_eq_padic p τ] at h2
    exact h2.symm

/-- Reader B's `Sha E` into OpenAI's internal `Sha E`. -/
def toMain (x : ReaderShaB.Sha E) : OAI.NumberTheory.ShaFiniteness.Sha E :=
  ⟨cls E (Classical.choose x.2), by
    have hc := Classical.choose_spec x.2
    show Galois.localization E _ = 0
    simp only [Galois.localization, AddMonoidHom.prod_apply, Prod.mk_eq_zero]
    refine ⟨(loc_iff_real E _).2 hc.2.1, funext fun p => ?_⟩
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    exact (loc_iff_padic E p _).2 (hc.2.2 p)⟩

lemma toMain_injective : Function.Injective (toMain E) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [toMain, cls] at h
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range] at h
  obtain ⟨P, hP⟩ := h
  apply Subtype.ext
  rw [← (Classical.choose_spec x.2).1, ← (Classical.choose_spec y.2).1]
  apply Quot.sound
  have key : ∀ (σ : Field.absoluteGaloisGroup ℚ) (a b Q : Pts E ℚ), act E ℚ σ Q - Q = -a + b →
      a = b + (act E ℚ σ (-Q) - -Q) := by
    intro σ a b Q h
    have hneg : act E ℚ σ (-Q) - -Q = -(act E ℚ σ Q - Q) := by simp only [act, map_neg]; abel
    rw [hneg, h]; abel
  refine ⟨-P, fun σ => key σ _ _ P ?_⟩
  have e := congrArg (fun d : Galois.cocycles E ℚ Qbar => d.1 σ) hP
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at e
  exact e

/-- **Reader B's claim, closed from OpenAI's library (`OAI.NumberTheory.ShaFiniteness.main`), no bridge.** -/
theorem readerB_of_main : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (ReaderShaB.Sha E) := fun E hE =>
  haveI := main E hE
  Finite.of_injective _ (toMain_injective E)

/-- The same, with exactly the type of reader B's claim. -/
theorem readerB_claim : type_of% @ReaderShaB.reading_sha_finite := readerB_of_main

end
end ShaMainB

#print axioms ShaMainB.readerB_of_main
#print axioms ShaMainB.readerB_claim
