import OAI.NumberTheory.ShaFiniteness
import Closure.ShaDecC

/-!
# O176 ShaFiniteness, reader C closed UNCONDITIONALLY from OpenAI's internal theorem (run 2026-12-23T0427Z)

Reader C (Haiku, `runs/2026-12-23T0027Z/O/sha/C/reading.lean`) wrote Ш(E/ℚ) with the textbook local condition (values
in `E(L̄)`), quantified over every embedding: the real embedding `ℚ̄ → ℝ̄` is a pair of instance binders of the claim,
and at each prime the condition must hold for every embedding `ℚ̄ → ℚ̄_p`. OpenAI's
`OAI.NumberTheory.ShaFiniteness.main : MainStatement` proves finiteness of its internal `Sha E` (same textbook local
condition, along its fixed embedding `Galois.embedding K = IsAlgClosed.lift`).

Two pieces:

1. **Embedding independence of OpenAI's local condition** (any field `K` of characteristic 0, any two embeddings
   `i j : ℚ̄ → K̄`): `res_zero_of`. Proof: `i = j ∘ g` for some `g ∈ Gal(ℚ̄/ℚ)` (`AlgHom.restrictNormal'`), so
   `resG i σ = g⁻¹ (resG j σ) g`, and for a cocycle `c`, `i(c(resG i σ)) = j(c(h)) + σ·j(c g) − j(c g)` with
   `h = resG j σ`: a coboundary changes by the coboundary of `j(c g)`.
2. Reader C's local condition for its embedding gives OpenAI's for the same embedding (same cocycles, `decomp` is
   `resG` by `Galois.resG_spec` and `ReaderShaC.decomp_commutes`); at a prime, reader C's condition is used for one
   embedding (OpenAI's).

So reader C's `Sha W` injects into OpenAI's `Sha W` for every real embedding, and reader C's claim follows from `main`
with no bridge.
-/

namespace ShaMainC
open OAI.NumberTheory.ShaFiniteness ReaderShaC WeierstrassCurve
open scoped Classical
noncomputable section

/-! ## 1. OpenAI's local condition does not depend on the embedding -/

section indep
variable (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]

/-- Two embeddings `ℚ̄ → K̄` differ by an automorphism of `ℚ̄`: `i = j ∘ g`. -/
lemma exists_aut (i j : Qbar →ₐ[ℚ] AlgebraicClosure K) : ∃ g : Gal(Qbar/ℚ), ∀ x, i x = j (g x) := by
  letI : Algebra Qbar (AlgebraicClosure K) := j.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ Qbar (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  exact ⟨i.restrictNormal' Qbar, fun x => (AlgHom.restrictNormal_commutes i Qbar x).symm⟩

/-- Restriction along `j ∘ g` is restriction along `j`, conjugated by `g`. -/
lemma resG_conj (i j : Qbar →ₐ[ℚ] AlgebraicClosure K) (g : Gal(Qbar/ℚ)) (hg : ∀ x, i x = j (g x))
    (σ : Gal(AlgebraicClosure K/K)) :
    Galois.resG K i σ = g⁻¹ * Galois.resG K j σ * g := by
  apply AlgEquiv.ext
  intro x
  have h1 : g ((g⁻¹ * Galois.resG K j σ * g) x) = Galois.resG K j σ (g x) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h2 : i (Galois.resG K i σ x) = i ((g⁻¹ * Galois.resG K j σ * g) x) := by
    rw [Galois.resG_spec K i σ x, hg x, hg ((g⁻¹ * Galois.resG K j σ * g) x), h1, Galois.resG_spec]
  exact RingHom.injective i.toRingHom h2

lemma incl_comp (i j : Qbar →ₐ[ℚ] AlgebraicClosure K) (g : Gal(Qbar/ℚ)) (hg : ∀ x, i x = j (g x))
    (Q : Galois.Points E Qbar) : Galois.incl E i Q = Galois.incl E j (Galois.act E g Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · rfl
  · simp only [Galois.incl, Galois.act, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hg x, hg y⟩

/-- **OpenAI's local condition at `K` holds along one embedding iff along any other.** -/
theorem res_zero_of (i j : Qbar →ₐ[ℚ] AlgebraicClosure K) (c : Galois.cocycles E ℚ Qbar)
    (h : Galois.res E K j (QuotientAddGroup.mk c) = 0) : Galois.res E K i (QuotientAddGroup.mk c) = 0 := by
  obtain ⟨g, hg⟩ := exists_aut K i j
  rw [Galois.res, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at h ⊢
  obtain ⟨P, hP⟩ := h
  refine ⟨P + Galois.incl E j (c.1 g), Subtype.ext (funext fun σ => ?_)⟩
  have hPσ : Galois.act E σ P - P = Galois.incl E j (c.1 (Galois.resG K j σ)) :=
    congrArg (fun d : Galois.cocycles E K (AlgebraicClosure K) => d.1 σ) hP
  have hcoc : ∀ a b : Gal(Qbar/ℚ), c.1 (a * b) = c.1 a + Galois.act E a (c.1 b) := c.2.2
  have key : Galois.act E g (c.1 (g⁻¹ * Galois.resG K j σ * g)) =
      c.1 (Galois.resG K j σ) + Galois.act E (Galois.resG K j σ) (c.1 g) - c.1 g := by
    have e1 := hcoc g (g⁻¹ * Galois.resG K j σ * g)
    rw [show g * (g⁻¹ * Galois.resG K j σ * g) = Galois.resG K j σ * g by group, hcoc] at e1
    rw [eq_sub_iff_add_eq, e1]
    abel
  show Galois.act E σ (P + Galois.incl E j (c.1 g)) - (P + Galois.incl E j (c.1 g)) =
    Galois.incl E i (c.1 (Galois.resG K i σ))
  rw [resG_conj K i j g hg σ, incl_comp E K i j g hg, key, map_sub, map_add, map_add, Galois.equivariance, ← hPσ]
  abel

end indep

/-! ## 2. Reader C's cocycles and local conditions in OpenAI's terms -/

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

lemma mem_cocycles (f : Z1 W) : (f.1 : Gal(Qbar/ℚ) → Galois.Points W Qbar) ∈ Galois.cocycles W ℚ Qbar :=
  ⟨IsLocallyConstant.iff_isOpen_fiber.2 f.2.2, fun σ τ => f.2.1 σ τ⟩

/-- The class of reader C's cocycle in OpenAI's `H¹`. -/
def cls (f : Z1 W) : Galois.H1 W ℚ Qbar := QuotientAddGroup.mk ⟨f.1, mem_cocycles W f⟩

section real
variable [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
  [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]

/-- Reader C's real embedding, as OpenAI's embedding type. -/
def iR : Qbar →ₐ[ℚ] AlgebraicClosure ℝ := IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)

lemma resG_eq_real (σ : Field.absoluteGaloisGroup ℝ) : Galois.resG ℝ iR σ = decomp (L := ℝ) σ := by
  apply AlgEquiv.ext
  intro x
  apply (iR).injective
  exact (Galois.resG_spec ℝ iR σ x).trans (decomp_commutes σ x).symm

lemma loc_real (f : Z1 W) (h : LocTriv (L := ℝ) W f.1) : Galois.res W ℝ iR (cls W f) = 0 := by
  rw [cls, Galois.res, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  obtain ⟨P, hP⟩ := h
  refine ⟨P, Subtype.ext (funext fun τ => ?_)⟩
  have h2 := hP τ
  rw [← resG_eq_real τ] at h2
  exact h2.symm
end real

section padic
variable (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p])]
  [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p])]

def iP : Qbar →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p])

lemma resG_eq_padic (σ : Field.absoluteGaloisGroup ℚ_[p]) : Galois.resG ℚ_[p] (iP p) σ = decomp (L := ℚ_[p]) σ := by
  apply AlgEquiv.ext
  intro x
  apply (iP p).injective
  exact (Galois.resG_spec ℚ_[p] (iP p) σ x).trans (decomp_commutes σ x).symm

lemma loc_padic (f : Z1 W) (h : LocTriv (L := ℚ_[p]) W f.1) : Galois.res W ℚ_[p] (iP p) (cls W f) = 0 := by
  rw [cls, Galois.res, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  obtain ⟨P, hP⟩ := h
  refine ⟨P, Subtype.ext (funext fun τ => ?_)⟩
  have h2 := hP τ
  rw [← resG_eq_padic p τ] at h2
  exact h2.symm
end padic

/-! ## 3. Reader C's Ш into OpenAI's Ш -/

section sha
variable [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
  [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]

def toMain (x : ReaderShaC.Sha W) : OAI.NumberTheory.ShaFiniteness.Sha W :=
  ⟨cls W (Classical.choose x.2), by
    obtain ⟨_, hR, hp⟩ := Classical.choose_spec x.2
    show Galois.localization W _ = 0
    simp only [Galois.localization, AddMonoidHom.prod_apply, Prod.mk_eq_zero]
    refine ⟨res_zero_of W ℝ _ _ _ (loc_real W _ hR), funext fun p => ?_⟩
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℚ_[p]) := (Galois.embedding ℚ_[p]).toAlgebra
    exact res_zero_of W ℚ_[p] _ _ _ (loc_padic W p _ (hp p))⟩

lemma toMain_injective : Function.Injective (toMain W) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [toMain, cls] at h
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range] at h
  obtain ⟨P, hP⟩ := h
  apply Subtype.ext
  rw [(Classical.choose_spec x.2).1, (Classical.choose_spec y.2).1]
  apply Quotient.sound
  have key : ∀ (σ : Field.absoluteGaloisGroup ℚ) (a b Q : Pts W ℚ), galAct W σ Q - Q = -a + b →
      b = a + (galAct W σ Q - Q) := by
    intro σ a b Q h
    rw [h]; abel
  refine ⟨P, fun σ => key σ _ _ P ?_⟩
  have e := congrArg (fun d : Galois.cocycles W ℚ Qbar => d.1 σ) hP
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at e
  exact e

end sha

/-- **Reader C's claim, closed from OpenAI's library (`OAI.NumberTheory.ShaFiniteness.main`), no bridge, for every
real embedding.** -/
theorem readerC_of_main :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic]
      [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)],
      (ReaderShaC.Sha W).Finite := by
  intro W hW _ _
  haveI := main W hW
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (toMain_injective W))

/-- The same, with exactly the type of reader C's claim. -/
theorem readerC_claim : type_of% @ReaderShaC.reading_sha_finite := readerC_of_main

end
end ShaMainC

#print axioms ShaMainC.res_zero_of
#print axioms ShaMainC.readerC_of_main
#print axioms ShaMainC.readerC_claim
