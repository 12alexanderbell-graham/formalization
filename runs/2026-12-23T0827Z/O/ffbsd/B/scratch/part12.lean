
section Claims

/-- `f` is a meromorphic continuation of the Euler product `L(A, s)` (convergent for `Re s > 3/2`). -/
def IsContinuation {D : CurveData.{u}} {A : AbelianVariety D.K} {ℓ : ℕ} [Fact ℓ.Prime]
    (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (emb : ℚ_[ℓ] →+* ℂ) (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧ ∀ s : ℂ, 3 / 2 < s.re → f s = LFun D T F emb s

/-- (1) rank: `ord_{s=1} L(A,s) = rank A(K)` (and `A(K)` has finite rank, `L` continues). -/
theorem reading_ffbsd_rank :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ ringChar D.k →
    ∀ (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
      (F : ∀ x : D.Place, Gx D x), (∀ x, IsGeomFrob D x (F x)) →
    ∀ (emb : ℚ_[ℓ] →+* ℂ),
    ∃ (r : ℕ) (f : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ IsContinuation T F emb f ∧
      meromorphicOrderAt f 1 = (r : ℤ) := by
  sorry

/-- (2) `Ш(A/K)` is finite. -/
theorem reading_ffbsd_sha :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K)
      (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x), Finite (Sha D A σ) := by
  sorry

/-- (3) leading term. -/
theorem reading_ffbsd_leading :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ ringChar D.k →
    ∀ (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
      (F : ∀ x : D.Place, Gx D x), (∀ x, IsGeomFrob D x (F x)) →
    ∀ (emb : ℚ_[ℓ] →+* ℂ)
      (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x)
      (N : NeronModel D A) (NT : NeronTateData A D.q) [LieStr A]
      (r : ℕ) (b₁ : Module.Basis (Fin r) ℤ (AP A D.K ⧸ AddCommGroup.torsion (AP A D.K)))
      (b₂ : Module.Basis (Fin r) ℤ (AP NT.B D.K ⧸ AddCommGroup.torsion (AP NT.B D.K)))
      (d : ℕ) (bL : Module.Basis (Fin d) D.K (LieGrp A))
      (f : ℂ → ℂ), IsContinuation T F emb f →
    Filter.Tendsto (fun s : ℂ => f s / (s - 1) ^ r) (nhdsWithin 1 {1}ᶜ)
      (nhds (((Nat.card (Sha D A σ) : ℝ) * regulator NT b₁ b₂ * (N.tau : ℝ) *
        (D.q : ℝ) ^ (-(degOmega N bL + (d : ℤ) * (genus D - 1))) /
        ((Nat.card (AddCommGroup.torsion (AP A D.K)) : ℝ) *
          (Nat.card (AddCommGroup.torsion (AP NT.B D.K)) : ℝ)) : ℝ) : ℂ)) := by
  sorry

end Claims
