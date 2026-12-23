
section Global
variable (D : CurveData.{u})

/-- `K^{sep}` and `G_K = Gal(K^{sep}/K)`. -/
abbrev Ksep : Type u := SeparableClosure D.K
abbrev GK : Type u := Ksep D ≃ₐ[D.K] Ksep D

variable (A : AbelianVariety D.K) (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x)

/-- local triviality at `x` of a global cocycle. -/
def LocallyTrivial (x : D.Place) (f : GK D → AP A (Ksep D)) : Prop :=
  ∃ m : AP A (Lx D x), ∀ (h : Gx D x) (g : GK D), (∀ y, σ x (g y) = h (σ x y)) →
    ptMap A (σ x) (f g) = galAct A (Gx.toAut D x h) m - m

/-- Global cocycles that are locally trivial everywhere. -/
def ShaCocycles : Type u :=
  {f : GK D → AP A (Ksep D) // IsCocycle A f ∧ ∀ x, LocallyTrivial D A σ x f}

/-- `Ш(A/K)`: locally trivial cocycles modulo global coboundaries. -/
def Sha : Type u :=
  Quot (fun f f' : ShaCocycles D A σ => ∃ m : AP A (Ksep D), ∀ g, f.1 g - f'.1 g = galAct A g m - m)

/-- `deg v`, `q_v = q ^ deg v`. -/
noncomputable def deg (x : D.Place) : ℕ := Nat.log D.q (D.qv x)

/-- `L(D) = {f ∈ K : ord_v f ≥ -D(v) ∀ v}` for a divisor `E`. -/
def LSpace (E : D.Place →₀ ℤ) : Set D.K :=
  {f | ∀ x, (D.hv x).valuation D.K f ≤ WithZero.exp (E x)}

/-- genus: `g = max_E (deg E − ℓ(E) + 1)` (Stichtenoth, Def. 1.4.15). -/
noncomputable def genus : ℤ :=
  ⨆ E : D.Place →₀ ℤ,
    ((E.sum fun x n => (deg D x : ℤ) * n) + 1 - (Nat.log D.q (Nat.card (LSpace D E)) : ℤ))

end Global

section LFunction
variable (D : CurveData.{u}) {A : AbelianVariety D.K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Euler product. -/
noncomputable def LFun (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (emb : ℚ_[ℓ] →+* ℂ) (s : ℂ) : ℂ :=
  ∏' x : D.Place,
    ((((T x).localPoly (IsInertia D x) (F x)).map emb).eval ((D.qv x : ℂ) ^ (-s)))⁻¹

end LFunction
