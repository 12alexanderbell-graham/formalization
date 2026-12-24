# Material for the referee (run 2026-12-24T0627Z), assembled verbatim

## 1. The brief's L-function paragraph (runs/2026-12-23T0827Z/O/ffbsd/BRIEF.md, lines 8-16 and 29-37)
```
**Claim.** The release has a comparator challenge named `FunctionFieldBSD`. The claim is *the conjecture of Birch and
Swinnerton-Dyer for abelian varieties over global function fields, in full*: for every global function field K, every
abelian variety A over K and every prime ℓ different from the characteristic p of K,

1. (rank) ord_{s=1} L(A, s) = rank_ℤ A(K);
2. (Sha) Ш(A/K) is finite;
3. (leading term) the leading coefficient of L(A, s) at s = 1 is given by the formula below.

**Standard definitions (textbook notation; e.g. Tate, "On the conjectures of Birch and Swinnerton-Dyer and a geometric
- *L-function.* For ℓ ≠ p, T_ℓ A = lim_n A(K̄)[ℓⁿ], V_ℓ A = T_ℓ A ⊗_{ℤ_ℓ} ℚ_ℓ (dimension 2d), and
  H¹(A_K̄, ℚ_ℓ) = Hom_{ℚ_ℓ}(V_ℓ A, ℚ_ℓ) with the contragredient action of Gal(K̄/K). For each place v choose an
  embedding K̄ → K̄_v over K; this gives the decomposition group D_v ≅ Gal(K̄_v/K_v) ⊂ Gal(K̄/K), the inertia subgroup
  I_v ⊂ D_v (acting trivially on the residue field of K̄_v), and a geometric Frobenius Fr_v ∈ D_v (inducing
  x ↦ x^{1/q_v} on the residue field), well defined modulo I_v. Then
  L_v(A, T) = det(1 − Fr_v · T | H¹(A_K̄, ℚ_ℓ)^{I_v}) (a polynomial with integer coefficients, independent of ℓ ≠ p and
  of the choices), and L(A, s) = ∏_v L_v(A, q_v^{−s})^{−1}. The product converges for Re s > 3/2 and is a rational
  function of q^{−s} (Grothendieck); ord_{s=1} and the leading coefficient are taken for this rational function (as a
  meromorphic function of s, or equivalently in the variable u = q^{−s} at u = 1/q).
```

## 2. Reader A (rank claim and its continuation predicate)
```lean

/-- `s ↦ P(q^{-s}) / Q(q^{-s})` -/
def ratFn (q : ℕ) (P Q : Polynomial ℂ) (s : ℂ) : ℂ :=
  P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s))

/-- `L(s) = P(q^{-s})/Q(q^{-s})` on the half plane of convergence `Re s > 3/2` -/
def IsRatContinuation (L : ℂ → ℂ) (q : ℕ) (P Q : Polynomial ℂ) : Prop :=
  Q ≠ 0 ∧ ∀ s : ℂ, 3 / 2 < s.re → Q.eval ((q : ℂ) ^ (-s)) ≠ 0 ∧ L s = ratFn q P Q s

open Filter Topology

/-! ### The three claims -/

/-- (rank) `ord_{s=1} L(A, s) = rank_ℤ A(K)`. -/
theorem reading_ffbsd_rank (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (c : ∀ v : Place K, LocalChoice v) :
    ∃ P Q : Polynomial ℂ, IsRatContinuation (Lfun ℓ A c) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ratFn (Nat.card Fq) P Q) 1 = ((rankAK A : ℕ) : ℤ) := sorry
```

## 3. Reader B
```lean
    (b₂ : Module.Basis (Fin r) ℤ (AP T.B K ⧸ AddCommGroup.torsion (AP T.B K))) : ℝ :=
  |Matrix.det (Matrix.of fun i j => T.pair (Quotient.out (b₁ i)) (Quotient.out (b₂ j)))|

end Height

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

end ReaderFFBSDB
```

## 4. Reader C
```lean
    ∀ v, (Lint v).map (Int.castRingHom (Padic ℓ)) = localFactor T (inertiaGroup (loc v)) (Fr v)

/-- R is a rational function of u = q^{−s}: R(u) = P(u)/Q(u) off the zeros of Q. -/
def IsRationalInU (R : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ u, Q.eval u ≠ 0 → R u = P.eval u / Q.eval u

/-- The Euler product: for Re s > 3/2, ∏_v L_v(q_v^{−s})^{−1} converges to R(q^{−s}). So R is the
rational function L(A, u) of the brief, with L(A, s) = R(q^{−s}). -/
def EulerOK (Lint : Place K → Polynomial ℤ) (R : ℂ → ℂ) (q : ℕ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun v : Place K =>
        (((Lint v).map (Int.castRingHom ℂ)).eval (Complex.exp (-s * ((Real.log (qv v) : ℝ) : ℂ))))⁻¹)
      (R (Complex.exp (-s * ((Real.log q : ℝ) : ℂ))))

end Tate

theorem reading_ffbsd_rank :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p]
      [Algebra (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
      (A : AbVar K) (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : ℓ ≠ p) (T : TateMod A ℓ)
      (loc : ∀ v : Place K, LocalData v) (Fr : Place K → Field.absoluteGaloisGroup K)
      (Lint : Place K → Polynomial ℤ), IsIntegralLocalFactor T loc Fr Lint →
      ∀ R : ℂ → ℂ, IsRationalInU R → EulerOK Lint R (qConst p K) →
        Module.Finite ℤ (Additive (Pts A K)) ∧
          meromorphicOrderAt (fun s : ℂ => R (Complex.exp (-s * ((Real.log (qConst p K) : ℝ) : ℂ)))) 1
            = ((Module.finrank ℤ (Additive (Pts A K)) : ℤ) : WithTop ℤ) := by
  sorry
```

## 5. OpenAI's frozen statement (OAI/AlgebraicGeometry/FunctionFieldBSD/BirchSwinnertonDyer.lean at rev 25d68c071)
```lean

/-- Evaluate at q^{1-s}. -/
def atShift (q : ℕ) (P : Polynomial ℚ) (s : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval (Complex.exp ((1-s) * (Real.log q : ℂ)))

variable (B : Base)

/-- Evaluate L represented by a quotient (junk value if denominator zero). -/
def lValue (num den : Polynomial ℚ) (s : ℂ) : ℂ :=
  atShift B.q num s / atShift B.q den s

/-- Rational continuation of the Euler product. -/
def Continuation (P : B.V → Polynomial ℚ) (num den : Polynomial ℚ) : Prop :=
  den ≠ 0 ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    (∀ v, atShift v.q (P v) s ≠ 0) ∧
    atShift B.q den s ≠ 0 ∧
    lValue B num den s ≠ 0 ∧
    HasProd (fun v => (atShift v.q (P v) s)⁻¹) (lValue B num den s)

/-- Order r and leading coefficient a at s=1 (meromorphic germ). -/
def Leading (L : ℂ → ℂ) (r : ℕ) (a : ℂ) : Prop :=
  a ≠ 0 ∧ Tendsto (fun s => L s / (s-1)^r) (𝓝[≠] 1) (𝓝 a)

/-- Cohomology finiteness, for Euler characteristics. -/
def FiniteCoh (M : B.X.Mod) : Prop :=

/-- Birch and Swinnerton-Dyer for A. -/
structure Claim : Prop where
  sha : Finite (B.Sha A)
  mw : Module.Finite ℤ A.ratPt
  torsion : torOrd A.ratPt ≠ 0
  dual : ∃ D bie, A.IsDual D bie
  heights : ∀ D bie, A.IsDual D bie → Heights B A D bie
  neron : Nonempty (NeronModel B.η.hom A)
  finiteness : ∀ 𝒜, Finiteness B A 𝒜
  polynomials : ∃! P, LocalPolynomials B A P
  rational : ∀ P, LocalPolynomials B A P →
    ∃ num den, Continuation B P num den
  leading :
    ∀ D bie, A.IsDual D bie →
    ∀ h, IsHeight B A D bie h →
    ∀ reg : ℝ, Regulator B A D h reg →
    ∀ P, LocalPolynomials B A P →
    ∀ num den, Continuation B P num den →
    ∀ 𝒜, Leading (lValue B num den) (rank B A) (formula B A D 𝒜 reg : ℂ)

/-- Scope audit: includes all proper geometrically integral group varieties. -/
def Covers : Prop :=
  ∀ (k : Type) [Field k] (X : Over (Sp k)) [grp : GrpObj X]
    [IsProper X.hom] [GeometricallyIntegral X.hom],
```

## 6. Lean facts proved this run (standard axioms; runs/2026-12-24T0627Z/O/ffbsd/analytic/)
```lean
83:theorem transfer {E L₀ f : ℂ → ℂ} {c c' : ℝ} (hL₀ : MeromorphicOn L₀ Set.univ)
84-    (hE₀ : ∀ s : ℂ, c < s.re → L₀ s = E s) (hf : MeromorphicOn f Set.univ)
85-    (hEf : ∀ s : ℂ, c' < s.re → f s = E s) {r : ℕ} {a : ℂ} (ha : a ≠ 0)
86-    (hlead : Tendsto (fun s => L₀ s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a)) :
87-    meromorphicOrderAt f 1 = (r : ℤ) ∧
88-      Tendsto (fun s => f s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a) := by
89-  have hEq : Set.EqOn f L₀ {s : ℂ | max c c' < s.re} := by
90-    intro s hs
91-    have hs' : max c c' < s.re := hs
92-    rw [hEf s (lt_of_le_of_lt (le_max_right _ _) hs'), hE₀ s (lt_of_le_of_lt (le_max_left _ _) hs')]
93-  have hev : f =ᶠ[𝓝[≠] (1 : ℂ)] L₀ :=
94-    eventuallyEq_of_eqOn_open hf hL₀ (halfPlane_open _) (halfPlane_nonempty _) hEq 1
95-  have hlim : Tendsto (fun s => f s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a) := by
29:theorem rank_iff (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime]
30-    (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
31-    (F : ∀ x : D.Place, Gx D x) (emb : ℚ_[ℓ] →+* ℂ) :
32-    (∃ (r : ℕ) (f : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ IsContinuation T F emb f ∧
33-        meromorphicOrderAt f 1 = (r : ℤ)) ↔
34-      ((∃ (r : ℕ) (c : ℝ) (g : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ MeromorphicOn g Set.univ ∧
35-          (∀ s : ℂ, c < s.re → g s = LFun D T F emb s) ∧ meromorphicOrderAt g 1 = (r : ℤ)) ∧
36-        ∃ f : ℂ → ℂ, IsContinuation T F emb f) := by
37-  constructor
38-  · rintro ⟨r, f, hr, hf, ho⟩
39-    exact ⟨⟨r, 3 / 2, f, hr, hf.1, hf.2, ho⟩, f, hf⟩
```
