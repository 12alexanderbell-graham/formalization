# Material for the referee (run 2026-12-25T0027Z), assembled verbatim

## 1. The brief's L-function paragraph (runs/2026-12-23T0827Z/O/ffbsd/BRIEF.md)
```
**Claim.** The release has a comparator challenge named `FunctionFieldBSD`. The claim is *the conjecture of Birch and
Swinnerton-Dyer for abelian varieties over global function fields, in full*: for every global function field K, every
abelian variety A over K and every prime ℓ different from the characteristic p of K,

- *L-function.* For ℓ ≠ p, T_ℓ A = lim_n A(K̄)[ℓⁿ], V_ℓ A = T_ℓ A ⊗_{ℤ_ℓ} ℚ_ℓ (dimension 2d), and
  H¹(A_K̄, ℚ_ℓ) = Hom_{ℚ_ℓ}(V_ℓ A, ℚ_ℓ) with the contragredient action of Gal(K̄/K). For each place v choose an
  embedding K̄ → K̄_v over K; this gives the decomposition group D_v ≅ Gal(K̄_v/K_v) ⊂ Gal(K̄/K), the inertia subgroup
  I_v ⊂ D_v (acting trivially on the residue field of K̄_v), and a geometric Frobenius Fr_v ∈ D_v (inducing
  x ↦ x^{1/q_v} on the residue field), well defined modulo I_v. Then
  L_v(A, T) = det(1 − Fr_v · T | H¹(A_K̄, ℚ_ℓ)^{I_v}) (a polynomial with integer coefficients, independent of ℓ ≠ p and
  of the choices), and L(A, s) = ∏_v L_v(A, q_v^{−s})^{−1}. The product converges for Re s > 3/2 and is a rational
  function of q^{−s} (Grothendieck); ord_{s=1} and the leading coefficient are taken for this rational function (as a
  meromorphic function of s, or equivalently in the variable u = q^{−s} at u = 1/q).
- *Sha.* Ш(A/K) = ker( H¹(K, A) → ∏_v H¹(K_v, A) ) over every place v, where H¹(F, A) = H¹(Gal(F̄/F), A(F̄)) is
```

## 2. Reader A's local factors, L-function and rank claim (runs/2026-12-23T0827Z/O/ffbsd/A/reading.lean, lines 187-224, 498-519)
```lean
/-- `H¹(A_{K^sep}, ℚ_ℓ)^{I_v}` -/
def inertiaInv {v : Place K} (e : LocalEmb v) : Submodule ℚ_[ℓ] (H1 ℓ A) :=
  ⨅ σ ∈ inertia e, LinearMap.ker (galH1 ℓ A σ - LinearMap.id)

open Classical in
/-- `det(1 - Fr_v T | H¹^{I_v})` over `ℚ_ℓ` -/
def localPolyQl {v : Place K} (c : LocalChoice v) : Polynomial ℚ_[ℓ] :=
  if h : (∀ w ∈ inertiaInv ℓ A c.toLocalEmb, galH1 ℓ A c.frob w ∈ inertiaInv ℓ A c.toLocalEmb) ∧
      FiniteDimensional ℚ_[ℓ] (inertiaInv ℓ A c.toLocalEmb) then
    haveI := h.2
    (LinearMap.charpoly ((galH1 ℓ A c.frob).restrict h.1)).reverse
  else 1

open Classical in
/-- the same polynomial, as a polynomial with integer coefficients -/
def localPolyZ {v : Place K} (c : LocalChoice v) : Polynomial ℤ :=
  if h : ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ_[ℓ]) = localPolyQl ℓ A c then h.choose
  else 1

/-- `L(A, s) = ∏_v L_v(A, q_v^{-s})^{-1}` -/
def Lfun (c : ∀ v : Place K, LocalChoice v) (s : ℂ) : ℂ :=
  ∏' v : Place K,
    (((localPolyZ ℓ A (c v)).map (Int.castRingHom ℂ)).eval ((v.card : ℂ) ^ (-s)))⁻¹

end Lfun

/-! ### Tate–Shafarevich group -/

section Sha
variable (A : AbelianVariety K)

/-- the discrete `Gal(K^sep/K)`-module `A(K^sep)` -/
abbrev MKs : Type u := PtsAdd A (algebraMap K (Ks K))

/-- the action of `Gal(K_v^sep/K_v)` on `A(K_v^sep)` -/
def galLoc (v : Place K) (τ : v.Galv) : PtsAdd A v.toKvs →+ PtsAdd A v.toKvs :=
  push A _ _ τ.toRingHom (RingHom.ext fun x => by simp [Place.toKvs])


/-- (rank) `ord_{s=1} L(A, s) = rank_ℤ A(K)`. -/
theorem reading_ffbsd_rank (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (c : ∀ v : Place K, LocalChoice v) :
    ∃ P Q : Polynomial ℂ, IsRatContinuation (Lfun ℓ A c) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ratFn (Nat.card Fq) P Q) 1 = ((rankAK A : ℕ) : ℤ) := sorry

/-- (Sha) `Ш(A/K)` is finite. -/
theorem reading_ffbsd_sha (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) :
    Finite (Sha A) := sorry

/-- (leading term) `lim_{s→1} L(A,s)/(s-1)^r = #Ш · Reg · τ · q^{χ(C, Lie 𝒩)} /
(#A(K)_tors · #A^∨(K)_tors)`. -/
theorem reading_ffbsd_leading (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
```

Reader A's own justification (same file, Junk values paragraph):
```
**Junk values.** `localPolyQl = 1` if `H¹^{I_v}` were not `Fr_v`-stable or not finite dimensional (it
always is: `I_v ⊴ D_v`, `dim ≤ 2d`); `localPolyZ = 1` if not integral (it always is); `tprod = 1` if not
multipliable (it is, for `Re s > 3/2`, and only that half plane is used); `Nat.card = 0` for infinite
`Ш`, `H¹`, fibre components or residue fields (all finite, and an infinite `Ш` would make the leading
```

## 3. OpenAI's frozen local polynomial (openai/math 25d68c071, lean/OAI/AlgebraicGeometry/FunctionFieldBSD/NeronModels/LocalPoly.lean lines 86-99; BirchSwinnertonDyer.lean lines 22-23, 53-56)
```lean
/-- `P` gives the normalized local polynomial in rational coefficients.
Quantify over all geometric Frobenius lifts, explicitly requiring existence.
`detEq` includes the stability needed to restrict to the invariant space. -/
structure IsLocalPoly (A : AGp (Sp K))
    (Kv : Type) [Field Kv] [Algebra K Kv] (q : ℕ) (P : Polynomial ℚ) : Prop where
  exists_geom : ∃ σ : Gal Kv, geomFrob q σ
  finite (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : K) ≠ 0) : Module.Finite ℚ_[ℓ] (H A Kv ℓ)
  detEq (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : K) ≠ 0)
      (σ : Gal Kv) (hσ : geomFrob q σ) :
    ∃ hs : ∀ x ∈ invSpace A Kv ℓ, act A ℓ σ x ∈ invSpace A Kv ℓ,
      ∀ T : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval T =
        LinearMap.det (1 - (T/(q:ℚ_[ℓ])) • (act A ℓ σ).restrict hs)

end OAI.AlgebraicGeometry.FunctionFieldBSD
def atShift (q : ℕ) (P : Polynomial ℚ) (s : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval (Complex.exp ((1-s) * (Real.log q : ℂ)))
def LocalPolynomials (P : B.V → Polynomial ℚ) : Prop :=
  ∀ v : B.V,
    letI := v.loc.toAlgebra
    IsLocalPoly A v.K v.q (P v)
```

## 4. The Lean fact proved (runs/2026-12-25T0027Z/O/ffbsd/rankA/RankA.lean, standard axioms)
```lean
theorem reading_ffbsd_rank_A_of_conv (Fq K : Type) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v))
    (hconv : ∃ P Q : Polynomial ℂ, ReaderFFBSDA.IsRatContinuation (ReaderFFBSDA.Lfun ℓ A cf) (Nat.card Fq) P Q) :
    ∃ P Q : Polynomial ℂ, ReaderFFBSDA.IsRatContinuation (ReaderFFBSDA.Lfun ℓ A cf) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ReaderFFBSDA.ratFn (Nat.card Fq) P Q) 1 = ((ReaderFFBSDA.rankAK A : ℕ) : ℤ) :=
  (FFBSDRankSplitA.rank_iff_A _ _ (FFBSDRankSplitA.card_ne_zero Fq) _).mpr
```
