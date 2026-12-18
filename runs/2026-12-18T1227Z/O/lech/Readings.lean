import Mathlib

/-! Blind readings A, B, C of O104 (run 2026-12-02T0828Z; brief 3f6d19e, readings committed alone 5fa6de9), concatenated
with code unchanged; only `import Mathlib` hoisted (run 2026-12-18T1227Z). -/

-- ===== reader A =====

/-!
# Blind reading A of O104: Lech's multiplicity conjecture and Dutta multiplicity

Source: `lech/sources/excerpts.tex` (abstract, introduction with Theorem 1.1, and the
definition of short complexes, Dutta multiplicity and the corollary over complete domains of
positive characteristic).

Conventions.
* Hilbert–Samuel multiplicity and Dutta multiplicity are limits; both are rendered as
  predicates (`IsHSMultiplicity A e`, `IsDuttaMultiplicity F c`) built from `Filter.Tendsto`,
  so no junk value of `limUnder` is used. Lengths are `Module.length` (valued in `ℕ∞`) and are
  converted to natural numbers only through an explicit witness or under a finiteness hypothesis.
* A finite free complex `0 → F_len → ⋯ → F_0 → 0` is given by ranks `r i` (with `F_i = R^{r i}`)
  and matrices for the differentials; scalar extension along the `n`-th Frobenius is then the
  complex with the same ranks and with every matrix entry raised to the power `p^n`.
-/

open Filter Topology IsLocalRing

namespace ReaderA

section Multiplicity

variable (A : Type) [CommRing A] [IsLocalRing A]

/-- `e(A) = lim_{N → ∞} d! · length_A(A / 𝔞^N) / N^d`, where `d = dim A` and `𝔞` the maximal
ideal, stated as a predicate: `e` is that limit (the dimension is the finite number `d`, the
lengths are the finite numbers `ℓ N`, and the sequence converges to `e`). -/
def IsHSMultiplicity (e : ℝ) : Prop :=
  ∃ (d : ℕ) (ℓ : ℕ → ℕ),
    ringKrullDim A = ((d : ℕ∞) : WithBot ℕ∞) ∧
    (∀ N : ℕ, Module.length A (A ⧸ (maximalIdeal A) ^ N) = (ℓ N : ℕ∞)) ∧
    Tendsto (fun N : ℕ => ((d.factorial : ℝ) * (ℓ N : ℝ)) / (N : ℝ) ^ d) atTop (𝓝 e)

end Multiplicity

/-- Theorem 1.1 (Lech's conjecture): for a flat local homomorphism `R → S` of nonzero
Noetherian local rings, `e(R) ≤ e(S)`; no restriction on dimensions, residue fields or
characteristics. -/
theorem reading_thm_lech
    (R S : Type) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f] (hflat : f.Flat)
    (eR eS : ℝ) (heR : IsHSMultiplicity R eR) (heS : IsHSMultiplicity S eS) :
    eR ≤ eS := sorry

/-- Background presupposed by the definition of `e(A)` ("its Hilbert–Samuel multiplicity is the
limit"): for a nonzero Noetherian local ring the limit exists. Recorded so that the hypotheses of
`reading_thm_lech` are visibly satisfiable. -/
theorem reading_multiplicity_exists
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ e : ℝ, IsHSMultiplicity A e := sorry

section Complexes

/-- A bounded complex of finite free `R`-modules `0 → F_len → ⋯ → F_1 → F_0 → 0`, with
`F_i = R^{rank i}`. `diff i` is the matrix of the differential `F_{i+1} → F_i` (acting on
column vectors), and consecutive differentials compose to zero. -/
structure FreeComplex (R : Type) [CommRing R] (len : ℕ) where
  rank : ℕ → ℕ
  rank_eq_zero : ∀ i, len < i → rank i = 0
  diff : ∀ i : ℕ, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R
  diff_comp : ∀ i, diff i * diff (i + 1) = 0

variable {R : Type} [CommRing R] {len : ℕ}

/-- Cycles `Z_i = ker (F_i → F_{i-1})`, with `Z_0 = F_0`. -/
def FreeComplex.cycles (F : FreeComplex R len) : (i : ℕ) → Submodule R (Fin (F.rank i) → R)
  | 0 => ⊤
  | j + 1 => LinearMap.ker (Matrix.mulVecLin (F.diff j))

/-- Boundaries `B_i = im (F_{i+1} → F_i)`. -/
def FreeComplex.boundaries (F : FreeComplex R len) (i : ℕ) : Submodule R (Fin (F.rank i) → R) :=
  LinearMap.range (Matrix.mulVecLin (F.diff i))

/-- Homology `H_i(F) = Z_i / B_i`. -/
abbrev FreeComplex.homology (F : FreeComplex R len) (i : ℕ) : Type :=
  F.cycles i ⧸ Submodule.comap (F.cycles i).subtype (F.boundaries i)

/-- All homology modules have finite length. -/
def FreeComplex.HasFiniteLengthHomology (F : FreeComplex R len) : Prop :=
  ∀ i, Module.length R (F.homology i) ≠ ⊤

/-- `χ_R(G) = ∑_i (-1)^i length_R H_i(G)`. Only meaningful (and only used) when all homology
modules have finite length; the `toNat` conversion is guarded by `HasFiniteLengthHomology`
wherever `chi` occurs. Homology vanishes above `len`, so the sum over `i ≤ len` is the full sum. -/
noncomputable def FreeComplex.chi (F : FreeComplex R len) : ℤ :=
  ∑ i ∈ Finset.range (len + 1), (-1 : ℤ) ^ i * ((Module.length R (F.homology i)).toNat : ℤ)

/-- A short complex over a local ring of dimension `d`: a complex of finite free modules
`0 → F_d → ⋯ → F_0 → 0` whose homology has finite length and with `H_0(F) ≠ 0`. -/
def FreeComplex.IsShort (F : FreeComplex R len) : Prop :=
  F.HasFiniteLengthHomology ∧ Nontrivial (F.homology 0)

variable (p : ℕ) [ExpChar R p]

/-- `Φ_R^n F`: scalar extension along the `n`-th Frobenius `x ↦ x^{p^n}`. For `F_i = R^{r}`,
`F_i ⊗_{R, Frob^n} R = R^{r}` and the differentials are the matrices with entries raised to the
power `p^n`. -/
def FreeComplex.frob (F : FreeComplex R len) (n : ℕ) : FreeComplex R len where
  rank := F.rank
  rank_eq_zero := F.rank_eq_zero
  diff i := (F.diff i).map (iterateFrobenius R p n)
  diff_comp i := by
    rw [← Matrix.map_mul, F.diff_comp i, Matrix.map_zero _ (map_zero _)]

/-- `c = χ_∞^R(F) = lim_{n → ∞} p^{-nd} χ_R(Φ^n F)`, as a predicate: every `Φ^n F` has
finite-length homology (so `χ_R(Φ^n F)` is the genuine Euler characteristic) and the normalized
sequence converges to `c`. -/
def FreeComplex.IsDuttaMultiplicity (d : ℕ) (F : FreeComplex R len) (c : ℝ) : Prop :=
  (∀ n, (F.frob p n).HasFiniteLengthHomology) ∧
  Tendsto (fun n : ℕ => ((F.frob p n).chi : ℝ) / (p : ℝ) ^ (n * d)) atTop (𝓝 c)

end Complexes

/-- "The limit exists": for a short complex `F` over a Noetherian local ring of characteristic
`p > 0` and dimension `d`, the Dutta multiplicity `χ_∞^R(F)` exists. -/
theorem reading_dutta_limit_exists
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : ℕ) (hd : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞))
    (F : FreeComplex R d) (hF : F.IsShort) :
    ∃ c : ℝ, F.IsDuttaMultiplicity p d c := sorry

/-- (eq:dutta-h0), via the Frobenius homology theorem: for a short complex over a complete
Noetherian local ring of characteristic `p > 0`, `p^{-nd} length H_i(Φ^n F) → 0` for `i > 0`,
and hence `χ_∞^R(F) = lim p^{-nd} length H_0(Φ^n F)`. -/
theorem reading_dutta_h0
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : ℕ) (hd : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞))
    (F : FreeComplex R d) (hF : F.IsShort) :
    (∀ i, 0 < i →
      Tendsto (fun n : ℕ =>
          ((Module.length R ((F.frob p n).homology i)).toNat : ℝ) / (p : ℝ) ^ (n * d))
        atTop (𝓝 0)) ∧
    (∀ c : ℝ, F.IsDuttaMultiplicity p d c →
      Tendsto (fun n : ℕ =>
          ((Module.length R ((F.frob p n).homology 0)).toNat : ℝ) / (p : ℝ) ^ (n * d))
        atTop (𝓝 c)) := sorry

/-- Corollary (Dutta multiplicity over positive-characteristic domains): for a complete
Noetherian local domain `R` of characteristic `p > 0` and a short complex `F` over `R`,
`χ_∞^R(F) ≥ e(R)`. -/
theorem reading_cor_dutta_domain
    (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : ℕ) (hd : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞))
    (F : FreeComplex R d) (hF : F.IsShort)
    (c e : ℝ) (hc : F.IsDuttaMultiplicity p d c) (he : IsHSMultiplicity R e) :
    e ≤ c := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

1. Noetherian local rings: `[CommRing A] [IsLocalRing A] [IsNoetherianRing A]`; "nonzero" is
   implied by `[IsLocalRing A]` (which includes `Nontrivial`), so no separate hypothesis. Rings are
   commutative (standard in this context; the text does not say otherwise).
2. Flat local homomorphism: a ring hom `f : R →+* S` with `[IsLocalHom f]` (maps the maximal ideal
   into the maximal ideal, equivalently reflects units) and `f.Flat` (`S` flat as an `R`-module
   via `f`), both from Mathlib.
3. Hilbert–Samuel multiplicity: Mathlib has no such notion. `IsHSMultiplicity A e` asserts that
   the Krull dimension is a natural number `d`, that each `length_A(A/𝔞^N)` is a natural number
   `ℓ N`, and that `d! ℓ(N) / N^d → e`. Junk avoidance: no `limUnder`; the dimension is matched
   to a natural number (excluding `⊥` and `⊤` in `WithBot ℕ∞`); lengths are matched to natural
   numbers instead of using `ENat.toNat`; the division by `N^d` is `0` only at `N = 0` (when
   `d > 0`), which does not affect a limit at infinity. In dimension zero the expression is
   `ℓ(N)`, eventually the length of `A`, as the text remarks. The predicate is satisfiable and
   determines `e` uniquely for Noetherian local rings (recorded as `reading_multiplicity_exists`,
   which is classical background, not a claim of the paper).
4. Theorem 1.1 is stated as: for any `eR, eS` that are the multiplicities, `eR ≤ eS`. With
   existence (item 3), this is exactly `e(R) ≤ e(S)`. No hypotheses on residue fields,
   dimensions or characteristics are imposed, matching "no restriction".
5. Short complexes: "complex of finite free modules" is rendered concretely as `R^{r_i}` with
   matrix differentials (every finite free module over a local ring is isomorphic to some
   `R^r`; ranks are well defined since commutative rings have IBN). The complex is indexed with
   `F_i = 0` for `i > d` (enforced by `rank i = 0`), where `d = dim R` is passed as the length
   parameter; so `F` has exactly the positions `0..d`, as in the displayed complex.
   Homology at `0` is `F_0 / im(F_1 → F_0)` (cycles are everything since `F_0 → 0`).
6. `χ_R(G)`: the text defines it for any bounded complex with finite-length homology; only finite
   free complexes (the only ones it is applied to here) are formalized. The `ENat.toNat` in
   `chi` would be junk for infinite length; every use of `chi` is guarded by a
   `HasFiniteLengthHomology` hypothesis (inside `IsDuttaMultiplicity`), and the `toNat`s in
   `reading_dutta_h0` are guarded because `IsShort` and the conclusion of
   `reading_dutta_limit_exists` give finite length (they are anyway finite for short complexes,
   which is part of the theory the text cites).
7. Characteristic `p > 0`: rendered as `[CharP R p]` with `p` prime (`[Fact p.Prime]`), so that
   the Frobenius `x ↦ x^p` is a ring endomorphism (Mathlib's `iterateFrobenius R p n`,
   `x ↦ x^{p^n}`, needs `ExpChar R p`, which follows). A local ring of characteristic a prime
   power `p^e` with `e > 1` has no additive Frobenius; I take "Frobenius endomorphism" in the
   text to mean the ring is of prime characteristic `p`. In the corollary `R` is a domain, so
   its characteristic is automatically prime.
8. `Φ_R^n G`: scalar extension `G ⊗_{R, F^n} R` along the `n`-th Frobenius. For a finite free
   complex with matrix differentials this is the complex with the same ranks and with the
   Frobenius applied entrywise to each matrix; I define it that way (`FreeComplex.frob`) rather
   than via a tensor product, since Mathlib lacks base change of chain complexes along an
   endomorphism in a convenient concrete form.
9. Dutta multiplicity: predicate `IsDuttaMultiplicity p d F c`: every `Φ^n F` has finite-length
   homology and `χ_R(Φ^n F) / p^{nd} → c`. `p^{-nd}` is written as division by `p^{nd}`, with
   `p ≥ 2`, so no division by zero. No `limUnder`.
10. "The limit exists; see IMW": stated as `reading_dutta_limit_exists` for short complexes over
   a Noetherian local ring of characteristic `p` (prime) and dimension `d`. The definition in
   the text is phrased for a finite free bounded complex `G` with finite-length homology
   ("Its Dutta multiplicity"); I chose the weaker short-complex version since the pronoun may
   refer to the short complex `F`, and the cited result's exact hypotheses are not visible.
   Positivity of characteristic and the finiteness of lengths of `H_i(Φ^n F)` are included in
   the conclusion (part of `IsDuttaMultiplicity`).
11. Frobenius homology theorem and (eq:dutta-h0): stated together as `reading_dutta_h0` for
   short complexes over complete Noetherian local rings of characteristic `p`; the first part is
   the cited Roberts theorem (`i > 0` terms tend to zero), the second the consequence
   `χ_∞ = lim p^{-nd} length H_0(Φ^n F)` (rendered: whenever `c` is the Dutta multiplicity, the
   `H_0` sequence tends to `c`). The remark that `H_0` need not be cyclic is reflected by not
   assuming it.
12. "Complete": `IsAdicComplete (maximalIdeal R) R` (Hausdorff and complete in the `𝔪`-adic
   topology). "Domain": `IsDomain R`.
13. Corollary: for any `c` that is `χ_∞^R(F)` and any `e` that is `e(R)`, `e ≤ c` (the displayed
   `χ_∞^R(F) ≥ e(R)`). The excerpt cuts off before the end of the display; I read the display as
   complete.
14. Dimension `d` in the definitions is `dim R`, passed explicitly with the hypothesis
   `ringKrullDim R = d`.

WHAT MATHLIB LACKS (as far as I can see): Hilbert–Samuel multiplicity of a local ring (Mathlib
has Hilbert polynomials for graded modules but not `e(A)` as a normalized leading coefficient or
limit); the Euler characteristic of complexes with finite-length homology; Frobenius base change
of complexes (`Φ^n`); Dutta multiplicity; the notion of a short complex; Roberts' Frobenius
homology theorem. Mathlib has `Module.length`, `ringKrullDim`, `IsLocalRing`, `IsLocalHom`,
`RingHom.Flat`, `IsAdicComplete`, `iterateFrobenius`, and abstract homological complexes in
`CategoryTheory` (not used, in favour of the concrete matrix model).
-/

-- ===== reader B =====

/-! Blind reading B of O104 (Lech's multiplicity conjecture; Dutta multiplicity corollary). -/

open Filter Topology IsLocalRing

namespace ReaderB

/-! ## Hilbert-Samuel multiplicity -/

/-- `IsHSMultiplicity A e`: the Noetherian local ring `A` has Krull dimension `d` (some `d : ℕ`),
all the lengths `length_A (A/𝔞^N)` are finite, and
`d! * length(A/𝔞^N) / N^d → e` as a limit in `ℝ`. This is a predicate, so no junk value
for a limit that may not exist is ever used. -/
def IsHSMultiplicity (A : Type*) [CommRing A] [IsLocalRing A] (e : ℝ) : Prop :=
  ∃ d : ℕ, ringKrullDim A = d ∧
    (∀ N : ℕ, Module.length A (A ⧸ (maximalIdeal A) ^ N) ≠ ⊤) ∧
    Tendsto (fun N : ℕ =>
      (d.factorial : ℝ) * ((Module.length A (A ⧸ (maximalIdeal A) ^ N)).toNat : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 e)

/-- Theorem 1.1 (Lech's conjecture). `R`, `S` nonzero (automatic: local rings are nontrivial)
Noetherian local, `f` a flat local homomorphism: `e(R) ≤ e(S)`. Stated for any real values
`eR`, `eS` that are the multiplicities. -/
theorem reading_lech
    {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) (hflat : f.Flat) [IsLocalHom f]
    (eR eS : ℝ) (hR : IsHSMultiplicity R eR) (hS : IsHSMultiplicity S eS) :
    eR ≤ eS := sorry

/-- Companion (not asked): the multiplicity exists for every Noetherian local ring. -/
theorem reading_hs_multiplicity_exists (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : ∃ e : ℝ, IsHSMultiplicity A e := sorry

/-! ## Short complexes and the Dutta multiplicity -/

/-- A bounded complex of finite free modules `0 → F_d → ⋯ → F_0 → 0` with explicit ranks `r i`
(`F_i = R^(r i)`, zero for `i > d`), and differentials given by matrices:
`D i : F_(i+1) → F_i`, with `D i * D (i+1) = 0`. (Mathlib's `CategoryTheory.ShortComplex` is a
three-term complex and is unrelated to the paper's "short complex".) -/
structure FreeComplex (R : Type*) [CommRing R] (d : ℕ) where
  r : ℕ → ℕ
  r_zero : ∀ i, d < i → r i = 0
  D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R
  D_comp : ∀ i, D i * D (i + 1) = 0

namespace FreeComplex

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Cycles `Z_i ⊆ F_i`: everything for `i = 0`, `ker (D (i-1))` for `i ≥ 1`. -/
def cycles (F : FreeComplex R d) : (i : ℕ) → Submodule R (Fin (F.r i) → R)
  | 0 => ⊤
  | i + 1 => LinearMap.ker (F.D i).mulVecLin

/-- Boundaries `B_i = im (D i : F_(i+1) → F_i)`. -/
def boundaries (F : FreeComplex R d) (i : ℕ) : Submodule R (Fin (F.r i) → R) :=
  LinearMap.range (F.D i).mulVecLin

/-- Homology `H_i(F) = Z_i / B_i`. -/
abbrev homology (F : FreeComplex R d) (i : ℕ) :=
  ↥(F.cycles i) ⧸ (F.boundaries i).submoduleOf (F.cycles i)

/-- Homology modules all have finite length. -/
def FiniteLengthHomology (F : FreeComplex R d) : Prop :=
  ∀ i, Module.length R (F.homology i) ≠ ⊤

/-- `χ_R(F) = ∑_i (-1)^i length_R H_i(F)` (sum over `i ≤ d`; `F_i = 0` for `i > d`). The `toNat`
is harmless exactly under `FiniteLengthHomology`, which every use below assumes. -/
noncomputable def chi (F : FreeComplex R d) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((Module.length R (F.homology i)).toNat : ℤ)

/-- Short complex: finite length homology and `H_0(F) ≠ 0` (nontrivial). -/
def IsShort (F : FreeComplex R d) : Prop :=
  F.FiniteLengthHomology ∧ Nontrivial (F.homology 0)

/-- Scalar extension along a ring endomorphism (free modules keep their ranks, matrices are
mapped entrywise). -/
def map (F : FreeComplex R d) (φ : R →+* R) : FreeComplex R d where
  r := F.r
  r_zero := F.r_zero
  D i := (F.D i).map φ
  D_comp i := by
    rw [← Matrix.map_mul, F.D_comp, Matrix.map_zero _ (map_zero φ)]

/-- `Φ^n F`: scalar extension along the `n`th Frobenius `x ↦ x^(p^n)`. -/
def frob (F : FreeComplex R d) (p : ℕ) [ExpChar R p] (n : ℕ) : FreeComplex R d :=
  F.map (iterateFrobenius R p n)

/-- `IsDuttaMultiplicity p F e`: all `Φ^n F` have finite length homology and
`p^(-n d) χ_R(Φ^n F) → e` as `n → ∞` (predicate form of `χ_∞^R(F) = e`; no `limUnder`). -/
def IsDuttaMultiplicity (p : ℕ) [ExpChar R p] (F : FreeComplex R d) (e : ℝ) : Prop :=
  (∀ n, (F.frob p n).FiniteLengthHomology) ∧
    Tendsto (fun n : ℕ => ((p : ℝ) ^ (n * d))⁻¹ * ((F.frob p n).chi : ℝ)) atTop (𝓝 e)

end FreeComplex

/-- The limit defining `χ_∞` exists (the paper cites [IMW2022, 4.17] for this). -/
theorem reading_dutta_exists (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (hd : ringKrullDim R = d)
    (F : FreeComplex R d) (hF : F.IsShort) :
    ∃ e : ℝ, F.IsDuttaMultiplicity p e := sorry

/-- Corollary: for a complete Noetherian local domain `R` of characteristic `p > 0` and a short
complex `F` over `R` (of length `d = dim R`), `χ_∞^R(F) ≥ e(R)`. -/
theorem reading_dutta_domain
    (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (hd : ringKrullDim R = d)
    (F : FreeComplex R d) (hF : F.IsShort)
    (eR chiInf : ℝ) (hR : IsHSMultiplicity R eR) (hF' : F.IsDuttaMultiplicity p chiInf) :
    eR ≤ chiInf := sorry

/-
AMBIGUITIES AND CHOICES; WHAT MATHLIB LACKS.
* Mathlib lacks: Hilbert-Samuel function/multiplicity e(A) of a local ring; the Frobenius
  homology theorem; Dutta multiplicity; "short complex" in the paper's sense (Mathlib's
  `CategoryTheory.ShortComplex` is three terms and unrelated); Euler characteristic of a
  finite-length-homology complex. Mathlib has: `Module.length` (ℕ∞), `ringKrullDim`
  (`WithBot ℕ∞`), `RingHom.Flat`, `IsLocalHom`, `IsAdicComplete`, `iterateFrobenius`.
* e(A): `d` is the Krull dimension (nat, existentially bound in the predicate with
  `ringKrullDim A = d`); the quotient lengths are asserted finite (true for Noetherian local,
  not proved) so `.toNat` is junk-free; the limit is a `Tendsto` hypothesis in ℝ rather than
  `limUnder`. Theorems take `eR eS` with predicates `IsHSMultiplicity`, i.e. "for all values of
  the limits", which is vacuous only if the limit did not exist; the extra companion theorem
  `reading_hs_multiplicity_exists` states existence (not in the text; the text says "is" the
  limit). Note e(A) is in fact a positive integer; real is used for the limit.
  N^d in the denominator: at N = 0 this is junk but irrelevant to a limit.
* Theorem 1.1 uses `Type*` for the two rings (distinct universes allowed). "Nonzero" is
  automatic from `IsLocalRing`. `f.Flat` is `RingHom.Flat` (S flat as R-module via f), `IsLocalHom f`.
* Short complex (Def): "complex of finite free modules 0→F_d→...→F_0→0" where `d = dim R`
  encoded as `FreeComplex R d` with ranks `r : ℕ → ℕ` (zero beyond d) and differentials as
  matrices (`D i : F_(i+1) → F_i`). The complex is not required to have `d = dim R` in
  the structure; instead the theorems take `hd : ringKrullDim R = d`. Complex vs `d` also appears
  in `p^(-nd)`, which uses the same `d`.
  Homology via explicit cycles/boundaries (H_0 = F_0 / im D_0). "H_0 ≠ 0" = `Nontrivial`.
  `χ_R` is defined only for our complexes, summing over i ≤ d; the definition for "any bounded
  complex with finite-length homology" is only needed for Φ^n F, which is of our form.
* Characteristic p > 0: `Fact p.Prime` with `CharP R p` (as a domain it has prime char; for a
  general local ring the text says "characteristic p > 0", which I read as char p prime, i.e. an
  F_p-algebra; if a local ring of char p^2 were intended Frobenius would not be a ring hom).
  `iterateFrobenius R p n` needs `ExpChar R p`, supplied by the instances.
* `Φ^n F`: scalar extension along the n-th Frobenius endomorphism, which for matrices is applying
  `iterateFrobenius` entrywise (the R-module structure on the target being via Frobenius
  restriction is encoded in this: the base changed complex is `F ⊗_R R` where R acts through
  Frobenius on the second factor).
* χ_∞ as predicate `IsDuttaMultiplicity` (finite-length-homology of all Φ^n F plus a `Tendsto`);
  the text says the limit exists (citing IMW2022) -- `reading_dutta_exists` records that, not
  required.
* Corollary: complete = `IsAdicComplete (maximalIdeal R) R`; domain `IsDomain R`; statement
  `e(R) ≤ χ_∞(F)` through the two predicates. The eq. (dutta-h0) (Roberts) is not stated.
-/

end ReaderB

-- ===== reader C =====

-- Reading C, target O, family `lech` (O104). Written from the excerpt only.
-- Choices and ambiguities are listed in the comment block at the end of the file.

namespace ReaderC

open Filter Topology

/-- The Hilbert-Samuel multiplicity predicate: e is the multiplicity e(R) of a Noetherian
local ring R of dimension d. The dimension is the Krull dimension. The lengths
length(R/m^N) are finite for every N (stated as a conjunct, true for Noetherian local
rings), so the ENat-to-real conversion takes no junk value. The limit is written as a
Tendsto predicate, so no limUnder junk appears. -/
def IsHSMultiplicity (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) (e : ℝ) : Prop :=
  ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞) ∧
  (∀ N : ℕ, Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ N) ≠ ⊤) ∧
  Tendsto (fun N : ℕ =>
      ((d.factorial : ℝ) * ((Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ N)).toNat : ℝ))
        / (N : ℝ) ^ d)
    atTop (𝓝 e)

/-- Theorem (Lech's conjecture). Flat local homomorphism of nonzero Noetherian local rings
R -> S: e(R) <= e(S). The dimensions dR, dS are the Krull dimensions of R and S, and the
multiplicities are given by the predicate above. -/
theorem reading_lech_conjecture :
    ∀ (R S : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Nontrivial R]
      [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Nontrivial S] [Algebra R S],
      IsLocalHom (algebraMap R S) → Module.Flat R S →
      ∀ (dR dS : ℕ) (eR eS : ℝ),
        IsHSMultiplicity R dR eR → IsHSMultiplicity S dS eS → eR ≤ eS := sorry

/-- A finite free complex over R, bounded by d. Its terms are F_i = R^(rk i), and rk i = 0
for i > d, so the complex has the shape 0 -> F_d -> ... -> F_0 -> 0. The matrix diff i is the
differential d_{i+1} : F_{i+1} -> F_i in the column convention (a vector v of length rk(i+1)
goes to diff i *ᵥ v). -/
structure FFComplex (R : Type) [CommRing R] (d : ℕ) where
  rk : ℕ → ℕ
  rk_zero : ∀ i, d < i → rk i = 0
  diff : (i : ℕ) → Matrix (Fin (rk i)) (Fin (rk (i + 1))) R

variable {R : Type} [CommRing R] {d : ℕ}

/-- The complex condition: consecutive differentials compose to zero. -/
def IsComplex (F : FFComplex R d) : Prop :=
  ∀ i, F.diff i * F.diff (i + 1) = 0

/-- The cycles Z_i of F in F_i. For i = 0 this is all of F_0 (there is no F_{-1}); for
i = j + 1 it is the kernel of d_{j+1} = diff j. -/
def FFComplex.cycles (F : FFComplex R d) : (i : ℕ) → Submodule R (Fin (F.rk i) → R)
  | 0 => ⊤
  | j + 1 => LinearMap.ker (Matrix.mulVecLin (F.diff j))

/-- The boundaries B_i of F in F_i: the image of d_{i+1} = diff i. -/
def FFComplex.boundaries (F : FFComplex R d) (i : ℕ) : Submodule R (Fin (F.rk i) → R) :=
  LinearMap.range (Matrix.mulVecLin (F.diff i))

/-- The homology H_i(F) = Z_i / B_i, realized as the quotient of Z_i by the preimage of B_i. -/
abbrev FFComplex.homology (F : FFComplex R d) (i : ℕ) : Type :=
  ↥(F.cycles i) ⧸ ((F.boundaries i).comap (F.cycles i).subtype)

/-- Euler characteristic chi_R(G) = sum_i (-1)^i length(H_i(G)), summed over 0 <= i <= d.
Homology in degrees above d vanishes because the terms vanish there. The toNat conversion
is junk only for infinite length, and the Dutta predicate below requires finite length. -/
noncomputable def FFComplex.euler (F : FFComplex R d) : ℤ :=
  ∑ i ∈ Finset.range (d + 1),
    (-1 : ℤ) ^ i * ((Module.length R (F.homology i)).toNat : ℤ)

/-- Frobenius scalar extension Phi^n F: the same free modules with each matrix entry r replaced by
its image under the n-th Frobenius power r -> r^(p^n) (the ring has characteristic p, so this
is a ring endomorphism). This is base change along F^n for finite free complexes. -/
def FFComplex.frob (p n : ℕ) (F : FFComplex R d) : FFComplex R d where
  rk := F.rk
  rk_zero := F.rk_zero
  diff := fun i => (F.diff i).map (fun r => r ^ (p ^ n))

/-- A short complex over R of dimension d (the paper's notion): a finite free complex
with finite-length homology in every degree and H_0 nonzero. -/
def IsShortComplex (F : FFComplex R d) : Prop :=
  IsComplex F ∧ (∀ i, Module.length R (F.homology i) ≠ ⊤) ∧ ¬ Subsingleton (F.homology 0)

/-- Dutta multiplicity as a predicate: c is the limit of p^(-n d) chi_R(Phi^n F) as n
goes to infinity. The finite-length conjunct makes each chi well defined (the excerpt
requires finite-length homology for chi). The limit is stated by Tendsto, not limUnder. -/
def HasDuttaMultiplicity (p : ℕ) (F : FFComplex R d) (c : ℝ) : Prop :=
  (∀ n i, Module.length R ((F.frob p n).homology i) ≠ ⊤) ∧
  Tendsto (fun n : ℕ => (((p : ℝ) ^ (n * d))⁻¹) * ((((F.frob p n).euler : ℤ)) : ℝ))
    atTop (𝓝 c)

/-- Corollary: for a complete Noetherian local domain R of characteristic p (p prime),
and a short complex F over R, chi_infinity(F) >= e(R), where d = dim R. -/
theorem reading_dutta_domain_corollary :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (p : ℕ) [CharP R p], p.Prime →
      ∀ (d : ℕ) (F : FFComplex R d), IsShortComplex F →
      ∀ (e c : ℝ), IsHSMultiplicity R d e → HasDuttaMultiplicity p F c → e ≤ c := sorry

/-
Ambiguities and choices (reading C, O104):
1. Hilbert-Samuel multiplicity: the limit is a Tendsto predicate IsHSMultiplicity R d e,
   so no junk limit. The dimension d is the Krull dimension (ringKrullDim), and the
   predicate includes ringKrullDim R = d. Module.length is the ENat length. The finiteness
   of R/m^N lengths is a conjunct (true for Noetherian local rings). The factor d! and the
   normalization N^d are as printed. For N = 0 the value 0^d is junk but limits ignore it.
2. Lech's theorem: flat local homomorphism is IsLocalHom (algebraMap R S) together with
   Module.Flat R S. Nonzero means Nontrivial. Dimensions are free parameters tied to the
   predicate. No restriction on residue fields or characteristics is imposed.
3. Short complexes: the paper's complexes of finite free modules are the FFComplex data:
   a free module R^(rk i) in each degree, with rk = 0 above d, and matrix differentials.
   Finite free is built in; the matrix model is a choice. Complex condition: consecutive
   differentials compose to zero. H_0 nonzero is ¬ Subsingleton. Finite length homology is
   Module.length ≠ ⊤.
4. Homology: cycles and boundaries are submodules of F_i = R^(rk i). Degree 0 cycles are
   all of F_0 (the complex ends at F_0 -> 0). H_i = Z_i / B_i is a quotient type.
5. Euler characteristic: a finsum over 0 <= i <= d (d the bound) of (-1)^i length(H_i),
   with toNat. Terms above d vanish, so the truncation loses nothing.
6. Frobenius scalar extension: entrywise r -> r^(p^n) on the matrices. Requires the ring to
   have characteristic p (CharP R p with p prime). The paper says characteristic p > 0; we
   take p prime, since the Frobenius is a ring endomorphism only then.
7. Dutta multiplicity: limit of (p^(n d))^(-1) chi(Phi^n F) as a Tendsto predicate. The
   excerpt says the limit exists (citation); the predicate does not assert existence, so the
   corollary is "for any c with the limit property". If no such c existed, the statement
   would be vacuous; the paper asserts existence, which is not formalized here.
8. Corollary: complete (IsAdicComplete of the maximal ideal), Noetherian local domain of
   characteristic p. The bound is e(R) <= chi_infinity(F) with d = dim R.
9. Mathlib lacks: Hilbert-Samuel multiplicity, Dutta multiplicity, Frobenius base change of
   complexes, and Euler characteristics of complexes with length-valued homology. Module.Flat,
   IsLocalHom, Module.length, ringKrullDim, IsAdicComplete and Matrix.mulVecLin exist and are used.
10. The excerpt's statement "does not require their zeroth homology to be cyclic" is
    the general short-complex setting, which is covered by not assuming cyclicity.
-/

end ReaderC
