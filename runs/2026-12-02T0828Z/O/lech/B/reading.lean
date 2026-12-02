import Mathlib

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
