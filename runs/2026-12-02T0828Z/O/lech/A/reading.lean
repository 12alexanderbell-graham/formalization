import Mathlib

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
