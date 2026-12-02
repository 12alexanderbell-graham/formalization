import Mathlib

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
