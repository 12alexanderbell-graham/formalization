import Mathlib

/-!
Blind reading C of Corollary `r:divisors` (strip zeros of finite-order Hecke L-functions,
and zeros/poles of Artin L-functions, over any number field lie on Re s = 1/2).

All definitions are written from the source's wording and standard meanings.
Claims are `sorry`; definitions contain no `opaque` and no `axiom`.
See the comment block at the end for every ambiguity and choice.
-/

open NumberField
open scoped NumberField
open Classical

namespace ReaderHAC

/-! ### Shared notions -/

/-- Absolute norm `N𝔭 = |𝓞_k / 𝔭|` of a nonzero prime of `𝓞_k`. -/
noncomputable def normP (k : Type) [Field k] [NumberField k]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) : ℕ :=
  Nat.card (𝓞 k ⧸ v.asIdeal)

/-- `u` is a uniformizer of the completion `k_v`: its `v`-adic valuation is the largest
value below `1` (this is the normalization-free meaning of "uniformizer"). -/
def IsUniformizer (k : Type) [Field k] [NumberField k]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) (u : v.adicCompletion k) : Prop :=
  IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation k v u < 1 ∧
    ∀ x : v.adicCompletion k,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation k v x < 1 →
        IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation k v x ≤
          IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation k v u

/-! ### Hecke characters and Hecke L-functions -/

/-- A finite-order Hecke character of `k` is a continuous character of the idele class
group `C_k = 𝔸_k^× / k^×` with values in `ℂ^×` that has finite order. -/
structure IsFiniteOrderHecke (k : Type) [Field k] [NumberField k]
    (χ : IdeleClassGroup (𝓞 k) k →* ℂˣ) : Prop where
  continuous : Continuous (fun x => (χ x : ℂ))
  finite_order : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1

/-- `χ` is unramified at `v` iff it is trivial on the local integral units `𝓞_v^×`,
embedded in the idele class group. -/
def HeckeUnramifiedAt (k : Type) [Field k] [NumberField k]
    (χ : IdeleClassGroup (𝓞 k) k →* ℂˣ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) : Prop :=
  ∀ u : (v.adicCompletion k)ˣ,
    IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation k v (u : v.adicCompletion k) = 1 →
      χ (IdeleClassGroup.ofAdicCompletion (𝓞 k) k v u) = 1

/-- Euler factor of the primitive Hecke L-function of `χ` at `v`, for a chosen uniformizer
`uni v` at `v`: `1 - χ(ι_v(ϖ_v)) N𝔭^{-s}` if `χ` is unramified at `v`, and `1` if it is
ramified (the primitive convention). -/
noncomputable def heckeEuler (k : Type) [Field k] [NumberField k]
    (χ : IdeleClassGroup (𝓞 k) k →* ℂˣ)
    (uni : (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) → (v.adicCompletion k)ˣ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) (s : ℂ) : ℂ :=
  if HeckeUnramifiedAt k χ v then
    1 - (χ (IdeleClassGroup.ofAdicCompletion (𝓞 k) k v (uni v)) : ℂ) *
      ((normP k v : ℂ) ^ (-s))
  else 1

/-- `L` is the Hecke L-function of `χ` (for the chosen uniformizers): `L` is meromorphic on
all of `ℂ` and equals the Euler product on `Re s > 1`. Since `ℂ` is connected, such an `L`
is unique if it exists; the claim quantifies over every such `L`. -/
def IsHeckeContinuation (k : Type) [Field k] [NumberField k]
    (χ : IdeleClassGroup (𝓞 k) k →* ℂˣ)
    (uni : (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) → (v.adicCompletion k)ˣ)
    (L : ℂ → ℂ) : Prop :=
  MeromorphicOn L Set.univ ∧
    ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (heckeEuler k χ uni v s)⁻¹) (L s)

/-- Corollary `r:divisors`, first half. -/
theorem reading_hecke (k : Type) [Field k] [NumberField k]
    (χ : IdeleClassGroup (𝓞 k) k →* ℂˣ) (hχ : IsFiniteOrderHecke k χ)
    (uni : (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) → (v.adicCompletion k)ˣ)
    (huni : ∀ v, IsUniformizer k v (uni v))
    (L : ℂ → ℂ) (hL : IsHeckeContinuation k χ uni L)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : 0 < meromorphicOrderAt L s) :
    s.re = 1 / 2 := by
  sorry

/-! ### Artin L-functions -/

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

/-- `σ ∈ Gal(K/k)` is an arithmetic Frobenius at the prime `Q` of `𝓞_K` (lying over a prime of
`𝓞_k` with norm `N`): `σ x ≡ x^N mod Q` for all integral `x`. -/
def IsArithFrobAt (σ : K ≃ₐ[k] K) (Q : Ideal (𝓞 K)) (N : ℕ) : Prop :=
  ∀ x : 𝓞 K, ∃ y : 𝓞 K, (y : K) = σ (x : K) ∧ y - x ^ N ∈ Q

/-- The inertia group of `Q`: those `g` acting trivially on `𝓞_K / Q`. -/
def inertiaSet (Q : Ideal (𝓞 K)) : Set (K ≃ₐ[k] K) :=
  {g | ∀ x : 𝓞 K, ∃ y : 𝓞 K, (y : K) = g (x : K) ∧ y - x ∈ Q}

/-- The averaging idempotent `P = |I|⁻¹ ∑_{g ∈ I} ρ(g)`; its image is the inertia invariants
`V^I` (`I` finite, characteristic zero). -/
noncomputable def invProj (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V) (Q : Ideal (𝓞 K)) : V →ₗ[ℂ] V :=
  (Nat.card (inertiaSet k K Q) : ℂ)⁻¹ • ∑ᶠ g ∈ inertiaSet k K Q, ρ g

/-- Artin Euler factor `det(1 - ρ(σ) N^{-s} | V^I)`, computed on all of `V` as
`det(1 - N^{-s} ρ(σ) P)`. This agrees with the restriction to `V^I` because `σ` normalizes `I`
(so `ρ(σ)P` is `ρ(σ)|_{V^I}` on `V^I` and `0` on a complement). -/
noncomputable def artinEuler (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V) (Q : Ideal (𝓞 K)) (σ : K ≃ₐ[k] K) (N : ℕ) (s : ℂ) : ℂ :=
  LinearMap.det
    (1 - ((N : ℂ) ^ (-s)) • ((ρ σ).comp (invProj k K V ρ Q)))

/-- `L` is the Artin L-function of `ρ` for the chosen primes `Q v` and Frobenius lifts `σ v`:
`L` is meromorphic on `ℂ` and equals the Euler product over the primes `v` of `k` on `Re s > 1`. -/
def IsArtinContinuation (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V)
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 k) → Ideal (𝓞 K))
    (σ : IsDedekindDomain.HeightOneSpectrum (𝓞 k) → K ≃ₐ[k] K)
    (L : ℂ → ℂ) : Prop :=
  MeromorphicOn L Set.univ ∧
    ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (artinEuler k K V ρ (Q v) (σ v) (normP k v) s)⁻¹) (L s)

/-- Corollary `r:divisors`, second half. -/
theorem reading_artin (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V)
    (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 k) → Ideal (𝓞 K))
    (hQ : ∀ v, (Q v).IsPrime ∧ Ideal.comap (algebraMap (𝓞 k) (𝓞 K)) (Q v) = v.asIdeal)
    (σ : IsDedekindDomain.HeightOneSpectrum (𝓞 k) → K ≃ₐ[k] K)
    (hσ : ∀ v, IsArithFrobAt k K (σ v) (Q v) (normP k v))
    (L : ℂ → ℂ) (hL : IsArtinContinuation k K V ρ Q σ L)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : meromorphicOrderAt L s ≠ 0) :
    s.re = 1 / 2 := by
  sorry

end ReaderHAC

/-!
## Comment block: ambiguities and choices

Hecke (`reading_hecke`)
- Object: a finite-order Hecke character is a continuous, finite-order character
  `χ : C_k → ℂ^×` of the idele class group `C_k = IdeleClassGroup (𝓞 k) k` (Mathlib's
  `𝔸^× / k^×`). Equivalent to the usual Hecke characters of finite order (class field theory).
  Continuity is stated with the topology Mathlib puts on `ℂ`; I did not check that Mathlib gives
  `IdeleClassGroup` a topology compatible with the source's idele topology beyond what the
  definition needs.
- Euler factors: at unramified `v`, `1 - χ(ι_v ϖ_v) N𝔭^{-s}`; at ramified `v` the factor is `1`.
  "Ramified" means `χ` is nontrivial on `𝓞_v^×` (conductor exponent ≥ 1). This is the primitive
  L-function: the source's "primitive Hecke L-functions" are exactly those with ramified factors
  removed by the local convention `L_v = 1`. Archimedean (Gamma) factors are omitted; they have no
  zeros and only poles at non-positive integers, outside the strip, so omitting them does not
  change the claim. The uniformizer is a parameter `uni` constrained by `IsUniformizer`; the
  unramified factor does not depend on that choice.
- Imprimitive / "omitting finitely many Euler factors": the source says omitting finitely many
  factors can add zeros only on `Re s = 0`. This tells me the claim is meant for the full
  (primitive) L-functions as a whole; I did not formalize the imprimitive variants. The
  statement only claims the line `Re s = 1/2` for the strip zeros of the primitive `L` as defined.
  Caution: a reader who reads "all zeros" as covering every Euler-factor truncation would get a
  stronger claim; I read the corollary as about the primitive functions only.
- Continuation: `IsHeckeContinuation` requires `L` to be meromorphic on all of `ℂ` and to equal the
  Euler product on `Re s > 1`. Uniqueness holds by the identity theorem; the claim quantifies over
  every such `L`. Existence of such an `L` (Hecke's theorem) is not asserted; if none existed the
  claim would be vacuous, so the reader should be aware it is a hypothesis-form claim.
- "Zero": `0 < meromorphicOrderAt L s` (order of vanishing, with `⊤` counted as a zero).

Artin (`reading_artin`)
- Extension: `K/k` finite Galois, `Gal = K ≃ₐ[k] K`, base `k` any number field.
- Representation: `ρ : Representation ℂ Gal V` with `V` finite-dimensional complex (Mathlib's
  `G →* (V →ₗ V)`).
- Frobenius: arithmetic, `σ x ≡ x^N mod Q` for integral `x` (`IsArithFrobAt`, written by hand; I
  did not use Mathlib's `AlgHom.IsArithFrobAt` because the `MulSemiringAction` instance on `𝓞_K`
  was not checked). The Frobenius is a choice per prime `v` of `k`, with `Q v` a chosen prime of
  `𝓞_K` over `v`. The claim quantifies over all such choices. Independence of the choice (of `Q`
  and of the Frobenius lift) is a theorem about the Euler factor and is not formalized here: the
  lift is irrelevant because `ρ(σ g) P = ρ(σ) P` for `g ∈ I`, and changing `Q` conjugates by an
  element of `Gal`, which leaves `det` invariant.
- Inertia: `I_Q = {g : g acts trivially on 𝓞_K/Q}` (defined by hand, not Mathlib's
  `Ideal.inertia`, which is stated for a different setting: `Ideal.inertia G I` with the Galois
  action on a ring). `I_Q` is finite since `Gal` is finite.
- Inertia invariants: `V^I` is computed via the averaging projector `P`. The Euler factor
  `det(1 - N^{-s} ρ(σ) P)` on all of `V` equals `det(1 - N^{-s} ρ(σ)|V^I)` provided `σ` normalizes `I`
  (true for a Frobenius in the decomposition group). I did not prove this equality; it is a
  modelling choice that makes the definition total.
- Euler product over all primes `v` of `k`, including ramified ones (the factor is then the
  `V^I` determinant, the standard Artin L-function). No archimedean factors (non-completed).
- Zero or pole: `meromorphicOrderAt L s ≠ 0`. A zero is order `> 0`, a pole is order `< 0`.
  `⊤` (identically zero near `s`) is counted as a zero; it does not arise for the Euler product
  because the Euler factors are nonzero, but I did not prove that.
- Galois group finiteness: taken from `FiniteDimensional k K`, `IsGalois`, which give
  `Finite (K ≃ₐ[k] K)`; `finsum` relies on it.

Strip and line
- Strip `0 < Re s < 1`, line `Re s = 1/2`, both as hypotheses in the theorems (`h0`, `h1`, and the
  conclusion `s.re = 1 / 2`).

Names checked in Mathlib (pin): `NumberField.IdeleClassGroup` (in
`NumberTheory/NumberField/AdeleRing.lean`), `NumberField.IdeleClassGroup.ofAdicCompletion`,
`IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation`, `Representation` (abbrev
`G →* V →ₗ[k] V`), `meromorphicOrderAt`, `MeromorphicOn`, `HasProd`, `Ideal.comap`, `Ideal.absNorm`
(not used; `normP` is `Nat.card` by hand). `Mathlib/RingTheory/Frobenius.lean` has
`AlgHom.IsArithFrobAt` and `IsArithFrobAt` for `MulSemiringAction`; not used.

Not claimed: that the Hecke claim is the source's full statement over all Hecke L-functions
(including imprimitive ones via the factor-removal remark); the source's corollary is about
primitive Hecke L-functions and the Brauer-induction Artin factorization, which I did not formalize.
-/
