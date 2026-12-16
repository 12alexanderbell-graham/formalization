import Mathlib

/-!
Blind reading A of Corollary `r:divisors` ("The extended Riemann hypothesis for Dedekind zeta
functions"): in the strip `0 < Re s < 1`, all zeros of finite-order Hecke L-functions and all
zeros and poles of Artin L-functions over any number field lie on `Re s = 1/2`.

Every definition below is written from the source and the standard meaning of the words.
See the comment block at the end of the file for ambiguities and choices.
-/

namespace ReaderHAA

open NumberField IsDedekindDomain

/-! ### The strip and the critical line -/

/-- The open critical strip `0 < Re s < 1`. -/
def criticalStrip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}

/-- The half plane `Re s > 0` (a connected open set containing the strip and the half plane of
absolute convergence `Re s > 1`; meromorphic continuations are taken on it). -/
def rightHalfPlane : Set ℂ := {s | 0 < s.re}

/-! ### Finite-order Hecke characters, as ray class characters -/

/-- A finite-order Hecke character of the number field `K`, in Hecke's ideal-theoretic form:
a character of the ray class group modulo `𝔪 · 𝔪∞`, where `𝔪` is a nonzero integral ideal
(the finite part of the modulus) and `𝔪∞` a set of real places (the infinite part), extended by
`0` to integral ideals not coprime to `𝔪` (the usual convention, so that the Euler factor at a
prime dividing `𝔪` is `1`).

Concretely `χ` is a function on nonzero integral ideals which is multiplicative, takes the
value `1` on `𝒪_K`, vanishes exactly on the ideals not coprime to `𝔪`, has finite order on the
ideals coprime to `𝔪`, and is trivial on the principal ideals `(α)` with `α ∈ 𝒪_K`,
`α ≡ 1 mod 𝔪` and `α` positive at every real place of `𝔪∞`.  (These integral principal ideals
generate the ray `P_{𝔪,1}`, so this is exactly a character of `I^𝔪 / P_{𝔪,1}`; the value
on the zero ideal is irrelevant and unconstrained.)  Not required to be primitive. -/
structure FiniteOrderHeckeCharacter (K : Type*) [Field K] [NumberField K] where
  /-- finite part of the modulus -/
  modulus : Ideal (𝓞 K)
  modulus_ne_bot : modulus ≠ ⊥
  /-- infinite part of the modulus: a set of real places -/
  realPlaces : Set {v : InfinitePlace K // v.IsReal}
  /-- the character, on integral ideals -/
  toFun : Ideal (𝓞 K) → ℂ
  map_top : toFun ⊤ = 1
  map_mul : ∀ a b : Ideal (𝓞 K), a ≠ ⊥ → b ≠ ⊥ → toFun (a * b) = toFun a * toFun b
  eq_zero_iff : ∀ a : Ideal (𝓞 K), a ≠ ⊥ → (toFun a = 0 ↔ a ⊔ modulus ≠ ⊤)
  finite_order : ∃ n : ℕ, 0 < n ∧
    ∀ a : Ideal (𝓞 K), a ≠ ⊥ → a ⊔ modulus = ⊤ → toFun a ^ n = 1
  trivial_on_ray : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ modulus →
    (∀ v ∈ realPlaces, 0 < InfinitePlace.embedding_of_isReal v.2 (α : K)) →
    toFun (Ideal.span {α}) = 1

/-- `f` agrees with the Euler product of the Hecke L-function of `χ` on `Re s > 1`:
`L(s, χ) = ∏_𝔭 (1 - χ(𝔭) N𝔭^{-s})^{-1}`, the product over the nonzero primes of `𝒪_K`
(unconditional convergence, `HasProd`). -/
def IsHeckeEulerProduct {K : Type*} [Field K] [NumberField K]
    (χ : FiniteOrderHeckeCharacter K) (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    HasProd (fun 𝔭 : HeightOneSpectrum (𝓞 K) =>
      (1 - χ.toFun 𝔭.asIdeal * ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹) (f s)

/-! ### Artin L-functions -/

section Artin

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

/-- `P` (an ideal of `𝒪_K`) lies over the ideal `𝔭` of `𝒪_k`: `P ∩ 𝒪_k = 𝔭`. -/
def LiesOver (P : Ideal (𝓞 K)) (𝔭 : Ideal (𝓞 k)) : Prop :=
  ∀ x : 𝓞 k, x ∈ 𝔭 ↔ ∃ y ∈ P, (y : K) = algebraMap k K (x : k)

/-- `σ` lies in the inertia group of `P`: `σ x ≡ x mod P` for all `x ∈ 𝒪_K`. -/
def IsInertia (P : Ideal (𝓞 K)) (σ : K ≃ₐ[k] K) : Prop :=
  ∀ x : 𝓞 K, ∃ y ∈ P, σ (x : K) = (x : K) + (y : K)

/-- `σ` is an arithmetic Frobenius at `P` for the residue cardinality `q = N𝔭`:
`σ x ≡ x ^ q mod P` for all `x ∈ 𝒪_K` (this forces `σ P = P`, i.e. `σ` lies in the
decomposition group; `σ` is determined modulo the inertia group). -/
def IsArithFrobenius (P : Ideal (𝓞 K)) (q : ℕ) (σ : K ≃ₐ[k] K) : Prop :=
  ∀ x : 𝓞 K, ∃ y ∈ P, σ (x : K) = (x : K) ^ q + (y : K)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The inertia invariants `V^{I_P} = {v | ρ(σ) v = v for all σ ∈ I_P}`. -/
def inertiaInvariants (ρ : Representation ℂ (K ≃ₐ[k] K) V) (P : Ideal (𝓞 K)) : Submodule ℂ V :=
  ⨅ (σ : K ≃ₐ[k] K) (_ : IsInertia P σ), LinearMap.ker (ρ σ - LinearMap.id)

/-- `c` is the local Euler factor `det(1 - ρ(Frob_𝔓) N𝔭^{-s} | V^{I_𝔓})` at the prime `𝔭`
of `𝒪_k`: for EVERY prime `𝔓` of `𝒪_K` above `𝔭`, every arithmetic Frobenius `F` at `𝔓`
(and every proof that `ρ(F)` preserves `V^{I_𝔓}`), `c` equals that determinant.  (The
determinant is independent of these choices; this is a theorem, not assumed elsewhere: if it
failed, no `f` would satisfy `IsArtinEulerProduct`, and the existence half of
`reading_artin` would be false, not vacuous.) -/
def IsArtinLocalFactor (ρ : Representation ℂ (K ≃ₐ[k] K) V) (𝔭 : HeightOneSpectrum (𝓞 k))
    (s : ℂ) (c : ℂ) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → LiesOver P 𝔭.asIdeal →
  ∀ F : K ≃ₐ[k] K, IsArithFrobenius P (Ideal.absNorm 𝔭.asIdeal) F →
  ∀ h : ∀ v ∈ inertiaInvariants ρ P, ρ F v ∈ inertiaInvariants ρ P,
    c = LinearMap.det
      (1 - ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ^ (-s) • (ρ F).restrict h)

/-- `f` agrees with the Euler product of the Artin L-function of `ρ` on `Re s > 1`:
`L(s, ρ) = ∏_𝔭 det(1 - ρ(Frob_𝔓) N𝔭^{-s} | V^{I_𝔓})^{-1}` over the nonzero primes `𝔭` of
`𝒪_k` (unconditional convergence, `HasProd`). -/
def IsArtinEulerProduct (ρ : Representation ℂ (K ≃ₐ[k] K) V) (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    ∃ c : HeightOneSpectrum (𝓞 k) → ℂ,
      (∀ 𝔭, IsArtinLocalFactor ρ 𝔭 s (c 𝔭)) ∧ HasProd (fun 𝔭 => (c 𝔭)⁻¹) (f s)

end Artin

/-! ### The claims -/

/-- Corollary `r:divisors`, first half.  Over any number field `K`, for every finite-order Hecke
character `χ` (any modulus, primitive or not): the Hecke L-function has a meromorphic
continuation to `ℂ`, and for every function `f` meromorphic on `Re s > 0` that agrees with the
Euler product on `Re s > 1`, every zero of `f` in the strip `0 < Re s < 1` (order `> 0`)
lies on `Re s = 1/2`. -/
theorem reading_hecke (K : Type*) [Field K] [NumberField K]
    (χ : FiniteOrderHeckeCharacter K) :
    (∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧ IsHeckeEulerProduct χ f) ∧
    ∀ f : ℂ → ℂ, MeromorphicOn f rightHalfPlane → IsHeckeEulerProduct χ f →
      ∀ s ∈ criticalStrip, 0 < meromorphicOrderAt f s → s.re = 1 / 2 := sorry

/-- Corollary `r:divisors`, second half.  Over any number field `k`, for every finite Galois
extension `K/k` and every finite-dimensional complex representation `ρ` of `Gal(K/k)`: the
Artin L-function has a meromorphic continuation to `ℂ`, and for every function `f` meromorphic
on `Re s > 0` that agrees with the Euler product on `Re s > 1`, every zero (order `> 0`) and
every pole (order `< 0`) of `f` in the strip `0 < Re s < 1` lies on `Re s = 1/2`. -/
theorem reading_artin (k K : Type*) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V) :
    (∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧ IsArtinEulerProduct ρ f) ∧
    ∀ f : ℂ → ℂ, MeromorphicOn f rightHalfPlane → IsArtinEulerProduct ρ f →
      ∀ s ∈ criticalStrip, meromorphicOrderAt f s ≠ 0 → s.re = 1 / 2 := sorry

/-
## Ambiguities, choices, and what the source leaves open

1. Finite-order Hecke character.  I use the ideal-theoretic form (a character of a ray class
   group `I^𝔪 / P_{𝔪,1}`, modulus `𝔪 · 𝔪∞`), not idèle class characters, because Mathlib has no
   ready idèle class group with the local unit embeddings needed to say "unramified at 𝔭" and
   "ψ(π_𝔭)".  Equivalence: finite-order idèle class characters ↔ primitive ray class
   characters (conductor), with matching Euler factors (both 1 at ramified primes); every
   ray class character is of finite order (ray class groups are finite), so the field
   `finite_order` is redundant but kept to say "finite order" explicitly.  Ray triviality is
   imposed only on `(α)` for INTEGRAL `α ≡ 1 mod 𝔪`, positive at `𝔪∞`; these generate
   `P_{𝔪,1}` (write `α ∈ K_{𝔪,1}` as `β/γ` with `γ ∈ 𝔡_α`, `γ ≡ 1 mod 𝔪`, `γ ≫ 0` by CRT),
   so the condition is the standard one, not weaker.  `χ` is defined on integral ideals only
   (a monoid character, which extends uniquely to `I^𝔪`).
   Could it make the claim easier?  No: the class contains every primitive character (take
   `𝔪` = conductor) and every imprimitive one, so it is at least as large as the source's.

2. Ramified Euler factors, primitivity.  Imprimitive characters get factor `1` at every
   `𝔭 | 𝔪` (`χ(𝔭) = 0`).  The proof works with primitive L-functions and says "Omitting
   finitely many Euler factors can add zeros only on Re s = 0": the missing factors
   `(1 - χ_prim(𝔭) N𝔭^{-s})` vanish only on `Re s = 0` (|χ_prim(𝔭)| = 1), so the corollary
   is meant to cover imprimitive L-functions too.  My reading therefore quantifies over ALL
   moduli (primitive and imprimitive), which is the stronger reading.

3. "The L-function" on the strip.  The Euler product converges only for `Re s > 1`.  Each
   claim has two conjuncts: (a) EXISTENCE of a function meromorphic on all of `ℂ` agreeing with
   the Euler product on `Re s > 1` (Hecke's continuation, resp. Artin–Brauer's; classical,
   presupposed and not proved by the paper, included so the second conjunct cannot be
   vacuous); (b) for EVERY function meromorphic on the connected open half plane `Re s > 0`
   agreeing with the Euler product on `Re s > 1`, the location statement.  (b) quantifies over
   every continuation, so uniqueness is not assumed; by the identity theorem any two such
   functions agree off a discrete set, so they have the same orders.  Domain `Re s > 0`
   (rather than `ℂ`) only enlarges the class in (b).

4. "Zero" and "pole".  Measured by `meromorphicOrderAt f s : WithTop ℤ`: zero = order `> 0`
   (including `⊤`, impossible here since `f ≢ 0`), pole = order `< 0`.  I use orders, not
   values `f s = 0`, because a meromorphic `f` in Mathlib is only meaningful up to its values
   at isolated points: with (b) quantifying over every such `f`, a value-based statement would
   be false (modify `f` at one point).  For Hecke only zeros are claimed (`0 < order`); the
   source says the primitive ones are holomorphic in the strip anyway.  For Artin both zeros and
   poles (`order ≠ 0`).  The source notes its argument does not exclude poles ON the line;
   the claim allows them.

5. Artin L-functions.  Base field `k`: any number field; `K/k` finite Galois (`IsGalois`,
   `FiniteDimensional`), `K` a number field; `V` any finite-dimensional complex vector space,
   `ρ : Gal(K/k) → GL(V)` any representation (continuity is automatic for a finite group).
   Euler factor at each nonzero prime `𝔭` of `𝒪_k`: `det(1 - ρ(F) N𝔭^{-s} | V^{I_𝔓})` with
   `𝔓 | 𝔭`, `I_𝔓 = {σ | σx ≡ x mod 𝔓 ∀ x ∈ 𝒪_K}`, `F` an ARITHMETIC Frobenius
   (`F x ≡ x^{N𝔭} mod 𝔓`).  Independence of `𝔓` (conjugation) and of `F` modulo inertia
   is handled by requiring the local value to equal the determinant for EVERY choice; if
   that were inconsistent, (a) would fail (the theorem would be false, not vacuous).  The
   restriction `(ρ F).restrict h` needs a proof `h` that `ρ(F)` preserves `V^{I}`; I
   quantify over `h` (it always exists since `F` normalises `I_𝔓`).  Geometric vs
   arithmetic Frobenius: the geometric convention gives `L(s, ρ^∨)`; as the claim
   quantifies over all `ρ` and `ρ ↦ ρ^∨` is a bijection, the two readings are equivalent.
   Ramified primes are included (factor on inertia invariants, possibly `1` if `V^I = 0`);
   no Euler factors at infinity (the finite L-function, as in the source's Euler products).

6. Strip and line.  `0 < Re s < 1` open; line `Re s = 1/2`.

7. Left open by the source: the meaning of "Hecke L-function" for imprimitive characters (I
   include them, per item 2); whether the characters are idèle or ideal characters (item 1);
   the normalisation of Frobenius (item 5); the continuation domain (item 3).
   Not claimed: absence of poles on the line, simplicity of zeros, anything for Re s ≤ 0 or
   Re s ≥ 1.
-/

end ReaderHAA
