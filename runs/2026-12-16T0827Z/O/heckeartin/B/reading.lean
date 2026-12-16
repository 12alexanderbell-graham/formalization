import Mathlib

open NumberField IsDedekindDomain

namespace ReaderHAB

/-! ## The strip and the line -/

/-- The open critical strip `0 < Re s < 1`. -/
def strip : Set ℂ := {s | 0 < s.re ∧ s.re < 1}

/-- The critical line `Re s = 1/2`. -/
def critLine : Set ℂ := {s | s.re = 1 / 2}

/-! ## Zeros and poles of a meromorphic function (by order) -/

/-- `s` is a zero of the meromorphic function `F`: positive order. -/
def IsZeroOf (F : ℂ → ℂ) (s : ℂ) : Prop := 0 < meromorphicOrderAt F s

/-- `s` is a pole of the meromorphic function `F`: negative order. -/
def IsPoleOf (F : ℂ → ℂ) (s : ℂ) : Prop := meromorphicOrderAt F s < 0

/-- `F` is a meromorphic continuation to all of `ℂ` of the Euler product with local factors
`E v s`: `F` is meromorphic on `ℂ`, and for `Re s > 1` the family `E · s` has product `F s`
(unconditional convergence, `HasProd`). -/
def IsEulerContinuation {ι : Type*} (E : ι → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  MeromorphicOn F Set.univ ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v => E v s) (F s)

/-! ## Finite-order Hecke characters (idelic) -/

section Hecke

variable (K : Type*) [Field K] [NumberField K]

/-- A finite-order Hecke character of `K`: a continuous character of the idele group
`𝔸_K^×` into `ℂ^×`, trivial on the principal ideles `K^×`, of finite order. -/
structure FinOrdHecke where
  toChar : ContinuousMonoidHom (IdeleGroup (𝓞 K) K) ℂˣ
  trivial_on_principal : ∀ x : Kˣ, toChar (IdeleGroup.unitEmbedding (𝓞 K) K x) = 1
  finite_order : ∃ n : ℕ, 0 < n ∧ ∀ g, toChar g ^ n = 1

variable {K}

open scoped Classical in
/-- A chosen uniformizer of the completion at `v`, as a unit of `K_v`
(valuation `exp (-1)`); the `1` branch is never used (a uniformizer exists). -/
noncomputable def uniformizer (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
  if h : ∃ u : (v.adicCompletion K)ˣ,
      Valued.v (u : v.adicCompletion K) = WithZero.exp (-1 : ℤ) then Classical.choose h else 1

/-- `χ` is unramified at the finite place `v`: trivial on the local units `O_v^×`. -/
def FinOrdHecke.Unramified (χ : FinOrdHecke K) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 →
    χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = 1

/-- Local Euler factor of the (primitive) Hecke L-function: at an unramified `v`,
`(1 - χ(ϖ_v) Nv^{-s})⁻¹`; at a ramified `v`, `1`. -/
noncomputable def FinOrdHecke.eulerFactor (χ : FinOrdHecke K) (v : HeightOneSpectrum (𝓞 K))
    (s : ℂ) : ℂ := by
  classical
  exact if χ.Unramified v then
    (1 - ((χ.toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v (uniformizer v)) : ℂˣ) : ℂ)
      * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))⁻¹
  else 1

/-- Euler factors with the places in `S` omitted (imprimitive L-function). -/
noncomputable def FinOrdHecke.eulerFactorOmit (χ : FinOrdHecke K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ := by
  classical
  exact if v ∈ S then 1 else χ.eulerFactor v s

end Hecke

/-- Corollary `r:divisors`, first half. For every number field `K`, every finite-order Hecke
character `χ`, every meromorphic continuation `F` of its (primitive) L-function, every zero of `F`
in the open strip lies on `Re s = 1/2`. -/
theorem reading_hecke (K : Type*) [Field K] [NumberField K] (χ : FinOrdHecke K) (F : ℂ → ℂ)
    (hF : IsEulerContinuation χ.eulerFactor F) :
    ∀ s ∈ strip, IsZeroOf F s → s ∈ critLine := sorry

/-- Imprimitive variant: finitely many Euler factors omitted. -/
theorem reading_hecke_omit (K : Type*) [Field K] [NumberField K] (χ : FinOrdHecke K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (F : ℂ → ℂ)
    (hF : IsEulerContinuation (χ.eulerFactorOmit S) F) :
    ∀ s ∈ strip, IsZeroOf F s → s ∈ critLine := sorry

/-- Non-vacuity (Hecke): a meromorphic continuation exists. -/
theorem reading_hecke_exists (K : Type*) [Field K] [NumberField K] (χ : FinOrdHecke K) :
    ∃ F : ℂ → ℂ, IsEulerContinuation χ.eulerFactor F := sorry

/-! ## Artin L-functions -/

section Artin

variable (k K : Type*) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] [FiniteDimensional k K]

/-- The subspace `V^I` of vectors fixed by `ρ(g)` for all `g ∈ I`. -/
def invSub {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (I : Subgroup G) : Submodule ℂ V :=
  ⨅ g ∈ I, LinearMap.ker (ρ g - LinearMap.id)

/-- `det(1 - ρ(φ) · c | V^I)`, set to `1` in the (impossible for a Frobenius) case where `ρ(φ)`
does not preserve `V^I`. -/
noncomputable def detOnInv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (I : Subgroup G) (φ : G) (c : ℂ) : ℂ := by
  classical
  exact if h : ∀ x ∈ invSub ρ I, ρ φ x ∈ invSub ρ I then
    LinearMap.det ((1 : Module.End ℂ (invSub ρ I)) - c • (ρ φ).restrict h)
  else 1

/-- Artin Euler factor at the prime `v` of `k` for a representation `ρ` of `Gal(K/k)`:
choose a prime `P` of `K` above `v` and an arithmetic Frobenius `φ` at `P`, and take
`det(1 - ρ(φ) Nv^{-s} | V^{I_P})⁻¹` (independent of the choices). -/
noncomputable def artinEuler {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V) (v : HeightOneSpectrum (𝓞 k)) (s : ℂ) : ℂ := by
  classical
  exact if hP : ∃ P : HeightOneSpectrum (𝓞 K), P.asIdeal.under (𝓞 k) = v.asIdeal then
    (if hφ : ∃ φ : K ≃ₐ[k] K, IsArithFrobAt (𝓞 k) φ (Classical.choose hP).asIdeal then
      (detOnInv ρ (Ideal.inertia (K ≃ₐ[k] K) (Classical.choose hP).asIdeal)
        (Classical.choose hφ) (((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)))⁻¹
     else 1)
  else 1

end Artin

/-- Corollary `r:divisors`, second half. For number fields `k ⊆ K` with `K/k` finite Galois, every
finite-dimensional complex representation of `Gal(K/k)`, every meromorphic continuation of its
Artin L-function: all zeros and poles in the open strip lie on `Re s = 1/2`. -/
theorem reading_artin (k K : Type*) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] [FiniteDimensional k K]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V) (F : ℂ → ℂ)
    (hF : IsEulerContinuation (artinEuler k K ρ) F) :
    ∀ s ∈ strip, (IsZeroOf F s ∨ IsPoleOf F s) → s ∈ critLine := sorry

/-- Non-vacuity (Artin, Brauer): a meromorphic continuation exists. -/
theorem reading_artin_exists (k K : Type*) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] [FiniteDimensional k K]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[k] K) V) :
    ∃ F : ℂ → ℂ, IsEulerContinuation (artinEuler k K ρ) F := sorry

/-!
## Ambiguities and choices

* Hecke character: idelic, continuous hom `IdeleGroup (𝓞 K) K → ℂˣ` trivial on `Kˣ`, of finite
  order (exists n>0 with χ^n=1). Equivalent to finite-order characters of ray class groups (the
  source goes via class field theory). Archimedean components are included automatically.
* Euler factors: such a character is its own primitive character; unramified iff trivial on the
  local units; factor 1 at ramified places; `χ(ϖ_v)` independent of uniformizer when unramified
  (the choice is `Classical.choose`). So `reading_hecke` covers exactly primitive L-functions.
  The proof's remark "omitting finitely many Euler factors adds zeros only on Re s = 0" says the
  claim also holds for imprimitive L-functions; I add `reading_hecke_omit` (S arbitrary finite
  set of omitted places, S = ∅ gives the primitive case). It is not easier than the source: the
  omitted factors have no zeros in 0<Re s<1 (|χ(ϖ)|=1) so the statements are equivalent.
* Continuation: the theorems quantify over EVERY meromorphic `F` on ℂ with HasProd Euler product
  for Re s>1; uniqueness (identity theorem) makes this the same as the unique continuation. They
  assume, not assert, existence; vacuity is excluded by the auxiliary `*_exists` theorems (Hecke;
  Brauer). Zero/pole mean positive/negative `meromorphicOrderAt` (values are unreliable at
  removable points; F is not identically zero since the Euler product is nonzero for Re s>1).
  `HasProd` is unconditional product over all nonzero primes.
* The Hecke `L` for trivial χ is ζ_K (pole at 1, outside the strip), no special handling.
* Artin: `K/k` finite Galois of number fields (`k` arbitrary, "over any number field"), ρ a
  `Representation ℂ (K ≃ₐ[k] K) V` with V finite-dim (V : Type; universe fixed to 0).
  Euler factor `det(1 - ρ(Frob_P) Nv^{-s} | V^{I_P})⁻¹` with `Ideal.inertia` and arithmetic
  Frobenius (`IsArithFrobAt`). Arithmetic vs geometric differs by passing to the contragredient;
  the set of all ρ is closed under that, so the claim is unaffected. Independence of P and of
  Frobenius is mathematically true but not proved/assumed here: choice via `Classical.choose`
  inside `dite`s whose fallback `1` branches are never taken for genuine data (primes above always
  exist; Frobenius exists; ρ(φ) preserves V^I since the decomposition group normalizes I).
  Norm is `Ideal.absNorm` of the prime of `k` below.
* Strip and line as sets `0<Re s<1`, `Re s = 1/2` (open strip).
* The source's reduction to Hecke L-functions (Brauer induction) is not part of the statement.
* Source leaves open: poles of Hecke L-functions on the line (not excluded by the paper's method,
  and Hecke L for nontrivial χ is entire anyway); whether "Artin L-functions" includes
  non-faithful ρ (yes, all ρ here).
-/

end ReaderHAB
