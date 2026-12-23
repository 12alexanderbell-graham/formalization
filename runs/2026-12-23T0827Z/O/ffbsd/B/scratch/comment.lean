
/-!
# Justification of the choices (reader B)

**Global function field, curve, places.** A global function field is `D.K = k(C)` for
`D : CurveData`: `k` a finite field, `C` a smooth (relative dimension 1), proper, geometrically
integral `k`-scheme (so `k` is the constant field of `K`: it is algebraically closed in
`k(C)` by geometric integrality; `C` is the smooth projective model).  `K` is *literally*
`C.functionField` (stalk at the generic point).  Every global function field is of this form and
`(k, C)` is determined by `K` up to unique isomorphism, so quantifying over `D` quantifies over
every `K`.  `CurveData.dvr` is a redundant true fact (stalks at closed points of a regular
curve are DVRs) recorded so that Mathlib's `adicCompletion` can be used; it is not a restriction.
`q = Nat.card k`, `p = ringChar k`.  Places = closed points `x` of `C`; `R x = O_{C,x}`
(a DVR with fraction field `K`), `hv x` its maximal ideal as a `HeightOneSpectrum`,
`Kv x = (hv x).adicCompletion K` (the completion `K_v`), `qv x = #(residue field)`, `deg x` is
`log_q q_x`.  Genus: `genus D = max_E (deg E - ℓ(E) + 1)` (Stichtenoth's definition, = `dim H¹(C,O)`).

**Abelian variety, A(L), dual.** `AbelianVariety K`: a group object in `Over (Spec K)` which is
proper and geometrically integral (hence finite type, separated, commutative: Mathlib's
`isCommMonObj_of_isProper_of_geometricallyIntegral` gives an `AddCommGroup` on points).
`A(L) = AP A L = Hom_{Spec K}(Spec L, A)` for a `K`-algebra `L` (K-points: `L = K`).
`g ∈ Aut(L/K)` acts by `P ↦ P ∘ Spec g` (a left action; additive by `MonObj.comp_mul`).
The *dual* abelian variety and the Néron–Tate pairing are NOT definable from Mathlib
(no line bundles/Pic).  `NeronTateData A q` is a structure of data (an abelian variety `B`, a real
pairing) with axioms: bi-additivity, values in `ℚ·log q`, non-degeneracy modulo torsion on both
sides, `dim B = dim A`, existence of a polarisation-like isogeny `φ : A → B` (finite, surjective,
group hom) with `⟨P, φP⟩ ≥ 0`.  **These axioms do NOT pin `B` and the pairing up to the isomorphism
that matters: the normalisation (the scale of the height pairing, and `B` vs. a Frobenius twist or
another isogenous variety) is not determined, because it is the height of the Poincaré bundle and
Mathlib has no tensor product of line bundles/Weil heights.  Hence `reading_ffbsd_leading` as
written, which quantifies over every `NeronTateData`, is STRONGER than (false as stated for
rescaled pairings of) the true statement when `r ≥ 1`; for `r = 0` the pairing does not enter
(`Reg = 1`, `#A^∨(K)_tors` is the only residual dependence).**  This is the one place where my
reading is knowingly not pinned.

**ℓ-adic objects.** `TateGroup A ℓ L = lim_n A(L)[ℓⁿ]` (sequences `x_n`, `x_0 = 0`, `ℓ x_{n+1} = x_n`).
`TateData A ℓ L G act` is a structure pinning `V_ℓ A(L)` with the `G`-action: a finite-dimensional
`ℚ_ℓ`-space `V`, an additive injection `incl` of `T_ℓ` whose image is a finitely generated
`ℤ_ℓ`-lattice spanning `V`, and a `ℚ_ℓ`-linear `G`-action equivariant for `incl`.  Such `(V, incl, ρ)`
is unique up to unique isomorphism over `T_ℓ` (a lattice's `ℤ_ℓ`-structure is recovered from its
group structure by completeness; I checked the char. polynomials are unambiguous because they are
determined mod `ℓⁿ` by the abelian-group structure of `T/ℓⁿT`).  The local one is taken for
`L = K_v^{sep}`, `G = Gal(K_v^{sep}/K_v)` acting through `restrictScalars`; torsion prime to `p` of
`A(K̄_v)` equals that of `A(K_v^{sep})` so this is `V_ℓ A` of `A_{K̄_v}`.  Taking the local Galois
group directly is the brief's `D_v ≅ Gal(K̄_v/K_v)` with the embedding `K̄ → K̄_v` already absorbed
(`V_ℓ A(K̄) ≅ V_ℓ A(K̄_v)` as `D_v`-modules), so the L-factor is independent of the embedding.
`H¹(A_{K̄}, ℚ_ℓ) = Dual V` with contragredient action `λ ↦ λ ∘ ρ(g)⁻¹`.  Inertia `I_v ⊂ G_{K_v}`:
`g` with `g y - y ∈ 𝔪_B` for all `y ∈ B`, `B` the integral closure of `𝒪_v` in `K_v^{sep}` (the
valuation ring); `IsGeomFrob g`: `(g y)^{q_v} - y ∈ 𝔪_B` for `y ∈ B` (induces `y ↦ y^{1/q_v}`).
`localPoly = reverse (charpoly (Fr | H¹^{I_v})) = det(1 - Fr·X | H¹^{I_v})` (junk `1` only if `Fr`
did not preserve the invariants, which cannot happen since `I_v ⊴ G_{K_v}`).  The Frobenius lift
`F x` is universally quantified (the factor does not depend on it).
`L(A,s) = LFun`: the Euler product `∏'_v (L_v(q_v^{-s}))⁻¹` over all closed points, with the coefficients
transported along an arbitrary field embedding `emb : ℚ_ℓ → ℂ` (universally quantified; the
coefficients are integers independent of `ℓ`, so nothing depends on `emb`).  The product converges
for `Re s > 3/2`; `ord_{s=1}` and the leading coefficient are those of the meromorphic continuation
`f` (`IsContinuation`: meromorphic on `ℂ`, equal to the product on `Re s > 3/2`; unique by the
identity theorem).  In claim 1 the continuation is asserted to exist (`∃ f`), in claim 3 it is a
universally quantified hypothesis (any two agree).  The variable is `s`, `(s-1)^r` as in the brief.

**Ш.** Cohomology is Galois cohomology of `G_K = Aut(K^{sep}/K)` (Krull topology) with coefficients
in the discrete module `A(K^{sep})` (the separable closure is the correct choice; with `A(K̄)` the
`p`-part can differ).  `Ш` = (continuous = locally constant) cocycles `G_K → A(K^{sep})` that are
locally trivial at every place `x` (`LocallyTrivial`: after restriction along
`G_{K_x} → G_K` determined by the embedding `σ x : K^{sep} → K_x^{sep}` -- stated relationally: for
all `h, g` with `σ(g y) = h (σ y)` -- and pushforward `A(K^{sep}) → A(K_x^{sep})`, the cocycle is
a coboundary of some `m ∈ A(K_x^{sep})`), modulo global coboundaries.  The class set of locally
trivial cocycles is exactly the kernel `ker(H¹(K,A) → ∏_v H¹(K_v,A))`.  The family of embeddings `σ` is
universally quantified (changing it conjugates the local conditions).  `Nat.card` of an infinite type
is `0`, but claim 2 asserts `Finite`, and claim 3's right-hand side would then be `0`, contradicting a
nonzero leading term, so no junk makes the claims trivially true.

**Néron model, `c_v`, `τ`.** `NeronModel D A`: `X : Over C` a group object, smooth, separated, finite
type over `C`, with an iso of group objects of its generic fibre `(genMor)^*X ≅ A` and the Néron
mapping property for every smooth `C`-scheme `Y` (existence and uniqueness of the extension).  This pins
`X` up to unique isomorphism, so `τ` is independent of the choice.  `c_x` = number of connected
components of the special fibre `𝒜_x` that are geometrically connected (components whose preimage in
`𝒜_x ×_{k(x)} \bar{k(x)}` is connected) = `#Φ_x(k(x))`; `τ = ∏ᶠ_x c_x` (`1` for almost all `x`).

**ω_A, H(A), Lie.** `LieGrp A = ker(A(K[ε]) → A(K))`; `LieStr A` pins its `K`-vector space structure as
scaling of `ε` (a class: the tangent space *is* a vector space, `smul_eq` determines it).  The Néron
lattice `Lie 𝒜(𝒪_x) = ker(𝒜(𝒪_x[ε]) → 𝒜(𝒪_x))` is `neronLat N x` (`InNeronLat`: the `K[ε]`-point
extends to an `𝒪_x[ε]`-point of `𝒜` reducing to the identity).  For a `K`-basis `bL` of `Lie A`,
`degOmega N bL = Σ_x (log_q [Λ₀:Λ₀∩Λ_x] - log_q [Λ_x:Λ₀∩Λ_x]) = deg ω_A` where `Λ₀ = ⊕ 𝒪_x b_i`
(it is `deg (det Lie 𝒜)⁻¹`, independent of `bL` by the product formula) and `H(A) = q^{deg ω_A}`.  I use the
brief's second form of the formula, `q^{χ(C, Lie 𝒜)} = (H(A) q^{d(g-1)})⁻¹` (Riemann–Roch), with `d`
the length of the basis `bL` (`= dim A`).

**Regulator.** `regulator NT b₁ b₂ = |det ⟨P_i,Q_j⟩|` for `ℤ`-bases of `A(K)/tors`, `A^∨(K)/tors`
(each of length `r`; lifts chosen arbitrarily, the pairing kills torsion).  `Reg(A) = (log q)^r Reg_q`
is already included since the pairing is the real-valued height (values in `ℚ log q`).

**Quantifiers.** All claims are universal in `D` (every global function field), `A`, `ℓ` prime
`≠ p`, and every auxiliary choice (`TateData` family `T`, Frobenius lifts `F`, `emb`, embeddings
`σ`, Néron model `N`, `NeronTateData NT`, `LieStr`, bases `b₁ b₂ bL`, continuation `f`).  Claim 1 states
existence of `r` with `rank_ℤ A(K) = r` (so finite generation is asserted; cardinal `Module.rank`, no
`finrank` junk) and `ord = r`; claim 3 takes `r` and bases of `A(K)/tors`, `A^∨(K)/tors` of that length.
`ℓ = p` excluded by `ℓ ≠ ringChar D.k`.  Junk risks: `tprod` is `1` off its convergence region (not used:
only `Re s > 3/2`); `finprod` junk `1` if infinite support (theory: finite support); `iSup` in `genus`
(theory: bounded); `Nat.log` of a non-power (theory: exact powers of `q`); an empty set of places is
impossible (`C` is a curve).  The three claims cannot be trivially true: claim 1 asserts existence of a
meromorphic continuation and an exact order; claim 3 asserts convergence of a quotient to an explicit
positive number.
-/
