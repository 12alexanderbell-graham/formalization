# Referee report: FunctionFieldBSD blind readings (run 2026-12-23T0827Z)

Files read: `../BRIEF.md`, `../{A,B,C}/reading.lean`, plus Mathlib sources (`AlgebraicGeometry/OrderOfVanishing.lean`,
`FieldTheory/AbsoluteGaloisGroup.lean`, `Topology/Algebra/Valued/WithVal.lean`). All three readings compile at the pin
(`lake env lean -DautoImplicit=false`, exit 0; `sorry` only in the three claims; logs `compile_{A,B,C}.log`). Scratch
checks in this folder: `test_B_rescale.lean` compiles and shows that B's `NeronTateData` axioms still hold after
doubling the pairing. `test_C_opaque.lean` shows that C's `opaque` predicates can be neither proved nor refuted.

## Verdicts

A rank: FAITHFUL
A sha: FAITHFUL
A leading: FAITHFUL
B rank: FAITHFUL
B sha: FAITHFUL
B leading: FALSE AS STATED
C rank: FAITHFUL
C sha: DEFECT (Translation)
C leading: DEFECT (Underspecified)

## Justifications

**A rank: FAITHFUL**
- K: `[FunctionField Fq K]` plus `hconst`, so Fq is the constant field and q = `Nat.card Fq`. Places are surjective
  valuations K → ℤᵐ⁰. Each place has exactly one of these, because ℤ has no nontrivial order automorphism.
  Constants are roots of unity, so every such valuation is trivial on Fq.
- T_ℓ = Hom(ℚ_ℓ/ℤ_ℓ, A(K^s)), which is lim A[ℓⁿ]. H¹ = Hom_{ℤ_ℓ}(T_ℓ, ℚ_ℓ), which is Hom(V_ℓ, ℚ_ℓ), with the
  contragredient action f ∘ T(σ⁻¹). The action Spec σ ≫ P is a left action and is the usual one on coordinates.
- I_v and the geometric Frobenius are restrictions, through the chosen embedding ι, of τ ∈ Gal(K_v^s/K_v) with
  (τx)^{q_v} ≡ x on the residue field of the integral closure. This is the brief's geometric Fr_v acting on H¹^{I_v}.
- L_v = reverse(charpoly(Fr | H¹^{I_v})) = det(1 − Fr·T). L = ∏'_v L_v(q_v^{−s})⁻¹.
- `IsRatContinuation` says L = P(q^{−s})/Q(q^{−s}) on Re s > 3/2. This determines P/Q. `meromorphicOrderAt` of
  s ↦ P(q^{−s})/Q(q^{−s}) at 1 is ord_{s=1}; it is ⊤ only for the zero function.
- The junk branches (`else 1`, a non-multipliable `tprod`) are never reached on Re s > 3/2. `finrank` would be junk
  only if A(K) were not finitely generated, which Lang–Néron rules out. ℓ ≠ p is a hypothesis (`hℓ`).
- All local choices are universally quantified, are inhabited, and do not affect L.

**A sha: FAITHFUL**
- Cocycles are locally constant (Krull topology on Gal(K^s/K), A(K^s) discrete) with f(στ) = f(σ) + σf(τ).
- Local triviality is required at every place and for every embedding ι: there is m ∈ A(K_v^s) with
  ι_*f(σ) = τm − m whenever σ is the restriction of τ. Every τ restricts, because ι(K^s) is stable under Gal(K_v^s/K_v).
- This is exactly ker(H¹(K,A) → ∏_v H¹(K_v,A)), taken modulo global coboundaries.
- Separable closures are used, which gives the textbook (étale = fppf, A smooth) H¹. The type is inhabited by the
  zero cocycle, so `Finite` is a genuine claim.

**A leading: FAITHFUL**
- The curve C is pinned: an integral scheme, proper and smooth over Fq, with function field ≅ K compatibly with Fq.
- The Néron model is pinned: smooth, separated, of finite type, a group object, with a pullback square to A that is
  compatible with the group laws, and the full Néron mapping property.
- c_x counts the components of the fibre that contain a k(x)-point. By Lang's theorem this is #Φ_x(k(x)).
- q^χ = #Ȟ⁰/#Ȟ¹ of Lie 𝒩(U) = ker(𝒩(U[ε]) → 𝒩(U)), computed on the cover by two affine opens C∖x₀ and C∖x₁. This is
  q^{χ(C, Lie 𝒜)} directly; ω_A and g are not needed. Division by 0 cannot occur, since Ȟ¹ ∋ [1].
- The dual is A^∨(K) = Pic⁰, written as Weil divisors D with D + [−1]^*D principal, modulo principal divisors. This
  is correct: NS(A_K̄) is torsion-free, Pic(A) → Pic(A_K̄) is injective, and Pic = Cl because A is regular. Mathlib's
  `Scheme.ord` takes codimension-one points to be those with `coheight = 1`, consistent with A's support condition.
- ⟨P, [D]⟩ = lim_n (h_{t₁}(nP) − h_{t₂}(nP))/n with D ~ E_{t₁} − E_{t₂} base-point free. Here
  h = Σ_v log q_v · max_i(−ord_v x_i). This is ĥ_{L_D}(P), the Poincaré-bundle pairing, with values in ℚ·log q.
- Reg = |det| over quantified ℤ-bases modulo torsion. The formula is the brief's first one (limit of
  L/(s−1)^r, Reg with logarithms), with #A(K)_tors · #A^∨(K)_tors in the denominator. If Ш were infinite,
  `Nat.card` = 0 would make the claim false, not trivially true.

**B rank: FAITHFUL**
- K is literally k(C) for a smooth, proper, geometrically integral curve of relative dimension 1 over a finite k.
  Every global function field arises this way, k is the constant field, and the places are the closed points.
  `dvr` is a true redundant hypothesis.
- V_ℓ is pinned by `TateData`: an additive injection of lim A(K_v^s)[ℓⁿ] onto a finitely generated ℤ_ℓ-lattice that
  spans V. This forces ℤ_ℓ-linearity, because ℤ-maps between ℓ-adically complete lattices are ℤ_ℓ-linear. So
  (V, ρ) is unique up to unique isomorphism.
- The local Galois group G_{K_v} is used directly. This is legitimate: V_ℓ A(K̄) ≅ V_ℓ A(K̄_v) as D_v-modules.
- The Frobenius is geometric on H¹ = V^*, with the contragredient action. L_v = reverse(charpoly).
- `emb : ℚ_ℓ → ℂ` is arbitrary, but the coefficients are integers, so nothing depends on it.
- The claim asserts a meromorphic continuation f on ℂ (unique up to a discrete set by the identity theorem), the
  existence of r = `Module.rank`, and `meromorphicOrderAt f 1 = r`. There is no junk.

**B sha: FAITHFUL**
- Same construction as A: separable closures, locally constant cocycles, local triviality through a quantified
  embedding σ_x : K^s → K_x^s at every closed point, modulo global coboundaries. Changing σ_x only conjugates the
  local condition.

**B leading: FALSE AS STATED**
- The dual and the height pairing are an unpinned datum `NeronTateData`, universally quantified. B says so itself.
- `test_B_rescale.lean` shows that `pair ↦ 2·pair` satisfies every axioom. Reg then changes by 2^r while the left
  side does not.
- Take any A over a function field with r ≥ 1 and BSD known (for example Ulmer's curves, or rational elliptic
  surfaces). The quantified statement is then refuted.
- Even for r = 0, `B` ranges over any variety with a finite surjective homomorphism from A (for instance a 2-isogenous
  elliptic curve), so #B(K)_tors is not pinned.
- The rest of B is sound. Its Néron model, the c_v as geometrically connected components, and the genus via Riemann's
  sup are correct. deg ω_A = Σ_x log_q[Λ₀ : Λ_x] (Néron lattice inside Lie A relative to ⊕O_x b_i) is correct. The
  exponent −(deg ω + d(g−1)) is q^χ.

**C rank: FAITHFUL**
- K: `FiniteDimensional (RatFunc (ZMod p)) K` under some embedding, and every global function field has one. The
  constant field is the algebraic closure of 𝔽_p in K. Places are DVR subrings with fraction field K, which matches
  the textbook places.
- T_ℓ: `TateMod` gives an additive, Galois-equivariant bijection with the Tate sequences. The ℤ_ℓ-module structure
  on ℤ_ℓ^{2d} is unique, because a ring map ℤ_ℓ → M_n(ℤ_ℓ) is ≡ a mod ℓ^k for every k. So T_ℓ is pinned, despite C's
  flagged "gap".
- Inertia and geometric Frobenius are defined through ι and a valuation w on K̄_v. The local factor is
  reverse(charpoly) on H¹^{I}. `Lint` is pinned by injectivity of ℤ → ℚ_ℓ.
- R(u) is a rational function in u with HasProd of the Euler product equal to R(q^{−s}) on Re s > 3/2. The order
  meromorphicOrderAt(s ↦ R(q^{−s}), 1) is determined.
- The hypotheses are all inhabited (Tate module, local data, Fr, Lint, R exist). `Module.Finite` is conjoined.
- The restriction to universe `Type` is harmless.

**C sha: DEFECT (Translation)**
- C uses `Field.absoluteGaloisGroup K` acting on A(K̄) with K̄ = `AlgebraicClosure K`. It does the same locally, with
  K̄_v. C gives no justification for this choice.
- In characteristic p, K̄ = (K^s)^{perf}. So H¹(Gal(K̄/K), A(K̄)) = H¹(K^{perf}, A), not H¹(K, A). Already H⁰ is
  A(K^{perf}) ≠ A(K).
- The map H¹(K, A) → H¹(K̄-version) has infinite kernel. It contains ker F_* ≅ H¹_fl(K, A[F])/A^{(p)}(K), where F is
  the relative Frobenius.
- Concretely, A(K̄) = colim_n A^{(pⁿ)}(K^s) along F. Since classes are locally zero almost everywhere, C's group is
  colim_n Ш(A^{(pⁿ)}/K) along F_*.
- This has the same prime-to-p part as Ш(A/K), but its p-primary part can differ. Elements of Ш(A)[F^∞] die, and new
  classes can appear. I could not establish that its finiteness is equivalent to finiteness of Ш(A/K).
- The brief lets readers choose "separable or algebraic closure". I judge that permission mistaken; A and B rightly
  reject K̄.
- Apart from this, C's local conditions (every place, restriction through ι, a coboundary of some m) are correct.

**C leading: DEFECT (Underspecified)**
- The dual `B`, the pairing, the genus and deg Lie 𝒜 are pinned only by `opaque` predicates: `IsDual`, `IsNTPairing`,
  `IsGenus`, `IsDegLie`. These have no content. `test_C_opaque.lean` shows they can be neither proved nor refuted.
- So the claim can never be instantiated. Read parametrically, it asserts the formula for an arbitrary bilinear
  pairing, B, genus and d, which is false.
- Independently, `NeronModel.pt v` is pinned only by an abstract ring isomorphism stalk ≅ O_v. On ℙ¹ all degree-one
  local rings are isomorphic, so several places can be sent to the same closed point and τ is not pinned. C flags
  this as gap 3.
- C's Ш is the K̄-group of "C sha" above. `CurveModel.eta` is not required to be birational, but the non-birational
  cases only remove instances.
- What C does pin is sound: q^{χ}, χ = deg Lie + d(1−g), Reg with logarithms, and the s-limit form.

## Disagreements between the readers that change a claim's meaning

1. **Closure in Galois cohomology (Ш, and hence #Ш in the leading term).**
   - A and B use K^s and K_v^s; C uses K̄ and K̄_v.
   - C's group is Ш over K^{perf} (colimit over the Frobenius twists) and can differ in the p-part.
   - **A and B are right.**
2. **The dual abelian variety and the Néron–Tate pairing.**
   - A defines both: A^∨(K) as Pic⁰ via Weil divisors, and the canonical height as a limit of Weil heights.
   - B axiomatizes them without pinning, so scale and isogeny class are free and the claim is false.
   - C leaves them opaque, so the claim cannot be instantiated.
   - **A is right.**
3. **χ(C, Lie 𝒜) / H(A) and the genus.**
   - A computes q^χ directly by Čech cohomology of Lie 𝒩.
   - B computes deg ω_A by Néron lattices and g by Riemann's sup. This is the equivalent second form.
   - C takes both g and deg Lie from opaque predicates.
   - **A and B are right (they agree).**
4. **Places on the curve, for τ.**
   - A and B use the canonical closed points of C, so c_v sits at the right point.
   - C attaches places to points through an unpinned `pt`.
   - **A and B are right.**
5. **Continuation, existence versus hypothesis.**
   - A and B assert the rational or meromorphic continuation in the rank claim; B takes it as a hypothesis in the
     leading claim.
   - C takes the rational function R as a hypothesis in both claims.
   - Given Grothendieck's theorem these are equivalent, and none is vacuous. This does not change the meaning
     (noted only).

Not disagreements: the geometric Frobenius on H¹, ord taken in s at s = 1, the log q convention (Reg with logs
against the limit of L/(s−1)^r), and the brief's leading-term formula. All three readers agree on these.
