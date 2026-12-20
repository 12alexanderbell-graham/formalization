VERDICT: FAITHFUL WITH GAPS. Everything I could see printed matches BSD in the Kato–Trihan form for every abelian variety over every global function field, and every prover-chosen witness is pinned up to canonical isomorphism or up to a sign that the absolute value in the regulator removes; the gaps are unprinted dependencies, not defects I found.

## 1. Scope and reading

I read only the nine files named in the task. In this report "pinned" means the axioms determine the object up to a canonical isomorphism, so no prover choice can change Sha, Reg, c_v, chi or L.

Shape of the statement: ∃ P T, ∀ B, ∃ (Good) (Completions) (d), (∀ v, Setup) ∧ ∀ A, ∃ R V, [conclusions].

Every universally quantified hypothesis inside the conclusions has a matching existence clause: ∃ D F Dual, ∃! h NT, ∃! reg, ∃! pol, ∃ num den Continuation, Nonempty (Neron A). So no hypothesis is vacuous.

## 2. Base curves (Curve, Good, Projective)

Curve has: a finite field k; a scheme X; a morphism π to Spec k that is Smooth; a Projective π (a closed immersion of X into Spec k × Proj Z[x_ι] with ι finite); a GeometricallyConnected π; and Krull dimension of X equal to 1.

That is exactly a smooth projective geometrically connected curve over F_q. The class is not larger than intended. Because the curve is geometrically connected, k is the full constant field, so q = Nat.card k is right.

B.Good is a conclusion, not a hypothesis. Its fields are integral, locally noetherian, coheight 1 at closed points, and finite residue fields. All of these hold for such curves. The coheight claim depends on Mathlib's order on scheme points (see section 20).

Every Generic instance is Curve.canonical (instances file). So K is B.X.functionField, η is fromSpecStalk of the generic point, and incl is the algebraMap from the stalk to K.

## 3. Abelian varieties and points

AV K is a group object in Over (Spec K) that is proper and geometrically integral. This is an abelian variety. Dimension 0 is allowed, and the formula then reduces correctly to 1 = 1.

A.points are the K-points with the group law coming from the group object. A.rank is Module.finrank ℤ. Finite generation and finite torsion are both asserted, so the junk value of finrank on a module that is not finitely generated is never used.

## 4. Picard functor (Line, Atlas, Coboundary, ratio, Picard)

A Line is a Čech 1-cocycle of units. The cover is indexed by points, with U i ∋ i, and the cocycle condition is checked germwise.

Coboundary means g_ij = u_j / u_i. The germ hypothesis hj : x ∈ a.U j forces u j to be a unit on a.U j, even though the type of u is not printed.

ratio L M is the quotient cocycle on the pairwise intersections. Pic iso says cl L = cl M exactly when L ⊗ M^{-1} is trivial. Common refinement shows this is correct.

cl is surjective, and sub fixes the group law as tensor product. So Pic X ≅ (Lines / iso) as a group. pull_cl fixes pullback on classes.

Degenerate attempt: cl' := -cl, with the same pull. All four axioms still hold. So P is pinned only up to the natural automorphism -1. Every condition stated in terms of P (Family0, AlgTrivial, Dual, Model.extension) is invariant under this flip. Degrees is not invariant: it is pinned through the cocycle itself (section 5). The net effect is that h may be the negative of the Néron–Tate pairing. Regulator takes |det|, so the formula is unchanged. Harmless.

## 5. orderAt and Degrees

orderAt L a v is Scheme.ord (a · g_{v,η}) at v, where g_{v,η} is the transition function evaluated in the function field.

This is the order at v of a rational section of L, up to a sign convention. I checked three things:
- It does not depend on a, because principal divisors have degree 0.
- It does not depend on the representative, because cohomologous cocycles change it by a principal divisor.
- It is additive along ratio.
- The support condition holds, because almost every v lies in U_η.

The degree is weighted by Real.log q_v = deg(v) · log q. So d.degree = ± log q · deg_k. These are natural-log heights. That is the right normalisation for an expansion in the variable s.

Degrees is pinned uniquely because cl is surjective. Its fields are provable, so the witness d is not an extra assumption.

## 6. Dual, Family0, AlgTrivial

AlgTrivial over an algebraically closed Ω asks for a connected, separated, finite type T, a family F, and Ω-points s and t with F_s = L and F_t = 0. This is algebraic equivalence to 0. For abelian varieties it is equivalent to L ∈ Pic^0, because the image of a connected T lies in one component of Pic.

Family0 combines rigidification along 0 × T with "every geometric fibre lies in Pic^0". The rigidified functor equals Pic(A×T)/Pic(T), since automorphisms of L are O(T)^×.

Dual has three parts. D represents this functor on all K-schemes with universal family F. In addition, (1 × mul)^* F = pr1^* F + pr2^* F. By Yoneda, this last condition makes the group law on D the Pic^0 group law. So (D, F) is (A^∨, Poincaré) up to unique isomorphism.

Degenerate attempt: (D, α^* F) for a group automorphism α of D, for example -1. It also satisfies Dual. It changes h to h(x, α y). The regulator determinant changes by det(α on D(K)/tor) = ±1, and |det| absorbs that. Harmless.

## 7. Models and NT (Néron–Tate pairing)

A Model is a proper B.X-scheme whose generic fibre is A × D, together with a class whose restriction to the generic fibre is F.

NT has three fields:
- existence of a model. This is true: embed A × D projectively in two ways and use F = O(1) ⊠ O(1)'^{-1}.
- unique extension of every K-point to a section. This holds for any proper model over a regular curve.
- for every model, deg(s_n^* line)/n^2 converges to h(x,y), where s_n extends (nx, ny).

Two models of the same bundle give Weil heights that differ by O(1). The Poincaré bundle is symmetric, and its canonical height on n·z is n^2 times its height on z. So the limit is the Néron–Tate pairing <x,y> with natural logarithms, up to the global sign from section 4.

∃! h is correct, because the limit determines h.

## 8. Regulator

Regulator is |det(h(x_i, y_j))|, with x and y lifting ℤ-bases of A(K)/tor and D(K)/tor, both indexed by Fin (rank A). rank A = rank D is asserted, so a basis of D indexed this way exists.

∃! reg holds because a change of basis in GL_n(ℤ) has determinant ±1. This is Tate's regulator for the pairing between A and A^∨.

## 9. Completions, Setup, Galois groups

Ohat v is ring-isomorphic to the m-adic completion of the stalk, and Kv is a fraction field of Ohat v. localization agrees with incl on the stalk, so it is determined on K = Frac(stalk). Completions is therefore pinned: v.K = K_v.

v.closure is an algebraic closure of K_v. v.bar is the algebraic closure of K inside v.closure. v.integers is the integral closure of Ohat in v.closure.

Setup is a conclusion. Its three fields are all true: v.bar is an algebraic closure of K; v.integers is local because Ohat is henselian; and a geometric Frobenius exists.

Inertia σ means σ(x) ≡ x modulo the maximal ideal, for every x in v.integers. This is the inertia subgroup.

Geometric σ means σ(x)^{q_v} ≡ x. So σ acts on the residue field k̄_v as x ↦ x^{1/q_v}, the inverse of the arithmetic Frobenius. q_v is Nat.card of the residue field at v.

## 10. ℓ-adic cohomology (Adic, AdicOne, AllPrimes)

H is Mathlib's Sheaf.H. This is Ext^i(constant ℤ, F) in the abelian sheaves on the small étale site, which is étale cohomology.

The fields of AdicOne say four things:
- F X n is isomorphic to the constant sheaf ℤ/ℓ^n.
- The transition maps are reduction mod ℓ^n.
- HZ X is the inverse limit of H^1(X, F X n), via the ∃! in limit.
- The ℤ_ℓ-action is fixed by smul.

pullZ is fixed by pullZ_proj. InverseImage.star is a left adjoint of pushforward, so it is f^* up to unique isomorphism. Its constant isomorphism is pinned by canonical, since a map out of a sheafification is fixed by the generators. coeff is pinned by AdicOne.canonical.

So HQ X = H^1_et(X, ℤ_ℓ) ⊗ ℚ_ℓ with the standard pullback. T is pinned.

## 11. Frobenius convention (checked by hand)

act σ = pullQ (semi σ), and semi σ = id_A × Spec(σ restricted to v.bar) on A_{K̄}.

Step 1. (g ∘ h)^* = h^* g^*, and Spec(στ) = Spec τ ∘ Spec σ. So ρ(σ) := (1 × Spec σ)^* satisfies ρ(στ) = ρ(σ)ρ(τ). It is a left action, and it matches the usual action on H^0 of Spec(L ⊗ K̄).

Step 2. Work over the residue field. The absolute Frobenius of X_{k̄} is (π_X × 1) ∘ (1 × Spec φ), where φ(x) = x^{q_v}. It acts as the identity on étale cohomology. So π_X^* = ρ(φ)^{-1} = ρ(φ^{-1}).

Step 3. A Geometric σ reduces to φ^{-1}. On the inertia invariants, act σ is therefore the geometric Frobenius (pullback by the relative q_v-Frobenius). Different geometric σ differ by inertia, which acts trivially there.

Step 4. LocalPolynomial gives P_v(t) = det(1 - (t/q_v) · Frob_geom | H^1(A_{K̄}, ℚ_ℓ)^{I_v}). atShift evaluates at t = q_v^{1-s}, which gives det(1 - Frob_geom · q_v^{-s} | H^1^{I_v}). This is exactly the standard Euler factor.

The decomposition group is Gal(K̄_v/K_v), embedded through v.bar. That is correct.

## 12. LocalPolynomials, Continuation, L

LocalPolynomials ranges over all primes ℓ with (ℓ : K) ≠ 0, so ℓ = p is excluded (defs2 shows the cast is into K). It requires one rational polynomial per place that works for every such ℓ. That is ℓ-independence, which is known for abelian varieties (Grothendieck, via the Néron model). Module.Finite blocks the junk value of LinearMap.det. ∃! pol holds because ℚ_ℓ is infinite.

Continuation requires the following on some half plane Re s > c:
- den ≠ 0 and L ≠ 0;
- every local factor nonzero;
- HasProd of the inverse local factors equal to num(q^{1-s}) / den(q^{1-s}).

This is "L(A,s) is a rational function of q^{-s}". Two valid pairs (num, den) give the same rational function by the identity theorem, because t = q^{1-s} sweeps an open set. So f is determined away from isolated points.

Meromorphic, meromorphicOrderAt and a limit over a punctured neighbourhood cannot see isolated points. So the junk value of division by zero is harmless. L ≠ 0 rules out num = 0, so the order is never ⊤.

## 13. Néron model (Neron)

Neron A asks for a commutative group scheme over B.X that is smooth, separated and quasi-compact (so of finite type). Its generic fibre must be A, as a pullback square compatible with the group law. It must also satisfy the Néron mapping property for every smooth T over B.X: any g from T_K extends uniquely.

Through the pullback square, g lands in A. So this is the BLR definition, and it is unique up to unique isomorphism. Nonempty (Neron A) asserts that the Néron model exists, which is true.

## 14. Tamagawa numbers (Component.Fixed, Neron.c)

Component.geom is N ×_B Spec(k̄_v), formed through the residue field at v. Fixed is the set of connected components of that space that are sent to themselves by every σ in Gal(k̄_v/k_v).

π_0(N_{k̄_v}) = Φ_v(k̄_v), and its Galois-fixed points are Φ_v(k_v). So c_v = #Φ_v(k_v), the Tamagawa number. This set is never trivial by construction. VolumeData asserts that c_v ≠ 0 and that c_v = 1 for all but finitely many v. Both are true, and the second makes finprod meaningful.

## 15. Lie bundle, VolumeData, χ

LieBundle on N gives an injective additive map from sections over each affine open U to morphisms Spec O(U)[ε] → N over B.X. Its image is exactly the morphisms that restrict to the unit section. The restriction compatibility is pinned to the obvious map of dual numbers.

So the sheaf is isomorphic to Lie(N) as a Zariski sheaf of abelian groups. HZar is Zariski sheaf cohomology, which equals coherent cohomology.

card forces #H^i = q^{dim i}, so dim i = dim_k H^i(B, Lie N). high says dim i = 0 for i > 1, which is Grothendieck vanishing. So χ = h^0 - h^1 = χ(B, Lie N) over F_q.

Sanity check for an elliptic curve: χ = 1 - g - deg(Δ_min)/12. That matches the known τ(E) = q^{1-g} H(E)^{-1} ∏ c_v.

## 16. Sha and Restrictions

globalA represents A on the small étale site of Spec K. localA v represents A over K_v. coeff v is pinned by canonical, through the adjunction. restriction v is the induced pullback on H^1.

So Sha is the kernel of H^1(K, A) → ∏_v H^1(K_v, A). This is the Galois-cohomology version of Sha, which equals the fppf version for smooth A. R is pinned up to isomorphism, so Nat.card Sha is well defined.

## 17. Leading term

formula = #Sha · Reg / (#A(K)_tor · #A^∨(K)_tor) · q^χ · ∏ c_v. This is the Kato–Trihan formula with natural-log heights in the variable s.

The conclusions are: f is meromorphic; its order at s = 1 equals rank A; c ≠ 0; and f(s)/(s-1)^r → c on a punctured neighbourhood. This matches the claim.

## 18. Degenerate witness attempts (none succeeded)

- P: only the sign flip from section 4 is possible. It is absorbed by |det|.
- T: pinned (section 10).
- Completions: pinned (section 9).
- d: unique (section 5).
- R: pinned (section 16).
- V: lie is pinned up to sheaf isomorphism, dim is pinned by cardinality, and components and support are true facts (section 15).
- ∃! h, ∃! reg, ∃! pol: uniqueness holds, and existence is a true theorem.
- (D, F): only automorphisms of A^∨ are possible. They are absorbed by |det|.

## 19. Content beyond BSD (true, so no change of meaning)

The statement also asserts the following known results:
- B is Good, and Setup holds at every place.
- rank A = rank A^∨.
- Néron models exist.
- Height models exist.
- The local Frobenius polynomials are rational and independent of ℓ.
- L is rational (Grothendieck).
- Mordell–Weil (Lang–Néron).

These add proof work but do not change what is claimed. The genuinely open parts are the finiteness of Sha and the order and leading-term equalities. Those are exactly BSD.

## 20. Dependencies I could not see printed

Project items:
- instHasExtZar: only the type is shown, not its axioms.
- instHasExtEtSh: the type and the axioms (propext, Classical.choice, Quot.sound) are shown; the body is not.
- instIsCommMonObjOverSchemeSpecOfObj: the commutativity of A.obj. It is a Prop, but its axioms are not shown.
- The K-algebra instance on v.closure that v.bar uses. Presumably it is the composite through instAlgebraKK.
- instFieldCarrierFunctionField.
- All proof terms elided as ⋯, for example in orderAt, ratio, inverseImage, the pullback.map conditions, InverseImage.pull and invSpace. These are proofs of propositions and cannot change the meaning.

Mathlib items whose exact behaviour matters:
- AlgebraicGeometry.Scheme.ord: it must be the discrete valuation at a closed point, with ℤ values. Its sign convention only affects the harmless sign.
- The order instance on the points of a scheme, used by Order.coheight and Order.krullDim. Good.codim needs closed points to be minimal, i.e. the specialization order with x ≤ y when x is in the closure of y. If closed points were maximal, B.Good would be false. The statement would then be unprovable, not weaker.
- CategoryTheory.Sheaf.H and Abelian.Ext, Ext.mapExactFunctor, Ext.mk₀, constantSheaf, toSheafify.
- Scheme.Etale and smallEtaleTopology, MorphismProperty.Over.pullback, Functor.IsContinuous, sheafPushforwardContinuous.
- Smooth, IsProper, IsSeparated, QuasiCompact, LocallyOfFiniteType, IsClosedImmersion, GeometricallyConnected, GeometricallyIntegral, Proj.
- Scheme.functionField, fromSpecStalk, fromSpecResidueField, residueField, genericPoint, IsAffineOpen.fromSpec.
- AdicCompletion, IsFractionRing, AlgebraicClosure, the intermediate field algebraicClosure, algebraicClosure.algEquivOfAlgEquiv, IsAlgClosure, integralClosure.
- GrpObj, IsCommMonObj, and the cartesian monoidal structure on Over. tensorObj must be the fibre product over the base, and tensorUnit the base itself.
- DualNumber and TrivSqZeroExt, ConnectedComponents, Module.finrank, Submodule.torsion, Module.Basis, LinearMap.det, LinearMap.restrict, LinearMap.baseChange, PadicInt.toZModPow.
- Meromorphic, meromorphicOrderAt, HasProd, finprod, finsum, nhdsWithin.
