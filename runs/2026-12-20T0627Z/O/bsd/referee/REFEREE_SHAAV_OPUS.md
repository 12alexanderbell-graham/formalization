VERDICT: EQUAL WITH GAPS. The binder print confirms the places are InfinitePlace k and HeightOneSpectrum (𝓞 k), which closes the only degenerate reading; the statement is the Tate-Shafarevich conjecture provided the still-unprinted Field.absoluteGaloisGroup.mapOfAlgebra, ContinuousCohomology.cochainsMap, GeometricallyIntegral and the monoidal instance on Over (Spec k) are the standard constructions.
~~old: VERDICT: EQUAL WITH GAPS. If the hidden index types are the expected ones (InfinitePlace k and HeightOneSpectrum (𝓞 k)) and the unseen helper definitions behave as their names say, the statement is exactly the Tate-Shafarevich conjecture, but the print hides those binder types, and one plausible reading of the first family makes the statement trivially true.~~

1. Scope of what was read

1.1. I read only /home/claude/formalization/runs/2026-12-20T0427Z/O/bsd/frozen_shaav_print.txt.
1.2. Proof bodies are elided (⋯). Function binder types are not printed (pp.funBinderTypes is off). That matters a lot in section 5.

2. Quantifiers and the abelian variety

2.1. The theorem quantifies over every k : Type with [Field k] [NumberField k] and every A : SAV.AbVar k. Every number field is isomorphic to one in Type 0, so restricting to Type loses nothing.
2.2. SAV.AbVar k is an object of Over (Spec k) with proper structure map, a geometrically integral structure map, and a GrpObj structure.
2.3. That is the standard definition. Proper gives finite type and separated. A group scheme over a field that is geometrically reduced is smooth. Geometrically integral gives geometric connectedness. Commutativity is then a theorem, and the file states it as the instance instIsCommMonObjOverSchemeSpecOfSch.
2.4. Spec k itself (dimension 0) is allowed. That is also allowed in the standard definition, and its Sha is 0. This is not a degeneracy.
2.5. GrpObj needs a monoidal structure on Over (Spec k). The intended one is the cartesian structure given by fibre products over Spec k (Mathlib's Over.cartesianMonoidalCategory or similar). The print does not show which instance was found. Any other monoidal structure on Over (Spec k) would change what "group object" means.
2.6. The commutativity instance is a Prop. Even if its proof is sorry, it is a true statement and does not change the meaning.

3. The global group

3.1. A.Point R is Additive (Spec R ⟶ A.sch) in Over (Spec k). So A.Point (AlgebraicClosure k) is the set of k-morphisms Spec k̄ → A, which is A(k̄). The group law comes from GrpObj, made additive.
3.2. The Galois action is σ ↦ (P ↦ Spec(σ) ≫ P). I checked the variance. Spec(σ) ≫ Spec(τ) = Spec(σ ∘ τ), so the formula gives a left action, which agrees with map_mul'. On coordinates, P ∘ Spec(σ) has pullback σ ∘ P^*, so coordinates x go to σ(x). This is the standard action.
3.3. The topology on A(k̄) is the instance instTopologicalSpacePointAlgebraicClosure, which is ⊥, the discrete topology. I assume this is the instance that TopRep.of picked up. With the indiscrete topology the cochains would be all maps and H¹ would be abstract group cohomology, which is wrong. The print shows the discrete one, so it is correct.
3.4. The cohomology is continuousCohomology 1 of the TopRep. I take continuousCohomology to be Mathlib's ContinuousCohomology construction. It uses continuous homogeneous cochains, with each level built from C(G, -) and compact-open topology. G_k is profinite with the Krull topology. M is discrete. The action is smooth in fact, because every point of a finite type k-scheme with values in k̄ is defined over a finite extension. In this setting the complex computes the usual Galois cohomology H¹(G_k, A(k̄)). The topology on ℤ is discrete, as in Mathlib.
3.5. So the global group is H¹(G_k, A(k̄)) with discrete coefficients and continuous cochains. That is correct.

4. The local maps

4.1. ContinuousCohomology.tateShafarevich f A n is the infimum over v of the kernel of ContinuousCohomology.map φ_v (id (res φ_v A)) n, where φ_v = Field.absoluteGaloisGroup.map (algebraMap K (f v)).
4.2. If absoluteGaloisGroup.map is the usual one, φ_v : G_{k_v} → G_k is restriction of automorphisms along a chosen k-embedding k̄ ↪ k̄_v. Its image is a decomposition group at v.
4.3. The local coefficient module is res φ_v A, that is A(k̄) with G_{k_v} acting through φ_v. It is not A(k̄_v). The local map is therefore restriction H¹(G_k, A(k̄)) → H¹(G_{k_v}, A(k̄)).
4.4. Claim: the kernel is the same as with A(k̄_v). The standard local map factors as H¹(G_k, A(k̄)) → H¹(G_{k_v}, A(k̄)) → H¹(G_{k_v}, A(k̄_v)). The second arrow is induced by the G_{k_v}-equivariant inclusion A(k̄) ⊂ A(k̄_v). If the second arrow is injective, the two kernels agree.
4.5. Proof that the second arrow is injective. Write K = k_v and F0 = k̄ ∩ K (via the chosen embedding). Let ξ : G_K → A(k̄) be a continuous cocycle with ξ(σ) = σP − P for some P ∈ A(K̄).
4.5.1. ξ is locally constant with finitely many values. So there is an open normal U ⊂ G_K with ξ trivial on U and constant on cosets of U. Then uP = P for u ∈ U, so P ∈ A(M) with M = K̄^U finite Galois over K.
4.5.2. Let F = k̄^{φ_v(U)}. Then F/F0 is finite Galois with group G_K/U = Gal(M/K), and ξ takes values in A(F). So ξ defines a class in H¹(Gal(F/F0), A(F)), hence an F0-torsor T under A_{F0}. T is smooth over F0.
4.5.3. P gives a point of T(K). It suffices to find a point of T(F0), because such a point gives Q ∈ A(F) ⊂ A(k̄) with ξ(σ) = σQ − Q.
4.5.4. Near P, choose an étale map from an open of T to affine space A^d over F0. K is complete, so by the K-analytic inverse function theorem every x ∈ K^d close to the image of P has a K-point in its fibre. k ⊂ F0 is dense in K, so pick such an x in F0^d. The fibre over x is a finite étale F0-scheme with a K-point. The residue field of that point is finite over F0 and lies in K, so it is algebraic over k and lies in k̄ ∩ K = F0. So the point is F0-rational.
4.5.5. This works for finite places and for real places (K = ℝ, F0 = k̄ ∩ ℝ). At complex places G_{k_v} is trivial and both local groups are 0.
4.6. The kernel does not depend on the chosen embedding k̄ ↪ k̄_v. Changing it conjugates φ_v by an element of G_k, and conjugation acts trivially on H¹(G_k, -).
4.7. Conclusion of this section: using A(k̄) restricted to the decomposition group gives the same Sha. It is neither weaker nor stronger.

5. Which places are included (main gap)

5.1. SAV.AbVar.tateShafarevich is the meet of two families: fun v => v.Completion, and fun v => adicCompletion k v.
5.2. The type of v in the first family is not printed. Lean cannot resolve the dot notation v.Completion on an unknown type, so the source must have an explicit binder type. The intended type is NumberField.InfinitePlace k with Mathlib's InfinitePlace.Completion. That gives exactly one condition per archimedean place, with completion ℝ or ℂ. That is correct.
5.3. Degenerate alternative. If the binder were v : AbsoluteValue k ℝ, then v.Completion would resolve to Mathlib's AbsoluteValue.Completion (completion of WithAbs v). The index set would contain the trivial absolute value. Its completion is k itself. Then φ_v would be an isomorphism G_k → G_k, restriction along it would be injective on H¹, the infimum would be 0, and Finite would hold for a trivial reason. That reading is WEAKER and makes the theorem trivially true. I cannot rule it out from the print.
5.4. In the second family, v : IsDedekindDomain.HeightOneSpectrum R and R is implicit and not printed. The intended R is 𝓞 k, which gives every finite place. Any Dedekind domain R with fraction field k contains ℤ and is integrally closed, so it contains 𝓞 k and its primes are a subset of the finite places. So a wrong R can only drop places and make the statement STRONGER (and probably false). With R = k, HeightOneSpectrum is empty and no finite condition is imposed at all.
5.5. If the binder types are InfinitePlace k and HeightOneSpectrum (𝓞 k), every place, finite and infinite, is included exactly once.

6. Attempts at a degenerate case

6.1. Trivially finite global group: no. H¹(G_k, A(k̄)) is infinite in general (for example, it contains the infinite Weil-Châtelet group of an elliptic curve). The discrete topology and continuous cochains give the right group.
6.2. Junk value in tateShafarevich: the definition takes [NumberField k] and has no junk branch.
6.3. Trivial Galois action: no. The action is the real one (section 3.2).
6.4. Narrow abelian varieties: no. The structure is the standard one (section 2).
6.5. Local maps that are too strong: if absoluteGaloisGroup.map were an isomorphism onto G_k, or if ContinuousCohomology.map were not the restriction map, the kernels would change. I cannot see either definition (section 7).
6.6. The only degenerate case I could build from what is printed is the binder-type issue in 5.3.

7. Definitions the statement depends on that are not printed

7.1. The binder type of v in fun v => v.Completion, and therefore which Completion is meant (NumberField.InfinitePlace.Completion is intended; AbsoluteValue.Completion would be degenerate).
7.2. The implicit ring R in HeightOneSpectrum R used with IsDedekindDomain.HeightOneSpectrum.adicCompletion k v (Mathlib). It should be 𝓞 k.
7.3. Field.absoluteGaloisGroup.map. I do not think this is in Mathlib. It must be restriction along an embedding of algebraic closures, continuous for the Krull topologies.
7.4. ContinuousCohomology.map with a group homomorphism and a morphism into TopRep.res. It must be precomposition of cochains with φ_v (restriction). Not seen.
7.5. TopRep, TopRep.of, TopRep.res. I assume TopRep ℤ G is Action (TopModuleCat ℤ) G and res is restriction along a monoid homomorphism. Not seen.
7.6. continuousCohomology (Mathlib, ContinuousCohomology). Its behaviour matters: continuous homogeneous cochains, which agree with usual Galois cohomology for discrete smooth modules over a profinite group.
7.7. Field.absoluteGaloisGroup (Mathlib: Gal(AlgebraicClosure K / K) with the Krull topology). AlgebraicClosure (Mathlib).
7.8. AlgebraicGeometry.GeometricallyIntegral. Possibly local, not seen. It must mean integral after every field extension, or after base change to an algebraic closure.
7.9. AlgebraicGeometry.IsProper, AlgebraicGeometry.Spec, AlgebraicGeometry.algSpec, CommAlgCat.ofHom (Mathlib).
7.10. The monoidal structure on Over (Spec k) used by CategoryTheory.GrpObj, and the group structure on Hom-sets into a group object (Mathlib). It must be the cartesian one from fibre products.
7.11. The Field and Algebra k instances on v.Completion and on adicCompletion k v.
7.12. The proof of instIsCommMonObjOverSchemeSpecOfSch is elided. It is a Prop instance, so it does not change the meaning.

8. Summary

8.1. Global group: H¹(G_k, A(k̄)) with discrete A(k̄) and continuous cochains. Correct.
8.2. Local maps: restriction to H¹(G_{k_v}, A(k̄)). This gives the same kernel as using A(k̄_v), by the injectivity argument in 4.5.
8.3. Places: correct if the hidden binder types are InfinitePlace k and HeightOneSpectrum (𝓞 k). If the first is AbsoluteValue k ℝ, the statement is trivially true. If the second uses another R, the statement is stronger.
8.4. SAV.AbVar is the standard notion, assuming the cartesian monoidal structure on Over (Spec k).
8.5. To close the gaps, print with pp.funBinderTypes true and pp.explicit true, and print Field.absoluteGaloisGroup.map, ContinuousCohomology.map, TopRep.res and GeometricallyIntegral.

9. Re-judgment after frozen_shaav_binders.txt

9.1. Source. I also read /home/claude/formalization/runs/2026-12-20T0627Z/O/bsd/frozen_shaav_binders.txt and nothing else.

9.2. Archimedean family (gap 5.2, 5.3, 7.1). The binder is v : NumberField.InfinitePlace k, and v.Completion is NumberField.InfinitePlace.Completion k v. The Field instance is NormedField.toField of InfinitePlace.Completion.instNormedField. The Algebra k instance is InfinitePlace.Completion.instAlgebra, built from WithAbs.instAlgebra with Algebra.id k at the absolute value v.1. That is the coercion of k into its completion at v. The reading with AbsoluteValue k ℝ, and with it the trivial absolute value, is ruled out. The degenerate case in 5.3 is closed.

9.3. Finite family (gap 5.4, 7.2). The binder is v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k). So R = 𝓞 k and every finite place appears exactly once. The field is adicCompletion k v with adicCompletion.instField. The algebra is instAlgebraAdicCompletion with Algebra.id k. That is the standard embedding k → k_v. The stronger reading in 5.4 is closed.

9.4. Every place, finite and infinite, is therefore included exactly once. Section 5 is settled.

9.5. Global group (section 3). The explicit print shows continuousCohomology over Int with instTopologicalSpaceInt, the group Field.absoluteGaloisGroup k with Field.instTopologicalSpaceAbsoluteGaloisGroup, at degree 1. galoisRepresentation is unchanged from the first print. Section 3 stands.

9.6. ContinuousCohomology.map (gap 7.4). It is HomologicalComplex.homologyMap (ContinuousCohomology.cochainsMap φ f) n, for φ : H →ₜ* G continuous and f : res φ X ⟶ Y. Here f is the identity. This is the shape of the restriction map. cochainsMap itself is not printed, so I still assume it is precomposition of cochains with φ followed by f.

9.7. TopRep.res (gap 7.5). It is TopRep.of (A.ρ.restrict φ). That is restriction of the action along φ, with the same underlying topological module. This is as assumed in 4.3.

9.8. Field.absoluteGaloisGroup.map (gap 7.3). It is defined as Field.absoluteGaloisGroup.mapOfAlgebra K L, a continuous homomorphism G_L →ₜ* G_K. The body does not mention f visibly. The Algebra K L argument is implicit and not printed. For arbitrary fields K and L there is no global Algebra K L instance, so the instance must come from f (for example letI := f.toAlgebra, which inlines). At both call sites f is algebraMap k (f v) for the instances in 9.2 and 9.3, so in any case the algebra structure is the standard embedding. mapOfAlgebra is not printed. I still assume it is restriction along a chosen k-embedding of algebraic closures. If it were, for example, the trivial homomorphism, every local map would be 0 and the statement would become stronger and false, not weaker.

9.9. Universe check. ContinuousCohomology.map needs G and H in one universe. G_k and G_{k_v} are both in Type, since k, InfinitePlace.Completion k v and adicCompletion k v are all in Type. No hidden universe lift.

9.10. Remaining gaps. Field.absoluteGaloisGroup.mapOfAlgebra, ContinuousCohomology.cochainsMap, TopRep and TopRep.of, AlgebraicGeometry.GeometricallyIntegral, and the monoidal instance on Over (Spec k) behind GrpObj. None of these can make the statement trivially true in a way I can see. A junk mapOfAlgebra or cochainsMap would make it stronger.

9.11. Verdict. The label stays EQUAL WITH GAPS. The only route to a weaker or trivial statement that I found (section 5.3) is closed. I updated the sentence on the first line to say this.
