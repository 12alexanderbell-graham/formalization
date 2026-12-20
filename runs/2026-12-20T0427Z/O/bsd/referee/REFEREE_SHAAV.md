VERDICT: EQUAL (argued, gaps: relies on printed-but-opaque pieces I cannot see: topology instance on `Field.absoluteGaloisGroup`, the definition of `Field.absoluteGaloisGroup.map`, and the proof term of `finite_tateShafarevich`; the mathematical injectivity argument itself is complete modulo standard cited facts)

Source read: only frozen_shaav_print.txt.

## 1. File's group vs. standard Sha

Notation. k number field, v a place, D = Gal(k̄_v/k_v). Fix k̄ ⊂ k̄_v (k̄ = algebraic closure of k inside k̄_v). The file's `tateShafarevich` is
  Sha' = ⋂_v ker( H¹(G_k, A(k̄)) → H¹(D_v, A(k̄)) ),
where D acts on A(k̄) through res: D → G_k. Standard Sha = ⋂_v ker( H¹(G_k, A(k̄)) → H¹(D, A(k̄_v)) ).
The first map factors as the second: H¹(G_k,A(k̄)) → H¹(D,A(k̄)) → H¹(D,A(k̄_v)). So Sha' ⊂ Sha always, and Sha' = Sha for all A, k if (and only if, place by place on the relevant images) the map
  ι_v : H¹(D, A(k̄)) → H¹(D, A(k̄_v))
is injective. I show ι_v is injective for every v.

Choice of extension of v: the Lean map `Field.absoluteGaloisGroup.map (algebraMap K (f v))` fixes some embedding k̄ → k̄_v. Another embedding changes D to a G_k-conjugate, and conjugation by g ∈ G_k acts trivially on H¹(G_k, –), so the kernel is independent of the choice. (Assumes that map is the usual restriction-to-k̄ map; its definition is not printed.)

### Finite places (and p-adic k_v)
Facts used:
 (a) F := k̄ ∩ k_v is the fixed field of D acting on k̄; it is algebraic over k, contains k (hence dense in k_v), and is algebraically closed in k_v (an element of k_v algebraic over F is algebraic over k, so lies in k̄ ∩ k_v = F). F is henselian (it is the algebraic part of the complete field k_v).
 (b) The restriction D → Gal(k̄/F) is an isomorphism. Injective: automorphisms of k̄_v/k_v are isometries for the unique extended absolute value and k̄ is dense in k̄_v (Krasner), so they are determined on k̄. Surjective: the image is closed (compact) with fixed field k̄ ∩ k_v = F in k̄, hence equals Gal(k̄/F).
 Consequently H¹(D, A(k̄)) = H¹(F, A) (Galois cohomology of F with coefficients A(F̄), F̄ = k̄), and H¹(D, A(k̄_v)) = H¹(k_v, A) (char 0, so k̄_v = k_v^sep). Under these identifications ι_v is the base-change map H¹(F,A) → H¹(k_v,A) (the inclusion A(k̄) ⊂ A(k̄_v) is the map induced by F → k_v).
 (c) H¹(F,A) = isomorphism classes of A-torsors T over F (torsors under an abelian variety are representable by smooth F-varieties). ι_v is a group homomorphism, so injectivity ⇔ trivial kernel ⇔ (T(k_v) ≠ ∅ ⇒ T(F) ≠ ∅).
 Claim: F-torsor T with T(k_v) ≠ ∅ has T(F) ≠ ∅.
 Proof. Let P ∈ T(k_v). Let Z be the reduced Zariski closure of the image of P in T (over F). Z is integral; P maps to its generic point. Char 0 ⇒ Z is generically smooth, so P ∈ Z^sm(k_v). Let d = dim Z. Shrink to an open Z' ⊂ Z^sm containing the generic point with an étale F-morphism π: Z' → A^d_F. π is a local analytic isomorphism at P (implicit function theorem over the complete field k_v). Since F is dense in k_v, choose Q ∈ F^d very close to π(P); there is R ∈ Z'(k_v) near P with π(R) = Q. The fibre π⁻¹(Q) is finite étale over F, so the coordinates of R are algebraic over F; they lie in k_v, hence in F by (a). So R ∈ Z'(F) ⊂ T(F). ∎
 This also shows (the hinted point) that A(k̄) ∩ A(k_v) = A(F) is dense in A(k_v) (same argument with the torsor A itself, using the implicit function theorem; this is Greenberg/Krasner-type density), but density alone is not what is needed; the torsor argument gives the stronger statement H¹(F,A) ↪ H¹(k_v,A) directly.
 Via the long exact sequence of 0 → A(k̄) → A(k̄_v) → Q → 0 the same statement reads: A(k_v) = A(k̄_v)^D → Q^D is surjective, i.e. every x ∈ A(k̄_v) with σx − x ∈ A(k̄) for all σ is ≡ a point of A(k_v) mod A(k̄). The torsor argument proves this; I did NOT need divisibility of A(k̄_v) or the structure A(k_v) ⊃ finite-index pro-p group. (Warning: a naive approach via a lattice/logarithm fails because p-adic log of an algebraic point is not algebraic; avoid it.)

### Infinite places
 Complex place: D trivial, both H¹ are 0.
 Real place: D = Z/2, F = k̄ ∩ ℝ is a real closed field (real algebraic numbers over k̄), Gal(k̄/F) = Z/2 = Gal(ℂ/ℝ). Same torsor claim: a smooth F-variety with an ℝ-point has an F-point, by Tarski transfer (F ≼ ℝ, real closed fields are elementary equivalent; "∃ point on this smooth variety" is first order). So ι_v injective.

Hence Sha' = Sha for every abelian variety A over every number field k, at all places. (Counterexample search: none exists by the above.)

Remark: the standard definition includes archimedean places; the file includes them (`v.Completion` over infinite places; real/complex). Not omitted. If some author omitted them, the file's group would be a (finite-index-in-2-torsion-sized) subgroup difference; not relevant to the standard definition.

## 2. Is `SAV.AbVar` the standard abelian variety?
Data: object of Over(Spec k), `IsProper` (Mathlib: separated, universally closed, finite type), `GeometricallyIntegral`, and `GrpObj` in the cartesian monoidal structure on Over(Spec k) (= group scheme over k). A proper, geometrically integral (connected, geometrically reduced) group scheme of finite type over a field is a group variety; in char 0 (number field) smoothness is automatic (Cartier); a proper connected group variety is commutative and projective, i.e. an abelian variety. The printed theorem `instIsCommMonObjOverSchemeSpecOfSch` confirms commutativity is derived, not assumed. Nothing missing; extras: none. The case dim 0 (A = Spec k) is allowed, harmless (trivial abelian variety, Sha = 0). Only caveat: group structure is any GrpObj, with no compatibility hypotheses needed.

## 3. Other points on the definitions
 - Points: `A.Point R = Additive (Spec R ⟶ A.sch)` with group structure from GrpObj; `A.Point (AlgebraicClosure k)` = A(k̄) correctly (Hom over Spec k from Spec of Alg. closure; `SAV.spec` uses algebraMap, `specMap` contravariant, `AbVar.map` covariant in R). Good.
 - Topology on A(k̄) is `⊥` = discrete (and `instDiscreteTopology…` proves it), as required for continuous Galois cohomology of the discrete module A(k̄). Not degenerate-indiscrete (⊥ is the discrete topology in Mathlib's order).
 - Action: σ ↦ A.map σ via `TopRep.of` with a continuity field proved by ⋯; a Galois action on a discrete module is continuous iff stabilisers are open, true for A(k̄) (each point defined over a finite extension). Compiles, so consistent.
 - `tateShafarevich` = ⨅ over index set V of kernels of ContinuousCohomology.map (res along Gal map) (id) in degree 1. For the infinite places V = InfinitePlace k (nonempty for number fields), finite places = HeightOneSpectrum (𝓞 k) (inferred from `adicCompletion k v`; the type of v is not printed in the second argument). An empty index set would give ⊤ (i.e. all of H¹, a *stronger* claim) but the infinite-place family is nonempty and both finite/infinite families are meant to be exhaustive, so no junk-value issue. Intersection via `⊓` of two ⨅'s is correct.
 - Complete-field Galois groups: the module stays A(k̄) restricted along G_{k_v} → G_k, as the question says; shown harmless above.
 - `Finite ↥A.tateShafarevich` is plain finiteness of the subgroup of H¹; equals finiteness of standard Sha. No weakening/strengthening.
 - Things NOT verifiable from this file (flag for the owner): (i) the topology instance on `Field.absoluteGaloisGroup` (should be Krull; if it were discrete, H¹ would be much larger group cohomology and Sha' could differ — this is the one real risk); (ii) the definition of `Field.absoluteGaloisGroup.map` (assumed: restriction along a chosen extension of the embedding of algebraic closures); (iii) the body of `finite_tateShafarevich` is `⋯`: this statement is the (open) Tate–Shafarevich finiteness conjecture, so a genuine proof is impossible; check via `#print axioms` that it is a deliberate hypothesis/axiom/sorry and not accidentally provable through a degenerate definition (the checks above say the definitions are non-degenerate).
