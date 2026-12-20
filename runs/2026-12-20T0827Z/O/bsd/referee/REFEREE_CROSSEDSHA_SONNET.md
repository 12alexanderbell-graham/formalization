# Referee (Sonnet, run 2026-12-20T0827Z): is `ShaH1.NFCrossedSha K A` the textbook Sha?

Shown only `h1/ShaH1.lean` and the printed `Field.absoluteGaloisGroup.map`/`mapOfAlgebra`. Verbatim report:

EQUAL WITH GAPS. NFCrossedSha K A is the textbook Ш in set form, provided A is the discrete module A(K̄). The one real gap is local coefficients: the file tests triviality in H¹ of the decomposition group with coefficients A(K̄), not H¹(G_{K_v}, A(K̄_v)). The Lean set is a priori contained in Ш, and equality needs a theorem the file does not prove.

(1) Crossed identity: OK. IsCrossed is c(gh) = c(g) + ρ(g)(c(h)), the standard cocycle condition for a left action. Continuity is built into C(G,X).

(2) Principal classes: OK. Cohom c d means ∃P, c g − d g = ρ(g)P − P, which is the standard coboundary relation. It is reflexive, symmetric and transitive (proved), so it is the usual equivalence. The quotient is taken only over crossed maps satisfying the local conditions, and that set is closed under Cohom (hL / locTrivAt_of_cohom). So this is a quotient of a genuine subgroup of Z¹ by B¹, not an arbitrary quotient.

(3) Continuity: OK. c : C(G,X) is continuous into the topology on A. With A discrete, this gives the continuous cocycles of Galois cohomology. Nothing forces triviality or finiteness. Finiteness is only assumed in the downstream Finite statements. The file also proves (exists_class, plus the earlier injectivity) that Mathlib's continuousCohomology 1 equals this crossed H¹. So the Mathlib-versus-crossed trust gap is closed for the comparator. Two instantiation conditions are not enforced by the file. A must carry the discrete topology. ρ must be jointly continuous, which for discrete A means open stabilisers. Both are the caller's burden and both hold for A(K̄).

(4) Places: OK, with caveats. The families are InfinitePlace K (each archimedean place once) and HeightOneSpectrum (𝓞 K) (each nonzero prime, so each finite place once). That is every place, once. The local map for a place v is Field.absoluteGaloisGroup.map (algebraMap K (F v)) : G_{F v} → G_K. LocTrivAt requires c to be principal on the image of that map, i.e. on a decomposition group. That is the right restriction.
- At a complex place the image is trivial and the condition is vacuous, as it should be.
- At a real place the image is {1} or ⟨complex conjugation⟩.
- The embedding K̄ → K̄_v is chosen by whatever Algebra (AlgebraicClosure K) (AlgebraicClosure (F v)) instance Lean picks, so it is non-canonical. Different choices change the image by G_K-conjugation. Local triviality is invariant under that conjugation, because a cocycle that is principal on D is principal on gDg⁻¹, with P replaced by a shifted element. So the choice does not matter mathematically. The file does not prove this invariance and does not need to.

(5) Weaker or stronger? It cannot be empty, since c = 0 is always present. It cannot be trivially finite. It is not weaker than Ш. The accurate direction is that it is possibly stronger-condition, hence possibly smaller. It is never larger. Reason: the textbook local group is H¹(G_{K_v}, A(K̄_v)), where K̄_v is the algebraic closure of the completion and is strictly bigger than K̄. For a place v, the Lean condition is "restriction vanishes in H¹(D_w, A(K̄))". The textbook condition is "image vanishes in H¹(D_w, A(K̄_v))". The first implies the second, because A(K̄) → A(K̄_v) is equivariant. The converse holds for abelian varieties. The reason is that D_w = G_{K_v^h}, with K_v^h the henselization and K̄ its algebraic closure. Then H¹(K_v^h, A) → H¹(K_v, A) is injective by Greenberg approximation, or by Artin approximation for smooth varieties, since a point over the completion gives a point over the henselization. This is a genuine theorem, true for abelian varieties and elliptic curves but false for arbitrary discrete modules. Numerically, this is the "standard identification" you allowed. The file asserts it as the definition and does not prove it. The same applies to the archimedean places, where one compares A(Q̄)-type coefficients with A(ℂ). Hence NFCrossedSha ⊆ Ш a priori, and equal by that theorem.

(6) Other objections:
- NFCrossedSha is a bare quotient type with no AddCommGroup instance. This is harmless for Finite, but it is not literally "the group Ш" without transporting the structure through nfShaEquiv.
- The linear order of the argument is fine. The equivalence nfShaEquiv relates this type to the comparator's subgroup of Mathlib H¹. It does not by itself relate it to Ш.
- Mathlib uses AlgebraicClosure K, not the separable closure. In characteristic 0 these coincide, so there is no issue for number fields.
- Ш is sometimes defined over finite places only. The all-places version used here is the standard one for abelian varieties (Silverman, Milne). The two versions agree in the cases usually cited, but they are formally different, and the choice here is the common one.
- The universe is Type throughout, which is fine for K, A.
- Whether A (for the intended abelian variety) is built with ρ continuous and carrier discrete is outside this file.

Bottom line: if the instantiation supplies A(K̄) discrete with its natural continuous Galois action, NFCrossedSha is the textbook Ш up to the Greenberg/henselization identification of local coefficients. That identification is the one step to flag.

## Main session's note

The local-coefficient step is the same one the Opus ShaAV referee of run 0627Z argued (its section 4.5: an F0-point of the
torsor from a K_v-point, by the inverse function theorem and density of F0 = k̄ ∩ k_v); two referees of two models now give
the same argument by different routes (implicit function theorem; henselization and Greenberg/Artin approximation). It is
the one remaining judgment link of the H¹ part of ShaAV and ShaFiniteness. Its direction: the frozen statements are a
priori finiteness of a SUBGROUP of the textbook Ш (weaker), equal to it by that theorem.
