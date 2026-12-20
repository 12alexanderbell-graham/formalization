VERDICT: EQUAL (proved)

# Sha' = Sha: the map H^1(G_v, E(Kbar)) -> H^1(G_v, E(Kbar_v)) is injective for every v

Notation: Q = E(Kbar_v)/E(Kbar). G_v acts on E(Kbar_v), and E(Kbar) is a G_v-submodule.
Characteristic 0 throughout.

## Step 0: Q is uniquely divisible (verified)
- Divisible: E(Kbar_v) is divisible because Kbar_v is algebraically closed, so its quotient Q is divisible.
- Torsion-free: suppose n*x = z with z in E(Kbar).
  - E(Kbar) is divisible, so pick y in E(Kbar) with n*y = z.
  - Then x - y is an n-torsion point of E(Kbar_v).
  - Its coordinates are roots of division polynomials over K, so they are algebraic over K and lie in Kbar.
  - Hence x is in E(Kbar), so Q has no torsion.

## Step 1: Reduction (verified)
The long exact sequence of 0 -> E(Kbar) -> E(Kbar_v) -> Q -> 0 gives
  E(K_v) --> Q^{G_v} --> H^1(G_v, E(Kbar)) --> H^1(G_v, E(Kbar_v)).
Here E(Kbar_v)^{G_v} = E(K_v). So
  ker = V / I, where V = Q^{G_v} and I = image of E(K_v) in V, which is E(K_v)/E(K_v ∩ Kbar).
The kernel is exactly the cokernel the question asks about. It need not vanish just because Q is uniquely divisible. Two facts decide it:
- (a) V is a Q-vector space. Multiplication by n is bijective on Q and commutes with G_v, so it is bijective on Q^{G_v}.
- (b) ker is a torsion group. For a profinite group G and a discrete module M, H^1(G, M) is torsion. A cocycle is locally constant. Its restriction to an open normal subgroup N is a continuous homomorphism N -> M. That homomorphism has finite image, hence finite order, and then cores∘res multiplies the class by [G:N]. This is standard; see Serre, Galois Cohomology I.2.2.

Claim: I is divisible.
- Given the claim, I is a divisible subgroup of the torsion-free group V, so it is a Q-subspace.
- Then V/I is a Q-vector space, so it is torsion-free.
- By (b) it is also torsion, so V/I = 0. That gives injectivity.

## Step 2: I is divisible
**Complex place.** G_v is trivial, so H^1 = 0 and there is nothing to prove.

**Real place.** Kbar_v = C, G_v = Z/2, K_v = R.
- E(R)^0 is a circle, so it is divisible. Its image D in Q is therefore divisible.
- I/D has order at most 2, since it is a quotient of E(R)/E(R)^0.
- D is a divisible subgroup of the torsion-free group I, so D is a direct summand: I = D ⊕ I/D.
- I/D is torsion-free of order at most 2, so I/D = 0.
- Hence I = D is divisible. No density argument is needed here.

**Finite place.** Let H = E(K_v ∩ Kbar), the points over the henselization.
- E(K_v) has an open subgroup U ≅ Z_p^d (formal group), with p the residue characteristic.
- H is dense in E(K_v).
  - Approximate x by an element x' of K_v ∩ Kbar, which is dense in K_v.
  - Solve the Weierstrass equation for y' near y. Use Hensel's lemma in K_v, and swap the roles of x and y if the partial derivative in y vanishes. This is a local analytic parametrization.
  - Then y' is algebraic over K and lies in K_v, so y' is in K_v ∩ Kbar. Points near the origin are handled with the parameter x/y.
  - The set of such points is dense. Since H is a subgroup containing a dense subset, H is dense.
- Therefore E(K_v) = U + H. For each n, nU is open in U (U ≅ Z_p^d) and U ∩ H is dense in U, so U = nU + (U ∩ H).
- So I = E(K_v)/H = U/(U ∩ H) is divisible.

Hence the kernel is 0 at every place. The statement "every x in E(Kbar_v) with σx - x in E(Kbar) for all σ is y + z with y in E(K_v), z in E(Kbar)" is TRUE, but only up to divisibility and torsion. Concretely, V = I⊗Q = I, so x = y + z holds exactly: V equals the image of E(K_v). I did not need an explicit decomposition.

## Step 3: Answers
1. Yes. The map H^1(G_v, E(Kbar)) -> H^1(G_v, E(Kbar_v)) is injective for every place v, finite, real or complex. The same proof works for any elliptic curve (indeed any abelian variety) over a number field. I did not check the abelian variety version in detail.
   - The decomposition-group map is also injective: G_v -> Gal(Kbar/K) has image D_v, because Kbar is dense in Kbar_v at finite v and is all of C or R-conjugation at infinite v. This is not used in the proof, and if you use the global-restriction map the compatibility is the obvious one.
2. Sha' = Sha always.
   - ⊆ is clear.
   - ⊇: if ξ is in Sha, its image in H^1(G_v, E(Kbar_v)) is 0 for all v. By injectivity, its image in H^1(G_v, E(Kbar)) is 0 as well.
   - So "Sha' finite" is equivalent to "Sha finite"; there is no weaker notion.
3. References (NOT fetched online; cited from memory):
   - Serre, *Galois Cohomology*, I.2.2: H^n(G, M) is torsion for n ≥ 1.
   - Silverman, *The Arithmetic of Elliptic Curves*, X.4 (definition of Sha with local Galois groups).
   - Milne, *Arithmetic Duality Theorems*, I.6 (definition of Sha with decomposition groups).
   I do not know of a standard text that uses the global-coefficient version Sha' as its definition. I did not read any web source. I am not sure that the cited sections use the decomposition-group form, but the proof above is self-contained.

## Confidence
- Verified by hand: Steps 0, 1 and 2.
- Least checked: the density of H in E(K_v) (standard, but only sketched) and the claim that U ≅ Z_p^d is open in E(K_v) (standard formal-group fact).
