# Referee report (FunctionFieldBSD, rank part, integrality of local factors)

Source: MATERIAL.md only. No repository code was read or compiled, and nothing was searched. Citations are from memory.

## 1. BACKGROUND
The claim is ord_{s=1} L(A,s) = rank A(K). The brief's "integer coefficients, independent of ℓ and of the choices" is a parenthetical saying that L_v is well defined, which the definition of L(A,s) presupposes. It is a property of A's local Galois representations and says nothing about A(K) or about the order of vanishing. The frozen statement supplies P_v ∈ ℚ[X] but not integrality, so the certificate must not say integrality was verified.

## 2. YES
It is a classical theorem at every place, good or bad, for every ℓ ≠ p.
- H¹ ≅ V_ℓ(A^∨)(−1) by the Weil pairing.
- Its inertia invariants are V_ℓ of the identity component of the special fibre of the Néron model of A^∨, twisted by (−1) (Serre–Tate 1968, *Good reduction of abelian varieties*, Lemma 2; see also SGA 7, Exp. IX).
- Over the finite residue field, Chevalley's theorem splits that component into unipotent, torus and abelian parts. The unipotent part contributes nothing.
- The torus contributes det(1 − FT) on its (co)character lattice tensored with ℚ, where F has finite order. This has integer coefficients.
- The abelian part contributes an integral Weil polynomial (Weil); the twist turns the eigenvalues α⁻¹ into q/α = ᾱ.

I am confident of the mathematics, including bad reduction. I do not know of a single numbered theorem stating it in exactly this form, so it is an assembly of the results above.

## 3. FAITHFUL
ℤ → ℚ_ℓ is injective, so Polynomial ℤ → Polynomial ℚ_ℓ is too. When an integer preimage exists it is unique, `h.choose` is that polynomial, and its image in ℂ is L_v. The junk value 1 is never reached, by question 2. The reversed characteristic polynomial is det(1 − Fr·T). This verdict covers `localPolyZ` and `localPolyQl` only: `H1`, `galH1`, `inertia` and `LocalChoice` are not in the material.

## 4. YES
The conclusion matches reader A's `reading_ffbsd_rank`. The added hypotheses are `hint` (true by question 2, cited and not formalised) and `hconv` (already judged background). So the claim follows up to background, with two qualifications about what the material shows:
- The proof is cut off at `.mpr`. That it goes through OpenAI's frozen theorem, and only its statement, rests on the material's description, not on anything I could see.
- The Lean fact is stated for `Fq K : Type`, while reader A's claim is for `Type u`. This is harmless mathematically (global function fields are countable), but the transport is not in the fact shown.

## 5. To check next
1. **Truncated proof.** Section 4 ends at `.mpr` with no argument. Get the full text of `RankA.lean`, rebuild it, run `#print axioms`, and confirm that the term supplied is derived from the frozen theorem as stated.
2. **Cited hypothesis.** `hint` should be listed on the certificate as a named, unformalised theorem. Reader A's "it always is" is an assertion, not a proof. The citation needs the dual-variety and twist step of question 2, because (H¹)^{I_v} is not simply the dual of (V_ℓA)^{I_v}.
3. **Definitions behind `hint`.** Check `H1`, `inertia` and `frob` in reader A's file. If any were wrong so that `localPolyQl` were not integral, `hint` would be false and the Lean fact would be vacuous. Comparing with the frozen P_v at a bad place (for example split or non-split multiplicative reduction, where L_v = 1 ∓ T) would test this.
