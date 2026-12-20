VERDICT: FAITHFUL WITH GAPS. After frozen_tate_defs2.txt, `pull`, `star`, `constant`, `pullQ`, `HQ`, `EtSh`, `H` and `Picard` are all pinned and the zero witness is dead; the remaining gaps are the unprinted `InverseImage.onSections` (which pins `coeff`), the codomain of `g` in `Projective`, and the order on ↥X.

~~old: VERDICT: FAITHFUL WITH GAPS. Every printed axiom pins the cohomology, the coefficients, the cycle class and the Frobenius correctly, but the truth of the conclusion depends on unprinted definitions, above all `InverseImage` (its `pull`) and `pullQ`. If `pull` can be chosen freely, a zero witness makes both statements trivially true.~~

The category of the verdict is unchanged. I rewrote the sentence because the old one described a gap that is now closed.

## 1. Scope of this review

I read only the three frozen files. I did not read the repository or the web.

Definitions the statement depends on that I could not see printed:
- `Picard` (fields `Pic`, `cl`, and any others).
- `Line` (fields `U`, `g`, cocycle conditions).
- `EtSh` (which topology, which coefficient category).
- `Scheme.Etale` (I can see `et` builds an object with `MorphismProperty.Over.mk ⊤ U.ι`, so it is probably `Over` for étale morphisms with all morphisms allowed. The full definition is not printed).
- `H` and `CategoryTheory.Sheaf.H.map` (I assume Mathlib's `Sheaf.H F n = Ext (constant ℤ) F n`). `instHasExtEtSh` is shown to be sorry-free, but its body is not printed.
- `InverseImage` and its members `star`, `onSections`, `pull`. This is the critical one.
- `baseChange`.
- `Const`, `small`, `generator`.
- `Kummer.HQ`, `Kummer.pullQ` (not fields, so they are definitions I cannot see).
- `Projective`.
- The `Preorder` instance on `↥X` used by `Order.krullDim`.
- The ring in which `↑ℓ ≠ 0` and `IsUnit ↑ℓ` live. From `unit` (sorry-free, context `f : X ⟶ Spec k`) I infer `↑ℓ ≠ 0` is in `k` and `IsUnit ↑ℓ` is in Γ(X, O_X). If `IsUnit ↑ℓ` were in ℕ, `unit` would be false, so this inference is safe.
- The proof terms hidden as `⋯` in `c1_proj` and `picIso_cl`. They are presumably `(self.ses h n)` and `e.ses`. Only their types are forced.

## 2. Shape of the statement

`∃ P, ∀ ℓ prime, ∃ T : Kummer P ℓ, ∀ k finite, X, f smooth, Projective f, krullDim X ≤ 2, ∀ Ω algebraic closure, ℓ ≠ 0 in k → range(cycle) = Frobenius-fixed classes.`

The order of the quantifiers is acceptable. P is uniform, and T depends only on ℓ. An honest P and T are uniform over all schemes, so the order does not help the prover.

## 3. Coefficient sheaves F X n

- `Gm` is pinned. `sections` is an additive iso from the sections over U to Γ(U, O)^×, and `res` makes it natural. So `g X` is the étale sheaf of units up to iso.
- `mono` together with `kernel` (exactness of F → Gm → Gm under ℓ^n) gives F X n ≅ ker(ℓ^n on Gm) = μ_{ℓ^n}. This is pinned.
- `transition` says `lower ≫ incl n = ℓ • incl (n+1)`. Since `incl n` is mono, `lower` is pinned to the ℓ-th power map μ_{ℓ^{n+1}} → μ_{ℓ^n}. This is correct.
- `ses` asserts that ℓ^n is epi on Gm whenever ℓ is a unit on X. That is Kummer theory in the étale topology. It is true only if `EtSh` really is étale sheaves. If the topology were wrong, the structure would be uninhabited. That would make the statement unprovable (stronger), not trivial.

## 4. H² as an inverse limit

- `proj`, `compat` and `limit` (∃! for every compatible family) make HZ X bijective with lim_n H²(X, μ_{ℓ^n}). This is the standard H²(X, Z_ℓ(1)).
- `smul` pins the Z_ℓ-module structure, because the `proj` maps are jointly injective by uniqueness in `limit`.
- HZ = 0 is impossible whenever the inverse limit is nonzero.
- HQ appears to be Q_ℓ ⊗_{Z_ℓ} HZ (see `c1Q`, which uses `TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (T.HZ X)`). This is the standard H²(X, Q_ℓ(1)). The definition of HQ itself is not printed.
- Minor point: HZ lives in `Type 1`. If the Ext groups live in a higher universe, `limit` might not be satisfiable for every scheme. That could only make the statement harder to prove.

## 5. picIso, Pic and c1

- `picIso : P.Pic X ≃+ H¹(X, Gm)` forces Pic to be in bijection with H¹(X_et, Gm). That group is Pic(X) by Hilbert 90. So Pic = 0 is impossible for a scheme with nontrivial Picard group.
- `c1_proj` gives `proj n (c1 x) = picIso(x) ∘ δ_n`, where δ_n is the extension class of the Kummer sequence. This is the Kummer boundary. Signs do not matter for ranges or fixed sets.
- Key observation: by uniqueness in `limit`, c1 = δ ∘ picIso, where δ : H¹(Gm) → HZ is the unique lift. Since picIso is a bijection, range(c1) = range(δ). So the conclusion does not depend on P at all, as long as P exists. `picIso_cl` and `P.cl` only constrain P further. They cannot change the conclusion.
- c1 = 0 is impossible because it is pinned to δ.

## 6. Source of the cycle map

`cycleQ = pullQ(pr_X) ∘ liftBaseChange(c1Q)`. So the source is Pic(X) ⊗_Z Q_ℓ for X over k. The map sends it to H²(X, ·) and then pulls back to X_Ω = `bar f Ω` (the fibre product X ×_k Spec Ω). This is Tate's original formulation. Using Pic(X_Ω)^G instead gives the same rational image. A G-fixed class is defined over some k_n, and its norm to k has cycle class n times the original class. `cycleZ` is the same map with Z_ℓ coefficients.

## 7. Frobenius

- `geometric k Ω` is the inverse of the arithmetic Frobenius x ↦ x^q in Gal(Ω/k), which is the geometric Frobenius. `galMap f σ` is id_X × Spec(σ) on X_Ω, built with `pullback.map`. This is correct.
- Fixed points of φ and of φ⁻¹ coincide, so the arithmetic versus geometric convention is irrelevant. The same holds for pullback versus pushforward, as long as pullback is functorial.
- Frobenius-fixed equals G-fixed. Each finite level H²(X_Ω, μ_{ℓ^n}) is a colimit over finite extensions, because X is of finite type. So G acts on it through finite cyclic quotients generated by Frobenius. Then pass to the limit using uniqueness in `limit`. This needs the honest, functorial pullback.

## 8. The critical gap: InverseImage and pull (attempted degenerate witness)

- `pullZ` is constrained only by `pullZ_proj`: `proj n (pullZ f x) = (invImage f).pull (coeff f n) 2 (proj n x)`. Here `invImage f` is chosen by the prover, separately for each morphism f, with no functoriality or composition axiom.
- `canonical` pins `coeff f n` on the sections F_Y(U) → F_X(U ×_Y X), through `onSections`. If `onSections` is the adjunction transpose for a genuine left adjoint `star`, this pins `coeff`. The reason: `incl X n` is mono, so it is injective on sections, and the `sections` maps are bijections.
- Nothing printed ties `pull` to `star` or `onSections`. Degenerate witness: take the honest P and T, except that `(invImage f).pull := 0` for every f. Set `pullZ := 0` and `pullQ := 0`. Then `pullZ_proj` holds as 0 = 0, and `canonical` is untouched. The conclusion becomes `range(0) = {x | 0 = x}`, that is `{0} = {0}`. Both theorems would then be trivially true.
- Whether this witness is legal depends entirely on the unprinted `InverseImage`. It is ruled out if `pull` is a definition. For example, it could be Ext functoriality of an exact `star`, followed by a fixed iso star(Z) ≅ Z and then `coeff`. It is ruled out only if `star` is also forced to be the real inverse image (via an adjunction or exactness).
- A zero `star` is blocked by `canonical`, provided `onSections` factors through `star`. In that case `canonical` would force every pulled-back root of unity to be 1, which is false.
- If `pull` is built using a prover-chosen iso star(Z_Y) ≅ Z_X, the prover could insert a sign of -1 for `galMap`. The fixed set would become the (-1)-eigenspace. That does not make the statement trivially true, but it shows `pull` must be canonical for faithfulness.
- `pullQ` is also unprinted. It must be `LinearMap.baseChange ℚ_[ℓ] (pullZ f)` or equivalent.

## 9. Hypotheses

- `Smooth f` is Mathlib's smooth morphism. It is correct.
- `Projective f` is not printed. If it were False, the statement would be vacuous. If it were weaker than projective, the statement would be stronger.
- `krullDim ↥X ≤ 2` includes points, curves and non-equidimensional unions. For these the claim is known and true, so this is a harmless generalization. It assumes the unprinted `Preorder` on ↥X is the specialization order (krullDim is the same for the order and its dual). A degenerate order could make the bound always true (stronger) or never true (vacuous).
- X is not assumed geometrically connected. That is harmless; see section 10.
- ℓ ≠ char k is correctly encoded as `(ℓ : k) ≠ 0`, given the inference about `unit` in section 1.
- All ℓ are quantified, as in the standard statement.

## 10. The integral version

The Lean statement is: image of Pic(X) ⊗ Z_ℓ equals H²(X_Ω, Z_ℓ(1))^{Frob}. This is a standard form of the integral Tate conjecture for divisors, the geometric-invariants form. It is equivalent to the rational version. Write X̄ = X_Ω and G = Gal(Ω/k).

Integral implies rational:
- Tensor with Q_ℓ. The Q_ℓ-span of the integral image is the rational image.
- (H_Z)^F ⊗ Q_ℓ = (H_Z ⊗ Q_ℓ)^F, because the fixed set is ker(F - 1) and Q_ℓ is flat over Z_ℓ.

Rational implies integral:
- Kummer theory gives 0 → NS(X̄) ⊗ Z_ℓ → H²(X̄, Z_ℓ(1)) → T_ℓ Br(X̄) → 0. Here Pic⁰(X̄) is divisible and NS(X̄) is finitely generated, so lim Pic(X̄)/ℓ^n = NS(X̄) ⊗ Z_ℓ.
- T_ℓ Br(X̄) is torsion-free.
- Let x be a fixed integral class. Its image in H² ⊗ Q is fixed. By the rational statement it lies in NS ⊗ Q_ℓ. So the image of x in T_ℓ Br ⊗ Q is 0. Because T_ℓ Br is torsion-free, the image of x in T_ℓ Br is 0. So x ∈ (NS(X̄) ⊗ Z_ℓ)^G = NS(X̄)^G ⊗ Z_ℓ (flatness again).
- Pic(X) → NS(X̄)^G is surjective. First, Pic(X) = Pic(X̄)^G by Hochschild-Serre. This works because Γ(X̄, O^×) is induced from the groups k̄^× over the constant fields k_i, and Br(k_i) = 0 and H¹(k_i, k̄^×) = 0. Second, Pic(X̄)^G → NS(X̄)^G is onto because H¹(k_i, Pic⁰_red) = 0 by Lang's theorem.
- So the Z_ℓ-span of c1(Pic X) is exactly the fixed lattice.

Conclusion: the integral version is neither weaker nor stronger than the rational one for divisors over finite fields. It has the same gaps (sections 8 and 9).

## 11. Summary judgment

- The printed axioms pin Gm, μ_{ℓ^n}, the transition maps, H² as an inverse limit, the Z_ℓ-structure, the Kummer boundary c1, Pic up to an irrelevant bijection, the source Pic(X/k), X_Ω, and geometric Frobenius.
- P is a free witness, but it cannot affect the conclusion.
- T's only potentially free data that could affect the conclusion is `invImage` (especially `pull`) and the unprinted `pullQ`. If `pull` is a free field, `pull := 0` gives a trivial proof of both theorems, and the verdict becomes WEAKER.
- Other gaps that must be checked: `EtSh`, `Scheme.Etale`, `H`, `Projective`, the order on ↥X, `HQ`, `baseChange`, `Picard`, `Line`.

## 12. Re-judgment after frozen_tate_defs2.txt

I read only frozen_tate_defs2.txt in addition to the first three files. This section revisits the `pull` gap (section 8 above, which the coordinator called section 4) and the other gaps that the new file settles.

### 12.1 Is pull still free? No.
- `InverseImage.pull` is a definition, not a field. It is `mk₀(constant ℤ).inv ∘ Ext.mapExactFunctor star x ∘ mk₀ a`. So it is built from `star`, `constant` and the coefficient map `a`. The zero witness of section 8 is impossible.

### 12.2 Can star be degenerate? No.
- `adj : star ⊣ (baseChange f).sheafPushforwardContinuous`. Here `baseChange f` is `MorphismProperty.Over.pullback Etale ⊤ f`, so the pushforward is the real f_* on étale sheaves.
- A left adjoint is unique up to a unique iso compatible with `adj`. So `star` is the real f^*, up to that iso.
- `add`, `lex` and `rex` make it exact, which is what `Ext.mapExactFunctor` needs. These conditions are true for the real f^*.
- A zero `star` would force f_* = 0, which is false. Another choice of `star` changes `pull` only by transport along the canonical iso, so the conclusion cannot change.

### 12.3 Can constant be degenerate (for example a sign of -1)? No.
- `InverseImage.canonical` says the adjunct of `(constant M).hom` sends `generator M U` to `generator M (baseChange f U)`, for every M and U.
- `generator` is the unit of sheafification of the constant presheaf. A map out of the constant sheaf is determined by its composite with `toSheafify`, so this condition fixes the adjunct. The adjunction then fixes `(constant M).hom`.
- So `constant` is the canonical iso f^* Z_Y ≅ Z_X. The sign attack of section 8 is ruled out.

### 12.4 Can coeff be degenerate? Only if onSections is defined badly.
- `coeff f n : f^* μ_{ℓ^n,Y} → μ_{ℓ^n,X}` is a prover-chosen field. It is constrained only by `Kummer.canonical`, through `(invImage f).onSections (coeff f n) U`.
- `onSections` is not among the printed fields or definitions. From its use, its type is F_Y(U) → F_X(baseChange f U).
- Suppose it is the natural one, `(adj.homEquiv _ _ φ).hom.app (op U)`, matching the pattern in `InverseImage.canonical`. Then `Kummer.canonical` fixes the adjunct of `coeff` on every U, using that `incl X n` is mono (so injective on sections) and that `sections` is a bijection. So `coeff` is the canonical identification f^* μ_{ℓ^n} ≅ μ_{ℓ^n}.
- Then `pull (coeff f n) 2` is the honest pullback on H². `pullZ` is pinned by `pullZ_proj` and uniqueness in `limit`. Functoriality, which section 7 needs, follows because every map is canonical.
- Residual risk: if `onSections` ignored φ, then `coeff := 0` would be allowed. That gives `pullZ = 0`, and both conclusions become {0} = {0}. That is unlikely for an author's definition, but `onSections` must be printed to close the gap.

### 12.5 pullQ and HQ: settled.
- `HQ X = ℚ_[ℓ] ⊗[ℤ_[ℓ]] HZ X`, which is the standard H²(·, Q_ℓ(1)).
- `pullQ f = LinearMap.baseChange ℚ_[ℓ] (pullZ f)`, which is correct.

### 12.6 EtSh, H, Const, small, generator: settled.
- `EtSh X = Sheaf X.smallEtaleTopology AddCommGrpCat`. This is the small étale site with the étale topology. So `ses` (Kummer surjectivity) is a true theorem, and H is the real étale cohomology.
- `H F i = Sheaf.H F i`, which is Ext from the constant sheaf.
- `Const` is `constantSheaf`. `small ℤ` is `ULift ℤ`. `generator` is `toSheafify`.
- HZ and H both live in `Type 1`, so the universe concern in section 4 is gone.

### 12.7 Picard and Line: settled.
- `Line` is a Zariski cocycle on an atlas indexed by points, with i ∈ U i, and the cocycle condition is checked on germs. `Coboundary` and `ratio` are the usual cocycle equivalence and difference.
- `surj`, `iso` and `sub` make `cl` a group iso from (lines modulo coboundaries) to Pic X. So Pic X is Zariski Pic(X) = H¹(X_Zar, O^×).
- `picIso` with H¹_et(Gm) is then satisfiable by Hilbert 90. As in section 5, Pic cannot affect the conclusion, and Pic = 0 is impossible.

### 12.8 Projective: mostly settled.
- `Projective f` is: ∃ finite ι, ∃ g, `prod.lift f g` is a closed immersion.
- The type of `g`, meaning its codomain, is hidden by the binder and not printed. Presumably it is projective space ℙ(ι; ·).
  - If the codomain is ℙ(ι; Spec ℤ) or ℙ(ι; Y), then X is a closed subscheme of a finite union of ℙ^n_k. Note that F_q ⊗_ℤ F_q is a finite product of copies of F_q. So the condition is projectivity over k.
  - If the codomain were affine space, the statement would cover smooth affine schemes. It would then be DIFFERENT.
- This needs one more printed line.

### 12.9 Still unprinted
- `InverseImage.onSections`. It is load-bearing for `coeff`.
- The codomain of `g` in `Projective`.
- The `Preorder` instance on ↥X used by `Order.krullDim`.
- The ring of `↑ℓ` in `IsUnit ↑ℓ`. It is inferred to be Γ(X, O) via the sorry-free lemma `unit`.
- `Scheme.Etale`. Only its use with `smallEtaleTopology` and `Over.pullback` is visible, and that use is consistent with Mathlib's small étale site.

### 12.10 Re-judgment
- The zero-pullback degeneracy from section 8 is closed by the printed `pull`, `adj` and `InverseImage.canonical`.
- The verdict stays FAITHFUL WITH GAPS. The gaps are now narrow and mostly cosmetic. The one that is load-bearing is `onSections`.
- If `onSections` is the adjunction transpose on sections, and the codomain of `g` is projective space, I would upgrade the verdict to FAITHFUL.
- The integral judgment in section 10 is unchanged. It is standard and equivalent to the rational statement.
