import Mathlib

/-!
# Reader A: the canonical Foulkes–Howe map (O71)

Blind reading of the introduction and of the comparison corollary of
"Quadratic stabilization of the canonical Foulkes–Howe map".
Symmetric powers are Mathlib's `SymmetricPower` (notation `Sym[ℂ]^n M`), the quotient of the
`n`-fold tensor power by the permutation relation. Functoriality of `Sym^n` (needed for the
`GL(V)`-action in the corollary) is not in Mathlib; it is constructed here (`symMap`).
-/

open TensorProduct

namespace ReaderA

section Functoriality

variable {ι : Type} {M N : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]

/-- The map `Sym^ι M → Sym^ι N` induced by a linear map `f : M → N`,
`m_1 ⋯ m_n ↦ f(m_1) ⋯ f(m_n)`. -/
noncomputable def symMap (f : M →ₗ[ℂ] N) : Sym[ℂ] ι M →ₗ[ℂ] Sym[ℂ] ι N where
  toFun := AddCon.lift (addConGen (SymmetricPower.Rel ℂ ι M))
    ((SymmetricPower.mk ℂ ι N ∘ₗ PiTensorProduct.map (fun _ => f)).toAddMonoidHom) (by
      rw [AddCon.addConGen_le]
      rintro _ _ ⟨e, g⟩
      rw [AddCon.ker_rel]
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.map_tprod]
      exact (SymmetricPower.tprod_equiv (R := ℂ) e (fun i => f (g i))).symm)
  map_add' := map_add _
  map_smul' r x := by
    induction x using AddCon.induction_on with
    | H x =>
      change AddCon.lift _ _ _ ((AddCon.mk' _) (r • x)) = r • AddCon.lift _ _ _ ((AddCon.mk' _) x)
      simp only [AddCon.lift_mk', LinearMap.toAddMonoidHom_coe, map_smul]

end Functoriality

variable (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- The defining property of the canonical Foulkes–Howe map
`μ_{a,b,V} : Sym^b(Sym^a V) → Sym^a(Sym^b V)`, read off from the text:
a product `u_1 ⋯ u_b` of elements `u_k = v_{k,1} ⋯ v_{k,a} ∈ Sym^a V` is sent by averaging to
`Av(u_1) ⋯ Av(u_b)` computed in `P_a = (Sym V)^{⊗ a}`, i.e. to
`(a!)^{-b} ∑_{π_1,…,π_b ∈ 𝔖_a} ⊗_{i=1}^a (v_{1,π_1(i)} ⋯ v_{b,π_b(i)}) ∈ R_b`,
and then by the quotient projection `R_b → Sym^a(Sym^b V)` to
`(a!)^{-b} ∑_{π} ∏_{i=1}^a (∏_{k=1}^b v_{k,π_k(i)})`.
Since these products span `Sym^b(Sym^a V)`, a linear map has at most one such description. -/
def IsFoulkesHowe (a b : ℕ) (μ : Sym[ℂ]^b (Sym[ℂ]^a V) →ₗ[ℂ] Sym[ℂ]^a (Sym[ℂ]^b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (SymmetricPower.tprod ℂ (fun k => SymmetricPower.tprod ℂ (fun i => v k i))) =
      ((a.factorial : ℂ)⁻¹) ^ b •
        ∑ π : Fin b → Equiv.Perm (Fin a),
          SymmetricPower.tprod ℂ (fun i : Fin a =>
            SymmetricPower.tprod ℂ (fun k : Fin b => v k (π k i)))

/-- Theorem 1.1 (surjectivity). The map `μ_{a,b,V}` exists (as the linear map with the
defining property above), and for `a ≥ 2`, `b ≥ a(a-1)` every such map is surjective. -/
theorem readingMain [FiniteDimensional ℂ V] (a b : ℕ) (ha : 2 ≤ a) (hb : a * (a - 1) ≤ b) :
    (∃ μ, IsFoulkesHowe V a b μ) ∧
      ∀ μ, IsFoulkesHowe V a b μ → Function.Surjective μ := sorry

/-- "The case `a = 1` is the identity map in every degree": with the canonical identifications
`W ≅ Sym^1 W`, `w ↦ w`, the map `μ_{1,b,V}` sends `w_1 ⋯ w_b` to `w_1 ⋯ w_b`; in particular it is
bijective. -/
theorem readingCaseOne [FiniteDimensional ℂ V] (b : ℕ) :
    (∃ μ, IsFoulkesHowe V 1 b μ) ∧
      ∀ μ, IsFoulkesHowe V 1 b μ →
        (∀ w : Fin b → V,
          μ (SymmetricPower.tprod ℂ (fun k => SymmetricPower.tprod ℂ (fun _ : Fin 1 => w k))) =
            SymmetricPower.tprod ℂ (fun _ : Fin 1 => SymmetricPower.tprod ℂ w)) ∧
        Function.Bijective μ := sorry

/-- The action of `g ∈ GL(V)` on `Sym^m(Sym^n V)`. -/
noncomputable def glAct (m n : ℕ) (g : LinearMap.GeneralLinearGroup ℂ V) :
    Sym[ℂ]^m (Sym[ℂ]^n V) →ₗ[ℂ] Sym[ℂ]^m (Sym[ℂ]^n V) :=
  symMap (symMap (g : V →ₗ[ℂ] V))

/-- Corollary (representation comparison): a `GL(V)`-equivariant embedding
`Sym^a(Sym^b V) ↪ Sym^b(Sym^a V)` for `a ≥ 2`, `b ≥ a(a-1)`. -/
theorem readingCorollary [FiniteDimensional ℂ V] (a b : ℕ) (ha : 2 ≤ a) (hb : a * (a - 1) ≤ b) :
    ∃ E : Sym[ℂ]^a (Sym[ℂ]^b V) →ₗ[ℂ] Sym[ℂ]^b (Sym[ℂ]^a V),
      Function.Injective E ∧
        ∀ g : LinearMap.GeneralLinearGroup ℂ V, E ∘ₗ glAct V a b g = glAct V b a g ∘ₗ E := sorry

/-- "In particular, this gives the sixth symmetric-power comparison for `b ≥ 30`." -/
theorem readingCorollarySixth [FiniteDimensional ℂ V] (b : ℕ) (hb : 30 ≤ b) :
    ∃ E : Sym[ℂ]^6 (Sym[ℂ]^b V) →ₗ[ℂ] Sym[ℂ]^b (Sym[ℂ]^6 V),
      Function.Injective E ∧
        ∀ g : LinearMap.GeneralLinearGroup ℂ V, E ∘ₗ glAct V 6 b g = glAct V b 6 g ∘ₗ E := sorry

end ReaderA

/-
Ambiguities and choices (Reader A, O71).

1. Symmetric powers. `Sym^n W` is Mathlib's `SymmetricPower ℂ (Fin n) W` (tensor power modulo
   permutations), which over ℂ is the degree-`n` part of the symmetric algebra; products of vectors
   `w_1 ⋯ w_n` are `SymmetricPower.tprod ℂ w`. The symmetric algebra `Sym V`, the algebra
   `P_a = (Sym V)^{⊗a}`, the invariants `R_j` and the subalgebra `A` are not built.

2. The map μ_{a,b,V}. Mathlib's `SymmetricPower` has no universal property / lift (it is a TODO
   there), and building multiplication in `P_a` plus the two averaging identifications as linear
   maps was not done. Instead `IsFoulkesHowe V a b μ` says what μ does on the spanning products
   `∏_k ∏_i v_{k,i}`, computed by following the text literally: average each `u_k` (formula for
   `Av` with factor `1/a!`), multiply the `b` averaged tensors factorwise in `P_a`, then apply the
   quotient projection `R_b → Sym^a(Sym^b V)` (the stated inverse of averaging). Because these
   products span the source, at most one linear map satisfies it; the theorems therefore assert
   existence of such a map together with the claimed property for every such map, so nothing is
   vacuous. The scalar `(a!)^{-b}` is an inverse of a nonzero complex number (no `x/0` junk).

3. "Equivalently, A_b = R_b" is not formalized (A, R not built); only the surjectivity of μ is.

4. Theorem hypotheses: integers `a ≥ 2`, `b ≥ a(a-1)`; `a - 1` is ℕ subtraction but `a ≥ 2` so it
   is the true value. `V` is any finite-dimensional complex vector space, including `V = 0`
   (the text says "every"; the remark about positive dimension concerns only the RSW comparison).

5. Case `a = 1`: read as "under `Sym^1 W ≅ W` (`w ↦ w`), μ_{1,b,V} is the identity of `Sym^b V`",
   stated as: μ sends `∏_k (w_k as an element of Sym^1 V)` to `(∏_k w_k)` viewed in `Sym^1(Sym^b V)`,
   and μ is bijective (which "identity map" entails since the identifications are isomorphisms).
   Every degree `b ≥ 0` is covered, including `b = 0`.

6. GL(V)-action: `GL(V)` is `LinearMap.GeneralLinearGroup ℂ V`, acting on `Sym^m(Sym^n V)` by
   `Sym^m(Sym^n g)`; `symMap` (functoriality of `Sym^n`) is defined here by descending
   `PiTensorProduct.map` to the quotient, with a real proof. "Embedding" = injective ℂ-linear map;
   "equivariant" = commutes with the action of every `g`. The corollary only asserts existence of
   such an embedding; it is not tied to μ (e.g. as its dual) in the statement.

7. Sixth-power sentence: read as the corollary at `a = 6` (so `a(a-1) = 30`), for all `b ≥ 30`.
-/
