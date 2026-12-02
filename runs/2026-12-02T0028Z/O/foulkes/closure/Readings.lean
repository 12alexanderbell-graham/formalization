import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of foulkes, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/foulkes/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0028Z/O/foulkes/B/reading.lean

open scoped TensorProduct

namespace ReaderB

universe v w

/-- Universal property of the symmetric power: a symmetric multilinear map descends. -/
noncomputable def symLift {ι : Type} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : MultilinearMap ℂ (fun _ : ι => M) N)
    (h : ∀ e : Equiv.Perm ι, f.domDomCongr e = f) : (Sym[ℂ] ι M) →ₗ[ℂ] N where
  toFun := AddCon.lift _ (PiTensorProduct.lift f).toAddMonoidHom (by
    refine AddCon.addConGen_le.2 ?_
    intro x y hxy
    cases hxy with
    | perm e g =>
      rw [AddCon.ker_rel]
      simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.lift.tprod]
      have := congrArg (fun m => m g) (h e)
      simpa using this.symm)
  map_add' := by
    intro x y
    exact map_add (AddCon.lift _ (PiTensorProduct.lift f).toAddMonoidHom _) x y
  map_smul' := by
    intro r x
    refine AddCon.induction_on x (fun x => ?_)
    exact (PiTensorProduct.lift f).map_smul r x


/-- Functoriality of the symmetric power in the module. -/
noncomputable def symMap {ι : Type} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (g : M →ₗ[ℂ] N) : (Sym[ℂ] ι M) →ₗ[ℂ] (Sym[ℂ] ι N) :=
  symLift ((SymmetricPower.tprod ℂ (ι := ι) (M := N)).compLinearMap (fun _ => g)) (by
    intro e
    ext m
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
    exact SymmetricPower.tprod_equiv e (fun i => g (m i)))

section Foulkes

variable (V : Type v) [AddCommGroup V] [Module ℂ V]

/-- The symmetric algebra `Sym V`. -/
abbrev SymAlg : Type v := SymmetricAlgebra ℂ V

/-- `P_a = (Sym V)^{⊗ a}`, a commutative `ℂ`-algebra under factorwise multiplication. -/
abbrev PA (a : ℕ) : Type v := ⨂[ℂ] _ : Fin a, SymAlg V

/-- `Sym^j V ⊆ Sym V`: the span of products of `j` elements of `V`. -/
def symDeg (j : ℕ) : Submodule ℂ (SymAlg V) :=
  (LinearMap.range (SymmetricAlgebra.ι ℂ V)) ^ j

/-- The invariants of `S_a` permuting the tensor factors of `P_a`. -/
def invariants (a : ℕ) : Submodule ℂ (PA V a) :=
  ⨅ σ : Equiv.Perm (Fin a),
    LinearMap.ker ((PiTensorProduct.reindex ℂ (fun _ : Fin a => SymAlg V) σ).toLinearMap
      - LinearMap.id)

/-- `R_j = ((Sym^j V)^{⊗ a})^{S_a}`, inside `P_a`. -/
def Rj (a j : ℕ) : Submodule ℂ (PA V a) :=
  Submodule.span ℂ (Set.range
    (fun f : Fin a → symDeg V j => PiTensorProduct.tprod ℂ (fun i => (f i : SymAlg V))))
    ⊓ invariants V a

/-- The averaging map `Sym^a V → R_1 ⊆ P_a`, `v_1 ⋯ v_a ↦ (1/a!) ∑_π v_{π 1} ⊗ ⋯ ⊗ v_{π a}`
(`a!` is a positive natural number, so the inverse is a genuine inverse). -/
noncomputable def avg (a : ℕ) : (Sym[ℂ]^a V) →ₗ[ℂ] PA V a :=
  symLift (((a.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin a),
      ((PiTensorProduct.tprod ℂ (s := fun _ : Fin a => SymAlg V)).compLinearMap
        (fun _ => SymmetricAlgebra.ι ℂ V)).domDomCongr π) (by
    intro e
    ext v
    simp only [MultilinearMap.domDomCongr_apply, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, MultilinearMap.compLinearMap_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ ?_
    intro π
    rfl)

/-- Multiplication in `P_a`: `Sym^b (Sym^a V) → P_a`, `w_1 ⋯ w_b ↦ ∏ avg(w_k)`. -/
noncomputable def foulkesMap (a b : ℕ) : (Sym[ℂ]^b (Sym[ℂ]^a V)) →ₗ[ℂ] PA V a :=
  symLift ((MultilinearMap.mkPiAlgebraFin ℂ b (PA V a)).compLinearMap (fun _ => avg V a)) (by
    intro e
    ext w
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl))

/-- `A_b`: the degree-`b` part of the subalgebra of `R` generated by `R_1`, i.e. the span of
products of `b` elements of `R_1`. -/
def Ab (a b : ℕ) : Submodule ℂ (PA V a) := (Rj V a 1) ^ b

end Foulkes

section Theorems

variable (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Theorem 1.1: `μ_{a,b,V}` is onto `R_b ≅ Sym^a (Sym^b V)` when `a ≥ 2` and `b ≥ a(a-1)`
(written `a * a ≤ b + a`). Its image is `A_b`; the equivalent form is `A_b = R_b`. -/
theorem readingSurjective (a b : ℕ) (ha : 2 ≤ a) (hb : a * a ≤ b + a) :
    LinearMap.range (foulkesMap V a b) = Rj V a b := sorry

theorem readingSurjective_Ab (a b : ℕ) (ha : 2 ≤ a) (hb : a * a ≤ b + a) :
    Ab V a b = Rj V a b := sorry

/-- The image of `μ_{a,b,V}` is `A_b` (a claim of the text, for all `a, b`). -/
theorem readingRange_eq_Ab (a b : ℕ) : LinearMap.range (foulkesMap V a b) = Ab V a b := sorry

/-- "The case `a = 1` is the identity map in every degree": `μ_{1,b,V}` is a bijection onto
`R_b` (for `a = 1`, `R_b` is `Sym^b V`). -/
theorem readingCaseOne (b : ℕ) :
    Function.Injective (foulkesMap V 1 b) ∧
      LinearMap.range (foulkesMap V 1 b) = Rj V 1 b := sorry

/-- Corollary: a `GL(V)`-equivariant embedding `Sym^a (Sym^b V) ↪ Sym^b (Sym^a V)`. -/
theorem readingCorollary (a b : ℕ) (ha : 2 ≤ a) (hb : a * a ≤ b + a) :
    ∃ f : (Sym[ℂ]^a (Sym[ℂ]^b V)) →ₗ[ℂ] (Sym[ℂ]^b (Sym[ℂ]^a V)),
      Function.Injective f ∧
      ∀ g : V ≃ₗ[ℂ] V,
        f ∘ₗ symMap (symMap (g : V →ₗ[ℂ] V)) = symMap (symMap (g : V →ₗ[ℂ] V)) ∘ₗ f := sorry

/-- The sixth symmetric-power comparison for `b ≥ 30`. -/
theorem readingSixth (b : ℕ) (hb : 30 ≤ b) :
    ∃ f : (Sym[ℂ]^6 (Sym[ℂ]^b V)) →ₗ[ℂ] (Sym[ℂ]^b (Sym[ℂ]^6 V)),
      Function.Injective f ∧
      ∀ g : V ≃ₗ[ℂ] V,
        f ∘ₗ symMap (symMap (g : V →ₗ[ℂ] V)) = symMap (symMap (g : V →ₗ[ℂ] V)) ∘ₗ f := sorry

end Theorems

/-!
## Ambiguities and choices

* `Sym^j V` as an abstract quotient is Mathlib's `SymmetricPower` (`Sym[ℂ]^j V`), used for the
  source `Sym^b(Sym^a V)`. The invariant tensors `R_j` live in `P_a = (Sym V)^{⊗a}`, where
  `Sym V` is `SymmetricAlgebra ℂ V` and `P_a` is `PiTensorProduct` with its algebra structure
  (`PA`). `Sym^j V` inside `Sym V` is `symDeg`, the `j`-th power of the span of `V`.
* NOT written: the averaging identification `Sym^a(Sym^b V) ≅ R_b` (the inverse is the quotient
  projection). Mathlib has no grading of `SymmetricAlgebra` and no identification of the abstract
  `Sym[ℂ]^b V` with the degree-`b` part, so I took the codomain of `μ_{a,b,V}` to be `R_b ⊆ P_a`
  itself, as the text does in "`im μ = A_b`". `foulkesMap` is the composite
  `Sym^b(Sym^a V) → Sym^b R_1 → P_a`, i.e. `w_1⋯w_b ↦ ∏ Av(w_k)` (`avg`, with `Av` applied to
  `Sym^a V` giving `R_1`); the text's `Sym^b R_1 → R_b`. Surjectivity of `μ` onto
  `Sym^a(Sym^b V)` is thus stated as `range μ = R_b` (also `A_b = R_b`). `range μ ⊆ R_b` is
  implicit (the text asserts it) and is not asserted separately; the equality includes it.
* `symLift` (universal property of `SymmetricPower`, missing from Mathlib) and `symMap`
  (functoriality) are defined by me with proofs; the `GL(V)`-action on `Sym^j W` is `symMap` of
  `g`, on `Sym^a(Sym^b V)` it is `symMap a (symMap b g)`.
* `a * (a - 1) ≤ b` is written `a * a ≤ b + a` (equivalent, no `ℕ` subtraction).
* The `1/a!` is `(a! : ℂ)⁻¹` with `a! ≠ 0`.
* "The case `a = 1` is the identity map": the literal identity needs the canonical identification
  `Sym^b(Sym^1 V) = Sym^1(Sym^b V)`; I state that `μ_{1,b,V}` is injective with range `R_b`
  (an isomorphism onto `R_b`), which is what "identity" means under the averaging
  identifications. `Sym[ℂ]^1` is indexed by `Fin 1`.
* `V` is a finite-dimensional complex vector space in an arbitrary universe `v`; `Sym[ℂ] ι V`
  needs the index and scalar types in `Type`, so `ι = Fin n`, `R = ℂ`.
* Corollary: "equivariant embedding" is an injective `ℂ`-linear map `f` commuting with `g`-actions
  for all `g ∈ GL(V) = V ≃ₗ[ℂ] V`. The sixth-power sentence is `a = 6`, `b ≥ 30 = 6 * 5`; it is
  listed as its own theorem, as a specialisation, for the reader's convenience.
* No division, subtraction, `sSup`, or integrals used; there are no extended quantities.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0028Z/O/foulkes/C/reading.lean

/-!
Blind reading of O71, "Quadratic stabilization of the canonical Foulkes-Howe map" (foulkes).
The concrete model is for V = C^m (polynomials in a blocks of m variables), and the
corollary is stated for an arbitrary finite-dimensional complex vector space V.
The canonical map mu is not constructed; see the comment block at the end of this file.
-/

namespace ReaderC

noncomputable section

/-- P_a = (Sym V)^{tensor a} for V = C^m, modelled as polynomials in a blocks of m variables
(block k holds the variables of the k-th tensor factor Sym V). -/
abbrev PA (a m : ℕ) : Type := MvPolynomial (Fin a × Fin m) ℂ

/-- The action of a permutation of the a tensor factors, permuting the blocks. -/
def permBlocks {a m : ℕ} (σ : Equiv.Perm (Fin a)) (f : PA a m) : PA a m :=
  MvPolynomial.rename (fun v : Fin a × Fin m => (σ v.1, v.2)) f

/-- R_j = ((Sym^j V)^{tensor a})^{S_a}: S_a-invariant elements that are homogeneous of
degree j in each block. -/
def Rdeg (a m j : ℕ) : Set (PA a m) :=
  {f | (∀ σ : Equiv.Perm (Fin a), permBlocks σ f = f) ∧
    ∀ e ∈ f.support, ∀ k : Fin a, ∑ i : Fin m, e (k, i) = j}

/-- A_b: the degree-b part of the subalgebra generated by R_1, as the span of all
products of b elements of R_1 (the text's A_b, which is the image of mu). -/
def Abig (a m b : ℕ) : Submodule ℂ (PA a m) :=
  Submodule.span ℂ {g | ∃ l : Fin b → PA a m, (∀ i, l i ∈ Rdeg a m 1) ∧ g = ∏ i, l i}

/-- Theorem 1.1 (surjectivity), in the text's equivalent form A_b = R_b, for a ≥ 2,
b ≥ a(a-1), and V = C^m. -/
theorem reading_foulkes_thm1 (a b : ℕ) (ha : 2 ≤ a) (hb : a * (a - 1) ≤ b) (m : ℕ) :
    (Rdeg a m b : Set (PA a m)) ⊆ (Abig a m b : Set (PA a m)) := sorry

/-- "The case a = 1 is the identity map in every degree", recorded only through its
consequence in the model: for a = 1 the products of b elements of R_1 fill R_b. -/
theorem reading_foulkes_a_one (b m : ℕ) :
    (Rdeg 1 m b : Set (PA 1 m)) ⊆ (Abig 1 m b : Set (PA 1 m)) := sorry

/-- Corollary (equivariant embedding, first part): for a ≥ 2, b ≥ a(a-1) and every
finite-dimensional complex V, there is an injective linear map
Sym^a(Sym^b V) → Sym^b(Sym^a V). The GL(V)-equivariance is not stated (see comments). -/
theorem reading_foulkes_cor (a b : ℕ) (ha : 2 ≤ a) (hb : a * (a - 1) ≤ b)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ φ : SymmetricPower ℂ (Fin a) (SymmetricPower ℂ (Fin b) V) →ₗ[ℂ]
      SymmetricPower ℂ (Fin b) (SymmetricPower ℂ (Fin a) V), Function.Injective φ := sorry

/-- Corollary, sixth symmetric-power sentence: a = 6 and b ≥ 30 (= 6 · 5). -/
theorem reading_foulkes_sixth (b : ℕ) (hb : 30 ≤ b)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ φ : SymmetricPower ℂ (Fin 6) (SymmetricPower ℂ (Fin b) V) →ₗ[ℂ]
      SymmetricPower ℂ (Fin b) (SymmetricPower ℂ (Fin 6) V), Function.Injective φ := sorry

end

end ReaderC

/-
AMBIGUITIES, CHOICES, AND WHAT WAS NOT WRITTEN (reader C, O71)

1. Not written: the canonical map mu_{a,b,V} : Sym^b(Sym^a V) -> Sym^a(Sym^b V) itself.
   Reason: it is defined by multiplication in P_a = (Sym V)^{tensor a} followed by the
   averaging identifications R_b = Sym^a(Sym^b V) (text lines 37-43). Mathlib has
   SymmetricPower (Mathlib/LinearAlgebra/TensorPower/Symmetric.lean) but its file has no
   map, lift or universal property (only a TODO), so there is no usable functoriality or
   linear map out of it; the averaging isomorphism and an algebra structure on the
   tensor power of Sym V are not available either. I therefore state Theorem 1.1 in the
   text's own equivalent form "A_b = R_b" (text line 59: "Equivalently, A_b = R_b"),
   and the text's sentence "im mu = A_b" (line 45) is the bridge. Surjectivity of mu is
   the statement R_b ⊆ A_b (A_b ⊆ R_b holds by construction, so the inclusion is the
   content).

2. Model of V. V is a finite-dimensional complex vector space. In the model of
   Theorem 1.1, V = C^m for m : ℕ, which is every finite-dimensional V up to linear
   isomorphism; Sym V is then the polynomial ring in m variables, and Sym^j V is its
   homogeneous degree-j part. The model uses m as a parameter; the corollary is stated
   for an arbitrary V in the abstract SymmetricPower model instead.

3. P_a = (Sym V)^{tensor a} is modelled by MvPolynomial (Fin a × Fin m) ℂ: block k is the
   k-th tensor factor. R_j is the set of S_a-invariant polynomials that are homogeneous
   of degree j in each block separately (text: R_j = ((Sym^j V)^{tensor a})^{S_a}).
   The S_a-action permutes the blocks via MvPolynomial.rename.

4. R_1 = Sym^a V under averaging, and R_b = Sym^a(Sym^b V); these identifications are
   not written. The model only uses R_1 and R_b as subsets of P_a, which is what the
   statement A_b = R_b needs.

5. A_b is the Submodule.span of products of b elements of R_1 in P_a (text: the
   subalgebra A generated by R_1, degree b part). Products are of length exactly b,
   with an empty product not needed since b ≥ a(a-1) ≥ 2 for a ≥ 2.

6. ℕ subtraction: a - 1 with a ≥ 2 (in a * (a - 1)) is genuine, not truncated. The
   exponent degree conditions compare ℕ sums with j, no subtraction.

7. a = 1: the text says "The case a = 1 is the identity map in every degree." I could not
   write the identity claim itself, since mu is not constructed (point 1). I recorded
   only its consequence in the model, the surjectivity R_b ⊆ A_b at a = 1
   (reading_foulkes_a_one). This is weaker than the text's sentence.

8. Corollary. "There exists a GL(V)-equivariant embedding Sym^a(Sym^b V) -> Sym^b(Sym^a V)"
   is written only as "there exists an injective linear map". I did not write GL(V)
   equivariance: the action of GL(V) on SymmetricPower has no Mathlib functoriality
   (no map on SymmetricPower in the file above), so equivariance cannot be stated.
   The corollary is also not linked to the canonical mu (not constructed); it is an
   existence statement which the text obtains from the surjectivity of mu plus a
   complete-reducibility splitting. Injectivity is the content of "embedding".

9. Sixth-power sentence: a = 6 gives a(a-1) = 30, so b ≥ 30 is exactly the hypothesis
   of the corollary at a = 6.

10. The corollary's V is an arbitrary finite-dimensional complex vector space in the
    abstract model (universe Type). The Sym powers use Mathlib's SymmetricPower with
    coefficient field ℂ.

11. No decimals or fractions appear in the module doc comment.
-/
