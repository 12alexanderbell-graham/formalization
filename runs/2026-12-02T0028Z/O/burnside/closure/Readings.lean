import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of burnside, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/burnside/A/reading.lean

/-!
# Blind reading A of O75: an infinite finitely presented periodic group (PAPER 1) and an
# infinite finitely presented residually finite 2-group (PAPER 2)

Everything below is written from the two excerpts only.
-/

namespace ReaderA

open Matrix

/-! ## General group-theoretic notions, as the texts define them -/

/-- PAPER 1 / PAPER 2: a group is *periodic* if every element has finite order. -/
def IsPeriodic (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g

/-- An *ordinary finite presentation*: finitely many generators, finitely many relator words,
and the quotient of the free group by their normal closure.  A group *has* an ordinary finite
presentation if it is isomorphic to such a quotient.  (Mathlib's `PresentedGroup rels` is
`FreeGroup α ⧸ Subgroup.normalClosure rels`.) -/
def HasOrdinaryFinitePresentation (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (rels : Finset (FreeGroup (Fin n))),
    Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin n))))

/-- PAPER 2: *residually finite*: for every nonidentity element `g` there is a homomorphism to a
finite group whose value at `g` is nonidentity. (Finite target groups are taken in `Type`; every
finite group is isomorphic to one there, so nothing is lost.) -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (F : Type) (_ : Group F), Finite F ∧ ∃ f : G →* F, f g ≠ 1

/-- PAPER 2: a *2-group* is a group in which every element has finite 2-power order; the group
itself need not be finite. -/
def IsTwoGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g ∧ ∃ m : ℕ, orderOf g = 2 ^ m

/-- PAPER 1: Kazhdan's property (T) for a discrete group: every unitary representation with
almost invariant unit vectors has a nonzero invariant vector.  A unitary representation is a
homomorphism into the unitary group of a complex Hilbert space; "almost invariant unit vectors"
means: for every finite (= compact, the group being discrete) set `K` and every `ε > 0` there is a
unit vector moved by less than `ε` by every element of `K`. Hilbert spaces are taken in `Type`. -/
def HasPropertyT (G : Type) [Group G] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* unitary (H →L[ℂ] H)),
    (∀ (K : Finset G) (ε : ℝ), 0 < ε →
        ∃ v : H, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖(ρ g : H →L[ℂ] H) v - v‖ < ε) →
    ∃ v : H, v ≠ 0 ∧ ∀ g : G, (ρ g : H →L[ℂ] H) v = v

/-- Amenability of a discrete group (not defined in the excerpt; the standard definition):
there is a left-invariant finitely additive probability mean on all subsets. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ m : Set G → ℝ, (∀ A, 0 ≤ m A) ∧ m Set.univ = 1 ∧
    (∀ A B, Disjoint A B → m (A ∪ B) = m A + m B) ∧
    ∀ (g : G) (A : Set G), m ((fun x => g * x) '' A) = m A

/-! ## The Steinberg group by its presentation -/

/-- Generators `x_{ij}(a)`: a root `(i, j)` with `i ≠ j` (indices in `Fin n`, i.e. `1..n`
shifted to `0..n-1`) and a ring element `a`. -/
abbrev StGen (n : ℕ) (R : Type*) := {p : Fin n × Fin n // p.1 ≠ p.2} × R

/-- The word `x_{ij}(a)` in the free group. -/
def xw {n : ℕ} {R : Type*} (i j : Fin n) (h : i ≠ j) (a : R) : FreeGroup (StGen n R) :=
  FreeGroup.of (⟨(i, j), h⟩, a)

/-- The commutator `[g,h] = g h g⁻¹ h⁻¹` of the text. -/
def comm {G : Type*} [Group G] (g h : G) : G := g * h * g⁻¹ * h⁻¹

/-- The three families of Steinberg relations, written as relators `lhs * rhs⁻¹`. -/
def stRels (n : ℕ) (R : Type*) [Ring R] : Set (FreeGroup (StGen n R)) :=
  -- x_{ij}(a+b) = x_{ij}(a) x_{ij}(b)
  {r | ∃ (i j : Fin n) (h : i ≠ j) (a b : R),
      r = xw i j h (a + b) * (xw i j h a * xw i j h b)⁻¹} ∪
  -- [x_{ij}(a), x_{kl}(b)] = 1 for j ≠ k, i ≠ l
  {r | ∃ (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) (a b : R),
      j ≠ k ∧ i ≠ l ∧ r = comm (xw i j hij a) (xw k l hkl b)} ∪
  -- [x_{ij}(a), x_{jk}(b)] = x_{ik}(ab) for i, j, k pairwise distinct
  {r | ∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R),
      r = comm (xw i j hij a) (xw j k hjk b) * (xw i k hik (a * b))⁻¹}

/-- The Steinberg group `St_n(R)`. -/
abbrev St (n : ℕ) (R : Type*) [Ring R] := PresentedGroup (stRels n R)

/-! ## Elementary matrices, `E_n(R)`, `π_n` and `J_n(R)` -/

theorem sms_ne {n : ℕ} {R : Type*} [Ring R] {i j k l : Fin n} (h : j ≠ k) (a b : R) :
    single i j a * single k l b = 0 :=
  single_mul_single_of_ne a i j k h b

/-- The elementary matrix `e_{ij}(a) = 1 + a E_{ij}` as a unit of `M_n(R)` (inverse `e_{ij}(-a)`). -/
def elemUnit {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (h : i ≠ j) (a : R) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := 1 + single i j a
  inv := 1 + single i j (-a)
  val_inv := by
    simp only [mul_add, add_mul, one_mul, mul_one, sms_ne (h.symm),
      add_zero, add_assoc]
    rw [← single_add, add_neg_cancel, single_zero, add_zero]
  inv_val := by
    simp only [mul_add, add_mul, one_mul, mul_one, sms_ne (h.symm),
      add_zero, add_assoc]
    rw [← single_add, neg_add_cancel, single_zero, add_zero]

/-- `E_n(R)`: the subgroup of `GL_n(R)` generated by the elementary matrices. -/
def En (n : ℕ) (R : Type*) [Ring R] : Subgroup (Matrix (Fin n) (Fin n) R)ˣ :=
  Subgroup.closure {u | ∃ (i j : Fin n) (h : i ≠ j) (a : R), u = elemUnit i j h a}

theorem elemUnit_rels (n : ℕ) (R : Type*) [Ring R] :
    ∀ r ∈ stRels n R,
      FreeGroup.lift (fun g : StGen n R => elemUnit g.1.1.1 g.1.1.2 g.1.2 g.2) r = 1 := by
  intro r hr
  rcases hr with (⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, a, b, hjk, hil, rfl⟩) |
      ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩
  · simp only [xw, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    ext1
    simp only [elemUnit, Units.val_mul, mul_add, add_mul, one_mul, mul_one,
      sms_ne (h.symm), add_zero, single_add]
    abel
  · simp only [comm, xw, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    ext1
    simp only [elemUnit, Units.val_mul, mul_add, add_mul, one_mul, mul_one,
      sms_ne (hjk), sms_ne (Ne.symm hil), add_zero]
    abel
  · simp only [comm, xw, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    ext1
    simp only [elemUnit, Units.val_mul, mul_add, add_mul, one_mul, mul_one,
      single_mul_single_same, sms_ne (Ne.symm hjk), sms_ne (Ne.symm hik), add_zero]
    abel

/-- `π_n : St_n(R) → GL_n(R)`, sending `x_{ij}(a)` to `e_{ij}(a)`; its image is `E_n(R)`. -/
def piGL (n : ℕ) (R : Type*) [Ring R] : St n R →* (Matrix (Fin n) (Fin n) R)ˣ :=
  PresentedGroup.toGroup (elemUnit_rels n R)

theorem piGL_range_le (n : ℕ) (R : Type*) [Ring R] : (piGL n R).range ≤ En n R := by
  rintro _ ⟨g, rfl⟩
  induction g using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | one => simp
    | of g =>
      exact Subgroup.subset_closure ⟨g.1.1.1, g.1.1.2, g.1.2, g.2,
        PresentedGroup.toGroup.of (elemUnit_rels n R) (x := g)⟩
    | inv_of g ih => rw [map_inv, map_inv]; exact inv_mem ih
    | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

/-- `π_n : St_n(R) → E_n(R)`. -/
def piE (n : ℕ) (R : Type*) [Ring R] : St n R →* En n R :=
  (piGL n R).codRestrict (En n R) (fun g => piGL_range_le n R ⟨g, rfl⟩)

/-- `J_n(R) = ker π_n`. -/
def Jn (n : ℕ) (R : Type*) [Ring R] : Subgroup (St n R) := (piE n R).ker

/-! ## Functoriality, for the map `Γ = St_12(R) → St_12(F_2)` of PAPER 2 -/

theorem stRels_mapsTo {n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) :
    (stRels n R).MapsTo (FreeGroup.map (fun g : StGen n R => (g.1, φ g.2))) (stRels n S) := by
  intro r hr
  rcases hr with (⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, a, b, hjk, hil, rfl⟩) |
      ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩
  · exact Or.inl (Or.inl ⟨i, j, h, φ a, φ b, by simp [xw, map_add]⟩)
  · exact Or.inl (Or.inr ⟨i, j, k, l, hij, hkl, φ a, φ b, hjk, hil, by simp [xw, comm]⟩)
  · exact Or.inr ⟨i, j, k, hij, hjk, hik, φ a, φ b, by simp [xw, comm, map_mul]⟩

/-- The homomorphism `St_n(R) → St_n(S)` induced by a ring homomorphism, `x_{ij}(a) ↦ x_{ij}(φ a)`. -/
def stMap {n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) : St n R →* St n S :=
  PresentedGroup.map _ (stRels_mapsTo φ)

/-! ## PAPER 1 -/

/-- PAPER 1, Theorem 1.1, first sentence. -/
theorem reading_paper1_thm_1_1_first :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ HasOrdinaryFinitePresentation G ∧ IsPeriodic G :=
  sorry

/-- PAPER 1, Theorem 1.1, second sentence. -/
theorem reading_paper1_thm_1_1_second :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R),
      Infinite (St 12 R) ∧ HasOrdinaryFinitePresentation (St 12 R) ∧ IsPeriodic (St 12 R) :=
  sorry

/-- PAPER 1, Corollary (a periodic Kazhdan group), with "in particular, nonamenable". -/
theorem reading_paper1_cor_kazhdan :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R),
      Infinite (St 12 R) ∧ HasOrdinaryFinitePresentation (St 12 R) ∧ IsPeriodic (St 12 R) ∧
      HasPropertyT (St 12 R) ∧ ¬ IsAmenable (St 12 R) :=
  sorry

/-! ## PAPER 2 -/

/-- PAPER 2, Theorem 1.1. -/
theorem reading_paper2_thm_1_1 :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ IsResiduallyFinite G ∧
      HasOrdinaryFinitePresentation G ∧ IsTwoGroup G :=
  sorry

/-- PAPER 2, abstract: `Γ = St_12(R)` (the infinite, finitely presented, periodic group of the
companion paper) is residually finite; `G = ker(Γ → St_12(F_2))` has finite index, is infinite,
finitely presented, residually finite, and every element of `G` has finite 2-power order. -/
theorem reading_paper2_abstract :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (φ : R →ₐ[ZMod 2] ZMod 2),
      -- Γ is the companion paper's group
      Infinite (St 12 R) ∧ HasOrdinaryFinitePresentation (St 12 R) ∧ IsPeriodic (St 12 R) ∧
      -- Γ is residually finite
      IsResiduallyFinite (St 12 R) ∧
      -- G = ker(Γ → St_12(F_2))
      (let G : Subgroup (St 12 R) := (stMap (n := 12) (φ : R →+* ZMod 2)).ker
       Finite (St 12 R ⧸ G) ∧ Infinite G ∧ HasOrdinaryFinitePresentation G ∧
         IsResiduallyFinite G ∧ IsTwoGroup G) :=
  sorry

end ReaderA

/-
## Ambiguities and choices

* Indices. The text indexes roots by `1 ≤ i, j ≤ n`; I use `Fin n` (`0..n-1`), an order-irrelevant
  relabelling. Generators are pairs (root with `i ≠ j`, ring element), so "every root symbol has
  unequal row and column indices" is built into the generator type.
* Relations. Each relation `lhs = rhs` is encoded by the relator `lhs * rhs⁻¹` (for the
  commutation family, `[x,y] = 1` by the relator `[x,y]`). The commutator is `[g,h] = g h g⁻¹ h⁻¹`
  exactly as the text says. The commutation family is taken literally: all `(i,j),(k,l)` with
  `j ≠ k`, `i ≠ l`, including `(k,l) = (i,j)` (which only says `x_{ij}(a)` and `x_{ij}(b)`
  commute, a consequence of the additive relation anyway).
* `R`. "Unital associative algebra over `F_2`" is `Ring R` plus `Algebra (ZMod 2) R`; `R` is not
  assumed commutative. `R` lives in `Type`.
* `E_n(R)`, `π_n`, `J_n(R)`. `e_{ij}(a)` is the unit `1 + single i j a` of `M_n(R)` (inverse
  `e_{ij}(-a)`, proved). `E_n(R)` is the subgroup of `GL_n(R) = (M_n(R))ˣ` generated by them.
  `π_n` is built with `PresentedGroup.toGroup`, with the Steinberg relations verified for the
  elementary matrices (proved, no `sorry`), and corestricted to `E_n(R)` (the range inclusion is
  proved). Surjectivity onto `E_n(R)` is a fact stated in the text, not used, not asserted.
  `J_n(R)` is the kernel of `π_n`. No junk: everything here is an honest construction.
* Ordinary finite presentation. Defined literally: `G ≃* FreeGroup (Fin n) ⧸ normalClosure rels`
  with `rels` a `Finset`. (Mathlib's `Group.IsFinitelyPresented` would also do; I preferred the
  literal wording. The text stresses that no variety identities are implicit; the definition has
  none.) The relators are not required to be reduced or nonempty; this does not matter.
* Periodic: `∀ g, IsOfFinOrder g`. Infinite: Mathlib's `Infinite`.
* Theorem 1.1 of PAPER 1 has two sentences, written as two theorems. The second fixes `n = 12`
  and existentially quantifies the algebra `R` (the "construction below" is not in the excerpt).
* Corollary: "The group `St_12(R)` of Theorem 1.1" refers to the specific construction, which the
  excerpt does not give. I state it as: there is a unital associative `F_2`-algebra `R` for which
  `St_12(R)` is infinite, finitely presented, periodic, has (T) and is not amenable. This is
  stronger than (implies) Theorem 1.1's second sentence; it does not pin down the paper's `R`.
* Property (T). Written as the text defines it: for every complex Hilbert space `H` (taken in
  `Type`; for a countable group such as a finitely presented one, separable spaces suffice, so this
  is no restriction) and every homomorphism `ρ : G →* unitary (H →L[ℂ] H)` (a unitary
  representation; no continuity is needed since `G` is discrete), if there are almost invariant
  unit vectors (for every finite `K ⊆ G` and `ε > 0`, a unit `v` with `‖ρ(g)v - v‖ < ε` for
  `g ∈ K`; finite = compact in a discrete group) then there is a nonzero invariant vector.
* Nonamenability. The excerpt does not define amenability. I used the standard definition for
  discrete groups: a left-invariant, finitely additive, nonnegative mean of total mass one on all
  subsets; "nonamenable" is its negation. I could not find a Mathlib notion of amenable group.
* Residually finite: literal; the finite target groups range over `Type` (no loss: any finite
  group is isomorphic to one in `Type`).
* 2-group: "every element has finite 2-power order": `IsOfFinOrder g ∧ ∃ m, orderOf g = 2 ^ m`.
  The explicit `IsOfFinOrder` avoids relying on Mathlib's convention `orderOf g = 0` for elements
  of infinite order (it is in fact redundant, since `2 ^ m ≠ 0`).
* PAPER 2, Theorem 1.1: there exists a group (in `Type`) that is infinite, residually finite, has
  an ordinary finite presentation, and is a 2-group.
* PAPER 2, abstract. The map `Γ → St_12(F_2)` is not specified in the excerpt. I take it to be the
  map induced (via `x_{ij}(a) ↦ x_{ij}(φ a)`, proved well defined) by an `F_2`-algebra
  homomorphism `φ : R → F_2` (an augmentation), and existentially quantify `R` and `φ`.
  "Of a companion paper" is rendered by requiring `Γ` to be infinite, finitely presented and
  periodic (the companion's Theorem 1.1); the specific companion `R` cannot be pinned down from
  the excerpt. Finite index is `Finite (Γ ⧸ G)` (avoids the convention `index = 0` for infinite
  index). `G` is the kernel as a subgroup, viewed as a group in its own right. "The orders of its
  elements are unbounded" (a separate sentence of the abstract and of the introduction) is not
  included, as the brief lists only the items above; it would read
  `∀ N : ℕ, ∃ g : G, N < orderOf g`.
* Not asserted: that `π_n` is surjective onto `E_n(R)`, and nothing from PAPER 1 about the
  nil/radical algebras of its abstract (not requested).
-/

-- ===== reader B: runs/2026-12-02T0028Z/O/burnside/B/reading.lean

namespace ReaderB

/-! ## Paper 1: the Steinberg group -/

section Steinberg

variable (n : ℕ) (R : Type) [Ring R]

/-- Generators `x_{ij}(a)`: an ordered pair `i ≠ j` of indices and a ring element. -/
abbrev Gen := {p : Fin n × Fin n // p.1 ≠ p.2} × R

variable {n R}

/-- The free-group letter `x_{ij}(a)`. -/
def xg (i j : Fin n) (h : i ≠ j) (a : R) : FreeGroup (Gen n R) := FreeGroup.of (⟨(i, j), h⟩, a)

variable (n R)

/-- Relators of the three families, written as `w = 1`, with `[g,h] = g h g⁻¹ h⁻¹`. -/
def stRels : Set (FreeGroup (Gen n R)) :=
  {w | ∃ (i j : Fin n) (h : i ≠ j) (a b : R),
      w = xg i j h (a + b) * (xg i j h a * xg i j h b)⁻¹} ∪
  {w | ∃ (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) (_ : j ≠ k) (_ : i ≠ l) (a b : R),
      w = xg i j hij a * xg k l hkl b * (xg i j hij a)⁻¹ * (xg k l hkl b)⁻¹} ∪
  {w | ∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R),
      w = xg i j hij a * xg j k hjk b * (xg i j hij a)⁻¹ * (xg j k hjk b)⁻¹ * (xg i k hik (a * b))⁻¹}

/-- The Steinberg group `St_n(R)` by the presentation in the text. -/
abbrev St := PresentedGroup (stRels n R)

variable {n R}

lemma single_sq_zero (i j : Fin n) (h : i ≠ j) (a b : R) :
    (Matrix.single i j a : Matrix (Fin n) (Fin n) R) * Matrix.single i j b = 0 :=
  Matrix.single_mul_single_of_ne (c := a) i j i h.symm b

/-- The elementary matrix `e_{ij}(a)` as a unit of `Mat_n(R)` (ones on the diagonal, `a` at `(i,j)`). -/
def eUnit (i j : Fin n) (h : i ≠ j) (a : R) : (Matrix (Fin n) (Fin n) R)ˣ :=
  ⟨1 + Matrix.single i j a, 1 + Matrix.single i j (-a),
    by simp only [mul_add, add_mul, single_sq_zero i j h, mul_one, one_mul, add_zero]
       rw [add_assoc, ← Matrix.single_add]; simp,
    by simp only [mul_add, add_mul, single_sq_zero i j h, mul_one, one_mul, add_zero]
       rw [add_assoc, ← Matrix.single_add]; simp⟩

variable (n R)

/-- `E_n(R)`: the subgroup of `GL_n(R)` generated by the elementary matrices. -/
def Esub : Subgroup (Matrix (Fin n) (Fin n) R)ˣ :=
  Subgroup.closure {u | ∃ (i j : Fin n) (h : i ≠ j) (a : R), u = eUnit i j h a}

/-- The map on the free group sending `x_{ij}(a)` to `e_{ij}(a)`; `π_n` is induced by it. -/
def phiFree : FreeGroup (Gen n R) →* (Matrix (Fin n) (Fin n) R)ˣ :=
  FreeGroup.lift (fun g => eUnit g.1.1.1 g.1.1.2 g.1.2 g.2)

/-- `J_n(R) = ker (π_n : St_n(R) → E_n(R))`. Since every element of `St_n(R)` is the class of a
free-group word `w` and `π_n [w] = phiFree w`, this is the image of `ker phiFree` in `St_n(R)`;
it equals the kernel of `π_n` because `π_n` is well defined (the text's claim). -/
def J : Subgroup (St n R) := (phiFree n R).ker.map (PresentedGroup.mk (stRels n R))

end Steinberg

/-! ## Notions used in the theorems -/

/-- Ordinary finite presentation: iso to a quotient of a free group on finitely many generators
by the normal closure of finitely many words. -/
def OrdinarilyFinitelyPresented (G : Type) [Group G] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (rels : Finset (FreeGroup ι)),
    Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup ι)))

/-- Periodic: every element has finite order. -/
def IsPeriodic (G : Type) [Group G] : Prop := ∀ g : G, IsOfFinOrder g

/-- Residually finite: every nonidentity element survives in some finite quotient (homomorphism
to a finite group). -/
def IsResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q), f g ≠ 1

/-- 2-group in the text's sense: every element has finite 2-power order (the group may be infinite). -/
def IsTwoGroup (G : Type) [Group G] : Prop := ∀ g : G, ∃ k : ℕ, orderOf g = 2 ^ k

/-- Kazhdan's property (T) for a discrete group: every unitary representation on a complex Hilbert
space with almost invariant unit vectors has a nonzero invariant vector. (Hilbert spaces in `Type`.) -/
def HasPropertyT (G : Type) [Group G] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℂ] H)),
    (∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ v : H, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π g v - v‖ < ε) →
    ∃ v : H, v ≠ 0 ∧ ∀ g : G, π g v = v

open Classical in
/-- Amenability of a discrete group via Følner sets (equivalent to the invariant-mean definition
by Følner's theorem). -/
def IsAmenableGroup (G : Type) [Group G] : Prop :=
  ∀ (K : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ k ∈ K, ((symmDiff (F.image (fun x => k * x)) F).card : ℝ) ≤ ε * (F.card : ℝ)

/-! ## Paper 1, Theorem 1.1 and Corollary -/

/-- Theorem 1.1, first sentence. -/
theorem readingP1Theorem1_1_first :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ OrdinarilyFinitelyPresented G ∧ IsPeriodic G := by
  sorry

/-- Theorem 1.1, second sentence ("more precisely"). -/
theorem readingP1Theorem1_1_second :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R),
      Infinite (St 12 R) ∧ OrdinarilyFinitelyPresented (St 12 R) ∧ IsPeriodic (St 12 R) := by
  sorry

/-- Corollary: the same group is also Kazhdan and nonamenable. The "in particular" is stated
as a separate conjunct (nonamenable). -/
theorem readingP1Corollary :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R),
      Infinite (St 12 R) ∧ OrdinarilyFinitelyPresented (St 12 R) ∧ IsPeriodic (St 12 R) ∧
      HasPropertyT (St 12 R) ∧ ¬ IsAmenableGroup (St 12 R) := by
  sorry

/-! ## Paper 2 -/

/-- Theorem 1.1 of paper 2. -/
theorem readingP2Theorem1_1 :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ OrdinarilyFinitelyPresented G ∧
      IsResiduallyFinite G ∧ IsTwoGroup G := by
  sorry

section Map

variable {n : ℕ} {R S : Type} [Ring R] [Ring S]

/-- Free-group lift of the map `St_n(R) → St_n(S)` induced by a ring map `φ`:
`x_{ij}(a) ↦ x_{ij}(φ a)`. -/
def stMapFree (φ : R →+* S) : FreeGroup (Gen n R) →* St n S :=
  FreeGroup.lift (fun g => PresentedGroup.of (⟨g.1.1, g.1.2⟩, φ g.2))

/-- Kernel of the induced map `St_n(R) → St_n(S)`: as for `J`, the image of the kernel of the
free-group lift (every element of `St_n(R)` is the class of a word). -/
def stKer (φ : R →+* S) : Subgroup (St n R) := (stMapFree (n := n) φ).ker.map (PresentedGroup.mk _)

end Map

/-- Abstract of paper 2: `Γ = St_12(R)` is residually finite, and `G = ker (Γ → St_12(𝔽₂))` is a
finite-index subgroup that is infinite, ordinarily finitely presented, residually finite, and all of
whose elements have 2-power order. (The map `R → 𝔽₂` is existentially quantified.) -/
theorem readingP2Abstract :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (φ : R →+* ZMod 2),
      Infinite (St 12 R) ∧ OrdinarilyFinitelyPresented (St 12 R) ∧ IsPeriodic (St 12 R) ∧
      IsResiduallyFinite (St 12 R) ∧
      (stKer (n := 12) φ).FiniteIndex ∧ Infinite (stKer (n := 12) φ) ∧
      OrdinarilyFinitelyPresented (stKer (n := 12) φ) ∧
      IsResiduallyFinite (stKer (n := 12) φ) ∧ IsTwoGroup (stKer (n := 12) φ) := by
  sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES
* Steinberg group: generators are pairs (i,j) of distinct indices in Fin n (a subtype) with a in R; R is
  any ring (the theorem uses a unital F2-algebra; St only needs the ring). Relators exactly as in the text:
  (1) x_ij(a+b) = x_ij(a) x_ij(b); (2) [x_ij(a), x_kl(b)] = 1 when j ≠ k and i ≠ l (this includes
  coincidences like (i,j) = (k,l) excluded by j≠k; indices i≠j, k≠l are generator side conditions);
  (3) [x_ij(a), x_jk(b)] = x_ik(ab) for i,j,k pairwise distinct. Commutators are written out as g h g⁻¹ h⁻¹, the text's convention. "n ≥ 3" is not imposed in the definition (the text assumes it for the matrices);
  everything below uses n = 12.
* π_n and J_n: π_n would be `PresentedGroup.toGroup` of e_ij, which needs a proof that the relators map
  to 1 (matrix identities). To avoid a heavy lemma I define J_n as the image of ker(phiFree) in St_n(R),
  which equals ker π_n exactly when π_n is well defined (the text asserts it). J is thus defined but
  does not occur in any theorem (the theorems do not mention J_n). E_n(R) is `Esub`, generated by
  elementary unit matrices built as `1 + Matrix.single i j a` (R need not be commutative).
* "Unital associative F2-algebra R": `Ring R` and `Algebra (ZMod 2) R`, existentially.
* Theorem 1.1 of paper 1: first sentence is existence of an infinite group (Type) with an ordinary finite
  presentation and every element of finite order (IsOfFinOrder). Second sentence: for the same R the group
  St_12(R) has all three properties. The algebra R "constructed below" is existentially quantified (the
  construction is not in the excerpt).
* Ordinary finite presentation: iso with PresentedGroup of a Finset of relators on a Fintype of generators.
  Group in Type (universe 0) throughout.
* Corollary: property (T) is not in Mathlib; I define it for a discrete group: all unitary representations
  on complex Hilbert spaces (in universe 0; every unitary representation is a direct sum of separable ones
  so this is no restriction) with almost invariant unit vectors (for each finite K and ε>0 a unit vector moved
  less than ε by each element of K) have a nonzero invariant vector. Nonamenability: Mathlib has no notion of an
  amenable discrete group that I used; I define amenable via Følner sets (finite nonempty F with
  |kF Δ F| ≤ ε |F| for k ∈ K) and state ¬ amenable. The implication "(T) + infinite ⇒ nonamenable" is
  not formalized as a separate theorem; the statement asserts both facts of the same group.
* Residual finiteness: the text's definition (a homomorphism to a finite group, group in Type, that is
  nontrivial on g), not Mathlib's `Group.ResiduallyFinite`.
* 2-group: ∀ g, ∃ k, orderOf g = 2^k (orderOf = 0 means infinite order, so this gives finite 2-power order;
  the group may be infinite). The group G in paper 2's abstract is the subgroup, viewed as a type `↥G`.
* Abstract: Γ→St_12(F2) is not specified in the excerpt. I take it to be induced by some ring homomorphism
  φ : R →+* ZMod 2 (existentially quantified; a ring hom from an F2-algebra is automatically F2-linear),
  sending x_ij(a) to x_ij(φ a). The kernel is defined as the image of the kernel of the free-group lift
  (equal to ker of the induced map, which exists since φ is a ring map). If the paper's map is a specific
  augmentation, my existential statement is weaker (it allows any φ). "Finite index" is `Subgroup.FiniteIndex`
  (index ≠ 0, i.e. genuinely finite index, not a junk value, since Mathlib's index of an infinite-index
  subgroup is 0). The orders-unbounded sentence is not written.
* Paper 2 Theorem 1.1 is the group-only version; the abstract sentence ties it to the Steinberg group of paper 1,
  which I state separately (readingP2Abstract), with R again existential and the same R for Γ and G.
* Not written: nothing else; the infinite-dimensional nil-algebra claims in paper 1's abstract are
  outside the brief.
-/

-- ===== reader C: runs/2026-12-02T0028Z/O/burnside/C/reading.lean

namespace ReaderC

open Classical

/-!
Blind reading C of the Burnside-type excerpts (target O75).
PAPER 1: the Steinberg group St_n(R) by its presentation, J_n(R), Theorem 1.1 and the
Corollary (property (T), nonamenability).
PAPER 2: residual finiteness, 2-groups, Theorem 1.1, and the abstract's sentence about
Gamma = St_12(R) and G = ker(Gamma to St_12(F_2)).
-/

/-- Root symbols: index pairs (i, j) with i ≠ j. -/
abbrev RootSym (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Generators x_ij(a) with i ≠ j and a in R. -/
abbrev StGen (n : ℕ) (R : Type) : Type := RootSym n × R

/-- The free-group word x_ij(a) for i ≠ j. For i = j the value is 1; the relators below only
use i ≠ j, so this value never enters a relator. -/
noncomputable def xgen (n : ℕ) (R : Type) [Ring R] (i j : Fin n) (a : R) :
    FreeGroup (StGen n R) :=
  if h : i ≠ j then FreeGroup.of (⟨(i, j), h⟩, a) else 1

/-- The commutator [g, h] = g h g⁻¹ h⁻¹ as in the text. -/
def comm {G : Type} [Group G] (g h : G) : G := g * h * g⁻¹ * h⁻¹

/-- The Steinberg relators of the text:
(A) x_ij(a+b) = x_ij(a) x_ij(b) for i ≠ j;
(C) [x_ij(a), x_kl(b)] = 1 for j ≠ k and i ≠ l (with i ≠ j and k ≠ l);
(P) [x_ij(a), x_jk(b)] = x_ik(ab) for i, j, k pairwise distinct.
Each relator is written as an element of the free group that must become 1. -/
def StRels (n : ℕ) (R : Type) [Ring R] : Set (FreeGroup (StGen n R)) :=
  {r | ∃ i j : Fin n, ∃ a b : R, i ≠ j ∧
      r = xgen n R i j (a + b) * (xgen n R i j a * xgen n R i j b)⁻¹} ∪
  {r | ∃ i j k l : Fin n, ∃ a b : R, i ≠ j ∧ k ≠ l ∧ j ≠ k ∧ i ≠ l ∧
      r = comm (xgen n R i j a) (xgen n R k l b)} ∪
  {r | ∃ i j k : Fin n, ∃ a b : R, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      r = comm (xgen n R i j a) (xgen n R j k b) * (xgen n R i k (a * b))⁻¹}

/-- The Steinberg group St_n(R) by generators x_ij(a) and relations StRels. -/
abbrev Steinberg (n : ℕ) (R : Type) [Ring R] : Type := PresentedGroup (StRels n R)

/-- The image of x_ij(a) in St_n(R). -/
noncomputable def stx (n : ℕ) (R : Type) [Ring R] (i j : Fin n) (a : R) : Steinberg n R :=
  PresentedGroup.mk (StRels n R) (xgen n R i j a)

/-- The elementary matrix e_ij(a) = 1 + a E_ij (ones on the diagonal, a at (i, j)). -/
def elemMat (n : ℕ) (R : Type) [Ring R] (i j : Fin n) (a : R) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single i j a

/-- E_n(R): the subgroup of units of M_n(R) generated by the elementary matrices e_ij(a),
i ≠ j. -/
noncomputable def ElemGroup (n : ℕ) (R : Type) [Ring R] :
    Subgroup (Matrix (Fin n) (Fin n) R)ˣ :=
  Subgroup.closure {u | ∃ (i j : Fin n) (a : R), i ≠ j ∧ (u : Matrix (Fin n) (Fin n) R) = elemMat n R i j a}

/-- The map pi_n : St_n(R) to E_n(R) is the homomorphism sending x_ij(a) to e_ij(a). Its
existence (the relators map to 1) is not proved here; I take any homomorphism with these
values on generators as a parameter, `IsElemHom`. Such a homomorphism is unique because the
generators generate St_n(R). -/
def IsElemHom (n : ℕ) (R : Type) [Ring R]
    (π : Steinberg n R →* (Matrix (Fin n) (Fin n) R)ˣ) : Prop :=
  ∀ (i j : Fin n) (a : R), i ≠ j →
    (↑(π (stx n R i j a)) : Matrix (Fin n) (Fin n) R) = elemMat n R i j a

/-- J_n(R): the kernel of pi_n (given as a homomorphism satisfying `IsElemHom`). -/
def Jker (n : ℕ) (R : Type) [Ring R] (π : Steinberg n R →* (Matrix (Fin n) (Fin n) R)ˣ) :
    Subgroup (Steinberg n R) :=
  π.ker

/-- Residual finiteness, as the text states it: for every g ≠ 1 there is a homomorphism to a
finite group with nonidentity value at g. -/
def IsResFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1

/-- A 2-group in the text's sense: every element has finite 2-power order, i.e. g^(2^k) = 1
for some k. The group itself need not be finite. -/
def IsTwoGroup (G : Type) [Group G] : Prop :=
  ∀ g : G, ∃ k : ℕ, g ^ (2 ^ k) = 1

/-- Kazhdan property (T), in the form "every unitary representation with almost invariant unit
vectors has a nonzero invariant vector". Unitary representations are homomorphisms into the
linear isometric automorphisms of a complex Hilbert space H. -/
def HasPropT (G : Type) [Group G] : Prop :=
  ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)),
    (∀ ε : ℝ, 0 < ε → ∀ F : Finset G, ∃ v : H, ‖v‖ = 1 ∧ ∀ g ∈ F, ‖ρ g v - v‖ < ε) →
    ∃ w : H, w ≠ 0 ∧ ∀ g : G, ρ g w = w

/-- Amenability, written through the Følner condition: for every finite F and every ε > 0
there is a finite nonempty A with |gA Δ A| < ε |A| for g in F. (I take this as the
definition of amenability for a discrete group; by Følner's theorem it is equivalent to the
invariant-mean definition.) -/
def IsFolnerAmenable (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ A : Finset G, A.Nonempty ∧
    ∀ g ∈ F,
      (((A.image (fun a => g * a)) \ A ∪ (A \ A.image (fun a => g * a))).card : ℝ) <
        ε * (A.card : ℝ)

/-- PAPER 1, Theorem 1.1: there is a unital associative F_2-algebra R such that St_12(R) is
infinite, ordinarily (= group-theoretically) finitely presented, and periodic. -/
theorem reading_O75_p1_thm11 :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R),
      Infinite (Steinberg 12 R) ∧
      Group.IsFinitelyPresented (Steinberg 12 R) ∧
      ∀ g : Steinberg 12 R, IsOfFinOrder g := by
  sorry

/-- PAPER 1, Corollary: the group St_12(R) of Theorem 1.1 is infinite, finitely presented,
periodic, has Kazhdan's property (T), and is nonamenable. -/
theorem reading_O75_p1_cor :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R),
      Infinite (Steinberg 12 R) ∧
      Group.IsFinitelyPresented (Steinberg 12 R) ∧
      (∀ g : Steinberg 12 R, IsOfFinOrder g) ∧
      HasPropT (Steinberg 12 R) ∧
      ¬ IsFolnerAmenable (Steinberg 12 R) := by
  sorry

/-- PAPER 2, Theorem 1.1: there is an infinite residually finite group with an ordinary finite
presentation in which every element has finite 2-power order. -/
theorem reading_O75_p2_thm11 :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ Group.IsFinitelyPresented G ∧ IsResFinite G ∧ IsTwoGroup G := by
  sorry

/-- PAPER 2, abstract: for Gamma = St_12(R) of the companion paper and a ring map psi : R to F_2
with induced homomorphism phi : Gamma to St_12(F_2) (sending x_ij(a) to x_ij(psi a)), with
G = ker phi: Gamma is residually finite; G has finite index, is infinite, ordinarily finitely
presented and residually finite; every element of G has finite 2-power order; and the orders
of elements of G are unbounded. -/
theorem reading_O75_p2_abstract :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R)
      (ψ : R →+* ZMod 2) (φ : Steinberg 12 R →* Steinberg 12 (ZMod 2)),
      (∀ (i j : Fin 12) (a : R), i ≠ j → φ (stx 12 R i j a) = stx 12 (ZMod 2) i j (ψ a)) ∧
      IsResFinite (Steinberg 12 R) ∧
      φ.ker.index ≠ 0 ∧
      Infinite φ.ker ∧
      Group.IsFinitelyPresented φ.ker ∧
      IsResFinite φ.ker ∧
      IsTwoGroup φ.ker ∧
      ∀ N : ℕ, ∃ g : φ.ker, N < orderOf g := by
  sorry

/-
Comment block: ambiguities and choices (reading C, O75).

PAPER 1
1. R: the excerpt builds R from a construction it does not state. Theorem 1.1 and the
   Corollary are therefore existential over R, a unital associative F_2-algebra, written as
   `Ring R` plus `Algebra (ZMod 2) R`. I did not write R as finite-dimensional.
2. Generators: x_ij(a) for a in R, with i ≠ j. I encode the root symbols as the subtype
   {p : Fin n × Fin n // p.1 ≠ p.2}. Indices 1..n are 0-based Fin n.
3. Relators: exactly the three families (A), (C), (P) of the text, as Set (FreeGroup _).
   [g,h] is g h g⁻¹ h⁻¹ as stated. For (C) I take i ≠ j and k ≠ l (root symbols), plus
   j ≠ k and i ≠ l; for (P) I take i, j, k pairwise distinct.
   The free-group term xgen is `if h : i ≠ j then of (…) else 1`; it is only applied with
   i ≠ j in the relators, so the else-branch is never used.
4. Presentation finiteness: the generating set is indexed by R, so the Steinberg presentation
   has as many generators as R has elements. The text's "ordinary finite presentation" is
   written as Mathlib's `Group.IsFinitelyPresented` (a group-theoretic notion), not as a
   property of this particular presentation. This is the reading of the text's "finitely
   presented". The text does not state that R is finite.
5. J_n(R): the text defines pi_n : St_n(R) to E_n(R) by sending x_ij(a) to e_ij(a), and J_n(R)
   as its kernel. Proving that pi_n exists needs the relators to be checked in GL_n(R). I did
   not prove this. I take pi as a parameter with `IsElemHom` (it has the right values on
   generators), and J_n(R) is ker pi. Uniqueness: pi is determined by its generator values.
6. E_n(R): the subgroup of units of M_n(R) generated by the units whose underlying matrix is
   some e_ij(a), i ≠ j. "The elementary matrices" are written as 1 + single i j a. This is
   stated in the text's matrix form; the unit-ness is a consequence of the matrix being
   invertible and is not proved here.
7. Theorem 1.1: the first sentence "there is an infinite periodic group with an ordinary
   finite presentation" is covered by St_12(R) for that R. I wrote the three properties in the
   theorem: infinite, finitely presented (Mathlib's Group.IsFinitelyPresented), and periodic
   (every element has finite order, IsOfFinOrder). The text's "order may depend on the element"
   is respected: there is no uniform bound.
8. Corollary:
   (T): written as HasPropT over complex Hilbert spaces, using homomorphisms into H ≃ₗᵢ[ℂ] H as
   unitary representations, with "almost invariant unit vectors" as: for every ε > 0 and
   finite F there is a unit v with ‖ρ g v - v‖ < ε for g in F. The conclusion: a nonzero
   invariant vector exists. This is my choice of representation convention (the excerpt does
   not specify complex or real Hilbert spaces; the complex one is standard for (T)).
   Nonamenable: written as ¬ IsFolnerAmenable, using the Følner condition as the definition
   of amenability for discrete groups (Følner's theorem makes it equivalent to the usual
   invariant-mean definition). Mathlib does not define amenability of discrete groups in
   the form needed, so this is an encoding choice.
   "Infinite, finitely presented, periodic" as in Theorem 1.1.

PAPER 2
9. Residual finiteness: "for every nonidentity g, a homomorphism to a finite group whose
   value at g is nonidentity", written with Q : Type, Group Q, Finite Q. This agrees with
   Mathlib's Group.ResiduallyFinite, which I did not use, to keep the text's wording.
10. 2-groups: "every element has finite 2-power order" as ∀ g, ∃ k, g^(2^k) = 1. This is
    "finite 2-power order" (orderOf g is a power of 2 and is finite). The group need not be
    finite (the text says so).
11. Theorem 1.1: ∃ G with Group, Infinite, Group.IsFinitelyPresented, IsResFinite, IsTwoGroup.
    The text says "in which every element has finite 2-power order" and "ordinary finite
    presentation"; both are written as above.
12. Abstract: "Γ = St_12(R) of a companion paper": R is the companion's R, which the excerpt does
    not identify, so the abstract's claim is existential over R. The map Gamma to St_12(F_2) is
    not described in the excerpt; I take it as the homomorphism phi induced by a ring map
    psi : R → F_2, with phi(x_ij(a)) = x_ij(psi a), as a hypothesis `φ` with its generator
    values. This is my reading; the excerpt does not say that the map comes from a ring map.
    "Finite-index subgroup G": written as φ.ker.index ≠ 0 (Mathlib's index is 0 for infinite
    index). "Infinite", "ordinarily finitely presented" (Group.IsFinitelyPresented), "residually
    finite" (IsResFinite), "every element of G has finite 2-power order" (IsTwoGroup) and
    "orders unbounded" (∀ N, some g in G has orderOf g > N) are each written.
    Junk: orderOf of a non-finite-order element is 0, but G is periodic, so orders are not
    junk in the claim.
13. Residual finiteness of Gamma (the first clause of the abstract) is written for the same R.

GENERAL
14. Decidability: `open Classical` is used for finite sets (image, filter) and for the
    Følner definition. It does not change any meaning.
15. Nothing is junk-valued: no ℕ subtraction, division, or sSup/sInf appears in the statements.
    Real numbers appear only in the Følner ε and the card comparison (which uses ℝ casts).
-/

end ReaderC
