import Mathlib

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
