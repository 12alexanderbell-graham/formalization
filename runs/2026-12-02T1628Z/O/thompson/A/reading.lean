import Mathlib

/-!
# Blind reading (reader A): Thompson's group F is nonamenable

Source: `thompson/sources/thompson.tex` (abstract and introduction).

* Thompson's group `F` is read as a set of homeomorphisms of the unit interval
  `Set.Icc (0:ℝ) 1`, sitting inside Mathlib's group `I ≃ₜ I`, whose multiplication is
  composition: `(h * g) x = h (g x)` (`Homeomorph.mul_apply`), i.e. `hg = h ∘ g`.
* Amenability of a discrete group is the invariant-mean definition of the text, written
  with `ℓ^∞(G; ℝ)` as the submodule of bounded functions in `G → ℝ`.
* The Følner condition is a separate definition.
-/

namespace ReaderA

open scoped symmDiff

/-! ## Thompson's group F -/

/-- The closed unit interval `[0, 1]`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- A real number is a dyadic rational: of the form `k / 2 ^ n` with `k ∈ ℤ`, `n ∈ ℕ`. -/
def IsDyadic (x : ℝ) : Prop :=
  ∃ (k : ℤ) (n : ℕ), x = (k : ℝ) / (2 : ℝ) ^ n

/-- `h` is piecewise linear with finitely many pieces, dyadic rational breakpoints and slopes
in `2 ^ ℤ`: there is a finite subdivision `0 = x 0 < x 1 < ⋯ < x n = 1` by dyadic rationals
and integer exponents `s i` such that on each piece `[x i, x (i+1)]` the map `h` is affine with
slope `2 ^ (s i)`. -/
def IsDyadicPL (h : I → I) : Prop :=
  ∃ (n : ℕ) (x : Fin (n + 1) → ℝ) (s : Fin n → ℤ),
    StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = 1 ∧ (∀ i, IsDyadic (x i)) ∧
    ∀ i : Fin n, ∀ y z : I,
      x i.castSucc ≤ (y : ℝ) → (y : ℝ) ≤ x i.succ →
      x i.castSucc ≤ (z : ℝ) → (z : ℝ) ≤ x i.succ →
      ((h z : ℝ) - (h y : ℝ)) = (2 : ℝ) ^ (s i) * ((z : ℝ) - (y : ℝ))

/-- The underlying set of Thompson's group `F`: increasing piecewise linear homeomorphisms of
`[0, 1]` with finitely many pieces, dyadic rational breakpoints and slopes in `2 ^ ℤ`. -/
def thompsonSet : Set (I ≃ₜ I) :=
  {h | StrictMono (h : I → I) ∧ IsDyadicPL (h : I → I)}

/-- Reading of the (implicit) claim that `F` is a group under composition: the set
`thompsonSet` is the carrier of a subgroup of `I ≃ₜ I` (whose multiplication is
`(h * g) x = h (g x)`). Such a subgroup is unique when it exists (`Subgroup.ext`). -/
theorem reading_F_isSubgroup :
    ∃ F : Subgroup (I ≃ₜ I), (F : Set (I ≃ₜ I)) = thompsonSet := sorry

/-- Sanity check of the multiplication convention `hg = h ∘ g` in `I ≃ₜ I`. -/
example (h g : I ≃ₜ I) : ⇑(h * g) = ⇑h ∘ ⇑g := rfl

/-! ## Amenability of a discrete group -/

/-- `ℓ^∞(G; ℝ)`: the bounded real-valued functions on `G`, as a submodule of `G → ℝ`.
(No topology on `G` is used, so `G` is treated as discrete.) -/
def ellInf (G : Type*) : Submodule ℝ (G → ℝ) where
  carrier := {φ | ∃ C : ℝ, ∀ g, |φ g| ≤ C}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := by
    rintro φ ψ ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun g => (abs_add_le _ _).trans (add_le_add (hC g) (hD g))⟩
  smul_mem' := by
    rintro c φ ⟨C, hC⟩
    refine ⟨|c| * C, fun g => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC g) (abs_nonneg c)

/-- The constant function `1` in `ℓ^∞(G; ℝ)`. -/
def ellInfOne (G : Type*) : ellInf G :=
  ⟨fun _ => 1, ⟨1, fun _ => by simp⟩⟩

/-- The left translate `g ↦ φ (h g)` of a bounded function `φ`. -/
def leftTranslate {G : Type*} [Group G] (h : G) (φ : ellInf G) : ellInf G :=
  ⟨fun g => (φ : G → ℝ) (h * g), by
    obtain ⟨C, hC⟩ := φ.2
    exact ⟨C, fun g => hC (h * g)⟩⟩

/-- A discrete group `G` is amenable if there is a linear functional
`M : ℓ^∞(G; ℝ) → ℝ` with `M 1 = 1`, `M φ ≥ 0` whenever `φ ≥ 0`, and
`M (g ↦ φ (h g)) = M φ` for every `h ∈ G`. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ M : ellInf G →ₗ[ℝ] ℝ,
    M (ellInfOne G) = 1 ∧
    (∀ φ : ellInf G, (∀ g, 0 ≤ (φ : G → ℝ) g) → 0 ≤ M φ) ∧
    ∀ (h : G) (φ : ellInf G), M (leftTranslate h φ) = M φ

/-! ## The Følner condition -/

open Classical in
/-- The Følner condition (left-translation form of the text, display `eq:folner`):
for every finite `S ⊆ G` and every `ε > 0` there is a nonempty finite `A ⊆ G` with
`|hA ∆ A| / |A| < ε` for all `h ∈ S`. -/
def FolnerCondition (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ A : Finset G, A.Nonempty ∧
      ∀ h ∈ S, ((((A.image (fun a => h * a)) ∆ A).card : ℝ) / (A.card : ℝ)) < ε

/-! ## The claims -/

/-- The forward Følner implication used by the text (a theorem of the literature,
Følner 1955): every amenable (discrete) group satisfies the Følner condition. -/
theorem reading_folner_forward (G : Type*) [Group G] :
    IsAmenable G → FolnerCondition G := sorry

/-- Theorem `thm:main`: Thompson's group `F` is not amenable.
Stated for any subgroup of `I ≃ₜ I` whose carrier is `thompsonSet`
(there is one, by `reading_F_isSubgroup`, and it is unique). -/
theorem reading_main (F : Subgroup (I ≃ₜ I)) (hF : (F : Set (I ≃ₜ I)) = thompsonSet) :
    ¬ IsAmenable F := sorry

/-- Combined form of the main theorem, not relying on `reading_F_isSubgroup`. -/
theorem reading_main_exists :
    ∃ F : Subgroup (I ≃ₜ I), (F : Set (I ≃ₜ I)) = thompsonSet ∧ ¬ IsAmenable F := sorry

/-- What the text implies via the forward Følner implication: `F` fails the Følner
condition. -/
theorem reading_not_folner (F : Subgroup (I ≃ₜ I)) (hF : (F : Set (I ≃ₜ I)) = thompsonSet) :
    ¬ FolnerCondition F := sorry

/-- Geoghegan's (1979) conjecture: Thompson's group `F` is nonamenable. -/
def GeogheganConjecture : Prop :=
  ∀ F : Subgroup (I ≃ₜ I), (F : Set (I ≃ₜ I)) = thompsonSet → ¬ IsAmenable F

/-- Abstract: "This confirms Geoghegan's conjecture". -/
theorem reading_geoghegan : GeogheganConjecture := sorry

end ReaderA

/-
## Ambiguities and choices (reader A)

1. Ambient group. `F` is read as a subset of Mathlib's group `Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1`,
   whose multiplication is `(h * g) x = h (g x)` (checked by the `example` above), matching the
   text's convention `hg = h ∘ g`. I did not prove that `thompsonSet` is closed under composition
   and inverse (it requires refining subdivisions); instead the closure is a separate reading
   theorem `reading_F_isSubgroup` (the text's implicit claim "F is a group"), and the main
   theorem is stated for every subgroup with carrier `thompsonSet` plus a combined existential
   form `reading_main_exists`, so the main statement is not vacuous if that closure fails.
   The topology of `I ≃ₜ I` plays no role: amenability is defined purely algebraically, so `F`
   is "regarded as a discrete group".

2. "Piecewise linear with finitely many pieces, dyadic rational breakpoints": encoded by a finite
   subdivision `x : Fin (n+1) → ℝ`, strictly increasing, from `0` to `1`, all points dyadic, with
   `h` affine on each closed piece with slope `2 ^ (s i)`, `s i ∈ ℤ` (real `zpow`, never `0 ^ _`).
   The subdivision may contain points that are not genuine breakpoints (equal slopes on both
   sides); this does not change the set, since the genuine breakpoints are a subset of the
   subdivision points and conversely the genuine breakpoints together with `0, 1` form such a
   subdivision. "Dyadic rational" is `k / 2 ^ n` with `k ∈ ℤ`, `n ∈ ℕ` (denominator never zero).
   Dyadic images of breakpoints are not required: they follow (h 0 = 0 and the slope data).
   "Increasing" is written as `StrictMono` on `I`; it also follows from positive slopes.

3. `ℓ^∞(G; ℝ)` is the submodule of bounded functions in `G → ℝ` (bound `|φ g| ≤ C`), not
   `BoundedContinuousFunction` (that would need a discrete topology synonym on `F`). The mean is
   an `ℝ`-linear map on that submodule; continuity is not demanded (the text does not demand it;
   positivity plus `M 1 = 1` implies it anyway). Positivity is pointwise `φ ≥ 0 → M φ ≥ 0`.
   Left invariance is `M (g ↦ φ (h g)) = M φ` exactly as written.

4. Mathlib: there is no definition of an amenable discrete group by invariant means. The file
   `Mathlib/MeasureTheory/Group/FoelnerFilter.lean` has Følner filters for measure-preserving
   actions and a lemma named `IsFoelner.amenable`, whose conclusion is existence of a
   `G`-invariant finitely additive probability measure on the acting space; it is not the
   text's definition, so I wrote my own.

5. Følner condition: `hA` is the image of `A` under left multiplication by `h`; `∆` is `Finset`
   symmetric difference; the ratio is in `ℝ` with `A` nonempty, so the denominator is nonzero
   (no `x / 0` junk). Cardinalities are of finite sets only. Decidable equality is classical
   (the Prop does not depend on the instance). The text says the forward implication follows
   from Moore's sum bound by shrinking the tolerance; I state only the individual strict bound
   form the text uses, for all groups (`reading_folner_forward`).

6. "Resolves the amenability problem for F" is not given a separate statement: it is the same
   content as `reading_main` / `reading_geoghegan`. Geoghegan's conjecture is stated as a
   `def … : Prop` with the same content as the main theorem.

7. `reading_not_folner` is my reading of "Thus amenability requires finite sets whose relative
   boundaries are simultaneously small": combined with the main theorem the text's approach is
   to show the Følner condition fails for `F`; I state that failure. (By the converse of
   Følner's theorem it is equivalent to non-amenability, but the text only uses the forward
   direction.)
-/
