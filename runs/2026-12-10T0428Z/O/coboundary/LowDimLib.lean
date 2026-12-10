import Readings.coboundary
import Closure.CoboundaryLib

/-!
# O124 (`CoboundaryExpanders`): the frozen `main` in every dimension `d ≥ 1`, and the abstract readings

The frozen `OAI.CoboundaryExpanders.MainStatement` quantifies over `d ≥ 3`, and scope document 177
says "the graph and two-dimensional cases ... are separate". This module tests by compilation
whether OpenAI's library proof of `main` actually needs `3 ≤ d`.

## Part 1: verbatim copies with `3 ≤ d` replaced by `1 ≤ d`

The six declarations below are copied verbatim from OpenAI's library (pin 3344da5); the ONLY change
in each is the hypothesis `3 ≤ d` → `1 ≤ d` (in a binder `(hd : 3 ≤ d)`, `∀ hd : 3 ≤ d`, or
`∀ d : ℕ, 3 ≤ d →`). Sources:
* `constructed_pure_bounded_growing`            — `OAI/Combinatorics/Coboundary/Realization.lean:319`
* `constructed_connected_pure_bounded_growing`  — `Realization.lean:344`
* `constructed_expansion_of_open_inputs`        — `Realization.lean:680`
* `reduction_to_three_open_inputs`              — `Realization.lean:717`
* `reduction_to_positive_open_inputs`           — `OAI/GroupTheory/Congruence/ProStability.lean:209`
* `MainStatement` (def)                         — `OAI/Combinatorics/Coboundary/Complex.lean:87`
* `main`                                        — `OAI/Combinatorics/Coboundary/Main.lean:93`

They live in the child namespace `OAI.CoboundaryExpanders.Construction.LowDim`, so that every
library name used in the copied bodies (`finiteSkeleton`, `uniform_gamma_vanishing`, ...) resolves
to the library declaration through the enclosing namespaces, while the copied names
(`constructed_pure_bounded_growing`, `MainStatement`, ...) resolve to the copies here (Lean's
namespace resolution returns the innermost match). The `open`s are those of the source sections.

All `by omega` side goals of the copies hold for `d ≥ 1`: the inputs
`uniform_infinite_coset_positive`, `actual_uniform_cosystolic`, `oppositionAcyclic_iff_positive`
need `2 ≤ 2d`; `finiteSkeleton_connected` needs `1 ≤ d`; `finiteCosetComplex_positive_cohomology`
is only used for `0 < i < d ≤ 2d - 1`; `uniform_gamma_vanishing` is used with `2j + 2 ≤ 2d` for
`0 < j < d`; `ambient_cosystolic_of_skeleton` needs `i < 2d - 1` for `i < d`, true for `d ≥ 1`.
So no step of OpenAI's proof needs `d ≥ 3`: `3 ≤ d` is only a hypothesis of the outer wrappers.

## Part 2: the abstract readings

`closure_{A,B,C}_dim_one` are the bridges of `Closure.CoboundaryLib` (= `Closure.Coboundary` with
the library import) applied to `LowDim.main` instead of the frozen `main`; their bodies are those of
`closure_{A,B,C}_dim` with `3 ≤ d` → `1 ≤ d` and the source theorem replaced. They instantiate
`LowDimsA/B/C`, closing the three abstract readings.
-/

namespace OAI

noncomputable section
open CategoryTheory
open scoped BigOperators
open CategoryTheory Finsupp
open CategoryTheory Finsupp MonoidalCategory
open scoped BigOperators Matrix
open scoped Matrix
open scoped MonoidAlgebra
open CategoryTheory CategoryTheory.Limits
open Filter

namespace CoboundaryExpanders.Construction.LowDim

/-- `OAI.CoboundaryExpanders.MainStatement` (Complex.lean:87) with `3 ≤ d` replaced by `1 ≤ d`. -/
def MainStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ (D : ℕ) (ε : ℝ), 0 < ε ∧
      ∃ X : ℕ → Complex,
        (∀ m, (X m).Pure d ∧ (X m).Connected) ∧
        Tendsto (fun m => ((X m).facesOf 0).card) atTop atTop ∧
        (∀ m (v : Fin (X m).vertexCount), (X m).topDegree d v ≤ D) ∧
        ∀ m i, i < d → ∀ f : (X m).Cochain i,
          ε * (X m).distance d i f ((X m).coboundaries i) ≤
            (X m).norm d (i + 1) ((X m).coboundary i f)

section
open Filter CosetConstruction _root_.OAI.CoboundaryExpanders.Complex
variable (p n : ℕ) [Fact p.Prime]

theorem constructed_pure_bounded_growing (d : ℕ) (hd : 1 ≤ d) :
    ∃ D : ℕ, (∀ m, (finiteSkeleton p (2 * d) (by omega) d m).Pure d) ∧
      Tendsto (fun m => ((finiteSkeleton p (2 * d) (by omega) d m).facesOf 0).card)
        atTop atTop ∧
      ∀ m (v : Fin (finiteSkeleton p (2 * d) (by omega) d m).vertexCount),
        (finiteSkeleton p (2 * d) (by omega) d m).topDegree d v ≤ D := by
  refine ⟨localBound p (2 * d) * Nat.choose (2 * d) d, ?_, ?_, ?_⟩
  · exact fun m => finiteSkeleton_pure p (2 * d) (by omega) (by omega) m
  · exact finiteSkeleton_vertex_faces_growth p (2 * d) (by omega) d
  · exact fun m v => finiteSkeleton_degree p (2 * d) (by omega) d m v

end

section
open Filter _root_.OAI.CoboundaryExpanders.Complex
variable (p n : ℕ) [Fact p.Prime]

theorem constructed_connected_pure_bounded_growing (d : ℕ) (hd : 1 ≤ d) :
    ∃ D : ℕ,
      (∀ m, (finiteSkeleton p (2 * d) (by omega) d m).Pure d ∧
        (finiteSkeleton p (2 * d) (by omega) d m).Connected) ∧
      Tendsto (fun m => ((finiteSkeleton p (2 * d) (by omega) d m).facesOf 0).card)
        atTop atTop ∧
      ∀ m (v : Fin (finiteSkeleton p (2 * d) (by omega) d m).vertexCount),
        (finiteSkeleton p (2 * d) (by omega) d m).topDegree d v ≤ D := by
  obtain ⟨D, hpure, hgrowth, hdegree⟩ := constructed_pure_bounded_growing p d hd
  exact ⟨D, fun m => ⟨hpure m, finiteSkeleton_connected p (2 * d) (by omega) d m (by omega)⟩,
    hgrowth, hdegree⟩

end

section
open _root_.OAI.CoboundaryExpanders.Complex Filter
variable (p n : ℕ) [Fact p.Prime]

theorem constructed_expansion_of_open_inputs (d : ℕ) (hd : 1 ≤ d) (hp : Odd p)
    (hL : OppositionAcyclic p (2*d) (by omega))
    (hz : ∀ i : ℕ, 0 < i → i < d →
      CongruenceCokernels.ProZero p (2*d-1) i ∧ CongruenceCokernels.ProZero p (2*d) i)
    (hq : UniformCosystolic p (2*d) (by omega)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m i, i < d →
      ∀ f : (finiteSkeleton p (2*d) (by omega) d m).Cochain i,
        ε * (finiteSkeleton p (2*d) (by omega) d m).distance d i f
            ((finiteSkeleton p (2*d) (by omega) d m).coboundaries i) ≤
          (finiteSkeleton p (2*d) (by omega) d m).norm d (i+1)
            ((finiteSkeleton p (2*d) (by omega) d m).coboundary i f) := by
  obtain ⟨η,hη,hq⟩ := hq
  have hM : 0 < (localBound p (2*d) : ℝ) := by exact_mod_cast localBound_pos p (2*d)
  refine ⟨(η / localBound p (2*d)) / localBound p (2*d), div_pos (div_pos hη hM) hM, ?_⟩
  intro m i hi f
  have hvanish : (finiteCosetComplex p (2*d) (by omega) (m+2)).cocycles i =
      (finiteCosetComplex p (2*d) (by omega) (m+2)).coboundaries i := by
    by_cases hi0 : i = 0
    · subst i
      exact cocycles_zero_eq_coboundaries_of_connected
        (finiteCosetComplex_connected p (2*d) (by omega) (m+2) (by omega))
    · exact finiteCosetComplex_positive_cohomology p (2*d) (by omega) hp hL
        (m+2) i (by omega) (by omega) (by omega) (hz i (by omega) hi).1 (hz i (by omega) hi).2
  apply skeleton_expansion (finiteCosetComplex_pure p (2*d) (by omega) (m+2)) hi (by omega)
    (div_nonneg hη.le hM.le) (finiteCosetComplex_coface_bounds p (2*d) (by omega) (m+2) d)
    hvanish _ f
  intro g
  exact ambient_cosystolic_of_skeleton
    (finiteCosetComplex_pure p (2*d) (by omega) (m+2)) (by omega : i < 2*d-1)
    (by omega) hM hη.le (finiteCosetComplex_coface_bounds p (2*d) (by omega) (m+2) (2*d-1))
    ((skeleton_cosystolic_iff (by omega : i < 2*d-1) η).mp (hq (m+2) (by omega) i (by omega))) g

end

section
open Construction

theorem reduction_to_three_open_inputs
    (hinputs : ∀ d : ℕ, ∀ hd : 1 ≤ d, ∃ p : ℕ, ∃ hp : p.Prime, Odd p ∧
      letI : Fact p.Prime := ⟨hp⟩
      OppositionAcyclic p (2*d) (by omega) ∧
      (∀ i : ℕ, 0 < i → i < d →
        CongruenceCokernels.ProZero p (2*d-1) i ∧ CongruenceCokernels.ProZero p (2*d) i) ∧
      UniformCosystolic p (2*d) (by omega)) : MainStatement := by
  intro d hd
  obtain ⟨p,hp,ho,hL,hz,hq⟩ := hinputs d hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,hPC,hgrowth,hdegree⟩ := constructed_connected_pure_bounded_growing p d hd
  obtain ⟨ε,hε,hexp⟩ := constructed_expansion_of_open_inputs p d hd ho hL hz hq
  exact ⟨D,ε,hε,finiteSkeleton p (2*d) (by omega) d,hPC,hgrowth,hdegree,hexp⟩

theorem reduction_to_positive_open_inputs
    (hinputs : ∀ d : ℕ, ∀ hd : 1 ≤ d, ∃ p : ℕ, ∃ hp : p.Prime, Odd p ∧
      letI : Fact p.Prime := ⟨hp⟩
      (∀ j : ℕ, 0 < j → j < 2*d-1 →
        (infiniteCosetComplex p (2*d) (by omega)).chainComplex.ExactAt j) ∧
      (∀ i : ℕ, 0 < i → i < d →
        CongruenceCokernels.ProZero p (2*d-1) i ∧ CongruenceCokernels.ProZero p (2*d) i) ∧
      UniformCosystolic p (2*d) (by omega)) : MainStatement := by
  apply reduction_to_three_open_inputs
  intro d hd
  obtain ⟨p,hp,ho,hL,hz,hq⟩ := hinputs d hd
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,ho,(oppositionAcyclic_iff_positive p (2*d) (by omega)).mpr hL,hz,hq⟩

/-- `OAI.CoboundaryExpanders.main` (Main.lean:93), body verbatim, for every `d ≥ 1`. -/
theorem main : MainStatement := by
  apply reduction_to_positive_open_inputs
  intro d hd
  obtain ⟨Q₁,hQ₁⟩ := uniform_infinite_coset_positive (2*d) (by omega)
  obtain ⟨Q₂,hQ₂⟩ := actual_uniform_cosystolic (2*d) (by omega)
  obtain ⟨Q₃,hQ₃⟩ := uniform_gamma_vanishing (2*d+1)
  obtain ⟨p,hbound,hp⟩ := Nat.exists_infinite_primes (max 3 (max Q₁ (max Q₂ Q₃))+1)
  have hQ : max 3 (max Q₁ (max Q₂ Q₃)) < p := by omega
  have hp2 : p ≠ 2 := by have := le_max_left 3 (max Q₁ (max Q₂ Q₃)); omega
  have ho : Odd p := hp.odd_of_ne_two hp2
  let : Fact p.Prime := ⟨hp⟩
  have h₁ : Q₁ < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hQ
  have h₂ : Q₂ < p := lt_of_le_of_lt
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hQ
  have h₃ : Q₃ < p := lt_of_le_of_lt
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hQ
  refine ⟨p,hp,ho,hQ₁ p h₁,?_,hQ₂ p inferInstance h₂⟩
  intro j hj hjd
  constructor
  · apply proZero_of_target_vanishing
    intro m hm
    exact hQ₃ p ho h₃ j hj (2*d-1+1) (by omega) (by omega) m hm
  · apply proZero_of_target_vanishing
    intro m hm
    exact hQ₃ p ho h₃ j hj (2*d+1) (by omega) (by omega) m hm

end

/-- Sanity: the copy agrees with the frozen statement on `d ≥ 3` (it is literally stronger). -/
theorem main_implies_frozen : MainStatement → OAI.CoboundaryExpanders.MainStatement :=
  fun h d hd => h d (by omega)

end CoboundaryExpanders.Construction.LowDim

end

end OAI

/-! ## Part 2: the three abstract readings -/

namespace CoboundaryClosure

open Filter

-- as in `Closure.CoboundaryLib`: the library makes `Complex.Face` reducible; use its own instances
noncomputable local instance (X : OAI.CoboundaryExpanders.Complex) (i : ℕ) : Fintype (X.Face i) := X.instFintypeFace i
noncomputable local instance (X : OAI.CoboundaryExpanders.Complex) (i : ℕ) : DecidableEq (X.Face i) :=
  X.instDecidableEqFace i

/-- `closure_A_dim` of `Closure.Coboundary` for `1 ≤ d`, from `LowDim.main`. -/
theorem closure_A_dim_one (d : ℕ) (hd : 1 ≤ d) : ReaderA.BoundedDegreeCoboundaryExpanders d := by
  obtain ⟨D, ε, hε, X, hpc, htend, hdeg, hexp⟩ := OAI.CoboundaryExpanders.Construction.LowDim.main d hd
  refine ⟨D, ε, hε, fun m => toA (X m), fun m => ⟨?_, ?_⟩, fun m => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [toA_face]; exact (vertices_nonempty _ (hpc m).2).map
  · intro u v hu hv
    exact rtg_map id (fun a b h => h.2) (conn (X m) _ (hpc m).2 u v hu hv)
  · rw [toA_face]; exact (hpc m).1.1.map
  · exact pure_card (X m) _ (hpc m).1
  · intro σ hσ
    rw [toA_face]
    exact pure_sub (X m) _ (hpc m).1 σ hσ
  · refine htend.congr (fun m => ?_)
    show _ = ((toA (X m)).face 0).card
    rw [toA_face, Finset.card_map]
  · intro m v
    show (((toA (X m)).face d).filter _).card ≤ D
    rw [toA_face]
    exact deg_le (X m) _ d D (hdeg m) v _ (fun _ => Iff.rfl)
  · intro m i hi f
    have h := hexp m i hi (f ∘ eA (X m) i)
    have hf : f = (f ∘ eA (X m) i) ∘ (eA (X m) i).symm := by funext τ; simp
    calc ε * (toA (X m)).cdist d i f ((toA (X m)).coboundaries i)
        ≤ ε * (X m).distance d i (f ∘ eA (X m) i) ((X m).coboundaries i) :=
          mul_le_mul_of_nonneg_left (distA (X m) d i f) hε.le
      _ ≤ (X m).norm d (i + 1) ((X m).coboundary i (f ∘ eA (X m) i)) := h
      _ = (toA (X m)).cnorm d (i + 1) ((toA (X m)).cobdry i f) := by
          conv_rhs => rw [hf]
          rw [cobA, normA]

theorem lowDimsA : LowDimsA := ⟨closure_A_dim_one 1 le_rfl, closure_A_dim_one 2 (by norm_num)⟩

theorem closure_A_reading_abstract_every_dimension_lib :
    type_of% @ReaderA.reading_abstract_every_dimension :=
  closure_A_reading_abstract_modulo lowDimsA

/-- `closure_B_dim` of `Closure.Coboundary` for `1 ≤ d`, from `LowDim.main`. -/
theorem closure_B_dim_one (d : ℕ) (hd : 1 ≤ d) : ReaderB.BoundedDegreeCoboundaryExpanders d := by
  obtain ⟨D, ε, hε, X, hpc, htend, hdeg, hexp⟩ := OAI.CoboundaryExpanders.Construction.LowDim.main d hd
  refine ⟨D, ε, hε, fun m => (X m).vertexCount, fun m => toB (X m),
    fun m => ⟨?_, ?_, ?_⟩, fun m => ?_, ?_, ?_, ?_⟩
  · rw [toB_level]; exact (hpc m).1.1.map
  · exact pure_card (X m) _ (hpc m).1
  · intro σ hσ
    rw [toB_level]
    exact pure_sub (X m) _ (hpc m).1 σ hσ
  · intro u v hu hv
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact rtg_map id (fun a b h => (SimpleGraph.fromRel_adj _ a b).2 ⟨h.1, Or.inl (by convert h.2; rfl)⟩)
      (conn (X m) _ (hpc m).2 u v hu hv)
  · refine htend.congr (fun m => ?_)
    show _ = ((toB (X m)).level 0).card
    rw [toB_level, Finset.card_map]
  · intro m v
    dsimp only
    rw [toB_level]
    convert deg_le (X m) (Function.Embedding.refl _) d D (hdeg m) v (fun τ => v ∈ τ)
      (fun _ => Iff.rfl)
  · intro m i hi f
    have h := hexp m i hi (f ∘ eB (X m) i)
    have hf : f = (f ∘ eB (X m) i) ∘ (eB (X m) i).symm := by funext τ; simp
    calc ε * (toB (X m)).cdist d i f ((toB (X m)).coboundaries i)
        ≤ ε * (X m).distance d i (f ∘ eB (X m) i) ((X m).coboundaries i) :=
          mul_le_mul_of_nonneg_left (distB (X m) d i f) hε.le
      _ ≤ (X m).norm d (i + 1) ((X m).coboundary i (f ∘ eB (X m) i)) := h
      _ = (toB (X m)).cnorm d (i + 1) ((toB (X m)).cobound i f) := by
          conv_rhs => rw [hf]
          rw [cobB, normB]

theorem lowDimsB : LowDimsB := ⟨closure_B_dim_one 1 le_rfl, closure_B_dim_one 2 (by norm_num)⟩

theorem closure_B_reading_abstract_lib : type_of% @ReaderB.reading_abstract :=
  closure_B_reading_abstract_modulo lowDimsB

/-- `closure_C_dim` of `Closure.Coboundary` for `1 ≤ d`, from `LowDim.main`. -/
theorem closure_C_dim_one (d : ℕ) (hd : 1 ≤ d) :
    ∃ (D : ℕ) (ε : ℝ) (Y : ℕ → ReaderC.FinComplex), ReaderC.FamilyOK d D ε Y := by
  obtain ⟨D, ε, hε, X, hpc, htend, hdeg, hexp⟩ := OAI.CoboundaryExpanders.Construction.LowDim.main d hd
  refine ⟨D, ε, fun m => toC (X m), hε, fun m => ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := (hpc m).1.1.map (f := emb (X m) Fin.valEmbedding)
    rw [← toC_face] at hτ
    exact ⟨τ, (Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2⟩
  · intro σ hσ
    refine ⟨pure_card (X m) _ (hpc m).1 σ hσ, ?_⟩
    obtain ⟨τ, hτ, hsub⟩ := pure_sub (X m) _ (hpc m).1 σ hσ
    rw [← toC_face] at hτ
    exact ⟨τ, (Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2, hsub⟩
  · intro u v hu hv
    exact rtg_map id (fun a b h => h.2) (conn (X m) _ (hpc m).2 u v hu hv)
  · intro v
    show (((toC (X m)).faceSet d).filter _).card ≤ D
    rw [toC_face]
    exact deg_le (X m) _ d D (hdeg m) v _ (fun _ => Iff.rfl)
  · refine htend.congr (fun m => ?_)
    show _ = ((toC (X m)).faceSet 0).card
    rw [toC_face, Finset.card_map]
  · intro m i hi f
    have h := hexp m i hi (f ∘ eC (X m) i)
    have hf : f = (f ∘ eC (X m) i) ∘ (eC (X m) i).symm := by funext τ; simp
    calc ε * ReaderC.FinComplex.cdist (toC (X m)) d i f
          (ReaderC.FinComplex.cobBoundary (toC (X m)) i)
        ≤ ε * (X m).distance d i (f ∘ eC (X m) i) ((X m).coboundaries i) :=
          mul_le_mul_of_nonneg_left (distC (X m) d i f) hε.le
      _ ≤ (X m).norm d (i + 1) ((X m).coboundary i (f ∘ eC (X m) i)) := h
      _ = ReaderC.FinComplex.cnorm (toC (X m)) d (i + 1)
            (ReaderC.FinComplex.cobound (toC (X m)) i f) := by
          conv_rhs => rw [hf]
          rw [cobC, normC]

theorem lowDimsC : LowDimsC := ⟨closure_C_dim_one 1 le_rfl, closure_C_dim_one 2 (by norm_num)⟩

theorem closure_C_reading_abstract_every_positive_dimension_lib :
    type_of% @ReaderC.reading_abstract_every_positive_dimension :=
  closure_C_reading_abstract_modulo lowDimsC

end CoboundaryClosure

#print axioms OAI.CoboundaryExpanders.Construction.LowDim.main
#print axioms CoboundaryClosure.closure_A_reading_abstract_every_dimension_lib
#print axioms CoboundaryClosure.closure_B_reading_abstract_lib
#print axioms CoboundaryClosure.closure_C_reading_abstract_every_positive_dimension_lib
