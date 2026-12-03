import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Discrete
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The paradoxical decomposition of `FreeGroup (Fin 2)` and the nonexistence of invariant means

Mathlib only. `firstLetter x` is the first letter of the reduced word of `x`; the sets
`A s = {x | firstLetter x = some s}` are pairwise disjoint, do not contain `1`, and satisfy
`(of i)⁻¹ * x ∈ A (i, false) ↔ x ∉ A (i, true)`, i.e. `of i • A (i, false) = (A (i, true))ᶜ`
(`mem_A_inv_iff`). Consequently no positive normalized mean on `G →ᵇ ℂ`, invariant under left
translation `f ↦ f (g⁻¹ * ·)` by the two generators, exists (`not_exists_invariant_mean`), for any
discrete topology on `FreeGroup (Fin 2)`.
-/

namespace FreeGroupParadox

open FreeGroup

variable {α : Type*} [DecidableEq α]

/-- The first letter of the reduced word of `x` (`none` for `x = 1`). -/
def firstLetter (x : FreeGroup α) : Option (α × Bool) := x.toWord.head?

/-- The set of elements whose reduced word starts with the letter `s`. -/
def A (s : α × Bool) : Set (FreeGroup α) := {x | firstLetter x = some s}

theorem one_not_mem_A (s : α × Bool) : (1 : FreeGroup α) ∉ A s := by
  simp [A, firstLetter]

theorem A_disjoint {s t : α × Bool} (h : s ≠ t) : Disjoint (A s) (A t) := by
  rw [Set.disjoint_left]
  intro x hs ht
  simp only [A] at hs ht
  change firstLetter x = some s at hs
  change firstLetter x = some t at ht
  exact h (Option.some_injective _ (hs.symm.trans ht))

omit [DecidableEq α] in
theorem inv_of_eq_mk (a : α) : (of a)⁻¹ = mk [(a, false)] := by
  rw [of, inv_mk]; rfl

/-- Key combinatorial fact: `(of a)⁻¹ * x` starts with `a⁻¹` iff `x` does not start with `a`. -/
theorem firstLetter_inv_of_mul (a : α) (x : FreeGroup α) :
    firstLetter ((of a)⁻¹ * x) = some (a, false) ↔ firstLetter x ≠ some (a, true) := by
  unfold firstLetter
  rw [inv_of_eq_mk, toWord_mk_mul_eq]
  have hred : FreeGroup.IsReduced x.toWord := isReduced_toWord
  generalize x.toWord = w at hred ⊢
  simp only [Bool.not_false]
  by_cases h : w.head? = some (a, true)
  · simp only [h, ↓reduceIte]
    simp only [ne_eq, not_true_eq_false, iff_false]
    match w, h, hred with
    | [_], _, _ => simp
    | _ :: c :: t, h, hred =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq]
      rintro rfl
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
      exact Bool.noConfusion (hred.1 rfl)
  · simp only [h, ↓reduceIte]
    simp [h]

theorem mem_A_inv_iff (a : α) (x : FreeGroup α) :
    (of a)⁻¹ * x ∈ A (a, false) ↔ x ∉ A (a, true) :=
  firstLetter_inv_of_mul a x

open scoped BoundedContinuousFunction

section Mean

variable [TopologicalSpace (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))]

/-- Indicator of `A s` as a bounded continuous complex function. -/
noncomputable def chi (s : Fin 2 × Bool) : FreeGroup (Fin 2) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun x => if firstLetter x = some s then 1 else 0) 1
    (fun x => by split_ifs <;> simp)

theorem chi_apply (s : Fin 2 × Bool) (x : FreeGroup (Fin 2)) :
    chi s x = if firstLetter x = some s then 1 else 0 := rfl

/-- No positive normalized complex mean on `FreeGroup (Fin 2) →ᵇ ℂ` is invariant under the left
translations `f ↦ f (g⁻¹ * ·)`. -/
theorem not_exists_invariant_mean :
    ¬ ∃ m : (FreeGroup (Fin 2) →ᵇ ℂ) →ₗ[ℂ] ℂ,
      m (BoundedContinuousFunction.const (FreeGroup (Fin 2)) 1) = 1 ∧
      (∀ f : FreeGroup (Fin 2) →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
        0 ≤ (m f).re ∧ (m f).im = 0) ∧
      ∀ (g : FreeGroup (Fin 2)) (f : FreeGroup (Fin 2) →ᵇ ℂ),
        m (f.compContinuous ⟨fun x => g⁻¹ * x, continuous_of_discreteTopology⟩) = m f := by
  rintro ⟨m, h1, hpos, hinv⟩
  set one := BoundedContinuousFunction.const (FreeGroup (Fin 2)) (1 : ℂ)
  -- translating the indicator of `A (i, false)` by `of i` gives `1 - indicator of A (i, true)`
  have htr : ∀ i : Fin 2,
      (chi (i, false)).compContinuous ⟨fun x => (of i)⁻¹ * x, continuous_of_discreteTopology⟩
        = one - chi (i, true) := by
    intro i
    ext x
    rw [BoundedContinuousFunction.compContinuous_apply, BoundedContinuousFunction.sub_apply]
    show chi (i, false) ((of i)⁻¹ * x) = 1 - chi (i, true) x
    rw [chi_apply, chi_apply]
    by_cases hx : firstLetter x = some (i, true)
    · have : ¬ firstLetter ((of i)⁻¹ * x) = some (i, false) :=
        fun h => (firstLetter_inv_of_mul i x).1 h hx
      simp [hx, this]
    · have : firstLetter ((of i)⁻¹ * x) = some (i, false) := (firstLetter_inv_of_mul i x).2 hx
      simp [hx, this]
  have hm : ∀ i : Fin 2, m (chi (i, false)) = 1 - m (chi (i, true)) := by
    intro i
    rw [← hinv (of i) (chi (i, false)), htr i, map_sub, h1]
  set h := one - (chi (0, true) + chi (0, false) + chi (1, true) + chi (1, false)) with hh
  have hval : ∀ x, 0 ≤ (h x).re ∧ (h x).im = 0 := by
    intro x
    have : h x = 1 - ((chi (0, true) x + chi (0, false) x) + chi (1, true) x + chi (1, false) x) :=
      rfl
    rw [this, chi_apply, chi_apply, chi_apply, chi_apply]
    rcases hx : firstLetter x with _ | ⟨i, b⟩
    · simp
    · fin_cases i <;> cases b <;> simp
  have hmh : m h = -1 := by
    rw [hh, map_sub, map_add, map_add, map_add, hm 0, hm 1, h1]
    ring
  have := (hpos h hval).1
  rw [hmh] at this
  norm_num at this

end Mean

end FreeGroupParadox

#print axioms FreeGroupParadox.firstLetter_inv_of_mul
#print axioms FreeGroupParadox.not_exists_invariant_mean
