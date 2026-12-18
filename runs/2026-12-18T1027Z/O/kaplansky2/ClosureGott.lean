import Mathlib
import Readings.Kaplansky2
import ComparatorChallenges.KaplanskyFinitelyPresented

/-! # Target O, family O3: the Gottschalk consequence derived from the frozen theorem (run 2026-12-18T1027Z)

The manuscript states, as proved, "a negative resolution of Gottschalk's conjecture for the group in Theorem 1.1"
(source lines 45-52: "the coefficients of b_out define a local rule, the coefficients of a_out give a left inverse
on all configurations, and a nonzero coefficient of b_out a_out - 1 identifies a missing point-indicator
configuration"). The family has no Lean statement of it (row O3, filed 2026-11-27 as undisclosed, minor). It follows
from the frozen `finitelyPresented_counterexample` (taken with `type_of%`, never retyped), because the frozen field is
finite: general tool below.

General tool (`lca`, `lca_mul`, `lca_one`, `lca_indicator`, `lca_inj_not_surj`): for a ring `K` and a group `G`,
`c ∈ K[G]` acts on configurations `x : G → K` by the cellular automaton `lca c x g = ∑_h c(h) x(g h)` with memory
set `supp c`; `lca c ∘ lca d = lca (c d)`, `lca 1 = id`, and `lca c` sends the indicator of `1` to `g ↦ c(g⁻¹)`.
So `a b = 1` makes `lca b` injective (left inverse `lca a`), and if `lca b` were also surjective then
`lca (b a) = id`, hence `b a = 1` (evaluate at the indicator). With `K` finite this is an injective, non-surjective
cellular automaton on a finite alphabet. -/

namespace TargetO.Gottschalk

open Finsupp

section Tool

open MonoidAlgebra

variable {K G : Type*} [CommRing K] [Group G]

/-- general tool: the linear cellular automaton of `c ∈ K[G]`: `x ↦ (g ↦ ∑_h c(h) x(g h))`. -/
noncomputable def lca (c : MonoidAlgebra K G) (x : G → K) : G → K :=
  fun g => c.coeff.sum (fun h r => r * x (g * h))

theorem lca_mul (c d : MonoidAlgebra K G) (x : G → K) : lca c (lca d x) = lca (c * d) x := by
  funext g
  simp only [lca, MonoidAlgebra.mul_def, coeff_finsuppSum, coeff_single]
  rw [Finsupp.sum_sum_index (by intros; simp) (by intros; simp [add_mul])]
  refine Finsupp.sum_congr (fun h _ => ?_)
  rw [Finsupp.sum_sum_index (by intros; simp) (by intros; simp [add_mul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun k _ => ?_)
  rw [Finsupp.sum_single_index (by simp)]
  simp [mul_assoc]

theorem lca_one (x : G → K) : lca (1 : MonoidAlgebra K G) x = x := by
  funext g
  simp [lca, MonoidAlgebra.one_def, coeff_single, Finsupp.sum_single_index]

open Classical in
/-- the indicator configuration of the identity. -/
noncomputable def ind (G : Type*) [Group G] (K : Type*) [CommRing K] : G → K :=
  fun h => if h = 1 then 1 else 0

theorem lca_indicator (c : MonoidAlgebra K G) (g : G) : lca c (ind G K) g = c.coeff g⁻¹ := by
  classical
  simp only [lca, ind]
  have : (fun (h : G) (r : K) => r * (if g * h = 1 then (1 : K) else 0)) =
      fun h r => if g⁻¹ = h then r else 0 := by
    funext h r
    by_cases hh : g⁻¹ = h
    · subst hh; simp
    · have : g * h ≠ 1 := fun e => hh (inv_eq_of_mul_eq_one_right e)
      simp [hh, this]
  convert Finsupp.sum_ite_self_eq c.coeff g⁻¹ using 2

theorem lca_injective_rep {c d : MonoidAlgebra K G} (h : lca c (ind G K) = lca d (ind G K)) : c = d := by
  apply coeff_injective
  ext m
  have := congrFun h m⁻¹
  rwa [lca_indicator, lca_indicator, inv_inv] at this

/-- general tool: from `a b = 1`, `b a ≠ 1` in `K[G]`, the cellular automaton of `b` is injective and not
surjective. -/
theorem lca_inj_not_surj (a b : MonoidAlgebra K G) (hab : a * b = 1) (hba : b * a ≠ 1) :
    Function.Injective (lca b) ∧ ¬ Function.Surjective (lca b) := by
  have hl : Function.LeftInverse (lca a) (lca b) := fun x => by rw [lca_mul, hab, lca_one]
  refine ⟨hl.injective, fun hs => hba ?_⟩
  apply lca_injective_rep
  rw [← lca_mul, lca_one]
  obtain ⟨x, hx⟩ := hs (ind G K)
  rw [← hx, hl x]

/-- `lca c` is a cellular automaton with memory set `supp c` and local rule `y ↦ ∑_{u ∈ supp c} c(u) y(u)`. -/
theorem lca_eq_local (c : MonoidAlgebra K G) (x : G → K) (g : G) :
    lca c x g = ∑ u : c.coeff.support, c.coeff u * x (g * u) := by
  simp only [lca, Finsupp.sum]
  exact (Finset.sum_coe_sort c.coeff.support (fun u => c.coeff u * x (g * u))).symm

end Tool

/-- Reader A: some group of Theorem 1.1 (with its field and its pair) is not surjunctive. -/
theorem A_gottschalk : (type_of% @OAI.KaplanskyCounterexample.finitelyPresented_counterexample) →
    (type_of% @ReaderA.BlindReadingA.Kaplansky.reading_gottschalk) := by
  rintro ⟨K, hF, hFt, hc, G, hG, hfp, ⟨ℓ, hℓ, ho, g, hg⟩, a, b, hab, hba⟩
  refine ⟨K, hF, inferInstance, hc, G, hG, hfp, ⟨g, ℓ, hℓ, ho, hg⟩, ⟨a, b, hab, hba⟩, fun hs => ?_⟩
  obtain ⟨hi, hns⟩ := lca_inj_not_surj a b hab hba
  exact hns (hs K (lca b) ⟨b.coeff.support, fun y => ∑ u : b.coeff.support, b.coeff u * y u,
    fun x g => lca_eq_local b x g⟩ hi)

/-- Reader A: Gottschalk's conjecture is false. -/
theorem A_conjecture_false : (type_of% @OAI.KaplanskyCounterexample.finitelyPresented_counterexample) →
    (type_of% @ReaderA.BlindReadingA.Kaplansky.reading_gottschalk_conjecture_false) := by
  intro H hconj
  obtain ⟨_, _, _, _, G, hG, -, -, -, hns⟩ := A_gottschalk H
  exact hns (hconj G)

/-- Reader B: some finitely presented group with an element of odd prime order carries an injective,
non-surjective cellular automaton on a finite alphabet. -/
theorem B_gottschalk : (type_of% @OAI.KaplanskyCounterexample.finitelyPresented_counterexample) →
    (type_of% @ReaderB.reading_gottschalk) := by
  rintro ⟨K, hF, hFt, hc, G, hG, hfp, ⟨ℓ, hℓ, ho, g, hg⟩, a, b, hab, hba⟩
  have hca : ReaderB.cellularAutomaton b.coeff.support (fun y => ∑ u : b.coeff.support, b.coeff u * y u) = lca b := by
    funext x h
    rw [lca_eq_local]
    rfl
  refine ⟨G, hG, hfp, ⟨g, hg ▸ hℓ, ?_⟩, K, inferInstance, b.coeff.support,
    fun y => ∑ u : b.coeff.support, b.coeff u * y u, ?_⟩
  · rw [hg]; rintro rfl; exact (by decide : ¬ Odd 2) ho
  · rw [hca]; exact lca_inj_not_surj a b hab hba

/-- Reader C: the group of Theorem 1.1 (same K, G, a, b) is not surjunctive. -/
theorem C_gottschalk : (type_of% @OAI.KaplanskyCounterexample.finitelyPresented_counterexample) →
    (type_of% @ReaderC.reading_gottschalk) := by
  rintro ⟨K, hF, hFt, hc, G, hG, hfp, ⟨ℓ, hℓ, ho, g, hg⟩, a, b, hab, hba⟩
  refine ⟨K, hF, inferInstance, hc, G, hG, hfp, ⟨g, ℓ, hℓ, ho, hg⟩, ⟨a, b, hab, hba⟩, fun hs => ?_⟩
  have hca : ReaderC.cellularAutomaton b.coeff.support (fun y => ∑ u : b.coeff.support, b.coeff u * y u) = lca b := by
    funext x h
    rw [lca_eq_local]
    rfl
  obtain ⟨hi, hns⟩ := lca_inj_not_surj a b hab hba
  have := hs K b.coeff.support (fun y => ∑ u : b.coeff.support, b.coeff u * y u)
  rw [hca] at this
  exact hns (this hi)

end TargetO.Gottschalk

#print axioms TargetO.Gottschalk.lca_inj_not_surj
#print axioms TargetO.Gottschalk.A_gottschalk
#print axioms TargetO.Gottschalk.A_conjecture_false
#print axioms TargetO.Gottschalk.B_gottschalk
#print axioms TargetO.Gottschalk.C_gottschalk
