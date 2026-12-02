import Readings.lienard
import ComparatorChallenges.QuinticLienard

/-! # Target O, family O89 (scope document 143): Theorem 1.1 of readers A and C closed against the frozen statement
`OAI.QuinticLienard.main` (run 2026-12-02T0628Z).

Readers A and C define solutions, nonconstant periodic solutions, periodic orbits (images) and limit cycles (an open
set around the orbit in which every periodic orbit is that orbit) as the frozen file does, up to the form of
"nonconstant" (A: no constant value; frozen, C: two different values) and of periodicity (`∀ s, γ (s + T) = γ s`,
which is `Function.Periodic`). So their sets of limit cycles are the frozen set (`lcA`, `lcC`). Reader C writes the
degree as `natDegree ≤ 5` (equivalent to `degree ≤ 5`) and the count as "no three distinct" and "two distinct",
both consequences of `encard ≤ 2` and `encard = 2`. Sentence 3 (exact maximum) is the conjunction of 1 and 2.

Reader B reads "isolated among periodic orbits" as a positive Hausdorff distance to every other periodic orbit. A
frozen limit cycle is isolated in B's sense (the orbit is compact, so a thickening of it lies in the frozen open set);
the converse needs planar dynamics (a periodic orbit Hausdorff-close to another lies in a thin annulus around it and
must wind around it: Jordan curve theorem, no equilibrium in the annulus), which Mathlib does not have. Reader B is
not closed here; the link is recorded as a judgment link. -/

open OAI.QuinticLienard Polynomial

namespace TargetO.Lienard

theorem nonconst_iff (γ : ℝ → ℝ × ℝ) : (¬ ∃ c : ℝ × ℝ, ∀ s, γ s = c) ↔ ∃ s t, γ s ≠ γ t := by
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    exact h ⟨γ 0, fun s => h' s 0⟩
  · rintro ⟨s, t, hst⟩ ⟨c, hc⟩
    exact hst ((hc s).trans (hc t).symm)

/-! ## Reader A -/

theorem orbitA (F : ℝ[X]) (O : Set (ℝ × ℝ)) : O ∈ ReaderA.periodicOrbits F ↔ IsPeriodicOrbit F O := by
  constructor
  · rintro ⟨γ, ⟨hsol, ⟨T, hT, hper⟩, hnc⟩, rfl⟩
    exact ⟨γ, T, hsol, hT, hper, (nonconst_iff γ).1 hnc, rfl⟩
  · rintro ⟨z, T, hsol, hT, hper, hnc, rfl⟩
    exact ⟨z, ⟨hsol, ⟨T, hT, hper⟩, (nonconst_iff z).2 hnc⟩, rfl⟩

theorem lcA (F : ℝ[X]) : ReaderA.limitCycles F = {C | IsLimitCycle F C} := by
  ext O
  simp only [ReaderA.limitCycles, ReaderA.IsLimitCycle, IsLimitCycle, Set.mem_setOf_eq, orbitA]

theorem closure_A (hF : type_of% @main) :
    (type_of% @ReaderA.reading_thm_main_at_most_two) ∧ (type_of% @ReaderA.reading_thm_main_some_have_two) ∧
      (type_of% @ReaderA.reading_thm_main_exact_max) := by
  obtain ⟨h1, h2⟩ := hF
  refine ⟨fun F hdeg => ?_, ?_, ?_⟩
  · rw [lcA]; exact h1 F hdeg
  · obtain ⟨F, hdeg, h⟩ := h2
    exact ⟨F, hdeg, by rw [lcA]; exact h⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨F, hdeg, h⟩ := h2
      exact ⟨F, hdeg, by rw [lcA]; exact h⟩
    · rintro n ⟨F, hdeg, rfl⟩
      rw [lcA]; exact h1 F hdeg

/-! ## Reader C -/

theorem lcC (F : ℝ[X]) (Γ : Set (ℝ × ℝ)) : ReaderC.IsLimitCycle F Γ ↔ IsLimitCycle F Γ := by
  have hO : ∀ Δ, ReaderC.IsPeriodicOrbit F Δ ↔ IsPeriodicOrbit F Δ := by
    intro Δ
    constructor
    · rintro ⟨γ, hsol, ⟨⟨T, hT, hper⟩, hnc⟩, rfl⟩
      exact ⟨γ, T, hsol, hT, hper, hnc, rfl⟩
    · rintro ⟨z, T, hsol, hT, hper, hnc, rfl⟩
      exact ⟨z, hsol, ⟨⟨T, hT, hper⟩, hnc⟩, rfl⟩
  simp only [ReaderC.IsLimitCycle, IsLimitCycle, hO]

theorem no_three {S : Set (Set (ℝ × ℝ))} (h : S.encard ≤ 2) :
    ¬ ∃ a b c : Set (ℝ × ℝ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
  have hsub : ({a, b, c} : Set (Set (ℝ × ℝ))) ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Set (Set (ℝ × ℝ))).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]
    rfl
  have := (Set.encard_le_encard hsub).trans h
  rw [h3] at this
  exact absurd this (by decide)

theorem closure_C (hF : type_of% @main) :
    (type_of% @ReaderC.reading_lienard_at_most_two) ∧ (type_of% @ReaderC.reading_lienard_some_two) ∧
      (type_of% @ReaderC.reading_lienard_exact_max_two) := by
  obtain ⟨h1, h2⟩ := hF
  have p1 : ∀ F : ℝ[X], F.natDegree ≤ 5 →
      ¬ ∃ Γ₁ Γ₂ Γ₃ : Set (ℝ × ℝ), Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃ ∧
        ReaderC.IsLimitCycle F Γ₁ ∧ ReaderC.IsLimitCycle F Γ₂ ∧ ReaderC.IsLimitCycle F Γ₃ := by
    intro F hdeg
    simp only [lcC]
    exact no_three (h1 F (Polynomial.natDegree_le_iff_degree_le.1 hdeg))
  have p2 : ∃ F : ℝ[X], F.natDegree ≤ 5 ∧
      ∃ Γ₁ Γ₂ : Set (ℝ × ℝ), Γ₁ ≠ Γ₂ ∧ ReaderC.IsLimitCycle F Γ₁ ∧ ReaderC.IsLimitCycle F Γ₂ := by
    obtain ⟨F, hdeg, h⟩ := h2
    obtain ⟨x, y, hxy, hS⟩ := Set.encard_eq_two.1 h
    have hx : x ∈ {C | IsLimitCycle F C} := by rw [hS]; simp
    have hy : y ∈ {C | IsLimitCycle F C} := by rw [hS]; simp
    exact ⟨F, Polynomial.natDegree_le_iff_degree_le.2 hdeg, x, y, hxy, (lcC F x).2 hx, (lcC F y).2 hy⟩
  exact ⟨p1, p2, p1, p2⟩

/-! ## Reader B: the direction that holds by topology

A frozen limit cycle is a limit cycle in reader B's sense (`lc_frozen_B`): the orbit is compact (a continuous
periodic image), so some thickening of it lies in the frozen open set, and an orbit at Hausdorff distance less
than the thickening radius lies in that thickening, hence equals the orbit. The referee (one model, text only)
asserted that this direction fails in general; it holds, by this proof. The converse (B ⇒ frozen) needs planar
dynamics and is not proved; so reader B's sentences are not closed. -/

theorem solB_iff (F : ℝ[X]) (γ : ℝ → ℝ × ℝ) : ReaderB.IsSolution F γ ↔ IsSolution F γ := by
  constructor
  · intro h t
    exact (h t).1.prodMk (h t).2
  · intro h t
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (h t)
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (h t)
    exact ⟨by convert h1 using 1 <;> rfl, by convert h2 using 1 <;> rfl⟩

theorem orbitB (F : ℝ[X]) (O : Set (ℝ × ℝ)) : O ∈ ReaderB.PeriodicOrbits F ↔ IsPeriodicOrbit F O := by
  constructor
  · rintro ⟨γ, ⟨hsol, ⟨T, hT, hper⟩, hnc⟩, rfl⟩
    exact ⟨γ, T, (solB_iff F γ).1 hsol, hT, hper, hnc, rfl⟩
  · rintro ⟨z, T, hsol, hT, hper, hnc, rfl⟩
    exact ⟨z, ⟨(solB_iff F z).2 hsol, ⟨T, hT, hper⟩, hnc⟩, rfl⟩

theorem lc_frozen_B (F : ℝ[X]) (C : Set (ℝ × ℝ)) (h : IsLimitCycle F C) : C ∈ ReaderB.LimitCycles F := by
  obtain ⟨hC, U, hU, hCU, hiso⟩ := h
  refine ⟨(orbitB F C).2 hC, ?_⟩
  obtain ⟨z, T, hsol, hT, hper, -, rfl⟩ := hC
  have hcont : Continuous z := continuous_iff_continuousAt.2 fun t => (hsol t).continuousAt
  have hcpt : IsCompact (Set.range z) := hper.compact_of_continuous hT.ne' hcont
  obtain ⟨δ, hδ, hsub⟩ := hcpt.exists_thickening_subset_open hU hCU
  refine ⟨δ, hδ, fun S' hS' hne => ?_⟩
  by_contra hlt
  push_neg at hlt
  apply hne
  apply hiso S' ((orbitB F S').1 hS')
  intro y hy
  apply hsub
  rw [Metric.mem_thickening_iff_infEDist_lt]
  calc Metric.infEDist y (Set.range z) ≤ Metric.hausdorffEDist S' (Set.range z) :=
        Metric.infEDist_le_hausdorffEDist_of_mem hy
    _ = Metric.hausdorffEDist (Set.range z) S' := Metric.hausdorffEDist_comm
    _ < ENNReal.ofReal δ := hlt

end TargetO.Lienard

#print axioms TargetO.Lienard.closure_A
#print axioms TargetO.Lienard.closure_C
#print axioms TargetO.Lienard.lc_frozen_B
