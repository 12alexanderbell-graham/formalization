import Mathlib
import ComparatorChallenges.SeymourSecondNeighborhood
import Readings.seymourcor
import Closure.SeymourCycLemmas

/-! # Closures for O44 (Seymour's second neighbourhood conjecture), run 2026-12-10T0828Z

Frozen statement taken with `type_of%`, never retyped: `OAI.SeymourSecondNeighborhood.exists_goodVertex`
(at universe `u` for readers A and C, at universe 0 for reader B, whose vertex type is `Type`).
Closed (frozen ⇒ reading), for each of readers A, B, C: `reading_thm_main`, `reading_cycles_i`,
`reading_cycles_ii`, `reading_cycles_iii`. Proof of the cycles corollary as in cycles.tex: with no directed
triangle `N_2^+(v) ⊆ Z(v)`, the good vertex gives `d^+ ≤ |Z|`, and `n - 1 = d^+ + d^- + |Z|`; (ii) and (iii)
follow, girth four excluding directed triangles under each reader's own girth definition. -/

namespace TargetO.SeymourCor

open SeymourCycLemmas

universe u

/-! ## Reader A -/

theorem closure_A_reading_thm_main :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderA.reading_thm_main.{u}) := by
  intro H V _ _ G
  exact good_of_frozen H G.adj G.loopless G.no_opposite (ReaderA.out1 G) (ReaderA.out2 G)
    (fun v w => by simp [ReaderA.out1]) (fun v w => by
      classical
      unfold ReaderA.out2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ReaderA.out1]
      tauto)

theorem closure_A_reading_cycles_i :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderA.reading_cycles_i.{u}) := by
  intro H V _ _ G hno
  have hno' : ∀ a b c, G.adj a b → G.adj b c → ¬ G.adj c a := fun a b c hab hbc hca =>
    have hd := tri_distinct G.adj G.loopless G.no_opposite hab hbc hca
    hno ⟨a, b, c, hd.1, hd.2.1, hd.2.2, hab, hbc, hca⟩
  obtain ⟨v, h1, h2⟩ := cycles_core H G.adj G.loopless G.no_opposite hno'
    (ReaderA.out1 G) (ReaderA.in1 G) (ReaderA.Z G)
    (fun v w => by simp [ReaderA.out1]) (fun v w => by simp [ReaderA.in1])
    (fun v w => by simp [ReaderA.Z, ReaderA.out1, ReaderA.in1])
  exact ⟨v, h1, h2⟩

theorem closure_A_reading_cycles_ii :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderA.reading_cycles_ii.{u}) := by
  intro H V _ _ G hdeg
  by_contra hno
  obtain ⟨v, -, h2⟩ := closure_A_reading_cycles_i H V G hno
  exact cycles_ii_arith Fintype.card_pos (nat_le_of_real_div hdeg.1) (nat_le_of_real_div hdeg.2)
    (Finset.inf'_le (ReaderA.dPlus G) (Finset.mem_univ v))
    (Finset.inf'_le (ReaderA.dMinus G) (Finset.mem_univ v)) h2

theorem closure_A_reading_cycles_iii :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderA.reading_cycles_iii.{u}) := by
  intro H V _ _ G r _hr hreg hg
  have hno : ¬ ReaderA.HasDirected3Cycle G := by
    rintro ⟨a, b, c, hab', hbc', hac', hab, hbc, hca⟩
    have h3 : ReaderA.IsDirectedCycleOfLength G 3 := by
      refine ⟨by norm_num, ![a, b, c], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · intro i
        fin_cases i <;> simpa
    have := Nat.sInf_le (s := {k : ℕ | ReaderA.IsDirectedCycleOfLength G k}) h3
    unfold ReaderA.directedGirth at hg
    omega
  obtain ⟨v, -, h2⟩ := closure_A_reading_cycles_i H V G hno
  obtain ⟨h3, h4⟩ := hreg v
  rw [h3, h4] at h2
  have := Fintype.card_pos (α := V)
  omega

/-! ## Reader B -/

theorem closure_B_reading_thm_main :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{0}) →
      (type_of% @ReaderB.reading_thm_main) := by
  intro H V _ D _
  exact good_of_frozen H D.adj D.loopless D.no_opposite (ReaderB.N1p D) (ReaderB.N2p D)
    (fun v w => by simp [ReaderB.N1p]) (fun v w => by
      classical
      unfold ReaderB.N2p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
        ReaderB.N1p]
      tauto)

theorem closure_B_reading_cycles_i :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{0}) →
      (type_of% @ReaderB.reading_cycles_i) := by
  intro H V _ D _ hno
  have hno' : ∀ a b c, D.adj a b → D.adj b c → ¬ D.adj c a := fun a b c hab hbc hca =>
    hno ⟨a, b, c, hab, hbc, hca⟩
  obtain ⟨v, h1, h2⟩ := cycles_core H D.adj D.loopless D.no_opposite hno'
    (ReaderB.N1p D) (ReaderB.N1m D) (ReaderB.Z D)
    (fun v w => by simp [ReaderB.N1p]) (fun v w => by simp [ReaderB.N1m])
    (fun v w => by simp [ReaderB.Z, ReaderB.N1p, ReaderB.N1m])
  exact ⟨v, h1, h2⟩

theorem closure_B_reading_cycles_ii :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{0}) →
      (type_of% @ReaderB.reading_cycles_ii) := by
  intro H V _ D _ hp hm
  by_contra hno
  obtain ⟨v, -, h2⟩ := closure_B_reading_cycles_i H D hno
  exact cycles_ii_arith Fintype.card_pos (nat_le_of_real_div hp) (nat_le_of_real_div hm)
    (Finset.inf'_le (ReaderB.dp D) (Finset.mem_univ v))
    (Finset.inf'_le (ReaderB.dm D) (Finset.mem_univ v)) h2

theorem closure_B_reading_cycles_iii :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{0}) →
      (type_of% @ReaderB.reading_cycles_iii) := by
  intro H V _ D _ r _hr hreg hg
  have hno : ¬ ReaderB.HasDirected3Cycle D := by
    rintro ⟨a, b, c, hab, hbc, hca⟩
    have hd := tri_distinct D.adj D.loopless D.no_opposite hab hbc hca
    obtain ⟨hab', hbc', hac'⟩ := hd
    apply hg.2 3 (by norm_num) (by norm_num)
    refine ⟨by norm_num, fun i => if i = 0 then a else if i = 1 then b else c, ?_, ?_⟩
    · intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> simp_all [eq_comm]
    · intro i hi
      interval_cases i <;> simpa
  obtain ⟨v, -, h2⟩ := closure_B_reading_cycles_i H D hno
  obtain ⟨h3, h4⟩ := hreg v
  rw [h3, h4] at h2
  have := Fintype.card_pos (α := V)
  omega

/-! ## Reader C -/

theorem closure_C_reading_thm_main :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderC.reading_thm_main.{u}) := by
  intro H V _ _ D
  exact good_of_frozen H D.adj D.loopless D.no_opposite (ReaderC.outN1 D) (ReaderC.outN2 D)
    (fun v w => by simp [ReaderC.outN1]) (fun v w => by simp [ReaderC.outN2])

theorem closure_C_reading_cycles_i :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderC.reading_cycles_i.{u}) := by
  intro H V _ _ D hno
  have hno' : ∀ a b c, D.adj a b → D.adj b c → ¬ D.adj c a := fun a b c hab hbc hca =>
    have hd := tri_distinct D.adj D.loopless D.no_opposite hab hbc hca
    hno ⟨a, b, c, hd.1, hd.2.1, hd.2.2, hab, hbc, hca⟩
  obtain ⟨v, h1, h2⟩ := cycles_core H D.adj D.loopless D.no_opposite hno'
    (ReaderC.outN1 D) (ReaderC.inN1 D) (ReaderC.Z D)
    (fun v w => by simp [ReaderC.outN1]) (fun v w => by simp [ReaderC.inN1])
    (fun v w => by simp [ReaderC.Z])
  exact ⟨v, h1, h2⟩

theorem closure_C_reading_cycles_ii :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderC.reading_cycles_ii.{u}) := by
  intro H V _ _ D hout hin
  by_contra hno
  obtain ⟨v, -, h2⟩ := closure_C_reading_cycles_i H D hno
  exact cycles_ii_arith Fintype.card_pos (nat_le_of_real_div hout) (nat_le_of_real_div hin)
    (Nat.sInf_le ⟨v, rfl⟩) (Nat.sInf_le ⟨v, rfl⟩) h2

theorem closure_C_reading_cycles_iii :
    (type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{u}) →
      (type_of% @ReaderC.reading_cycles_iii.{u}) := by
  intro H V _ _ D r _hr hdeg hgirth
  have hno : ¬ ReaderC.HasDirected3Cycle D := by
    rintro ⟨a, b, c, hab', hbc', hac', hab, hbc, hca⟩
    have h3 : ReaderC.HasDirectedCycleLen D 3 := by
      refine ⟨by norm_num, ![a, b, c], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · intro i
        fin_cases i <;> simpa [finRotate_apply]
    have := hgirth.2 h3
    omega
  obtain ⟨v, -, h2⟩ := closure_C_reading_cycles_i H D hno
  obtain ⟨h3, h4⟩ := hdeg v
  rw [h3, h4] at h2
  have := Fintype.card_pos (α := V)
  omega

end TargetO.SeymourCor

#print axioms TargetO.SeymourCor.closure_A_reading_thm_main
#print axioms TargetO.SeymourCor.closure_A_reading_cycles_i
#print axioms TargetO.SeymourCor.closure_A_reading_cycles_ii
#print axioms TargetO.SeymourCor.closure_A_reading_cycles_iii
#print axioms TargetO.SeymourCor.closure_B_reading_thm_main
#print axioms TargetO.SeymourCor.closure_B_reading_cycles_i
#print axioms TargetO.SeymourCor.closure_B_reading_cycles_ii
#print axioms TargetO.SeymourCor.closure_B_reading_cycles_iii
#print axioms TargetO.SeymourCor.closure_C_reading_thm_main
#print axioms TargetO.SeymourCor.closure_C_reading_cycles_i
#print axioms TargetO.SeymourCor.closure_C_reading_cycles_ii
#print axioms TargetO.SeymourCor.closure_C_reading_cycles_iii
