import Mathlib
import OAI.Analysis.CoulombRadii.Main
import Readings.ionization
import Closure.IonRadiiGround

/-!
# O150 reader C `radii_main`, closed outright from OpenAI's library (run 2026-12-18T1827Z)

`closure_C_radii_main` and the helpers it uses (`map_subtype_gt`, `limsup_subtype_gt`, `liminf_subtype_gt`,
`audit_largeCharge`) are copied verbatim from `runs/2026-12-03T2228Z/O/ionization/closure/ClosureRadii.lean`, with the
import changed from the comparator challenge `ComparatorChallenges.CoulombRadii` to OpenAI's library
`OAI.Analysis.CoulombRadii.Main`; its two hypotheses are the verbatim restatements `C_GroundToFrozen`,
`C_RadiusBridge` of `Closure.IonRadiiGround`, proved there (`c_groundToFrozen`, `c_radiusBridge`).
-/

namespace ClosureIonRadiiLib

open MeasureTheory Filter Topology
open scoped ENNReal
open ClosureIonRadii

lemma map_subtype_gt (m : ℕ) : map (Subtype.val : {Z : ℕ // m < Z} → ℕ) atTop = atTop :=
  map_val_Ioi_atTop m

lemma limsup_subtype_gt {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    limsup (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop = limsup f atTop := by
  show limsSup (map (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop) = limsSup (map f atTop)
  rw [← map_subtype_gt m, map_map]; rfl

lemma liminf_subtype_gt {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    liminf (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop = liminf f atTop := by
  show limsInf (map (fun Z : {Z : ℕ // m < Z} => f Z.1) atTop) = limsInf (map f atTop)
  rw [← map_subtype_gt m, map_map]; rfl

theorem audit_largeCharge (m : ℕ) : OAI.NeutralAtom.largeCharge m = atTop := by
  unfold OAI.NeutralAtom.largeCharge
  refine inf_eq_left.2 (le_principal_iff.2 ?_)
  exact mem_atTop_sets.2 ⟨m, fun N hN => Nat.lt_succ_of_le hN⟩

section ReaderCRadii
open OAI.NeutralAtom

theorem closure_C_radii_main (hG : C_GroundToFrozen) (hR : C_RadiusBridge) :
    type_of% @ReaderC.radii_main := by
  intro Ψ hΨ
  have hF := generalized_outer_radii (fun N s x => Ψ (N + 1) (x, s))
    (fun N => hG N (Ψ (N + 1)) (hΨ (N + 1) (by omega)))
  refine ⟨hF.1.congr' ?_, hF.2.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm
    unfold upperRadius ReaderC.innerLimsupR
    rw [audit_largeCharge, limsup_subtype_gt
      (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) m]
    congr 1
    rw [← limsup_nat_add (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) 1]
    exact limsup_congr (Eventually.of_forall fun N =>
      (hR N m (Ψ (N + 1)) hm (hΨ (N + 1) (by omega))).symm)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    unfold lowerRadius ReaderC.innerLiminfR
    rw [audit_largeCharge, liminf_subtype_gt
      (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) m]
    congr 1
    rw [← liminf_nat_add (fun Z => ReaderC.radiusR m (ReaderC.neutralDensity Z (Ψ Z))) 1]
    exact liminf_congr (Eventually.of_forall fun N =>
      (hR N m (Ψ (N + 1)) hm (hΨ (N + 1) (by omega))).symm)

/-- Reader C's `radii_main` (O150, radii.tex Theorem intro:main), closed outright: OpenAI's frozen
`generalized_outer_radii` and both bridges, proved. -/
theorem closure_C_radii_main_outright : type_of% @ReaderC.radii_main :=
  closure_C_radii_main c_groundToFrozen c_radiusBridge

end ReaderCRadii

end ClosureIonRadiiLib

#print axioms ClosureIonRadiiLib.closure_C_radii_main_outright
