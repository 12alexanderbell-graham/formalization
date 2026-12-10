import Readings.percolation
import OAI.Probability.CriticalPercolation.GraphGeometry.HitEvent

/-!
# Percolation (O145): the joint gluing inequality from OpenAI's library, run 2026-12-10T0428Z

Closes the three readings of Theorem `thm:joint-gluing` (quasitransitive.tex):
`ReaderA.reading_qt_joint_gluing`, `ReaderB.readingJointGluing`, `ReaderC.reading_joint_gluing`.

Library input: `OAI.CriticalPercolation.BondGraph.countable_joint_gluing` (openai/math pin 3344da5,
`OAI/Probability/CriticalPercolation/GraphGeometry/HitEvent.lean:243`):
for countable `V`, `E`, edge probabilities `q`, and any real `a` below every `P(v ↔ T)`, `v ∈ A`,
`P(o ↔ A) · a ≤ P(o ↔ A, o ↔ T)` (real-valued probabilities, law `BernoulliProduct.law q` on `Set E`).
This module imports that library module (never `ComparatorChallenges.CriticalPercolation`, which
restates `OAI.CriticalPercolation.BondGraph`).

## Bridges proved here
* `bitMeasure_eq`: the library's `bitMeasure p` is `bernoulliMeasure True False p` (definitional).
* `lawq_apply`: `BernoulliProduct.law q` is the readers' product `infinitePi (Ber(true,false,q e))`
  read through `ω ↦ {e | ω e = true}` (every set, outer measure; generalises the constant-`p`
  `law_apply` of `ClosureQT.lean` to edge-dependent `q`, via `infinitePi_map_pi`).
* `hitEvent_preimage`: the library `hitEvent o A` (cluster of `o` in `openGraph` = `fromEdgeSet`,
  loops discarded) pulls back to the readers' `∃ y ∈ A, ReflTransGen (open incidence) o y`
  (`F_reach_iff`, copied from `ClosureQT.lean`).
* `B_mreach_iff`: reader B's inductive `MReach` is that `ReflTransGen`.
* ENNReal ↔ real: the infimum over the nonempty `A` is `≤ 1 < ⊤`; take `a` = its `toReal`.
-/

namespace PercClosure

open MeasureTheory ProbabilityTheory
open OAI.CriticalPercolation

/-! ## Generic `ReflTransGen` tools (copied from `ClosureQT.lean`) -/

theorem rtg_monoG {V : Type*} {R R' : V → V → Prop} (h : ∀ a b, R a b → R' a b) {x y : V}
    (hx : Relation.ReflTransGen R x y) : Relation.ReflTransGen R' x y := by
  induction hx with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

theorem rtg_ne_iffG {V : Type*} (R : V → V → Prop) (x y : V) :
    Relation.ReflTransGen (fun a b => R a b ∧ a ≠ b) x y ↔ Relation.ReflTransGen R x y := by
  constructor
  · exact rtg_monoG (fun a b h => h.1)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.tail ⟨hbc, hb⟩

theorem rtg_congrG {V : Type*} {R R' : V → V → Prop} (h : ∀ a b, R a b ↔ R' a b) (x y : V) :
    Relation.ReflTransGen R x y ↔ Relation.ReflTransGen R' x y :=
  ⟨rtg_monoG (fun a b => (h a b).1), rtg_monoG (fun a b => (h a b).2)⟩

theorem F_reach_iffG {V E : Type*} (G : BondGraph V E) (ω : E → Bool) (v w : V) :
    (G.openGraph {e | ω e = true}).Reachable v w ↔
      Relation.ReflTransGen (fun a b => ∃ e, G.ends e = s(a, b) ∧ ω e = true) v w := by
  rw [SimpleGraph.reachable_iff_reflTransGen,
    ← rtg_ne_iffG (fun a b => ∃ e, G.ends e = s(a, b) ∧ ω e = true)]
  apply rtg_congrG
  intro a b
  rw [BondGraph.openGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, hne⟩; exact ⟨⟨e, h, he⟩, hne⟩
  · rintro ⟨⟨e, h, he⟩, hne⟩; exact ⟨⟨e, he, h⟩, hne⟩

/-! ## The readers' product law and connection events -/

/-- The readers' common product law: independent edges, edge `e` open (`true`) w.p. `q e`. -/
noncomputable def bμ {E : Type*} (q : E → unitInterval) : Measure (E → Bool) :=
  Measure.infinitePi fun e => bernoulliMeasure true false (q e)

instance {E : Type*} (q : E → unitInterval) : IsProbabilityMeasure (bμ q) := by
  unfold bμ; infer_instance

/-- The readers' connection event `x ↔ S` for a multigraph with endpoint map `ends`. -/
def connEv {V E : Type*} (ends : E → Sym2 V) (x : V) (S : Set V) : Set (E → Bool) :=
  {ω | ∃ y ∈ S, Relation.ReflTransGen (fun a b => ∃ e, ends e = s(a, b) ∧ ω e = true) x y}

/-- `Bool ≃ᵐ Prop`, `b ↦ (b = true)`. -/
noncomputable def boolPropG : Bool ≃ᵐ Prop where
  toFun b := b = true
  invFun q := @decide q (Classical.propDecidable q)
  left_inv b := by cases b <;> simp
  right_inv q := propext (@decide_eq_true_iff q (Classical.propDecidable q))
  measurable_toFun := by
    exact measurable_of_countable _
  measurable_invFun := by
    exact measurable_of_countable _

theorem bitMeasure_eq (p : unitInterval) :
    BernoulliProduct.bitMeasure p = bernoulliMeasure True False p := rfl

/-- The library law with edge-dependent probabilities is the readers' product law read through
`ω ↦ {e | ω e = true}` (every set). -/
theorem lawq_apply {E : Type*} (q : E → unitInterval) (S : Set (Set E)) :
    BernoulliProduct.law q S = bμ q {ω | {e | ω e = true} ∈ S} := by
  have hmap : Measure.infinitePi (fun e => BernoulliProduct.bitMeasure (q e)) =
      (bμ q).map (MeasurableEquiv.piCongrRight (fun _ : E => boolPropG)) := by
    rw [bμ, show ⇑(MeasurableEquiv.piCongrRight (fun _ : E => boolPropG)) =
      fun (x : E → Bool) i => boolPropG (x i) from rfl,
      Measure.infinitePi_map_pi (μ := fun e : E => bernoulliMeasure true false (q e))
        (hf := fun _ => boolPropG.measurable)]
    congr 1
    funext e
    rw [map_bernoulliMeasure' _ _ boolPropG.measurable, bitMeasure_eq]
    have h1 : boolPropG true = True := propext ⟨fun _ => trivial, fun _ => rfl⟩
    have h2 : boolPropG false = False := propext ⟨fun h => Bool.false_ne_true h, False.elim⟩
    rw [h1, h2]
  rw [BernoulliProduct.law, MeasurableEquiv.map_apply, hmap, MeasurableEquiv.map_apply]
  rfl

theorem hitEvent_preimage {V E : Type*} (ends : E → Sym2 V) (x : V) (S : Set V) :
    {ω : E → Bool | {e | ω e = true} ∈ (⟨ends⟩ : BondGraph V E).hitEvent x S} = connEv ends x S := by
  ext ω
  simp only [Set.mem_ofPred_eq, BondGraph.hitEvent, BondGraph.cluster, connEv, Set.Nonempty,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hy, hyS⟩
    exact ⟨y, hyS, (F_reach_iffG ⟨ends⟩ ω x y).1 hy⟩
  · rintro ⟨y, hyS, hy⟩
    exact ⟨y, (F_reach_iffG ⟨ends⟩ ω x y).2 hy, hyS⟩

theorem bμ_connEv {V E : Type*} (ends : E → Sym2 V) (q : E → unitInterval) (x : V) (S : Set V) :
    bμ q (connEv ends x S) = BernoulliProduct.law q ((⟨ends⟩ : BondGraph V E).hitEvent x S) := by
  rw [lawq_apply, hitEvent_preimage]

theorem bμ_connEv_inter {V E : Type*} (ends : E → Sym2 V) (q : E → unitInterval) (x : V)
    (S S' : Set V) :
    bμ q (connEv ends x S ∩ connEv ends x S') =
      BernoulliProduct.law q ((⟨ends⟩ : BondGraph V E).hitEvent x S ∩
        (⟨ends⟩ : BondGraph V E).hitEvent x S') := by
  rw [lawq_apply, ← hitEvent_preimage, ← hitEvent_preimage]
  rfl

/-- Joint gluing in the readers' coordinates, from the library's `countable_joint_gluing`. -/
theorem gluing_core {V E : Type*} [Countable V] [Countable E] (ends : E → Sym2 V)
    (q : E → unitInterval) (o : V) (A T : Set V) (hA : A.Nonempty) :
    bμ q (connEv ends o A) * ⨅ a ∈ A, bμ q (connEv ends a T) ≤
      bμ q (connEv ends o A ∩ connEv ends o T) := by
  set G : BondGraph V E := ⟨ends⟩
  set ν := BernoulliProduct.law q
  set m := ⨅ a ∈ A, bμ q (connEv ends a T) with hm_def
  obtain ⟨a0, ha0⟩ := hA
  have hm_top : m ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (bμ q) (connEv ends a0 T)) (iInf₂_le a0 ha0)
  have ha : ∀ v ∈ A, m.toReal ≤ ν.real (G.hitEvent v T) := by
    intro v hv
    rw [measureReal_def, ← bμ_connEv]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (iInf₂_le v hv)
  have hlib := G.countable_joint_gluing q o A T m.toReal ha
  rw [measureReal_def, measureReal_def, ← bμ_connEv, ← bμ_connEv_inter] at hlib
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) hm_top)
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact hlib

/-! ## Reader B's inductive reachability -/

theorem B_mreach_iffG {V E : Type} (M : ReaderB.MultiGraph V E) (ω : E → Bool) (x y : V) :
    ReaderB.MReach M ω x y ↔
      Relation.ReflTransGen (fun a b => ∃ e, M.ends e = s(a, b) ∧ ω e = true) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | step e he hends _ ih => exact ih.tail ⟨e, hends, he⟩
  · intro h
    induction h with
    | refl => exact ReaderB.MReach.refl
    | tail _ hbc ih =>
      obtain ⟨e, hends, he⟩ := hbc
      exact ReaderB.MReach.step e he hends ih

theorem B_connTo_eq {V E : Type} (M : ReaderB.MultiGraph V E) (x : V) (S : Set V) :
    ReaderB.ConnTo M x S = connEv M.ends x S := by
  ext ω
  simp only [ReaderB.ConnTo, connEv, Set.mem_ofPred_eq, B_mreach_iffG]

/-! ## Closures -/

theorem closure_A_qt_joint_gluing_lib : type_of% @ReaderA.reading_qt_joint_gluing := by
  intro V E _ _ G p o A T hA
  exact gluing_core G.ends p o A T hA

theorem closure_B_joint_gluing_lib : type_of% @ReaderB.readingJointGluing := by
  intro V E _ _ M pe o A T hA
  simp only [B_connTo_eq]
  exact gluing_core M.ends pe o A T hA

theorem closure_C_joint_gluing_lib : type_of% @ReaderC.reading_joint_gluing := by
  intro V E _ _ G p o A T hA
  exact gluing_core G.ends p o A T hA

end PercClosure

#print axioms PercClosure.closure_A_qt_joint_gluing_lib
#print axioms PercClosure.closure_B_joint_gluing_lib
#print axioms PercClosure.closure_C_joint_gluing_lib
