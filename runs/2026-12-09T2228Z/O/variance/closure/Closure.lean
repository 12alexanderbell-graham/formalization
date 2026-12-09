import Readings.variance
import OAI.Combinatorics.SharpThreshold.Model
namespace ClosureVariance
open OAI.Problem313
/-- OpenAI's `OAI.Problem313.variance_influence_bound` (lean/OAI/Combinatorics/SharpThreshold/Main.lean:24), verbatim. -/
def FrozenVariance : Prop :=
  ∀ (n : ℕ) (f : GraphConfig n → Bool) (p : ℝ), 2 ≤ n → VertexInvariant f → 0 < p → p < 1 →
    graphVariance p f ≤ ((2 : ℝ) ^ 17 / (Real.log (n : ℝ)) ^ 2) * totalInfluence p f

theorem boolReal_eq_ite (b : Bool) : boolReal b = if b then (1 : ℝ) else 0 := by
  cases b <;> rfl

/-! ## Reader A -/

theorem varA (n : ℕ) (p : ℝ) (f : ReaderVA.BoolFun n) :
    ReaderVA.variance p f = graphVariance p f := by
  unfold ReaderVA.variance ReaderVA.expect ReaderVA.weight ReaderVA.ind graphVariance graphMean
    graphWeight
  simp only [boolReal_eq_ite]
  rfl

theorem inflA (n : ℕ) (p : ℝ) (f : ReaderVA.BoolFun n) :
    ReaderVA.totalInfluence p f = totalInfluence p f := by
  unfold ReaderVA.totalInfluence ReaderVA.pivInfluence ReaderVA.expect ReaderVA.weight
    ReaderVA.setCoord totalInfluence edgeInfluence graphWeight
  simp only [mul_ite, mul_one, mul_zero]
  rfl

theorem closure_A (h : FrozenVariance) : type_of% @ReaderVA.reading_variance := by
  intro n hn f hf p hp0 hp1
  have hf' : VertexInvariant (n := n) f := fun π x => hf π.symm x
  rw [varA, inflA]
  exact h n f p hn hf' hp0 hp1

/-! ## Reader B -/

theorem varB (n : ℕ) (p : ℝ) (f : ReaderVB.Config n → Bool) :
    ReaderVB.Var p f = graphVariance p f := by
  unfold ReaderVB.Var ReaderVB.expect ReaderVB.weight ReaderVB.val graphVariance graphMean
    graphWeight
  simp only [boolReal_eq_ite]

theorem inflB (n : ℕ) (p : ℝ) (f : ReaderVB.Config n → Bool) :
    ReaderVB.totalInfl p f = totalInfluence p f := by
  unfold ReaderVB.totalInfl ReaderVB.infl ReaderVB.expect ReaderVB.weight
    ReaderVB.setEdge totalInfluence edgeInfluence graphWeight
  simp only [mul_ite, mul_one, mul_zero]

theorem closure_B (h : FrozenVariance) : type_of% @ReaderVB.reading_variance := by
  intro n hn f hf p hp0 hp1
  have hf' : VertexInvariant (n := n) f := fun π x => hf π x
  rw [varB, inflB]
  exact h n f p hn hf' hp0 hp1

/-! ## Reader C -/

theorem varC (n : ℕ) (p : ℝ) (f : ReaderVC.Config n → Bool) :
    ReaderVC.variance p f = graphVariance p f := by
  unfold ReaderVC.variance ReaderVC.expect ReaderVC.weight ReaderVC.ind graphVariance graphMean
    graphWeight
  simp only [boolReal_eq_ite]

theorem inflC (n : ℕ) (p : ℝ) (f : ReaderVC.Config n → Bool) :
    ReaderVC.totalInfluence p f = totalInfluence p f := by
  unfold ReaderVC.totalInfluence ReaderVC.pivotal ReaderVC.prob ReaderVC.expect ReaderVC.weight
    ReaderVC.setEdge totalInfluence edgeInfluence graphWeight
  simp only [mul_ite, mul_one, mul_zero]

theorem closure_C (h : FrozenVariance) : type_of% @ReaderVC.reading_variance := by
  intro n hn f hf p hp0 hp1
  have hf' : VertexInvariant (n := n) f := fun π x => hf π x
  rw [varC, inflC]
  exact h n f p hn hf' hp0 hp1

#print axioms closure_A
#print axioms closure_B
#print axioms closure_C

end ClosureVariance
