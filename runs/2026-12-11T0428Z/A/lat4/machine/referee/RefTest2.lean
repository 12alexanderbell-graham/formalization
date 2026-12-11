import Machine4.Compose2
import QLStatement.P04.Turing
import Closure.Bridge4Defs

open ReaderLat4A

namespace Machine4

-- (1a) instance used by TuringDecides for (x.data, B, d) = the one in inputXd's equation
example (x : QL.P04.End.Numbers) (B : QL.RatMatrix x.n x.n) (d : ℚ) :
    QL.bitsOf (x.data, B, d) =
      QL.bitsOf (((x.n, x.q, x.k, x.m, x.p, x.a) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), B, d) := rfl

-- (1b) the g-equation, instantiated as the glue needs it: reader A gets the rows Bᵀ, Anthropic gets B
example {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) : True := by
  obtain ⟨f, g, M', a, E, hf, hg, hlen, h⟩ := anth_to_potm_enc M
  have : ∀ (x : QL.P04.End.Numbers) (B : QL.RatMatrix x.n x.n) (d : ℚ),
      g (thmInput x.n x.q x.k x.m x.p x.a (fun i j => B j i) d) = QL.bitsOf (x.data, B, d) :=
    fun x B d => hg _ _ _ _ _ _ _ _
  trivial

-- (4) Kof (ocomp O f) obeys the spec of the test built from reader A's oracle
theorem obeysT (x : QL.P04.End.Numbers) (O : StatelessOracle) (f : List Bool → List Bool)
    (hf : ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val))) :
    (Kof (ocomp O f)).Obeys QL.OracleTuring.testBits
      (QL.Common.RandomFunction.spec
        (fun s => (Bridge4.testA (n' := x.k * x.n) (m := x.m) (q := x.q) O s).map some : x.Test)) := by
  have hinj : Function.Injective (QL.bitsOf : Bool → List Bool) := by
    intro a b h; cases a <;> cases b <;> simp_all [QL.bitsOf, QL.Enc.enc, QL.BinaryTree.bit,
      QL.BinaryTree.prefixCode]
  constructor
  · intro l s a ha
    simp only [Kof, PMF.support_map, Set.mem_image] at ha
    obtain ⟨b, -, rfl⟩ := ha
    refine ⟨?_, Or.inr ⟨QL.enc b, rfl⟩⟩
    cases b <;> decide
  · intro l q
    refine ⟨_, rfl, fun y _ => ?_⟩
    simp only [Kof, ocomp, hf]
    rw [PMF.map_apply, PMF.map_apply]
    unfold Bridge4.testA Bridge4.clampP Machine4.clampP
    congr 1; ext b
    by_cases hb : b = y
    · subst hb; simp
    · have h1 : ¬ QL.bitsOf y = QL.bitsOf b := fun h => hb (hinj h).symm
      simp [hb, Ne.symm hb, h1]

#print axioms obeysT

end Machine4
