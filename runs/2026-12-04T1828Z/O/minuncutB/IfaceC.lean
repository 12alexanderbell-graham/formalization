import Closure.MinUncutBIface
import ComparatorChallenges.OptimalMaxCut
import Closure.TM2Keep

/-!
# O155 reader B, `reading_minuncut_c_approx`: the fixed interfaces (run 2026-12-04T1828Z)

Reader B's extra reading of the Min-UnCut paper: "a deterministic polynomial-time `C`-approximation (`C > 1`) would
imply `P = NP`". No statement of OpenAI's release covers this sentence; it follows from OpenAI's `MinUncut.main`
(the gap reduction at `K = max 2 ⌈C⌉₊`, `ClosureMinUncut.approx_decides`), Cook–Levin in reader B's model
(`ClosureMaxCut.BridgeB_cookLevin`, proved: `UGamesBridgeCLBB.bridgeB_cookLevin`) and three machines, whose
interfaces are fixed here. On a frozen binary-3SAT word `w` (the word format `OptimalMaxCut.binary3SAT` reads) the
decider computes

  `w ↦ chk (kf (f ∘ convG) (enc u ++ [false, false] ++ u))`,  `u = (R.reduce K ψ).bits`,  `inT w = inputBits (K, ψ)`:

1. `InT K`: a **total** input translator: on every word it writes some frozen Min-UnCut input `inputBits (K, ψ)`
   (the frozen machine is only bounded on such words), with `ψ` satisfiable exactly when `w` is a YES word of
   binary 3SAT (malformed words included: those must give an unsatisfiable `ψ`);
2. the frozen machine at `K` (`MinUncutB.frozenAt`);
3. `TM2Dup.dup`, then `TM2Keep.keep` of reader B's algorithm `f` after `ConvG`, frozen `Output.bits` to reader B's
   `encGraph (toB G)` (no threshold: `f` reads a bare graph word);
4. `ChkU K`: on the pair code of a cut `S` and `G.bits`, the answer `G.uncut S ≤ K · G.threshold`.
-/

open Turing OAI

namespace MinUncutBC

/-- **Input translator interface**: total onto frozen Min-UnCut inputs at `K`, satisfiability = binary 3SAT. -/
structure InT (K : ℕ) where
  F : List Bool → List Bool
  total : ∀ w : List Bool, ∃ ψ : MinUncutGames.BinaryFormula.Formula,
    F w = MinUncut.inputBits (K, ψ) ∧ (ψ.Satisfiable ↔ OptimalMaxCut.binary3SAT w)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Graph converter interface**: frozen `Output.bits` to reader B's bare graph word. -/
structure ConvG where
  F : List Bool → List Bool
  spec : ∀ G : MinUncut.Output, F G.bits = ReaderB.encGraph (MinUncutB.toB G)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Uncut-checker interface** (`K` fixed): on the pair code of a cut `S` and the frozen output word, the answer
`G.uncut S ≤ K · G.threshold`. -/
structure ChkU (K : ℕ) where
  F : List Bool → Bool
  spec : ∀ (G : MinUncut.Output) (S : Fin G.vertices → Bool),
    F (TM2Keep.enc (List.ofFn S) ++ [false, false] ++ G.bits) = decide (G.uncut S ≤ K * G.threshold)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (fun u => [F u])
  fin : ∀ k, Finite (comp.tm.Γ k)

end MinUncutBC
