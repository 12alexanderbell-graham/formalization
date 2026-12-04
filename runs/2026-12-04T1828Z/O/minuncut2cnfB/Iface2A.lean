import Closure.MinUncutBCIface
import Closure.MinUncut2CNFIface

/-!
# O155 reader B, `reading_minuncut_2cnf_approx`: the fixed interfaces (run 2026-12-04T1828Z)

Reader B's extra reading of the Min-UnCut paper's cor:min-2cnf-deletion: "a deterministic polynomial-time
`C`-approximation for Min-2CNF-Deletion (`C > 1`) would imply `P = NP`". The release has no Lean statement of the
corollary at all. Decider on a frozen binary-3SAT word `w`:

  `w ↦ pop (kf (f ∘ conv2G ∘ convG) (enc u ++ [false, false] ++ u))`,  `u = (R.reduce K ψ).bits`,  `inT w = inputBits (K, ψ)`,

with `MinUncutBC.inT` and `MinUncutBC.convG` (built for `reading_minuncut_c_approx`, `../minuncutB/`) and two new
machines fixed here: `Conv2G` (reader B's bare graph word to the bare 2CNF word of `cnfOf G`) and `PopChk K` (on the
pair code of a word `l` and the frozen output word, `#true(l) ≤ K · threshold`).
-/

open Turing OAI

namespace MinUncutB2A

/-- **2CNF converter interface, bare words**: reader B's graph word to the word of its two-clauses-per-edge formula. -/
structure Conv2G where
  F : List Bool → List Bool
  spec : ∀ G : ReaderB.Graph, F (ReaderB.encGraph G) = ReaderB.encCNF2 (MinUncut2CNF.cnfOf G)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Count checker interface** (`K` fixed): on the pair code of any word `l` and the frozen output word, the answer
`(number of trues in l) ≤ K · G.threshold`. -/
structure PopChk (K : ℕ) where
  F : List Bool → Bool
  spec : ∀ (l : List Bool) (G : MinUncut.Output),
    F (TM2Keep.enc l ++ [false, false] ++ G.bits) = decide (l.count true ≤ K * G.threshold)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (fun u => [F u])
  fin : ∀ k, Finite (comp.tm.Γ k)

end MinUncutB2A
