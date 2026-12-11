import Fwd4.Cor14aA
import Fwd4.Cor14bA
import Fwd4.StrFPb
import Fwd4.Cor83
import Fwd4.Ptc
import Rev4.RevFinal
import QL.Consistency.Turing.Oracle
import QL.Close.Short.FP

/-! Local check (run 2026-12-11T1428Z), not in the manifest: every module of the three reader-A corollary closures can
be imported together (no clash like `ReaderLat4A.Move.ofNat`), and W4's theorems have the types `cor83_A` assumes.
The frozen theorems (`corollary_1_4a/b`, `moduli_turing`) are built only by the replay. -/

example (q : ℕ → ℕ) (h : ReaderLat4A.PolyTimeComputable (fun n => ReaderLat4A.encNat (q n))) : QL.FP QL.unary q :=
  Fwd4.fp_nat_of_ptc q h

example : ∀ b : ℕ → ℚ, ReaderLat4A.PolyTimeComputable (fun n => ReaderLat4A.encRat (b n)) → QL.FP QL.unary b :=
  Fwd4.fp_rat_of_ptc

example (k : ℕ) : Fwd4.AdvPPT k := Rev4.advA_ppt_const k
