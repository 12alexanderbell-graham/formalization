import Rev4.RevAssembly
import Rev4.StrFP

/-! # A5 paper 4, reverse direction for reader A, constant `k` (Corollary 1.4 (a)) (run 2026-12-11T1228Z)

Every polynomial-time reader-A adversary (`ReaderLat4A.POTM` with `PolyTime`), through its acceptance probability
with the oracle that rejects every query, is a frozen probabilistic polynomial-time adversary
(`QL.Cryptography.PPTInParameter`, Anthropic's word machine reading a random tape) against Regev's scheme in
dimension `k n` with modulus `2^n` and `sampleCount k n` samples, as `Bridge4.advA` hands the view to it. -/

namespace Rev4

open ReaderLat4A

theorem advA_ppt_const (k : ℕ) (Adv : POTM) (hAdv : PolyTime Adv) :
    QL.Cryptography.PPTInParameter (X := View (fun _ => k)) (Y := fun _ => Bool)
      (fun _ v => Bridge4.advA (fun w => outProb Adv noOracle w true) v) :=
  advA_ppt (fun _ => k) (strFP_const k) (strCoinsFP_const k) Adv hAdv

end Rev4

#print axioms Rev4.advA_ppt_const
