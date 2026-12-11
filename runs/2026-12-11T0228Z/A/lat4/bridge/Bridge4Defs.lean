import PaperDefs.P04
import Readings.Lat4A
import Readings.Lat4B

/-! # A5 paper 4 bridges: the readers' oracles and adversaries as frozen tests and adversaries (definitions only)

Run 2026-12-11T0228Z (auditor). Elements of `ZMod q` go to the readers' representatives by `ZMod.val`. -/

open QL QL.Common QL.Euclid QL.P04

namespace Bridge4

/-- A real number clamped into `[0, 1]`, as a probability. -/
noncomputable def clampP (x : ℝ) : NNReal := min (Real.toNNReal x) 1

lemma clampP_le_one (x : ℝ) : clampP x ≤ 1 := min_le_right _ _

/-- Reader A's oracle as a frozen test: the samples, as representatives, encoded as reader A encodes the query. -/
noncomputable def testA {n' m q : ℕ} (O : ReaderLat4A.StatelessOracle) : LWETest n' m q := fun x =>
  PMF.bernoulli (clampP (O.prob (ReaderLat4A.encSamples fun i => (fun j => (x.1 i j).val, (x.2 i).val))))
    (clampP_le_one _)

/-- Reader B's oracle as a frozen test. -/
noncomputable def testB {n' m q : ℕ} (O : ReaderLat4B.StatelessOracle) : LWETest n' m q := fun x =>
  PMF.bernoulli (clampP (O.acc (ReaderLat4B.encSamples m n' (fun i j => (x.1 i j).val) fun i => (x.2 i).val)))
    (clampP_le_one _)

/-- An acceptance function of reader A's adversaries as a frozen adversary. -/
noncomputable def advA {n' m q : ℕ} (acc : List Bool → ℝ) : PublicKey n' m q × Ciphertext n' q → PMF Bool :=
  fun v => PMF.bernoulli (clampP (acc (ReaderLat4A.encPkCt q (fun i j => (v.1.1 i j).val) (fun i => (v.1.2 i).val)
    ((fun j => (v.2.1 j).val), (v.2.2).val)))) (clampP_le_one _)

/-- An acceptance function of reader B's adversaries as a frozen adversary (reader B's scheme has `q = 2^n`,
dimension `k n` and `m = regevM n k`, and the adversary is also told `n` and `k`). -/
noncomputable def advB (n k : ℕ) (acc : List ReaderLat4B.Sym → ℝ) :
    PublicKey (k * n) (ReaderLat4B.regevM n k) (2 ^ n) × Ciphertext (k * n) (2 ^ n) → PMF Bool :=
  fun v => PMF.bernoulli (clampP (acc (ReaderLat4B.encRegev n k (ReaderLat4B.regevM n k) (k * n)
    (fun i j => (v.1.1 i j).val) (fun i => (v.1.2 i).val) (fun j => (v.2.1 j).val) (v.2.2).val)))
    (clampP_le_one _)

end Bridge4
