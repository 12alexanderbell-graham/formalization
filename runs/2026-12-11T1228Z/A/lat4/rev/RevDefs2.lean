import Rev4.RevDefs

/-! # A5 paper 4, reverse direction for reader A: the adversary's view and reader A's string of it
(run 2026-12-11T1228Z)

`View k n` is what an adversary of Corollary 1.4 sees in rank `n` (`QL.P04.EncryptionFromGapSVP`, with `k` the
dimension factor: constant in (a), `largestExponent c₀` in (b)). `readerStr` is reader A's input string of the same
view, exactly as `Bridge4.advA` hands it to the acceptance function. -/

namespace Rev4

open QL QL.P04

/-- The adversary's view in rank `n`: a public key and a ciphertext of Regev's scheme in dimension `k n * n` with
`sampleCount (k n) n` samples and modulus `2^n`. -/
abbrev View (k : ℕ → ℕ) (n : ℕ) : Type :=
  PublicKey (k n * n) (sampleCount (k n) n) (2 ^ n) × Ciphertext (k n * n) (2 ^ n)

/-- Reader A's string of a view (`ReaderLat4A.encPkCt` of the representatives), as in `Bridge4.advA`. -/
def readerStr {k : ℕ → ℕ} {n : ℕ} (v : View k n) : List Bool :=
  ReaderLat4A.encPkCt (2 ^ n) (fun i j => (v.1.1 i j).val) (fun i => (v.1.2 i).val)
    ((fun j => (v.2.1 j).val), (v.2.2).val)

/-- The translation a Turing machine has to make, as an `FP` statement: from Anthropic's string of `1^n` and the view,
reader A's string of the view. -/
def StrFP (k : ℕ → ℕ) : Prop :=
  FP (fun p : (Σ n, View k n) => (unary p.1, p.2)) fun p => readerStr p.2

/-- The same, with a list of coins carried along: from `((1^n, view), r)`, the pair `(reader A's string, r)`. -/
def StrCoinsFP (k : ℕ → ℕ) : Prop :=
  FP (fun p : (Σ n, View k n) × List Bool => ((unary p.1.1, p.1.2), p.2)) fun p => (readerStr p.1.2, p.2)

end Rev4
