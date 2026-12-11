import Closure.Bridge3Defs

/-! # A5 paper 3, Theorem C for blind reader A: shared definitions (run 2026-12-11T1828Z)

Frozen before any writer starts; writers do not change this file.

Theorem C of paper 3 is classical. Anthropic's frozen `QL.P03.Theorem_C` gives a decoder `secret` that is `FP`
(polynomial time in Anthropic's sense) on the samples and the SIVP solution; blind reader A
(`runs/2026-12-11T0028Z/A/lat3/A/reading.lean`, `reading_thm_C`) asks for one of its own classical stack machines
(`ReaderLat3A.Machine`, `IsClassical`) that halts in polynomial time on every input and, on reader A's input string
`inputC k N q t a j z`, writes the secret as `k` naturals (`outputIsSecret`). Defined here: `InputC`, the frozen
decoder's input type, `SecretFn`, its type, and `outC`, reader A's output string of a secret. -/

namespace C3

open QL QL.Common QL.P03 ReaderLat3A

/-- The frozen decoder's input: `N, k, q, p`, the samples and the SIVP solution (as in `QL.P03.Theorem_C`). -/
abbrev InputC : Type := Σ N k q p : ℕ, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N)

/-- The type of the frozen decoder `secret`. -/
abbrev SecretFn : Type :=
  ∀ {N k q p : ℕ}, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q

/-- The polynomial-time condition the frozen statement puts on the decoder. -/
def SecretFP (secret : SecretFn) : Prop :=
  FP (ι := {x : InputC // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1}) (·.1.2.2.2.2) (fun x => secret x.1.2.2.2.2)

/-- Reader A's output string of a secret: its `k` representatives, each by reader A's `encNat`. -/
def outC {k q : ℕ} (s : Fin k → ZMod q) : List Bool := (List.ofFn fun l => encNat (s l).val).flatten

end C3
