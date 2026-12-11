import C3.Defs
import QL.Consistency.Turing.Basic

/-! # A5 paper 3, Theorem C, reader A: the three pieces the writers prove (stubs, run 2026-12-11T1828Z)

Frozen before any writer starts; local check only. Each writer copies its statement VERBATIM (same name, namespace
`C3`) into its own module `C3.<Name>` (file `<Name>.lean` in this folder) and ends it with `#print axioms`.

* X1 `machine_of_polyTimeStr` (final module `C3.Compile`): any string function computed by a polynomial-time Mathlib
  `TM2` machine (`Crypto.Complexity.TM2.PolyTimeStr`, the form of Anthropic's `QL.fp_iff_turing`) is computed by a
  classical reader-A stack machine in polynomial time on every input. Generic.
* X2 `polyTimeStr_of_fp` (final module `C3.FPStr`): an `FP` function of a bit string (index type `List Bool`, given
  the string itself) is `PolyTimeStr`: `QL.fp_iff_turing` with an encoder `s ↦ bitsOf s` and a decoder of
  `true :: bitsOf (F s) ++ junk`. Generic.
* X3 `fp_readerC` (final module `C3.Parse`): reader A's string `inputC k N q t a j z` is parsed, in Anthropic's `Poly`
  language, into the frozen decoder's input, the frozen `secret` (any `FP` one) applied, and the answer written as
  reader A's `outC`. -/

noncomputable section

namespace C3

open QL QL.Common QL.P03 ReaderLat3A

/-- X1. -/
theorem machine_of_polyTimeStr (F : List Bool → List Bool) (hF : Crypto.Complexity.TM2.PolyTimeStr F) :
    ∃ (M : Machine) (cP eP : ℕ), IsClassical M ∧
      ∀ x : List Bool, TimeBound M none x (cP * ((x.length : ℝ) + 2) ^ eP) ∧
        ∀ good : List Bool → Prop, good (F x) → successProb M none x good = 1 := by
  sorry

/-- X2. -/
theorem polyTimeStr_of_fp (F : List Bool → List Bool) (h : FP (fun s : List Bool => s) F) :
    Crypto.Complexity.TM2.PolyTimeStr F := by
  sorry

/-- X3. -/
theorem fp_readerC (secret : SecretFn) (hsec : SecretFP secret) :
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (k N q t : ℕ) (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 1 ≤ q →
        F (inputC k N q t a j z) = outC (secret (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ))) := by
  sorry

end C3
