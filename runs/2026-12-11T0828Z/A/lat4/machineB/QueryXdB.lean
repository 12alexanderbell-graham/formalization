import Machine4.QueryXdBRuns

/-!
# Writer QB: `queryXdB'` (run 2026-12-11T0828Z)

A deterministic stack machine (`QXdB.T`: 6 stacks over `Bool`, `emb = id`) that turns Anthropic's `bitsOf S` of `m`
LWE samples into `bEnc` of reader B's `encSamples` of their values. Adapted from run 2026-12-11T0428Z's writer F
(`QueryXd*.lean`), whose machine wrote reader A's encoding.

* `QueryXdBEnc`: `bitsOf S = scode …` (copied); `flushOut true (bits v).reverse = bEnc (encNatS v)`.
* `QueryXdBM`: the machine; a potential `cst q + 12|S₀| + 11|S₁| + 10|S₂| + |S₃| + 4|S₅|` that drops by at least one
  per step, hence halting within `14 (|s| + 1)` steps on every input; `f := fT` is the output stack at the halt.
* `QueryXdBRun`: the parser as a function (`readG`), runs on segments, the flush loop, emit-mode segments (`ESeg`).
* `QueryXdBRuns`: the run on `scode …` ends with `bEnc (encSamples …)` on the output stack.
-/

namespace Machine4

open QXdB

theorem queryXdB' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (f : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ f a d ∧
      ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = bEnc (ReaderLat4B.encSamples m n' (fun i j => (S.1 i j).val) (fun i => (S.2 i).val)) :=
  ⟨Fin 6, St, Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QXdB.T, .start, id,
    Function.injective_id, 0, 4, fT, 14, 1, T_computes, fun n' m q _ S => by
      rw [bitsOf_samples]
      obtain ⟨t, S', h, h4⟩ := run_scode q (fun i j => (S.1 i j).val) (fun i => (S.2 i).val)
      rw [fT_eq _ h, h4]⟩

#print axioms queryXdB'

end Machine4
