import Machine4.QueryXdRuns

/-!
# Writer F: `queryXd'` (run 2026-12-11T0428Z)

A deterministic stack machine (`QXd.T`: 5 stacks over `Bool`, `emb = id`) that turns Anthropic's
`bitsOf S` of `m` LWE samples into reader A's `encSamples` of their values.

* `QueryXdEnc`: `bitsOf S = scode …` (the prefix code of `(rows, b)` written out as a bit string).
* `QueryXdM`: the machine, a potential `cst q + 5|S₀| + 4|S₁| + 3|S₂| + |S₃|` that drops by one per step, hence
  halting within `5 (|s| + 1)` steps on every input; `f := fT` is the output stack at the halt.
* `QueryXdRun`: the parser as a function (`readG`) on the codes of numbers, residues, rows.
* `QueryXdRuns`: the run on `scode …` ends with `encSamples …` on the output stack.
-/

namespace Machine4

open ReaderLat4A QXd

theorem queryXd' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (f : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ f a d ∧
      ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val)) :=
  ⟨Fin 5, St, Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QXd.T, .start, id,
    Function.injective_id, 0, 4, fT, 5, 1, T_computes, fun n' m q _ S => by
      rw [bitsOf_samples]
      obtain ⟨t, S', h, h4⟩ := run_scode q (fun i j => (S.1 i j).val) (fun i => (S.2 i).val)
      rw [fT_eq _ h, h4]⟩

example : type_of% @queryXd' = type_of% @queryXd := rfl

#print axioms queryXd'

end Machine4
