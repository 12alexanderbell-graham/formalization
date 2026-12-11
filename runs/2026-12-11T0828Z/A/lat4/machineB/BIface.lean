import Machine4.BDefs
import Machine4.DefsC

/-!
# A5 paper 4, reader B's machine closures: the four new pieces (stubs, run 2026-12-11T0828Z)

Frozen before the writers start; local check only. Writers copy a statement verbatim into their own module (same
name with a prime, namespace `Machine4`) and prove it; helper definitions and lemmas are free.

The chain for reader B reuses run 2026-12-11T0428Z's `stageA'`, `ztm_query'`, `ztm_input'`, `ztm_to_ntm` (generic in
the translators `f`, `g`) and replaces the last stage and the two translators:

* `ntm_to_btm` (writer N): an `NTM` (reader A's input tape and query tape, on bit strings) run on `bEnc w` becomes a
  `BTM` run on reader B's word `w`; its queries are decoded (`decB`) onto reader B's query tape and asked there.
* `btm_to_otm` (writer O): `K` one-way work tapes onto reader B's ONE two-way work tape over `Sym`, quadratic time;
  input tape, query tape, coins and oracle calls passed through.
* `queryXdB` (writer QB): a stack machine with `f (bitsOf S) = bEnc (reader B's encoding of the samples S)`.
* `inputXdB` (writer IB): a stack machine with `g (bEnc (reader B's input)) = bitsOf (Anthropic's input)`; reader B's
  basis columns are Anthropic's columns (no transpose); reader B's header is `n, k, m, p, q`, Anthropic's `n, q, k, m, p`.
-/

noncomputable section

namespace Machine4

/-- Writer N. -/
theorem ntm_to_btm {Γ : Type} [Fintype Γ] (M : NTM Γ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : BTM Γ') (a : ℕ), ∀ w : List ReaderLat4B.Sym,
      ReaderLat4B.Sym.blank ∉ w → ∀ N : ℕ, M.haltsWithin (bEnc w) N M.initCfg →
        ∀ T : ℕ, a * (N + w.length + 1) ^ 2 ≤ T →
          M'.haltsBy w T M'.initCfg ∧
          ∀ (O : ReaderLat4B.StatelessOracle) (out : Bool),
            M'.pOut w O.acc out T M'.initCfg = M.outProb (oA O) (bEnc w) out := by
  sorry

/-- Writer O. -/
theorem btm_to_otm {Γ : Type} [Fintype Γ] (M : BTM Γ) :
    ∃ (M' : ReaderLat4B.OracleTM) (a : ℕ), ∀ (w : List ReaderLat4B.Sym) (N : ℕ), M.haltsBy w N M.initCfg →
      ∀ T : ℕ, a * (N + 1) ^ 2 ≤ T →
        ReaderLat4B.RunsWithin M' w T ∧
        ∀ (O : List ReaderLat4B.Sym → ℝ) (out : Bool), ReaderLat4B.pAcc M' w O T out = M.pOut w O out N M.initCfg := by
  sorry

/-- Writer QB. -/
theorem queryXdB : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (f : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ f a d ∧
      ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = bEnc (ReaderLat4B.encSamples m n' (fun i j => (S.1 i j).val) (fun i => (S.2 i).val)) := by
  sorry

/-- Writer IB. -/
theorem inputXdB : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ),
        g (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)) =
          QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (B : QL.RatMatrix n n), d0) := by
  sorry

end Machine4
