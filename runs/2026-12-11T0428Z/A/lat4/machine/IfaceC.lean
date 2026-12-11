import Machine4.DefsC

/-! Stubs of round 2 (frozen at bf9af325; the definitions moved to `DefsC.lean` unchanged). Local check only. -/

noncomputable section

namespace Machine4

open ReaderLat4A

/-! ## The four stubs -/

/-- Writer Q. -/
theorem ztm_query {Γ : Type} [Fintype Γ] (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [Fintype Δ] [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (hemb : Function.Injective emb)
    (k₀ k₁ : K) (f : List Bool → List Bool) (a d : ℕ) (hT : T.Computes q₀ emb k₀ k₁ f a d) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : ZTM Γ') (b : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb (ocomp O f) x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → M'.haltsWithin x (b * (N + 1) ^ (d + 2)) M'.initCfg := by
  sorry

/-- Writer I. -/
theorem ztm_input {Γ : Type} [Fintype Γ] (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [Fintype Δ] [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (hemb : Function.Injective emb)
    (k₀ k₁ : K) (g : List Bool → List Bool) (a d : ℕ) (hT : T.Computes q₀ emb k₀ k₁ g a d) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : ZTM Γ') (b : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O (g x) out) ∧
      ∀ N : ℕ, M.haltsWithin (g x) N M.initCfg →
        M'.haltsWithin x (b * (N + x.length + 1) ^ (d + 1)) M'.initCfg := by
  sorry

/-- Writer I (also): the output of a stack machine is at most polynomially long. -/
theorem Spec.computes_length {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ]
    {T : Spec K Q Δ} {q₀ : Q} {emb : Bool → Δ} (hemb : Function.Injective emb) {k₀ k₁ : K}
    {f : List Bool → List Bool} {a d : ℕ} (hT : T.Computes q₀ emb k₀ k₁ f a d) :
    ∃ c : ℕ, ∀ s : List Bool, (f s).length ≤ c * (s.length + 1) ^ (d + 1) := by
  sorry

/-- Writer F. -/
theorem queryXd : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (f : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ f a d ∧
      ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val)) := by
  sorry

/-- Writer G. -/
theorem inputXd : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ),
        g (thmInput n q k m p a2 B d0) =
          QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (Matrix.of fun i j => B j i : QL.RatMatrix n n), d0) := by
  sorry

end Machine4
