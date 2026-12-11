import Machine4.Model

/-!
# A5 paper 4, machine closures: the two general compilers into reader A's machine (stubs, run 2026-12-11T0428Z)

Frozen before the writers start. Writers copy each statement verbatim into their own module (same name, namespace
`Machine4`) and prove it; helper definitions and lemmas are free.

* `ztm_to_ntm` (writer B1): two-way work tapes onto one-way work tapes (fold each tape at cell 0), with at most a
  constant factor in time.
* `ntm_to_potm` (writer B2): `K` one-way work tapes over any finite alphabet onto reader A's ONE work tape over
  `Option Bool`, with at most a quadratic time bound; the input tape, the query tape, the coins and the oracle calls
  are passed through unchanged.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

/-- Writer B1. -/
theorem ztm_to_ntm {Γ : Type} [Fintype Γ] (M : ZTM Γ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : NTM Γ') (a : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → M'.haltsWithin x (a * (N + 1)) M'.initCfg := by
  sorry

/-- Writer B2. -/
theorem ntm_to_potm {Γ : Type} [Fintype Γ] (M : NTM Γ) :
    ∃ (M' : POTM) (a : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), outProb M' O x out = M.outProb O x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → haltsWithin M' x (a * (N + 1) ^ 2) (initCfg M') := by
  sorry

/-- Monotonicity of `haltsWithin` in the step budget (reader A's machine). -/
theorem potm_haltsWithin_mono (M : POTM) (x : List Bool) :
    ∀ {N N' : ℕ} {c : Cfg M}, haltsWithin M x N c → N ≤ N' → haltsWithin M x N' c := by
  intro N
  induction N with
  | zero =>
    intro N' c h _
    cases N' with
    | zero => exact h
    | succ N' =>
      simp only [haltsWithin] at h ⊢
      rcases h with h | h <;> simp [h]
  | succ N ih =>
    intro N' c h hle
    obtain ⟨N', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
    simp only [haltsWithin] at h ⊢
    cases hk : M.kind c.q <;> simp only [hk] at h ⊢
    · exact ih h (by omega)
    · exact fun b => ih (h b) (by omega)
    · exact fun b => ih (h b) (by omega)

/-- The two composed (proved here from the two stubs, so the composition is checked now). -/
theorem ztm_to_potm {Γ : Type} [Fintype Γ] (M : ZTM Γ) :
    ∃ (M' : POTM) (a : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), outProb M' O x out = M.outProb O x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → haltsWithin M' x (a * (N + 1) ^ 2) (initCfg M') := by
  obtain ⟨Γ', _, M₁, a₁, h₁⟩ := ztm_to_ntm M
  obtain ⟨M₂, a₂, h₂⟩ := ntm_to_potm M₁
  refine ⟨M₂, a₂ * (a₁ + 1) ^ 2, fun x => ⟨fun O out => ((h₂ x).1 O out).trans ((h₁ x).1 O out), fun N hN => ?_⟩⟩
  have h := (h₂ x).2 _ ((h₁ x).2 N hN)
  have hle : a₂ * (a₁ * (N + 1) + 1) ^ 2 ≤ a₂ * (a₁ + 1) ^ 2 * (N + 1) ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) 2)
  exact potm_haltsWithin_mono M₂ x h hle

end Machine4
