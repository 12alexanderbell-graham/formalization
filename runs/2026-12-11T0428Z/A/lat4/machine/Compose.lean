import Machine4.Fold
import Machine4.OneTape
import Machine4.StageA

/-!
# A5 paper 4, machine closures: Anthropic's oracle Turing machine as reader A's `POTM` (run 2026-12-11T0428Z)

Composes the three proved pieces: `stageA'` (Anthropic → `ZTM`), `ztm_to_ntm` (fold), `ntm_to_potm` (one tape).
The queries are still Anthropic's own strings (reader A's oracle is asked `bitsOf` of Anthropic's samples); the
translation of queries and input to reader A's encodings is the next step (`PLAN.md`).
-/

noncomputable section

namespace Machine4

open ReaderLat4A

theorem anth_to_potm {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) :
    ∃ (M' : POTM) (a : ℕ), ∀ (xs : List Bool) (τ : ℕ),
      ¬ (M.party τ xs).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none →
      (∀ O : StatelessOracle,
        outProb M' O xs true = (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf true))).toReal ∧
        (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf false))).toReal ≤ outProb M' O xs false) ∧
      haltsWithin M' xs (a * (τ + xs.length + 1) ^ 4) (initCfg M') := by
  obtain ⟨Γ, _, Z, a₀, hA⟩ := stageA' M
  obtain ⟨Γ', _, N₁, a₁, h₁⟩ := ztm_to_ntm Z
  obtain ⟨P, a₂, h₂⟩ := ntm_to_potm N₁
  refine ⟨P, a₂ * (a₁ * a₀ + a₁ + 1) ^ 2, fun xs τ hH => ?_⟩
  obtain ⟨hO, hT⟩ := hA xs τ hH
  have eq : ∀ O out, outProb P O xs out = Z.outProb O xs out := fun O out =>
    ((h₂ xs).1 O out).trans ((h₁ xs).1 O out)
  refine ⟨fun O => ⟨(eq O true).trans (hO O).1, (eq O false) ▸ (hO O).2⟩, ?_⟩
  have h := (h₂ xs).2 _ ((h₁ xs).2 _ hT)
  refine potm_hw_mono P xs h ?_
  set t := τ + xs.length + 1 with ht
  have t1 : 1 ≤ t := by omega
  have h2 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right t1 (by norm_num)
  have : a₁ * (a₀ * t ^ 2 + 1) + 1 ≤ (a₁ * a₀ + a₁ + 1) * t ^ 2 := by
    have : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ t1
    nlinarith
  calc a₂ * (a₁ * (a₀ * t ^ 2 + 1) + 1) ^ 2 ≤ a₂ * ((a₁ * a₀ + a₁ + 1) * t ^ 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)
    _ = a₂ * (a₁ * a₀ + a₁ + 1) ^ 2 * t ^ 4 := by ring

#print axioms anth_to_potm

end Machine4
