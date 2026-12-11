import Machine4.Fold
import Machine4.OneTape
import Machine4.StageA

-- copy of Compose.lean body; ONLY the witness `a` and the final arithmetic changed (original calc fails)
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

end Machine4

namespace RefTest
open QL QL.Cryptography

/-- Statement check: every name fully qualified, `Kof` and `clampP` unfolded. -/
example : type_of% @Machine4.anth_to_potm =
    ∀ {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q),
    ∃ (M' : ReaderLat4A.POTM) (a : ℕ), ∀ (xs : List Bool) (τ : ℕ),
      ¬ QL.Cryptography.Process.CanReturn (fun _ (s : List Bool) => s.length ≤ 3) (M.party τ xs) none →
      (∀ O : ReaderLat4A.StatelessOracle,
        ReaderLat4A.outProb M' O xs true =
          (((M.law τ xs (fun _ s => (PMF.bernoulli (min (Real.toNNReal (O.prob s)) 1)
            (min_le_right _ _)).map fun b => QL.bitsOf b)).map (·.1)) (some [true, false, false])).toReal ∧
        (((M.law τ xs (fun _ s => (PMF.bernoulli (min (Real.toNNReal (O.prob s)) 1)
            (min_le_right _ _)).map fun b => QL.bitsOf b)).map (·.1)) (some [false])).toReal ≤
          ReaderLat4A.outProb M' O xs false) ∧
      ReaderLat4A.haltsWithin M' xs (a * (τ + xs.length + 1) ^ 4) (ReaderLat4A.initCfg M') := rfl

/-- Halts at once with verdict `true`, writing back what it reads: output = input. -/
def M0 : QL.OracleTuring 0 Unit :=
  { start := (), next := fun _ r => (.inr true, fun i => (r i, 0)), resume := () }

def xs0 : List Bool := [true, false, false]

theorem str_tape : QL.Turing.string (QL.Turing.tape xs0) = xs0 := by
  have h : ∃ n : ℕ, QL.Turing.tape xs0 (n : ℤ) = none := ⟨3, by decide⟩
  unfold QL.Turing.string
  rw [dif_pos h]
  have h3 : Nat.find h = 3 := by
    rw [Nat.find_eq_iff]
    refine ⟨by decide, fun n hn => ?_⟩
    interval_cases n <;> decide
  rw [h3]; decide

theorem onTape0 (xs r : List Bool) :
    M0.onTape 1 xs r = .ret (some (QL.Turing.string (QL.Turing.tape xs))) := by
  show QL.Cryptography.Process.ret (some (QL.Turing.string _)) = _
  congr 3
  funext z
  simp [M0, QL.Turing.tapes]

theorem halts1 (xs : List Bool) :
    ¬ (M0.party 1 xs).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none := by
  rintro ⟨r, -, hr⟩
  rw [onTape0] at hr
  cases hr

theorem law1 (K : QL.StringOracle) :
    ((M0.law 1 xs0 K).map (·.1)) (some (QL.bitsOf true)) = 1 := by
  have hb : QL.bitsOf true = xs0 := by decide
  have : M0.law 1 xs0 K = PMF.pure (some xs0, []) := by
    show (QL.Cryptography.coins 1).bind (fun r => (M0.onTape 1 xs0 r).run K.logging []) = _
    simp only [onTape0, str_tape]
    exact PMF.bind_const _ _
  rw [this, PMF.pure_map, hb, PMF.pure_apply_self]

/-- Content: the composed machine accepts `xs0` with probability exactly 1, for every oracle. -/
theorem content : ∃ (M' : ReaderLat4A.POTM) (a : ℕ),
    (∀ O, ReaderLat4A.outProb M' O xs0 true = 1) ∧
      ReaderLat4A.haltsWithin M' xs0 (a * (1 + 3 + 1) ^ 4) (ReaderLat4A.initCfg M') := by
  obtain ⟨M', a, h⟩ := Machine4.anth_to_potm M0
  obtain ⟨hO, hT⟩ := h xs0 1 (halts1 xs0)
  exact ⟨M', a, fun O => by rw [(hO O).1, law1]; simp, hT⟩

#print axioms content

end RefTest
