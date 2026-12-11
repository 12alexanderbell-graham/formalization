import Machine4.Compose
import Machine4.Query
import Machine4.Input
import Machine4.QueryXd
import Machine4.InputXd

/-!
# A5 paper 4, machine closures: Anthropic's oracle Turing machine as reader A's `POTM`, with reader A's encodings
(run 2026-12-11T0428Z)

Composes `stageA'`, `ztm_query'` (with `queryXd'`), `ztm_input'` (with `inputXd'`, `Spec.computes_length'`),
`ztm_to_ntm`, `ntm_to_potm`. Reader A's machine `M'` reads reader A's input `x` and asks reader A's oracle `O` on
reader A's encoding of the samples; it accepts with the probability that Anthropic's machine, run on `g x` with the
oracle `Kof (ocomp O f)`, outputs the string of `true`. On reader A's inputs `g` gives Anthropic's input (with the
basis transposed: Anthropic's columns are reader A's rows), and on Anthropic's queries `f` gives reader A's query.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

private theorem le_tpow {t e : ℕ} (ht : 1 ≤ t) (he : 1 ≤ e) : t ≤ t ^ e := by
  calc t = t ^ 1 := (pow_one t).symm
    _ ≤ t ^ e := Nat.pow_le_pow_right ht he

private theorem add_one_b {X A t e : ℕ} (ht : 1 ≤ t) (h : X ≤ A * t ^ e) : X + 1 ≤ (A + 1) * t ^ e := by
  have : 1 ≤ t ^ e := Nat.one_le_pow _ _ ht
  nlinarith

private theorem add_b {X Y A t e : ℕ} (h : X ≤ A * t ^ e) (hY : Y ≤ t ^ e) : X + Y ≤ (A + 1) * t ^ e := by
  nlinarith

private theorem pow_b {X A t e : ℕ} (h : X ≤ A * t ^ e) (j : ℕ) : X ^ j ≤ A ^ j * t ^ (e * j) := by
  calc X ^ j ≤ (A * t ^ e) ^ j := Nat.pow_le_pow_left h j
    _ = A ^ j * t ^ (e * j) := by rw [mul_pow, ← pow_mul]

theorem anth_to_potm_enc {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) :
    ∃ (f g : List Bool → List Bool) (M' : POTM) (a E : ℕ),
      (∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val))) ∧
      (∀ (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ),
        g (thmInput n q k m p a2 B d0) =
          QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ),
            (Matrix.of fun i j => B j i : QL.RatMatrix n n), d0)) ∧
      (∃ cg eg : ℕ, ∀ s : List Bool, (g s).length ≤ cg * (s.length + 1) ^ eg) ∧
      ∀ (x : List Bool) (τ : ℕ),
        ¬ (M.party τ (g x)).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none →
        (∀ O : StatelessOracle,
          outProb M' O x true =
            (((M.law τ (g x) (Kof (ocomp O f))).map (·.1)) (some (QL.bitsOf true))).toReal ∧
          (((M.law τ (g x) (Kof (ocomp O f))).map (·.1)) (some (QL.bitsOf false))).toReal ≤
            outProb M' O x false) ∧
        haltsWithin M' x (a * (τ + x.length + 1) ^ E) (initCfg M') := by
  obtain ⟨KF, QF, ΔF, _, _, _, _, _, TF, qF, embF, hembF, kF0, kF1, f, af, df, hF, hf⟩ := queryXd'
  obtain ⟨KG, QG, ΔG, _, _, _, _, _, TG, qG, embG, hembG, kG0, kG1, g, ag, dg, hG, hg⟩ := inputXd'
  obtain ⟨cg, hcg⟩ := Spec.computes_length' hembG hG
  obtain ⟨Γ, _, Z, a₀, hA⟩ := stageA' M
  obtain ⟨Γ1, _, Z1, b1, h1⟩ := ztm_query' Z TF qF embF hembF kF0 kF1 f af df hF
  obtain ⟨Γ2, _, Z2, b2, h2⟩ := ztm_input' Z1 TG qG embG hembG kG0 kG1 g ag dg hG
  obtain ⟨Γ3, _, Z3, a1, h3⟩ := ztm_to_ntm Z2
  obtain ⟨P, a2, h4⟩ := ntm_to_potm Z3
  -- the constants
  set e := dg + 1
  set A0 := a₀ * (cg + 1) ^ 2
  set e0 := e * 2
  set A1 := b1 * (A0 + 1) ^ (df + 2)
  set e1 := e0 * (df + 2)
  set A2 := b2 * (A1 + 1) ^ (dg + 1)
  set e2 := e1 * (dg + 1)
  refine ⟨f, g, P, a2 * (a1 * (A2 + 1) + 1) ^ 2, e2 * 2, hf, hg, ⟨cg, dg + 1, hcg⟩, fun x τ hH => ?_⟩
  obtain ⟨hO, hT0⟩ := hA (g x) τ hH
  have eq : ∀ O out, outProb P O x out = Z.outProb (ocomp O f) (g x) out := fun O out =>
    ((h4 x).1 O out).trans (((h3 x).1 O out).trans (((h2 x).1 O out).trans ((h1 (g x)).1 O out)))
  refine ⟨fun O => ⟨(eq O true).trans (hO (ocomp O f)).1, (eq O false) ▸ (hO (ocomp O f)).2⟩, ?_⟩
  set N0 := a₀ * (τ + (g x).length + 1) ^ 2
  set N1 := b1 * (N0 + 1) ^ (df + 2)
  set N2 := b2 * (N1 + x.length + 1) ^ (dg + 1)
  have hT := (h4 x).2 _ ((h3 x).2 _ ((h2 x).2 _ ((h1 (g x)).2 _ hT0)))
  refine potm_hw_mono P x hT ?_
  set t := τ + x.length + 1 with ht
  have t1 : 1 ≤ t := by omega
  have e1pos : 1 ≤ e := by omega
  -- τ + |g x| + 1 ≤ (cg + 1) t^e
  have s0 : τ + (g x).length + 1 ≤ (cg + 1) * t ^ e := by
    have hgx : (g x).length ≤ cg * t ^ e :=
      (hcg x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have : τ + 1 ≤ t ^ e := (show τ + 1 ≤ t by omega).trans (le_tpow t1 e1pos)
    nlinarith
  have s1 : N0 ≤ A0 * t ^ e0 := by
    calc N0 ≤ a₀ * ((cg + 1) ^ 2 * t ^ (e * 2)) := Nat.mul_le_mul_left _ (pow_b s0 2)
      _ = A0 * t ^ e0 := by ring
  have s2 : N1 ≤ A1 * t ^ e1 := by
    calc N1 ≤ b1 * ((A0 + 1) ^ (df + 2) * t ^ (e0 * (df + 2))) :=
          Nat.mul_le_mul_left _ (pow_b (add_one_b t1 s1) _)
      _ = A1 * t ^ e1 := by ring
  have e1ge : 1 ≤ e1 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have s3 : N2 ≤ A2 * t ^ e2 := by
    have hx : x.length + 1 ≤ t ^ e1 := (show x.length + 1 ≤ t by omega).trans (le_tpow t1 e1ge)
    have : N1 + x.length + 1 ≤ (A1 + 1) * t ^ e1 := by
      rw [add_assoc]; exact add_b s2 hx
    calc N2 ≤ b2 * ((A1 + 1) ^ (dg + 1) * t ^ (e1 * (dg + 1))) :=
          Nat.mul_le_mul_left _ (pow_b this _)
      _ = A2 * t ^ e2 := by ring
  have s4 : a1 * (N2 + 1) + 1 ≤ (a1 * (A2 + 1) + 1) * t ^ e2 := by
    have h := add_one_b t1 s3
    have : 1 ≤ t ^ e2 := Nat.one_le_pow _ _ t1
    nlinarith
  calc a2 * (a1 * (N2 + 1) + 1) ^ 2 ≤ a2 * ((a1 * (A2 + 1) + 1) ^ 2 * t ^ (e2 * 2)) :=
        Nat.mul_le_mul_left _ (pow_b s4 2)
    _ = a2 * (a1 * (A2 + 1) + 1) ^ 2 * t ^ (e2 * 2) := by ring

#print axioms anth_to_potm_enc

end Machine4
