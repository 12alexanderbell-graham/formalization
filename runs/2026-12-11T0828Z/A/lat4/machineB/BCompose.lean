import Machine4.NtmBtm
import Machine4.BtmOtm
import Machine4.QueryXdB
import Machine4.InpB7
import Machine4.Fold
import Machine4.StageA
import Machine4.Query
import Machine4.Input

/-!
# A5 paper 4: Anthropic's oracle Turing machine as reader B's `OracleTM`, with reader B's encodings
(composition of the chain; run 2026-12-11T0828Z)

`stageA'`, `ztm_query'` (with `queryXdB`), `ztm_input'` (with `inputXdB`, `Spec.computes_length'`), `ztm_to_ntm`,
`ntm_to_btm`, `btm_to_otm`. Reader B's machine `M'` reads reader B's word `w` and asks reader B's oracle `O` on reader
B's encoding of the samples; within any fuel `T ≥ a (τ + |w| + 1)^E` it halts on every branch and accepts with the
probability that Anthropic's machine, run on `g (bEnc w)` with the oracle `Kof (ocomp (oA O) f)`, outputs the string
of `true`.
The stubs of `BIface.lean` are replaced by the writers' primed theorems (`ntm_to_btm'`, `btm_to_otm'`, `queryXdB'`,
`inputXdB'`), each checked against its stub's type by `rfl` in a local-only `…Chk` module.
-/

noncomputable section

namespace Machine4

private theorem le_tpow {t e : ℕ} (ht : 1 ≤ t) (he : 1 ≤ e) : t ≤ t ^ e := by
  calc t = t ^ 1 := (pow_one t).symm
    _ ≤ t ^ e := Nat.pow_le_pow_right ht he

private theorem add_one_b {X A t e : ℕ} (ht : 1 ≤ t) (h : X ≤ A * t ^ e) : X + 1 ≤ (A + 1) * t ^ e := by
  have : 1 ≤ t ^ e := Nat.one_le_pow _ _ ht
  nlinarith

private theorem pow_b {X A t e : ℕ} (h : X ≤ A * t ^ e) (j : ℕ) : X ^ j ≤ A ^ j * t ^ (e * j) := by
  calc X ^ j ≤ (A * t ^ e) ^ j := Nat.pow_le_pow_left h j
    _ = A ^ j * t ^ (e * j) := by rw [mul_pow, ← pow_mul]

theorem anth_to_otmB_enc {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) :
    ∃ (f g : List Bool → List Bool) (M' : ReaderLat4B.OracleTM) (a E : ℕ),
      (∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = bEnc (ReaderLat4B.encSamples m n' (fun i j => (S.1 i j).val) (fun i => (S.2 i).val))) ∧
      (∀ (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ),
        g (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)) =
          QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (B : QL.RatMatrix n n), d0)) ∧
      (∃ cg eg : ℕ, ∀ s : List Bool, (g s).length ≤ cg * (s.length + 1) ^ eg) ∧
      ∀ (w : List ReaderLat4B.Sym) (τ : ℕ), ReaderLat4B.Sym.blank ∉ w →
        ¬ (M.party τ (g (bEnc w))).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none →
        ∀ T : ℕ, a * (τ + w.length + 1) ^ E ≤ T →
          ReaderLat4B.RunsWithin M' w T ∧
          ∀ O : ReaderLat4B.StatelessOracle,
            ReaderLat4B.pAcc M' w O.acc T true =
              (((M.law τ (g (bEnc w)) (Kof (ocomp (oA O) f))).map (·.1)) (some (QL.bitsOf true))).toReal ∧
            (((M.law τ (g (bEnc w)) (Kof (ocomp (oA O) f))).map (·.1)) (some (QL.bitsOf false))).toReal ≤
              ReaderLat4B.pAcc M' w O.acc T false := by
  obtain ⟨KF, QF, ΔF, _, _, _, _, _, TF, qF, embF, hembF, kF0, kF1, f, af, df, hF, hf⟩ := queryXdB'
  obtain ⟨KG, QG, ΔG, _, _, _, _, _, TG, qG, embG, hembG, kG0, kG1, g, ag, dg, hG, hg⟩ := inputXdB'
  obtain ⟨cg, hcg⟩ := Spec.computes_length' hembG hG
  obtain ⟨Γ, _, Z, a₀, hA⟩ := stageA' M
  obtain ⟨Γ1, _, Z1, b1, h1⟩ := ztm_query' Z TF qF embF hembF kF0 kF1 f af df hF
  obtain ⟨Γ2, _, Z2, b2, h2⟩ := ztm_input' Z1 TG qG embG hembG kG0 kG1 g ag dg hG
  obtain ⟨Γ3, _, Z3, a1, h3⟩ := ztm_to_ntm Z2
  obtain ⟨Γ4, _, B4, a4, h4⟩ := ntm_to_btm' Z3
  obtain ⟨P, a5, h5⟩ := btm_to_otm' B4
  -- the constants
  set e := dg + 1
  set A0 := a₀ * (cg * 3 ^ e + 1) ^ 2
  set e0 := e * 2
  set A1 := b1 * (A0 + 1) ^ (df + 2)
  set e1 := e0 * (df + 2)
  set A2 := b2 * (A1 + 3) ^ (dg + 1)
  set e2 := e1 * (dg + 1)
  set A3 := a1 * (A2 + 1)
  set A4 := a4 * (A3 + 1) ^ 2
  set e4 := e2 * 2
  refine ⟨f, g, P, a5 * (A4 + 1) ^ 2, e4 * 2, hf, hg, ⟨cg, dg + 1, hcg⟩, fun w τ hw hH T hTle => ?_⟩
  set x := bEnc w with hx
  have hxl : x.length = 3 * w.length := by
    rw [hx, bEnc, List.length_flatMap]
    have : ∀ s : ReaderLat4B.Sym, (cB s).length = 3 := fun s => by cases s <;> rfl
    simp [this, List.sum_replicate, mul_comm]
  obtain ⟨hO, hT0⟩ := hA (g x) τ hH
  set N0 := a₀ * (τ + (g x).length + 1) ^ 2
  set N1 := b1 * (N0 + 1) ^ (df + 2)
  set N2 := b2 * (N1 + x.length + 1) ^ (dg + 1)
  set N3 := a1 * (N2 + 1)
  have hN3 : Z3.haltsWithin x N3 Z3.initCfg := (h3 x).2 _ ((h2 x).2 _ ((h1 (g x)).2 _ hT0))
  set T4 := a4 * (N3 + w.length + 1) ^ 2
  obtain ⟨hB4, hp4⟩ := h4 w hw N3 hN3 T4 le_rfl
  -- the arithmetic: a5 (T4 + 1)^2 ≤ a5 (A4 + 1)^2 t^(e4 * 2) ≤ T
  set t := τ + w.length + 1 with ht
  have t1 : 1 ≤ t := by omega
  have e1pos : 1 ≤ e := by omega
  have s0 : τ + (g x).length + 1 ≤ (cg * 3 ^ e + 1) * t ^ e := by
    have h3t : x.length + 1 ≤ 3 * t := by rw [hxl]; omega
    have hgx : (g x).length ≤ cg * 3 ^ e * t ^ e := by
      calc (g x).length ≤ cg * (x.length + 1) ^ e := hcg x
        _ ≤ cg * (3 * t) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t _)
        _ = cg * 3 ^ e * t ^ e := by rw [mul_pow]; ring
    have : τ + 1 ≤ t ^ e := (show τ + 1 ≤ t by omega).trans (le_tpow t1 e1pos)
    nlinarith
  have s1 : N0 ≤ A0 * t ^ e0 := by
    calc N0 ≤ a₀ * ((cg * 3 ^ e + 1) ^ 2 * t ^ (e * 2)) := Nat.mul_le_mul_left _ (pow_b s0 2)
      _ = A0 * t ^ e0 := by ring
  have s2 : N1 ≤ A1 * t ^ e1 := by
    calc N1 ≤ b1 * ((A0 + 1) ^ (df + 2) * t ^ (e0 * (df + 2))) :=
          Nat.mul_le_mul_left _ (pow_b (add_one_b t1 s1) _)
      _ = A1 * t ^ e1 := by ring
  have e1ge : 1 ≤ e1 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have s3 : N2 ≤ A2 * t ^ e2 := by
    have hx3 : x.length + 1 ≤ 3 * t ^ e1 := by
      have : x.length + 1 ≤ 3 * t := by rw [hxl]; omega
      exact this.trans (Nat.mul_le_mul_left _ (le_tpow t1 e1ge))
    have : N1 + x.length + 1 ≤ (A1 + 3) * t ^ e1 := by nlinarith
    calc N2 ≤ b2 * ((A1 + 3) ^ (dg + 1) * t ^ (e1 * (dg + 1))) :=
          Nat.mul_le_mul_left _ (pow_b this _)
      _ = A2 * t ^ e2 := by ring
  have e2ge : 1 ≤ e2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have s4 : N3 ≤ A3 * t ^ e2 := by
    calc N3 = a1 * (N2 + 1) := rfl
      _ ≤ a1 * ((A2 + 1) * t ^ e2) := Nat.mul_le_mul_left _ (add_one_b t1 s3)
      _ = A3 * t ^ e2 := by ring
  have s5 : T4 ≤ A4 * t ^ e4 := by
    have hw1 : w.length + 1 ≤ t ^ e2 := (show w.length + 1 ≤ t by omega).trans (le_tpow t1 e2ge)
    have : N3 + w.length + 1 ≤ (A3 + 1) * t ^ e2 := by nlinarith
    calc T4 ≤ a4 * ((A3 + 1) ^ 2 * t ^ (e2 * 2)) := Nat.mul_le_mul_left _ (pow_b this 2)
      _ = A4 * t ^ e4 := (Nat.mul_assoc _ _ _).symm
  have s6 : a5 * (T4 + 1) ^ 2 ≤ T := by
    refine le_trans ?_ hTle
    calc a5 * (T4 + 1) ^ 2 ≤ a5 * ((A4 + 1) ^ 2 * t ^ (e4 * 2)) :=
          Nat.mul_le_mul_left _ (pow_b (add_one_b t1 s5) 2)
      _ = a5 * (A4 + 1) ^ 2 * t ^ (e4 * 2) := (Nat.mul_assoc _ _ _).symm
  obtain ⟨hRun, hp5⟩ := h5 w T4 hB4 T s6
  have eq : ∀ (O : ReaderLat4B.StatelessOracle) (out : Bool),
      ReaderLat4B.pAcc P w O.acc T out = Z.outProb (ocomp (oA O) f) (g x) out := fun O out =>
    (hp5 O.acc out).trans ((hp4 O out).trans (((h3 x).1 (oA O) out).trans
      (((h2 x).1 (oA O) out).trans ((h1 (g x)).1 (oA O) out))))
  refine ⟨hRun, fun O => ⟨(eq O true).trans (hO (ocomp (oA O) f)).1, ?_⟩⟩
  rw [eq O false]
  exact (hO (ocomp (oA O) f)).2

#print axioms anth_to_otmB_enc

end Machine4
