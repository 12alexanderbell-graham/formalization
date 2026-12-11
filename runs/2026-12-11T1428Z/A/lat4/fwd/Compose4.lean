import Fwd4.Compose3
import Machine4.Query
import Machine4.QueryXd

/-!
# A5 paper 4, Corollary 8.3 forward direction: `anth_to_potm_gap` with an oracle (run 2026-12-11T1428Z)

As `Compose3.lean`, with run 0428Z's query stage `ztm_query'`/`queryXd'` between `stageA'` and `ztm_input'`: reader
A's machine asks reader A's oracle `O` reader A's encoding of Anthropic's samples (`f`), and accepts with the
probability that Anthropic's machine, with the string oracle `Kof (ocomp O f)`, outputs the string of `true`.
-/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

theorem anth_to_potm_gapq {kk : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring kk Q) (e : ℕ)
    (hM : QL.P04.End.TuringHalts M e) :
    ∃ (f : List Bool → List Bool) (M' : POTM), PolyTime M' ∧
      (∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val))) ∧ ∀ (n : ℕ) (B : Fin n → Fin n → ℚ) (d : ℚ),
      QL.Common.HasIndependentColumns (Matrix.of fun i j => B j i : QL.RatMatrix n n) → 0 < d →
      ∃ τ : ℕ, (QL.bitSize ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d) + 2) ^ e ≤ τ ∧
        ∀ O : StatelessOracle,
          outProb M' O (gapInput B d) true =
            (((M.law τ (QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d)) (Kof (ocomp O f))).map (·.1))
              (some (QL.bitsOf true))).toReal ∧
          (((M.law τ (QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d)) (Kof (ocomp O f))).map (·.1))
              (some (QL.bitsOf false))).toReal ≤ outProb M' O (gapInput B d) false := by
  obtain ⟨Γ, _, Z0, a₀, hA⟩ := stageA' M
  obtain ⟨KF, QF, ΔF, _, _, _, _, _, TF, qF, embF, hembF, kF0, kF1, f, af, df, hF, hf⟩ := queryXd'
  obtain ⟨Γ1, _, Z, b1, h1⟩ := ztm_query' Z0 TF qF embF hembF kF0 kF1 f af df hF
  obtain ⟨KG, QG, ΔG, _, _, _, _, _, TG, qG, embG, hembG, kG0, kG1, g, ag, dg, hG, hg⟩ := inputGap'
  obtain ⟨cg, hcg⟩ := Spec.computes_length' hembG hG
  obtain ⟨Γ2, _, Z2, b2, h2⟩ := ztm_input' Z TG qG embG hembG kG0 kG1 g ag dg hG
  obtain ⟨Γ3, _, Z3, a1, h3⟩ := ztm_to_ntm Z2
  -- the bound of the chain on a well-formed input of length `t - 1`
  set G : ℕ → ℕ := fun t => cg * t ^ (dg + 1) with hGdef
  set bound : ℕ → ℕ := fun t =>
    a1 * (b2 * (b1 * (a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + 1) ^ (df + 2) + t) ^ (dg + 1) + 1) with hbound
  have hPB : PB bound := by
    have hG' : PB G := (PB.const cg).mul (PB.id.pow (dg + 1))
    have h1 : PB fun t => (G t + 2) ^ e + G t + 1 := (((hG'.add (PB.const 2)).pow e).add hG').add (PB.const 1)
    have h2 : PB fun t => b1 * (a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + 1) ^ (df + 2) + t :=
      ((PB.const b1).mul ((((PB.const a₀).mul (h1.pow 2)).add (PB.const 1)).pow (df + 2))).add PB.id
    exact (PB.const a1).mul (((PB.const b2).mul (h2.pow (dg + 1))).add (PB.const 1))
  obtain ⟨A, D, hAD⟩ := hPB
  obtain ⟨Γ4, _, Z4, b, e4, h4⟩ := ntm_clock Z3 A D
  obtain ⟨P, a2, h5⟩ := ntm_to_potm Z4
  refine ⟨f, P, ⟨Polynomial.C a2 * (Polynomial.C b * (Polynomial.X + 1) ^ e4 + 1) ^ 2, fun x => ?_⟩,
    hf, fun n B d hind hd => ?_⟩
  · have hw := (h5 x).2 _ (h4 x).1
    refine potm_hw_mono P x hw (le_of_eq ?_)
    simp
  · set y : QL.RatMatrix n n × ℚ := ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d) with hy
    set x := gapInput B d with hx
    set τ := (QL.bitSize y + 2) ^ e with hτ
    refine ⟨τ, le_refl _, fun O => ?_⟩
    have hgx : g x = QL.bitsOf y := hg n B d
    have hH := hM n y hind hd τ le_rfl
    rw [← hgx] at hH
    obtain ⟨hO, hT0⟩ := hA (g x) τ hH
    have hT := (h1 (g x)).2 _ hT0
    -- the clock is not reached
    set t := x.length + 1 with ht
    have t1 : 1 ≤ t := by omega
    have hlen : (g x).length ≤ G t := hcg x
    have hbs : QL.bitSize y = (g x).length := by rw [hgx]
    have hτle : τ ≤ (G t + 2) ^ e := by rw [hτ, hbs]; exact Nat.pow_le_pow_left (by omega) e
    have hZ2 := (h2 x).2 _ hT
    have hZ3 := (h3 x).2 _ hZ2
    have hZ3' : Z3.haltsWithin x (A * (x.length + 1) ^ D) Z3.initCfg := by
      refine Fold.ntm_haltsWithin_mono Z3 x hZ3 ((?_ : _ ≤ bound t).trans (hAD t t1))
      have s1 : τ + (g x).length + 1 ≤ (G t + 2) ^ e + G t + 1 := by omega
      have s2' : a₀ * (τ + (g x).length + 1) ^ 2 + 1 ≤ a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + 1 := by
        have := Nat.mul_le_mul_left a₀ (Nat.pow_le_pow_left s1 2); omega
      have s2 : b1 * (a₀ * (τ + (g x).length + 1) ^ 2 + 1) ^ (df + 2) + x.length + 1 ≤
          b1 * (a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + 1) ^ (df + 2) + t := by
        have := Nat.mul_le_mul_left b1 (Nat.pow_le_pow_left s2' (df + 2)); omega
      have s3 := Nat.mul_le_mul_left b2 (Nat.pow_le_pow_left s2 (dg + 1))
      simp only [hbound]
      exact Nat.mul_le_mul_left a1 (Nat.add_le_add_right s3 1)
    have eq : ∀ out, outProb P O x out = Z0.outProb (ocomp O f) (g x) out := fun out =>
      ((h5 x).1 O out).trans ((((h4 x).2 hZ3') O out).trans (((h3 x).1 O out).trans
        (((h2 x).1 O out).trans ((h1 (g x)).1 O out))))
    rw [← hgx]
    exact ⟨(eq true).trans (hO (ocomp O f)).1, (eq false) ▸ (hO (ocomp O f)).2⟩

#print axioms anth_to_potm_gapq

end Fwd4
