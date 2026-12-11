import Machine4.StageA
import Machine4.Input
import Machine4.Fold
import Machine4.OneTape
import Fwd4.Clock
import Fwd4.Gap
import QLStatement.P04.Turing

/-!
# A5 paper 4, Corollary 1.4 forward direction: an Anthropic oracle Turing machine that halts in time on well-formed
GapSVP instances becomes a reader-A `POTM` with `PolyTime` (run 2026-12-11T1428Z)

Composes run 0428Z's `stageA'` (Anthropic → `ZTM`), `ztm_input'` with this run's `inputGap'` (reader A's `gapInput B d`
→ Anthropic's string of `(Bᵀ, d)`), `ztm_to_ntm`, this run's `ntm_clock` and run 0428Z's `ntm_to_potm`. The clock
makes the machine halt on EVERY input string within a polynomial of its length (reader A's `PolyTime`), and leaves the
law unchanged on well-formed instances, where Anthropic's machine halts within `τ = (|(Bᵀ, d)| + 2)^e` steps
(`TuringHalts`), so the whole chain halts within a polynomial `A (|x| + 1)^D` that the clock covers.
-/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

/-- Polynomially bounded functions of `t ≥ 1`. -/
def PB (f : ℕ → ℕ) : Prop := ∃ A D : ℕ, ∀ t, 1 ≤ t → f t ≤ A * t ^ D

theorem PB.const (c : ℕ) : PB fun _ => c := ⟨c, 0, fun t _ => by simp⟩

theorem PB.id : PB fun t => t := ⟨1, 1, fun t _ => by simp⟩

theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun t => f t + g t := by
  obtain ⟨A, D, h⟩ := hf; obtain ⟨A', D', h'⟩ := hg
  refine ⟨A + A', D + D', fun t ht => ?_⟩
  have e1 : t ^ D ≤ t ^ (D + D') := Nat.pow_le_pow_right ht (by omega)
  have e2 : t ^ D' ≤ t ^ (D + D') := Nat.pow_le_pow_right ht (by omega)
  calc f t + g t ≤ A * t ^ D + A' * t ^ D' := Nat.add_le_add (h t ht) (h' t ht)
    _ ≤ A * t ^ (D + D') + A' * t ^ (D + D') :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    _ = (A + A') * t ^ (D + D') := by ring

theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun t => f t * g t := by
  obtain ⟨A, D, h⟩ := hf; obtain ⟨A', D', h'⟩ := hg
  refine ⟨A * A', D + D', fun t ht => ?_⟩
  calc f t * g t ≤ (A * t ^ D) * (A' * t ^ D') := Nat.mul_le_mul (h t ht) (h' t ht)
    _ = A * A' * t ^ (D + D') := by ring

theorem PB.pow {f : ℕ → ℕ} (hf : PB f) (j : ℕ) : PB fun t => f t ^ j := by
  obtain ⟨A, D, h⟩ := hf
  refine ⟨A ^ j, D * j, fun t ht => ?_⟩
  calc f t ^ j ≤ (A * t ^ D) ^ j := Nat.pow_le_pow_left (h t ht) j
    _ = A ^ j * t ^ (D * j) := by rw [mul_pow, ← pow_mul]

theorem anth_to_potm_gap {kk : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring kk Q) (e : ℕ)
    (hM : QL.P04.End.TuringHalts M e) :
    ∃ M' : POTM, PolyTime M' ∧ ∀ (n : ℕ) (B : Fin n → Fin n → ℚ) (d : ℚ),
      QL.Common.HasIndependentColumns (Matrix.of fun i j => B j i : QL.RatMatrix n n) → 0 < d →
      ∃ τ : ℕ, (QL.bitSize ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d) + 2) ^ e ≤ τ ∧
        ∀ O : StatelessOracle,
          outProb M' O (gapInput B d) true =
            (((M.law τ (QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d)) (Kof O)).map (·.1))
              (some (QL.bitsOf true))).toReal ∧
          (((M.law τ (QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d)) (Kof O)).map (·.1))
              (some (QL.bitsOf false))).toReal ≤ outProb M' O (gapInput B d) false := by
  obtain ⟨Γ, _, Z, a₀, hA⟩ := stageA' M
  obtain ⟨KG, QG, ΔG, _, _, _, _, _, TG, qG, embG, hembG, kG0, kG1, g, ag, dg, hG, hg⟩ := inputGap'
  obtain ⟨cg, hcg⟩ := Spec.computes_length' hembG hG
  obtain ⟨Γ2, _, Z2, b2, h2⟩ := ztm_input' Z TG qG embG hembG kG0 kG1 g ag dg hG
  obtain ⟨Γ3, _, Z3, a1, h3⟩ := ztm_to_ntm Z2
  -- the bound of the chain on a well-formed input of length `t - 1`
  set G : ℕ → ℕ := fun t => cg * t ^ (dg + 1) with hGdef
  set bound : ℕ → ℕ := fun t =>
    a1 * (b2 * (a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + t) ^ (dg + 1) + 1) with hbound
  have hPB : PB bound := by
    have hG' : PB G := (PB.const cg).mul (PB.id.pow (dg + 1))
    have h1 : PB fun t => (G t + 2) ^ e + G t + 1 := (((hG'.add (PB.const 2)).pow e).add hG').add (PB.const 1)
    have h2 : PB fun t => a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + t := ((PB.const a₀).mul (h1.pow 2)).add PB.id
    exact (PB.const a1).mul (((PB.const b2).mul (h2.pow (dg + 1))).add (PB.const 1))
  obtain ⟨A, D, hAD⟩ := hPB
  obtain ⟨Γ4, _, Z4, b, e4, h4⟩ := ntm_clock Z3 A D
  obtain ⟨P, a2, h5⟩ := ntm_to_potm Z4
  refine ⟨P, ⟨Polynomial.C a2 * (Polynomial.C b * (Polynomial.X + 1) ^ e4 + 1) ^ 2, fun x => ?_⟩,
    fun n B d hind hd => ?_⟩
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
    obtain ⟨hO, hT⟩ := hA (g x) τ hH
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
      have s2 : a₀ * (τ + (g x).length + 1) ^ 2 + x.length + 1 ≤ a₀ * ((G t + 2) ^ e + G t + 1) ^ 2 + t := by
        have := Nat.mul_le_mul_left a₀ (Nat.pow_le_pow_left s1 2); omega
      have s3 := Nat.mul_le_mul_left b2 (Nat.pow_le_pow_left s2 (dg + 1))
      simp only [hbound]
      exact Nat.mul_le_mul_left a1 (Nat.add_le_add_right s3 1)
    have eq : ∀ out, outProb P O x out = Z.outProb O (g x) out := fun out =>
      ((h5 x).1 O out).trans ((((h4 x).2 hZ3') O out).trans (((h3 x).1 O out).trans ((h2 x).1 O out)))
    rw [← hgx]
    exact ⟨(eq true).trans (hO O).1, (eq false) ▸ (hO O).2⟩

#print axioms anth_to_potm_gap

end Fwd4
