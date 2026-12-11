import Machine4.NtmBtm
import Machine4.BtmOtm
import Machine4.Fold
import Machine4.StageA
import Machine4.Input
import B4.InpG
import QLStatement.P04.Turing

/-!
# A5 paper 4, reader B's Corollary 1.4, forward direction: Anthropic's oracle Turing machine that halts in time on
well-formed GapSVP instances becomes a reader-B `OracleTM` on reader B's word `encGap [n] [d] B` (run 2026-12-11T1828Z)

Run 0828Z's chain (`Machine4.anth_to_otmB_enc`, `BCompose.lean`) without the query stage, with this run's input
translator `inputGapB'` (W4): `stageA'`, `ztm_input'`, `ztm_to_ntm`, `ntm_to_btm'`, `btm_to_otm'`. No clock: reader
B's `GapSolverAt` asks for the time bound only on instances with `det B ≠ 0` and `d > 0`, where Anthropic's machine
halts within `τ = (bitSize (B, d) + 2)^e` steps (`TuringHalts`); the polynomial `a (τ + |w| + 1)^E` of the chain is
then at most `A |w|^D` (`|w| ≥ 1`, `bitSize (B, d) = |g (bEnc w)| ≤ cg (3|w| + 1)^eg`).
-/

noncomputable section

namespace B4

open Machine4

/-! ## Reader B's GapSVP words are blank-free (as run 0828Z's `Machine4.TB`, which lives in a heavier module) -/

theorem blank_not_mem_encNat (n : ℕ) : ReaderLat4B.Sym.blank ∉ ReaderLat4B.encNat n := by
  unfold ReaderLat4B.encNat
  split_ifs
  · simp
  · intro h
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    cases b <;> simp at hb

theorem blank_not_mem_encNatS (n : ℕ) : ReaderLat4B.Sym.blank ∉ ReaderLat4B.encNatS n := by
  unfold ReaderLat4B.encNatS
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨blank_not_mem_encNat n, by decide⟩

theorem blank_not_mem_encRat (r : ℚ) : ReaderLat4B.Sym.blank ∉ ReaderLat4B.encRat r := by
  unfold ReaderLat4B.encRat ReaderLat4B.encInt
  have h1 := blank_not_mem_encNat r.num.natAbs
  have h2 := blank_not_mem_encNatS r.den
  split_ifs <;> simp [h1, h2]

theorem blank_not_mem_encGap {n : ℕ} (hdr : List ℕ) (rats : List ℚ) (B : Matrix (Fin n) (Fin n) ℚ) :
    ReaderLat4B.Sym.blank ∉ ReaderLat4B.encGap hdr rats B := by
  unfold ReaderLat4B.encGap
  simp only [List.mem_flatMap, List.mem_append, not_exists, not_and, not_or]
  exact ⟨⟨fun _ _ => blank_not_mem_encNatS _, fun _ _ => blank_not_mem_encRat _⟩,
    fun _ _ _ _ => blank_not_mem_encRat _⟩

theorem encGap_length_pos {n : ℕ} (d : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) :
    1 ≤ (ReaderLat4B.encGap [n] [d] B).length := by
  unfold ReaderLat4B.encGap ReaderLat4B.encNatS
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- Polynomially bounded functions of `t ≥ 1` (as run 1428Z's `Fwd4.PB`, `Compose3.lean`). -/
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

theorem anth_to_otmB_gap {kk : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring kk Q) (e : ℕ)
    (hM : QL.P04.End.TuringHalts M e) :
    ∃ (M' : ReaderLat4B.OracleTM) (a E : ℕ), ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ),
      QL.Common.HasIndependentColumns (B : QL.RatMatrix n n) → 0 < d →
      ReaderLat4B.RunsWithin M' (ReaderLat4B.encGap [n] [d] B) (a * (ReaderLat4B.encGap [n] [d] B).length ^ E) ∧
      ∃ τ : ℕ, (QL.bitSize ((B : QL.RatMatrix n n), d) + 2) ^ e ≤ τ ∧
        ∀ O : ReaderLat4B.StatelessOracle,
          ReaderLat4B.pAcc M' (ReaderLat4B.encGap [n] [d] B) O.acc (a * (ReaderLat4B.encGap [n] [d] B).length ^ E)
              true =
            (((M.law τ (QL.bitsOf ((B : QL.RatMatrix n n), d)) (Kof (oA O))).map (·.1))
              (some (QL.bitsOf true))).toReal ∧
          (((M.law τ (QL.bitsOf ((B : QL.RatMatrix n n), d)) (Kof (oA O))).map (·.1))
              (some (QL.bitsOf false))).toReal ≤
            ReaderLat4B.pAcc M' (ReaderLat4B.encGap [n] [d] B) O.acc
              (a * (ReaderLat4B.encGap [n] [d] B).length ^ E) false := by
  obtain ⟨KG, QG, ΔG, _, _, _, _, _, TG, qG, embG, hembG, kG0, kG1, g, ag, dg, hG, hg⟩ := inputGapB'
  obtain ⟨cg, hcg⟩ := Spec.computes_length' hembG hG
  obtain ⟨Γ, _, Z, a₀, hA⟩ := stageA' M
  obtain ⟨Γ2, _, Z2, b2, h2⟩ := ztm_input' Z TG qG embG hembG kG0 kG1 g ag dg hG
  obtain ⟨Γ3, _, Z3, a1, h3⟩ := ztm_to_ntm Z2
  obtain ⟨Γ4, _, B4m, a4, h4⟩ := ntm_to_btm' Z3
  obtain ⟨P, a5, h5⟩ := btm_to_otm' B4m
  -- the bound of the chain on reader B's word of length `t`
  have hPB : PB fun t => a5 * (a4 * (a1 * (b2 * (a₀ * ((cg * (4 * t) ^ (dg + 1) + 2) ^ e +
      cg * (4 * t) ^ (dg + 1) + 1) ^ 2 + 4 * t) ^ (dg + 1) + 1) + t + 1) ^ 2 + 1) ^ 2 := by
    have hG : PB fun t => cg * (4 * t) ^ (dg + 1) := (PB.const cg).mul (((PB.const 4).mul PB.id).pow _)
    have h0 : PB fun t => a₀ * ((cg * (4 * t) ^ (dg + 1) + 2) ^ e + cg * (4 * t) ^ (dg + 1) + 1) ^ 2 :=
      (PB.const a₀).mul (((((hG.add (PB.const 2)).pow e).add hG).add (PB.const 1)).pow 2)
    have h1 := (PB.const b2).mul ((h0.add ((PB.const 4).mul PB.id)).pow (dg + 1))
    have h2 := (PB.const a1).mul (h1.add (PB.const 1))
    have h3 := (PB.const a4).mul (((h2.add PB.id).add (PB.const 1)).pow 2)
    exact (PB.const a5).mul ((h3.add (PB.const 1)).pow 2)
  obtain ⟨A, D, hAD⟩ := hPB
  refine ⟨P, A, D, fun n B d hind hd => ?_⟩
  set w := ReaderLat4B.encGap [n] [d] B with hw
  set y : QL.RatMatrix n n × ℚ := ((B : QL.RatMatrix n n), d) with hy
  set x := bEnc w with hx
  have hwb : ReaderLat4B.Sym.blank ∉ w := blank_not_mem_encGap _ _ _
  have hxl : x.length = 3 * w.length := by
    rw [hx, bEnc, List.length_flatMap]
    have : ∀ s : ReaderLat4B.Sym, (cB s).length = 3 := fun s => by cases s <;> rfl
    simp [this, List.sum_replicate, mul_comm]
  have hgx : g x = QL.bitsOf y := hg n B d
  set τ := (QL.bitSize y + 2) ^ e with hτ
  have hH := hM n y hind hd τ le_rfl
  rw [← hgx] at hH
  obtain ⟨hO, hT0⟩ := hA (g x) τ hH
  set t := w.length with ht
  have t1 : 1 ≤ t := encGap_length_pos d B
  have hx4 : x.length + 1 ≤ 4 * t := by rw [hxl]; omega
  have hgl : (g x).length ≤ cg * (4 * t) ^ (dg + 1) :=
    (hcg x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx4 _))
  have hτle : τ ≤ (cg * (4 * t) ^ (dg + 1) + 2) ^ e := by
    have hbs : QL.bitSize y = (g x).length := by rw [hgx]
    exact Nat.pow_le_pow_left (by rw [hbs]; omega) e
  -- the stages, each bounded by the corresponding part of the bound
  set N0 := a₀ * (τ + (g x).length + 1) ^ 2 with hN0
  have s0 : N0 ≤ a₀ * ((cg * (4 * t) ^ (dg + 1) + 2) ^ e + cg * (4 * t) ^ (dg + 1) + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  set N2 := b2 * (N0 + x.length + 1) ^ (dg + 1) with hN2
  have s2 : N2 ≤ b2 * (a₀ * ((cg * (4 * t) ^ (dg + 1) + 2) ^ e + cg * (4 * t) ^ (dg + 1) + 1) ^ 2 + 4 * t) ^ (dg + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  set N3 := a1 * (N2 + 1) with hN3d
  have hN3 : Z3.haltsWithin x N3 Z3.initCfg := (h3 x).2 _ ((h2 x).2 _ hT0)
  set T4 := a4 * (N3 + w.length + 1) ^ 2 with hT4
  obtain ⟨hB4, hp4⟩ := h4 w hwb N3 hN3 T4 le_rfl
  have s5 : a5 * (T4 + 1) ^ 2 ≤ A * t ^ D := by
    refine le_trans ?_ (hAD t t1)
    have s3 : N3 ≤ a1 * (b2 * (a₀ * ((cg * (4 * t) ^ (dg + 1) + 2) ^ e + cg * (4 * t) ^ (dg + 1) + 1) ^ 2 +
        4 * t) ^ (dg + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    have s4 : T4 ≤ a4 * (a1 * (b2 * (a₀ * ((cg * (4 * t) ^ (dg + 1) + 2) ^ e + cg * (4 * t) ^ (dg + 1) + 1) ^ 2 +
        4 * t) ^ (dg + 1) + 1) + t + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨hRun, hp5⟩ := h5 w T4 hB4 (A * t ^ D) s5
  have eq : ∀ (O : ReaderLat4B.StatelessOracle) (out : Bool),
      ReaderLat4B.pAcc P w O.acc (A * t ^ D) out = Z.outProb (oA O) (g x) out := fun O out =>
    (hp5 O.acc out).trans ((hp4 O out).trans (((h3 x).1 (oA O) out).trans ((h2 x).1 (oA O) out)))
  refine ⟨hRun, τ, le_rfl, fun O => ?_⟩
  rw [eq O true, eq O false, ← hgx]
  exact hO (oA O)

#print axioms anth_to_otmB_gap

end B4
