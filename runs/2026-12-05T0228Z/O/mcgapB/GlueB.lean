import Closure.MCBIn
import Closure.MCBNorm
import Closure.MCBGen5
import Closure.UGBMachine
import Closure.TM2Compose

/-!
# O155 reader B's `reading_maxcut_gap` (thm:gap of the Max-Cut paper) CLOSED from OpenAI's library (run 2026-12-05T0228Z)

The release has no frozen statement of thm:gap (run 2026-12-04T0628Z: undisclosed coverage gap). This closure proves
reader B's reading from theorems PROVED in OpenAI's library, so the replay line targets `OAI.OptimalMaxCut.main`
in `OAI.Computability.MaxCut.Main` and the per-declaration axiom gate checks every library lemma used.

Reduction on reader B's word `encCNF3 φ`:
1. `InB.T` (reader B's 3SAT words to OpenAI's formula words, `InB.fbits φ`; total, `10|w| + 4` steps);
2. OpenAI's own machine (`MCGap.gap_core`: the UG reduction `MaxCutGames.theorem11`, the long-code grid printer
   `exists_encoded_gridComputer`), output `ScaledGraph.bits`, re-typed as `MCB.Raw.enc` (scale ≤ n², `scale_le_sq`);
3. the generator `MCB.genComp` (pair stream `stream`, `200 (|w|+1)²` steps);
4. reader B's counting machine `UGB.ubComp` (unary counts to `encNat`).
The graph is `MCB.normB (construct (fbits φ))`: every edge and every padding loop weighs `1/M`, `M = max scale E`;
total `1` (`normB_total`); reader B's maximum cut is `maxCut / M` (`normB_maxCut`); `E ≤ scale (1 + ξ)`
(`MCGap.edge_bound`), so `M ≤ scale (1 + ξ)`. With `ξ = ε/3`: YES `≥ (1+t)/2 - ε`, NO `≤ (1+B(t))/2 + ε`.
The hypothesis `ε < (t - B(t))/4` is not needed.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MCB

theorem compPoly_finite' {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

theorem frm_eq_frame : ∀ l : List Bool, frm l = MaxCutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [frm, MaxCutGames.BinaryEncoding.frame, frm_eq_frame l]

theorem table_length (G : Graph) : (MCGap.table G).length = G.vertices * G.vertices := by
  simp [MCGap.table, List.length_flatMap, List.sum_replicate]

/-- A printed graph with scale at most `n²` as the generator's typed input. -/
def rawOf (S : ScaledGraph) (h : S.scale ≤ S.graph.vertices * S.graph.vertices) : Raw :=
  ⟨S.graph.vertices, S.scale, MCGap.table S.graph, table_length _, h⟩

theorem enc_rawOf (S : ScaledGraph) (h : S.scale ≤ S.graph.vertices * S.graph.vertices) :
    (rawOf S h).enc = S.bits := by
  simp [Raw.enc, rawOf, MCGap.bits_eq, MaxCutGames.BinaryEncoding.nameBits, frm_eq_frame]

/-- OpenAI's machine, re-typed: its output word is the generator's typed input word. -/
noncomputable def retype {construct : List Bool → ScaledGraph}
    (pc : TM2ComputableInPolyTime (id : List Bool → List Bool) ScaledGraph.bits construct)
    (h : ∀ w, (construct w).scale ≤ (construct w).graph.vertices * (construct w).graph.vertices) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) Raw.enc (fun w => rawOf (construct w) (h w)) where
  tm := pc.tm
  inputAlphabet := pc.inputAlphabet
  outputAlphabet := pc.outputAlphabet
  time := pc.time
  outputsFun w := by simpa only [enc_rawOf] using pc.outputsFun w

/-- YES side arithmetic: `maxCut ≥ a·scale`, `M ≤ scale (1 + ξ)`, `a = (1+t)/2 - ξ`, `t < 1`. -/
theorem yes_arith (mc sc M t ξ : ℝ) (hsc : 0 < sc) (hM : 0 < M) (hmc : 0 ≤ mc) (hξ : 0 < ξ) (ht : t < 1)
    (hMle : M ≤ sc * (1 + ξ)) (hyes : (1 + t) / 2 - ξ ≤ mc / sc) :
    (1 + t) / 2 - 3 * ξ ≤ mc / M := by
  rw [le_div_iff₀ hsc] at hyes
  rw [le_div_iff₀ hM]
  by_cases hc : (1 + t) / 2 - 3 * ξ ≤ 0
  · nlinarith
  · push Not at hc
    have h1 : ((1 + t) / 2 - 3 * ξ) * M ≤ ((1 + t) / 2 - 3 * ξ) * (sc * (1 + ξ)) :=
      mul_le_mul_of_nonneg_left hMle hc.le
    have e : ((1 + t) / 2 - 3 * ξ) * (sc * (1 + ξ)) - ((1 + t) / 2 - ξ) * sc =
        (sc * ξ) * ((1 + t) / 2 - 2 - 3 * ξ) := by ring
    have h2 : (sc * ξ) * ((1 + t) / 2 - 2 - 3 * ξ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith

/-- NO side arithmetic: `M ≥ scale`. -/
theorem no_arith (mc sc M b : ℝ) (hsc : 0 < sc) (hmc : 0 ≤ mc) (hM : sc ≤ M)
    (hno : mc / sc ≤ b) : mc / M ≤ b :=
  (div_le_div_of_nonneg_left hmc hsc hM).trans hno

/-- **Closed.** Reader B's thm:gap of the Max-Cut paper, from theorems proved in OpenAI's library. -/
theorem closure_B_reading_maxcut_gap : type_of% @ReaderB.reading_maxcut_gap := by
  intro t ht0 ht1 ε hε _
  obtain ⟨construct, pc, hfin, hsmall, hedge, hyes, hno⟩ :=
    MCGap.gap_core t ht0 ht1 (ε / 3) (by positivity)
  let c1 := TM2Compose.Poly'.compPoly InB.computable (retype pc hsmall)
  let c2 := TM2Compose.Poly'.compPoly c1 genComp
  let c3 := TM2Compose.Poly'.compPoly c2 UGB.ubComp
  have f1 : ∀ k, Finite (c1.tm.Γ k) := compPoly_finite' _ _ InB.computable_finite hfin
  have f2 : ∀ k, Finite (c2.tm.Γ k) := compPoly_finite' _ _ f1 genComp_fin
  have f3 : ∀ k, Finite (c3.tm.Γ k) := compPoly_finite' _ _ f2 UGB.ubComp_fin
  refine ⟨_, ⟨c3, f3⟩, fun φ => ⟨normB (construct (InB.fbits φ)), normB_total _, ?_, ?_, ?_⟩⟩
  · show UGB.ub 0 (Raw.out (rawOf (construct (InB.T (ReaderB.encCNF3 φ))) _)) = _
    have e : InB.T (ReaderB.encCNF3 φ) = InB.fbits φ := InB.T_spec φ
    simp only [e]
    exact ub_stream _
  · intro hs
    set S := construct (InB.fbits φ) with hS
    have hy := hyes _ ((lang_fbits φ).2 hs)
    have he := hedge (InB.fbits φ)
    rw [← hS] at hy he
    rw [normB_maxCut, Mv_eq]
    have hsc : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
    have hMle : ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) ≤ S.scale * (1 + ε / 3) := by
      rw [Nat.cast_max]
      exact max_le (by nlinarith) he
    have hM : (0 : ℝ) < ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) :=
      lt_of_lt_of_le hsc (by exact_mod_cast le_max_left _ _)
    have := yes_arith (S.graph.maxCut : ℝ) S.scale _ t (ε / 3) hsc hM (by positivity) (by positivity)
      (by exact_mod_cast ht1) hMle hy
    simp only [Rat.cast_div, Rat.cast_natCast]
    linarith
  · intro hs
    set S := construct (InB.fbits φ) with hS
    have hn := hno _ (fun h => hs ((lang_fbits φ).1 h))
    rw [← hS] at hn
    rw [normB_maxCut, Mv_eq]
    have hsc : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
    have hM : (S.scale : ℝ) ≤ ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have := no_arith (S.graph.maxCut : ℝ) S.scale _ _ hsc (by positivity) hM hn
    simp only [Rat.cast_div, Rat.cast_natCast]
    unfold ReaderB.Bfun
    linarith

end MCB

#print axioms MCB.closure_B_reading_maxcut_gap
