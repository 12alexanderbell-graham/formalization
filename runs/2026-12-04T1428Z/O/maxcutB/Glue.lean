import Closure.MaxCutBIface
import Closure.TM2Dup
import Closure.TM2Keep
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.MaxCutOpt
import Closure.UGamesBridgeCL

/-!
# O155 reader B, bridge (ii) of `reading_maxcut_main`: the glue

From the two machine interfaces of `Iface.lean` (`Conv`, `Chk`), the frozen gap reduction and reader B's
α-approximation `f`, binary 3SAT is in reader B's P (`inP_of_approx`); with the frozen `main` and
`BridgeB_cookLevin`, reader B's `reading_maxcut_main` follows (`closure_B_maxcut_main`).

Decider on `w`: `u := bits (construct w)`, then `chk (kf (f ∘ conv) (enc u ++ [false, false] ++ u))`.
On every input it equals `decide (a · scale ≤ b · cutSize S)`, `S` the cut `f` returns on reader B's encoding of
the frozen graph, `β = a / b` a rational threshold strictly between `noBound` and `α · yesBound`.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MaxCutB

/-! ## The frozen graph as reader B's graph -/

theorem toWB_simple (G : Graph) : (toWB G).SimpleUnweighted := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp [toWB, G.loopless i]
  · simp only [toWB]; split_ifs <;> simp

theorem cutWeight_toWB (G : Graph) (S : Fin G.vertices → Bool) :
    (toWB G).cutWeight S = (G.cutSize S : ℚ) := by
  simp only [ReaderB.WGraph.cutWeight, Graph.cutSize, toWB]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp_all <;> omega

theorem maxCut_toWB (G : Graph) : (toWB G).maxCut = (G.maxCut : ℚ) := by
  obtain ⟨⟨cut, hcut⟩, hle⟩ := ClosureMaxCut.maxCut_spec G
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun S _ => ?_
    have e := cutWeight_toWB G S
    erw [e]; exact_mod_cast hle S
  · rw [hcut, ← cutWeight_toWB]
    exact Finset.le_sup' (toWB G).cutWeight (Finset.mem_univ cut)

/-! ## The threshold, positive -/

theorem decides_pos {α : ℝ} (R : GapReduction α) :
    ∃ β : ℚ, 0 < β ∧ ∀ (input : List Bool) (c : ℝ),
      α * ((R.construct input).graph.maxCut : ℝ) ≤ c → c ≤ ((R.construct input).graph.maxCut : ℝ) →
      (binary3SAT input ↔ (β : ℝ) * ((R.construct input).scale : ℝ) ≤ c) := by
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn R.gap
  have h0 : (0 : ℝ) ≤ R.noBound := by exact_mod_cast R.no_nonneg
  refine ⟨β, by exact_mod_cast (lt_of_le_of_lt h0 hβ1), fun input c hc1 hc2 => ?_⟩
  have hQ : (0 : ℝ) < ((R.construct input).scale : ℝ) := by exact_mod_cast (R.construct input).scale_pos
  have hα := ClosureMaxCut.gap_alpha_pos R
  constructor
  · intro hin
    have h := R.completeness input hin
    rw [le_div_iff₀ hQ] at h
    have : (β : ℝ) * (R.construct input).scale ≤ α * (R.yesBound * (R.construct input).scale) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hβ2.le hQ.le
    nlinarith
  · intro hle
    by_contra hin
    have h := R.soundness input hin
    rw [div_le_iff₀ hQ] at h
    have : (R.noBound : ℝ) * (R.construct input).scale < β * (R.construct input).scale :=
      mul_lt_mul_of_pos_right hβ1 hQ
    linarith

theorem rat_test {β : ℚ} (hβ : 0 < β) (Q c : ℕ) :
    (β : ℝ) * (Q : ℝ) ≤ (c : ℝ) ↔ β.num.toNat * Q ≤ β.den * c := by
  have hnum : (0 : ℤ) ≤ β.num := (Rat.num_pos.2 hβ).le
  have hb : (0 : ℝ) < (β.den : ℝ) := by exact_mod_cast β.den_pos
  have he : (β : ℝ) = ((β.num.toNat : ℕ) : ℝ) / (β.den : ℝ) := by
    have h1 : ((β.num.toNat : ℕ) : ℤ) = β.num := Int.toNat_of_nonneg hnum
    have h2 : ((β.num.toNat : ℕ) : ℝ) = ((β.num : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]
    have := Rat.num_div_den β
    conv_lhs => rw [← this]
    push_cast; ring
  rw [he, div_mul_eq_mul_div, div_le_iff₀ hb]
  constructor
  · intro h; have : ((β.num.toNat * Q : ℕ) : ℝ) ≤ ((β.den * c : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h; have : ((β.num.toNat * Q : ℕ) : ℝ) ≤ ((β.den * c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

/-! ## Reader B's α-approximation decides binary 3SAT -/

/-- **Binary 3SAT is in reader B's P, given reader B's α-approximation algorithm, the frozen gap reduction and
the two machines.** -/
theorem inP_of_approx {α : ℝ} (R : GapReduction α) (conv : Conv) (chk : ∀ a b : ℕ, 0 < b → Chk a b)
    (f : List Bool → List Bool)
    (hf : ReaderB.PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hA : ∀ G : ReaderB.WGraph, G.SimpleUnweighted →
      ∃ S : Fin G.n → Bool, f (ReaderB.encWGraph G) = List.ofFn S ∧
        α * (G.maxCut : ℝ) ≤ (G.cutWeight S : ℝ)) :
    ReaderB.InP binary3SAT := by
  obtain ⟨hfc, hffin⟩ := hf
  obtain ⟨β, hβ, hdec⟩ := decides_pos R
  set a := β.num.toNat
  set b := β.den
  have hb : 0 < b := β.den_pos
  let C := chk a b hb
  -- the word machine
  let M1 := TM2Compose.Poly'.compPoly TM2Dup.dup (TM2Keep.keep (TM2Compose.Poly'.compPoly conv.comp hfc))
  let M2 := TM2Compose.Poly'.compPoly M1 C.comp
  have hM2fin : ∀ k, Finite (M2.tm.Γ k) := by
    refine UGamesBridgeCL.compPoly_finite M1 C.comp ?_ C.fin
    refine UGamesBridgeCL.compPoly_finite TM2Dup.dup _ (fun _ => by change Finite Bool; infer_instance) ?_
    exact TM2Keep.keep_finite _ (UGamesBridgeCL.compPoly_finite conv.comp hfc conv.fin hffin)
  let g : ScaledGraph → Bool := fun G =>
    C.F (TM2Keep.kf (f ∘ conv.F) (TM2Keep.enc G.bits ++ [false, false] ++ G.bits))
  let M3 : TM2ComputableInPolyTime ScaledGraph.bits (fun b : Bool => [b]) g :=
    TM2Transducer.ofWord M2 (fun G => rfl)
  refine ⟨g ∘ R.construct, ⟨TM2Compose.Poly'.compPoly R.computation M3,
    UGamesBridgeCL.compPoly_finite R.computation M3 R.finiteAlphabet hM2fin⟩, fun w => ?_⟩
  -- correctness
  set G := R.construct w with hG
  obtain ⟨S, hS, hαS⟩ := hA (toWB G.graph) (toWB_simple G.graph)
  have hval : (Function.comp g R.construct) w = decide (a * G.scale ≤ b * G.graph.cutSize S) := by
    show C.F (TM2Keep.kf (f ∘ conv.F) (TM2Keep.enc G.bits ++ [false, false] ++ G.bits)) = _
    rw [TM2Keep.kf_enc, Function.comp_apply, conv.spec, hS]
    exact C.spec G S
  rw [hval, decide_eq_true_iff, ← rat_test hβ]
  have hc1 : α * (G.graph.maxCut : ℝ) ≤ (G.graph.cutSize S : ℝ) := by
    have := hαS
    have e := cutWeight_toWB G.graph S
    erw [maxCut_toWB, e] at this
    exact_mod_cast this
  have hc2 : (G.graph.cutSize S : ℝ) ≤ (G.graph.maxCut : ℝ) := by
    exact_mod_cast (ClosureMaxCut.maxCut_spec G.graph).2 S
  exact hdec w _ hc1 hc2

/-- **Reader B's `reading_maxcut_main`**, from the frozen `main`, `BridgeB_cookLevin` and the two machines. -/
theorem closure_B_maxcut_main (hmain : OptimalMaxCut.MainStatement) (hCL : ClosureMaxCut.BridgeB_cookLevin)
    (conv : Conv) (chk : ∀ a b : ℕ, 0 < b → Chk a b) : type_of% @ReaderB.reading_maxcut_main := by
  intro a ha α h1 h2 f hf hA
  have e := (ClosureMaxCut.closure_B_IsGW_iff a).1 ha
  subst e
  obtain ⟨R⟩ := hmain α h1 h2
  exact hCL (inP_of_approx R conv chk f hf hA)

end MaxCutB

#print axioms MaxCutB.inP_of_approx
#print axioms MaxCutB.closure_B_maxcut_main
