import Closure.MinUncutBCIface
import Closure.MinUncutBGlue
import Closure.TM2Dup
import Closure.TM2Keep
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.MaxCutOpt
import Closure.UGamesBridgeCL

/-!
# O155 reader B's `reading_minuncut_c_approx`: the glue (run 2026-12-04T1828Z)

From the three machine interfaces of `IfaceC.lean` (`InT`, `ConvG`, `ChkU`), the frozen `MinUncut.Reduction` and reader
B's `C`-approximation `f`, binary 3SAT is in reader B's P (`inP_of_approx`); with `BridgeB_cookLevin`, reader B's
`reading_minuncut_c_approx` follows (`closure_B_minuncut_c_approx`).

Decider on `w`: `ψ` the frozen formula the translator writes (`inT w = inputBits (K, ψ)`), `G = R.reduce K ψ`,
`K = max 2 ⌈C⌉₊`; then `chk (kf (f ∘ convG) (enc G.bits ++ [false, false] ++ G.bits))`, which equals
`decide (G.uncut S ≤ K · G.threshold)`, `S` the cut `f` returns on reader B's encoding of `G`. Because `f` is a
`C`-approximation, `opt ≤ uncut S ≤ C · opt`, and `ClosureMinUncut.approx_decides` gives
`ψ satisfiable ↔ uncut S ≤ K · threshold`; the translator gives `ψ satisfiable ↔ binary3SAT w`.
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryFormula

namespace MinUncutBC

/-- The frozen formula the translator writes on `w`. -/
noncomputable def F1 {K : ℕ} (T : InT K) (w : List Bool) : Formula := Classical.choose (T.total w)

theorem F1_spec {K : ℕ} (T : InT K) (w : List Bool) : T.F w = inputBits (K, F1 T w) :=
  (Classical.choose_spec (T.total w)).1

theorem F1_sat {K : ℕ} (T : InT K) (w : List Bool) : (F1 T w).Satisfiable ↔ OptimalMaxCut.binary3SAT w :=
  (Classical.choose_spec (T.total w)).2

/-- **Binary 3SAT is in reader B's P, given reader B's `C`-approximation algorithm for Min-UnCut, the frozen
reduction and the three machines.** -/
theorem inP_of_approx (R : Reduction) {C : ℝ} (hC : 1 < C) (T : InT (max 2 ⌈C⌉₊)) (cg : ConvG)
    (chk : ChkU (max 2 ⌈C⌉₊)) (f : List Bool → List Bool)
    (hf : ReaderB.PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hA : ∀ G : ReaderB.Graph, ∃ S : Fin G.n → Bool,
      f (ReaderB.encGraph G) = List.ofFn S ∧ (G.uncut S : ℝ) ≤ C * (G.optUncut : ℝ)) :
    ReaderB.InP OptimalMaxCut.binary3SAT := by
  obtain ⟨hfc, hffin⟩ := hf
  set K := max 2 ⌈C⌉₊ with hK
  -- the word machine after the frozen reduction
  let M1 := TM2Compose.Poly'.compPoly TM2Dup.dup (TM2Keep.keep (TM2Compose.Poly'.compPoly cg.comp hfc))
  let M2 := TM2Compose.Poly'.compPoly M1 chk.comp
  have hM2fin : ∀ k, Finite (M2.tm.Γ k) := by
    refine UGamesBridgeCL.compPoly_finite M1 chk.comp ?_ chk.fin
    refine UGamesBridgeCL.compPoly_finite TM2Dup.dup _ (fun _ => by change Finite Bool; infer_instance) ?_
    exact TM2Keep.keep_finite _ (UGamesBridgeCL.compPoly_finite cg.comp hfc cg.fin hffin)
  let g : Output → Bool := fun G =>
    chk.F (TM2Keep.kf (f ∘ cg.F) (TM2Keep.enc G.bits ++ [false, false] ++ G.bits))
  let M3 : TM2ComputableInPolyTime Output.bits (fun b : Bool => [b]) g :=
    TM2Transducer.ofWord M2 (fun G => rfl)
  -- the translator and the frozen machine at `K`
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun ψ : Formula => inputBits (K, ψ)) (F1 T) := TM2Transducer.ofWord T.comp (F1_spec T)
  let h12 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  refine ⟨g ∘ (R.reduce K ∘ F1 T), ⟨TM2Compose.Poly'.compPoly h12 M3,
    MinUncutB.compPoly_fin h12 M3
      (MinUncutB.compPoly_fin h1 (MinUncutB.frozenAt R K) T.fin R.finiteAlphabet) hM2fin⟩, fun w => ?_⟩
  -- correctness
  set G := R.reduce K (F1 T w) with hG
  obtain ⟨S, hS, hCS⟩ := hA (MinUncutB.toB G)
  have hval : (g ∘ (R.reduce K ∘ F1 T)) w = decide (G.uncut S ≤ K * G.threshold) := by
    show chk.F (TM2Keep.kf (f ∘ cg.F) (TM2Keep.enc G.bits ++ [false, false] ++ G.bits)) = _
    rw [TM2Keep.kf_enc, Function.comp_apply, cg.spec, hS]
    exact chk.spec G S
  rw [hval, decide_eq_true_iff, ← F1_sat T w]
  refine ClosureMinUncut.approx_decides R hC.le (F1 T w) (G.uncut S) (ClosureMinUncut.opt_le_uncut G S) ?_
  have e1 := MinUncutB.uncut_toB G S
  have e2 := MinUncutB.optUncut_toB G
  rw [e1, e2] at hCS
  exact hCS

/-- **Reader B's `reading_minuncut_c_approx`**, from the frozen reduction, `BridgeB_cookLevin` and the three
machines. -/
theorem closure_B_minuncut_c_approx (R : Reduction) (hCL : ClosureMaxCut.BridgeB_cookLevin)
    (T : ∀ K, InT K) (cg : ConvG) (chk : ∀ K, ChkU K) : type_of% @ReaderB.reading_minuncut_c_approx := by
  intro C hC f hf hA
  exact hCL (inP_of_approx R hC (T _) cg (chk _) f hf hA)

end MinUncutBC

#print axioms MinUncutBC.inP_of_approx
#print axioms MinUncutBC.closure_B_minuncut_c_approx
