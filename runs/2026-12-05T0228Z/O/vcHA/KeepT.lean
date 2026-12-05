import Closure.TM2Keep

/-!
# Keep the rest of the input, typed (general tool for target O; run 2026-12-05T0228Z)

`TM2Keep.keep` needs a machine for `f` on EVERY word. A reader's algorithm is only given on encoded inputs
(`TM2ComputableInPolyTime ea eb A`). `keepT` runs such a machine on the first part of a pair code and keeps the rest:
on `enc (ea a) ++ [false, false] ++ w` it outputs `enc (eb (A a)) ++ [false, false] ++ w`, in polynomial time.
Same machine (`TM2Keep.tmK`), same run (`TM2Keep.evals`); only the input side is typed.
-/

open Turing

namespace TM2Keep

/-- Pair-coded input of a typed value and a kept word. -/
def encK {α : Type} (ea : α → List Bool) (p : α × List Bool) : List Bool := enc (ea p.1) ++ [false, false] ++ p.2

/-- **Typed keep.** -/
noncomputable def keepT {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (hf : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (encK ea) (id : List Bool → List Bool)
      (fun p : α × List Bool => enc (eb (f p.1)) ++ [false, false] ++ p.2) where
  tm := tmK hf.toTM2ComputableAux
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * (Polynomial.X + 1) + hf.time +
    2 * (Polynomial.X + Polynomial.C (TM2Compose.pushConst hf.tm) * hf.time + 1)
  outputsFun p := by
    set u := encK ea p with hu
    have hsp : sp u = (ea p.1, p.2) := sp_enc _ _
    have h := hf.outputsFun p.1
    have hy := TM2Compose.output_length_le hf.tm _ _ _ h
    have hx := sp_length_le u.length u le_rfl
    rw [hsp] at hx
    have ht := TM2Compose.eval_mono_nat hf.time hx
    have hs := h.steps_le_m
    have h' : (flip bind hf.tm.step)^[h.steps]
        (some (initList hf.tm ((sp u).1.map hf.inputAlphabet.invFun))) =
        some (haltList hf.tm ((eb (f p.1)).map hf.outputAlphabet.invFun)) := by
      rw [hsp]; exact h.evals_in_steps
    have ev := evals hf.toTM2ComputableAux u _ h.steps h'
    have hout : ((eb (f p.1)).map hf.outputAlphabet.invFun).map hf.outputAlphabet = eb (f p.1) := by
      simp [List.map_map]
    rw [hout, hsp] at ev
    have e1 : (List.map (Equiv.refl Bool).invFun (encK ea p) :
        List ((tmK hf.toTM2ComputableAux).Γ (tmK hf.toTM2ComputableAux).k₀)) = u := List.map_id _
    have e2 : (List.map (Equiv.refl Bool).invFun
        (id (enc (eb (f p.1)) ++ [false, false] ++ p.2)) :
        List ((tmK hf.toTM2ComputableAux).Γ (tmK hf.toTM2ComputableAux).k₁)) =
        enc (eb (f p.1)) ++ [false, false] ++ p.2 := List.map_id _
    have hy' : (eb (f p.1)).length ≤ (ea p.1).length +
        hf.time.eval (ea p.1).length * TM2Compose.pushConst hf.tm := by simpa using hy
    have hP : hf.time.eval (ea p.1).length * TM2Compose.pushConst hf.tm ≤
        TM2Compose.pushConst hf.tm * hf.time.eval u.length := by
      rw [Nat.mul_comm (TM2Compose.pushConst hf.tm)]; exact Nat.mul_le_mul_right _ ht
    simp only [hsp] at *
    refine { steps := (List.map hf.outputAlphabet.invFun (eb (f p.1))).length + 1 +
              ((List.map hf.outputAlphabet.invFun (eb (f p.1))).length + 1 +
                (h.steps + ((ea p.1).length + 1 + ((ea p.1).length + 1))))
             evals_in_steps := ?_, steps_le_m := ?_ }
    · rw [e1, e2]; exact ev
    · simp only [id, List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
      omega

theorem keepT_finite {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (hf : TM2ComputableInPolyTime ea eb f) (h : ∀ k, Finite (hf.tm.Γ k)) :
    ∀ k, Finite ((keepT hf).tm.Γ k) := by
  intro k
  rcases k with k | b
  · exact h k
  · change Finite Bool; infer_instance

end TM2Keep

#print axioms TM2Keep.keepT
