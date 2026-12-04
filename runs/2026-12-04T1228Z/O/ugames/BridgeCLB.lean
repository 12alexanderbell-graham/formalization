import Closure.UGamesBridgeCL

/-!
# O155 reader B: `BridgeB_cookLevin` of `ClosureOptimalMaxCut` from Cook–Levin in reader B's model

As `UGamesBridgeCL.bridgeA`, for reader B (pair code `x.flatMap (fun b => [b, b]) ++ [true, false] ++ c`,
`PEqNP` as `∀ L, InNP L ↔ InP L`). The projection is a four-state transducer.
-/

open Turing StackMachines

namespace UGamesBridgeCLB

/-- `0` at a pair boundary, `1` / `2` after a first bit `false` / `true`, `3` after the end marker. -/
def δq : Fin 4 → Bool → Fin 4 × List Bool
  | 0, false => (1, [])
  | 0, true => (2, [])
  | 1, false => (0, [false])
  | 1, true => (3, [])
  | 2, true => (0, [true])
  | 2, false => (3, [])
  | 3, _ => (3, [])

def finq : Fin 4 → List Bool := fun _ => []

theorem runT_done : ∀ c : List Bool, runT δq finq 3 c = []
  | [] => rfl
  | b :: c => by simp [runT, δq, runT_done c]

theorem runT_flag (c : List Bool) : ∀ x : List Bool,
    runT δq finq 0 (x.flatMap (fun b => [b, b]) ++ true :: false :: c) = x
  | [] => by simp [runT, δq, runT_done]
  | a :: x => by cases a <;> simp [runT, δq, runT_flag c x]

theorem runT_pair (c x : List Bool) : runT δq finq 0 (ReaderB.encPair (x, c)) = x := by
  have h : ReaderB.encPair (x, c) = x.flatMap (fun b => [b, b]) ++ true :: false :: c := by
    simp [ReaderB.encPair]
  rw [h, runT_flag]

noncomputable def proj : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (runT δq finq 0) :=
  transducer δq finq 0 1 (fun q b => by fin_cases q <;> cases b <;> simp [δq])
    (fun q => by simp [finq])

/-- **`BridgeB_cookLevin`, from Cook–Levin in reader B's model.** -/
theorem bridgeB
    (hCL : ∀ L : List Bool → Prop, ReaderB.InNP L →
      ∃ (r : List Bool → List Bool)
        (c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
        (∀ k, Finite (c.tm.Γ k)) ∧ ∀ x, L x ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x)) :
    ReaderB.InP OAI.OptimalMaxCut.binary3SAT → ReaderB.PEqNP := by
  rintro ⟨d, ⟨hd, hdfin⟩, hdL⟩ L
  constructor
  · intro hL
    obtain ⟨r, c, hcfin, hr⟩ := hCL L hL
    refine ⟨d ∘ r, ⟨TM2Compose.Poly'.compPoly c hd,
      UGamesBridgeCL.compPoly_finite c hd hcfin hdfin⟩, fun x => ?_⟩
    rw [hr x, ← SameSAT.binary3SAT_iff_language]
    exact hdL (r x)
  · rintro ⟨e, ⟨he, hefin⟩, heL⟩
    refine ⟨fun p => e p.1, 0, ⟨UGamesBridgeCL.ofWordIn (TM2Compose.Poly'.compPoly proj he)
      (fun p => by obtain ⟨x, c⟩ := p; simp only [Function.comp]; rw [runT_pair]), ?_⟩, fun x => ?_⟩
    · exact UGamesBridgeCL.compPoly_finite proj he (fun _ => by change Finite Bool; infer_instance) hefin
    · rw [heL x]
      exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩

end UGamesBridgeCLB

#print axioms UGamesBridgeCLB.bridgeB
