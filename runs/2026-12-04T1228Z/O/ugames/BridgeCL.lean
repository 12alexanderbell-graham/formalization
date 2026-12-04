import Readings.ugames
import Closure.StackMachines
import Closure.TM2Compose
import Closure.TM2Transducer
import Closure.SameSAT

/-!
# O155 reader A: "binary 3SAT in P gives P = NP" from Cook–Levin (`BridgeA_cookLevin` of `ClosureOptimalMaxCut`)

`ClosureOptimalMaxCut` left reader A's "an α-approximation in polynomial time implies P = NP" open modulo
`BridgeA_cookLevin : ReaderA.InP {w | OptimalMaxCut.binary3SAT w} → ReaderA.PEqNP`. Both inclusions:

* `NP ⊆ P`: Cook–Levin in reader A's model to the Unique Games challenge's 3SAT (`UGamesNP.cookLevin_A`, taken here
  as the hypothesis `hCL`, exactly its type), the same language as the Max-Cut challenge's (`SameSAT`), then the
  3SAT decider: `compPoly`.
* `P ⊆ NP`: the verifier ignores the certificate: `proj` (a three-state transducer) recovers `x` from reader A's
  `encBoolPair (x, c)`, then the decider.

`bridgeA` is stated with `hCL` so it compiles without OpenAI's library; `BridgeA_cookLevin` itself is
`bridgeA UGamesNP.cookLevin_A` (binding module, replay).
-/

open Turing StackMachines

namespace UGamesBridgeCL

/-- Projection transducer: `0` reading a flag, `1` after a `true` flag, `2` after the end marker. -/
def δp : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, b => (0, [b])
  | 2, _ => (2, [])

def finp : Fin 3 → List Bool
  | 1 => [false]
  | _ => []

theorem runT_done : ∀ c : List Bool, runT δp finp 2 c = []
  | [] => rfl
  | b :: c => by simp [runT, δp, runT_done c]

theorem runT_flag (c : List Bool) : ∀ x : List Bool,
    runT δp finp 0 (x.flatMap (fun a => [true, a]) ++ false :: c) = x
  | [] => by simp [runT, δp, runT_done]
  | a :: x => by simp [runT, δp, runT_flag c x]

theorem runT_pair (c x : List Bool) : runT δp finp 0 (ReaderA.encBoolPair (x, c)) = x := by
  have h : ReaderA.encBoolPair (x, c) = x.flatMap (fun a => [true, a]) ++ false :: c := by
    simp [ReaderA.encBoolPair, ReaderA.encList, ReaderA.encBool]
  rw [h, runT_flag]

/-- The projection `encBoolPair (x, c) ↦ x`, in polynomial time. -/
noncomputable def proj : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (runT δp finp 0) :=
  transducer δp finp 0 1 (fun q b => by fin_cases q <;> cases b <;> simp [δp])
    (fun q => by fin_cases q <;> simp [finp])

theorem compPoly_finite {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-- Re-encode the input of a machine whose input encoding is the identity. -/
noncomputable def ofWordIn {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {G : List Bool → β} (h : TM2ComputableInPolyTime (id : List Bool → List Bool) eb G)
    (hF : ∀ a, G (ea a) = f a) : TM2ComputableInPolyTime ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun (ea a)
    simp only [id] at this
    rw [hF] at this
    exact this

theorem ofWord_finite {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {F : List Bool → List Bool} (h : TM2ComputableInPolyTime (id : List Bool → List Bool) id F)
    (hF : ∀ a, F (ea a) = eb (f a)) (hfin : ∀ k, Finite (h.tm.Γ k)) :
    ∀ k, Finite ((TM2Transducer.ofWord h hF).tm.Γ k) := hfin

/-- **`BridgeA_cookLevin`, from Cook–Levin in reader A's model.** -/
theorem bridgeA
    (hCL : ∀ L : Set (List Bool), ReaderA.InNP L →
      ∃ (r : List Bool → List Bool)
        (c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
        (∀ k, Finite (c.tm.Γ k)) ∧ ∀ x, x ∈ L ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x)) :
    ReaderA.InP {w | OAI.OptimalMaxCut.binary3SAT w} → ReaderA.PEqNP := by
  rintro ⟨d, ⟨hd, hdfin⟩, hdL⟩
  ext L
  simp only [ReaderA.ClassP, ReaderA.ClassNP, Set.mem_ofPred_eq]
  constructor
  · -- P ⊆ NP: the verifier ignores the certificate
    rintro ⟨e, ⟨he, hefin⟩, heL⟩
    refine ⟨0, fun p => e p.1, ⟨ofWordIn (TM2Compose.Poly'.compPoly proj he)
      (fun p => by obtain ⟨x, c⟩ := p; simp only [Function.comp]; rw [runT_pair]), ?_⟩, fun x => ?_⟩
    · exact compPoly_finite proj he (fun _ => by change Finite Bool; infer_instance) hefin
    · rw [heL x]
      exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩
  · -- NP ⊆ P: Cook–Levin, then the 3SAT decider
    intro hL
    obtain ⟨r, c, hcfin, hr⟩ := hCL L hL
    refine ⟨d ∘ r, ⟨TM2Compose.Poly'.compPoly c hd, compPoly_finite c hd hcfin hdfin⟩, fun x => ?_⟩
    rw [hr x, ← SameSAT.binary3SAT_iff_language]
    exact hdL (r x)

end UGamesBridgeCL

#print axioms UGamesBridgeCL.bridgeA
