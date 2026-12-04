import Closure.VCBConvMachine

/-!
# O155 reader B, `reading_vc_gap` converter: halting within `50 (|w| + 1)³` steps on every word

Potential `Φ = Σ + 15 + H q S` (running states other than the drain), `Σ` the total length of stacks `0 … 13`;
`Φ (dr j) = Σ + 14 - j`, `Φ fl = Σ`. With `T` the total length of the stacks `0 … 7, 11, 12` (never increases)
and `τ = T + 1`:
* input states: `H = 21 τ² T + 10 |S0| + 2 |S2| + 3 |S3| + 3 |S12| + offset`;
* row record (`rowS`, `aM`, `aD`): `H = 21 τ² (|Rp| + |Dn|)`;
* column cycle: `H = 21 τ² (|Rp| + |Dn|) + 20 τ |Rp| + 3 |Dn| + 3 (|A| + |A2|) + local`;
* row end (`rowE`, `cA`): `H = 21 τ² (|Rp| + |Dn|) + 3 |Dn| + 3 (|A| + |A2|) + offset`.
Each step decreases `Φ`; the one step that needs more than the step itself (the end of a column's frame, which
starts a whole key build and scan) uses the invariant `Inv` (`|B| ≤ |Dn|`, `K`, `Kt` empty there).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace StackMachine

variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type}

/-- **Halting by a potential that decreases on configurations satisfying an invariant.** -/
theorem halts_of_potential_inv (M : Spec K Q) (I : Cfg K Q → Prop)
    (hI : ∀ c c', I c → step M c = some c' → I c') (Φ : Q → (K → List Bool) → ℕ)
    (hdec : ∀ q S q' S', I (.run q S) → step M (.run q S) = some (.run q' S') → Φ q' S' < Φ q S) :
    ∀ q S, I (.run q S) → ∃ t ≤ Φ q S + 1, ∃ S', Runs M (.run q S) (.done S') t := by
  intro q S hq
  induction h : Φ q S using Nat.strong_induction_on generalizing q S with
  | _ m ih =>
    rcases hs : step M (.run q S) with _ | c
    · simp [step] at hs
    · rcases c with ⟨q', S'⟩ | S'
      · have hlt := hdec q S q' S' hq hs
        obtain ⟨t, ht, S'', hr⟩ := ih _ (h ▸ hlt) q' S' (hI _ _ hq hs) rfl
        exact ⟨1 + t, by omega, S'', (Runs.single hs).trans hr⟩
      · exact ⟨1, by omega, S', Runs.single hs⟩

end StackMachine

namespace VCBConv

abbrev ln (S : Fin 15 → List Bool) (k : Fin 15) : ℕ := (S k).length

def Sg (S : Fin 15 → List Bool) : ℕ :=
  ln S 0 + ln S 1 + ln S 2 + ln S 3 + ln S 4 + ln S 5 + ln S 6 + ln S 7 + ln S 8 + ln S 9 + ln S 10 +
    ln S 11 + ln S 12 + ln S 13

def TT (S : Fin 15 → List Bool) : ℕ :=
  ln S 0 + ln S 1 + ln S 2 + ln S 3 + ln S 4 + ln S 5 + ln S 6 + ln S 7 + ln S 11 + ln S 12

/-- The row and column terms, with `t` standing for `TT S` (`Ψ` is monotone in `t`, and `TT` never increases). -/
def RW (S : Fin 15 → List Bool) (t : ℕ) : ℕ := 21 * (t + 1) * (t + 1) * (ln S 4 + ln S 5)
def CW (S : Fin 15 → List Bool) (t : ℕ) : ℕ := 20 * (t + 1) * ln S 4
def EW (S : Fin 15 → List Bool) : ℕ := 3 * ln S 5 + 3 * (ln S 6 + ln S 7)
def SW (S : Fin 15 → List Bool) : ℕ := 10 * ln S 11 + 2 * ln S 12 + 2 * ln S 9 + 4 * ln S 10
def IW (S : Fin 15 → List Bool) (t : ℕ) : ℕ :=
  21 * (t + 1) * (t + 1) * TT S + 10 * ln S 0 + 2 * ln S 2 + 3 * ln S 3 + 3 * ln S 12

def H (t : ℕ) : VQ → (Fin 15 → List Bool) → ℕ
  | .hM, S => IW S t + 3
  | .hD, S => IW S t + 3
  | .nMv, S => IW S t + 2
  | .rS, S => IW S t + 1
  | .rN, S => IW S t
  | .rM _ _, S => IW S t + 3
  | .rD _ _, S => IW S t + 4
  | .rC _ _ _, S => IW S t + 6
  | .rCe _, S => IW S t + 5
  | .rE _, S => IW S t + 2
  | .rR _, S => IW S t + 1
  | .sM, S => IW S t
  | .sD, S => IW S t
  | .eMv, S => IW S t + 3
  | .eMv2, S => IW S t + 2
  | .rRp, S => IW S t + 1
  | .rowS, S => RW S t
  | .aM, S => RW S t
  | .aD, S => RW S t
  | .colS, S => RW S t + CW S t + EW S + 3
  | .bM, S => RW S t + CW S t + EW S + 3
  | .bD, S => RW S t + CW S t + EW S + 3
  | .kB, S => RW S t + CW S t + EW S + 3 * ln S 8 + 6 * ln S 6 + 2 * ln S 7 + SW S + 12
  | .kA, S => RW S t + CW S t + EW S + 6 * ln S 6 + 2 * ln S 7 + SW S + 11
  | .kA2, S => RW S t + CW S t + EW S + 2 * ln S 7 + SW S + 10
  | .sc _ _ _ _, S => RW S t + CW S t + EW S + SW S + 9
  | .sk _ _ _ _ _, S => RW S t + CW S t + EW S + SW S + 13
  | .rk _, S => RW S t + CW S t + EW S + SW S + 10
  | .scE _, S => RW S t + CW S t + EW S + 2 * ln S 12 + 2 * ln S 9 + 2 * ln S 10 + 7
  | .cK _, S => RW S t + CW S t + EW S + 2 * ln S 9 + 2 * ln S 10 + 6
  | .cKt _, S => RW S t + CW S t + EW S + 2 * ln S 10 + 5
  | .rowE, S => RW S t + EW S + 2
  | .cA, S => RW S t + EW S + 1
  | .dr _, _ => 0
  | .fl, _ => 0

def Ψ (t : ℕ) : VQ → (Fin 15 → List Bool) → ℕ
  | .dr j, S => Sg S + (14 - j.val)
  | .fl, S => Sg S
  | q, S => Sg S + 15 + H t q S

def Φ (q : VQ) (S : Fin 15 → List Bool) : ℕ := Ψ (TT S) q S

def Z (S : Fin 15 → List Bool) : Prop := S 8 = [] ∧ S 9 = [] ∧ S 10 = []

def InvQ : VQ → (Fin 15 → List Bool) → Prop
  | .bM, S => ln S 8 ≤ ln S 5 ∧ S 9 = [] ∧ S 10 = []
  | .bD, S => ln S 8 ≤ ln S 5 ∧ S 9 = [] ∧ S 10 = []
  | .kB, _ => True
  | .kA, S => S 8 = []
  | .kA2, S => S 8 = []
  | .sc _ _ _ _, S => S 8 = []
  | .sk _ _ _ _ _, S => S 8 = []
  | .rk _, S => S 8 = []
  | .scE _, S => S 8 = []
  | .cK _, S => S 8 = []
  | .cKt _, S => S 8 = [] ∧ S 9 = []
  | .dr _, _ => True
  | .fl, _ => True
  | .hM, S => Z S
  | .hD, S => Z S
  | .nMv, S => Z S
  | .rS, S => Z S
  | .rN, S => Z S
  | .rM _ _, S => Z S
  | .rD _ _, S => Z S
  | .rC _ _ _, S => Z S
  | .rCe _, S => Z S
  | .rE _, S => Z S
  | .rR _, S => Z S
  | .sM, S => Z S
  | .sD, S => Z S
  | .eMv, S => Z S
  | .eMv2, S => Z S
  | .rRp, S => Z S
  | .rowS, S => Z S
  | .aM, S => Z S
  | .aD, S => Z S
  | .colS, S => Z S
  | .rowE, S => Z S
  | .cA, S => Z S

def Inv : Cfg (Fin 15) VQ → Prop
  | .run q S => InvQ q S
  | .done _ => True

end VCBConv
