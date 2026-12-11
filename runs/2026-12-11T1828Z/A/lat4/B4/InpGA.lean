import Machine4.InpB7
import Fwd4.Gap

/-!
# Writer W4, part A: the translator `R3` and the transfer of runs (run 2026-12-11T1828Z)

`R3` is run 0828Z's translator `Machine4.InpB.R` (writer IB) with one change: the state `nb nK` (where `R` starts
parsing the second header number `k`) jumps to `ri rd` (where `R` parses `d0`). On reader B's Corollary 1.4 word
`encGap [n] [d0] B` the run of `R3` decodes the bits, parses `n` (its bits onto `NB`), jumps, parses `d0`, converts
`n` to unary, reads the matrix row by row and writes `true`, the matrix and `d0` (Anthropic's string of `(B, d0)`).

Runs of `R` transfer to runs of `R3` (`transfer`) when they do not step from `nb nK`: we use a phase
(`ph`: 0 before `nb nK`, 1 at `nb nK`, 2 after) that never decreases along `R`.
-/

noncomputable section

namespace B4
namespace InpG

open Machine4 Machine4.Spec Machine4.InpB

/-! ## Transfer of runs between two machines that agree outside one phase -/

section transfer

variable {K Q Γ : Type} [DecidableEq K]

theorem step_eq_of {M M' : Spec K Q Γ} {q : Q} (h1 : M.rd q = M'.rd q) (h2 : M.δ q = M'.δ q)
    (S : K → List Γ) : M.step (.run q S) = M'.step (.run q S) := by
  simp only [step, popS, h1, h2]

theorem step_run_δ {M : Spec K Q Γ} {q q1 : Q} {S S1 : K → List Γ} (h : M.step (.run q S) = some (.run q1 S1)) :
    ∃ o pu, M.δ q o = some (q1, pu) := by
  simp only [step, Option.some.injEq] at h
  rcases hd : M.δ q (M.popS q S).1 with _ | ⟨q', pu⟩
  · rw [hd] at h; cases h
  · rw [hd] at h; cases h; exact ⟨_, _, hd⟩

variable (ph : Q → ℕ)

theorem runs_mono {M : Spec K Q Γ} (hmono : ∀ q o q' pu, M.δ q o = some (q', pu) → ph q ≤ ph q') :
    ∀ (t : ℕ) (q : Q) (S : K → List Γ) (q' : Q) (S' : K → List Γ), M.Runs (.run q S) (.run q' S') t →
      ph q ≤ ph q'
  | 0, q, S, q', S', h => by
    unfold Runs at h; simp only [Function.iterate_zero, id, Option.some.injEq] at h
    cases h; exact le_rfl
  | t + 1, q, S, q', S', h => by
    obtain ⟨c1, e1, h1⟩ := h.succ
    cases c1 with
    | done S1 => obtain ⟨-, e⟩ := h1.from_done; cases e
    | run q1 S1 =>
      obtain ⟨o, pu, hd⟩ := step_run_δ e1
      exact (hmono _ _ _ _ hd).trans (runs_mono hmono t q1 S1 q' S' h1)

/-- Runs of `M` are runs of `M'` if they start after phase `b`, or end in a phase `≤ b`, when `M` and `M'` agree
outside phase `b`, the phase never decreases along `M`, and `M` leaves phase `b` at once. -/
theorem transfer {M M' : Spec K Q Γ} (b : ℕ)
    (hmono : ∀ q o q' pu, M.δ q o = some (q', pu) → ph q ≤ ph q')
    (hb : ∀ q o q' pu, ph q = b → M.δ q o = some (q', pu) → b < ph q')
    (hag : ∀ q, ph q ≠ b → M.rd q = M'.rd q ∧ M.δ q = M'.δ q) :
    ∀ (t : ℕ) (q : Q) (S : K → List Γ) (c : Cfg K Q Γ), M.Runs (.run q S) c t →
      (b < ph q ∨ ∃ q' S', c = .run q' S' ∧ ph q' ≤ b) → M'.Runs (.run q S) c t
  | 0, q, S, c, h, _ => h
  | t + 1, q, S, c, h, hc => by
    obtain ⟨c1, e1, h1⟩ := h.succ
    have hq : ph q ≠ b := by
      rcases hc with hc | ⟨q', S', rfl, hq'⟩
      · omega
      · intro hqb
        cases c1 with
        | done S1 => obtain ⟨-, e⟩ := h1.from_done; cases e
        | run q1 S1 =>
          obtain ⟨o, pu, hd⟩ := step_run_δ e1
          have := hb _ _ _ _ hqb hd
          have := runs_mono ph hmono t q1 S1 q' S' h1
          omega
    obtain ⟨a1, a2⟩ := hag q hq
    have e1' : M'.step (.run q S) = some c1 := by rw [← step_eq_of a1 a2]; exact e1
    cases c1 with
    | done S1 =>
      obtain ⟨rfl, rfl⟩ := h1.from_done
      exact Runs.single e1'
    | run q1 S1 =>
      obtain ⟨o, pu, hd⟩ := step_run_δ e1
      have hm := hmono _ _ _ _ hd
      refine ((Runs.single e1').trans (transfer b hmono hb hag t q1 S1 c h1 ?_)).cast (by ring)
      rcases hc with hc | hc
      · left; omega
      · right; exact hc

end transfer

/-! ## The phase of `R`'s states -/

/-- The states before `nb nK`: decoding and parsing `n`. -/
def isA : St → Bool
  | .dA | .dB _ | .dC _ _ | .mv => true
  | .nb c | .z0 c | .z1 c => decide (c = .nN)
  | _ => false

def ph (q : St) : ℕ := if isA q = true then 0 else if q = .nb .nK then 1 else 2

theorem ph_le (q : St) : ph q ≤ 2 := by unfold ph; split_ifs <;> omega

theorem ph_one {q : St} (h : ph q = 1) : q = .nb .nK := by
  unfold ph at h; split_ifs at h with h1 h2 <;> first | exact h2 | omega

theorem ph_nbK : ph (.nb .nK) = 1 := by decide

theorem δR_mono (q : St) (o : Option Sym) (q' : St) (pu : Stk → List Sym) (h : δR q o = some (q', pu)) :
    ph q ≤ ph q' := by
  unfold δR at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;>
    first
    | decide
    | (rename_i c; revert c; decide)
    | (rename_i r; revert r; decide)
    | (rename_i r s; revert r s; decide)
    | (rename_i j; revert j; decide)
    | (rename_i w; revert w; decide)
    | (rename_i j x; revert j x; decide)
    | (rename_i c x; revert c x; decide)
    | (rename_i w x; revert w x; decide)
    | (rename_i x y z; revert x y z; decide)

theorem δR_b (q : St) (o : Option Sym) (q' : St) (pu : Stk → List Sym) (hq : ph q = 1)
    (h : δR q o = some (q', pu)) : 1 < ph q' := by
  rw [ph_one hq] at h
  simp only [δR, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  decide

/-! ## The translator `R3` -/

def δ3 (q : St) (o : Option Sym) : Option (St × (Stk → List Sym)) :=
  if q = .nb .nK then some (.ri .rd, pp []) else δR q o

/-- The translator for Corollary 1.4's word (without its clock). -/
def R3 : Spec Stk St Sym := ⟨rdR, δ3⟩

theorem R_R3_agree (q : St) (hq : ph q ≠ 1) : R.rd q = R3.rd q ∧ R.δ q = R3.δ q := by
  refine ⟨rfl, ?_⟩
  funext o
  have : q ≠ .nb .nK := fun e => hq (e ▸ ph_nbK)
  show δR q o = δ3 q o
  simp [δ3, this]

/-- Runs of `R` that start after `nb nK`, or end at or before it, are runs of `R3`. -/
theorem R_to_R3 (t : ℕ) (q : St) (S : Stk → List Sym) (c : Cfg Stk St Sym) (h : R.Runs (.run q S) c t)
    (hc : 1 < ph q ∨ ∃ q' S', c = .run q' S' ∧ ph q' ≤ 1) : R3.Runs (.run q S) c t :=
  transfer ph 1 (fun q o q' pu hd => δR_mono q o q' pu hd) (fun q o q' pu hq hd => δR_b q o q' pu hq hd)
    R_R3_agree t q S c h hc

theorem R3_rd (q : St) : R3.rd q ≠ some .clk := R_rd q

theorem δ3_push (q : St) (o : Option Sym) (q' : St) (pu : Stk → List Sym) (h : δ3 q o = some (q', pu)) :
    pu .clk = [] ∧ ∀ x ∈ pu .out, ∃ b, x = Sym.b b := by
  unfold δ3 at h
  split_ifs at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, fun x hx => by simp [pp] at hx⟩
  · exact δR_push q o q' pu h

theorem R3_pu (q : St) (o : Option Sym) (q' : St) (pu : Stk → List Sym) (h : R3.δ q o = some (q', pu)) :
    pu .clk = [] := (δ3_push q o q' pu h).1

end InpG
end B4
