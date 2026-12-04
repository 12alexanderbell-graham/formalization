import Closure.MinUncutB2APopMachine
import Closure.MinUncutB2APopThr
import Closure.TM2Swap
import Closure.TM2Keep
import Closure.TM2Compose

/-!
# The count checker `MinUncutB2A.popChk K : MinUncutB2A.PopChk K` (O155 reader B, `reading_minuncut_2cnf_approx`)

On `enc l ++ [false, false] ++ G.bits` the checker computes

  `PopModel.F K (kf thr (swF u))`:

`TM2Swap.swap` exchanges the two parts (`enc G.bits ++ [false, false] ++ l`), `TM2Keep.keep` of the threshold machine
`MinUncutB2AThr.outF` (`PopThr.lean`, time `50|w| + 41`) replaces `G.bits` by reader B's `encNat G.threshold`, and the
last stage `PopModel.F K` (`PopModel.lean`, machine `PopCheck.spec K`, time `(2K + 50)(|u| + 1)²`) counts the `true`s
of `l` and compares with `K · threshold`. Polynomial on every word (composition by `TM2Compose.Poly'.compPoly`).
-/

open StackMachine StackMachines PopModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PopCheck

variable (a : ℕ)

theorem spP_len : ∀ (u y w : List Bool), spP u = some (y, w) → 2 * y.length + 2 + w.length = u.length
  | true :: x :: r, y, w, h => by
    simp only [spP] at h
    cases hr : spP r with
    | none => rw [hr] at h; simp at h
    | some p =>
      rw [hr] at h
      obtain ⟨y', w'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := spP_len r y' w' hr; simp; omega
  | false :: x :: r, y, w, h => by
    simp only [spP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp; omega
  | [], _, _, h => by simp [spP] at h
  | [true], _, _, h => by simp [spP] at h
  | [false], _, _, h => by simp [spP] at h

theorem main (u : List Bool) : ∃ t ≤ (2 * a + 50) * (u.length + 1) ^ 2,
    Runs (M a) (.run .rA ![u, [], [], [], [], [], []]) (out a (F a u)) t := by
  set n := u.length with hn
  have hsq : (n + 1) ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have g1 : 2 * a * (n + 1) ≤ 2 * a * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
  have e : (2 * a + 50) * (n + 1) ^ 2 = 2 * a * (n + 1) ^ 2 + 50 * (n + 1) ^ 2 := by ring
  cases hs : spP u with
  | none =>
    obtain ⟨t, ht, h⟩ := p1_none a u [] hs
    have hv : F a u = false := by simp [F, hs]
    refine ⟨t, ?_, hv ▸ h⟩
    simp at ht; nlinarith
  | some p =>
    obtain ⟨y, w⟩ := p
    have hl := spP_len u y w hs
    have h1 := p1_some a u y w [] hs
    have h2 := mS_run a w (y.reverse ++ []) []
    have h3 := ct_run a y w 0
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.replicate_zero,
      Nat.zero_add] at h1 h2 h3
    have hc : w.count true ≤ w.length := List.count_le_length
    cases hq : rdN y with
    | none =>
      obtain ⟨t, ht, h4⟩ := rN_none a (List.replicate (2 * w.count true) true) y [] hq
      have hv : F a u = false := by simp [F, hs, hq]
      refine ⟨_, ?_, hv ▸ ((h1.trans h2).trans h3).trans h4⟩
      simp at ht; nlinarith
    | some q =>
      obtain ⟨r, hry, t4, ht4, h4⟩ := rN_some a (List.replicate (2 * w.count true) true) y q [] hq
      have hqy := rdN_len y q hq
      have h5 := mQ_run a [] r [] (List.replicate (2 * w.count true) true) (q.reverse ++ []) []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h4 h5
      obtain ⟨t6, ht6, h6⟩ := pops a [] r q (2 * w.count true)
      have hv : F a u = verd a q (2 * w.count true) := by simp [F, hs, hq]
      refine ⟨_, ?_, hv ▸ ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6⟩
      have hq' : q.length ≤ n := by omega
      have hr' : r.length ≤ n := by omega
      have h6' : t6 ≤ (n + 1) * (2 * a + 2 * (2 * n) + 0 + n + 10) + 2 * n + 0 + n + n + 12 := by
        simp only [List.length_nil, Nat.add_zero] at ht6
        have := Nat.mul_le_mul (show q.length + 1 ≤ n + 1 by omega)
          (show 2 * a + 2 * (2 * w.count true) + r.length + 10 ≤ 2 * a + 2 * (2 * n) + 0 + n + 10 by omega)
        generalize (q.length + 1) * (2 * a + 2 * (2 * w.count true) + r.length + 10) = X at ht6 this
        omega
      have f1 : (n + 1) * (2 * a + 2 * (2 * n) + 0 + n + 10) = 2 * a * (n + 1) + (n + 1) * (5 * n + 10) := by ring
      have g3 : (n + 1) * (5 * n + 10) + 20 * n + 30 ≤ 50 * (n + 1) ^ 2 := by nlinarith
      omega

theorem upd7 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 7) w = ![w, [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd7' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (6 : Fin 7) w = ![[], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- **The last stage is a polynomial-time TM2 computation** (time `(2a + 50)(|u| + 1)²`). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fun u => [F a u]) :=
  StackMachine.computable (M a) .rA 0 6 (fun u => [F a u])
    (Polynomial.C (2 * a + 50) * (Polynomial.X + 1) ^ 2) fun u => by
      obtain ⟨t, ht, h⟩ := main a u
      refine ⟨t, by simpa using ht, ?_⟩
      rw [upd7, upd7']
      exact h

theorem computable_finite : ∀ k, Finite ((computable a).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end PopCheck

namespace MinUncutB2A

open Turing

theorem compPoly_fin {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g)
    (h1 : ∀ k, Finite (hf.tm.Γ k)) (h2 : ∀ k, Finite (hg.tm.Γ k)) :
    ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-- The count checker's function: swap, threshold of the second part, last stage. -/
noncomputable def popF (K : ℕ) (u : List Bool) : Bool :=
  PopModel.F K (TM2Keep.kf MinUncutB2AThr.outF (TM2Swap.swF u))

theorem popF_spec (K : ℕ) (l : List Bool) (G : OAI.MinUncut.Output) :
    popF K (TM2Keep.enc l ++ [false, false] ++ G.bits) = decide (l.count true ≤ K * G.threshold) := by
  rw [popF, TM2Swap.swF_enc, TM2Keep.kf_enc, MinUncutB2AThr.thr_spec, PopModel.F_spec]

noncomputable def popM (K : ℕ) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (fun u => [popF K u]) :=
  TM2Compose.Poly'.compPoly TM2Swap.swap
    (TM2Compose.Poly'.compPoly (TM2Keep.keep MinUncutB2AThr.computable) (PopCheck.computable K))

theorem popM_finite (K : ℕ) : ∀ k, Finite ((popM K).tm.Γ k) :=
  compPoly_fin _ _ TM2Swap.swap_finite
    (compPoly_fin _ _ (TM2Keep.keep_finite _ MinUncutB2AThr.computable_finite) (PopCheck.computable_finite K))

/-- **The count checker, meeting the interface.** -/
noncomputable def popChk (K : ℕ) : PopChk K where
  F := popF K
  spec := popF_spec K
  comp := popM K
  fin := popM_finite K

end MinUncutB2A

#print axioms PopModel.F_spec
#print axioms MinUncutB2AThr.thr_spec
#print axioms PopCheck.computable
#print axioms MinUncutB2A.popChk
