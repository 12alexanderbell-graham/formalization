import Closure.MaxCutBChkRows

/-!
# The cut checker: assembly, polynomial time, and the interface `MaxCutB.Chk a b`

`MaxCutB.chk a b : MaxCutB.Chk a b` with `F = CutModel.F a b` (`ChkModel.lean`), machine `CutCheck.spec a b`
(`ChkMachine.lean`, `ChkRows.lean`), time `(2a + 2b + 40)(|u| + 1)³` on every word.
-/

open StackMachine StackMachines CutModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CutCheck

variable (a b : ℕ)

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

theorem cube (n K x : ℕ) (hx : x ≤ K * (n + 1)) : x ≤ K * (n + 1) ^ 3 := by
  have : K * (n + 1) ≤ K * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) (n + 1))
  omega

theorem main (u : List Bool) : ∃ t ≤ (2 * a + 2 * b + 40) * (u.length + 1) ^ 3,
    Runs (M a b) (.run .rA ![u, [], [], [], [], [], []]) (out a (F a b u)) t := by
  set n := u.length with hn
  have hK : 0 < 2 * a + 2 * b + 40 := by omega
  cases hs : spP u with
  | none =>
    obtain ⟨t, ht, h⟩ := p1_none a b u [] hs
    have hv : F a b u = false := by simp [F, hs]
    refine ⟨t, cube n _ t ?_, hv ▸ h⟩
    simp at ht; nlinarith
  | some p =>
    obtain ⟨y, w⟩ := p
    have hl := spP_len u y w hs
    have h1 := p1_some a b u y w [] hs
    have h2 := mS_run a b w (y.reverse ++ []) [] []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
    cases hk : skN w with
    | none =>
      obtain ⟨t, ht, h3⟩ := sk_none a b y y w hk
      have hv : F a b u = false := by simp [F, hs, hk]
      refine ⟨_, cube n _ _ ?_, hv ▸ (h1.trans h2).trans h3⟩
      nlinarith
    | some r =>
      obtain ⟨t3, ht3, h3⟩ := sk_some a b y y w r hk
      have hr := skN_len w r hk
      cases hq : rdQ r with
      | none =>
        obtain ⟨t, ht, h4⟩ := rq_none a b y y r [] hq
        have hv : F a b u = false := by simp [F, hs, hk, hq]
        refine ⟨_, cube n _ _ ?_, hv ▸ ((h1.trans h2).trans h3).trans h4⟩
        simp at ht; nlinarith
      | some p =>
        obtain ⟨q, z⟩ := p
        have hql := rdQ_len r q z hq
        have h4 := rq_some a b y y r q z [] hq
        have h5 := mQ_run a b z y y (q.reverse ++ []) []
        simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h4 h5
        obtain ⟨z', hz', t6, ht6, h6⟩ := rows a b y q y z 0
        simp only [List.replicate_zero, Nat.zero_add] at h6
        have hA := allCnt_le b y y z
        obtain ⟨t7, ht7, h7⟩ := cmp_run a b z' y (allCnt b y y z) q (allCnt b y y z) le_rfl
        have hv : F a b u = cmp a q (allCnt b y y z) := by simp [F, hs, hk, hq]
        refine ⟨_, ?_, hv ▸ (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
        -- arithmetic
        have hy : y.length ≤ n := by omega
        have hq' : q.length ≤ n := by omega
        have hz : z'.length ≤ n := by omega
        have hA' : allCnt b y y z ≤ b * (n * n) := by
          calc allCnt b y y z ≤ y.length * (b * y.length) := hA
            _ ≤ n * (b * n) := Nat.mul_le_mul hy (Nat.mul_le_mul_left _ hy)
            _ = b * (n * n) := by ring
        have h7' : t7 ≤ (n + 1) * (2 * a + 2 * (b * (n * n)) + n + n + 10) :=
          le_trans ht7 (Nat.mul_le_mul (by omega) (by omega))
        have h6' : t6 ≤ n * (3 * n + 3) + 1 :=
          le_trans ht6 (by have := Nat.mul_le_mul hy (show 3 * y.length + 3 ≤ 3 * n + 3 by omega); omega)
        have e : (2 * a + 2 * b + 40) * (n + 1) ^ 3 =
            (2 * a) * (n + 1) ^ 3 + 2 * b * (n + 1) ^ 3 + 40 * (n + 1) ^ 3 := by ring
        have f1 : (n + 1) * (2 * a + 2 * (b * (n * n)) + n + n + 10) =
            2 * a * (n + 1) + 2 * b * (n * n * (n + 1)) + (n + 1) * (2 * n + 10) := by ring
        have g1 : 2 * a * (n + 1) ≤ 2 * a * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
        have g2 : 2 * b * (n * n * (n + 1)) ≤ 2 * b * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
        have g3 : (n + 1) * (2 * n + 10) + n * (3 * n + 3) + 10 * n + 20 ≤ 40 * (n + 1) ^ 3 := by nlinarith
        omega

theorem upd7 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 7) w = ![w, [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd7' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (6 : Fin 7) w = ![[], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- **The cut checker is a polynomial-time TM2 computation** (time `(2a + 2b + 40)(|u| + 1)³`). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fun u => [F a b u]) :=
  StackMachine.computable (M a b) .rA 0 6 (fun u => [F a b u])
    (Polynomial.C (2 * a + 2 * b + 40) * (Polynomial.X + 1) ^ 3) fun u => by
      obtain ⟨t, ht, h⟩ := main a b u
      refine ⟨t, by simpa using ht, ?_⟩
      rw [upd7, upd7']
      exact h

theorem computable_finite : ∀ k, Finite ((computable a b).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end CutCheck

namespace MaxCutB

/-- **The cut checker, meeting the interface.** -/
noncomputable def chk (a b : ℕ) (hb : 0 < b) : Chk a b where
  F := CutModel.F a b
  spec := CutModel.F_spec a b
  comp := CutCheck.computable a b
  fin := CutCheck.computable_finite a b

end MaxCutB

#print axioms CutModel.F_spec
#print axioms CutCheck.computable
#print axioms MaxCutB.chk
