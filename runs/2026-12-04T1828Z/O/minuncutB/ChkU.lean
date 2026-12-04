import Closure.MinUncutBCChkURows

/-!
# The uncut checker: assembly, polynomial time, and the interface `MinUncutBC.ChkU K`

`MinUncutBC.chkU K : MinUncutBC.ChkU K` with `F = UncutModel.F K 1` (`ChkUModel.lean`), machine `UncutCheck.spec K 1`
(`ChkUMachine.lean`, `ChkURows.lean`), time `(2a + 3b + 50)(|u| + 1)³` on every word (`a = K`, `b = 1`).
-/

open StackMachine StackMachines UncutModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UncutCheck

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

theorem main (u : List Bool) : ∃ t ≤ (2 * a + 3 * b + 50) * (u.length + 1) ^ 3,
    Runs (M a b) (.run .rA ![u, [], [], [], [], [], []]) (out a (F a b u)) t := by
  set n := u.length with hn
  have hK : 0 < 2 * a + 3 * b + 50 := by omega
  have hn3 : n * n ≤ (n + 1) ^ 3 := by nlinarith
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
      have hy : y.length ≤ n := by omega
      obtain ⟨t4, ht4, h4⟩ := rows a b y [] y r 0
      simp only [List.replicate_zero, Nat.zero_add] at h4
      set z := (allCnt b y y r).2 with hz
      set T := (allCnt b y y r).1 with hT
      have hzl : z.length ≤ n := le_trans (allCnt_len b y y r) (by omega)
      have hA : T ≤ b * (n * n) := by
        calc T ≤ y.length * (b * y.length) := allCnt_le b y y r
          _ ≤ n * (b * n) := Nat.mul_le_mul hy (Nat.mul_le_mul_left _ hy)
          _ = b * (n * n) := by ring
      have hbn : b * (n * n) ≤ b * (n + 1) ^ 3 := Nat.mul_le_mul_left _ hn3
      have h4' : t4 ≤ n * (3 * n + 3) + 1 :=
        le_trans ht4 (by have := Nat.mul_le_mul hy (show 3 * y.length + 3 ≤ 3 * n + 3 by omega); omega)
      cases hq : rdQ z with
      | none =>
        obtain ⟨t, ht, h5⟩ := rq_none a b y [] (List.replicate T true) z [] hq
        have hv : F a b u = false := by simp [F, hs, hk, ← hz, hq]
        refine ⟨_, ?_, hv ▸ (((h1.trans h2).trans h3).trans h4).trans h5⟩
        simp at ht
        have e : (2 * a + 3 * b + 50) * (n + 1) ^ 3 =
            (2 * a) * (n + 1) ^ 3 + 3 * b * (n + 1) ^ 3 + 50 * (n + 1) ^ 3 := by ring
        have g3 : 2 * y.length + 2 + (y.length + 1) + t3 + (n * (3 * n + 3) + 1) + (2 * n + n + 9)
            ≤ 50 * (n + 1) ^ 3 := by nlinarith
        have h3b : b * (n + 1) ^ 3 ≤ 3 * b * (n + 1) ^ 3 := by rw [mul_assoc 3]; omega
        omega
      | some p =>
        obtain ⟨q, z2⟩ := p
        have hql := rdQ_len z q z2 hq
        have h5 := rq_some a b y [] (List.replicate T true) z q z2 [] hq
        have h6 := mQ_run a b z2 y [] (List.replicate T true) (q.reverse ++ []) []
        simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h5 h6
        obtain ⟨t7, ht7, h7⟩ := pops a b z2 y q T
        have hv : F a b u = verd a q T := by simp [F, hs, hk, ← hz, hq, ← hT]
        refine ⟨_, ?_, hv ▸ (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
        -- arithmetic
        have hq' : q.length ≤ n := by omega
        have hz2 : z2.length ≤ n := by omega
        have h7' : t7 ≤ (n + 1) * (2 * a + 2 * (b * (n * n)) + n + n + 10) + b * (n * n) + 3 * n + 12 :=
          le_trans ht7 (by
            have := Nat.mul_le_mul (show q.length + 1 ≤ n + 1 by omega)
              (show 2 * a + 2 * T + z2.length + y.length + 10 ≤ 2 * a + 2 * (b * (n * n)) + n + n + 10 by omega)
            omega)
        have e : (2 * a + 3 * b + 50) * (n + 1) ^ 3 =
            (2 * a) * (n + 1) ^ 3 + 2 * b * (n + 1) ^ 3 + b * (n + 1) ^ 3 + 50 * (n + 1) ^ 3 := by ring
        have f1 : (n + 1) * (2 * a + 2 * (b * (n * n)) + n + n + 10) =
            2 * a * (n + 1) + 2 * b * (n * n * (n + 1)) + (n + 1) * (2 * n + 10) := by ring
        have g1 : 2 * a * (n + 1) ≤ 2 * a * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
        have g2 : 2 * b * (n * n * (n + 1)) ≤ 2 * b * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
        have g3 : (n + 1) * (2 * n + 10) + n * (3 * n + 3) + 20 * n + 30 ≤ 50 * (n + 1) ^ 3 := by nlinarith
        omega

theorem upd7 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 7) w = ![w, [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd7' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (6 : Fin 7) w = ![[], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- **The uncut checker is a polynomial-time TM2 computation** (time `(2a + 3b + 50)(|u| + 1)³`). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fun u => [F a b u]) :=
  StackMachine.computable (M a b) .rA 0 6 (fun u => [F a b u])
    (Polynomial.C (2 * a + 3 * b + 50) * (Polynomial.X + 1) ^ 3) fun u => by
      obtain ⟨t, ht, h⟩ := main a b u
      refine ⟨t, by simpa using ht, ?_⟩
      rw [upd7, upd7']
      exact h

theorem computable_finite : ∀ k, Finite ((computable a b).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end UncutCheck

namespace MinUncutBC

/-- **The uncut checker, meeting the interface.** -/
noncomputable def chkU (K : ℕ) : ChkU K where
  F := UncutModel.F K 1
  spec := UncutModel.F_spec K
  comp := UncutCheck.computable K 1
  fin := UncutCheck.computable_finite K 1

end MinUncutBC

#print axioms UncutModel.F_spec
#print axioms UncutCheck.computable
#print axioms MinUncutBC.chkU
