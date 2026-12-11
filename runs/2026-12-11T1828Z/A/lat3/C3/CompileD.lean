import C3.CompileC

/-! # X1, part D: simulation of `TM2` statements and of `TM2` runs

`sim_stmt`: from label `run q v` and the stacks encoding `S` (input, output, scratch stacks empty), the compiled
program reaches `labOf (stepAux q v S)` with the stacks encoding `(stepAux q v S).stk` within
`(2 W + 3) · ssize q` steps, keeping the invariant `Inv` (every symbol is in `symP`). `sim_run`: `j` steps of the
`TM2` machine are simulated within `j · (2 W + 3) · D` steps, `D` the largest statement size. -/

namespace C3

open Classical Turing

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (tm : FinTM2)

/-- The label of a `TM2` configuration. -/
def labOf : TM2.Cfg tm.Γ tm.Λ tm.σ → Lab tm
  | ⟨some l, v, _⟩ => .run ⟨tm.m l, mem_m l⟩ v
  | ⟨none, _, _⟩ => .postC (clamp tm 0)

/-- Every symbol on the stacks is one of `symP`. -/
def Inv (S : ∀ k, List (tm.Γ k)) : Prop := ∀ k, ∀ γ ∈ S k, (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ symP tm

def ssize : St tm → ℕ
  | .push _ _ q => ssize q + 1
  | .peek _ _ q => ssize q + 1
  | .pop _ _ q => ssize q + 1
  | .load _ q => ssize q + 1
  | .branch _ q₁ q₂ => ssize q₁ + ssize q₂ + 1
  | .goto _ => 1
  | .halt => 1

/-- The largest statement size. -/
def dmax : ℕ := Finset.univ.sup fun l => ssize tm (tm.m l)

variable {tm} {inA : tm.Γ tm.k₀ ≃ Bool} {outA : tm.Γ tm.k₁ ≃ Bool}

local notation "PP" => astep (prog tm inA outA)

theorem inv_update {S : ∀ k, List (tm.Γ k)} (hS : Inv tm S) {k : tm.K} {l : List (tm.Γ k)}
    (hl : ∀ γ ∈ l, (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ symP tm) : Inv tm (Function.update S k l) := by
  intro k' γ hγ
  by_cases h : k' = k
  · subst h; simp only [Function.update_self] at hγ; exact hl γ hγ
  · rw [Function.update_of_ne h] at hγ; exact hS k' γ hγ

theorem bnd {B s a : ℕ} (h : a ≤ B) : a + B * s ≤ B * (s + 1) := by
  rw [Nat.mul_succ]; omega

theorem sim_stmt (q : St tm) : ∀ (hq : q ∈ allSt tm) (v : tm.σ) (S : ∀ k, List (tm.Γ k)), Inv tm S →
    Inv tm (TM2.stepAux q v S).stk ∧
    Reach PP ⟨.run ⟨q, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
      ⟨labOf tm (TM2.stepAux q v S), mkStk [] [] [] (encS tm (TM2.stepAux q v S).stk)⟩
      ((2 * W tm + 3) * ssize tm q) := by
  induction q with
  | push k f q' ih =>
    intro hq v S hS
    rw [TM2.stepAux.eq_1]
    have hsym := mem_symP_push hq v
    have hS' : Inv tm (Function.update S k (f v :: S k)) := inv_update hS (by
      intro γ hγ
      rcases List.mem_cons.1 hγ with rfl | hγ
      · exact hsym
      · exact hS k γ hγ)
    obtain ⟨hI, hR⟩ := ih (mem_push hq) v _ hS'
    refine ⟨hI, ?_⟩
    have hi := idx_lt hsym
    have h1 : Reach PP ⟨.run ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
        ⟨.pushF k (clamp tm (idx tm ⟨k, f v⟩)) (.run ⟨q', mem_push hq⟩ v), mkStk [] [] [] (encS tm S)⟩ 1 :=
      Reach.step (nop_step rfl _ _ _)
    have h2 := pushF_run (inA := inA) (outA := outA) k _ hi.le (.run ⟨q', mem_push hq⟩ v) [] [] [] (encS tm S)
    have e2 : Function.update (encS tm S) k (List.replicate (idx tm ⟨k, f v⟩) true ++ false :: encS tm S k) =
        encS tm (Function.update S k (f v :: S k)) := by
      rw [encS_update, enc_cons]; rfl
    rw [e2] at h2
    refine ((h1.trans h2).trans hR).mono ?_
    have := bnd (B := 2 * W tm + 3) (s := ssize tm q') (a := 1 + (idx tm ⟨k, f v⟩ + 1)) (by omega)
    simpa [ssize] using this
  | peek k f q' ih =>
    intro hq v S hS
    rw [TM2.stepAux.eq_2]
    have h1 : Reach PP ⟨.run ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
        ⟨.read (clamp tm 0) ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩ 1 := Reach.step (nop_step rfl _ _ _)
    rcases hSk : S k with _ | ⟨γ, rest⟩
    · obtain ⟨hI, hR⟩ := ih (mem_peek hq) (f v none) S hS
      refine ⟨hI, ?_⟩
      have h2 : Reach PP ⟨.read (clamp tm 0) ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
          ⟨.run ⟨q', mem_peek hq⟩ (f v none), mkStk [] [] [] (encS tm S)⟩ 1 :=
        Reach.step (astep_pop_nil rfl (by simp [mkStk, encS, hSk, enc_nil]))
      refine ((h1.trans h2).trans hR).mono ?_
      have := bnd (B := 2 * W tm + 3) (s := ssize tm q') (a := 1 + 1) (by omega)
      simpa [ssize] using this
    · simp only [List.head?_cons]
      obtain ⟨hI, hR⟩ := ih (mem_peek hq) (f v (some γ)) S hS
      refine ⟨hI, ?_⟩
      have hγ : (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ symP tm := hS k γ (by simp [hSk])
      have hi := idx_lt hγ
      have hT : encS tm S k = List.replicate (idx tm ⟨k, γ⟩) true ++ false :: enc tm k rest := by
        simp [encS, hSk, enc_cons]
      have h2 := peek_run (inA := inA) (outA := outA) hq v _ hi.le [] [] [] (encS tm S) _ hT
      have h3 := pushF_run (inA := inA) (outA := outA) k _ hi.le
        (.run ⟨q', mem_peek hq⟩ (f v (dec tm k (idx tm ⟨k, γ⟩)))) [] [] []
        (Function.update (encS tm S) k (enc tm k rest))
      have e3 : Function.update (Function.update (encS tm S) k (enc tm k rest)) k
          (List.replicate (idx tm ⟨k, γ⟩) true ++ false ::
            Function.update (encS tm S) k (enc tm k rest) k) = encS tm S := by
        rw [Function.update_idem, Function.update_self, ← hT, Function.update_eq_self]
      rw [e3] at h3
      rw [dec_idx hγ] at h2 h3
      refine (((h1.trans h2).trans h3).trans hR).mono ?_
      have := bnd (B := 2 * W tm + 3) (s := ssize tm q') (a := 1 + (idx tm ⟨k, γ⟩ + 1) +
        (idx tm ⟨k, γ⟩ + 1)) (by omega)
      simpa [ssize] using this
  | pop k f q' ih =>
    intro hq v S hS
    rw [TM2.stepAux.eq_3]
    have h1 : Reach PP ⟨.run ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
        ⟨.read (clamp tm 0) ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩ 1 := Reach.step (nop_step rfl _ _ _)
    rcases hSk : S k with _ | ⟨γ, rest⟩
    · have hS' : Inv tm (Function.update S k []) := inv_update hS (by simp)
      obtain ⟨hI, hR⟩ := ih (mem_pop hq) (f v none) _ hS'
      refine ⟨by simpa using hI, ?_⟩
      have e : encS tm (Function.update S k []) = encS tm S := by
        rw [encS_update, enc_nil, Function.update_eq_self_iff]; simp [encS, hSk, enc_nil]
      rw [e] at hR
      have h2 : Reach PP ⟨.read (clamp tm 0) ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
          ⟨.run ⟨q', mem_pop hq⟩ (f v none), mkStk [] [] [] (encS tm S)⟩ 1 :=
        Reach.step (astep_pop_nil rfl (by simp [mkStk, encS, hSk, enc_nil]))
      refine ((h1.trans h2).trans (by simpa using hR)).mono ?_
      have := bnd (B := 2 * W tm + 3) (s := ssize tm q') (a := 1 + 1) (by omega)
      simpa [ssize] using this
    · have hγ : (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ symP tm := hS k γ (by simp [hSk])
      have hS' : Inv tm (Function.update S k rest) :=
        inv_update hS (fun γ' h => hS k γ' (by simp [hSk, h]))
      simp only [List.head?_cons, List.tail_cons]
      obtain ⟨hI, hR⟩ := ih (mem_pop hq) (f v (some γ)) _ hS'
      refine ⟨hI, ?_⟩
      have hi := idx_lt hγ
      have hT : encS tm S k = List.replicate (idx tm ⟨k, γ⟩) true ++ false :: enc tm k rest := by
        simp [encS, hSk, enc_cons]
      have h2 := pop_run (inA := inA) (outA := outA) hq v _ hi.le [] [] [] (encS tm S) _ hT
      rw [dec_idx hγ, ← encS_update] at h2
      refine ((h1.trans h2).trans hR).mono ?_
      have := bnd (B := 2 * W tm + 3) (s := ssize tm q') (a := 1 + (idx tm ⟨k, γ⟩ + 1)) (by omega)
      simpa [ssize] using this
  | load a q' ih =>
    intro hq v S hS
    rw [TM2.stepAux.eq_4]
    obtain ⟨hI, hR⟩ := ih (mem_load hq) (a v) S hS
    refine ⟨hI, ?_⟩
    have h1 : Reach PP ⟨.run ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
        ⟨.run ⟨q', mem_load hq⟩ (a v), mkStk [] [] [] (encS tm S)⟩ 1 := Reach.step (nop_step rfl _ _ _)
    refine (h1.trans hR).mono ?_
    have := bnd (B := 2 * W tm + 3) (s := ssize tm q') (a := 1) (by omega)
    simpa [ssize] using this
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro hq v S hS
    rw [TM2.stepAux.eq_5]
    have h1 : Reach PP ⟨.run ⟨_, hq⟩ v, mkStk [] [] [] (encS tm S)⟩
        ⟨cond (p v) (.run ⟨q₁, mem_br1 hq⟩ v) (.run ⟨q₂, mem_br2 hq⟩ v), mkStk [] [] [] (encS tm S)⟩ 1 :=
      Reach.step (nop_step rfl _ _ _)
    cases hp : p v
    · rw [hp] at h1
      obtain ⟨hI, hR⟩ := ih₂ (mem_br2 hq) v S hS
      refine ⟨by simpa using hI, ((h1.trans (by simpa using hR))).mono ?_⟩
      have := bnd (B := 2 * W tm + 3) (s := ssize tm q₂) (a := 1) (by omega)
      have h' : (2 * W tm + 3) * (ssize tm q₂ + 1) ≤ (2 * W tm + 3) * (ssize tm q₁ + ssize tm q₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [ssize]; omega
    · rw [hp] at h1
      obtain ⟨hI, hR⟩ := ih₁ (mem_br1 hq) v S hS
      refine ⟨by simpa using hI, ((h1.trans (by simpa using hR))).mono ?_⟩
      have := bnd (B := 2 * W tm + 3) (s := ssize tm q₁) (a := 1) (by omega)
      have h' : (2 * W tm + 3) * (ssize tm q₁ + 1) ≤ (2 * W tm + 3) * (ssize tm q₁ + ssize tm q₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [ssize]; omega
  | goto f =>
    intro hq v S hS
    rw [TM2.stepAux.eq_6]
    exact ⟨hS, (Reach.step (nop_step rfl _ _ _)).mono (by simp [ssize])⟩
  | halt =>
    intro hq v S hS
    rw [TM2.stepAux.eq_7]
    exact ⟨hS, (Reach.step (nop_step rfl _ _ _)).mono (by simp [ssize])⟩

theorem sim_step (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ) (h : TM2.step tm.m c = some c') (hI : Inv tm c.stk) :
    Inv tm c'.stk ∧ Reach PP ⟨labOf tm c, mkStk [] [] [] (encS tm c.stk)⟩
      ⟨labOf tm c', mkStk [] [] [] (encS tm c'.stk)⟩ ((2 * W tm + 3) * dmax tm) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := sim_stmt (inA := inA) (outA := outA) (tm.m l) (mem_m l) v S hI
    exact ⟨h1, h2.mono (Nat.mul_le_mul_left _
      (Finset.le_sup (f := fun l => ssize tm (tm.m l)) (Finset.mem_univ l)))⟩

theorem sim_run (c0 : TM2.Cfg tm.Γ tm.Λ tm.σ) (h0 : Inv tm c0.stk) :
    ∀ j (c : TM2.Cfg tm.Γ tm.Λ tm.σ), (flip bind (TM2.step tm.m))^[j] (some c0) = some c →
      Inv tm c.stk ∧ Reach PP ⟨labOf tm c0, mkStk [] [] [] (encS tm c0.stk)⟩
        ⟨labOf tm c, mkStk [] [] [] (encS tm c.stk)⟩ (j * ((2 * W tm + 3) * dmax tm)) := by
  intro j
  induction j with
  | zero =>
    intro c h
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨h0, Reach.refl.mono (Nat.zero_le _)⟩
  | succ j ih =>
    intro c h
    rw [Function.iterate_succ_apply'] at h
    rcases hj : (flip bind (TM2.step tm.m))^[j] (some c0) with _ | c1
    · rw [hj] at h; simp [flip] at h
    · rw [hj] at h
      have hst : TM2.step tm.m c1 = some c := by simpa [flip] using h
      obtain ⟨hI1, hR1⟩ := ih c1 hj
      obtain ⟨hI2, hR2⟩ := sim_step (inA := inA) (outA := outA) c1 c hst hI1
      exact ⟨hI2, (hR1.trans hR2).mono (Nat.succ_mul j _).ge⟩

end

end C3
