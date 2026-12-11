import C3.CompileD

/-! # X1, part E: input copying, output copying, and the whole run of the compiled program

`loopA`/`loopB` copy reader A's input onto the encoded `TM2` input stack; `loopC`/`loopD` decode the `TM2`
output stack onto reader A's output stack. `compiled_run`: on input `x`, the compiled program of a
polynomial-time `TM2` machine for `F` halts with `F x` on the output stack within an explicit bound. -/

namespace C3

open Classical Turing

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable {tm : FinTM2} {inA : tm.Γ tm.k₀ ≃ Bool} {outA : tm.Γ tm.k₁ ≃ Bool}

local notation "PP" => astep (prog tm inA outA)

theorem loopA : ∀ (l acc : List Bool) (T : tm.K → List Bool),
    Reach PP ⟨.preA, mkStk l [] acc T⟩ ⟨.preB, mkStk [] [] (l.reverse ++ acc) T⟩ (2 * l.length + 1) := by
  intro l
  induction l with
  | nil => intro acc T; exact Reach.step (astep_pop_nil (P := prog tm inA outA) (l := .preA) rfl rfl)
  | cons b l ih =>
    intro acc T
    have s1 : PP ⟨.preA, mkStk (b :: l) [] acc T⟩ = ⟨.tmpPush b, mkStk l [] acc T⟩ := by
      rw [astep_pop_cons (P := prog tm inA outA) (l := .preA) rfl (show mkStk (b :: l) [] acc T .inp = b :: l from rfl)]
      cases b <;> simp
    have s2 : PP ⟨.tmpPush b, mkStk l [] acc T⟩ = ⟨.preA, mkStk l [] (b :: acc) T⟩ := by
      rw [astep_push (P := prog tm inA outA) (l := .tmpPush b) rfl]; simp [mkStk]
    have := ((Reach.step s1).trans (Reach.step s2)).trans (ih (b :: acc) T)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at this ⊢
    exact this.mono (by omega)

theorem enc_append (k : tm.K) (l₁ l₂ : List (tm.Γ k)) : enc tm k (l₁ ++ l₂) = enc tm k l₁ ++ enc tm k l₂ := by
  simp [enc]

theorem loopB : ∀ (l : List Bool) (T : tm.K → List Bool),
    Reach PP ⟨.preB, mkStk [] [] l T⟩
      ⟨.run ⟨tm.m tm.main, mem_m _⟩ tm.initialState,
        mkStk [] [] [] (Function.update T tm.k₀ (enc tm tm.k₀ (l.reverse.map inA.symm) ++ T tm.k₀))⟩
      ((W tm + 2) * l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro T
    have : Function.update T tm.k₀ (enc tm tm.k₀ (([] : List Bool).reverse.map inA.symm) ++ T tm.k₀) = T := by
      simp [enc_nil]
    rw [this]
    exact Reach.step (astep_pop_nil (P := prog tm inA outA) (l := .preB) rfl rfl)
  | cons b l ih =>
    intro T
    have hsym := mem_symP_in (tm := tm) (inA.symm b)
    have hi := idx_lt hsym
    have s1 : PP ⟨.preB, mkStk [] [] (b :: l) T⟩ =
        ⟨.pushF tm.k₀ (clamp tm (idx tm ⟨tm.k₀, inA.symm b⟩)) .preB, mkStk [] [] l T⟩ := by
      rw [astep_pop_cons (P := prog tm inA outA) (l := .preB) rfl (show mkStk [] [] (b :: l) T .tmp = b :: l from rfl)]
      cases b <;> simp
    have h2 := pushF_run (inA := inA) (outA := outA) tm.k₀ _ hi.le .preB [] [] l T
    have := ((Reach.step s1).trans h2).trans (ih _)
    have e : Function.update (Function.update T tm.k₀
          (List.replicate (idx tm ⟨tm.k₀, inA.symm b⟩) true ++ false :: T tm.k₀)) tm.k₀
        (enc tm tm.k₀ (l.reverse.map inA.symm) ++ Function.update T tm.k₀
          (List.replicate (idx tm ⟨tm.k₀, inA.symm b⟩) true ++ false :: T tm.k₀) tm.k₀) =
        Function.update T tm.k₀ (enc tm tm.k₀ ((b :: l).reverse.map inA.symm) ++ T tm.k₀) := by
      simp [enc_append, enc_cons, enc_nil]
    rw [e] at this
    refine this.mono ?_
    simp only [List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem loopC : ∀ (l : List (tm.Γ tm.k₁)), (∀ γ ∈ l, (⟨tm.k₁, γ⟩ : Σ k, tm.Γ k) ∈ symP tm) →
    ∀ (acc : List Bool) (T : tm.K → List Bool), T tm.k₁ = enc tm tm.k₁ l →
      Reach PP ⟨.postC (clamp tm 0), mkStk [] [] acc T⟩
        ⟨.postD, mkStk [] [] ((l.map outA).reverse ++ acc) (Function.update T tm.k₁ [])⟩
        (2 * (enc tm tm.k₁ l).length + 1) := by
  intro l
  induction l with
  | nil =>
    intro _ acc T hT
    have : Function.update T tm.k₁ [] = T := by
      rw [Function.update_eq_self_iff, hT, enc_nil]
    rw [this]
    simp only [List.map_nil, List.reverse_nil, List.nil_append, enc_nil, List.length_nil]
    exact Reach.step (astep_pop_nil (P := prog tm inA outA) (l := .postC (clamp tm 0)) rfl (by simp [mkStk, hT, enc_nil]))
  | cons γ l ih =>
    intro hl acc T hT
    have hγ := hl γ (by simp)
    have hi := idx_lt hγ
    rw [enc_cons] at hT
    have h1 := postC_run (inA := inA) (outA := outA) _ hi.le [] [] acc T _ hT
    have hb : outBit tm outA (idx tm ⟨tm.k₁, γ⟩) = outA γ := by simp [outBit, dec_idx hγ]
    rw [hb] at h1
    have s2 : PP ⟨.outPush (outA γ), mkStk [] [] acc (Function.update T tm.k₁ (enc tm tm.k₁ l))⟩ =
        ⟨.postC (clamp tm 0), mkStk [] [] (outA γ :: acc) (Function.update T tm.k₁ (enc tm tm.k₁ l))⟩ := by
      rw [astep_push (P := prog tm inA outA) (l := .outPush (outA γ)) rfl]; simp [mkStk]
    have := (h1.trans (Reach.step s2)).trans
      (ih (fun γ' h => hl γ' (by simp [h])) (outA γ :: acc) (Function.update T tm.k₁ (enc tm tm.k₁ l))
        (by simp))
    simp only [Function.update_idem, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] at this ⊢
    refine this.mono ?_
    rw [enc_cons]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega

theorem loopD : ∀ (acc b : List Bool) (T : tm.K → List Bool),
    Reach PP ⟨.postD, mkStk [] b acc T⟩ ⟨.fin, mkStk [] (acc.reverse ++ b) [] T⟩ (2 * acc.length + 1) := by
  intro acc
  induction acc with
  | nil => intro b T; exact Reach.step (astep_pop_nil (P := prog tm inA outA) (l := .postD) rfl rfl)
  | cons x acc ih =>
    intro b T
    have s1 : PP ⟨.postD, mkStk [] b (x :: acc) T⟩ = ⟨.resPush x, mkStk [] b acc T⟩ := by
      rw [astep_pop_cons (P := prog tm inA outA) (l := .postD) rfl (show mkStk [] b (x :: acc) T .tmp = x :: acc from rfl)]
      cases x <;> simp
    have s2 : PP ⟨.resPush x, mkStk [] b acc T⟩ = ⟨.postD, mkStk [] (x :: b) acc T⟩ := by
      rw [astep_push (P := prog tm inA outA) (l := .resPush x) rfl]; simp [mkStk]
    have := ((Reach.step s1).trans (Reach.step s2)).trans (ih (x :: b) T)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at this ⊢
    exact this.mono (by omega)

/-! ## The `TM2` side -/

theorem encS_initList (s : List (tm.Γ tm.k₀)) :
    encS tm (initList tm s).stk = Function.update (fun _ => []) tm.k₀ (enc tm tm.k₀ s) := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [encS, initList]
  · simp [encS, initList, h, enc_nil]

theorem inv_initList (s : List (tm.Γ tm.k₀)) : Inv tm (initList tm s).stk := by
  intro k γ hγ
  by_cases h : k = tm.k₀
  · subst h; exact mem_symP_in γ
  · simp [initList, h] at hγ

theorem haltList_stk (s : List (tm.Γ tm.k₁)) : (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

theorem asize_init (x : List Bool) :
    asize (⟨.preA, mkStk x [] [] (fun _ => [])⟩ : ACfg (Lab tm) (SI tm.K)) = x.length := by
  unfold asize
  rw [Finset.sum_eq_single SI.inp]
  · rfl
  · intro b _ hb; cases b <;> simp_all [mkStk]
  · simp

theorem arith {n₁ n₂ X E Y a b c : ℕ} (h1 : n₁ ≤ 2 * X + 1 + (a + 1) + b) (hbc : b ≤ c)
    (h2 : n₂ ≤ 2 * E + 1 + (2 * Y + 1)) (hY : Y ≤ E) (hE : E ≤ X + n₁) :
    n₂ + n₁ ≤ 5 * (2 * X + 1 + (a + 1) + c) + 4 * X + 2 := by
  omega

/-- The whole run on a halting `TM2` run of `steps` steps. -/
theorem run_of_steps (x y : List Bool) (steps : ℕ)
    (hev : (flip bind (TM2.step tm.m))^[steps] (some (initList tm (x.map inA.symm))) =
      some (haltList tm (y.map outA.symm))) :
    ∃ n, n ≤ 5 * (2 * x.length + 1 + ((W tm + 2) * x.length + 1) +
          steps * ((2 * W tm + 3) * dmax tm)) + 4 * x.length + 2 ∧
      prog tm inA outA (PP^[n] ⟨.preA, mkStk x [] [] (fun _ => [])⟩).l = .halt ∧
      (PP^[n] ⟨.preA, mkStk x [] [] (fun _ => [])⟩).stk .out = y := by
  -- phase A and B
  have hA := loopA (inA := inA) (outA := outA) x [] (fun _ => [])
  have hB := loopB (inA := inA) (outA := outA) (x.reverse ++ []) (fun _ => [])
  have e1 : Function.update (fun _ : tm.K => ([] : List Bool)) tm.k₀
      (enc tm tm.k₀ ((x.reverse ++ []).reverse.map inA.symm) ++ []) =
      encS tm (initList tm (x.map inA.symm)).stk := by
    rw [encS_initList]; simp
  rw [e1] at hB
  -- main phase
  obtain ⟨hIy, hM⟩ := sim_run (inA := inA) (outA := outA) (initList tm (x.map inA.symm))
    (inv_initList _) steps (haltList tm (y.map outA.symm)) hev
  have hlab0 : labOf tm (initList tm (x.map inA.symm)) =
      .run ⟨tm.m tm.main, mem_m _⟩ tm.initialState := rfl
  have hlab1 : labOf tm (haltList tm (y.map outA.symm)) = .postC (clamp tm 0) := rfl
  rw [hlab0, hlab1] at hM
  -- size of the output code
  obtain ⟨n₁, hn₁, e₁⟩ := (hA.trans hB).trans hM
  have hsz := asize_iterate (P := prog tm inA outA) ⟨.preA, mkStk x [] [] (fun _ => [])⟩ n₁
  rw [e₁, asize_init] at hsz
  have hy := stk_le_asize (⟨.postC (clamp tm 0),
    mkStk [] [] [] (encS tm (haltList tm (y.map outA.symm)).stk)⟩ : ACfg (Lab tm) (SI tm.K)) (.tm tm.k₁)
  have hy2 : ((⟨.postC (clamp tm 0), mkStk [] [] [] (encS tm (haltList tm (y.map outA.symm)).stk)⟩ :
      ACfg (Lab tm) (SI tm.K)).stk (.tm tm.k₁)).length = (enc tm tm.k₁ (y.map outA.symm)).length := by
    simp [mkStk, encS, haltList_stk]
  -- phase C and D
  have hC := loopC (inA := inA) (outA := outA) (y.map outA.symm)
    (fun γ h => hIy tm.k₁ γ (by rwa [haltList_stk]))
    [] (encS tm (haltList tm (y.map outA.symm)).stk) (by simp [encS, haltList_stk])
  have hD := loopD (inA := inA) (outA := outA) (((y.map outA.symm).map outA).reverse ++ []) []
    (Function.update (encS tm (haltList tm (y.map outA.symm)).stk) tm.k₁ [])
  obtain ⟨n₂, hn₂, e₂⟩ := hC.trans hD
  refine ⟨n₂ + n₁, ?_, ?_, ?_⟩
  · have hlen : (((y.map outA.symm).map outA).reverse ++ []).length ≤
        (enc tm tm.k₁ (y.map outA.symm)).length := by
      simpa using length_le_enc tm.k₁ (y.map outA.symm)
    simp only [List.append_nil, List.length_reverse] at hn₁
    exact arith hn₁ le_rfl hn₂ hlen (by omega)
  · rw [Function.iterate_add_apply, e₁, e₂]; rfl
  · rw [Function.iterate_add_apply, e₁, e₂]
    simp [mkStk]

/-- The whole run: on `x`, the compiled program halts with `F x` on `out`. -/
theorem compiled_run {F : List Bool → List Bool} (A : TM2ComputableInPolyTime id id F) (x : List Bool) :
    ∃ n, n ≤ 5 * (2 * x.length + 1 + ((W A.tm + 2) * x.length + 1) +
          A.time.eval x.length * ((2 * W A.tm + 3) * dmax A.tm)) + 4 * x.length + 2 ∧
      prog A.tm A.inputAlphabet A.outputAlphabet
        ((astep (prog A.tm A.inputAlphabet A.outputAlphabet))^[n]
          ⟨.preA, fun i => if i = SI.inp then x else []⟩).l = .halt ∧
      ((astep (prog A.tm A.inputAlphabet A.outputAlphabet))^[n]
          ⟨.preA, fun i => if i = SI.inp then x else []⟩).stk .out = F x := by
  have hinit : (fun i => if i = SI.inp then x else []) = mkStk x [] [] (fun _ : A.tm.K => []) := by
    funext i; cases i <;> simp [mkStk]
  rw [hinit]
  obtain ⟨⟨steps, hev⟩, hsteps⟩ := A.outputsFun x
  have hev' : (flip bind (TM2.step A.tm.m))^[steps] (some (initList A.tm (x.map A.inputAlphabet.symm))) =
      some (haltList A.tm ((F x).map A.outputAlphabet.symm)) := hev
  have hsteps' : steps ≤ A.time.eval x.length := hsteps
  obtain ⟨n, hn, h1, h2⟩ := run_of_steps (inA := A.inputAlphabet) (outA := A.outputAlphabet) x (F x) steps hev'
  refine ⟨n, hn.trans ?_, h1, h2⟩
  have := Nat.mul_le_mul_right ((2 * W A.tm + 3) * dmax A.tm) hsteps'
  omega

end

end C3
