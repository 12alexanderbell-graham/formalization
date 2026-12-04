import Closure.MaxCutAP2Machine

/-!
# O155 reader A, pass 2: halting in time quadratic in the input, on every word

Potential `Φ q S = 40 · s · (s + |B| + |Bt|) + Σ wt k · |S k| + g q S + off q` with `s = |S 0|`. A pop from the
input drops the quadratic term by at least `40 · (1 + |B| + |Bt|)`, which pays for the refill that follows (`g` is
nonzero only in the refill states `r1`, `r2`). Fuel (stack 3, weight 8) pays for every counter step. So every step
decreases `Φ`, and `Φ (init w) = 40 |w|² + 10`: the machine halts within `51 (|w| + 1)²` steps on every word
(`halts`), with every stack but the output empty (`Inv`). `outF` is defined as its output; `computable`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutAP2

def wt : Fin 9 → ℕ := ![0, 1, 1, 8, 1, 1, 3, 2, 1]

def off : CQ → ℕ
  | .r1 _ => 18
  | .r2 _ => 17
  | .h | .hb | .rk _ | .mk _ | .dx | .tx => 10
  | .iIF => 15 | .iIW => 22 | .iIR => 14 | .cj => 13
  | .cpF => 12 | .cpW => 19 | .cpR => 11
  | .eIF => 16 | .eIW => 23 | .eIR => 15
  | .eJF => 14 | .eJW => 21 | .eJR => 13
  | .jF => 12 | .jW => 19 | .jR => 11
  | .dr j => 7 - j.val
  | .fl => 0

def g : CQ → (Fin 9 → List Bool) → ℕ
  | .r1 _, S => 26 * (S 1).length + (S 2).length
  | .r2 _, S => (S 2).length
  | _, _ => 0

def cost (S : Fin 9 → List Bool) : ℕ := ∑ k, wt k * (S k).length

def Φ (q : CQ) (S : Fin 9 → List Bool) : ℕ :=
  40 * (S 0).length * ((S 0).length + (S 1).length + (S 2).length) + cost S + g q S + off q

theorem rd_some (q : CQ) : ∃ k, spec.rd q = some k := by
  rcases q with c|c|_|_|f|f|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j|_ <;> simp [spec]

set_option maxHeartbeats 4000000 in
theorem dec (q : CQ) (S : Fin 9 → List Bool) (q' : CQ) (S' : Fin 9 → List Bool)
    (h : step spec (.run q S) = some (.run q' S')) : Φ q' S' < Φ q S := by
  rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
  · simp [step, hδ] at h
  · simp only [step, hδ, Option.some.injEq, Cfg.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hr⟩ := rd_some q
    rcases hk : S k with _ | ⟨b, l⟩
    · have e : popS spec q S = (none, S) := by
        simp only [popS, hr, hk, List.head?_nil, List.tail_nil]
        congr 1; funext j; by_cases hj : j = k
        · subst hj; simp [hk]
        · simp [Function.update_of_ne hj]
      rw [e] at hδ ⊢
      dsimp only
      rcases q with c|c|_|_|f|f|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|_|f|f|f|_|_|_|_)) <;> (try (cases f)) <;> (try (fin_cases j)) <;>
        simp [spec, go, nextDr] at hδ <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;>
        simp [Φ, cost, g, off, Fin.sum_univ_succ, P, P2, P0, wt, fuel, hk] <;>
        nlinarith
    · have e : popS spec q S = (some b, Function.update S k l) := by simp [popS, hr, hk]
      rw [e] at hδ ⊢
      dsimp only
      rcases q with c|c|_|_|f|f|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|_|f|f|f|_|_|_|_)) <;> (try (cases f)) <;> (try (fin_cases j)) <;> (try cases b) <;>
        simp [spec, go, nextDr] at hδ <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;> (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;>
        simp [Φ, cost, g, off, Fin.sum_univ_succ, P, P2, P0, wt, fuel, hk, Function.update_apply] <;>
        nlinarith

/-! ## Halting with every stack but the output empty -/

def Inv : Cfg (Fin 9) CQ → Prop
  | .run (.dr j) S => ∀ k : Fin 9, k.val < j.val → S k = []
  | .run .fl S => ∀ k : Fin 9, k.val < 7 → S k = []
  | .run _ _ => True
  | .done S => ∀ k : Fin 9, k ≠ 8 → S k = []

set_option maxHeartbeats 4000000 in
theorem inv_step (c c' : Cfg (Fin 9) CQ) (hc : Inv c) (hs : step spec c = some c') : Inv c' := by
  rcases c with ⟨q, S⟩ | S
  · obtain ⟨k, hr⟩ := rd_some q
    rcases hk : S k with _ | ⟨b, l⟩
    · have e : popS spec q S = (none, S) := by
        simp only [popS, hr, hk, List.head?_nil, List.tail_nil]
        congr 1; funext j; by_cases hj : j = k
        · subst hj; simp [hk]
        · simp [Function.update_of_ne hj]
      simp only [step, e] at hs
      rcases q with c|c|_|_|f|f|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|_|f|f|f|_|_|_|_)) <;> (try (cases f)) <;> (try (fin_cases j)) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;>
        simp [spec, go, nextDr] at hs <;> subst hs <;> simp [Inv] at hc ⊢ <;>
        (try (intro k hkk; fin_cases k <;> simp_all [P, P0])) <;> (try simp_all [P, P0])
    · have e : popS spec q S = (some b, Function.update S k l) := by simp [popS, hr, hk]
      simp only [step, e] at hs
      rcases q with c|c|_|_|f|f|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|_|f|f|f|_|_|_|_)) <;> (try (cases f)) <;> (try (fin_cases j)) <;>
        (try cases b) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hk) <;>
        simp [spec, go, nextDr] at hs <;> subst hs <;> simp [Inv] at hc ⊢ <;>
        (try (intro k hkk; fin_cases k <;> simp_all [P, P0, Function.update_apply])) <;>
        (try simp_all [P, P0, Function.update_apply])
  · simp [step] at hs

/-! ## The function computed, and polynomial time on every word -/

theorem Φ_init (w : List Bool) : Φ .h (Function.update (fun _ => []) 0 w) = 40 * w.length * w.length + 10 := by
  simp [Φ, cost, g, off, Fin.sum_univ_succ, Function.update, wt]

theorem halts (w : List Bool) : ∃ S' : Fin 9 → List Bool, ∃ t ≤ 51 * (w.length + 1) ^ 2,
    Runs spec (init w) (.done S') t ∧ ∀ k, k ≠ 8 → S' k = [] := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential spec Φ dec .h (Function.update (fun _ => []) 0 w)
  refine ⟨S', t, ?_, hr, ?_⟩
  · rw [Φ_init] at ht; nlinarith
  · exact runs_inv spec Inv inv_step t (init w) (.done S') (by simp [init, Inv]) hr

/-- **The function computed by the machine** (its output, which exists on every word). -/
noncomputable def outF (w : List Bool) : List Bool := (Classical.choose (halts w)) 8

theorem outF_spec (w : List Bool) : ∃ t ≤ 51 * (w.length + 1) ^ 2,
    Runs spec (init w) (.done (Function.update (fun _ => []) 8 (outF w))) t := by
  obtain ⟨t, ht, hr, h0⟩ := Classical.choose_spec (halts w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (halts w) = Function.update (fun _ => []) 8 (outF w) := by
    funext k; by_cases hk : k = 8
    · subst hk; simp [outF]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

/-- A run reaching the halting configuration with output `y` determines `outF`. -/
theorem outF_eq (w y : List Bool) (t : ℕ)
    (h : Runs spec (init w) (.done (Function.update (fun _ => []) 8 y)) t) : outF w = y := by
  obtain ⟨t', -, h'⟩ := outF_spec w
  have := congrFun (done_unique spec h' h) 8
  simpa using this

/-- **`outF` is a polynomial-time TM2 computation** (time `51 (|w| + 1)²`, every word). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) outF :=
  StackMachine.computable spec .h 0 8 outF (Polynomial.C 51 * (Polynomial.X + 1) ^ 2) fun w => by
    obtain ⟨t, ht, hr⟩ := outF_spec w
    exact ⟨t, by simpa using ht, hr⟩

theorem computable_finite : ∀ k, Finite (computable.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MaxCutAP2

#print axioms MaxCutAP2.computable
#print axioms MaxCutAP2.outF_eq
