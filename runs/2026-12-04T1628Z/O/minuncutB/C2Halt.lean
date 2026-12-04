import Closure.MinUncut2CNFMachine

/-!
# O155 reader B, graph-to-2CNF converter: halting in time quadratic in the input, on every word

As reader A's pass 2 (`runs/2026-12-04T1628Z/O/maxcutA/ConvAP2Halt.lean`): potential
`Φ q S = 250 · s · (s + |B| + |Bt|) + Σ wt k · |S k| + g q S + off q`, `s = |S 0|`; every step decreases it and
`Φ (init w) = 250 |w|² + 12`, so the machine halts within `263 (|w| + 1)²` steps on every word, with every stack but
the output empty.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncut2CNF

def wt : Fin 12 → ℕ := ![0, 1, 1, 10, 1, 1, 3, 1, 3, 2, 2, 1]

def off : CQ → ℕ
  | .r1 _ => 125
  | .r2 _ => 124
  | .h | .h2 _ | .tk | .ck => 12
  | .rv => 17 | .z0 => 16
  | .eF p => 23 - p.val | .eW p => 30 - p.val | .eR p => 25 - p.val
  | .jF false => 21 | .jW false => 24 | .jR false => 22
  | .jF true => 15 | .jW true => 18 | .jR true => 16
  | .qF false => 21 | .qN false _ => 24 | .qJ false => 27 | .qE false => 26
  | .rT false _ => 20 | .rT2 false _ => 19
  | .qF true => 15 | .qN true _ => 18 | .qJ true => 21 | .qE true => 20
  | .rT true _ => 14 | .rT2 true _ => 13
  | .iIF => 18 | .iIW => 21 | .iIR => 19
  | .cj => 18 | .cpF => 17 | .cpW => 20 | .cpR => 16
  | .dr j => 11 - j.val
  | .fl => 0

def g : CQ → (Fin 12 → List Bool) → ℕ
  | .r1 _, S => 102 * (S 1).length + (S 2).length
  | .r2 _, S => (S 2).length
  | _, _ => 0

def cost (S : Fin 12 → List Bool) : ℕ := ∑ k, wt k * (S k).length

def Φ (q : CQ) (S : Fin 12 → List Bool) : ℕ :=
  250 * (S 0).length * ((S 0).length + (S 1).length + (S 2).length) + cost S + g q S + off q

theorem rd_some (q : CQ) : ∃ k, spec.rd q = some k := by
  rcases q with ⟨c⟩|⟨c⟩|_|⟨a⟩|_|_|_|_|⟨p⟩|⟨p⟩|⟨p⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md, a⟩|⟨md⟩|⟨md, ee⟩|⟨md, ee⟩|_|_|_|_|_|_|_|⟨j⟩|_ <;> simp [spec]

set_option maxHeartbeats 4000000 in
theorem dec (q : CQ) (S : Fin 12 → List Bool) (q' : CQ) (S' : Fin 12 → List Bool)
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
      rcases q with ⟨c⟩|⟨c⟩|_|⟨a⟩|_|_|_|_|⟨p⟩|⟨p⟩|⟨p⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md, a⟩|⟨md⟩|⟨md, ee⟩|⟨md, ee⟩|_|_|_|_|_|_|_|⟨j⟩|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|⟨a⟩|_|_|_)) <;> (try (cases a)) <;> (try (cases md)) <;> (try (cases ee)) <;> (try (fin_cases p)) <;> (try (fin_cases j)) <;>
        simp [spec, go, nextDr, ctr, eNext, cNext] at hδ <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;>
        simp [Φ, cost, g, off, Fin.sum_univ_succ, P, P2, P0, wt, fuel, ctr, eNext, cNext, hk] <;>
        nlinarith
    · have e : popS spec q S = (some b, Function.update S k l) := by simp [popS, hr, hk]
      rw [e] at hδ ⊢
      dsimp only
      rcases q with ⟨c⟩|⟨c⟩|_|⟨a⟩|_|_|_|_|⟨p⟩|⟨p⟩|⟨p⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md, a⟩|⟨md⟩|⟨md, ee⟩|⟨md, ee⟩|_|_|_|_|_|_|_|⟨j⟩|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|⟨a⟩|_|_|_)) <;> (try (cases a)) <;> (try (cases md)) <;> (try (cases ee)) <;> (try (fin_cases p)) <;> (try (fin_cases j)) <;> (try cases b) <;>
        simp [spec, go, nextDr, ctr, eNext, cNext] at hδ <;>
        (try obtain ⟨rfl, rfl⟩ := hδ) <;> (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, ctr] at hk) <;> (try (norm_num [ctr] at hk)) <;>
        simp [Φ, cost, g, off, Fin.sum_univ_succ, P, P2, P0, wt, fuel, ctr, eNext, cNext, hk, Function.update_apply] <;>
        nlinarith

/-! ## Halting with every stack but the output empty -/

def Inv : Cfg (Fin 12) CQ → Prop
  | .run (.dr j) S => ∀ k : Fin 12, k.val < j.val → S k = []
  | .run .fl S => ∀ k : Fin 12, k.val < 10 → S k = []
  | .run _ _ => True
  | .done S => ∀ k : Fin 12, k ≠ 11 → S k = []

set_option maxHeartbeats 4000000 in
theorem inv_step (c c' : Cfg (Fin 12) CQ) (hc : Inv c) (hs : step spec c = some c') : Inv c' := by
  rcases c with ⟨q, S⟩ | S
  · obtain ⟨k, hr⟩ := rd_some q
    rcases hk : S k with _ | ⟨b, l⟩
    · have e : popS spec q S = (none, S) := by
        simp only [popS, hr, hk, List.head?_nil, List.tail_nil]
        congr 1; funext j; by_cases hj : j = k
        · subst hj; simp [hk]
        · simp [Function.update_of_ne hj]
      simp only [step, e] at hs
      rcases q with ⟨c⟩|⟨c⟩|_|⟨a⟩|_|_|_|_|⟨p⟩|⟨p⟩|⟨p⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md, a⟩|⟨md⟩|⟨md, ee⟩|⟨md, ee⟩|_|_|_|_|_|_|_|⟨j⟩|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|⟨a⟩|_|_|_)) <;> (try (cases a)) <;> (try (cases md)) <;> (try (cases ee)) <;> (try (fin_cases p)) <;> (try (fin_cases j)) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, ctr] at hk) <;> (try (norm_num [ctr] at hk)) <;>
        simp [spec, go, nextDr, ctr, eNext, cNext] at hs <;> (try split at hs) <;> (try subst hs) <;> simp [Inv] at hc ⊢ <;>
        (try (intro k hkk; fin_cases k <;> simp_all [P, P0])) <;> (try simp_all [P, P0])
    · have e : popS spec q S = (some b, Function.update S k l) := by simp [popS, hr, hk]
      simp only [step, e] at hs
      rcases q with ⟨c⟩|⟨c⟩|_|⟨a⟩|_|_|_|_|⟨p⟩|⟨p⟩|⟨p⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md⟩|⟨md, a⟩|⟨md⟩|⟨md, ee⟩|⟨md, ee⟩|_|_|_|_|_|_|_|⟨j⟩|_ <;>
        simp only [spec, Option.some.injEq] at hr <;> subst hr <;>
        (try (rcases c with _|⟨a⟩|_|_|_)) <;> (try (cases a)) <;> (try (cases md)) <;> (try (cases ee)) <;> (try (fin_cases p)) <;> (try (fin_cases j)) <;>
        (try cases b) <;>
        (try simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, ctr] at hk) <;> (try (norm_num [ctr] at hk)) <;>
        simp [spec, go, nextDr, ctr, eNext, cNext] at hs <;> (try split at hs) <;> (try subst hs) <;> simp [Inv] at hc ⊢ <;>
        (try (intro k hkk; fin_cases k <;> simp_all [P, P0, Function.update_apply])) <;>
        (try simp_all [P, P0, Function.update_apply])
  · simp [step] at hs

/-! ## The function computed, and polynomial time on every word -/

theorem Φ_init (w : List Bool) : Φ .h (Function.update (fun _ => []) 0 w) = 250 * w.length * w.length + 12 := by
  simp [Φ, cost, g, off, Fin.sum_univ_succ, Function.update, wt]

theorem halts (w : List Bool) : ∃ S' : Fin 12 → List Bool, ∃ t ≤ 263 * (w.length + 1) ^ 2,
    Runs spec (init w) (.done S') t ∧ ∀ k, k ≠ 11 → S' k = [] := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential spec Φ dec .h (Function.update (fun _ => []) 0 w)
  refine ⟨S', t, ?_, hr, ?_⟩
  · rw [Φ_init] at ht; nlinarith
  · exact runs_inv spec Inv inv_step t (init w) (.done S') (by simp [init, Inv]) hr

/-- **The function computed by the machine** (its output, which exists on every word). -/
noncomputable def outF (w : List Bool) : List Bool := (Classical.choose (halts w)) 11

theorem outF_spec (w : List Bool) : ∃ t ≤ 263 * (w.length + 1) ^ 2,
    Runs spec (init w) (.done (Function.update (fun _ => []) 11 (outF w))) t := by
  obtain ⟨t, ht, hr, h0⟩ := Classical.choose_spec (halts w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (halts w) = Function.update (fun _ => []) 11 (outF w) := by
    funext k; by_cases hk : k = 11
    · subst hk; simp [outF]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

/-- A run reaching the halting configuration with output `y` determines `outF`. -/
theorem outF_eq (w y : List Bool) (t : ℕ)
    (h : Runs spec (init w) (.done (Function.update (fun _ => []) 11 y)) t) : outF w = y := by
  obtain ⟨t', -, h'⟩ := outF_spec w
  have := congrFun (done_unique spec h' h) 11
  simpa using this

/-- **`outF` is a polynomial-time TM2 computation** (time `263 (|w| + 1)²`, every word). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) outF :=
  StackMachine.computable spec .h 0 11 outF (Polynomial.C 263 * (Polynomial.X + 1) ^ 2) fun w => by
    obtain ⟨t, ht, hr⟩ := outF_spec w
    exact ⟨t, by simpa using ht, hr⟩

theorem computable_finite : ∀ k, Finite (computable.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MinUncut2CNF

#print axioms MinUncut2CNF.computable
#print axioms MinUncut2CNF.outF_eq
