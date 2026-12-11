import Machine4.IfaceC

/-!
# Writer G, part A: generic lemmas on `Spec` stack machines (run 2026-12-11T0428Z)

* `Runs` composition, single steps with a push list `pp L` (`pushAll L` as stack update tower);
* loops that pop one stack and push onto 0, 1 or 2 other stacks;
* determinism (`haltAt`), invariants;
* the clock construction `withClock`: an inner machine `R` is run with a tick before every step,
  the ticks popping a clock stack built by a setup part; on every input the clocked machine halts
  within `2 |clock| + 1` steps after setup.
-/

noncomputable section

namespace Machine4
namespace Spec

variable {K Q Γ : Type} [DecidableEq K]

theorem Runs.refl (M : Spec K Q Γ) (c : Cfg K Q Γ) : M.Runs c c 0 := rfl

theorem Runs.trans {M : Spec K Q Γ} {c c' c'' : Cfg K Q Γ} {a b : ℕ} (h₁ : M.Runs c c' a)
    (h₂ : M.Runs c' c'' b) : M.Runs c c'' (a + b) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Runs.cast {M : Spec K Q Γ} {c c' : Cfg K Q Γ} {a b : ℕ} (h : M.Runs c c' a) (e : a = b) :
    M.Runs c c' b := e ▸ h

theorem Runs.single {M : Spec K Q Γ} {c c' : Cfg K Q Γ} (h : M.step c = some c') : M.Runs c c' 1 := by
  simp only [Runs, Function.iterate_one, flip]
  exact h

theorem iter_none {α : Type} (f : α → Option α) : ∀ t : ℕ, (flip bind f)^[t] none = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_none f t

theorem Runs.succ {M : Spec K Q Γ} {c c'' : Cfg K Q Γ} {t : ℕ} (h : M.Runs c c'' (t + 1)) :
    ∃ c', M.step c = some c' ∧ M.Runs c' c'' t := by
  unfold Runs at h
  rw [Function.iterate_succ_apply] at h
  have e : flip bind (step M) (some c) = M.step c := rfl
  rw [e] at h
  rcases hs : M.step c with _ | c'
  · rw [hs, iter_none] at h; cases h
  · rw [hs] at h; exact ⟨c', rfl, h⟩

theorem step_done (M : Spec K Q Γ) (S : K → List Γ) : M.step (.done S) = none := rfl

theorem Runs.from_done {M : Spec K Q Γ} {S : K → List Γ} {c : Cfg K Q Γ} {t : ℕ}
    (h : M.Runs (.done S) c t) : t = 0 ∧ c = .done S := by
  cases t with
  | zero => unfold Runs at h; simp at h; exact ⟨rfl, h.symm⟩
  | succ t => obtain ⟨c', h1, _⟩ := h.succ; cases h1

/-- Determinism of halting. -/
theorem Runs.done_unique {M : Spec K Q Γ} {c : Cfg K Q Γ} {S S' : K → List Γ} :
    ∀ {t t' : ℕ}, M.Runs c (.done S) t → M.Runs c (.done S') t' → S = S'
  | 0, t', h, h' => by
    unfold Runs at h; simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; obtain ⟨_, e⟩ := h'.from_done; cases e; rfl
  | t + 1, 0, h, h' => by
    unfold Runs at h'; simp only [Function.iterate_zero, id, Option.some.injEq] at h'
    subst h'; obtain ⟨e, _⟩ := h.from_done; cases e
  | t + 1, t' + 1, h, h' => by
    obtain ⟨c1, e1, h1⟩ := h.succ
    obtain ⟨c2, e2, h2⟩ := h'.succ
    rw [e1] at e2; cases e2
    exact Runs.done_unique h1 h2

open Classical in
/-- The stacks at halting (if the machine halts from `c`). -/
def haltAt (M : Spec K Q Γ) (c : Cfg K Q Γ) : K → List Γ :=
  if h : ∃ S : K → List Γ, ∃ t, M.Runs c (.done S) t then h.choose else fun _ => []

theorem haltAt_eq {M : Spec K Q Γ} {c : Cfg K Q Γ} {S : K → List Γ} {t : ℕ}
    (h : M.Runs c (.done S) t) : M.haltAt c = S := by
  have hh : ∃ S : K → List Γ, ∃ t, M.Runs c (.done S) t := ⟨S, t, h⟩
  unfold haltAt
  rw [dif_pos hh]
  obtain ⟨t', h'⟩ := hh.choose_spec
  exact Runs.done_unique h' h

/-! ## Push lists -/

/-- Push lists: the constant lists pushed on each stack. -/
def pp : List (K × List Γ) → K → List Γ
  | [], _ => []
  | (k', s) :: L, k => if k' = k then s ++ pp L k else pp L k

/-- The stacks after pushing `L`. -/
def pushAll : List (K × List Γ) → (K → List Γ) → (K → List Γ)
  | [], S => S
  | (k, s) :: L, S => Function.update (pushAll L S) k (s ++ pushAll L S k)

@[simp] theorem pushAll_nil (S : K → List Γ) : pushAll [] S = S := rfl
@[simp] theorem pushAll_cons (k : K) (s : List Γ) (L : List (K × List Γ)) (S : K → List Γ) :
    pushAll ((k, s) :: L) S = Function.update (pushAll L S) k (s ++ pushAll L S k) := rfl

theorem pp_append (L : List (K × List Γ)) (S : K → List Γ) :
    (fun j => pp L j ++ S j) = pushAll L S := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨k, s⟩ := e
    funext j
    rw [pushAll_cons, ← ih]
    by_cases h : k = j
    · subst h; simp [pp]
    · simp [pp, h, Function.update_of_ne (Ne.symm h)]

/-! ## Single steps -/

theorem step_pop {M : Spec K Q Γ} {q q' : Q} {k : K} {S : K → List Γ} {x : Γ} {rest : List Γ}
    {L : List (K × List Γ)} (hr : M.rd q = some k) (hS : S k = x :: rest)
    (hd : M.δ q (some x) = some (q', pp L)) :
    M.Runs (.run q S) (.run q' (pushAll L (Function.update S k rest))) 1 := by
  apply Runs.single
  have hp : M.popS q S = (some x, Function.update S k rest) := by
    simp [popS, hr, hS]
  simp only [step, hp, hd]
  rw [pp_append]

theorem step_empty {M : Spec K Q Γ} {q q' : Q} {k : K} {S : K → List Γ}
    {L : List (K × List Γ)} (hr : M.rd q = some k) (hS : S k = [])
    (hd : M.δ q none = some (q', pp L)) :
    M.Runs (.run q S) (.run q' (pushAll L S)) 1 := by
  apply Runs.single
  have hp : M.popS q S = (none, S) := by
    simp only [popS, hr, hS, List.head?_nil, List.tail_nil, Prod.mk.injEq, true_and]
    rw [← hS]; exact Function.update_eq_self _ _
  simp only [step, hp, hd]
  rw [pp_append]

theorem step_nord {M : Spec K Q Γ} {q q' : Q} {S : K → List Γ}
    {L : List (K × List Γ)} (hr : M.rd q = none)
    (hd : M.δ q none = some (q', pp L)) :
    M.Runs (.run q S) (.run q' (pushAll L S)) 1 := by
  apply Runs.single
  have hp : M.popS q S = (none, S) := by simp [popS, hr]
  simp only [step, hp, hd]
  rw [pp_append]

theorem step_pop_halt {M : Spec K Q Γ} {q : Q} {k : K} {S : K → List Γ} {x : Γ} {rest : List Γ}
    (hr : M.rd q = some k) (hS : S k = x :: rest) (hd : M.δ q (some x) = none) :
    M.Runs (.run q S) (.done (Function.update S k rest)) 1 := by
  apply Runs.single
  have hp : M.popS q S = (some x, Function.update S k rest) := by
    simp [popS, hr, hS]
  simp only [step, hp, hd]

theorem step_empty_halt {M : Spec K Q Γ} {q : Q} {k : K} {S : K → List Γ}
    (hr : M.rd q = some k) (hS : S k = []) (hd : M.δ q none = none) :
    M.Runs (.run q S) (.done S) 1 := by
  apply Runs.single
  have hp : M.popS q S = (none, S) := by
    simp only [popS, hr, hS, List.head?_nil, List.tail_nil, Prod.mk.injEq, true_and]
    rw [← hS]; exact Function.update_eq_self _ _
  simp only [step, hp, hd]

/-! ## Loops -/

theorem Runs.congr_cfg {M : Spec K Q Γ} {c c' c'' : Cfg K Q Γ} {t : ℕ} (h : M.Runs c c' t)
    (e : c' = c'') : M.Runs c c'' t := e ▸ h

theorem loop0 {M : Spec K Q Γ} {q : Q} {k : K} (hr : M.rd q = some k) :
    ∀ (l : List Γ), (∀ x ∈ l, M.δ q (some x) = some (q, pp [])) →
    ∀ (S : K → List Γ) (rest : List Γ), S k = l ++ rest →
      M.Runs (.run q S) (.run q (Function.update S k rest)) l.length
  | [], _, S, rest, hS => by
    simp only [List.nil_append] at hS
    rw [← hS, Function.update_eq_self]; exact Runs.refl _ _
  | x :: l, hl, S, rest, hS => by
    have h1 := step_pop hr hS (hl x (by simp))
    have h2 := loop0 hr l (fun y hy => hl y (by simp [hy])) (pushAll [] (Function.update S k (l ++ rest)))
      rest (by simp)
    refine ((h1.trans h2).cast (by simp [Nat.add_comm])).congr_cfg ?_
    simp

theorem loop1 {M : Spec K Q Γ} {q : Q} {k k2 : K} (hr : M.rd q = some k) (h12 : k ≠ k2)
    (f : Γ → List Γ) :
    ∀ (l : List Γ), (∀ x ∈ l, M.δ q (some x) = some (q, pp [(k2, f x)])) →
    ∀ (S : K → List Γ) (rest : List Γ), S k = l ++ rest →
      M.Runs (.run q S)
        (.run q (Function.update (Function.update S k rest) k2 (l.reverse.flatMap f ++ S k2)))
        l.length
  | [], _, S, rest, hS => by
    simp only [List.nil_append] at hS
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append]
    rw [← hS, Function.update_eq_self, Function.update_eq_self]; exact Runs.refl _ _
  | x :: l, hl, S, rest, hS => by
    have h1 := step_pop hr hS (hl x (by simp))
    have h2 := loop1 hr h12 f l (fun y hy => hl y (by simp [hy]))
      (pushAll [(k2, f x)] (Function.update S k (l ++ rest))) rest
      (by simp [Function.update_of_ne h12, Function.update_apply])
    refine ((h1.trans h2).cast (by simp [Nat.add_comm])).congr_cfg ?_
    congr 1
    funext j
    simp only [pushAll_cons, pushAll_nil, Function.update_apply, List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    by_cases hj : j = k2
    · subst hj; simp [Ne.symm h12]
    · by_cases hk : j = k
      · subst hk; simp [h12]
      · simp [hj, hk]

theorem loop2 {M : Spec K Q Γ} {q : Q} {k k2 k3 : K} (hr : M.rd q = some k) (h12 : k ≠ k2)
    (h13 : k ≠ k3) (h23 : k2 ≠ k3) (f g : Γ → List Γ) :
    ∀ (l : List Γ), (∀ x ∈ l, M.δ q (some x) = some (q, pp [(k2, f x), (k3, g x)])) →
    ∀ (S : K → List Γ) (rest : List Γ), S k = l ++ rest →
      M.Runs (.run q S)
        (.run q (Function.update (Function.update (Function.update S k rest) k2
          (l.reverse.flatMap f ++ S k2)) k3 (l.reverse.flatMap g ++ S k3)))
        l.length
  | [], _, S, rest, hS => by
    simp only [List.nil_append] at hS
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append]
    rw [← hS, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
    exact Runs.refl _ _
  | x :: l, hl, S, rest, hS => by
    have h1 := step_pop hr hS (hl x (by simp))
    have h2 := loop2 hr h12 h13 h23 f g l (fun y hy => hl y (by simp [hy]))
      (pushAll [(k2, f x), (k3, g x)] (Function.update S k (l ++ rest))) rest
      (by simp [Function.update_of_ne h12, Function.update_of_ne h13, Function.update_apply])
    refine ((h1.trans h2).cast (by simp [Nat.add_comm])).congr_cfg ?_
    congr 1
    funext j
    simp only [pushAll_cons, pushAll_nil, Function.update_apply, List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    by_cases hj3 : j = k3
    · subst hj3; simp [Ne.symm h13, Ne.symm h23]
    · by_cases hj2 : j = k2
      · subst hj2; simp [Ne.symm h12, h23]
      · by_cases hk : j = k
        · subst hk; simp [h12, h13]
        · simp [hj2, hj3, hk]

/-! ## Invariants of the stacks -/

theorem Runs.inv {M : Spec K Q Γ} (P : (K → List Γ) → Prop)
    (hstep : ∀ q S c', P S → M.step (.run q S) = some c' →
      P (match c' with | .run _ S' => S' | .done S' => S')) :
    ∀ {t : ℕ} {q : Q} {S : K → List Γ} {S' : K → List Γ}, P S → M.Runs (.run q S) (.done S') t → P S'
  | 0, q, S, S', hP, h => by unfold Runs at h; simp at h
  | t + 1, q, S, S', hP, h => by
    obtain ⟨c', e, h'⟩ := h.succ
    have := hstep q S c' hP e
    cases c' with
    | run q2 S2 => exact Runs.inv P hstep this h'
    | done S2 => obtain ⟨_, e2⟩ := h'.from_done; cases e2; exact this

/-- Every symbol of stack `k₁` is in the range of `emb`, if every push onto `k₁` is. -/
theorem Runs.out_range {M : Spec K Q Γ} (k₁ : K) (emb : Bool → Γ)
    (hδ : ∀ q o q' pu, M.δ q o = some (q', pu) → ∀ x ∈ pu k₁, ∃ b, x = emb b)
    {t : ℕ} {q : Q} {S S' : K → List Γ} (hS : ∀ x ∈ S k₁, ∃ b, x = emb b)
    (h : M.Runs (.run q S) (.done S') t) : ∀ x ∈ S' k₁, ∃ b, x = emb b := by
  refine Runs.inv (fun S => ∀ x ∈ S k₁, ∃ b, x = emb b) ?_ hS h
  intro q S c' hP e
  have hpop : ∀ x ∈ (M.popS q S).2 k₁, ∃ b, x = emb b := by
    intro x hx
    unfold popS at hx
    rcases hr : M.rd q with _ | k <;> rw [hr] at hx
    · exact hP x hx
    · simp only [Function.update_apply] at hx
      split_ifs at hx with hk
      · subst hk; exact hP x (List.mem_of_mem_tail hx)
      · exact hP x hx
  simp only [step] at e
  cases e
  rcases hd : M.δ q (M.popS q S).1 with _ | ⟨q', pu⟩
  · simp only [hd]; exact hpop
  · simp only [hd]
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · exact hδ _ _ _ _ hd x h1
    · exact hpop x h1

/-! ## The clock -/

/-- The machine `R` with a tick (a pop of the clock stack `clk`) before each of its steps; halts when
the clock is empty. Setup states `Su` come first, with their own transitions `sr`, `sd`. -/
def withClock (R : Spec K Q Γ) (clk : K) {Su : Type} (sr : Su → Option K)
    (sd : Su → Option Γ → Option ((Su ⊕ (Q × Bool)) × (K → List Γ))) : Spec K (Su ⊕ (Q × Bool)) Γ where
  rd q := match q with
    | .inl s => sr s
    | .inr (_, false) => some clk
    | .inr (q, true) => R.rd q
  δ q o := match q, o with
    | .inl s, o => sd s o
    | .inr (q, false), some _ => some (.inr (q, true), fun _ => [])
    | .inr (_, false), none => none
    | .inr (q, true), o => (R.δ q o).map fun p => (.inr (p.1, false), p.2)

section clock

variable (R : Spec K Q Γ) (clk : K) {Su : Type} (sr : Su → Option K)
  (sd : Su → Option Γ → Option ((Su ⊕ (Q × Bool)) × (K → List Γ)))

/-- The clocked image of a configuration of `R`, with clock `L`. -/
def liftC (L : List Γ) : Cfg K Q Γ → Cfg K (Su ⊕ (Q × Bool)) Γ
  | .run q S => .run (.inr (q, false)) (Function.update S clk L)
  | .done S => .done (Function.update S clk L)

variable {R clk}

theorem popS_clk (hrd : ∀ q, R.rd q ≠ some clk) (q : Q) (S : K → List Γ) (L : List Γ) :
    R.popS q (Function.update S clk L) = ((R.popS q S).1, Function.update (R.popS q S).2 clk L) := by
  unfold popS
  rcases hr : R.rd q with _ | k
  · rfl
  · have hk : k ≠ clk := fun e => hrd q (e ▸ hr)
    simp only [Function.update_of_ne hk, Prod.mk.injEq, true_and]
    exact (Function.update_comm hk _ _ _).symm

theorem clock_tick (q : Q) (S : K → List Γ) (x : Γ) (L : List Γ) :
    (withClock R clk sr sd).Runs (.run (.inr (q, false)) (Function.update S clk (x :: L)))
      (.run (.inr (q, true)) (Function.update S clk L)) 1 := by
  have h := step_pop (M := withClock R clk sr sd) (q := .inr (q, false)) (q' := .inr (q, true))
    (k := clk) (S := Function.update S clk (x :: L)) (x := x) (rest := L) (L := []) rfl (by simp) rfl
  simpa using h

theorem clock_step (hrd : ∀ q, R.rd q ≠ some clk)
    (hpu : ∀ q o q' pu, R.δ q o = some (q', pu) → pu clk = [])
    (q : Q) (S : K → List Γ) (c : Cfg K Q Γ) (hs : R.step (.run q S) = some c) (x : Γ) (L : List Γ) :
    (withClock R clk sr sd).Runs (.run (.inr (q, false)) (Function.update S clk (x :: L)))
      (liftC clk (Su := Su) L c) 2 := by
  refine ((clock_tick sr sd q S x L).trans (Runs.single ?_)).cast rfl
  have hp : (withClock R clk sr sd).popS (.inr (q, true)) (Function.update S clk L) =
      R.popS q (Function.update S clk L) := rfl
  simp only [step] at hs ⊢
  rw [hp, popS_clk hrd]
  cases hs
  simp only [withClock]
  rcases hd : R.δ q (R.popS q S).1 with _ | ⟨q', pu⟩
  · simp [liftC]
  · simp only [Option.map_some, liftC]
    congr 2
    funext j
    by_cases hj : j = clk
    · subst hj; simp [hpu _ _ _ _ hd]
    · simp [Function.update_of_ne hj]

/-- A run of `R` lifts to a run of the clocked machine, using one clock symbol per step. -/
theorem clock_lift (hrd : ∀ q, R.rd q ≠ some clk)
    (hpu : ∀ q o q' pu, R.δ q o = some (q', pu) → pu clk = []) :
    ∀ (t : ℕ) (q : Q) (S : K → List Γ) (c : Cfg K Q Γ) (l L : List Γ), R.Runs (.run q S) c t →
      l.length = t →
      (withClock R clk sr sd).Runs (.run (.inr (q, false)) (Function.update S clk (l ++ L)))
        (liftC clk (Su := Su) L c) (2 * t)
  | 0, q, S, c, l, L, h, hl => by
    unfold Runs at h; simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    rw [List.length_eq_zero_iff] at hl; subst hl
    exact Runs.refl _ _
  | t + 1, q, S, c, l, L, h, hl => by
    obtain ⟨c1, e1, h1⟩ := h.succ
    obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
      cases l with
      | nil => simp at hl
      | cons x l' => exact ⟨x, l', rfl⟩
    have hs := clock_step sr sd hrd hpu q S c1 e1 x (l' ++ L)
    cases c1 with
    | done S1 =>
      obtain ⟨rfl, rfl⟩ := h1.from_done
      have : l' = [] := by simpa using hl
      subst this
      simpa [liftC] using hs
    | run q1 S1 =>
      have h2 := clock_lift hrd hpu t q1 S1 c l' L h1 (by simpa using hl)
      exact (hs.trans h2).cast (by ring)

/-- On every configuration, the clocked machine halts within `2 |clock| + 1` steps. -/
theorem clock_total (hrd : ∀ q, R.rd q ≠ some clk)
    (hpu : ∀ q o q' pu, R.δ q o = some (q', pu) → pu clk = []) :
    ∀ (n : ℕ) (q : Q) (S : K → List Γ), (S clk).length = n →
      ∃ t ≤ 2 * n + 1, ∃ S', (withClock R clk sr sd).Runs (.run (.inr (q, false)) S) (.done S') t
  | 0, q, S, hn => by
    refine ⟨1, by omega, S, step_empty_halt (M := withClock R clk sr sd) (q := Sum.inr (q, false))
      (k := clk) rfl (List.length_eq_zero_iff.1 hn) rfl⟩
  | n + 1, q, S, hn => by
    obtain ⟨x, L, hS⟩ : ∃ x L, S clk = x :: L := by
      cases h : S clk with
      | nil => rw [h] at hn; simp at hn
      | cons x L => exact ⟨x, L, rfl⟩
    have hL : L.length = n := by rw [hS] at hn; simpa using hn
    have eS : S = Function.update S clk (x :: L) := by rw [← hS, Function.update_eq_self]
    rcases hstep : R.step (.run q S) with _ | c
    · simp [step] at hstep
    have h2 := clock_step sr sd hrd hpu q S c hstep x L
    rw [← eS] at h2
    cases c with
    | done S1 => exact ⟨2, by omega, _, h2⟩
    | run q1 S1 =>
      obtain ⟨t, ht, S', h3⟩ := clock_total hrd hpu n q1 (Function.update S1 clk L) (by simpa using hL)
      exact ⟨2 + t, by omega, S', h2.trans h3⟩

end clock

end Spec
end Machine4
