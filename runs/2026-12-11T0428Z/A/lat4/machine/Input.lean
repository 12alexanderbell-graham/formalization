import Machine4.IfaceC
import Machine4.StageABase

/-!
# Writer I, round 2: `ztm_input` and `Spec.computes_length` (run 2026-12-11T0428Z)

* `Spec.computes_length'`: a step of a stack machine pops at most one letter and pushes at most `pmax T` letters on
  each stack (`pmax T`: the maximum over the finite table `Q × Option Δ × K`), so after `t` steps every stack has at
  most `|s| + pmax T · t` letters.
* `ztm_input'`: the machine `mach` has the work tapes of `M` and one tape per stack of `T` (indexed through
  `Fin M.K ⊕ K ≃ Fin _`). A stack is a tape whose head is on the blank cell just above the top letter (cells `1, 2, …`
  hold the letters): push = write and move left (one step per letter), pop = move right, read and blank (two steps).
  Phases: `cin`/`bin` copy the input onto stack `k₀` (first letter on top); `pop1`/`pop2`/`push` simulate one step of
  `T` in `pmax T + 3` compute steps; `mk1`/`mk2` turn stack `k₁` (holding `g x`) into the tape that plays `M`'s input
  tape (the cell `0` carries a flag, so a left move at cell `0` stays); then `sim q` runs `M` step for step.
  The setup is a run of `s` compute steps to a configuration related to `M.initCfg`; related configurations have equal
  `haltProb` at every budget, so `haltProb (N + s) = haltProb N`, and `outProb` agree (monotone in the budget).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Machine4

open ReaderLat4A

namespace Inp

/-! ## Part 1: stack machines push boundedly many letters -/

section SpecLen

variable {K Q Δ : Type} [DecidableEq K]

/-- The largest number of letters pushed on one stack in one step. -/
def pmax [Fintype K] [Fintype Q] [Fintype Δ] (T : Spec K Q Δ) : ℕ :=
  Finset.univ.sup fun p : Q × Option Δ × K =>
    match T.δ p.1 p.2.1 with
    | none => 0
    | some r => (r.2 p.2.2).length

theorem pmax_le [Fintype K] [Fintype Q] [Fintype Δ] (T : Spec K Q Δ) {q : Q} {o : Option Δ} {q' : Q}
    {pu : K → List Δ} (h : T.δ q o = some (q', pu)) (k : K) : (pu k).length ≤ pmax T := by
  unfold pmax
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (q, o, k)))
  simp [h]

/-- Stack sizes. -/
def sz : Spec.Cfg K Q Δ → K → ℕ
  | .run _ S, k => (S k).length
  | .done S, k => (S k).length

theorem popS_len (T : Spec K Q Δ) (q : Q) (S : K → List Δ) (k : K) :
    ((T.popS q S).2 k).length ≤ (S k).length := by
  rcases h : T.rd q with _ | j
  · simp [Spec.popS, h]
  · simp only [Spec.popS, h, Function.update_apply]
    split_ifs with hk
    · subst hk; simp
    · exact le_rfl

theorem step_sz [Fintype K] [Fintype Q] [Fintype Δ] (T : Spec K Q Δ) {c c' : Spec.Cfg K Q Δ}
    (h : T.step c = some c') (k : K) : sz c' k ≤ sz c k + pmax T := by
  cases c with
  | done S => simp [Spec.step] at h
  | run q S =>
    simp only [Spec.step, Option.some.injEq] at h
    subst h
    have h1 := popS_len T q S k
    rcases hd : T.δ q (T.popS q S).1 with _ | ⟨q', pu⟩
    · simp only [sz]; omega
    · simp only [sz, List.length_append]
      have := pmax_le T hd k
      omega

theorem iter_none (T : Spec K Q Δ) (t : ℕ) :
    (flip bind T.step)^[t] (none : Option (Spec.Cfg K Q Δ)) = none :=
  Function.iterate_fixed rfl t

theorem runs_succ (T : Spec K Q Δ) {c c' : Spec.Cfg K Q Δ} {t : ℕ} (h : T.Runs c c' (t + 1)) :
    ∃ c2, T.step c = some c2 ∧ T.Runs c2 c' t := by
  unfold Spec.Runs at h
  rw [Function.iterate_succ_apply] at h
  have e : (flip bind T.step) (some c) = T.step c := rfl
  rw [e] at h
  rcases h2 : T.step c with _ | c2
  · rw [h2, iter_none] at h; exact absurd h (by simp)
  · rw [h2] at h; exact ⟨c2, rfl, h⟩

theorem runs_zero (T : Spec K Q Δ) {c c' : Spec.Cfg K Q Δ} (h : T.Runs c c' 0) : c = c' := by
  have : some c = some c' := h
  exact Option.some.inj this

theorem runs_sz [Fintype K] [Fintype Q] [Fintype Δ] (T : Spec K Q Δ) :
    ∀ (t : ℕ) (c c' : Spec.Cfg K Q Δ), T.Runs c c' t → ∀ k, sz c' k ≤ sz c k + pmax T * t
  | 0, c, c', h, k => by rw [runs_zero T h]; simp
  | t + 1, c, c', h, k => by
    obtain ⟨c2, h1, h2⟩ := runs_succ T h
    have := runs_sz T t c2 c' h2 k
    have := step_sz T h1 k
    rw [Nat.mul_succ]; omega

end SpecLen

end Inp

/-- Writer I (also): the output of a stack machine is at most polynomially long. -/
theorem Spec.computes_length' {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ]
    {T : Spec K Q Δ} {q₀ : Q} {emb : Bool → Δ} (hemb : Function.Injective emb) {k₀ k₁ : K}
    {f : List Bool → List Bool} {a d : ℕ} (hT : T.Computes q₀ emb k₀ k₁ f a d) :
    ∃ c : ℕ, ∀ s : List Bool, (f s).length ≤ c * (s.length + 1) ^ (d + 1) := by
  refine ⟨1 + Inp.pmax T * a, fun s => ?_⟩
  obtain ⟨t, ht, S, hr, hS⟩ := hT s
  have h1 := Inp.runs_sz T t _ _ hr k₁
  have h2 : Inp.sz (Spec.Cfg.run q₀ (Function.update (fun _ => []) k₀ (s.map emb)) : Spec.Cfg K Q Δ) k₁ ≤
      s.length := by
    simp only [Inp.sz, Function.update_apply]; split_ifs <;> simp
  have h3 : (f s).length = Inp.sz (Spec.Cfg.done S : Spec.Cfg K Q Δ) k₁ := by simp [Inp.sz, hS]
  have h4 : (s.length + 1) ^ d ≤ (s.length + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : s.length + 1 ≤ (s.length + 1) ^ (d + 1) := by
    calc s.length + 1 = (s.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : Inp.pmax T * t ≤ Inp.pmax T * a * (s.length + 1) ^ (d + 1) := by
    calc Inp.pmax T * t ≤ Inp.pmax T * (a * (s.length + 1) ^ d) := Nat.mul_le_mul_left _ ht
      _ ≤ Inp.pmax T * (a * (s.length + 1) ^ (d + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
      _ = _ := by ring
  rw [add_mul, one_mul]; omega

namespace Inp

/-! ## Part 2: the machine -/

/-- Setup states. -/
inductive Su (Q Δ : Type) (P : ℕ) where
  | cin
  | bin
  | pop1 (q : Q)
  | pop2 (q : Q)
  | push (q : Q) (o : Option Δ) (j : Fin (P + 1))
  | mk1
  | mk2
  deriving Fintype

/-- Work symbols: `M`'s symbols, stack letters, flagged first cell of the input tape. -/
abbrev Sy (Γ Δ : Type) := Γ ⊕ Δ ⊕ Option Δ

/-- Work tape indices. -/
def eI (n : ℕ) (K : Type) [Fintype K] : (Fin n ⊕ K) ≃ Fin (Fintype.card (Fin n ⊕ K)) := Fintype.equivFin _

section Defs

variable {Γ Δ : Type}

def decB [DecidableEq Δ] (emb : Bool → Δ) (d : Δ) : Option Bool :=
  if d = emb true then some true else if d = emb false then some false else none

def decS : Option (Sy Γ Δ) → Option Δ
  | some (.inr (.inl d)) => some d
  | _ => none

def decM : Option (Sy Γ Δ) → Option Γ
  | some (.inl g) => some g
  | _ => none

def decW [DecidableEq Δ] (emb : Bool → Δ) : Option (Sy Γ Δ) → Sym × Bool
  | some (.inr (.inl d)) => (decB emb d, false)
  | some (.inr (.inr o)) => (o.bind (decB emb), true)
  | _ => (none, false)

/-- Move of the input-playing tape: a left move on the flagged cell stays. -/
def mvIn : Move → Bool → SignType
  | .right, _ => 1
  | .stay, _ => 0
  | .left, true => 0
  | .left, false => -1

/-- Write and move a head-relative tape (as `ZTM.stepCompute`). -/
def mvT (A : ℤ → Option (Sy Γ Δ)) (w : Option (Sy Γ Δ) × SignType) : ℤ → Option (Sy Γ Δ) :=
  fun z => Function.update A 0 w.1 (z + (w.2 : ℤ))

variable {K : Type} [DecidableEq K]

def oneW (R : K → Option (Sy Γ Δ)) (j : K) (a : Option (Sy Γ Δ)) (m : SignType) :
    K → Option (Sy Γ Δ) × SignType :=
  fun k => if k = j then (a, m) else (R k, 0)

def keepW (R : K → Option (Sy Γ Δ)) : K → Option (Sy Γ Δ) × SignType := fun k => (R k, 0)

def pushW (R : K → Option (Sy Γ Δ)) (l : List Δ) (j : ℕ) (k : K) : Option (Sy Γ Δ) × SignType :=
  match l.reverse[j]? with
  | some d => (some (.inr (.inl d)), -1)
  | none => (R k, 0)

/-- A stack: the letters on the cells `1, 2, …` (top on `1`). -/
def stkT (l : List Δ) : ℤ → Option (Sy Γ Δ) := fun z =>
  if 1 ≤ z then (l[(z - 1).toNat]?).map (fun d => Sum.inr (Sum.inl d)) else none

/-- A bit string on the cells `0, 1, …` as stack letters. -/
def tx (emb : Bool → Δ) (l : List Bool) : ℤ → Option (Sy Γ Δ) := fun z =>
  if 0 ≤ z then (l[z.toNat]?).map (fun b => Sum.inr (Sum.inl (emb b))) else none

/-- The tape playing `M`'s input tape `y`, at absolute position `p`. -/
def Wa (emb : Bool → Δ) (y : List Bool) (p : ℤ) : Option (Sy Γ Δ) :=
  if p = 0 then some (Sum.inr (Sum.inr ((y[0]?).map emb)))
  else if 0 < p then (y[p.toNat]?).map (fun b => Sum.inr (Sum.inl (emb b))) else none

/-- ... seen from the head at `h`. -/
def Wt (emb : Bool → Δ) (y : List Bool) (h : ℕ) : ℤ → Option (Sy Γ Δ) := fun z => Wa emb y (z + h)

end Defs

section Mach

variable {Γ : Type} (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ]
  [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (k₀ k₁ : K)

/-- After the pop: halt (`mk1`) or push. -/
def nxt (q : Q) (o : Option Δ) : Su Q Δ (pmax T) :=
  match T.δ q o with
  | none => .mk1
  | some _ => .push q o ⟨0, Nat.succ_pos _⟩

/-- Setup transitions (on the stack tapes only). -/
def Dst (s : Su Q Δ (pmax T)) (a : Sym) (R : K → Option (Sy Γ Δ)) :
    (Su Q Δ (pmax T) ⊕ M.Q) × Move × (K → Option (Sy Γ Δ) × SignType) :=
  match s with
  | .cin =>
    match a with
    | some b => (.inl .cin, .right, oneW R k₀ (some (.inr (.inl (emb b)))) 1)
    | none => (.inl .bin, .stay, oneW R k₀ (R k₀) (-1))
  | .bin =>
    match R k₀ with
    | none => (.inl (.pop1 q₀), .stay, keepW R)
    | some _ => (.inl .bin, .stay, oneW R k₀ (R k₀) (-1))
  | .pop1 q =>
    match T.rd q with
    | some k => (.inl (.pop2 q), .stay, oneW R k (R k) 1)
    | none => (.inl (.pop2 q), .stay, keepW R)
  | .pop2 q =>
    match T.rd q with
    | some k => (.inl (nxt T q (decS (R k))), .stay, oneW R k none 0)
    | none => (.inl (nxt T q none), .stay, keepW R)
  | .push q o j =>
    match T.δ q o with
    | none => (.inl .mk1, .stay, keepW R)
    | some (q', pu) =>
      if h : j.val < pmax T then
        (.inl (.push q o ⟨j.val + 1, by omega⟩), .stay, fun k => pushW R (pu k) j.val k)
      else (.inl (.pop1 q'), .stay, keepW R)
  | .mk1 => (.inl .mk2, .stay, oneW R k₁ (R k₁) 1)
  | .mk2 => (.inr M.start, .stay, oneW R k₁ (some (.inr (.inr (decS (R k₁))))) 0)

/-- Simulation transitions. -/
def Dsim (q : M.Q) (R : Fin M.K ⊕ K → Option (Sy Γ Δ)) (y : Sym) :
    (Su Q Δ (pmax T) ⊕ M.Q) × Move × (Fin M.K ⊕ K → Option (Sy Γ Δ) × SignType) × Sym × Move :=
  ((.inr (M.delta q (decW emb (R (.inr k₁))).1 (fun i => decM (R (.inl i))) y).1), .stay,
    Sum.elim (fun i => (Option.map Sum.inl ((M.delta q (decW emb (R (.inr k₁))).1 (fun i => decM (R (.inl i))) y).2.2.1 i).1,
        ((M.delta q (decW emb (R (.inr k₁))).1 (fun i => decM (R (.inl i))) y).2.2.1 i).2))
      (fun k => if k = k₁ then
          (R (.inr k), mvIn (M.delta q (decW emb (R (.inr k₁))).1 (fun i => decM (R (.inl i))) y).2.1
            (decW emb (R (.inr k₁))).2)
        else (R (.inr k), 0)),
    (M.delta q (decW emb (R (.inr k₁))).1 (fun i => decM (R (.inl i))) y).2.2.2.1,
    (M.delta q (decW emb (R (.inr k₁))).1 (fun i => decM (R (.inl i))) y).2.2.2.2)

/-- All transitions, on the tapes indexed by `Fin M.K ⊕ K`. -/
def D (s : Su Q Δ (pmax T) ⊕ M.Q) (a : Sym) (R : Fin M.K ⊕ K → Option (Sy Γ Δ)) (y : Sym) :
    (Su Q Δ (pmax T) ⊕ M.Q) × Move × (Fin M.K ⊕ K → Option (Sy Γ Δ) × SignType) × Sym × Move :=
  Sum.elim
    (fun s => ((Dst M T q₀ emb k₀ k₁ s a fun k => R (.inr k)).1, (Dst M T q₀ emb k₀ k₁ s a fun k => R (.inr k)).2.1,
      Sum.elim (fun i => (R (.inl i), 0)) (Dst M T q₀ emb k₀ k₁ s a fun k => R (.inr k)).2.2, y, .stay))
    (fun q => Dsim M T emb k₁ q R y) s

/-- The machine. -/
def mach : ZTM (Sy Γ Δ) :=
  letI := M.fintypeQ
  { K := Fintype.card (Fin M.K ⊕ K)
    Q := Su Q Δ (pmax T) ⊕ M.Q
    start := .inl .cin
    kind := Sum.elim (fun _ => .compute) M.kind
    delta := fun s a r y =>
      ((D M T q₀ emb k₀ k₁ s a (fun j => r (eI M.K K j)) y).1,
       (D M T q₀ emb k₀ k₁ s a (fun j => r (eI M.K K j)) y).2.1,
       fun i => (D M T q₀ emb k₀ k₁ s a (fun j => r (eI M.K K j)) y).2.2.1 ((eI M.K K).symm i),
       (D M T q₀ emb k₀ k₁ s a (fun j => r (eI M.K K j)) y).2.2.2)
    onFlip := fun s b => Sum.elim (fun s => .inl s) (fun q => .inr (M.onFlip q b)) s
    onAnswer := fun s b => Sum.elim (fun s => .inl s) (fun q => .inr (M.onAnswer q b)) s }


end Mach

/-! ## Part 3: tapes -/

section Tapes

variable {Γ Δ : Type}

theorem readT_writeT (t : List Sym) (h j : ℕ) (s : Sym) :
    readT (writeT t h s) j = if j = h then s else readT t j := by
  unfold readT writeT
  by_cases hjh : j = h
  · subst hjh
    rw [if_pos rfl]
    split_ifs with h1
    · simp [h1]
    · have e : j - (t ++ List.replicate (j - t.length) none).length = 0 := by
        simp only [List.length_append, List.length_replicate]; omega
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate]; omega), e]
      rfl
  · rw [if_neg hjh]
    split_ifs with h1
    · simp [Ne.symm hjh]
    · by_cases hj : j < t.length
      · rw [List.append_assoc, List.getElem?_append_left hj]
      · rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_eq_none (l := t) (by omega)]
        simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate,
          List.getElem?_singleton]
        split_ifs <;> simp_all <;> omega

theorem readT_writeT_self (t : List Sym) (h j : ℕ) : readT (writeT t h (readT t h)) j = readT t j := by
  rw [readT_writeT]; split_ifs with e
  · subst e; rfl
  · rfl

theorem tapeContent_cons (s : Sym) (t : List Sym) :
    tapeContent (s :: t) = match s with
      | none => []
      | some b => b :: tapeContent t := by
  cases s <;> simp [tapeContent, List.takeWhile_cons]

theorem tapeContent_congr : ∀ (a b : List Sym), (∀ i, readT a i = readT b i) → tapeContent a = tapeContent b
  | [], [], _ => rfl
  | [], s :: t, h => by
    have h0 : s = none := by simpa [readT] using (h 0).symm
    subst h0; simp [tapeContent]
  | s :: t, [], h => by
    have h0 : s = none := by simpa [readT] using h 0
    subst h0; simp [tapeContent]
  | s :: t, s' :: t', h => by
    have h0 : s = s' := by simpa [readT] using h 0
    have h1 : ∀ i, readT t i = readT t' i := fun i => by simpa [readT] using h (i + 1)
    subst h0
    rw [tapeContent_cons, tapeContent_cons, tapeContent_congr t t' h1]

theorem mvT_keep (A : ℤ → Option (Sy Γ Δ)) : mvT A (A 0, 0) = A := by
  funext z; simp [mvT]

theorem mvT_self (A : ℤ → Option (Sy Γ Δ)) (m : SignType) : mvT A (A 0, m) = fun z => A (z + m) := by
  funext z; simp [mvT]

theorem mvT_shift (A : ℤ → Option (Sy Γ Δ)) (p : ℤ) (a : Option (Sy Γ Δ)) (m : SignType) :
    mvT (fun z => A (z + p)) (a, m) = fun z => Function.update A p a (z + (m + p)) := by
  funext z
  simp only [mvT, Function.update_apply]
  by_cases h : z + m = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; congr 1; ring

theorem oneW_mv {K : Type} [DecidableEq K] (F : K → ℤ → Option (Sy Γ Δ)) (j : K) (a : Option (Sy Γ Δ))
    (m : SignType) :
    (fun k => mvT (F k) (oneW (fun k => F k 0) j a m k)) = Function.update F j (mvT (F j) (a, m)) := by
  funext k
  by_cases h : k = j
  · subst h; simp [oneW]
  · simp only [oneW, h, if_false, Function.update_apply]; exact mvT_keep _

theorem keepW_mv {K : Type} (F : K → ℤ → Option (Sy Γ Δ)) :
    (fun k => mvT (F k) (keepW (fun k => F k 0) k)) = F :=
  funext fun k => mvT_keep _

theorem stkT_zero (l : List Δ) : (stkT l : ℤ → Option (Sy Γ Δ)) 0 = none := by simp [stkT]

theorem stkT_nil : (stkT [] : ℤ → Option (Sy Γ Δ)) = fun _ => none := by funext z; simp [stkT]

theorem decS_stkT_one (l : List Δ) : decS (stkT (Γ := Γ) l (0 + 1)) = l.head? := by
  cases l <;> simp [stkT, decS]

theorem pop_tape (l : List Δ) :
    mvT (fun z => (stkT l (z + 1) : Option (Sy Γ Δ))) (none, 0) = stkT l.tail := by
  funext z
  simp only [mvT, SignType.coe_zero, add_zero, Function.update_apply]
  split_ifs with h
  · subst h; simp [stkT]
  · unfold stkT
    by_cases hz : 1 ≤ z
    · rw [if_pos (by omega), if_pos hz]
      have e : (z + 1 - 1).toNat = (z - 1).toNat + 1 := by omega
      rw [e, List.getElem?_tail]
    · rw [if_neg hz, if_neg (by omega)]

theorem push_tape (L : List Δ) (d : Δ) :
    mvT (stkT L : ℤ → Option (Sy Γ Δ)) (some (Sum.inr (Sum.inl d)), -1) = stkT (d :: L) := by
  funext z
  simp only [mvT, SignType.coe_neg_one, Function.update_apply, stkT]
  by_cases h1 : z + -1 = 0
  · rw [if_pos h1, if_pos (by omega)]
    have : (z - 1).toNat = 0 := by omega
    simp [this]
  · rw [if_neg h1]
    by_cases h2 : 1 ≤ z + -1
    · rw [if_pos h2, if_pos (by omega)]
      have : (z - 1).toNat = (z + -1 - 1).toNat + 1 := by omega
      rw [this]; simp
    · rw [if_neg h2, if_neg (by omega)]

theorem push_step {K : Type} (R : K → Option (Sy Γ Δ)) (L l : List Δ) (j : ℕ) (k : K) (hR : R k = none) :
    mvT (stkT L) (pushW R l j k) = stkT ((l.reverse[j]?).toList ++ L) := by
  unfold pushW
  rcases h : l.reverse[j]? with _ | d
  · simp only [Option.toList_none, List.nil_append]
    rw [hR, ← stkT_zero (Γ := Γ) L, mvT_keep]
  · simp only [Option.toList_some, List.singleton_append]
    exact push_tape L d

theorem take_succ_rev {α : Type} (l : List α) (j : ℕ) :
    (l.take (j + 1)).reverse = (l[j]?).toList ++ (l.take j).reverse := by
  rw [List.take_succ, List.reverse_append]
  cases l[j]? <;> simp

theorem tx_take_succ (emb : Bool → Δ) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    Function.update (tx emb (x.take i) : ℤ → Option (Sy Γ Δ)) (i : ℤ) (some (Sum.inr (Sum.inl (emb x[i])))) =
      tx emb (x.take (i + 1)) := by
  funext z
  unfold tx
  rw [Function.update_apply]
  by_cases h1 : z = (i : ℤ)
  · subst h1; simp [List.getElem?_take, hi]
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ z
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h2
      have : n ≠ i := by omega
      simp only [if_pos h2, Int.toNat_natCast, List.getElem?_take]
      split_ifs <;> first | rfl | omega
    · simp [h2]

theorem tx_nil (emb : Bool → Δ) : (tx emb [] : ℤ → Option (Sy Γ Δ)) = fun _ => none := by
  funext z; simp [tx]

theorem tx_stkT (emb : Bool → Δ) (x : List Bool) :
    (fun z => (tx emb x (z - 1) : Option (Sy Γ Δ))) = stkT (x.map emb) := by
  funext z
  unfold tx stkT
  by_cases h : 1 ≤ z
  · rw [if_pos (by omega), if_pos h, List.getElem?_map]
    cases x[(z - 1).toNat]? <;> rfl
  · rw [if_neg (by omega), if_neg h]

theorem decB_emb [DecidableEq Δ] (emb : Bool → Δ) (hemb : Function.Injective emb) (b : Bool) :
    decB emb (emb b) = some b := by
  cases b
  · have : emb false ≠ emb true := fun h => by cases hemb h
    simp [decB, this]
  · simp [decB]

theorem Wt_read [DecidableEq Δ] (emb : Bool → Δ) (hemb : Function.Injective emb) (y : List Bool) (h : ℕ) :
    decW (Γ := Γ) emb (Wt emb y h 0) = (y[h]?, decide (h = 0)) := by
  unfold Wt Wa
  by_cases h0 : h = 0
  · subst h0
    simp only [Nat.cast_zero, add_zero, if_pos rfl, decW, decide_true]
    cases y[0]? <;> simp [decB_emb emb hemb]
  · rw [if_neg (by omega), if_pos (by omega)]
    have : ((0 : ℤ) + h).toNat = h := by omega
    rw [this]
    cases y[h]? <;> simp [decW, decB_emb emb hemb, h0]

theorem Wt_move (emb : Bool → Δ) (y : List Bool) (h : ℕ) (mi : Move) :
    (fun z => (Wt emb y h (z + (mvIn mi (decide (h = 0)) : ℤ)) : Option (Sy Γ Δ))) = Wt emb y (mi.apply h) := by
  funext z
  unfold Wt
  congr 1
  by_cases h0 : h = 0
  · have e : decide (h = 0) = true := by simp [h0]
    rw [e]
    cases mi <;> simp only [mvIn, Move.apply, SignType.coe_one, SignType.coe_zero, SignType.coe_neg_one] <;> omega
  · have e : decide (h = 0) = false := by simp [h0]
    rw [e]
    cases mi <;> simp only [mvIn, Move.apply, SignType.coe_one, SignType.coe_zero, SignType.coe_neg_one] <;> omega

theorem mark_tape (emb : Bool → Δ) (y : List Bool) :
    mvT (fun z => (stkT (y.map emb) (z + 1) : Option (Sy Γ Δ)))
      (some (Sum.inr (Sum.inr (decS (stkT (Γ := Γ) (y.map emb) (0 + 1))))), 0) = Wt emb y 0 := by
  funext z
  have h0 : decS (stkT (Γ := Γ) (y.map emb) (0 + 1)) = (y[0]?).map emb := by
    rw [decS_stkT_one]; cases y <;> rfl
  rw [h0]
  simp only [mvT, SignType.coe_zero, add_zero, Function.update_apply, Wt, Wa, Nat.cast_zero]
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz, if_neg hz]
    unfold stkT
    by_cases hp : 0 < z
    · rw [if_pos (by omega), if_pos hp]
      have : (z + 1 - 1).toNat = z.toNat := by omega
      rw [this, List.getElem?_map]; cases y[z.toNat]? <;> rfl
    · rw [if_neg (by omega), if_neg hp]

theorem map_upd (A : ℤ → Option Γ) (w : Option Γ) (m : SignType) :
    mvT (fun z => (Option.map Sum.inl (A z) : Option (Sy Γ Δ))) (Option.map Sum.inl w, m) =
      fun z => Option.map Sum.inl (Function.update A 0 w (z + m)) := by
  funext z
  simp only [mvT, Function.update_apply]
  split_ifs <;> rfl

theorem iSup_shift {a : ℕ → ℝ} (ha : Monotone a) (s : ℕ) : ⨆ N, a (N + s) = ⨆ N, a N := by
  by_cases hb : BddAbove (Set.range a)
  · have hb' : BddAbove (Set.range fun N => a (N + s)) := by
      obtain ⟨B, hB⟩ := hb
      exact ⟨B, by rintro _ ⟨N, rfl⟩; exact hB ⟨N + s, rfl⟩⟩
    apply le_antisymm
    · exact ciSup_le fun N => le_ciSup hb (N + s)
    · exact ciSup_le fun N => le_trans (ha (Nat.le_add_right N s)) (le_ciSup hb' N)
  · have hb' : ¬ BddAbove (Set.range fun N => a (N + s)) := by
      rintro ⟨B, hB⟩
      apply hb
      exact ⟨B, by rintro _ ⟨N, rfl⟩; exact le_trans (ha (Nat.le_add_right N s)) (hB ⟨N, rfl⟩)⟩
    rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb']

end Tapes

/-! ## Part 4: runs of the machine -/

section Run

variable {Γ : Type} (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ]
  [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (k₀ k₁ : K)

local notation "𝕄" => mach M T q₀ emb k₀ k₁
local notation "𝓔" => eI M.K K

/-- The stack tapes. -/
def stk (c : (𝕄).Cfg) : K → ℤ → Option (Sy Γ Δ) := fun k => c.work (𝓔 (Sum.inr k))

local notation "𝕊" => stk M T q₀ emb k₀ k₁

/-- During the setup: `M`'s tapes blank, the query tape blank with its head on `0`. -/
structure Base (c : (𝕄).Cfg) : Prop where
  qh : c.qryHead = 0
  qry : ∀ i, readT c.qry i = none
  tp : ∀ i, c.work (𝓔 (Sum.inl i)) = fun _ => none

local notation "𝔅" => Base M T q₀ emb k₀ k₁

theorem stepG (x : List Bool) (c : (𝕄).Cfg) {q' : Su Q Δ (pmax T) ⊕ M.Q} {mi : Move}
    {W : Fin M.K ⊕ K → Option (Sy Γ Δ) × SignType} {y' : Sym} {mq : Move}
    (h : D M T q₀ emb k₀ k₁ c.q (x[c.inHead]?) (fun j => c.work (𝓔 j) 0) (readT c.qry c.qryHead) =
      (q', mi, W, y', mq)) :
    (𝕄).stepCompute x c = ⟨q', mi.apply c.inHead, fun i => mvT (c.work i) (W ((𝓔).symm i)),
      writeT c.qry c.qryHead y', mq.apply c.qryHead⟩ := by
  have h' : (𝕄).delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) =
      (q', mi, fun i => W ((𝓔).symm i), y', mq) := by
    dsimp only [mach]
    rw [h]
  unfold ZTM.stepCompute
  rw [h']
  rfl

theorem setup_step (x : List Bool) {c : (𝕄).Cfg} {s : Su Q Δ (pmax T)} {q' : Su Q Δ (pmax T) ⊕ M.Q}
    {mi : Move} {Wk : K → Option (Sy Γ Δ) × SignType} (hq : c.q = Sum.inl s) (hB : 𝔅 c)
    (hD : Dst M T q₀ emb k₀ k₁ s (x[c.inHead]?) (fun k => 𝕊 c k 0) = (q', mi, Wk)) :
    ∃ c2, SA.Steps (𝕄) x 1 c c2 ∧ 𝔅 c2 ∧ c2.q = q' ∧ c2.inHead = mi.apply c.inHead ∧
      𝕊 c2 = fun k => mvT (𝕊 c k) (Wk k) := by
  have hD' : D M T q₀ emb k₀ k₁ c.q (x[c.inHead]?) (fun j => c.work (𝓔 j) 0) (readT c.qry c.qryHead) =
      (q', mi, Sum.elim (fun i => (c.work (𝓔 (Sum.inl i)) 0, 0)) Wk, readT c.qry c.qryHead, .stay) := by
    rw [hq]
    simp only [D, Sum.elim_inl]
    simp only [stk] at hD
    rw [hD]
  have e := stepG M T q₀ emb k₀ k₁ x c hD'
  refine ⟨_, SA.Steps.one (by rw [hq]; rfl) rfl, ?_, by rw [e], by rw [e], ?_⟩ <;> rw [e]
  · refine ⟨hB.qh, fun i => ?_, fun i => ?_⟩
    · show readT (writeT c.qry c.qryHead (readT c.qry c.qryHead)) i = none
      rw [readT_writeT_self]; exact hB.qry i
    · show mvT (c.work (𝓔 (Sum.inl i))) (Sum.elim _ Wk ((𝓔).symm (𝓔 (Sum.inl i)))) = _
      rw [Equiv.symm_apply_apply, Sum.elim_inl, mvT_keep]; exact hB.tp i
  · funext k
    simp only [stk, Equiv.symm_apply_apply, Sum.elim_inr]

/-! ### Copy the input onto stack `k₀` -/

theorem m_cin (x : List Bool) : ∀ (t i : ℕ) (c : (𝕄).Cfg), i + t = x.length → c.q = Sum.inl Su.cin →
    c.inHead = i → 𝔅 c →
    𝕊 c = Function.update (fun _ _ => none) k₀ (fun z => tx emb (x.take i) (z + i)) →
    ∃ c', SA.Steps (𝕄) x (t + 1) c c' ∧ 𝔅 c' ∧ c'.q = Sum.inl Su.bin ∧
      𝕊 c' = Function.update (fun _ _ => none) k₀ (fun z => tx emb x (z + ((x.length : ℤ) - 1)))
  | 0, i, c, hi, hq, hh, hB, hS => by
    have hi' : i = x.length := by omega
    subst hi'
    have hread : x[c.inHead]? = none := by rw [hh]; simp
    obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl Su.bin)
      (mi := .stay) (Wk := oneW (fun k => 𝕊 c k 0) k₀ (𝕊 c k₀ 0) (-1)) (by rw [hread]; rfl)
    refine ⟨c2, st, hB2, hq2, ?_⟩
    rw [hS2, oneW_mv, mvT_self, hS, Function.update_idem, Function.update_self, List.take_length]
    congr 1; funext z; congr 1; simp only [SignType.coe_neg_one]; ring
  | t + 1, i, c, hi, hq, hh, hB, hS => by
    have hil : i < x.length := by omega
    have hread : x[c.inHead]? = some x[i] := by rw [hh]; simp [hil]
    obtain ⟨c2, st, hB2, hq2, hh2, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl Su.cin)
      (mi := .right) (Wk := oneW (fun k => 𝕊 c k 0) k₀ (some (Sum.inr (Sum.inl (emb x[i])))) 1)
      (by rw [hread]; rfl)
    have hS2' : 𝕊 c2 = Function.update (fun _ _ => none) k₀
        (fun z => tx emb (x.take (i + 1)) (z + ((i + 1 : ℕ) : ℤ))) := by
      rw [hS2, oneW_mv, hS, Function.update_idem, Function.update_self, mvT_shift, tx_take_succ emb x i hil]
      congr 1; funext z; congr 1; simp only [SignType.coe_one, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨c', st', h1, h2, h3⟩ := m_cin x t (i + 1) c2 (by omega) hq2 (by rw [hh2, hh]; rfl) hB2 hS2'
    exact ⟨c', SA.Steps.trans' st st' (by omega), h1, h2, h3⟩

theorem m_bin (x : List Bool) : ∀ (t : ℕ) (c : (𝕄).Cfg), t ≤ x.length → c.q = Sum.inl Su.bin → 𝔅 c →
    𝕊 c = Function.update (fun _ _ => none) k₀ (fun z => tx emb x (z + ((t : ℤ) - 1))) →
    ∃ c', SA.Steps (𝕄) x (t + 1) c c' ∧ 𝔅 c' ∧ c'.q = Sum.inl (Su.pop1 q₀) ∧
      𝕊 c' = Function.update (fun _ _ => none) k₀ (fun z => tx emb x (z - 1))
  | 0, c, _, hq, hB, hS => by
    have hread : 𝕊 c k₀ 0 = none := by rw [hS]; simp [tx]
    obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl (Su.pop1 q₀))
      (mi := .stay) (Wk := keepW (fun k => 𝕊 c k 0)) (by simp only [Dst, hread])
    refine ⟨c2, st, hB2, hq2, ?_⟩
    rw [hS2, keepW_mv, hS]
    congr 1
  | t + 1, c, ht, hq, hB, hS => by
    have hread : 𝕊 c k₀ 0 = some (Sum.inr (Sum.inl (emb x[t]))) := by
      rw [hS, Function.update_self]
      have e : (0 : ℤ) + (((t + 1 : ℕ) : ℤ) - 1) = (t : ℤ) := by push_cast; ring
      have hlt : t < x.length := by omega
      simp only [e, tx]
      rw [if_pos (by omega), Int.toNat_natCast, List.getElem?_eq_getElem hlt]
      rfl
    obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl Su.bin)
      (mi := .stay) (Wk := oneW (fun k => 𝕊 c k 0) k₀ (𝕊 c k₀ 0) (-1)) (by simp only [Dst, hread])
    have hS2' : 𝕊 c2 = Function.update (fun _ _ => none) k₀ (fun z => tx emb x (z + ((t : ℤ) - 1))) := by
      rw [hS2, oneW_mv, mvT_self, hS, Function.update_idem, Function.update_self]
      congr 1; funext z; congr 1; simp only [SignType.coe_neg_one, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨c', st', h1, h2, h3⟩ := m_bin x t c2 (by omega) hq2 hB2 hS2'
    exact ⟨c', SA.Steps.trans' st st' (by omega), h1, h2, h3⟩

/-! ### Simulate `T` -/

/-- The state of the setup reached for a configuration of `T`. -/
def phase : Spec.Cfg K Q Δ → Su Q Δ (pmax T)
  | .run q _ => .pop1 q
  | .done _ => .mk1

/-- The stks of a configuration of `T`. -/
def stks : Spec.Cfg K Q Δ → K → List Δ
  | .run _ S => S
  | .done S => S

/-- `c` simulates the configuration `cf` of `T`. -/
abbrev TR (c : (𝕄).Cfg) (cf : Spec.Cfg K Q Δ) : Prop :=
  𝔅 c ∧ c.q = Sum.inl (phase T cf) ∧ 𝕊 c = fun k => stkT (stks cf k)

local notation "𝔗" => TR M T q₀ emb k₀ k₁

theorem m_setup (x : List Bool) : ∃ c, SA.Steps (𝕄) x (2 * x.length + 2) (𝕄).initCfg c ∧
    𝔗 c (.run q₀ (Function.update (fun _ => []) k₀ (x.map emb))) := by
  have hB0 : 𝔅 (𝕄).initCfg := ⟨rfl, fun i => by simp [ZTM.initCfg, readT], fun i => rfl⟩
  have hS0 : 𝕊 (𝕄).initCfg = Function.update (fun _ _ => none) k₀ (fun z => tx emb (x.take 0) (z + (0 : ℕ))) := by
    funext k z
    simp only [List.take_zero, tx_nil, Function.update_apply]
    split_ifs <;> rfl
  obtain ⟨c1, s1, hB1, hq1, hS1⟩ := m_cin M T q₀ emb k₀ k₁ x x.length 0 (𝕄).initCfg (by omega) rfl rfl hB0 hS0
  obtain ⟨c2, s2, hB2, hq2, hS2⟩ := m_bin M T q₀ emb k₀ k₁ x x.length c1 le_rfl hq1 hB1 hS1
  refine ⟨c2, SA.Steps.trans' s1 s2 (by omega), hB2, hq2, ?_⟩
  rw [hS2]
  funext k
  by_cases h : k = k₀
  · subst h
    simp only [Function.update_self, stks]
    rw [← tx_stkT emb x]
  · simp only [Function.update_apply, h, if_false, stks, stkT_nil]

theorem m_pop (x : List Bool) {c : (𝕄).Cfg} {q : Q} {S : K → List Δ} (hq : c.q = Sum.inl (Su.pop1 q))
    (hB : 𝔅 c) (hS : 𝕊 c = fun k => stkT (S k)) :
    ∃ c', SA.Steps (𝕄) x 2 c c' ∧ 𝔅 c' ∧ c'.q = Sum.inl (nxt T q (T.popS q S).1) ∧
      𝕊 c' = fun k => stkT ((T.popS q S).2 k) := by
  rcases hr : T.rd q with _ | k
  · obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl (Su.pop2 q))
      (mi := .stay) (Wk := keepW (fun k => 𝕊 c k 0)) (by simp only [Dst, hr])
    rw [keepW_mv] at hS2
    obtain ⟨c3, st3, hB3, hq3, -, hS3⟩ := setup_step M T q₀ emb k₀ k₁ x hq2 hB2
      (q' := Sum.inl (nxt T q none)) (mi := .stay) (Wk := keepW (fun k => 𝕊 c2 k 0)) (by simp only [Dst, hr])
    rw [keepW_mv] at hS3
    refine ⟨c3, SA.Steps.trans' st st3 rfl, hB3, ?_, ?_⟩
    · rw [hq3]; simp only [Spec.popS, hr] <;> rfl
    · rw [hS3, hS2, hS]; simp only [Spec.popS, hr] <;> rfl
  · obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl (Su.pop2 q))
      (mi := .stay) (Wk := oneW (fun k => 𝕊 c k 0) k (𝕊 c k 0) 1) (by simp only [Dst, hr])
    rw [oneW_mv, mvT_self] at hS2
    have hk : 𝕊 c2 k = fun z => stkT (S k) (z + 1) := by
      rw [hS2, Function.update_self, hS]; funext z; simp only [SignType.coe_one]
    obtain ⟨c3, st3, hB3, hq3, -, hS3⟩ := setup_step M T q₀ emb k₀ k₁ x hq2 hB2
      (q' := Sum.inl (nxt T q (decS (𝕊 c2 k 0)))) (mi := .stay) (Wk := oneW (fun k => 𝕊 c2 k 0) k none 0)
      (by simp only [Dst, hr])
    rw [oneW_mv, hk] at hS3
    refine ⟨c3, SA.Steps.trans' st st3 rfl, hB3, ?_, ?_⟩
    · rw [hq3, hk]
      simp only [Spec.popS, hr]
      rw [decS_stkT_one]
    · rw [hS3, pop_tape, hS2, hS]
      funext k'
      simp only [Spec.popS, hr, Function.update_apply]
      split_ifs with h
      · subst h; rfl
      · rfl

theorem m_push (x : List Bool) {q q' : Q} {o : Option Δ} {pu : K → List Δ} {S1 : K → List Δ}
    (hδ : T.δ q o = some (q', pu)) :
    ∀ (t j : ℕ) (hj : j < pmax T + 1) (c : (𝕄).Cfg), j + t = pmax T → c.q = Sum.inl (Su.push q o ⟨j, hj⟩) →
      𝔅 c → 𝕊 c = (fun k => stkT (((pu k).reverse.take j).reverse ++ S1 k)) →
      ∃ c', SA.Steps (𝕄) x (t + 1) c c' ∧ 𝔅 c' ∧ c'.q = Sum.inl (Su.pop1 q') ∧
        𝕊 c' = fun k => stkT (pu k ++ S1 k)
  | 0, j, hj, c, hjt, hq, hB, hS => by
    have hjP : ¬ j < pmax T := by omega
    obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB (q' := Sum.inl (Su.pop1 q'))
      (mi := .stay) (Wk := keepW (fun k => 𝕊 c k 0)) (by simp [Dst, hδ, hjP])
    refine ⟨c2, st, hB2, hq2, ?_⟩
    rw [hS2, keepW_mv, hS]
    funext k
    rw [List.take_of_length_le (by have := pmax_le T hδ k; simp; omega), List.reverse_reverse]
  | t + 1, j, hj, c, hjt, hq, hB, hS => by
    have hjP : j < pmax T := by omega
    obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x hq hB
      (q' := Sum.inl (Su.push q o ⟨j + 1, by omega⟩)) (mi := .stay)
      (Wk := fun k => pushW (fun k => 𝕊 c k 0) (pu k) j k) (by simp [Dst, hδ, hjP])
    have hS2' : 𝕊 c2 = fun k => stkT (((pu k).reverse.take (j + 1)).reverse ++ S1 k) := by
      rw [hS2, hS]
      funext k
      dsimp only
      rw [push_step (fun k => stkT (((pu k).reverse.take j).reverse ++ S1 k) 0) _ _ j k (stkT_zero _),
        take_succ_rev, List.append_assoc]
    obtain ⟨c', st', h1, h2, h3⟩ := m_push x hδ t (j + 1) (by omega) c2 (by omega) hq2 hB2 hS2'
    exact ⟨c', SA.Steps.trans' st st' (by omega), h1, h2, h3⟩

theorem m_tstep (x : List Bool) {c : (𝕄).Cfg} {q : Q} {S : K → List Δ} {c2 : Spec.Cfg K Q Δ}
    (hR : 𝔗 c (.run q S)) (hs : T.step (.run q S) = some c2) :
    ∃ j ≤ pmax T + 3, ∃ c', SA.Steps (𝕄) x j c c' ∧ 𝔗 c' c2 := by
  obtain ⟨hB, hq, hS⟩ := hR
  simp only [phase, stks] at hq hS
  obtain ⟨c3, st, hB3, hq3, hS3⟩ := m_pop M T q₀ emb k₀ k₁ x hq hB hS
  simp only [Spec.step, Option.some.injEq] at hs
  rcases hδ : T.δ q (T.popS q S).1 with _ | ⟨q', pu⟩
  · simp only [hδ] at hs
    subst hs
    refine ⟨2, by omega, c3, st, hB3, ?_, hS3⟩
    rw [hq3]; simp only [nxt, hδ, phase] <;> rfl
  · simp only [hδ] at hs
    subst hs
    have hq3' : c3.q = Sum.inl (Su.push q (T.popS q S).1 ⟨0, by omega⟩) := by
      rw [hq3]; simp only [nxt, hδ] <;> rfl
    obtain ⟨c4, st4, hB4, hq4, hS4⟩ := m_push M T q₀ emb k₀ k₁ x hδ (S1 := (T.popS q S).2) (pmax T) 0
      (by omega) c3 (by omega) hq3' hB3 (by rw [hS3]; simp)
    exact ⟨2 + (pmax T + 1), by omega, c4, SA.Steps.trans st st4, hB4, hq4, hS4⟩

theorem m_trun (x : List Bool) (Sf : K → List Δ) : ∀ (t : ℕ) (cf : Spec.Cfg K Q Δ) (c : (𝕄).Cfg),
    T.Runs cf (.done Sf) t → 𝔗 c cf →
    ∃ j ≤ (pmax T + 3) * t, ∃ c', SA.Steps (𝕄) x j c c' ∧ 𝔗 c' (.done Sf)
  | 0, cf, c, h, hR => by
    obtain rfl := runs_zero T h
    exact ⟨0, le_rfl, c, SA.Steps.zero, hR⟩
  | t + 1, cf, c, h, hR => by
    obtain ⟨c2, h1, h2⟩ := runs_succ T h
    cases cf with
    | done S => simp [Spec.step] at h1
    | run q S =>
      obtain ⟨j, hj, c', st, hR'⟩ := m_tstep M T q₀ emb k₀ k₁ x hR h1
      obtain ⟨j', hj', c'', st', hR''⟩ := m_trun x Sf t c2 c' h2 hR'
      exact ⟨j + j', by rw [Nat.mul_succ]; omega, c'', SA.Steps.trans st st', hR''⟩

/-! ### Simulate `M` -/

/-- `c'` simulates `M`'s configuration `c` on the input `y`. -/
structure SR (y : List Bool) (c' : (𝕄).Cfg) (c : M.Cfg) : Prop where
  q : c'.q = Sum.inr c.q
  tp : ∀ i, c'.work (𝓔 (Sum.inl i)) = fun z => Option.map Sum.inl (c.work i z)
  inp : c'.work (𝓔 (Sum.inr k₁)) = Wt emb y c.inHead
  qry : ∀ i, readT c'.qry i = readT c.qry i
  qh : c'.qryHead = c.qryHead

local notation "𝓡" => SR M T q₀ emb k₀ k₁

theorem m_mark (x y : List Bool) {c : (𝕄).Cfg} {S : K → List Δ} (hR : 𝔗 c (.done S))
    (hy : S k₁ = y.map emb) : ∃ c', SA.Steps (𝕄) x 2 c c' ∧ 𝓡 y c' M.initCfg := by
  obtain ⟨hB, hq, hS⟩ := hR
  simp only [phase, stks] at hq hS
  obtain ⟨c2, st, hB2, hq2, -, hS2⟩ := setup_step M T q₀ emb k₀ k₁ x (s := Su.mk1) hq hB
    (q' := Sum.inl Su.mk2) (mi := .stay) (Wk := oneW (fun k => 𝕊 c k 0) k₁ (𝕊 c k₁ 0) 1) (by simp only [Dst])
  rw [oneW_mv, mvT_self] at hS2
  obtain ⟨c3, st3, hB3, hq3, -, hS3⟩ := setup_step M T q₀ emb k₀ k₁ x (s := Su.mk2) hq2 hB2
    (q' := Sum.inr M.start) (mi := .stay)
    (Wk := oneW (fun k => 𝕊 c2 k 0) k₁ (some (Sum.inr (Sum.inr (decS (𝕊 c2 k₁ 0))))) 0) (by simp only [Dst])
  rw [oneW_mv] at hS3
  refine ⟨c3, SA.Steps.trans' st st3 rfl, ⟨hq3, fun i => ?_, ?_, fun i => ?_, hB3.qh⟩⟩
  · rw [hB3.tp i]; rfl
  · show 𝕊 c3 k₁ = Wt emb y 0
    have e : 𝕊 c3 k₁ = mvT (fun z => stkT (S k₁) (z + 1))
        (some (Sum.inr (Sum.inr (decS (stkT (Γ := Γ) (S k₁) (0 + 1))))), 0) := by
      rw [hS3, Function.update_self, hS2, Function.update_self, hS]
      simp only [SignType.coe_one]
    rw [e, hy]
    exact mark_tape emb y
  · rw [hB3.qry i]; simp [ZTM.initCfg, readT]

theorem sim_step (x y : List Bool) (hemb : Function.Injective emb) {c' : (𝕄).Cfg} {c : M.Cfg}
    (hR : 𝓡 y c' c) : 𝓡 y ((𝕄).stepCompute x c') (M.stepCompute y c) := by
  obtain ⟨hq, htp, hinp, hqry, hqh⟩ := hR
  have hu : decW emb (c'.work (𝓔 (Sum.inr k₁)) 0) = (y[c.inHead]?, decide (c.inHead = 0)) := by
    rw [hinp]; exact Wt_read emb hemb y c.inHead
  have hm : ∀ i, decM (c'.work (𝓔 (Sum.inl i)) 0) = c.work i 0 := fun i => by
    rw [htp]; dsimp only; cases c.work i 0 <;> rfl
  have hy : readT c'.qry c'.qryHead = readT c.qry c.qryHead := by rw [hqh, hqry]
  rcases hd : M.delta c.q (y[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) with
    ⟨q', mi, w, y', mq⟩
  have hM : M.stepCompute y c = ⟨q', mi.apply c.inHead, fun i z => Function.update (c.work i) 0 (w i).1
      (z + (w i).2), writeT c.qry c.qryHead y', mq.apply c.qryHead⟩ := by
    unfold ZTM.stepCompute; rw [hd]
  have hD : D M T q₀ emb k₀ k₁ c'.q (x[c'.inHead]?) (fun j => c'.work (𝓔 j) 0) (readT c'.qry c'.qryHead) =
      (Sum.inr q', .stay, Sum.elim (fun i => (Option.map Sum.inl (w i).1, (w i).2))
        (fun k => if k = k₁ then (c'.work (𝓔 (Sum.inr k)) 0, mvIn mi (decide (c.inHead = 0)))
          else (c'.work (𝓔 (Sum.inr k)) 0, 0)), y', mq) := by
    rw [hq]
    simp only [D, Dsim, Sum.elim_inr, hu, hm, hy, hd]
  rw [stepG M T q₀ emb k₀ k₁ x c' hD, hM]
  refine ⟨rfl, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · dsimp only
    rw [Equiv.symm_apply_apply, Sum.elim_inl, htp i, map_upd]
  · dsimp only
    rw [Equiv.symm_apply_apply, Sum.elim_inr, if_pos rfl, hinp, mvT_self]
    exact Wt_move emb y c.inHead mi
  · dsimp only
    rw [readT_writeT, readT_writeT, hqh, hqry]
  · dsimp only
    rw [hqh]

theorem kind_eq {y : List Bool} {c' : (𝕄).Cfg} {c : M.Cfg} (hR : 𝓡 y c' c) : (𝕄).kind c'.q = M.kind c.q := by
  rw [hR.q]; rfl

theorem flip_rel {y : List Bool} {c' : (𝕄).Cfg} {c : M.Cfg} (hR : 𝓡 y c' c) (b : Bool) :
    𝓡 y { c' with q := (𝕄).onFlip c'.q b } { c with q := M.onFlip c.q b } :=
  ⟨by show (𝕄).onFlip c'.q b = _; rw [hR.q]; rfl, hR.tp, hR.inp, hR.qry, hR.qh⟩

theorem answer_rel {y : List Bool} {c' : (𝕄).Cfg} {c : M.Cfg} (hR : 𝓡 y c' c) (b : Bool) :
    𝓡 y { c' with q := (𝕄).onAnswer c'.q b } { c with q := M.onAnswer c.q b } :=
  ⟨by show (𝕄).onAnswer c'.q b = _; rw [hR.q]; rfl, hR.tp, hR.inp, hR.qry, hR.qh⟩

theorem haltProb_eq (hemb : Function.Injective emb) (O : StatelessOracle) (x y : List Bool) (out : Bool) :
    ∀ (N : ℕ) (c' : (𝕄).Cfg) (c : M.Cfg), 𝓡 y c' c →
      (𝕄).haltProb O x out N c' = M.haltProb O y out N c := by
  intro N
  induction N with
  | zero =>
    intro c' c hR
    simp only [ZTM.haltProb]
    rw [kind_eq M T q₀ emb k₀ k₁ hR]
  | succ N ih =>
    intro c' c hR
    simp only [ZTM.haltProb]
    rw [kind_eq M T q₀ emb k₀ k₁ hR]
    cases M.kind c.q
    · exact ih _ _ (sim_step M T q₀ emb k₀ k₁ x y hemb hR)
    · rw [ih _ _ (flip_rel M T q₀ emb k₀ k₁ hR false), ih _ _ (flip_rel M T q₀ emb k₀ k₁ hR true)]
    · rw [ih _ _ (answer_rel M T q₀ emb k₀ k₁ hR false), ih _ _ (answer_rel M T q₀ emb k₀ k₁ hR true),
        tapeContent_congr _ _ hR.qry]
    · rfl
    · rfl

theorem haltsWithin_of (hemb : Function.Injective emb) (x y : List Bool) :
    ∀ (N : ℕ) (c' : (𝕄).Cfg) (c : M.Cfg), 𝓡 y c' c →
      M.haltsWithin y N c → (𝕄).haltsWithin x N c' := by
  intro N
  induction N with
  | zero =>
    intro c' c hR h
    simp only [ZTM.haltsWithin] at h ⊢
    rw [kind_eq M T q₀ emb k₀ k₁ hR]
    exact h
  | succ N ih =>
    intro c' c hR h
    simp only [ZTM.haltsWithin] at h ⊢
    rw [kind_eq M T q₀ emb k₀ k₁ hR]
    cases hk : M.kind c.q <;> rw [hk] at h
    · exact ih _ _ (sim_step M T q₀ emb k₀ k₁ x y hemb hR) h
    · exact fun b => ih _ _ (flip_rel M T q₀ emb k₀ k₁ hR b) (h b)
    · exact fun b => ih _ _ (answer_rel M T q₀ emb k₀ k₁ hR b) (h b)
    · trivial
    · trivial

theorem reach (hemb : Function.Injective emb) (g : List Bool → List Bool) (a d : ℕ)
    (hT : T.Computes q₀ emb k₀ k₁ g a d) (x : List Bool) :
    ∃ s c1, s ≤ 2 * x.length + 4 + (pmax T + 3) * (a * (x.length + 1) ^ d) ∧
      SA.Steps (𝕄) x s (𝕄).initCfg c1 ∧ 𝓡 (g x) c1 M.initCfg := by
  obtain ⟨t, ht, S, hr, hS⟩ := hT x
  obtain ⟨c1, st1, hR1⟩ := m_setup M T q₀ emb k₀ k₁ x
  obtain ⟨j, hj, c2, st2, hR2⟩ := m_trun M T q₀ emb k₀ k₁ x S t _ c1 hr hR1
  obtain ⟨c3, st3, hR3⟩ := m_mark M T q₀ emb k₀ k₁ x (g x) hR2 hS
  refine ⟨2 * x.length + 2 + j + 2, c3, ?_, (st1.trans st2).trans st3, hR3⟩
  have : (pmax T + 3) * t ≤ (pmax T + 3) * (a * (x.length + 1) ^ d) := Nat.mul_le_mul_left _ ht
  omega

end Run

end Inp

open Inp in
/-- Writer I. -/
theorem ztm_input' {Γ : Type} [Fintype Γ] (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [Fintype Δ] [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (hemb : Function.Injective emb)
    (k₀ k₁ : K) (g : List Bool → List Bool) (a d : ℕ) (hT : T.Computes q₀ emb k₀ k₁ g a d) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : ZTM Γ') (b : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O (g x) out) ∧
      ∀ N : ℕ, M.haltsWithin (g x) N M.initCfg →
        M'.haltsWithin x (b * (N + x.length + 1) ^ (d + 1)) M'.initCfg := by
  refine ⟨Sy Γ Δ, inferInstance, mach M T q₀ emb k₀ k₁, 4 + (pmax T + 3) * a, fun x => ?_⟩
  obtain ⟨s, c1, hs, hst, hR⟩ := reach M T q₀ emb k₀ k₁ hemb g a d hT x
  refine ⟨fun O out => ?_, fun N hN => ?_⟩
  · unfold ZTM.outProb
    have hmono : Monotone fun n => (mach M T q₀ emb k₀ k₁).haltProb O x out n (mach M T q₀ emb k₀ k₁).initCfg :=
      monotone_nat_of_le_succ fun n => SA.hp_mono _ O x out n _
    refine (iSup_shift hmono s).symm.trans (iSup_congr fun N => ?_)
    rw [SA.Steps.hp O out hst N]
    exact haltProb_eq M T q₀ emb k₀ k₁ hemb O x (g x) out N _ _ hR
  · have h1 := haltsWithin_of M T q₀ emb k₀ k₁ hemb x (g x) N _ _ hR hN
    have h2 := SA.Steps.hw hst N h1
    refine SA.hw_mono' _ x h2 ?_
    have hX1 : N + x.length + 1 ≤ (N + x.length + 1) ^ (d + 1) := by
      calc N + x.length + 1 = (N + x.length + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have hX2 : (x.length + 1) ^ d ≤ (N + x.length + 1) ^ (d + 1) :=
      le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) (by omega))
    have hX3 : (pmax T + 3) * (a * (x.length + 1) ^ d) ≤ (pmax T + 3) * a * (N + x.length + 1) ^ (d + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX2)
    rw [add_mul]
    omega

end Machine4

example : type_of% @Machine4.ztm_input' = type_of% @Machine4.ztm_input := rfl
example : type_of% @Machine4.Spec.computes_length' = type_of% @Machine4.Spec.computes_length := rfl

#print axioms Machine4.ztm_input'
#print axioms Machine4.Spec.computes_length'
