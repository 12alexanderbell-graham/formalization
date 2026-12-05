import Closure.VCAIface
import Closure.StackMachines

/-!
# O155 reader A, Vertex Cover: the output converter `ExplicitGraph.bits → encSGraph` (run 2026-12-05T0028Z)

Stack machine (`StackMachine.Spec`, stacks `Fin 5`): 0 input, 1 accumulator (output so far, reversed), 2 scratch,
3 binary counter (least significant bit on top), 4 output. Phase A copies the first name (`frame` of `n`'s bits) and
loads its bits into the counter; then, while the counter is not zero, it decrements it and skips one name (the names
`0 … n-1`); at zero it skips one more name (the edge count) and copies the rest, writing `true` before every
second name (the start of an edge) and `false` at the end. Every phase consumes input or a bounded stack, so the
machine halts on EVERY word; its function `F` is defined by the same recursion. Time `2|w|² + 10|w| + 18`.
-/

open StackMachine OAI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace VCA

inductive VQ | aA | aB | tr | dec | rst | clr | snA | snB | slA | slB
  | cS (p : Bool) | cI (p : Bool) | cB (p : Bool) | eT | eC | fl
  deriving DecidableEq, Fintype

@[simp] def nil5 : Fin 5 → List Bool := ![[], [], [], [], []]

@[simp] def vSpec : Spec (Fin 5) VQ where
  rd q := match q with
    | .aA => some 0
    | .aB => some 0
    | .tr => some 2
    | .dec => some 3
    | .rst => some 2
    | .clr => some 2
    | .snA => some 0
    | .snB => some 0
    | .slA => some 0
    | .slB => some 0
    | .cS _ => some 0
    | .cI _ => some 0
    | .cB _ => some 0
    | .eT => some 2
    | .eC => some 3
    | .fl => some 1
  δ q o := match q, o with
    | .aA, none => some (.eT, nil5)
    | .aA, some true => some (.aB, nil5)
    | .aA, some false => some (.tr, ![[], [false], [], [], []])
    | .aB, none => some (.eT, nil5)
    | .aB, some b => some (.aA, ![[], [b, true], [b], [], []])
    | .tr, some b => some (.tr, ![[], [], [], [b], []])
    | .tr, none => some (.dec, nil5)
    | .dec, some false => some (.dec, ![[], [], [true], [], []])
    | .dec, some true => some (.rst, ![[], [], [], [false], []])
    | .dec, none => some (.clr, nil5)
    | .rst, some b => some (.rst, ![[], [], [], [b], []])
    | .rst, none => some (.snA, nil5)
    | .clr, some _ => some (.clr, nil5)
    | .clr, none => some (.slA, nil5)
    | .snA, none => some (.eT, nil5)
    | .snA, some false => some (.dec, nil5)
    | .snA, some true => some (.snB, nil5)
    | .snB, none => some (.eT, nil5)
    | .snB, some _ => some (.snA, nil5)
    | .slA, none => some (.eT, nil5)
    | .slA, some false => some (.cS true, nil5)
    | .slA, some true => some (.slB, nil5)
    | .slB, none => some (.eT, nil5)
    | .slB, some _ => some (.slA, nil5)
    | .cS _, none => some (.eT, ![[], [false], [], [], []])
    | .cS true, some true => some (.cB true, ![[], [true, true], [], [], []])
    | .cS false, some true => some (.cB false, ![[], [true], [], [], []])
    | .cS true, some false => some (.cS false, ![[], [false, true], [], [], []])
    | .cS false, some false => some (.cS true, ![[], [false], [], [], []])
    | .cI _, none => some (.eT, ![[], [false], [], [], []])
    | .cI p, some true => some (.cB p, ![[], [true], [], [], []])
    | .cI p, some false => some (.cS (!p), ![[], [false], [], [], []])
    | .cB _, none => some (.eT, ![[], [false], [], [], []])
    | .cB p, some b => some (.cI p, ![[], [b], [], [], []])
    | .eT, some _ => some (.eT, nil5)
    | .eT, none => some (.eC, nil5)
    | .eC, some _ => some (.eC, nil5)
    | .eC, none => some (.fl, nil5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => none

/-! ## The function -/

inductive CS | s (p : Bool) | i (p : Bool) | b (p : Bool)

@[simp] def CS.q : CS → VQ
  | .s p => .cS p
  | .i p => .cI p
  | .b p => .cB p

/-- One step of the copy phase: next state and the bits pushed on the (reversed) accumulator. -/
def cpδ : CS → Bool → CS × List Bool
  | .s true, true => (.b true, [true, true])
  | .s false, true => (.b false, [true])
  | .s true, false => (.s false, [false, true])
  | .s false, false => (.s true, [false])
  | .i p, true => (.b p, [true])
  | .i p, false => (.s (!p), [false])
  | .b p, x => (.i p, [x])

/-- The copy phase: `true` before every second name, `false` at the end. -/
def cp : CS → List Bool → List Bool
  | _, [] => [false]
  | s, x :: w => (cpδ s x).2.reverse ++ cp (cpδ s x).1 w

def skipName : List Bool → Option (List Bool)
  | [] => none
  | false :: w => some w
  | [true] => none
  | true :: _ :: w => skipName w

/-- Skip `k` names, then one more, then copy. -/
def sk : ℕ → List Bool → List Bool
  | 0, w => match skipName w with
    | none => []
    | some r => cp (.s true) r
  | k + 1, w => match skipName w with
    | none => []
    | some r => sk k r

/-- Value of a little-endian bit list. -/
def bv : List Bool → ℕ
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bv r

/-- Phase A: copy the first name, the scratch `t` holds its bits read so far (last on top). -/
def fA : List Bool → List Bool → List Bool
  | _, [] => []
  | _, [true] => []
  | t, true :: b :: w => true :: b :: fA (b :: t) w
  | t, false :: w => false :: sk (bv t.reverse) w

/-- The converter's function. -/
def F (w : List Bool) : List Bool := fA [] w

/-! ## Runs -/

theorem end_T : ∀ (t c a : List Bool),
    Runs vSpec (.run .eT ![[], a, t, c, []]) (.run .eC ![[], a, [], c, []]) (t.length + 1)
  | [], c, a => by sm_step
  | x :: t, c, a => by
    have h1 : Runs vSpec (.run .eT ![[], a, x :: t, c, []]) (.run .eT ![[], a, t, c, []]) 1 := by sm_step
    have := h1.trans (end_T t c a)
    simpa [Nat.add_comm] using this

theorem end_C : ∀ (c a : List Bool),
    Runs vSpec (.run .eC ![[], a, [], c, []]) (.run .fl ![[], a, [], [], []]) (c.length + 1)
  | [], a => by sm_step
  | x :: c, a => by
    have h1 : Runs vSpec (.run .eC ![[], a, [], x :: c, []]) (.run .eC ![[], a, [], c, []]) 1 := by sm_step
    have := h1.trans (end_C c a)
    simpa [Nat.add_comm] using this

theorem end_F : ∀ (a o : List Bool),
    Runs vSpec (.run .fl ![[], a, [], [], o]) (.done ![[], [], [], [], a.reverse ++ o]) (a.length + 1)
  | [], o => by sm_step
  | x :: a, o => by
    have h1 : Runs vSpec (.run .fl ![[], x :: a, [], [], o]) (.run .fl ![[], a, [], [], x :: o]) 1 := by
      sm_step
    have := h1.trans (end_F a (x :: o))
    simpa [Nat.add_comm] using this

theorem end_run (t c a : List Bool) :
    Runs vSpec (.run .eT ![[], a, t, c, []]) (.done ![[], [], [], [], a.reverse])
      (t.length + c.length + a.length + 3) := by
  have := ((end_T t c a).trans (end_C c a)).trans (end_F a [])
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem cp_step (s : CS) (x : Bool) (w a : List Bool) :
    Runs vSpec (.run s.q ![x :: w, a, [], [], []]) (.run (cpδ s x).1.q ![w, (cpδ s x).2 ++ a, [], [], []]) 1 := by
  rcases s with p | p | p <;> cases p <;> cases x <;>
    (apply Runs.single; simp [step, popS, cpδ]; try (funext k; fin_cases k <;> simp))

theorem cpδ_len (s : CS) (x : Bool) : (cpδ s x).2.length ≤ 2 := by
  rcases s with p | p | p <;> cases p <;> cases x <;> simp [cpδ]

theorem cp_run : ∀ (w : List Bool) (s : CS) (a : List Bool),
    Runs vSpec (.run s.q ![w, a, [], [], []]) (.run .eT ![[], (cp s w).reverse ++ a, [], [], []])
      (w.length + 1)
  | [], s, a => by
    cases s <;> (apply Runs.single; simp [step, popS, cp]; try (funext k; fin_cases k <;> simp))
  | x :: w, s, a => by
    have := (cp_step s x w a).trans (cp_run w (cpδ s x).1 ((cpδ s x).2 ++ a))
    simpa [cp, Nat.add_comm, List.reverse_append, List.append_assoc] using this

theorem cp_length_le : ∀ (s : CS) (w : List Bool), (cp s w).length ≤ 2 * w.length + 1
  | s, [] => by simp [cp]
  | s, x :: w => by
    have := cp_length_le (cpδ s x).1 w
    have := cpδ_len s x
    simp only [cp, List.length_append, List.length_reverse, List.length_cons]
    omega

theorem sn_run : ∀ (w : List Bool) (a c : List Bool),
    (∀ r, skipName w = some r → r.length < w.length ∧
      Runs vSpec (.run .snA ![w, a, [], c, []]) (.run .dec ![r, a, [], c, []]) (w.length - r.length)) ∧
    (skipName w = none → Runs vSpec (.run .snA ![w, a, [], c, []]) (.run .eT ![[], a, [], c, []]) (w.length + 1))
  | [], a, c => ⟨by simp [skipName], fun _ => by sm_step⟩
  | false :: w, a, c => ⟨fun r h => by
      simp [skipName] at h; subst h
      exact ⟨by simp, by simpa using (show Runs vSpec (.run .snA ![false :: w, a, [], c, []])
        (.run .dec ![w, a, [], c, []]) 1 by sm_step)⟩, by simp [skipName]⟩
  | [true], a, c => ⟨by simp [skipName], fun _ => by
      have h1 : Runs vSpec (.run .snA ![[true], a, [], c, []]) (.run .snB ![[], a, [], c, []]) 1 := by sm_step
      have h2 : Runs vSpec (.run .snB ![[], a, [], c, []]) (.run .eT ![[], a, [], c, []]) 1 := by sm_step
      exact h1.trans h2⟩
  | true :: x :: w, a, c => by
    have h1 : Runs vSpec (.run .snA ![true :: x :: w, a, [], c, []]) (.run .snB ![x :: w, a, [], c, []]) 1 := by
      sm_step
    have h2 : Runs vSpec (.run .snB ![x :: w, a, [], c, []]) (.run .snA ![w, a, [], c, []]) 1 := by sm_step
    obtain ⟨ih1, ih2⟩ := sn_run w a c
    refine ⟨fun r h => ?_, fun h => ?_⟩
    · simp only [skipName] at h
      obtain ⟨hl, hr⟩ := ih1 r h
      refine ⟨by simp; omega, ?_⟩
      have := (h1.trans h2).trans hr
      exact this.cast (by simp; omega)
    · simp only [skipName] at h
      have := (h1.trans h2).trans (ih2 h)
      exact this.cast (by simp; omega)

theorem sl_run : ∀ (w : List Bool) (a : List Bool),
    (∀ r, skipName w = some r → r.length < w.length ∧
      Runs vSpec (.run .slA ![w, a, [], [], []]) (.run (CS.q (.s true)) ![r, a, [], [], []])
        (w.length - r.length)) ∧
    (skipName w = none → Runs vSpec (.run .slA ![w, a, [], [], []]) (.run .eT ![[], a, [], [], []]) (w.length + 1))
  | [], a => ⟨by simp [skipName], fun _ => by sm_step⟩
  | false :: w, a => ⟨fun r h => by
      simp [skipName] at h; subst h
      exact ⟨by simp, by simpa using (show Runs vSpec (.run .slA ![false :: w, a, [], [], []])
        (.run (CS.q (.s true)) ![w, a, [], [], []]) 1 by sm_step)⟩, by simp [skipName]⟩
  | [true], a => ⟨by simp [skipName], fun _ => by
      have h1 : Runs vSpec (.run .slA ![[true], a, [], [], []]) (.run .slB ![[], a, [], [], []]) 1 := by sm_step
      have h2 : Runs vSpec (.run .slB ![[], a, [], [], []]) (.run .eT ![[], a, [], [], []]) 1 := by sm_step
      exact h1.trans h2⟩
  | true :: x :: w, a => by
    have h1 : Runs vSpec (.run .slA ![true :: x :: w, a, [], [], []]) (.run .slB ![x :: w, a, [], [], []]) 1 := by
      sm_step
    have h2 : Runs vSpec (.run .slB ![x :: w, a, [], [], []]) (.run .slA ![w, a, [], [], []]) 1 := by sm_step
    obtain ⟨ih1, ih2⟩ := sl_run w a
    refine ⟨fun r h => ?_, fun h => ?_⟩
    · simp only [skipName] at h
      obtain ⟨hl, hr⟩ := ih1 r h
      refine ⟨by simp; omega, ?_⟩
      have := (h1.trans h2).trans hr
      exact this.cast (by simp; omega)
    · simp only [skipName] at h
      have := (h1.trans h2).trans (ih2 h)
      exact this.cast (by simp; omega)

/-! ## The counter -/

theorem dec_pop : ∀ (j : ℕ) (w a t r : List Bool),
    Runs vSpec (.run .dec ![w, a, t, List.replicate j false ++ r, []])
      (.run .dec ![w, a, List.replicate j true ++ t, r, []]) j
  | 0, w, a, t, r => by simpa using Runs.refl vSpec _
  | j + 1, w, a, t, r => by
    have h1 : Runs vSpec (.run .dec ![w, a, t, List.replicate (j + 1) false ++ r, []])
        (.run .dec ![w, a, true :: t, List.replicate j false ++ r, []]) 1 := by sm_step
    have := h1.trans (dec_pop j w a (true :: t) r)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rst_push : ∀ (j : ℕ) (w a c : List Bool),
    Runs vSpec (.run .rst ![w, a, List.replicate j true, c, []])
      (.run .snA ![w, a, [], List.replicate j true ++ c, []]) (j + 1)
  | 0, w, a, c => by sm_step
  | j + 1, w, a, c => by
    have h1 : Runs vSpec (.run .rst ![w, a, List.replicate (j + 1) true, c, []])
        (.run .rst ![w, a, List.replicate j true, true :: c, []]) 1 := by sm_step
    have := h1.trans (rst_push j w a (true :: c))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem clr_loop : ∀ (j : ℕ) (w a : List Bool),
    Runs vSpec (.run .clr ![w, a, List.replicate j true, [], []]) (.run .slA ![w, a, [], [], []]) (j + 1)
  | 0, w, a => by sm_step
  | j + 1, w, a => by
    have h1 : Runs vSpec (.run .clr ![w, a, List.replicate (j + 1) true, [], []])
        (.run .clr ![w, a, List.replicate j true, [], []]) 1 := by sm_step
    have := h1.trans (clr_loop j w a)
    simpa [Nat.add_comm] using this

theorem split_c : ∀ c : List Bool, (∃ j, c = List.replicate j false) ∨
    ∃ j r, c = List.replicate j false ++ true :: r
  | [] => Or.inl ⟨0, rfl⟩
  | true :: r => Or.inr ⟨0, r, rfl⟩
  | false :: c => by
    rcases split_c c with ⟨j, h⟩ | ⟨j, r, h⟩
    · exact Or.inl ⟨j + 1, by simp [h, List.replicate_succ]⟩
    · exact Or.inr ⟨j + 1, r, by simp [h, List.replicate_succ]⟩

theorem bv_rf : ∀ (j : ℕ) (x : List Bool), bv (List.replicate j false ++ x) = 2 ^ j * bv x
  | 0, x => by simp
  | j + 1, x => by simp [List.replicate_succ, bv, bv_rf j x, pow_succ]; ring

theorem bv_rt : ∀ (j : ℕ) (x : List Bool), bv (List.replicate j true ++ x) + 1 = 2 ^ j + 2 ^ j * bv x
  | 0, x => by simp; ring
  | j + 1, x => by
    have := bv_rt j x
    simp only [List.replicate_succ, List.cons_append, bv, if_true, pow_succ]
    nlinarith

theorem dec_nz (j : ℕ) (r w a : List Bool) :
    Runs vSpec (.run .dec ![w, a, [], List.replicate j false ++ true :: r, []])
      (.run .snA ![w, a, [], List.replicate j true ++ false :: r, []]) (j + 1 + (j + 1)) ∧
    bv (List.replicate j false ++ true :: r) = bv (List.replicate j true ++ false :: r) + 1 := by
  refine ⟨?_, ?_⟩
  · have h1 := dec_pop j w a [] (true :: r)
    rw [List.append_nil] at h1
    have h2 : Runs vSpec (.run .dec ![w, a, List.replicate j true, true :: r, []])
        (.run .rst ![w, a, List.replicate j true, false :: r, []]) 1 := by sm_step
    exact (h1.trans h2).trans (rst_push j w a (false :: r))
  · rw [bv_rt, bv_rf]; simp [bv]; ring

theorem dec_z (j : ℕ) (w a : List Bool) :
    Runs vSpec (.run .dec ![w, a, [], List.replicate j false, []])
      (.run .slA ![w, a, [], [], []]) (j + 1 + (j + 1)) := by
  have h1 := dec_pop j w a [] []
  simp only [List.append_nil] at h1
  have h2 : Runs vSpec (.run .dec ![w, a, List.replicate j true, [], []])
      (.run .clr ![w, a, List.replicate j true, [], []]) 1 := by sm_step
  exact (h1.trans h2).trans (clr_loop j w a)

theorem bv_zero (j : ℕ) : bv (List.replicate j false) = 0 := by
  simpa [bv] using bv_rf j []

/-! ## The skipping loop -/

theorem loop : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → ∀ (c a : List Bool),
    ∃ t ≤ (w.length + 1) * (2 * c.length + 4) + 3 * w.length + a.length + c.length + 6,
      Runs vSpec (.run .dec ![w, a, [], c, []]) (.done ![[], [], [], [], a.reverse ++ sk (bv c) w]) t := by
  intro n
  induction n with
  | zero =>
    intro w hw c a
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    rcases split_c c with ⟨j, rfl⟩ | ⟨j, r, rfl⟩
    · have h1 := dec_z j [] a
      have h2 := (sl_run [] a).2 rfl
      have h3 := end_run [] [] a
      rw [bv_zero]
      refine ⟨_, ?_, by simpa [sk, skipName] using (h1.trans h2).trans h3⟩
      simp
      nlinarith
    · obtain ⟨h1, hb⟩ := dec_nz j r [] a
      have h2 := (sn_run [] a (List.replicate j true ++ false :: r)).2 rfl
      have h3 := end_run [] (List.replicate j true ++ false :: r) a
      have := (h1.trans h2).trans h3
      rw [hb]
      refine ⟨_, ?_, by simpa [sk, skipName] using this⟩
      simp; nlinarith
  | succ n ih =>
    intro w hw c a
    rcases split_c c with ⟨j, rfl⟩ | ⟨j, r, rfl⟩
    · have h1 := dec_z j w a
      rw [bv_zero]
      cases hs : skipName w with
      | none =>
        have h2 := (sl_run w a).2 hs
        have h3 := end_run [] [] a
        refine ⟨_, ?_, by simpa [sk, hs] using (h1.trans h2).trans h3⟩
        simp; nlinarith
      | some r' =>
        obtain ⟨hl, h2⟩ := (sl_run w a).1 r' hs
        have h3 := cp_run r' (.s true) a
        have h4 := end_run [] [] ((cp (.s true) r').reverse ++ a)
        have hcl := cp_length_le (.s true) r'
        have hd := Nat.sub_add_cancel hl.le
        refine ⟨_, ?_, by simpa [sk, hs] using ((h1.trans h2).trans h3).trans h4⟩
        simp only [List.length_replicate, List.length_append, List.length_reverse, List.length_nil]
        nlinarith
    · obtain ⟨h1, hb⟩ := dec_nz j r w a
      rw [hb]
      set c' := List.replicate j true ++ false :: r with hc'
      have hlen : c'.length = (List.replicate j false ++ true :: r).length := by simp [hc']
      cases hs : skipName w with
      | none =>
        have h2 := (sn_run w a c').2 hs
        have h3 := end_run [] c' a
        refine ⟨_, ?_, by simpa [sk, hs] using (h1.trans h2).trans h3⟩
        rw [← hlen]; simp only [List.length_nil, List.length_replicate, List.length_append, List.length_cons] at *
        nlinarith
      | some r' =>
        obtain ⟨hl, h2⟩ := (sn_run w a c').1 r' hs
        obtain ⟨t, ht, h3⟩ := ih r' (by omega) c' a
        have hd := Nat.sub_add_cancel hl.le
        refine ⟨_, ?_, by simpa [sk, hs] using (h1.trans h2).trans h3⟩
        rw [hlen] at ht
        have hm : (r'.length + 1) * (2 * (List.replicate j false ++ true :: r).length + 4) ≤
            w.length * (2 * (List.replicate j false ++ true :: r).length + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [List.length_replicate, List.length_append, List.length_cons] at ht hm ⊢
        nlinarith

/-! ## Phase A -/

theorem tr_loop : ∀ (t c w a : List Bool),
    Runs vSpec (.run .tr ![w, a, t, c, []]) (.run .dec ![w, a, [], t.reverse ++ c, []]) (t.length + 1)
  | [], c, w, a => by sm_step
  | x :: t, c, w, a => by
    have h1 : Runs vSpec (.run .tr ![w, a, x :: t, c, []]) (.run .tr ![w, a, t, x :: c, []]) 1 := by sm_step
    have := h1.trans (tr_loop t (x :: c) w a)
    simpa [Nat.add_comm] using this

def BA (n m k : ℕ) : ℕ := (n + m + 1) * (2 * (n + m) + 8) + k + 10

theorem phaseA : ∀ (w t a : List Bool), ∃ s ≤ BA w.length t.length a.length,
    Runs vSpec (.run .aA ![w, a, t, [], []]) (.done ![[], [], [], [], a.reverse ++ fA t w]) s
  | [], t, a => by
    have h1 : Runs vSpec (.run .aA ![[], a, t, [], []]) (.run .eT ![[], a, t, [], []]) 1 := by sm_step
    refine ⟨_, ?_, by simpa [fA] using h1.trans (end_run t [] a)⟩
    simp [BA]; nlinarith
  | [true], t, a => by
    have h1 : Runs vSpec (.run .aA ![[true], a, t, [], []]) (.run .aB ![[], a, t, [], []]) 1 := by sm_step
    have h2 : Runs vSpec (.run .aB ![[], a, t, [], []]) (.run .eT ![[], a, t, [], []]) 1 := by sm_step
    refine ⟨_, ?_, by simpa [fA] using (h1.trans h2).trans (end_run t [] a)⟩
    simp [BA]; nlinarith
  | true :: b :: w, t, a => by
    have h1 : Runs vSpec (.run .aA ![true :: b :: w, a, t, [], []]) (.run .aB ![b :: w, a, t, [], []]) 1 := by
      sm_step
    have h2 : Runs vSpec (.run .aB ![b :: w, a, t, [], []]) (.run .aA ![w, b :: true :: a, b :: t, [], []]) 1 := by
      sm_step
    obtain ⟨s, hs, h3⟩ := phaseA w (b :: t) (b :: true :: a)
    refine ⟨_, ?_, by simpa [fA] using (h1.trans h2).trans h3⟩
    simp only [BA, List.length_cons] at hs ⊢
    nlinarith
  | false :: w, t, a => by
    have h1 : Runs vSpec (.run .aA ![false :: w, a, t, [], []]) (.run .tr ![w, false :: a, t, [], []]) 1 := by
      sm_step
    have h2 := tr_loop t [] w (false :: a)
    obtain ⟨s, hs, h3⟩ := loop w.length w le_rfl (t.reverse ++ []) (false :: a)
    refine ⟨_, ?_, by simpa [fA] using (h1.trans h2).trans h3⟩
    simp only [BA, List.length_cons, List.length_append, List.length_reverse, List.length_nil,
      Nat.add_zero] at hs ⊢
    nlinarith

/-! ## The converter -/

noncomputable def comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F :=
  computable vSpec .aA 0 4 F (2 * Polynomial.X ^ 2 + 10 * Polynomial.X + 18) fun w => by
    obtain ⟨s, hs, h⟩ := phaseA w [] []
    refine ⟨s, ?_, ?_⟩
    · simp only [BA, List.length_nil, Nat.add_zero] at hs
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      nlinarith
    · rw [StackMachines.upd5, StackMachines.upd5']
      simpa [F] using h

theorem comp_fin : ∀ k, Finite (comp.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)

end VCA

#print axioms VCA.comp
