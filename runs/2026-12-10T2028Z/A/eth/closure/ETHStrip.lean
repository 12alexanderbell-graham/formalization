import Closure.StackMachine
import Closure.StackMachines
import Closure.ETHABBits

/-!
# Strip trailing zeros: fixed-width word to `Nat.bits` (run 2026-12-10T2028Z, project eth)

`stripTM_outputs`: the stack machine `stripTM` maps `ReaderETHC.bitsFixed w c` (exactly `w` bits,
least significant first) to `Nat.bits c` (the same bits without trailing zeros) within `3w + 5`
steps, for `c < 2^w`. Three Bool stacks: input, reversed copy (most significant bit on top),
output. The machine reverses the input onto the auxiliary stack, discards the leading `false`s
there, and copies the rest back onto the output stack.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHStrip
open Turing StackMachine StackMachines

/-- States: `rd` reverse input onto stack 1, `zr` discard zeros, `cp` copy to stack 2. -/
inductive SQ | rd | zr | cp
  deriving DecidableEq

instance : Fintype SQ := ⟨{.rd, .zr, .cp}, fun x => by cases x <;> simp⟩

@[simp] def nil3 : Fin 3 → List Bool := ![[], [], []]

@[simp] def spec : Spec (Fin 3) SQ where
  rd q := match q with
    | .rd => some 0
    | .zr => some 1
    | .cp => some 1
  δ q o := match q, o with
    | .rd, some b => some (.rd, ![[], [b], []])
    | .rd, none => some (.zr, nil3)
    | .zr, some false => some (.zr, nil3)
    | .zr, some true => some (.cp, ![[], [], [true]])
    | .zr, none => none
    | .cp, some b => some (.cp, ![[], [], [b]])
    | .cp, none => none

/-- The strip machine. -/
noncomputable abbrev stripTM : FinTM2 := StackMachine.tm spec .rd 0 2

theorem rd_loop : ∀ (w acc : List Bool),
    Runs spec (.run .rd ![w, acc, []]) (.run .rd ![[], w.reverse ++ acc, []]) w.length
  | [], acc => by simpa using Runs.refl spec (.run .rd ![[], acc, []])
  | b :: w, acc => by
    have h1 : Runs spec (.run .rd ![b :: w, acc, []]) (.run .rd ![w, b :: acc, []]) 1 := by
      sm_step
    have := h1.trans (rd_loop w (b :: acc))
    simpa [Nat.add_comm] using this

theorem zr_loop : ∀ (j : ℕ) (R O : List Bool),
    Runs spec (.run .zr ![[], List.replicate j false ++ R, O]) (.run .zr ![[], R, O]) j
  | 0, R, O => by simpa using Runs.refl spec (.run .zr ![[], R, O])
  | j + 1, R, O => by
    have h1 : Runs spec (.run .zr ![[], List.replicate (j + 1) false ++ R, O])
        (.run .zr ![[], List.replicate j false ++ R, O]) 1 := by
      sm_step
    exact (h1.trans (zr_loop j R O)).cast (by omega)

theorem cp_loop : ∀ (R O : List Bool),
    Runs spec (.run .cp ![[], R, O]) (.done ![[], [], R.reverse ++ O]) (R.length + 1)
  | [], O => by
    apply Runs.single
    simp [step, popS]
  | x :: R, O => by
    have h : Runs spec (.run .cp ![[], x :: R, O]) (.run .cp ![[], R, x :: O]) 1 := by
      sm_step
    have h' := cp_loop R (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h'
    exact (h.trans h').cast (by simp only [List.length_cons]; omega)

theorem strip_runs (u : List Bool) (hu : u = [] ∨ ∃ l, u = l ++ [true]) (j : ℕ) :
    Runs spec (.run .rd ![u ++ List.replicate j false, [], []]) (.done ![[], [], u])
      (2 * (u.length + j) + 2) := by
  have h1 := rd_loop (u ++ List.replicate j false) []
  have e : (u ++ List.replicate j false).reverse ++ [] =
      List.replicate j false ++ u.reverse := by simp
  rw [e] at h1
  have h2 : Runs spec (.run .rd ![[], List.replicate j false ++ u.reverse, []])
      (.run .zr ![[], List.replicate j false ++ u.reverse, []]) 1 := by sm_step
  have h3 := zr_loop j u.reverse []
  rcases hu with rfl | ⟨l, rfl⟩
  · have h4 : Runs spec (.run .zr ![[], ([] : List Bool).reverse, []]) (.done ![[], [], []]) 1 := by
      apply Runs.single
      simp [step, popS]
    exact (((h1.trans h2).trans h3).trans h4).cast
      (by simp only [List.length_append, List.length_replicate, List.length_nil]; omega)
  · have er : (l ++ [true]).reverse = true :: l.reverse := by simp
    rw [er] at h1 h2 h3
    have h4 : Runs spec (.run .zr ![[], true :: l.reverse, []])
        (.run .cp ![[], l.reverse, [true]]) 1 := by sm_step
    have h5 := cp_loop l.reverse [true]
    rw [List.reverse_reverse] at h5
    exact ((((h1.trans h2).trans h3).trans h4).trans h5).cast
      (by simp only [List.length_append, List.length_replicate, List.length_reverse,
        List.length_cons, List.length_nil]; omega)

/-- The last bit of `Nat.bits n`, if any, is `true`. -/
theorem bits_last (n : ℕ) : Nat.bits n = [] ∨ ∃ l, Nat.bits n = l ++ [true] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · left; simp
    · right
      rw [ETHABBits.bits_pos n hp]
      rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
      · have : n = 1 := by omega
        subst this
        exact ⟨[], by simp⟩
      · rcases ih (n / 2) (by omega) with h | ⟨l, h⟩
        · rw [ETHABBits.bits_pos _ h0] at h; simp at h
        · exact ⟨n.testBit 0 :: l, by rw [h]; rfl⟩

theorem stripTM_outputs (w c : ℕ) (hc : c < 2 ^ w) :
    ∃ t ≤ 3 * w + 5,
      Nonempty (TM2OutputsInTime stripTM (ReaderETHC.bitsFixed w c) (some (Nat.bits c)) t) := by
  have hr := strip_runs (Nat.bits c) (bits_last c) (w - Nat.size c)
  have hs : Nat.size c ≤ w := Nat.size_le.2 hc
  rw [← ETHABBits.bitsFixed_eq w c hc, ETHABBits.bits_length,
    show Nat.size c + (w - Nat.size c) = w by omega] at hr
  refine ⟨2 * w + 2, by omega, ⟨⟨⟨2 * w + 2, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList stripTM (Nat.bits c))
  rw [init_eq, halt_eq, upd3, upd3']
  exact (tm2_iter spec _ _).trans (congrArg (Option.map emb) hr)

end ETHStrip

#print axioms ETHStrip.stripTM_outputs
