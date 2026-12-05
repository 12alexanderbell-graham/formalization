import Closure.UGCConvMachine
import Closure.MaxCutBConvMachine

/-!
# O155 reader C, DFVS: a total lenient decoder of OpenAI's gap-instance words, as a stack machine (run 2026-12-05T0228Z)

OpenAI's DFVS gap reduction prints `natBits k ++ natBits n ++ natBits 0 ++ … ++ natBits (n-1) ++ natBits m ++`
the `2m` endpoints, all in unary (`natBits a = true^a false`). Reader C's reading asks for a map `g` from EVERY word to
a pair `(digraph, k)`, polynomial-time with output `encDGraphK (g w)`. `parseD` reads any word as unary blocks
(a block ends at `false` or at the end of the word; missing blocks are `0`): `k`, `n`, skip `n` blocks, `m`, then `m`
arcs of two blocks each. The machine writes the pair stream `tk n ++ tk m ++ arcs ++ tk k` (`UGB.tk`); reader C's
counting machine `UGC.ubCComp` then writes `encDGraphK (parseD w)` (`Glue.lean`).

Stacks (`Fin 6`): 0 input, 1 `k` (unary), 2 `n` (unary), 3 `m` (unary), 4 output (reversed), 5 final output.
Halting within `30 |w| + 26` steps on every word by a potential (`StackMachine.halts_of_potential`).
-/

open StackMachine UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace DFC

/-- One unary block: the number of `true`s before the next `false` (or the end), and the rest. -/
def blk : List Bool → ℕ × List Bool
  | [] => (0, [])
  | true :: w => ((blk w).1 + 1, (blk w).2)
  | false :: w => (0, w)

def skipB : ℕ → List Bool → List Bool
  | 0, w => w
  | j + 1, w => skipB j (blk w).2

def arcsP : ℕ → List Bool → List (ℕ × ℕ) × List Bool
  | 0, w => ([], w)
  | j + 1, w => (((blk w).1, (blk (blk w).2).1) :: (arcsP j (blk (blk w).2).2).1,
      (arcsP j (blk (blk w).2).2).2)

/-- The lenient parse: `(k, n, m, arcs)`. -/
def parseK (w : List Bool) : ℕ := (blk w).1
def parseN (w : List Bool) : ℕ := (blk (blk w).2).1
def restM (w : List Bool) : List Bool := skipB (parseN w) (blk (blk w).2).2
def parseM (w : List Bool) : ℕ := (blk (restM w)).1
def parseA (w : List Bool) : List (ℕ × ℕ) := (arcsP (parseM w) (blk (restM w)).2).1
def restE (w : List Bool) : List Bool := (arcsP (parseM w) (blk (restM w)).2).2

def arcsS (A : List (ℕ × ℕ)) : List Bool := A.flatMap fun a => tk a.1 ++ tk a.2

/-- **The pair stream written by the machine.** -/
def streamD (w : List Bool) : List Bool :=
  tk (parseN w) ++ tk (parseM w) ++ arcsS (parseA w) ++ tk (parseK w)

inductive DQ | k | n | s | sb | m | a0 | u | v | e | d | fl
  deriving DecidableEq

instance : Fintype DQ where
  elems := {.k, .n, .s, .sb, .m, .a0, .u, .v, .e, .d, .fl}
  complete x := by cases x <;> simp

def P (j : Fin 6) (l : List Bool) : Fin 6 → List Bool := fun i => if i = j then l else []
def P2 (j : Fin 6) (l : List Bool) (j' : Fin 6) (l' : List Bool) : Fin 6 → List Bool :=
  fun i => if i = j then l else if i = j' then l' else []
def P0 : Fin 6 → List Bool := fun _ => []

def spec : Spec (Fin 6) DQ where
  rd q := match q with
    | .k | .n | .sb | .m | .u | .v | .d => some 0
    | .s => some 2
    | .a0 => some 3
    | .e => some 1
    | .fl => some 4
  δ q o := match q, o with
    | .k, some true => some (.k, P 1 [true])
    | .k, _ => some (.n, P0)
    | .n, some true => some (.n, P2 2 [true] 4 [true, true])
    | .n, _ => some (.s, P 4 [false, true])
    | .s, some _ => some (.sb, P0)
    | .s, none => some (.m, P0)
    | .sb, some true => some (.sb, P0)
    | .sb, _ => some (.s, P0)
    | .m, some true => some (.m, P2 3 [true] 4 [true, true])
    | .m, _ => some (.a0, P 4 [false, true])
    | .a0, some _ => some (.u, P0)
    | .a0, none => some (.e, P0)
    | .u, some true => some (.u, P 4 [true, true])
    | .u, _ => some (.v, P 4 [false, true])
    | .v, some true => some (.v, P 4 [true, true])
    | .v, _ => some (.a0, P 4 [false, true])
    | .e, some _ => some (.e, P 4 [true, true])
    | .e, none => some (.d, P 4 [false, true])
    | .d, some _ => some (.d, P0)
    | .d, none => some (.fl, P0)
    | .fl, some b => some (.fl, P 5 [b])
    | .fl, none => none

/-! ## Potential -/

def wt : Fin 6 → ℕ := ![30, 9, 9, 8, 1, 0]

def off : DQ → ℕ
  | .k => 25 | .n => 24 | .s => 20 | .sb => 21 | .m => 18 | .a0 => 9 | .u => 15 | .v => 12
  | .e => 6 | .d => 3 | .fl => 0

def cost (S : Fin 6 → List Bool) : ℕ := ∑ k, wt k * (S k).length

def Φ (q : DQ) (S : Fin 6 → List Bool) : ℕ := cost S + off q

theorem cost_push (pu S : Fin 6 → List Bool) : cost (fun k => pu k ++ S k) = cost pu + cost S := by
  simp only [cost, List.length_append, Nat.mul_add, Finset.sum_add_distrib]

theorem cost_pop (S : Fin 6 → List Bool) (k : Fin 6) (b : Bool) (l : List Bool) (h : S k = b :: l) :
    cost (Function.update S k l) + wt k = cost S := by
  simp only [cost]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [Function.update_self, h]
  have : ∑ x ∈ Finset.univ.erase k, wt x * (Function.update S k l x).length =
      ∑ x ∈ Finset.univ.erase k, wt x * (S x).length :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp; ring

theorem trans_ok : ∀ (q : DQ) (o : Option Bool) (q' : DQ) (pu : Fin 6 → List Bool),
    spec.δ q o = some (q', pu) →
      cost pu + off q' < off q + (match o, spec.rd q with | some _, some k => wt k | _, _ => 0) := by
  intro q o q' pu h
  rcases q with _|_|_|_|_|_|_|_|_|_|_ <;>
    rcases o with _ | ⟨_ | _⟩ <;>
    simp [spec] at h <;> (try (obtain ⟨rfl, rfl⟩ := h)) <;>
    simp [cost, Fin.sum_univ_succ, P, P2, P0, wt, off, spec]

theorem dec (q : DQ) (S : Fin 6 → List Bool) (q' : DQ) (S' : Fin 6 → List Bool)
    (h : step spec (.run q S) = some (.run q' S')) : Φ q' S' < Φ q S := by
  rcases hδ : spec.δ q (popS spec q S).1 with _ | ⟨q2, pu⟩
  · simp [step, hδ] at h
  · simp only [step, hδ, Option.some.injEq, Cfg.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ht := trans_ok q _ q2 pu hδ
    simp only [Φ, cost_push]
    rcases hr : spec.rd q with _ | k
    · have e : popS spec q S = (none, S) := by simp [popS, hr]
      rw [e] at ht ⊢; dsimp only at ht ⊢; omega
    · rcases hk : S k with _ | ⟨b, l⟩
      · have e : popS spec q S = (none, S) := by
          simp only [popS, hr, hk, List.head?_nil, List.tail_nil]
          congr 1; funext j; by_cases hj : j = k
          · subst hj; simp [hk]
          · simp [Function.update_of_ne hj]
        rw [e] at ht ⊢; dsimp only at ht ⊢; omega
      · have e : popS spec q S = (some b, Function.update S k l) := by simp [popS, hr, hk]
        rw [e] at ht ⊢; dsimp only at ht ⊢; simp only [hr] at ht
        have := cost_pop S k b l hk
        omega

end DFC
