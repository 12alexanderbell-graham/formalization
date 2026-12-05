import Closure.DFAGlue
import Closure.StackMachines2
import Closure.TM2Keep

/-!
# O155 readers A and C, `reading_dfvs_approx`: two finite-state rewriters (run 2026-12-05T0228Z)

Both are one-counter transducers (`StackMachines.counterTransducer`) that never use their counter.

* `dropK`: on reader A's DFVS pair stream `DFVSA.streamD I = tk n ++ arcsS arcs ++ (lits [false] ++ tk k)` it
  copies pairs up to and including the first pair `[false, false]` (the arc list's end) and drops the rest, so the
  counting machine `UGA.ubAComp` then writes reader A's `encDigraph` without `k`.
* `toInd`: on `enc X ++ [false, false] ++ natBits k ++ natBits n ++ rest` (what `dup ; keepT` leave on OpenAI's
  gap-instance word) it writes the pair stream `lits (enc X ++ [false, false]) ++ tk n ++ lits rest`; after
  `UGA.ubAComp` this is `enc X ++ [false, false] ++ encNat n ++ rest`, the indicator machine's input.
-/

open StackMachines UGB

namespace DFXA

/-! ## dropK -/

/-- 0: first bit of a pair; 1: second bit after `true`; 2: second bit after `false`; 3: done. -/
def δd : Fin 4 → Bool → Bool → Fin 4 × List Bool × Op
  | 0, b, _ => (if b then 1 else 2, [b], .keep)
  | 1, b, _ => (0, [b], .keep)
  | 2, b, _ => (if b then 0 else 3, [b], .keep)
  | 3, _, _ => (3, [], .keep)

def find : Fin 4 → List Bool := fun _ => []

theorem d_done : ∀ w : List Bool, runC δd find 3 0 w = []
  | [] => rfl
  | b :: w => by simp [δd, Op.apply, d_done w, find]

theorem d_tk (w : List Bool) : ∀ n : ℕ, runC δd find 0 0 (tk n ++ w) = tk n ++ runC δd find 0 0 w
  | 0 => by simp [tk, δd, Op.apply]
  | n + 1 => by
    have := d_tk w n
    simp only [tk, List.cons_append] at this ⊢
    simp [δd, Op.apply, this]

theorem d_lit_true (w : List Bool) : runC δd find 0 0 (lits [true] ++ w) = lits [true] ++ runC δd find 0 0 w := by
  simp [lits, δd, Op.apply]

theorem d_arcs (w : List Bool) : ∀ L : List (ℕ × ℕ),
    runC δd find 0 0 (DFVSA.arcsS L ++ w) = DFVSA.arcsS L ++ runC δd find 0 0 w
  | [] => by simp [DFVSA.arcsS]
  | e :: L => by
    have ih := d_arcs w L
    simp only [DFVSA.arcsS, List.flatMap_cons, DFVSA.arcS, List.append_assoc] at ih ⊢
    rw [d_lit_true, d_tk, d_tk, ih]

theorem d_end (w : List Bool) : runC δd find 0 0 (lits [false] ++ w) = lits [false] := by
  simp [lits, δd, Op.apply, d_done]

/-- Reader A's DFVS stream without `k`. -/
def streamG (I : OAI.DirectedFeedback.GapInstance) : List Bool :=
  tk I.graph.n ++ DFVSA.arcsS (DFVSA.arcsN I.graph) ++ lits [false]

theorem d_stream (I : OAI.DirectedFeedback.GapInstance) :
    runC δd find 0 0 (DFVSA.streamD I) = streamG I := by
  unfold DFVSA.streamD streamG
  rw [List.append_assoc, d_tk, d_arcs, d_end, List.append_assoc]

theorem ubA_streamG (I : OAI.DirectedFeedback.GapInstance) :
    UGA.ubA 0 (streamG I) = ReaderA.encDigraph (DFVSA.toDA I.graph) := by
  unfold streamG
  rw [List.append_assoc, UGA.ubA_tk, DFVSA.ubA_arcs, ← List.append_nil (lits [false]), UGA.ubA_lits, UGA.ubA_nil]
  simp [ReaderA.encDigraph, ReaderA.encList, DFVSA.toDA]

noncomputable def dropK : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (runC δd find 0 0) :=
  counterTransducer δd find 0 1 (fun q b z => by fin_cases q <;> (try cases b) <;> simp [δd])
    (fun q => by simp [find])

theorem dropK_fin : ∀ k, Finite (dropK.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

/-! ## toInd -/

/-- 0: pair start of `enc X`; 1: its bit; 2: second separator bit; 3: unary `k`; 4: unary `n`; 5: the rest. -/
def δi : Fin 6 → Bool → Bool → Fin 6 × List Bool × Op
  | 0, true, _ => (1, [false, true], .keep)
  | 0, false, _ => (2, [false, false], .keep)
  | 1, b, _ => (0, [false, b], .keep)
  | 2, b, _ => (3, [false, b], .keep)
  | 3, true, _ => (3, [], .keep)
  | 3, false, _ => (4, [], .keep)
  | 4, true, _ => (4, [true, true], .keep)
  | 4, false, _ => (5, [true, false], .keep)
  | 5, b, _ => (5, [false, b], .keep)

def fini : Fin 6 → List Bool := fun _ => []

theorem i_rest : ∀ w : List Bool, runC δi fini 5 0 w = lits w
  | [] => rfl
  | b :: w => by simp [δi, Op.apply, i_rest w, lits, fini]

theorem i_n (w : List Bool) : ∀ n : ℕ,
    runC δi fini 4 0 (List.replicate n true ++ false :: w) = tk n ++ lits w
  | 0 => by simp [δi, Op.apply, tk, i_rest]
  | n + 1 => by
    have := i_n w n
    simp [List.replicate_succ, δi, Op.apply, tk, this]

theorem i_k (w : List Bool) : ∀ k : ℕ,
    runC δi fini 3 0 (List.replicate k true ++ false :: w) = runC δi fini 4 0 w
  | 0 => by simp [δi, Op.apply]
  | k + 1 => by
    have := i_k w k
    simp [List.replicate_succ, δi, Op.apply, this]

theorem i_enc (w : List Bool) : ∀ X : List Bool,
    runC δi fini 0 0 (TM2Keep.enc X ++ [false, false] ++ w) =
      lits (TM2Keep.enc X ++ [false, false]) ++ runC δi fini 3 0 w
  | [] => by simp [TM2Keep.enc, δi, Op.apply, lits]
  | b :: X => by
    have := i_enc w X
    simp only [TM2Keep.enc, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
    simp [δi, Op.apply, this, lits]

theorem i_spec (X rest : List Bool) (k n : ℕ) :
    runC δi fini 0 0 (TM2Keep.enc X ++ [false, false] ++ (OAI.DirectedFeedback.natBits k ++
      (OAI.DirectedFeedback.natBits n ++ rest))) =
      lits (TM2Keep.enc X ++ [false, false]) ++ (tk n ++ lits rest) := by
  rw [i_enc]
  simp only [OAI.DirectedFeedback.natBits, List.append_assoc, List.singleton_append]
  rw [i_k, i_n]

theorem ubA_toInd (X rest : List Bool) (n : ℕ) :
    UGA.ubA 0 (lits (TM2Keep.enc X ++ [false, false]) ++ (tk n ++ lits rest)) =
      TM2Keep.enc X ++ [false, false] ++ ReaderA.encNat n ++ rest := by
  rw [UGA.ubA_lits, UGA.ubA_tk, ← List.append_nil (lits rest), UGA.ubA_lits, UGA.ubA_nil]
  simp

noncomputable def toInd : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (runC δi fini 0 0) :=
  counterTransducer δi fini 0 2 (fun q b z => by fin_cases q <;> cases b <;> simp [δi])
    (fun q => by simp [fini])

theorem toInd_fin : ∀ k, Finite (toInd.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

end DFXA

#print axioms DFXA.d_stream
#print axioms DFXA.i_spec
#print axioms DFXA.dropK
#print axioms DFXA.toInd
