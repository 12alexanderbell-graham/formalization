import Closure.InBMachine
import Readings.ugames

/-!
# O155 reader B's input bridge: `InB.T (ReaderB.encCNF3 φ) = fbits φ`

`fbits φ` is OpenAI's formula word of φ (the format shared by the challenges `UniqueGamesTheorem`, `OptimalMaxCut`,
`VertexCover`, `MinUncut`, `DirectedFeedback`): per clause `true ::` three literals `positive :: frame var.bits`,
then `[false]`; `frm` below is OpenAI's `frame`, restated here so this module needs no challenge. Reader B's polarity
bit is `true` for a positive occurrence (`litHolds a l := a l.1 = l.2`), as OpenAI's `positive`, so it is copied.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InB

/-- OpenAI's `frame`. -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

def lit (l : ReaderB.Lit) : List Bool := l.2 :: frm l.1.bits

def fbits (φ : ReaderB.CNF3) : List Bool :=
  (φ.flatMap fun c => true :: (lit c.1 ++ lit c.2.1 ++ lit c.2.2)) ++ [false]

def Reach (c c' : Cfg (Fin 3) CQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 3) CQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 3) CQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 3) CQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "cz" : tactic => `(tactic| (
  apply InB.Reach.single
  simp [step, popS, spec, P, P0, nextL]
  try (funext k; fin_cases k <;> simp [P, P0])))

/-- A doubled number, then its terminator, written as a frame. -/
theorem num (k : Fin 3) (rest s2 : List Bool) : ∀ (bs O : List Bool),
    Reach (.run (.d k) ![(bs.flatMap fun b => [b, b]) ++ [true, false] ++ rest, O, s2])
      (.run (nextL k) ![rest, (frm bs).reverse ++ O, s2])
  | [], O => by
    refine Reach.trans (b := .run (.d2 k true) ![false :: rest, O, s2]) (by cz) ?_
    simp only [frm, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    cz
  | b :: bs, O => by
    refine Reach.trans (b := .run (.d2 k b) ![b :: ((bs.flatMap fun b => [b, b]) ++ [true, false] ++ rest), O, s2])
      (by cz) ?_
    refine Reach.trans (b := .run (.d k) ![(bs.flatMap fun b => [b, b]) ++ [true, false] ++ rest,
      [b, true] ++ O, s2]) (by cases b <;> cz) ?_
    have := num k rest s2 bs ([b, true] ++ O)
    simpa [frm] using this

theorem encNat_eq (n : ℕ) (rest : List Bool) :
    ReaderB.encNat n ++ rest = (n.bits.flatMap fun b => [b, b]) ++ [true, false] ++ rest := by
  simp [ReaderB.encNat]

/-- Literal `k ∈ {1, 2}` from its sign state. -/
theorem litR (k : Fin 3) (l : ReaderB.Lit) (rest O s2 : List Bool) :
    Reach (.run (.sg k) ![ReaderB.encLit l ++ rest, O, s2]) (.run (nextL k) ![rest, (lit l).reverse ++ O, s2]) := by
  refine Reach.trans (b := .run (.d k) ![ReaderB.encNat l.1 ++ rest, [l.2] ++ O, s2])
    (by simp only [ReaderB.encLit, List.cons_append]; cz) ?_
  rw [encNat_eq]
  have := num k rest s2 l.1.bits ([l.2] ++ O)
  simpa [lit] using this

/-- One clause. -/
theorem clause (c : ReaderB.Clause3) (rest O s2 : List Bool) :
    Reach (.run .c0 ![ReaderB.encClause3 c ++ rest, O, s2])
      (.run .c0 ![rest, (true :: (lit c.1 ++ lit c.2.1 ++ lit c.2.2)).reverse ++ O, s2]) := by
  refine Reach.trans (b := .run (.d 0) ![ReaderB.encNat c.1.1 ++ (ReaderB.encLit c.2.1 ++ ReaderB.encLit c.2.2 ++ rest),
    [c.1.2, true] ++ O, s2]) (by simp only [ReaderB.encClause3, ReaderB.encLit, List.cons_append, List.append_assoc]; cz) ?_
  rw [encNat_eq]
  refine (num 0 _ s2 c.1.1.bits _).trans ?_
  rw [show nextL 0 = .sg 1 from rfl, List.append_assoc]
  refine ((litR 1 c.2.1 _ _ s2)).trans ?_
  rw [show nextL 1 = .sg 2 from rfl]
  refine ((litR 2 c.2.2 _ _ s2)).trans ?_
  rw [show nextL 2 = .c0 from rfl]
  simp [lit]
  exact Reach.refl _

/-- All clauses. -/
theorem clauses (s2 : List Bool) : ∀ (φ : ReaderB.CNF3) (O : List Bool),
    Reach (.run .c0 ![ReaderB.encCNF3 φ, O, s2])
      (.run .c0 ![[], (φ.flatMap fun c => true :: (lit c.1 ++ lit c.2.1 ++ lit c.2.2)).reverse ++ O, s2])
  | [], O => by simpa [ReaderB.encCNF3] using Reach.refl _
  | c :: φ, O => by
    have h1 := clause c (ReaderB.encCNF3 φ) O s2
    simp only [ReaderB.encCNF3, List.flatMap_cons] at h1 ⊢
    refine h1.trans ?_
    have := clauses s2 φ ((true :: (lit c.1 ++ lit c.2.1 ++ lit c.2.2)).reverse ++ O)
    simpa [ReaderB.encCNF3, List.reverse_append, List.append_assoc] using this

/-- The flip of the reversed output. -/
theorem flip : ∀ (O out : List Bool), Reach (.run .fl ![[], O, out]) (.run .fl ![[], [], O.reverse ++ out])
  | [], out => by simpa using Reach.refl _
  | b :: O, out => by
    refine Reach.trans (b := .run .fl ![[], O, b :: out]) (by cz) ?_
    simpa using flip O (b :: out)

theorem run_valid (φ : ReaderB.CNF3) :
    Reach (init (ReaderB.encCNF3 φ)) (.done (Function.update (fun _ => []) 2 (fbits φ))) := by
  have e : init (ReaderB.encCNF3 φ) = .run .c0 ![ReaderB.encCNF3 φ, [], []] := by
    simp only [init]; congr 1; funext k; fin_cases k <;> simp
  rw [e]
  refine (clauses [] φ []).trans ?_
  refine Reach.trans (b := .run .fl ![[], [false] ++
    (φ.flatMap fun c => true :: (lit c.1 ++ lit c.2.1 ++ lit c.2.2)).reverse, []]) (by cz) ?_
  refine (flip _ _).trans ?_
  apply Reach.single
  simp only [step, popS, spec]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
  funext k; fin_cases k <;> simp [fbits]

/-- **The input bridge on reader B's formula words.** -/
theorem T_spec (φ : ReaderB.CNF3) : T (ReaderB.encCNF3 φ) = fbits φ := by
  obtain ⟨t, h⟩ := run_valid φ
  exact T_eq _ _ t h

end InB

#print axioms InB.T_spec
