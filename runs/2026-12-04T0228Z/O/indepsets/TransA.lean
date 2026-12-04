import Closure.IndepSets
import Closure.StackMachines

/-!
# O105: reader A's formula translator `TransA`, proved

`TransA` (run 2026-12-04T0028Z, `Closure.IndepSets`) asks for a polynomial-time TM2 word function
`T` with `T (ReaderA.encodeFormula φ) = formulaBits (toFA φ)` for every reader-A formula `φ`.

The frozen code puts a binary clause count in front of the formula and a binary literal count in
front of every clause; reader A's code has neither (end markers instead). Neither header is
finite-state left to right. The translator is

  `T = chFun ∘ reverse ∘ runT δA finA q₀ ∘ reverse`

* `reverse` (twice) and `countHeader` (`chFun`) are the general machines of
  `Closure.StackMachines`;
* `δA` is a finite-state transducer reading reader A's code **right to left**: a clause's literal
  count (at most 3) is known when its start is reached, and each literal's sign bit, which the
  frozen code puts first, is read last and held for one pair. It writes, reversed, the frozen
  clause code with every bit `b` as the pair `false, b` and a pair `true, true` (one tick) per
  clause, which `countHeader` turns into the frozen clause-count header.

Proved: `transA_proved : TransA`, hence `closure_A_reading_thm_main_closed`: reader A's main
reading follows from the frozen `mainTheoremReal` with no named bridge left.
-/

open OAI.LargeIndependentSets StackMachine StackMachines IndepSetsClosure TM2Compose

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TransAProof

/-! ## Pair encodings -/

/-- Payload bits as pairs `false, b` (`countHeader`'s input format). -/
def P (x : List Bool) : List Bool := x.flatMap fun b => [false, b]
/-- The reversed pair encoding: `(P x).reverse = R x.reverse`. -/
def R (x : List Bool) : List Bool := x.flatMap fun b => [b, false]
/-- One data bit of a literal written while the next is read. -/
def F (b : Bool) : List Bool := [b, false, true, false]

theorem P_reverse (x : List Bool) : (P x).reverse = R x.reverse := by
  simp only [P, R, List.reverse_flatMap]; rfl

theorem R_append (x y : List Bool) : R (x ++ y) = R x ++ R y := by simp [R]

theorem ticks_P (x r : List Bool) : ticks (P x ++ r) = ticks r := by
  induction x with
  | nil => rfl
  | cons a x ih => simpa [P, ticks] using ih

theorem payload_P (x r : List Bool) : payload (P x ++ r) = x ++ payload r := by
  induction x with
  | nil => rfl
  | cons a x ih => simpa [P, payload] using ih

theorem frameL_eq : ∀ l : List Bool, frameL l = frame l
  | [] => rfl
  | b :: l => by simp [frameL, frame, frameL_eq l]

theorem frame_reverse : ∀ bs : List Bool,
    (frame bs).reverse = [false] ++ bs.reverse.flatMap (fun b => [b, true])
  | [] => rfl
  | b :: bs => by
    simp only [frame, List.reverse_cons, frame_reverse bs, List.flatMap_append]
    simp

/-! ## The transducer -/

/-- State: pending first bit of a pair, held data bit, literal count (saturating), started. -/
abbrev St := Option Bool × Option Bool × Fin 4 × Bool

def pairOut : Option Bool → List Bool
  | some h => [h, false]
  | none => []

/-- `R (reverse (nameBits k))` for `k ≤ 3`. -/
def hdrR : Fin 4 → List Bool
  | 0 => [false, false]
  | 1 => [false, false, true, false, true, false]
  | 2 => [false, false, true, false, true, false, false, false, true, false]
  | 3 => [false, false, true, false, true, false, true, false, true, false]

def close (c : Fin 4) (s : Bool) : List Bool := if s then hdrR c ++ [true, true] else []

def incC (c : Fin 4) : Fin 4 := if c = 3 then 3 else c + 1

def δA : St → Bool → St × List Bool
  | (none, h, c, s), b => ((some b, h, c, s), [])
  | (some true, h, c, s), true => ((none, none, 0, true), pairOut h ++ close c s)
  | (some false, h, c, s), true => ((none, none, incC c, s), pairOut h ++ [false, false])
  | (some x, h, c, s), false => ((none, some x, c, s), match h with
      | some h => F h
      | none => [])

def finA : St → List Bool
  | (_, h, c, s) => pairOut h ++ close c s

def q₀ : St := (none, none, 0, false)

theorem δA_clause (h : Option Bool) (c : Fin 4) (s : Bool) :
    δA (some true, h, c, s) true = ((none, none, 0, true), pairOut h ++ close c s) := rfl

theorem bound_δA : ∀ q b, (δA q b).2.length ≤ 16 := by decide
theorem bound_finA : ∀ q, (finA q).length ≤ 16 := by decide

/-! ## Running without the final output -/

def runNF : St → List Bool → List Bool
  | _, [] => []
  | q, b :: bs => (δA q b).2 ++ runNF (δA q b).1 bs

def after : St → List Bool → St
  | q, [] => q
  | q, b :: bs => after (δA q b).1 bs

theorem runT_eq : ∀ (q : St) (w : List Bool), runT δA finA q w = runNF q w ++ finA (after q w)
  | q, [] => by simp [runT, runNF, after]
  | q, b :: bs => by simp [runT, runNF, after, runT_eq _ bs]

theorem runNF_append : ∀ (q : St) (a b : List Bool),
    runNF q (a ++ b) = runNF q a ++ runNF (after q a) b
  | q, [], b => rfl
  | q, x :: a, b => by simp [runNF, after, runNF_append _ a b]

theorem after_append : ∀ (q : St) (a b : List Bool), after q (a ++ b) = after (after q a) b
  | q, [], b => rfl
  | q, x :: a, b => by simp [after, after_append _ a b]

/-! ## Reader A's code, reversed -/

/-- A literal of reader A's code, reversed. -/
def revLit (l : ReaderA.Literal) : List Bool := [false, true] ++ R (Nat.bits l.var).reverse ++ [l.pos, false]

theorem encodeLiteral_reverse (l : ReaderA.Literal) : (ReaderA.encodeLiteral l).reverse = revLit l := by
  have hb : (List.reverse ∘ ReaderA.encBit) = fun b => [b, false] := by
    funext b; cases b <;> rfl
  have hp : (ReaderA.encBit l.pos).reverse = [l.pos, false] := by cases l.pos <;> rfl
  simp only [ReaderA.encodeLiteral, revLit, R, List.reverse_append, List.reverse_flatMap,
    ReaderA.symLitEnd, hb, hp]
  simp

def revClause (C : ReaderA.Clause) : List Bool := [true, true] ++ C.lits.reverse.flatMap revLit

theorem encodeClause_reverse (C : ReaderA.Clause) : (ReaderA.encodeClause C).reverse = revClause C := by
  have h : (List.reverse ∘ ReaderA.encodeLiteral) = revLit := funext encodeLiteral_reverse
  simp only [ReaderA.encodeClause, revClause, List.reverse_append, List.reverse_flatMap,
    ReaderA.symClauseEnd, h]
  rfl

theorem encodeFormula_reverse (φ : ReaderA.Formula) :
    (ReaderA.encodeFormula φ).reverse = φ.reverse.flatMap revClause := by
  have h : (List.reverse ∘ ReaderA.encodeClause) = revClause := funext encodeClause_reverse
  simp only [ReaderA.encodeFormula, List.reverse_flatMap, h]

/-! ## The transducer on data pairs, literals, clauses -/

theorem data_held (c : Fin 4) (s : Bool) : ∀ (ds : List Bool) (h y : Bool),
    runNF (none, some h, c, s) (R (ds ++ [y])) = (h :: ds).flatMap F ∧
      after (none, some h, c, s) (R (ds ++ [y])) = (none, some y, c, s)
  | [], h, y => by simp [R, runNF, after, δA, F]
  | d :: ds, h, y => by
    obtain ⟨ih1, ih2⟩ := data_held c s ds d y
    simp only [List.cons_append, R, List.flatMap_cons] at ih1 ih2 ⊢
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runNF, δA, ih1, List.flatMap_cons]
      all_goals simp [F]
    · simp only [List.cons_append, List.nil_append, after, δA, ih2]

theorem data_none (c : Fin 4) (s : Bool) (ds : List Bool) (y : Bool) :
    runNF (none, none, c, s) (R (ds ++ [y])) = ds.flatMap F ∧
      after (none, none, c, s) (R (ds ++ [y])) = (none, some y, c, s) := by
  cases ds with
  | nil => simp [R, runNF, after, δA]
  | cons d ds =>
    obtain ⟨h1, h2⟩ := data_held c s ds d y
    simp only [List.cons_append, R, List.flatMap_cons] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, runNF, δA, h1, List.flatMap_cons]
      all_goals simp
    · simp only [List.cons_append, List.nil_append, after, δA, h2]

/-- Frozen literal of a reader-A literal. -/
def fl (l : ReaderA.Literal) : Literal := ⟨l.var, l.pos⟩

theorem lit_run (l : ReaderA.Literal) (h : Option Bool) (c : Fin 4) (s : Bool) :
    runNF (none, h, c, s) (revLit l) ++ pairOut (some l.pos) =
        pairOut h ++ R (literalBits (fl l)).reverse ∧
      after (none, h, c, s) (revLit l) = (none, some l.pos, incC c, s) := by
  have hd := data_none (incC c) s (Nat.bits l.var).reverse l.pos
  have e : revLit l = [false, true] ++ R ((Nat.bits l.var).reverse ++ [l.pos]) := by
    simp [revLit, R_append, R]
  rw [e, runNF_append, after_append]
  have h0 : runNF (none, h, c, s) [false, true] = pairOut h ++ [false, false] ∧
      after (none, h, c, s) [false, true] = (none, none, incC c, s) := by
    simp [runNF, after, δA]
  rw [h0.1, h0.2, hd.1, hd.2]
  refine ⟨?_, rfl⟩
  have hl : (literalBits (fl l)).reverse =
      [false] ++ (Nat.bits l.var).reverse.flatMap (fun b => [b, true]) ++ [l.pos] := by
    simp only [literalBits, fl, nameBits, List.reverse_cons, frame_reverse]
  rw [hl]
  simp [R, F, pairOut, List.flatMap_assoc]
  all_goals rfl

/-- The literals of one clause, reversed. -/
theorem lits_run (s : Bool) : ∀ (ls : List ReaderA.Literal) (h : Option Bool) (c : Fin 4),
    ∃ h', runNF (none, h, c, s) (ls.flatMap revLit) ++ pairOut h' =
        pairOut h ++ ls.flatMap (fun l => R (literalBits (fl l)).reverse) ∧
      after (none, h, c, s) (ls.flatMap revLit) = (none, h', incC^[ls.length] c, s)
  | [], h, c => ⟨h, by simp [runNF, after]⟩
  | l :: ls, h, c => by
    obtain ⟨h', ih1, ih2⟩ := lits_run s ls (some l.pos) (incC c)
    obtain ⟨e1, e2⟩ := lit_run l h c s
    refine ⟨h', ?_, ?_⟩
    · rw [List.flatMap_cons, runNF_append, e2, List.append_assoc, ih1, ← List.append_assoc, e1]
      simp
    · rw [List.flatMap_cons, after_append, e2, ih2]
      simp [Function.iterate_succ_apply]

/-- `n mod 4` as a count. -/
def toF (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

theorem incC_iter (n : ℕ) (hn : n ≤ 3) : incC^[n] 0 = toF n := by
  interval_cases n <;> rfl

theorem bits1 : Nat.bits 1 = [true] := by simpa using Nat.bit1_bits 0
theorem bits2 : Nat.bits 2 = [false, true] := by simpa [bits1] using Nat.bit0_bits 1 (by decide)
theorem bits3 : Nat.bits 3 = [true, true] := by simpa [bits1] using Nat.bit1_bits 1

theorem hdrR_eq (n : ℕ) (hn : n ≤ 3) : hdrR (toF n) = R (nameBits n).reverse := by
  interval_cases n <;> simp [hdrR, toF, R, nameBits, frame, Nat.zero_bits, bits1, bits2, bits3] <;> rfl

/-- Frozen clause of a reader-A clause. -/
def fc (C : ReaderA.Clause) : List Literal := C.lits.map fl

/-- Expected output per clause: the reversed pair-encoded frozen clause code, then one tick. -/
def E (C : ReaderA.Clause) : List Bool := R (clauseBits (fc C)).reverse ++ [true, true]

theorem clause_run (C : ReaderA.Clause) (h : Option Bool) (c : Fin 4) (s : Bool) :
    runNF (none, h, c, s) (revClause C) ++ finA (after (none, h, c, s) (revClause C)) =
        finA (none, h, c, s) ++ E C ∧
      ∃ h', after (none, h, c, s) (revClause C) = (none, h', toF C.lits.length, true) := by
  obtain ⟨h', e1, e2⟩ := lits_run true C.lits.reverse none 0
  have hlen : C.lits.reverse.length ≤ 3 := by simpa using C.length_le
  rw [incC_iter _ hlen] at e2
  have h0 : runNF (none, h, c, s) [true, true] = finA (none, h, c, s) ∧
      after (none, h, c, s) [true, true] = (none, none, 0, true) := by
    simp [runNF, after, δA, finA]
  refine ⟨?_, ⟨h', ?_⟩⟩
  · rw [revClause, runNF_append, after_append, h0.1, h0.2, e2, List.append_assoc]
    congr 1
    simp only [finA, close, ite_true]
    rw [← List.append_assoc, e1, List.length_reverse, hdrR_eq _ C.length_le]
    simp only [E, clauseBits, List.reverse_append, R_append, List.reverse_flatMap, fc,
      List.length_map, pairOut, List.nil_append]
    all_goals simp [R, List.flatMap_assoc, List.flatMap_reverse, List.map_reverse]
    all_goals simp only [List.flatMap_map, Function.comp_def, List.reverse_reverse]
  · rw [revClause, after_append, h0.2, e2]
    all_goals simp

/-- The whole reversed formula. -/
theorem formula_run : ∀ (φ : List ReaderA.Clause) (h : Option Bool) (c : Fin 4) (s : Bool),
    runNF (none, h, c, s) (φ.flatMap revClause) ++ finA (after (none, h, c, s) (φ.flatMap revClause)) =
      finA (none, h, c, s) ++ φ.flatMap E
  | [], h, c, s => by simp [runNF, after]
  | C :: φ, h, c, s => by
    obtain ⟨e1, h', e2⟩ := clause_run C h c s
    have ih := formula_run φ h' (toF C.lits.length) true
    rw [List.flatMap_cons, runNF_append, after_append, e2, List.append_assoc, ih, ← List.append_assoc,
      ← e2, e1]
    simp

/-! ## The count header on the result -/

theorem E_reverse (C : ReaderA.Clause) : (E C).reverse = [true, true] ++ P (clauseBits (fc C)) := by
  simp only [E, List.reverse_append, ← P_reverse, List.reverse_reverse]
  rfl

theorem ticks_tick (r : List Bool) : ticks ([true, true] ++ r) = ticks r + 1 := rfl
theorem payload_tick (r : List Bool) : payload ([true, true] ++ r) = payload r := rfl

theorem ch_clauses : ∀ φ : List ReaderA.Clause,
    ticks (φ.flatMap fun C => (E C).reverse) = φ.length ∧
      payload (φ.flatMap fun C => (E C).reverse) = φ.flatMap fun C => clauseBits (fc C)
  | [] => by simp [ticks, payload]
  | C :: φ => by
    obtain ⟨h1, h2⟩ := ch_clauses φ
    rw [List.flatMap_cons, E_reverse, List.append_assoc, ticks_tick, ticks_P, payload_tick,
      payload_P, h1, h2]
    simp

/-- The translator. -/
def T : List Bool → List Bool := chFun ∘ List.reverse ∘ runT δA finA q₀ ∘ List.reverse

theorem T_spec (φ : ReaderA.Formula) : T (ReaderA.encodeFormula φ) = formulaBits (toFA φ) := by
  have hrun : runT δA finA q₀ (ReaderA.encodeFormula φ).reverse = φ.reverse.flatMap E := by
    rw [encodeFormula_reverse, runT_eq]
    have := formula_run φ.reverse none 0 false
    rw [show finA (none, none, 0, false) = [] from rfl, List.nil_append] at this
    exact this
  have hrev : (φ.reverse.flatMap E).reverse = φ.flatMap fun C => (E C).reverse := by
    rw [List.reverse_flatMap, List.reverse_reverse]
    rfl
  obtain ⟨h1, h2⟩ := ch_clauses φ
  simp only [T, Function.comp, hrun, hrev, chFun, h1, h2, frameL_eq]
  simp only [formulaBits, toFA, List.length_map, List.flatMap_map]
  rfl

/-- **`TransA` is proved.** -/
theorem transA_proved : TransA :=
  ⟨T, ⟨Poly'.compPoly (Poly'.compPoly (Poly'.compPoly StackMachines.reverse
      (transducer δA finA q₀ 16 bound_δA bound_finA)) StackMachines.reverse) countHeader⟩, T_spec⟩

end TransAProof

open TransAProof in
/-- **Reader A's main reading, closed with no named bridge left** (modulo the frozen
`mainTheoremReal`, whose `sorry` the replay replaces with OpenAI's proof). -/
theorem IndepSetsClosure.closure_A_reading_thm_main_closed : type_of% @ReaderA.reading_thm_main :=
  closure_A_reading_thm_main' transA_proved

#print axioms TransAProof.transA_proved
#print axioms IndepSetsClosure.closure_A_reading_thm_main_closed
