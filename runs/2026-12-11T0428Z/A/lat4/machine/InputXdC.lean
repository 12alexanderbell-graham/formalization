import Machine4.InputXdB

/-!
# Writer G, part C: the translating stack machine `R` and its parsing phases (run 2026-12-11T0428Z)

`R` reads reader A's stream on stack `inp` (self-delimited numbers: `[true, b]` per bit, `[false, false]`
at the end) and writes Anthropic's string. Stacks:
* `O`: the output so far, reversed (top = last letter); `X`: the basis entries (codes + `eE`, a row ends
  with `eR`), reversed; `Y`: the same, in order; `Z`: scratch for the transposition; `D`: the code of `d`;
* `NB`: the bits of `n`; `U`, `U2`, `V`: `n` in unary; `CI`, `CJ`: the column and row counters (bits, lowest
  first, on top); `T`: scratch; `out`: the result; `clk`, `P`, `A`, `B`, `B2`: the clock and its setup.
-/

noncomputable section

namespace Machine4
namespace InXd

open ReaderLat4A Spec

inductive Sym
  | b (x : Bool)
  | eE
  | eR
  | t
  deriving DecidableEq, Fintype

inductive Stk
  | inp | out | O | X | Y | Z | D | CI | CJ | T | U | U2 | V | NB | clk | P | A | B | B2
  deriving DecidableEq

instance : Fintype Stk :=
  ⟨{.inp, .out, .O, .X, .Y, .Z, .D, .CI, .CJ, .T, .U, .U2, .V, .NB, .clk, .P, .A, .B, .B2},
    by intro x; cases x <;> simp⟩

/-- Contexts of a natural number being parsed. -/
inductive NC
  | nN | nQ | nK | nM | nP | aM | aD | eM | eD | dM | dD
  deriving DecidableEq

instance : Fintype NC :=
  ⟨{.nN, .nQ, .nK, .nM, .nP, .aM, .aD, .eM, .eD, .dM, .dD}, by intro x; cases x <;> simp⟩

/-- Contexts of a rational being parsed. -/
inductive RC
  | ra | re | rd
  deriving DecidableEq

instance : Fintype RC := ⟨{.ra, .re, .rd}, by intro x; cases x <;> simp⟩

inductive St
  | st0
  | na (c : NC) | n1 (c : NC) | n0 (c : NC)
  | ia (r : RC) | ib (r : RC)
  | cv | dbl | bk | cpA | cpB | row | ent | rst | revX
  | colS | wr (w : Bool) | rs (w : Bool) | rowS | copyE | inc (w : Bool) | inc2 (w : Bool) | skip | clrJ
  | back | dOut | oOut
  deriving DecidableEq, Fintype

abbrev bs (l : List Bool) : List Sym := l.map Sym.b

def tgt : NC → Stk
  | .eM | .eD => .X
  | .dM | .dD => .D
  | _ => .O

def rtgt : RC → Stk
  | .ra => .O
  | .re => .X
  | .rd => .D

def mag : RC → NC
  | .ra => .aM
  | .re => .eM
  | .rd => .dM

def den : RC → NC
  | .ra => .aD
  | .re => .eD
  | .rd => .dD

/-- What follows the final `0` of a number's code, in output order. -/
def endL : NC → List Sym
  | .nN | .nQ | .nK | .nM | .aD => [.b true]
  | .eD => [.eE]
  | _ => []

def natNext : NC → St
  | .nN => .na .nQ
  | .nQ => .na .nK
  | .nK => .na .nM
  | .nM => .na .nP
  | .nP => .ia .ra
  | .aM => .na .aD
  | .aD => .cv
  | .eM => .na .eD
  | .eD => .ent
  | .dM => .na .dD
  | .dD => .revX

def nbP (c : NC) (x : Bool) : List Sym := if c = .nN then [.b x] else []

def cnt : Bool → Stk
  | true => .CJ
  | false => .CI

/-- Pushed on `O` for a bit of a number (its letters reversed). -/
def fW : Sym → List Sym
  | .b x => (bs (true :: bitC x)).reverse
  | _ => []

def rdR : St → Option Stk
  | .st0 => none
  | .na _ | .n1 _ | .n0 _ | .ia _ | .ib _ => some .inp
  | .cv => some .NB
  | .dbl => some .U
  | .bk => some .U2
  | .cpA => some .U
  | .cpB => some .U2
  | .row => some .V
  | .ent => some .U
  | .rst => some .U2
  | .revX => some .X
  | .colS => some .Y
  | .wr w => some (cnt w)
  | .rs _ => some .T
  | .rowS => some .Y
  | .copyE => some .Y
  | .inc w => some (cnt w)
  | .inc2 _ => some .T
  | .skip => some .Y
  | .clrJ => some .CJ
  | .back => some .Z
  | .dOut => some .D
  | .oOut => some .O

def δR : St → Option Sym → Option (St × (Stk → List Sym))
  | .st0, _ => some (.na .nN, pp [(.O, [.b true, .b true])])
  | .na c, some (.b true) => some (.n1 c, pp [])
  | .na c, some (.b false) => some (.n0 c, pp [])
  | .n1 c, some (.b x) => some (.na c, pp [(tgt c, fW (.b x)), (.NB, nbP c x)])
  | .n0 c, some (.b false) => some (natNext c, pp [(tgt c, (Sym.b false :: endL c).reverse)])
  | .ia r, some (.b true) => some (.ib r, pp [(rtgt r, [.b true, .b true])])
  | .ib r, some (.b x) => some (.na (mag r), pp [(rtgt r, (bs (bitC x)).reverse)])
  | .cv, some (.b x) => some (.dbl, pp [(.U2, if x then [.t] else [])])
  | .cv, none => some (.cpA, pp [])
  | .dbl, some .t => some (.dbl, pp [(.U2, [.t, .t])])
  | .dbl, none => some (.bk, pp [])
  | .bk, some .t => some (.bk, pp [(.U, [.t])])
  | .bk, none => some (.cv, pp [])
  | .cpA, some .t => some (.cpA, pp [(.U2, [.t]), (.V, [.t])])
  | .cpA, none => some (.cpB, pp [])
  | .cpB, some .t => some (.cpB, pp [(.U, [.t])])
  | .cpB, none => some (.row, pp [])
  | .row, some .t => some (.ent, pp [])
  | .row, none => some (.ia .rd, pp [])
  | .ent, some .t => some (.ia .re, pp [(.U2, [.t])])
  | .ent, none => some (.rst, pp [(.X, [.eR])])
  | .rst, some .t => some (.rst, pp [(.U, [.t])])
  | .rst, none => some (.row, pp [])
  | .revX, some x => some (.revX, pp [(.Y, [x])])
  | .revX, none => some (.colS, pp [])
  | .colS, some (.b x) => some (.wr false, pp [(.Y, [.b x]), (.O, [.b true, .b true])])
  | .colS, some .eE => some (.wr false, pp [(.Y, [.eE]), (.O, [.b true, .b true])])
  | .colS, some .eR => some (.dOut, pp [(.O, [.b false])])
  | .colS, none => some (.dOut, pp [(.O, [.b false])])
  | .wr w, some x => some (.wr w, pp [(.O, fW x), (.T, [x])])
  | .wr w, none => some (.rs w, pp [(.O, [.b false])])
  | .rs w, some x => some (.rs w, pp [(cnt w, [x])])
  | .rs false, none => some (.rowS, pp [])
  | .rs true, none => some (.copyE, pp [])
  | .rowS, some (.b x) => some (.wr true, pp [(.Y, [.b x]), (.O, [.b true, .b true])])
  | .rowS, some .eE => some (.wr true, pp [(.Y, [.eE]), (.O, [.b true, .b true])])
  | .rowS, none => some (.inc false, pp [(.O, [.b false])])
  | .copyE, some (.b x) => some (.copyE, pp [(.O, [.b x])])
  | .copyE, some .eE => some (.inc true, pp [])
  | .inc w, some (.b true) => some (.inc w, pp [(.T, [.b false])])
  | .inc w, some (.b false) => some (.inc2 w, pp [(cnt w, [.b true])])
  | .inc w, none => some (.inc2 w, pp [(cnt w, [.b true])])
  | .inc2 w, some x => some (.inc2 w, pp [(cnt w, [x])])
  | .inc2 true, none => some (.skip, pp [])
  | .inc2 false, none => some (.clrJ, pp [])
  | .skip, some .eR => some (.rowS, pp [(.Z, [.eR])])
  | .skip, some (.b x) => some (.skip, pp [(.Z, [.b x])])
  | .skip, some .eE => some (.skip, pp [(.Z, [.eE])])
  | .clrJ, some _ => some (.clrJ, pp [])
  | .clrJ, none => some (.back, pp [])
  | .back, some x => some (.back, pp [(.Y, [x])])
  | .back, none => some (.colS, pp [])
  | .dOut, some (.b x) => some (.dOut, pp [(.out, [.b x])])
  | .dOut, none => some (.oOut, pp [])
  | .oOut, some (.b x) => some (.oOut, pp [(.out, [.b x])])
  | _, _ => none

/-- The translator (without its clock). -/
def R : Spec Stk St Sym := ⟨rdR, δR⟩

/-! ## Facts on the stacks -/

@[simp] theorem tgt_ne_inp (c : NC) : tgt c ≠ .inp := by cases c <;> decide
@[simp] theorem inp_ne_tgt (c : NC) : Stk.inp ≠ tgt c := fun h => tgt_ne_inp c h.symm
@[simp] theorem tgt_ne_NB (c : NC) : tgt c ≠ .NB := by cases c <;> decide
@[simp] theorem NB_ne_tgt (c : NC) : Stk.NB ≠ tgt c := fun h => tgt_ne_NB c h.symm
@[simp] theorem tgt_mag (r : RC) : tgt (mag r) = rtgt r := by cases r <;> rfl
@[simp] theorem tgt_den (r : RC) : tgt (den r) = rtgt r := by cases r <;> rfl
@[simp] theorem natNext_mag (r : RC) : natNext (mag r) = .na (den r) := by cases r <;> rfl
@[simp] theorem endL_mag (r : RC) : endL (mag r) = [] := by cases r <;> rfl
@[simp] theorem nbP_mag (r : RC) (x : Bool) : nbP (mag r) x = [] := by cases r <;> rfl
@[simp] theorem nbP_den (r : RC) (x : Bool) : nbP (den r) x = [] := by cases r <;> rfl
@[simp] theorem rtgt_ne_inp (r : RC) : rtgt r ≠ .inp := by cases r <;> decide
@[simp] theorem inp_ne_rtgt (r : RC) : Stk.inp ≠ rtgt r := fun h => rtgt_ne_inp r h.symm
@[simp] theorem rtgt_ne_NB (r : RC) : rtgt r ≠ .NB := by cases r <;> decide
@[simp] theorem NB_ne_rtgt (r : RC) : Stk.NB ≠ rtgt r := fun h => rtgt_ne_NB r h.symm

theorem selfDelim_nil : selfDelim [] = [false, false] := rfl
theorem selfDelim_cons (x : Bool) (l : List Bool) : selfDelim (x :: l) = true :: x :: selfDelim l := by
  simp [selfDelim]

/-- The stacks outside `ks` are unchanged. -/
def Fr (ks : List Stk) (S S' : Stk → List Sym) : Prop := ∀ k, k ∉ ks → S' k = S k

theorem Fr.trans {ks : List Stk} {S S1 S2 : Stk → List Sym} (h1 : Fr ks S S1) (h2 : Fr ks S1 S2) :
    Fr ks S S2 := fun k hk => (h2 k hk).trans (h1 k hk)

theorem Fr.mono {ks ks' : List Stk} {S S' : Stk → List Sym} (h : Fr ks S S') (hs : ks ⊆ ks') :
    Fr ks' S S' := fun k hk => h k (fun m => hk (hs m))

theorem Fr.refl (ks : List Stk) (S : Stk → List Sym) : Fr ks S S := fun _ _ => rfl

/-! ## Numbers -/

theorem Runs.ex {c : Cfg Stk St Sym} {q : St} {S : Stk → List Sym} {t : ℕ} (h : R.Runs c (.run q S) t) :
    ∃ S', R.Runs c (.run q S') t ∧ S' = S := ⟨S, h, rfl⟩

theorem nat_run (c : NC) : ∀ (l : List Bool) (S : Stk → List Sym) (rest : List Sym),
    S .inp = bs (selfDelim l) ++ rest →
    ∃ S', R.Runs (.run (.na c) S) (.run (natNext c) S') (2 * l.length + 2) ∧ S' .inp = rest ∧
      S' (tgt c) = (bs (natC l) ++ endL c).reverse ++ S (tgt c) ∧
      S' .NB = l.reverse.flatMap (nbP c) ++ S .NB ∧ Fr [.inp, tgt c, .NB] S S'
  | [], S, rest, hS => by
    rw [selfDelim_nil] at hS
    obtain ⟨S1, h1, e1⟩ := Runs.ex (step_pop (M := R) (q := .na c) (q' := .n0 c) (k := .inp) (L := []) rfl hS
      rfl)
    obtain ⟨S2, h2, e2⟩ := Runs.ex (step_pop (M := R) (q := .n0 c) (q' := natNext c) (k := .inp)
      (L := [(tgt c, (Sym.b false :: endL c).reverse)]) rfl
      (by rw [e1]; simp : S1 .inp = Sym.b false :: rest) rfl)
    refine ⟨S2, h1.trans h2, by rw [e2]; simp, ?_, by rw [e2, e1]; simp, ?_⟩
    · rw [e2, e1]; simp [natC]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e2, e1]
      simp [Function.update_of_ne hk.1, Function.update_of_ne hk.2.1]
  | x :: l, S, rest, hS => by
    rw [selfDelim_cons] at hS
    obtain ⟨S1, h1, e1⟩ := Runs.ex (step_pop (M := R) (q := .na c) (q' := .n1 c) (k := .inp) (L := []) rfl
      (by simpa using hS) rfl)
    obtain ⟨S2, h2, e2⟩ := Runs.ex (step_pop (M := R) (q := .n1 c) (q' := .na c) (k := .inp)
      (L := [(tgt c, fW (.b x)), (.NB, nbP c x)]) rfl
      (by rw [e1]; simp : S1 .inp = Sym.b x :: (bs (selfDelim l) ++ rest)) rfl)
    obtain ⟨S', h3, f1, f2, f3, f4⟩ := nat_run c l S2 rest (by rw [e2]; simp)
    refine ⟨S', (h1.trans (h2.trans h3)).cast (by simp; ring), f1, ?_, ?_, ?_⟩
    · rw [f2, e2, e1]; simp [natC_cons, fW]
    · rw [f3, e2, e1]; simp
    · intro k hk
      rw [f4 k hk]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e2, e1]
      simp [Function.update_of_ne hk.1, Function.update_of_ne hk.2.1, Function.update_of_ne hk.2.2]

theorem nat_run' (c : NC) (hc : c ≠ .nN) (l : List Bool) (S : Stk → List Sym) (rest : List Sym)
    (hS : S .inp = bs (selfDelim l) ++ rest) :
    ∃ S', R.Runs (.run (.na c) S) (.run (natNext c) S') (2 * l.length + 2) ∧ S' .inp = rest ∧
      S' (tgt c) = (bs (natC l) ++ endL c).reverse ++ S (tgt c) ∧ Fr [.inp, tgt c] S S' := by
  obtain ⟨S', h, e1, e2, e3, e4⟩ := nat_run c l S rest hS
  refine ⟨S', h, e1, e2, ?_⟩
  intro k hk
  by_cases hN : k = .NB
  · subst hN; rw [e3]; simp [nbP, hc]
  · exact e4 k (by simp at hk ⊢; tauto)


/-! ## Helpers -/

theorem sp {q q' : St} {k : Stk} {S : Stk → List Sym} {x : Sym} {rest : List Sym}
    {L : List (Stk × List Sym)} (hr : R.rd q = some k) (hS : S k = x :: rest)
    (hd : R.δ q (some x) = some (q', pp L)) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' = pushAll L (Function.update S k rest) :=
  ⟨_, step_pop hr hS hd, rfl⟩

theorem se {q q' : St} {k : Stk} {S : Stk → List Sym} {L : List (Stk × List Sym)}
    (hr : R.rd q = some k) (hS : S k = []) (hd : R.δ q none = some (q', pp L)) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' = pushAll L S :=
  ⟨_, step_empty hr hS hd, rfl⟩

theorem sn {q q' : St} {S : Stk → List Sym} {L : List (Stk × List Sym)}
    (hr : R.rd q = none) (hd : R.δ q none = some (q', pp L)) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' = pushAll L S :=
  ⟨_, step_nord hr hd, rfl⟩

abbrev rep (n : ℕ) : List Sym := List.replicate n Sym.t

theorem flatMap_single (l : List Sym) : l.flatMap (fun y => [y]) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem rep_flatMap2 (v : ℕ) :
    (List.replicate v Sym.t).flatMap (fun _ => [Sym.t, Sym.t]) = List.replicate (2 * v) Sym.t := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (v + 1) = 2 + 2 * v by ring,
      List.replicate_add]
    rfl

theorem mem_rep {y : Sym} {n : ℕ} (h : y ∈ rep n) : y = .t := List.eq_of_mem_replicate h

theorem selfDelim_length (l : List Bool) : (selfDelim l).length = 2 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [selfDelim_cons]; simp [ih]; ring

theorem encRat_eq (x : ℚ) : encRat x =
    true :: decide (x.num < 0) :: (selfDelim x.num.natAbs.bits ++ selfDelim x.den.bits) := by
  simp [encRat, encInt, encNat, selfDelim_cons]

theorem encRat_length (x : ℚ) : (encRat x).length =
    2 * x.num.natAbs.bits.length + 2 * x.den.bits.length + 6 := by
  rw [encRat_eq]; simp [selfDelim_length]; ring

/-! ## Rationals -/

theorem rat_run (r : RC) (x : ℚ) (S : Stk → List Sym) (rest : List Sym)
    (hS : S .inp = bs (encRat x) ++ rest) :
    ∃ S', R.Runs (.run (.ia r) S) (.run (natNext (den r)) S') (encRat x).length ∧ S' .inp = rest ∧
      S' (rtgt r) = (bs (ratC x) ++ endL (den r)).reverse ++ S (rtgt r) ∧ Fr [.inp, rtgt r] S S' := by
  rw [encRat_eq] at hS
  have hS1 : S .inp = Sym.b true :: (Sym.b (decide (x.num < 0)) :: (bs (selfDelim x.num.natAbs.bits) ++
      (bs (selfDelim x.den.bits) ++ rest))) := by simpa using hS
  obtain ⟨S1, h1, e1⟩ := sp (q := .ia r) rfl hS1 rfl
  have hS2 : S1 .inp = Sym.b (decide (x.num < 0)) :: (bs (selfDelim x.num.natAbs.bits) ++
      (bs (selfDelim x.den.bits) ++ rest)) := by rw [e1]; simp
  obtain ⟨S2, h2, e2⟩ := sp (q := .ib r) rfl hS2 rfl
  obtain ⟨S3, h3, f1, f2, f3⟩ := nat_run' (mag r) (by cases r <;> decide) _ S2 _
    (by rw [e2]; simp : S2 .inp = bs (selfDelim x.num.natAbs.bits) ++ (bs (selfDelim x.den.bits) ++ rest))
  rw [natNext_mag] at h3
  obtain ⟨S4, h4, g1, g2, g3⟩ := nat_run' (den r) (by cases r <;> decide) _ S3 _
    (by rw [f1] : S3 .inp = bs (selfDelim x.den.bits) ++ rest)
  refine ⟨S4, (h1.trans (h2.trans (h3.trans h4))).cast ?_, g1, ?_, ?_⟩
  · rw [encRat_length]; ring
  · simp only [tgt_den, tgt_mag, endL_mag] at g2 f2
    rw [g2, f2, e2, e1]
    simp [ratC, intC]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp only [tgt_den, tgt_mag] at g3 f3
    rw [g3 k (by simp [hk.1, hk.2]), f3 k (by simp [hk.1, hk.2]), e2, e1]
    simp [Function.update_apply, hk.1, hk.2]

/-! ## The header -/

/-- The output up to the matrix. -/
def hdrL (n q k m p : ℕ) (a2 : ℚ) : List Bool :=
  [true, true] ++ natC n.bits ++ true :: natC q.bits ++ true :: natC k.bits ++ true :: natC m.bits ++
    true :: natC p.bits ++ ratC a2 ++ [true]

theorem flatMap_nbP (l : List Bool) : l.reverse.flatMap (nbP .nN) = (bs l).reverse := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [nbP] at ih ⊢; rw [ih]

theorem hdr_run (n q k m p : ℕ) (a2 : ℚ) (S : Stk → List Sym) (rest : List Sym)
    (hS : S .inp = bs (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2) ++ rest) :
    ∃ S', R.Runs (.run .st0 S) (.run .cv S')
        (1 + (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2).length) ∧
      S' .inp = rest ∧ S' .O = (bs (hdrL n q k m p a2)).reverse ++ S .O ∧
      S' .NB = (bs n.bits).reverse ++ S .NB ∧ Fr [.inp, .O, .NB] S S' := by
  obtain ⟨S0, h0, e0⟩ := sn (S := S) (q := .st0) rfl rfl
  obtain ⟨S1, h1, a1, a2', a3, a4⟩ := nat_run .nN n.bits S0 _
    (by rw [e0]; simpa [encNat] using hS :
      S0 .inp = bs (selfDelim n.bits) ++ (bs (encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2) ++ rest))
  obtain ⟨S2, h2, b1, b2, b3⟩ := nat_run' .nQ (by decide) q.bits S1 _
    (by rw [a1]; simp [encNat] :
      S1 .inp = bs (selfDelim q.bits) ++ (bs (encNat k ++ encNat m ++ encNat p ++ encRat a2) ++ rest))
  obtain ⟨S3, h3, c1, c2, c3⟩ := nat_run' .nK (by decide) k.bits S2 _
    (by rw [b1]; simp [encNat] :
      S2 .inp = bs (selfDelim k.bits) ++ (bs (encNat m ++ encNat p ++ encRat a2) ++ rest))
  obtain ⟨S4, h4, d1, d2, d3⟩ := nat_run' .nM (by decide) m.bits S3 _
    (by rw [c1]; simp [encNat] :
      S3 .inp = bs (selfDelim m.bits) ++ (bs (encNat p ++ encRat a2) ++ rest))
  obtain ⟨S5, h5, f1, f2, f3⟩ := nat_run' .nP (by decide) p.bits S4 _
    (by rw [d1]; simp [encNat] : S4 .inp = bs (selfDelim p.bits) ++ (bs (encRat a2) ++ rest))
  obtain ⟨S6, h6, g1, g2, g3⟩ := rat_run .ra a2 S5 rest (by rw [f1])
  refine ⟨S6, (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))).cast ?_, g1, ?_, ?_, ?_⟩
  · simp [encNat, selfDelim_length]
  · simp only [tgt, rtgt] at a2' b2 c2 d2 f2 g2
    rw [g2, f2, d2, c2, b2, a2', e0]
    simp [hdrL, endL, den]
  · have : S6 .NB = S1 .NB := by
      rw [g3 _ (by simp [rtgt]), f3 _ (by simp [tgt]), d3 _ (by simp [tgt]), c3 _ (by simp [tgt]),
        b3 _ (by simp [tgt])]
    rw [this, a3, flatMap_nbP, e0]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    have hO : k ≠ .O := hk.2.1
    rw [g3 k (by simp [rtgt, hk.1, hO]), f3 k (by simp [tgt, hk.1, hO]), d3 k (by simp [tgt, hk.1, hO]),
      c3 k (by simp [tgt, hk.1, hO]), b3 k (by simp [tgt, hk.1, hO]), a4 k (by simp [tgt, hk.1, hO, hk.2.2]),
      e0]
    simp [Function.update_apply, hO]

end InXd
end Machine4
