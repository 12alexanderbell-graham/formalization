import Closure.MinUncutBCIface
import Closure.MinUncutBGlue
import Closure.MaxCutOpt
import Closure.StackMachines

/-!
# O155 reader B, `reading_minuncut_c_approx`: the total input translator `inT K` (run 2026-12-04T1828Z)

`MinUncutBC.inT K : InT K`. A finite-state transducer (`StackMachines.transducer`) reading OpenAI's frozen binary
3SAT words (the format `OptimalMaxCut.binary3SAT` decodes: per clause `true ::` three literals `sign :: frame digits`,
canonical digits, then `false`, nothing after) and writing, on EVERY word, a frozen Min-UnCut input
`nameBits K ++ formulaBits ψ`:

* every name is written renamed as the frame of `digits ++ [true]` (`MinUncutB.val`; the renaming `n ↦ val n.bits` is
  injective, so satisfiability is unchanged, `ren_sat`);
* at the first malformation (a non-canonical name, a word that ends inside a clause or before the terminator, a bit
  after the terminator) the current literal and clause are completed with dummy literals, the unsatisfiable gadget
  `x ∧ ¬x` (each as a three-slot clause) and the terminator are written, and the rest is ignored.

`total`: `ψ` is satisfiable iff `w` is a YES word of binary 3SAT. Valid words: `cnf_run` and `ren_sat` with the
frozen `decodeFormula_encFormula`. Other words: the run's invariant (`inv_all`) says the output is a well-formed formula
that contains the gadget unless the input has the shape `encClauses cs`; and `decodeFormula w = some φ` forces that
shape (`decode_sound`).
-/

open Turing OAI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncutBC

abbrev MLit := OAI.MinUncutGames.BinaryFormula.Literal
abbrev MCl := OAI.MinUncutGames.BinaryFormula.Clause
abbrev OLit := OAI.MaxCutGames.BinaryFormula.Literal
abbrev OCl := OAI.MaxCutGames.BinaryFormula.Clause
abbrev ofr := OAI.MaxCutGames.BinaryEncoding.frame

/-! ## 1. Soundness of the frozen parser: a decoded word is the encoding of its formula -/

section P
open OAI.MaxCutGames.BinaryEncoding

theorem pf_sound : ∀ (l ds r : List Bool), parseFrame l = some (ds, r) → l = frame ds ++ r
  | [], _, _, h => by simp [parseFrame] at h
  | false :: rest, ds, r, h => by
    simp only [parseFrame, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | [true], _, _, h => by simp [parseFrame] at h
  | true :: b :: rest, ds, r, h => by
    simp only [parseFrame] at h
    cases h' : parseFrame rest with
    | none => simp [h'] at h
    | some p =>
      obtain ⟨ds', r'⟩ := p
      simp only [h', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [pf_sound rest ds' r' h']; simp [frame]

theorem pn_sound (l : List Bool) (n : ℕ) (r : List Bool) (h : parseName l = some (n, r)) :
    l = frame n.bits ++ r := by
  unfold parseName at h
  cases h' : parseFrame l with
  | none => simp [h'] at h
  | some p =>
    obtain ⟨ds, r'⟩ := p
    simp only [h', Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [pf_sound l ds r' h', ← hc]

theorem pl_sound (l : List Bool) (lit : OLit) (r : List Bool) (h : parseLiteral l = some (lit, r)) :
    l = ClosureMaxCut.encLit lit ++ r := by
  match l, h with
  | [], h => simp [parseLiteral] at h
  | s :: input, h =>
    simp only [parseLiteral] at h
    cases h' : parseName input with
    | none => simp [h'] at h
    | some p =>
      obtain ⟨n, r'⟩ := p
      simp only [h', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [pn_sound input n r' h']; simp [ClosureMaxCut.encLit]

theorem pc_sound (l : List Bool) (cl : OCl) (r : List Bool) (h : parseClause l = some (cl, r)) :
    l = ClosureMaxCut.encClause cl ++ r := by
  unfold parseClause at h
  cases h1 : parseLiteral l with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨a, l1⟩ := p1
    cases h2 : parseLiteral l1 with
    | none => simp [h1, h2] at h
    | some p2 =>
      obtain ⟨b, l2⟩ := p2
      cases h3 : parseLiteral l2 with
      | none => simp [h1, h2, h3] at h
      | some p3 =>
        obtain ⟨c, l3⟩ := p3
        simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [pl_sound _ _ _ h1, pl_sound _ _ _ h2, pl_sound _ _ _ h3]
        simp [ClosureMaxCut.encClause]

theorem pcs_sound : ∀ (fuel : ℕ) (l : List Bool) (cs : List OCl) (r : List Bool),
    parseClauses fuel l = some (cs, r) → l = ClosureMaxCut.encClauses cs ++ r
  | 0, _, _, _, h => by simp [parseClauses] at h
  | _ + 1, [], _, _, h => by simp [parseClauses] at h
  | _ + 1, false :: rest, cs, r, h => by
    simp only [parseClauses, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | fuel + 1, true :: input, cs, r, h => by
    simp only [parseClauses] at h
    cases h1 : parseClause input with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨cl, l1⟩ := p1
      cases h2 : parseClauses fuel l1 with
      | none => simp [h1, h2] at h
      | some p2 =>
        obtain ⟨cs', r'⟩ := p2
        simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [pc_sound _ _ _ h1, pcs_sound fuel l1 cs' r' h2]
        simp [ClosureMaxCut.encClauses]

theorem decode_sound (w : List Bool) (φ : OAI.MaxCutGames.BinaryFormula.Formula)
    (h : decodeFormula w = some φ) : w = ClosureMaxCut.encClauses φ.clauses := by
  unfold decodeFormula at h
  cases h1 : parseClauses (w.length + 1) w with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨cs, r⟩ := p
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hr
    simp only [Option.some.injEq] at h
    subst hr; subst h
    simpa using pcs_sound _ _ _ _ h1

end P

open OAI.MinUncutGames.BinaryEncoding

/-! ## 2. The gadget, the dummy literals -/

/-- The three-slot clause `x ∨ x ∨ x` (`s = true`) or `¬x ∨ ¬x ∨ ¬x`, `x = val [] = 1`. -/
def gc (s : Bool) : MCl := #v[⟨MinUncutB.val [], s⟩, ⟨MinUncutB.val [], s⟩, ⟨MinUncutB.val [], s⟩]

def gadget : List MCl := [gc true, gc false]

def Gbits : List Bool := gadget.flatMap fun c => true :: clauseBits c

theorem flat_append (L cs : List MCl) :
    (L.flatMap fun c => true :: clauseBits c) ++ clausesBits cs = clausesBits (L ++ cs) := by
  induction L with
  | nil => rfl
  | cons c L ih => simp [clausesBits, ← ih]

theorem Gbits_append (cs : List MCl) : Gbits ++ clausesBits cs = clausesBits (gadget ++ cs) :=
  flat_append gadget cs

theorem gadget_unsat (cs : List MCl) (h : gadget ⊆ cs) :
    ¬ (⟨cs⟩ : OAI.MinUncutGames.BinaryFormula.Formula).Satisfiable := by
  rintro ⟨a, ha⟩
  have hm : gc (!a (MinUncutB.val [])) ∈ cs := h (by cases a (MinUncutB.val []) <;> simp [gadget])
  have := ha _ hm
  cases hv : a (MinUncutB.val []) <;>
    simp [gc, hv, OAI.MinUncutGames.BinaryFormula.Clause.eval,
      OAI.MinUncutGames.BinaryFormula.Literal.eval] at this

/-! ## 3. The transducer -/

inductive IQ
  | pre | c | s (k : Fin 3) | n (k : Fin 3) (l : Option Bool) | d (k : Fin 3) | e | x
  deriving DecidableEq, Fintype

def nextS : Fin 3 → IQ
  | 0 => .s 1
  | 1 => .s 2
  | 2 => .c

def δi (K : ℕ) : IQ → Bool → IQ × List Bool
  | .pre, true => (.s 0, nameBits K ++ [true])
  | .pre, false => (.e, nameBits K)
  | .c, true => (.s 0, [true])
  | .c, false => (.e, [])
  | .s k, b => (.n k none, [b])
  | .n k _, true => (.d k, [])
  | .n k none, false => (nextS k, [true, true, false])
  | .n k (some true), false => (nextS k, [true, true, false])
  | .n k (some false), false => (.x, [true, true, false] ++ MinUncutB.dums (2 - k.val) ++ Gbits)
  | .d k, b => (.n k (some b), [true, b])
  | .e, _ => (.x, Gbits)
  | .x, _ => (.x, [])

def fi (K : ℕ) : IQ → List Bool
  | .pre => nameBits K ++ Gbits ++ [false]
  | .c => Gbits ++ [false]
  | .s k => MinUncutB.dums (3 - k.val) ++ Gbits ++ [false]
  | .n k _ => [true, true, false] ++ MinUncutB.dums (2 - k.val) ++ Gbits ++ [false]
  | .d k => [true, true, false] ++ MinUncutB.dums (2 - k.val) ++ Gbits ++ [false]
  | .e => [false]
  | .x => [false]

theorem δi_len (K : ℕ) (q : IQ) (b : Bool) :
    (δi K q b).2.length ≤ (nameBits K).length + Gbits.length + 20 := by
  cases q with
  | n k l => cases l with
    | none => cases b <;> simp [δi]
    | some v => cases v <;> cases b <;> simp [δi, MinUncutB.dums_len] <;> omega
  | _ => cases b <;> simp [δi] <;> omega

theorem fi_len (K : ℕ) (q : IQ) : (fi K q).length ≤ (nameBits K).length + Gbits.length + 20 := by
  cases q <;> simp [fi, MinUncutB.dums_len] <;> omega

abbrev run (K : ℕ) : IQ → List Bool → List Bool := StackMachines.runT (δi K) (fi K)

theorem run_x (K : ℕ) : ∀ w : List Bool, run K .x w = [false]
  | [] => rfl
  | b :: w => by simp [StackMachines.runT, δi, run_x K w]

theorem run_pre (K : ℕ) : ∀ w : List Bool, run K .pre w = nameBits K ++ run K .c w
  | [] => by simp [StackMachines.runT, fi]
  | true :: w => by simp [StackMachines.runT, δi]
  | false :: w => by simp [StackMachines.runT, δi]

/-! ## 4. The run's invariant on every word -/

def VS (m : ℕ) (w : List Bool) : Prop :=
  ∃ ls0 : List OLit, ls0.length = m ∧ ∃ cs : List OCl,
    w = ls0.flatMap ClosureMaxCut.encLit ++ ClosureMaxCut.encClauses cs

def okD : Option Bool → List Bool → Prop
  | l, [] => l ≠ some false
  | _, b :: ds => (b :: ds).getLast? = some true

theorem okD_cons (l : Option Bool) (b : Bool) (ds : List Bool) : okD l (b :: ds) ↔ okD (some b) ds := by
  cases ds with
  | nil => cases b <;> simp [okD]
  | cons c ds => simp [okD, List.getLast?_cons_cons]

def VN (l : Option Bool) (m : ℕ) (w : List Bool) : Prop :=
  ∃ ds R, w = ofr ds ++ R ∧ okD l ds ∧ VS m R

def VD (m : ℕ) (w : List Bool) : Prop :=
  ∃ b ds R, w = b :: (ofr ds ++ R) ∧ okD (some b) ds ∧ VS m R

def Rem (m : ℕ) (V : Prop) (o : List Bool) : Prop :=
  ∃ ls : List MLit, ls.length = m ∧ ∃ cs : List MCl,
    o = ls.flatMap literalBits ++ clausesBits cs ∧ (V ∨ gadget ⊆ cs)

theorem Rem.mono {m : ℕ} {V V' : Prop} {o : List Bool} (hV : V → V') (h : Rem m V o) : Rem m V' o := by
  obtain ⟨ls, hl, cs, ho, hd⟩ := h
  exact ⟨ls, hl, cs, ho, hd.imp_left hV⟩

def IInv : IQ → List Bool → List Bool → Prop
  | .pre, _, _ => True
  | .c, w, o => Rem 0 (VS 0 w) o
  | .s k, w, o => Rem (3 - k.val) (VS (3 - k.val) w) o
  | .n k l, w, o => ∃ (bs r : List Bool), o = bs.flatMap (fun b => [true, b]) ++ [true, true, false] ++ r ∧
      Rem (2 - k.val) (VN l (2 - k.val) w) r
  | .d k, w, o => ∃ (bs r : List Bool), o = bs.flatMap (fun b => [true, b]) ++ [true, true, false] ++ r ∧
      Rem (2 - k.val) (VD (2 - k.val) w) r
  | .e, w, o => Rem 0 (w = []) o
  | .x, _, _ => True

theorem inv_next (k : Fin 3) (w o : List Bool) (h : IInv (nextS k) w o) : Rem (2 - k.val) (VS (2 - k.val) w) o := by
  fin_cases k <;> simpa [nextS, IInv] using h

theorem okD_none (ds : List Bool) (h : okD none ds) : ∃ n : ℕ, ds = n.bits := by
  cases ds with
  | nil => exact ⟨0, by simp⟩
  | cons b ds =>
    simp only [okD] at h
    have hne : b :: ds ≠ [] := by simp
    have e := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_getLast hne, Option.some.injEq] at h
    rw [h] at e
    exact ⟨MinUncutB.val (b :: ds).dropLast, by rw [MinUncutB.val_bits, e]⟩

theorem gad_rem (m : ℕ) (V : Prop) : Rem m V (MinUncutB.dums m ++ Gbits ++ [false]) :=
  ⟨List.replicate m MinUncutB.dlit, by simp, gadget, by
    rw [List.append_assoc, show [false] = clausesBits [] from rfl, Gbits_append]; simp [MinUncutB.dums],
    Or.inr (by simp)⟩

theorem inv_all (K : ℕ) : ∀ (w : List Bool) (q : IQ), IInv q w (run K q w)
  | [], q => by
    cases q with
    | pre => exact True.intro
    | x => exact True.intro
    | c => simpa [IInv, StackMachines.runT, fi, MinUncutB.dums] using gad_rem 0 (VS 0 [])
    | s k => simpa [IInv, StackMachines.runT, fi] using gad_rem (3 - k.val) (VS (3 - k.val) [])
    | n k l =>
      exact ⟨[], _, by simp [StackMachines.runT, fi], gad_rem (2 - k.val) _⟩
    | d k =>
      exact ⟨[], _, by simp [StackMachines.runT, fi], gad_rem (2 - k.val) _⟩
    | e => exact ⟨[], rfl, [], by simp [StackMachines.runT, fi, clausesBits], Or.inl rfl⟩
  | b :: w, q => by
    cases q with
    | pre => exact True.intro
    | x => exact True.intro
    | c =>
      cases b with
      | true =>
        obtain ⟨ls, hl, cs, ho, hv⟩ := inv_all K w (.s 0)
        match ls, hl with
        | [l1, l2, l3], _ =>
          refine ⟨[], rfl, #v[l1, l2, l3] :: cs, ?_, ?_⟩
          · simp only [run, StackMachines.runT, δi] at ho ⊢
            rw [ho]; simp [clausesBits, clauseBits]
          · rcases hv with ⟨ls0, hl0, cs0, rfl⟩ | hg
            · left
              match ls0, hl0 with
              | [a1, a2, a3], _ =>
                exact ⟨[], rfl, #v[a1, a2, a3] :: cs0, by
                  simp [ClosureMaxCut.encClauses, ClosureMaxCut.encClause]⟩
            · exact Or.inr (List.subset_cons_of_subset _ hg)
      | false =>
        have h := inv_all K w .e
        simp only [IInv] at h
        simp only [IInv, run, StackMachines.runT, δi, List.nil_append]
        refine h.mono fun hw => ?_
        subst hw
        exact ⟨[], rfl, [], rfl⟩
    | s k =>
      obtain ⟨bs, r, ho, ls, hl, cs, hr, hv⟩ := inv_all K w (.n k none)
      refine ⟨⟨MinUncutB.val bs, b⟩ :: ls, by simp [hl]; omega, cs, ?_, ?_⟩
      · simp only [run, StackMachines.runT, δi] at ho ⊢
        rw [ho, hr]; simp [MinUncutB.lit_val]
      · rcases hv with ⟨ds, R, rfl, hok, ls0, hl0, cs0, rfl⟩ | hg
        · left
          obtain ⟨n, rfl⟩ := okD_none ds hok
          exact ⟨⟨n, b⟩ :: ls0, by simp [hl0]; omega, cs0, by simp [ClosureMaxCut.encLit]⟩
        · exact Or.inr hg
    | n k l =>
      cases b with
      | true =>
        obtain ⟨bs, r, ho, hR⟩ := inv_all K w (.d k)
        refine ⟨bs, r, ?_, hR.mono ?_⟩
        · simp only [run, StackMachines.runT, δi, List.nil_append] at ho ⊢; exact ho
        · rintro ⟨b', ds, R, rfl, hok, hvs⟩
          exact ⟨b' :: ds, R, by simp [ofr, OAI.MaxCutGames.BinaryEncoding.frame], (okD_cons l b' ds).2 hok, hvs⟩
      | false =>
        cases l with
        | none =>
          have h := inv_next k w _ (inv_all K w (nextS k))
          refine ⟨[], _, by simp [run, StackMachines.runT, δi], h.mono ?_⟩
          intro hv
          exact ⟨[], w, by simp [ofr, OAI.MaxCutGames.BinaryEncoding.frame], by simp [okD], hv⟩
        | some v =>
          cases v with
          | true =>
            have h := inv_next k w _ (inv_all K w (nextS k))
            refine ⟨[], _, by simp [run, StackMachines.runT, δi], h.mono ?_⟩
            intro hv
            exact ⟨[], w, by simp [ofr, OAI.MaxCutGames.BinaryEncoding.frame], by simp [okD], hv⟩
          | false =>
            refine ⟨[], MinUncutB.dums (2 - k.val) ++ Gbits ++ [false], ?_, gad_rem _ _⟩
            simp [run, StackMachines.runT, δi, run_x]
    | d k =>
      obtain ⟨bs, r, ho, hR⟩ := inv_all K w (.n k (some b))
      refine ⟨b :: bs, r, ?_, hR.mono ?_⟩
      · simp only [run, StackMachines.runT, δi] at ho ⊢; rw [ho]; simp
      · rintro ⟨ds, R, rfl, hok, hvs⟩
        exact ⟨b, ds, R, rfl, hok, hvs⟩
    | e =>
      refine ⟨[], rfl, gadget, ?_, Or.inr (by simp)⟩
      simp only [run, StackMachines.runT, δi, run_x]
      rw [show [false] = clausesBits [] from rfl, Gbits_append]; simp

/-! ## 5. Valid words: the renamed formula -/

def renL (l : OLit) : MLit := ⟨MinUncutB.m l.name, l.positive⟩

def renC (cl : OCl) : MCl := #v[renL cl[0], renL cl[1], renL cl[2]]

theorem okD_bits (n : ℕ) : okD none n.bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [okD]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    by_cases hn : n = 0
    · subst hn; have := h rfl; subst this; simp [okD]
    · have hne : n.bits ≠ [] := by
        intro h0; apply hn; rw [← ClosureMinUncut.bitsValue_bits n, h0]; rfl
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
      rw [hc] at ih ⊢
      simp only [okD] at ih ⊢
      rw [List.getLast?_cons_cons]; exact ih

theorem name_run (K : ℕ) (k : Fin 3) (rest : List Bool) : ∀ (ds : List Bool) (l0 : Option Bool), okD l0 ds →
    run K (.n k l0) (ofr ds ++ rest) =
      ds.flatMap (fun b => [true, b]) ++ [true, true, false] ++ run K (nextS k) rest
  | [], l0, h => by
    cases l0 with
    | none => simp [run, StackMachines.runT, δi, ofr, OAI.MaxCutGames.BinaryEncoding.frame]
    | some v =>
      cases v with
      | true => simp [run, StackMachines.runT, δi, ofr, OAI.MaxCutGames.BinaryEncoding.frame]
      | false => simp [okD] at h
  | b :: ds, l0, h => by
    have ih := name_run K k rest ds (some b) ((okD_cons l0 b ds).1 h)
    simp only [ofr, OAI.MaxCutGames.BinaryEncoding.frame, List.cons_append] at ih ⊢
    simp [run, StackMachines.runT, δi, ih]

theorem lit_run (K : ℕ) (k : Fin 3) (l : OLit) (rest : List Bool) :
    run K (.s k) (ClosureMaxCut.encLit l ++ rest) = literalBits (renL l) ++ run K (nextS k) rest := by
  have h := name_run K k rest l.name.bits none (okD_bits _)
  simp only [ClosureMaxCut.encLit, List.cons_append]
  rw [show run K (.s k) (l.positive :: (OAI.MaxCutGames.BinaryEncoding.frame l.name.bits ++ rest)) =
      [l.positive] ++ run K (.n k none) (ofr l.name.bits ++ rest) by simp [run, StackMachines.runT, δi]]
  rw [h, renL, MinUncutB.m, MinUncutB.lit_val]
  simp

theorem cnf_run (K : ℕ) : ∀ cs : List OCl,
    run K .c (ClosureMaxCut.encClauses cs) = clausesBits (cs.map renC)
  | [] => by simp [run, StackMachines.runT, δi, fi, ClosureMaxCut.encClauses, clausesBits]
  | cl :: cs => by
    have ih := cnf_run K cs
    have e : ClosureMaxCut.encClauses (cl :: cs) =
        true :: (ClosureMaxCut.encLit cl[0] ++ (ClosureMaxCut.encLit cl[1] ++
          (ClosureMaxCut.encLit cl[2] ++ ClosureMaxCut.encClauses cs))) := by
      simp [ClosureMaxCut.encClauses, ClosureMaxCut.encClause]
    have e2 : ∀ u : List Bool, run K .c (true :: u) = [true] ++ run K (.s 0) u := fun u => by
      simp [run, StackMachines.runT, δi]
    rw [e, e2, lit_run, show nextS 0 = .s 1 from rfl, lit_run, show nextS 1 = .s 2 from rfl, lit_run,
      show nextS 2 = .c from rfl, ih]
    simp [clausesBits, clauseBits, renC]

theorem renL_eval (a : ℕ → Bool) (l : OLit) :
    (renL l).eval a = l.eval (a ∘ MinUncutB.m) := by
  obtain ⟨n, s⟩ := l
  cases s <;> rfl

theorem renC_eval (a : ℕ → Bool) (cl : OCl) :
    (renC cl).eval a = cl.eval (a ∘ MinUncutB.m) := by
  simp [renC, OAI.MinUncutGames.BinaryFormula.Clause.eval, OAI.MaxCutGames.BinaryFormula.Clause.eval,
    renL_eval]

theorem ren_sat (cs : List OCl) :
    (⟨cs.map renC⟩ : OAI.MinUncutGames.BinaryFormula.Formula).Satisfiable ↔
      (⟨cs⟩ : OAI.MaxCutGames.BinaryFormula.Formula).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ MinUncutB.m, fun cl hcl => by
      rw [← renC_eval]; exact ha _ (List.mem_map.2 ⟨cl, hcl, rfl⟩)⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun y => a (Function.invFun MinUncutB.m y), fun cl hcl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    rw [renC_eval]
    have e : ((fun y => a (Function.invFun MinUncutB.m y)) ∘ MinUncutB.m) = a := by
      funext x; simp [Function.leftInverse_invFun MinUncutB.m_inj x]
    rw [e]; exact ha c hc

/-! ## 6. The translator -/

theorem total (K : ℕ) (w : List Bool) :
    ∃ ψ : OAI.MinUncutGames.BinaryFormula.Formula,
      run K .pre w = MinUncut.inputBits (K, ψ) ∧ (ψ.Satisfiable ↔ OptimalMaxCut.binary3SAT w) := by
  by_cases hv : ∃ cs, w = ClosureMaxCut.encClauses cs
  · obtain ⟨cs, rfl⟩ := hv
    refine ⟨⟨cs.map renC⟩, ?_, ?_⟩
    · rw [run_pre, cnf_run]; rfl
    · rw [ren_sat]
      exact (ClosureMaxCut.binary3SAT_encFormula ⟨cs⟩).symm
  · obtain ⟨ls, hl, cs, ho, hd⟩ := inv_all K w .c
    rw [List.length_eq_zero_iff] at hl; subst hl
    have hg : gadget ⊆ cs := by
      rcases hd with ⟨ls0, hl0, cs0, rfl⟩ | hg
      · rw [List.length_eq_zero_iff] at hl0; subst hl0
        exact absurd ⟨cs0, by simp⟩ hv
      · exact hg
    refine ⟨⟨cs⟩, by rw [run_pre, ho]; rfl, ?_⟩
    refine iff_of_false (gadget_unsat cs hg) ?_
    rintro ⟨φ, hφ, -⟩
    exact hv ⟨φ.clauses, decode_sound w φ hφ⟩

/-- **The total input translator** of reader B's Min-UnCut `C`-approximation reading. -/
noncomputable def inT (K : ℕ) : InT K where
  F := run K .pre
  total := total K
  comp := StackMachines.transducer (δi K) (fi K) .pre _ (δi_len K) (fi_len K)
  fin := fun _ => by change Finite Bool; infer_instance

end MinUncutBC

#print axioms MinUncutBC.decode_sound
#print axioms MinUncutBC.inv_all
#print axioms MinUncutBC.cnf_run
#print axioms MinUncutBC.total
#print axioms MinUncutBC.inT
