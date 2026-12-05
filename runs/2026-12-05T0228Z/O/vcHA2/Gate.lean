import Closure.UGAIn
import Closure.StackMachine

/-!
# O155 reader A: a TOTAL gate onto reader A's formula words (run 2026-12-05T0228Z)

Reader A's formula code `encFormula3` is a regular language: a flagged list of clauses, each three literals
`encNat var ++ [neg]`, `encNat` the flagged least-significant-first digits with a last digit `true` (canonical).
`acc` runs a finite automaton (`dl`, state `Fin 6 × Fin 3 × Option Bool`); `acc_iff`: it accepts exactly the words
`encFormula3 φ`.

`gateComp`: a stack machine that copies its input to a buffer while running the automaton, then writes the input
back if accepted and the code of a fixed unsatisfiable formula `φu` otherwise (`2|w| + 3` steps on EVERY word).
Typed: `TM2ComputableInPolyTime id ReaderA.encFormula3 gF`, `gF w` a formula with code `w` when `w` is a code (a
satisfiable one when `w ∈ ReaderA.ThreeSAT`), else `φu`. So `Satisfiable3 (gF w) ↔ w ∈ ReaderA.ThreeSAT`
(`sat_gF`); no injectivity of the code is needed.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCHB

/-! ## 1. The automaton -/

abbrev St := Fin 6 × Fin 3 × Option Bool

def dead : St := (5, 0, none)

def dl (s : St) (b : Bool) : St :=
  match s.1.val, b with
  | 0, true => (1, 0, none)
  | 0, false => (4, 0, none)
  | 1, true => (2, s.2.1, s.2.2)
  | 1, false => if s.2.2 = some false then dead else (3, s.2.1, none)
  | 2, d => (1, s.2.1, some d)
  | 3, _ => if s.2.1 = 2 then (0, 0, none) else (1, s.2.1 + 1, none)
  | _, _ => dead

theorem dl_top_t : dl (0, 0, none) true = (1, 0, none) := rfl
theorem dl_top_f : dl (0, 0, none) false = (4, 0, none) := rfl
theorem dl_nm_t (i : Fin 3) (l : Option Bool) : dl (1, i, l) true = (2, i, l) := rfl
theorem dl_nm_f (i : Fin 3) (l : Option Bool) :
    dl (1, i, l) false = if l = some false then dead else (3, i, none) := rfl
theorem dl_dg (i : Fin 3) (l : Option Bool) (d : Bool) : dl (2, i, l) d = (1, i, some d) := rfl
theorem dl_pl (i : Fin 3) (l : Option Bool) (b : Bool) :
    dl (3, i, l) b = if i = 2 then (0, 0, none) else (1, i + 1, none) := by
  cases b <;> rfl
theorem dl_fin (i : Fin 3) (l : Option Bool) (b : Bool) : dl (4, i, l) b = dead := by cases b <;> rfl
theorem dl_dead (b : Bool) : dl dead b = dead := by cases b <;> rfl

def run (s : St) (w : List Bool) : St := w.foldl dl s

theorem run_nil (s : St) : run s [] = s := rfl
theorem run_cons (s : St) (b : Bool) (w : List Bool) : run s (b :: w) = run (dl s b) w := rfl
theorem run_append (s : St) (u v : List Bool) : run s (u ++ v) = run (run s u) v := by
  simp [run, List.foldl_append]

theorem run_dead : ∀ w, run dead w = dead
  | [] => rfl
  | b :: w => by rw [run_cons, dl_dead, run_dead w]

def acc (w : List Bool) : Bool := decide ((run (0, 0, none) w).1 = 4)

/-! ## 2. Soundness: an accepted word is a formula code -/

def lastOf : List Bool → Option Bool → Option Bool
  | [], l => l
  | d :: ds, _ => lastOf ds (some d)

def nextS (i : Fin 3) : St := if i = 2 then (0, 0, none) else (1, i + 1, none)

theorem name_sound : ∀ (r : List Bool) (i : Fin 3) (l : Option Bool), (run (1, i, l) r).1 = 4 →
    ∃ ds rest, r = (ds.flatMap fun b => [true, b]) ++ false :: rest ∧ lastOf ds l ≠ some false ∧
      (run (3, i, none) rest).1 = 4
  | [], i, l, h => by simp [run_nil] at h
  | [true], i, l, h => by rw [run_cons, dl_nm_t, run_nil] at h; simp at h
  | true :: d :: r, i, l, h => by
    rw [run_cons, dl_nm_t, run_cons, dl_dg] at h
    obtain ⟨ds, rest, e, hl, hr⟩ := name_sound r i (some d) h
    exact ⟨d :: ds, rest, by simp [e], by simpa [lastOf] using hl, hr⟩
  | false :: r, i, l, h => by
    rw [run_cons, dl_nm_f] at h
    by_cases hl : l = some false
    · rw [if_pos hl, run_dead] at h; simp [dead] at h
    · rw [if_neg hl] at h
      exact ⟨[], r, by simp, by simpa [lastOf] using hl, h⟩

theorem pol_sound (r : List Bool) (i : Fin 3) (h : (run (3, i, none) r).1 = 4) :
    ∃ b rest, r = b :: rest ∧ (run (nextS i) rest).1 = 4 := by
  cases r with
  | nil => simp [run_nil] at h
  | cons b rest => exact ⟨b, rest, rfl, by rw [run_cons, dl_pl] at h; exact h⟩

def val : List Bool → ℕ
  | [] => 0
  | b :: ds => Nat.bit b (val ds)

theorem lastOf_some_ne_none : ∀ (ds : List Bool) (b : Bool), lastOf ds (some b) ≠ none
  | [], b => by simp [lastOf]
  | d :: ds, b => by simpa [lastOf] using lastOf_some_ne_none ds d

theorem val_bits_aux : ∀ (ds : List Bool) (b : Bool), lastOf ds (some b) = some true →
    val (b :: ds) ≠ 0 ∧ (val (b :: ds)).bits = b :: ds
  | [], b, h => by
    simp only [lastOf, Option.some.injEq] at h
    subst h
    refine ⟨by simp [val], ?_⟩
    simp [val]
  | d :: ds, b, h => by
    simp only [lastOf] at h
    obtain ⟨h0, hb⟩ := val_bits_aux ds d h
    have hv : val (b :: d :: ds) = Nat.bit b (val (d :: ds)) := rfl
    refine ⟨?_, ?_⟩
    · rw [hv]; intro h'; apply h0
      cases b <;> simp [Nat.bit] at h' <;> omega
    · rw [hv, Nat.bits_append_bit _ _ (fun h' => absurd h' h0), hb]

theorem val_bits (ds : List Bool) (h : lastOf ds none ≠ some false) : (val ds).bits = ds := by
  cases ds with
  | nil => simp [val]
  | cons b ds =>
    simp only [lastOf] at h
    have hne := lastOf_some_ne_none ds b
    have ht : lastOf ds (some b) = some true := by
      rcases hx : lastOf ds (some b) with _ | x
      · exact absurd hx hne
      · cases x
        · exact absurd hx h
        · rfl
    exact (val_bits_aux ds b ht).2

theorem encNat_eq (n : ℕ) : ReaderA.encNat n = (n.bits.flatMap fun b => [true, b]) ++ [false] := rfl

theorem lit_sound (r : List Bool) (i : Fin 3) (h : (run (1, i, none) r).1 = 4) :
    ∃ (l : ReaderA.Lit) (rest : List Bool), r = ReaderA.encLit l ++ rest ∧ (run (nextS i) rest).1 = 4 := by
  obtain ⟨ds, r1, e1, hl, h1⟩ := name_sound r i none h
  obtain ⟨b, r2, e2, h2⟩ := pol_sound r1 i h1
  refine ⟨⟨val ds, b⟩, r2, ?_, h2⟩
  rw [e1, e2]
  simp [ReaderA.encLit, encNat_eq, val_bits ds hl, ReaderA.encBool]

theorem clause_sound (r : List Bool) (h : (run (1, 0, none) r).1 = 4) :
    ∃ (c : ReaderA.Clause3) (rest : List Bool), r = ReaderA.encClause3 c ++ rest ∧
      (run (0, 0, none) rest).1 = 4 := by
  obtain ⟨l1, r1, e1, h1⟩ := lit_sound r 0 h
  have n0 : nextS 0 = (1, 1, none) := rfl
  rw [n0] at h1
  obtain ⟨l2, r2, e2, h2⟩ := lit_sound r1 1 h1
  have n1 : nextS 1 = (1, 2, none) := rfl
  rw [n1] at h2
  obtain ⟨l3, r3, e3, h3⟩ := lit_sound r2 2 h2
  have n2 : nextS 2 = (0, 0, none) := rfl
  rw [n2] at h3
  exact ⟨(l1, l2, l3), r3, by rw [e1, e2, e3]; simp [ReaderA.encClause3], h3⟩

theorem encLit_ne (l : ReaderA.Lit) : (ReaderA.encLit l).length ≠ 0 := by
  simp [ReaderA.encLit, ReaderA.encBool]

theorem top_sound : ∀ (n : ℕ) (r : List Bool), r.length = n → (run (0, 0, none) r).1 = 4 →
    ∃ φ, ReaderA.encFormula3 φ = r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hn h
    match r, hn, h with
    | [], _, h => simp [run_nil] at h
    | [false], _, _ => exact ⟨[], rfl⟩
    | false :: b :: r', _, h =>
      rw [run_cons, dl_top_f, run_cons, dl_fin, run_dead] at h; simp [dead] at h
    | true :: r', hn, h =>
      rw [run_cons, dl_top_t] at h
      obtain ⟨c, rest, e, hr⟩ := clause_sound r' h
      have hlt : rest.length < n := by
        rw [← hn, e]
        simp only [List.length_cons, List.length_append, ReaderA.encClause3]
        have := encLit_ne c.1
        omega
      obtain ⟨φ, hφ⟩ := ih _ hlt rest rfl hr
      refine ⟨c :: φ, ?_⟩
      rw [e, ← hφ]
      simp [ReaderA.encFormula3, ReaderA.encList]

/-! ## 3. Completeness: every formula code is accepted -/

theorem name_comp (i : Fin 3) (rest : List Bool) : ∀ (ds : List Bool) (l : Option Bool),
    lastOf ds l ≠ some false →
    run (1, i, l) ((ds.flatMap fun b => [true, b]) ++ false :: rest) = run (3, i, none) rest
  | [], l, h => by
    simp only [List.flatMap_nil, List.nil_append, run_cons, dl_nm_f]
    simp only [lastOf] at h
    rw [if_neg h]
  | d :: ds, l, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, run_cons, dl_nm_t, dl_dg]
    exact name_comp i rest ds (some d) (by simpa [lastOf] using h)

theorem bits_last (n : ℕ) : ∀ l : Option Bool, (l ≠ some false ∨ n ≠ 0) → lastOf n.bits l ≠ some false := by
  induction n using Nat.binaryRec' with
  | zero => intro l h; simpa [lastOf] using h
  | bit b n hb ih =>
    intro l _
    rw [Nat.bits_append_bit _ _ hb]
    simp only [lastOf]
    apply ih
    by_cases hn : n = 0
    · left; rw [hb hn]; simp
    · right; exact hn

theorem lit_comp (i : Fin 3) (l : ReaderA.Lit) (rest : List Bool) :
    run (1, i, none) (ReaderA.encLit l ++ rest) = run (nextS i) rest := by
  have e : ReaderA.encLit l ++ rest = (l.var.bits.flatMap fun b => [true, b]) ++ false :: (l.neg :: rest) := by
    simp [ReaderA.encLit, encNat_eq, ReaderA.encBool]
  rw [e, name_comp i _ _ none (bits_last _ none (Or.inl (by simp))), run_cons, dl_pl]
  rfl

theorem formula_comp : ∀ φ : ReaderA.Formula3, (run (0, 0, none) (ReaderA.encFormula3 φ)).1 = 4
  | [] => rfl
  | c :: φ => by
    have e : ReaderA.encFormula3 (c :: φ) =
        true :: (ReaderA.encLit c.1 ++ (ReaderA.encLit c.2.1 ++ (ReaderA.encLit c.2.2 ++
          ReaderA.encFormula3 φ))) := by
      simp [ReaderA.encFormula3, ReaderA.encList, ReaderA.encClause3]
    rw [e, run_cons, dl_top_t, lit_comp, show nextS 0 = (1, 1, none) from rfl, lit_comp,
      show nextS 1 = (1, 2, none) from rfl, lit_comp, show nextS 2 = (0, 0, none) from rfl]
    exact formula_comp φ

theorem acc_iff (w : List Bool) : acc w = true ↔ ∃ φ, ReaderA.encFormula3 φ = w := by
  constructor
  · intro h
    exact top_sound _ w rfl (by simpa [acc] using h)
  · rintro ⟨φ, rfl⟩
    simpa [acc] using formula_comp φ

/-! ## 4. The gate function and its formula -/

/-- A fixed unsatisfiable formula: `x₀ ∨ x₀ ∨ x₀` and `¬x₀ ∨ ¬x₀ ∨ ¬x₀`. -/
def φu : ReaderA.Formula3 := [(⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩), (⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩)]

theorem φu_unsat : ¬ ReaderA.Satisfiable3 φu := by
  rintro ⟨a, h⟩
  have h1 := h (⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩) (by simp [φu])
  have h2 := h (⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩) (by simp [φu])
  cases ha : a 0 <;> simp [ReaderA.clause3Sat, ReaderA.Lit.eval, ha] at h1 h2

def w0 : List Bool := ReaderA.encFormula3 φu

/-- The gate's word function. -/
def gateF (w : List Bool) : List Bool := if acc w then w else w0

open Classical in
/-- The gate's formula. -/
noncomputable def gF (w : List Bool) : ReaderA.Formula3 :=
  if h : ∃ φ, ReaderA.encFormula3 φ = w ∧ ReaderA.Satisfiable3 φ then Classical.choose h
  else if h' : ∃ φ, ReaderA.encFormula3 φ = w then Classical.choose h' else φu

theorem enc_gF (w : List Bool) : ReaderA.encFormula3 (gF w) = gateF w := by
  unfold gF gateF
  by_cases h : ∃ φ, ReaderA.encFormula3 φ = w ∧ ReaderA.Satisfiable3 φ
  · rw [dif_pos h, (Classical.choose_spec h).1]
    have : acc w = true := (acc_iff w).2 ⟨_, (Classical.choose_spec h).1⟩
    rw [if_pos this]
  · rw [dif_neg h]
    by_cases h' : ∃ φ, ReaderA.encFormula3 φ = w
    · rw [dif_pos h', Classical.choose_spec h', if_pos ((acc_iff w).2 h')]
    · rw [dif_neg h']
      have : ¬ acc w = true := fun ha => h' ((acc_iff w).1 ha)
      rw [if_neg this]; rfl

theorem sat_gF (w : List Bool) : ReaderA.Satisfiable3 (gF w) ↔ w ∈ ReaderA.ThreeSAT := by
  unfold gF
  by_cases h : ∃ φ, ReaderA.encFormula3 φ = w ∧ ReaderA.Satisfiable3 φ
  · rw [dif_pos h]; exact ⟨fun _ => h, fun _ => (Classical.choose_spec h).2⟩
  · rw [dif_neg h]
    have hn : w ∉ ReaderA.ThreeSAT := h
    by_cases h' : ∃ φ, ReaderA.encFormula3 φ = w
    · rw [dif_pos h']
      exact ⟨fun hs => absurd ⟨_, Classical.choose_spec h', hs⟩ h, fun hw => absurd hw hn⟩
    · rw [dif_neg h']
      exact ⟨fun hs => absurd hs φu_unsat, fun hw => absurd hw hn⟩

/-! ## 5. The gate machine -/

abbrev GQ := St ⊕ Fin 3

def P3 (k : Fin 3) (l : List Bool) : Fin 3 → List Bool := fun j => if j = k then l else []
def P0 : Fin 3 → List Bool := fun _ => []

/-- `inl s`: read the input, push it on the buffer, run the automaton; `inr 0`: flush the buffer to the output;
`inr 1`: drain the buffer; `inr 2`: halt after writing `w0`. -/
def gspec : Spec (Fin 3) GQ where
  rd q := match q with
    | .inl _ => some 0
    | .inr j => if j = 2 then none else some 1
  δ q o := match q, o with
    | .inl s, some b => some (.inl (dl s b), P3 1 [b])
    | .inl s, none => some (if s.1 = 4 then .inr 0 else .inr 1, P0)
    | .inr j, some b => if j = 0 then some (.inr 0, P3 2 [b]) else some (.inr 1, P0)
    | .inr j, none => if j = 1 then some (.inr 2, P3 2 w0) else none

theorem read_loop : ∀ (w : List Bool) (s : St) (B : List Bool),
    Runs gspec (.run (.inl s) ![w, B, []]) (.run (.inl (run s w)) ![[], w.reverse ++ B, []]) w.length
  | [], s, B => by simpa [run_nil] using Runs.refl gspec _
  | b :: w, s, B => by
    have h1 : Runs gspec (.run (.inl s) ![b :: w, B, []]) (.run (.inl (dl s b)) ![w, b :: B, []]) 1 := by
      apply Runs.single
      simp [step, popS, gspec, P3]
      funext k; fin_cases k <;> simp [P3]
    have h2 := read_loop w (dl s b) (b :: B)
    have := h1.trans h2
    simpa [run_cons, Nat.add_comm] using this

theorem flush_loop : ∀ (B O : List Bool),
    Runs gspec (.run (.inr 0) ![[], B, O]) (.run (.inr 0) ![[], [], B.reverse ++ O]) B.length
  | [], O => by simpa using Runs.refl gspec _
  | b :: B, O => by
    have h1 : Runs gspec (.run (.inr 0) ![[], b :: B, O]) (.run (.inr 0) ![[], B, b :: O]) 1 := by
      apply Runs.single
      simp [step, popS, gspec, P3]
      funext k; fin_cases k <;> simp [P3]
    have := h1.trans (flush_loop B (b :: O))
    simpa [Nat.add_comm] using this

theorem drain_loop : ∀ B : List Bool,
    Runs gspec (.run (.inr 1) ![[], B, []]) (.run (.inr 1) ![[], [], []]) B.length
  | [] => by simpa using Runs.refl gspec _
  | b :: B => by
    have h1 : Runs gspec (.run (.inr 1) ![[], b :: B, []]) (.run (.inr 1) ![[], B, []]) 1 := by
      apply Runs.single
      simp [step, popS, gspec, P0]
      funext k; fin_cases k <;> simp
    have := h1.trans (drain_loop B)
    simpa [Nat.add_comm] using this

theorem gate_runs (w : List Bool) : ∃ t ≤ 2 * w.length + 3,
    Runs gspec (.run (.inl (0, 0, none)) (Function.update (fun _ => []) 0 w))
      (.done (Function.update (fun _ => []) 2 (gateF w))) t := by
  have e0 : Function.update (fun _ => ([] : List Bool)) (0 : Fin 3) w = ![w, [], []] := by
    funext k; fin_cases k <;> simp
  rw [e0]
  have h1 := read_loop w (0, 0, none) []
  simp only [List.append_nil] at h1
  by_cases ha : acc w = true
  · have hs : (run (0, 0, none) w).1 = 4 := by simpa [acc] using ha
    have h2 : Runs gspec (.run (.inl (run (0, 0, none) w)) ![[], w.reverse, []])
        (.run (.inr 0) ![[], w.reverse, []]) 1 := by
      apply Runs.single
      simp [step, popS, gspec, P0, hs]
    have h3 := flush_loop w.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
    have h4 : Runs gspec (.run (.inr 0) ![[], [], w]) (.done (Function.update (fun _ => []) 2 (gateF w))) 1 := by
      apply Runs.single
      simp [step, popS, gspec, gateF, ha]
      funext k; fin_cases k <;> simp
    exact ⟨_, by omega, ((h1.trans h2).trans h3).trans h4⟩
  · have hs : ¬ (run (0, 0, none) w).1 = 4 := by simpa [acc] using ha
    have h2 : Runs gspec (.run (.inl (run (0, 0, none) w)) ![[], w.reverse, []])
        (.run (.inr 1) ![[], w.reverse, []]) 1 := by
      apply Runs.single
      simp [step, popS, gspec, P0, hs]
    have h3 := drain_loop w.reverse
    simp only [List.length_reverse] at h3
    have h4 : Runs gspec (.run (.inr 1) ![[], [], []]) (.run (.inr 2) ![[], [], w0]) 1 := by
      apply Runs.single
      simp [step, popS, gspec, P3]
      funext k; fin_cases k <;> simp [P3]
    have h5 : Runs gspec (.run (.inr 2) ![[], [], w0]) (.done (Function.update (fun _ => []) 2 (gateF w))) 1 := by
      apply Runs.single
      simp [step, popS, gspec, gateF, ha]
      funext k; fin_cases k <;> simp
    exact ⟨_, by omega, (((h1.trans h2).trans h3).trans h4).trans h5⟩

/-- **The total gate onto reader A's formula words**, `2|w| + 3` steps on every word. -/
noncomputable def gateComp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) ReaderA.encFormula3 gF :=
  UGA.computableT (id : List Bool → List Bool) ReaderA.encFormula3 gF gspec (.inl (0, 0, none)) 0 2
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) fun w => by
      obtain ⟨t, ht, h⟩ := gate_runs w
      refine ⟨t, by simpa using ht, ?_⟩
      rw [enc_gF]; exact h

theorem gateComp_fin : ∀ k, Finite (gateComp.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

end VCHB

#print axioms VCHB.acc_iff
#print axioms VCHB.sat_gF
#print axioms VCHB.gateComp
