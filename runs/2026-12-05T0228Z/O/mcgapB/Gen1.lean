import Closure.MCBIface
import Closure.StackMachine

/-!
# O155 reader B, `reading_maxcut_gap`: the pair-stream generator `G` as a stack machine (run 2026-12-05T0228Z)

Input `Raw.enc r = frm n.bits ++ frm s.bits ++ tbl`; output `stream n s tbl` (`IfaceMCB.lean`). Every number is
handled in unary (valid inputs only: `s ≤ n*n`, `|tbl| = n*n`, so every count is at most the input length).

Stacks (`Fin 12`): 0 input / table, 1 `R` (bits of the frame) then `X` (scratch for `N`), 2 `A` (Horner
accumulator, then `s`) then `Y` (scratch for `M` and `P`), 3 `B` (Horner) then `T` (table, reversed) then `I'`,
4 `N` (`n`), 5 `Rc` (rows left), 6 `E` (edges), 7 `M`, 8 `P`, 9 `I` (row index), 10 `O` (output, reversed),
11 the output.

Phases: frame of `n` (bits on `R`), Horner (`v ↦ 2v + d`, doubling `A` onto `B` and back), `n` copied to `N` and
`Rc`; frame of `s`, Horner (`s` on `A`); the table moved onto `T` counting half its `true` entries on `E` (a parity
bit in the state), moved back; `M = max s E`, `P = s - E` by popping `A` and `E` together; the header `tk (n+P)`;
row `i < n`: skip `i` entries, emit `wt M x` for the others, then `P` times `wt M false`; padding rows; drain; flush.
This file: the machine, `RL` (runs with a step bound) and the phases up to `M`, `P`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MCB

/-! ## A typed `StackMachine.computable` (copy of run 2026-12-05T0028Z's `UGA.computableT`) -/

section Typed
variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type} [Fintype Q] [DecidableEq Q]

noncomputable def computableT {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (p : Polynomial ℕ)
    (h : ∀ a, ∃ t ≤ p.eval (ea a).length, Runs M (.run q₀ (Function.update (fun _ => []) k₀ (ea a)))
      (.done (Function.update (fun _ => []) k₁ (eb (f a)))) t) :
    Turing.TM2ComputableInPolyTime ea eb f where
  tm := tm M q₀ k₀ k₁
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := p
  outputsFun a := by
    refine ⟨⟨Classical.choose (h a), ?_⟩, ?_⟩
    · simp only [Option.map_some]
      have e1 : (List.map (Equiv.refl Bool).invFun (ea a) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₀)) = ea a := List.map_id _
      have e2 : (List.map (Equiv.refl Bool).invFun (eb (f a)) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₁)) = eb (f a) := List.map_id _
      rw [e1, e2, init_eq, halt_eq]
      have := (Classical.choose_spec (h a)).2
      unfold Runs at this
      exact (tm2_iter M _ _).trans (congrArg (Option.map emb) this)
    · have hm : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => List.map_id l
      simpa only [hm] using (Classical.choose_spec (h a)).1

end Typed

/-! ## The machine -/

inductive GQ
  | fA (ph : Bool) | fB (ph : Bool) | hR (ph : Bool) | db (ph d : Bool) | ad (ph d : Bool) | cb (ph : Bool)
  | sp | ct (par : Bool) | bk | pm1 | pm2 | pmA | pmE | h1 | h2 | h3 | h4
  | r0 | e0 | e1 | es | ee | em (r : Bool) | emb (r : Bool) | re1 | re2 | rz | rzb
  | pd0 | pz | pzb | d1 | d2 | d3 | fl
  deriving DecidableEq, Fintype

/-- `l` pushed on stack `k`. -/
def Pk (k : Fin 12) (l : List Bool) : Fin 12 → List Bool := fun j => if j = k then l else []
/-- `l` on `k`, `m` on `k'`. -/
def Pk2 (k : Fin 12) (l : List Bool) (k' : Fin 12) (m : List Bool) : Fin 12 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def Pk0 : Fin 12 → List Bool := fun _ => []

/-- Reversed codes: `(wt M false).reverse`, `(tk 1).reverse`. -/
def zR : List Bool := [false, true, true, true, false, true]
def oR : List Bool := [false, true, true, true]

def spec : Spec (Fin 12) GQ where
  rd q := match q with
    | .fA _ | .fB _ | .ct _ | .es | .ee => some 0
    | .hR _ | .h2 | .re1 => some 1
    | .db _ _ | .sp | .pm1 | .pmA | .h4 | .emb _ | .rzb | .pzb => some 2
    | .ad _ _ => none
    | .cb _ | .bk | .re2 => some 3
    | .h1 | .e0 | .d1 => some 4
    | .r0 => some 5
    | .pm2 | .pmE => some 6
    | .em _ | .d3 => some 7
    | .h3 | .rz | .pd0 | .pz => some 8
    | .e1 | .d2 => some 9
    | .fl => some 10
  δ q o := match q, o with
    | .fA ph, some true => some (.fB ph, Pk0)
    | .fA ph, _ => some (.hR ph, Pk0)
    | .fB ph, some b => some (.fA ph, Pk 1 [b])
    | .fB ph, none => some (.hR ph, Pk0)
    | .hR ph, some d => some (.db ph d, Pk0)
    | .hR ph, none => some (if ph then .sp else .ct false, Pk0)
    | .db ph d, some _ => some (.db ph d, Pk 3 [true, true])
    | .db ph d, none => some (.ad ph d, Pk0)
    | .ad ph d, _ => some (.cb ph, if d then Pk 3 [true] else Pk0)
    | .cb ph, some _ => some (.cb ph, Pk 2 [true])
    | .cb ph, none => some (.hR ph, Pk0)
    | .sp, some _ => some (.sp, Pk2 4 [true] 5 [true])
    | .sp, none => some (.fA false, Pk0)
    | .ct par, some x => some (.ct (if x then !par else par), Pk2 3 [x] 6 (if x && par then [true] else []))
    | .ct _, none => some (.bk, Pk0)
    | .bk, some x => some (.bk, Pk 0 [x])
    | .bk, none => some (.pm1, Pk0)
    | .pm1, some _ => some (.pm2, Pk0)
    | .pm1, none => some (.pmE, Pk0)
    | .pm2, some _ => some (.pm1, Pk 7 [true])
    | .pm2, none => some (.pmA, Pk2 7 [true] 8 [true])
    | .pmA, some _ => some (.pmA, Pk2 7 [true] 8 [true])
    | .pmA, none => some (.h1, Pk0)
    | .pmE, some _ => some (.pmE, Pk 7 [true])
    | .pmE, none => some (.h1, Pk0)
    | .h1, some _ => some (.h1, Pk2 1 [true] 10 [true, true])
    | .h1, none => some (.h2, Pk0)
    | .h2, some _ => some (.h2, Pk 4 [true])
    | .h2, none => some (.h3, Pk0)
    | .h3, some _ => some (.h3, Pk2 2 [true] 10 [true, true])
    | .h3, none => some (.h4, Pk0)
    | .h4, some _ => some (.h4, Pk 8 [true])
    | .h4, none => some (.r0, Pk 10 [false, true])
    | .r0, some _ => some (.e0, Pk0)
    | .r0, none => some (.pd0, Pk0)
    | .e0, some _ => some (.e1, Pk 1 [true])
    | .e0, none => some (.re1, Pk0)
    | .e1, some _ => some (.es, Pk 3 [true])
    | .e1, none => some (.ee, Pk0)
    | .es, _ => some (.e0, Pk0)
    | .ee, some true => some (.em true, Pk 10 oR)
    | .ee, _ => some (.e0, Pk 10 zR)
    | .em r, some _ => some (.em r, Pk2 2 [true] 10 [true, true])
    | .em r, none => some (.emb r, Pk 10 [false, true])
    | .emb r, some _ => some (.emb r, Pk 7 [true])
    | .emb r, none => some (if r then .e0 else .pz, Pk0)
    | .re1, some _ => some (.re1, Pk 4 [true])
    | .re1, none => some (.re2, Pk0)
    | .re2, some _ => some (.re2, Pk 9 [true])
    | .re2, none => some (.rz, Pk 9 [true])
    | .rz, some _ => some (.rz, Pk2 2 [true] 10 zR)
    | .rz, none => some (.rzb, Pk0)
    | .rzb, some _ => some (.rzb, Pk 8 [true])
    | .rzb, none => some (.r0, Pk0)
    | .pd0, some _ => some (.em false, Pk 10 oR)
    | .pd0, none => some (.d1, Pk0)
    | .pz, some _ => some (.pz, Pk2 2 [true] 10 zR)
    | .pz, none => some (.pzb, Pk0)
    | .pzb, some _ => some (.pzb, Pk 8 [true])
    | .pzb, none => some (.pd0, Pk0)
    | .d1, some _ => some (.d1, Pk0)
    | .d1, none => some (.d2, Pk0)
    | .d2, some _ => some (.d2, Pk0)
    | .d2, none => some (.d3, Pk0)
    | .d3, some _ => some (.d3, Pk0)
    | .d3, none => some (.fl, Pk0)
    | .fl, some b => some (.fl, Pk 11 [b])
    | .fl, none => none

/-! ## Runs with a step bound -/

def RL (c c' : Cfg (Fin 12) GQ) (T : ℕ) : Prop := ∃ t ≤ T, Runs spec c c' t

theorem RL.trans {a b c : Cfg (Fin 12) GQ} {T₁ T₂ : ℕ} (h1 : RL a b T₁) (h2 : RL b c T₂) : RL a c (T₁ + T₂) := by
  obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2; exact ⟨_, by omega, h1.trans h2⟩

theorem RL.refl (a : Cfg (Fin 12) GQ) : RL a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem RL.single {a b : Cfg (Fin 12) GQ} (h : step spec a = some b) : RL a b 1 := ⟨1, le_rfl, Runs.single h⟩

theorem RL.mono {a b : Cfg (Fin 12) GQ} {T T' : ℕ} (h : RL a b T) (e : T ≤ T') : RL a b T' := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem RL.cast {a b b' : Cfg (Fin 12) GQ} {T : ℕ} (h : RL a b T) (e : b = b') : RL a b' T := e ▸ h

macro "cs" : tactic => `(tactic| (
  apply RL.single
  simp [step, popS, spec, Pk, Pk2, Pk0, zR, oR, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [Pk, Pk2, Pk0, zR, oR])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true

/-! ## Phase 1: a frame, bits pushed on `R` -/

theorem ph_frame (ph : Bool) : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool),
    RL (.run (.fA ph) ![frm bs ++ s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, bs.reverse ++ s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]) (2 * bs.length + 1)
  | [], s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by simp only [frm]; cs
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 => by
    have h := ph_frame ph bs s0 (b :: s1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    simp only [frm, List.cons_append]
    refine RL.mono (((RL.trans (b := .run (.fB ph) ![b :: (frm bs ++ s0), s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11]) (by cs) (by cs)).trans h).cast (by simp)) (by simp; omega)

/-! ## Phase 2: Horner's rule in unary -/

def horner (v : ℕ) (ds : List Bool) : ℕ := ds.foldl (fun v d => 2 * v + d.toNat) v

theorem horner_ge : ∀ (ds : List Bool) (v : ℕ), v ≤ horner v ds
  | [], v => le_rfl
  | d :: ds, v => by
    simp only [horner, List.foldl_cons]
    exact le_trans (by omega) (horner_ge ds (2 * v + d.toNat))

theorem ph_db (ph d : Bool) (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run (.db ph d) ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad ph d) ![s0, s1, [], rep (b + 2 * a), s4, s5, s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run (.db ph d) ![s0, s1, rep a, rep (b + 2), s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cs) (ph_db ph d s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 a (b + 2))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_cb (ph : Bool) (s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b : ℕ),
    RL (.run (.cb ph) ![s0, s1, rep a, rep b, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, s1, rep (a + b), [], s4, s5, s6, s7, s8, s9, s10, s11]) (b + 1)
  | a, 0 => by cs
  | a, b + 1 => by
    refine RL.mono ((RL.trans (b := .run (.cb ph) ![s0, s1, rep (a + 1), rep b, s4, s5, s6, s7, s8, s9, s10,
      s11]) (by cs) (ph_cb ph s0 s1 s4 s5 s6 s7 s8 s9 s10 s11 (a + 1) b)).cast (by congr 2; ring_nf)) (by omega)

/-- One Horner digit. -/
theorem ph_digit (ph d : Bool) (ds s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) (v : ℕ) :
    RL (.run (.hR ph) ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, ds, rep (2 * v + d.toNat), [], s4, s5, s6, s7, s8, s9, s10, s11]) (3 * v + 5) := by
  have h1 : RL (.run (.hR ph) ![s0, d :: ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.ad ph d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11]) (v + 2) :=
    RL.mono ((RL.trans (b := .run (.db ph d) ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11]) (by cs)
      (ph_db ph d s0 ds s4 s5 s6 s7 s8 s9 s10 s11 v 0)).cast (by simp)) (by omega)
  have h2 : RL (.run (.ad ph d) ![s0, ds, [], rep (2 * v), s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.cb ph) ![s0, ds, [], rep (2 * v + d.toNat), s4, s5, s6, s7, s8, s9, s10, s11]) 1 := by
    cases d
    · simp only [Bool.toNat_false, Nat.add_zero]; cs
    · simp only [Bool.toNat_true]; cs
  refine RL.mono (((h1.trans h2).trans (ph_cb ph s0 ds s4 s5 s6 s7 s8 s9 s10 s11 0 (2 * v + d.toNat))).cast
    (by simp)) (by cases d <;> simp <;> omega)

theorem ph_horner (ph : Bool) (s0 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (ds : List Bool) (v : ℕ),
    RL (.run (.hR ph) ![s0, ds, rep v, [], s4, s5, s6, s7, s8, s9, s10, s11])
      (.run (.hR ph) ![s0, [], rep (horner v ds), [], s4, s5, s6, s7, s8, s9, s10, s11])
      (ds.length * (3 * horner v ds + 5))
  | [], v => by simpa [horner] using RL.refl _
  | d :: ds, v => by
    have h1 := ph_digit ph d ds s0 s4 s5 s6 s7 s8 s9 s10 s11 v
    have h2 := ph_horner ph s0 s4 s5 s6 s7 s8 s9 s10 s11 ds (2 * v + d.toNat)
    have hv : 2 * v + d.toNat ≤ horner (2 * v + d.toNat) ds := horner_ge ds _
    refine RL.mono (h1.trans h2) ?_
    simp only [horner, List.foldl_cons, List.length_cons] at hv ⊢
    have : 3 * v + 5 ≤ 3 * List.foldl (fun v d => 2 * v + d.toNat) (2 * v + d.toNat) ds + 5 := by omega
    nlinarith

/-! ## Phase 3: `n` to `N` and `Rc` -/

theorem ph_sp (s0 s1 s3 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (a b c : ℕ),
    RL (.run .sp ![s0, s1, rep a, s3, rep b, rep c, s6, s7, s8, s9, s10, s11])
      (.run (.fA false) ![s0, s1, [], s3, rep (b + a), rep (c + a), s6, s7, s8, s9, s10, s11]) (a + 1)
  | 0, b, c => by cs
  | a + 1, b, c => by
    refine RL.mono ((RL.trans (b := .run .sp ![s0, s1, rep a, s3, rep (b + 1), rep (c + 1), s6, s7, s8, s9, s10,
      s11]) (by cs) (ph_sp s0 s1 s3 s6 s7 s8 s9 s10 s11 a (b + 1) (c + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

/-! ## Phase 4: count, back -/

/-- Edges pushed by the counting pass, from parity `par`. -/
def cnt : Bool → List Bool → ℕ
  | _, [] => 0
  | par, x :: xs => (if x && par then 1 else 0) + cnt (if x then !par else par) xs

theorem cnt_eq : ∀ (xs : List Bool) (par : Bool), cnt par xs = (xs.count true + par.toNat) / 2
  | [], par => by cases par <;> simp [cnt]
  | x :: xs, par => by
    rw [cnt, cnt_eq xs]
    cases x <;> cases par <;> simp [List.count_cons] <;> omega

theorem ph_ct (s1 s2 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ (xs : List Bool) (par : Bool) (T : List Bool) (e : ℕ),
    RL (.run (.ct par) ![xs, s1, s2, T, s4, s5, rep e, s7, s8, s9, s10, s11])
      (.run .bk ![[], s1, s2, xs.reverse ++ T, s4, s5, rep (e + cnt par xs), s7, s8, s9, s10, s11])
      (xs.length + 1)
  | [], par, T, e => by simp [cnt]; cs
  | x :: xs, par, T, e => by
    have h := ph_ct s1 s2 s4 s5 s7 s8 s9 s10 s11 xs (if x then !par else par) (x :: T)
      (e + (if x && par then 1 else 0))
    have hs : RL (.run (.ct par) ![x :: xs, s1, s2, T, s4, s5, rep e, s7, s8, s9, s10, s11])
        (.run (.ct (if x then !par else par)) ![xs, s1, s2, x :: T, s4, s5,
          rep (e + (if x && par then 1 else 0)), s7, s8, s9, s10, s11]) 1 := by
      apply RL.single
      cases x <;> cases par <;> simp [step, popS, spec, Pk2] <;> (funext k; fin_cases k <;> simp [Pk2]) <;>
        simp [List.replicate_succ]
    refine RL.mono ((hs.trans h).cast ?_) (by simp; omega)
    · simp [cnt, Nat.add_assoc]

theorem ph_bk (s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 : List Bool) : ∀ (T s0 : List Bool),
    RL (.run .bk ![s0, s1, s2, T, s4, s5, s6, s7, s8, s9, s10, s11])
      (.run .pm1 ![T.reverse ++ s0, s1, s2, [], s4, s5, s6, s7, s8, s9, s10, s11]) (T.length + 1)
  | [], s0 => by cs
  | x :: T, s0 => by
    refine RL.mono ((RL.trans (b := .run .bk ![x :: s0, s1, s2, T, s4, s5, s6, s7, s8, s9, s10, s11]) (by cs)
      (ph_bk s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 T (x :: s0))).cast (by simp)) (by simp; omega)

/-! ## Phase 5: `M = max a e`, `P = a - e` -/

theorem ph_pmA (s0 s1 s3 s4 s5 s9 s10 s11 : List Bool) : ∀ (a m p : ℕ),
    RL (.run .pmA ![s0, s1, rep a, s3, s4, s5, [], rep m, rep p, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, s4, s5, [], rep (m + a), rep (p + a), s9, s10, s11]) (a + 1)
  | 0, m, p => by cs
  | a + 1, m, p => by
    refine RL.mono ((RL.trans (b := .run .pmA ![s0, s1, rep a, s3, s4, s5, [], rep (m + 1), rep (p + 1), s9, s10,
      s11]) (by cs) (ph_pmA s0 s1 s3 s4 s5 s9 s10 s11 a (m + 1) (p + 1))).cast (by congr 2 <;> ring_nf))
      (by omega)

theorem ph_pmE (s0 s1 s3 s4 s5 s8 s9 s10 s11 : List Bool) : ∀ (e m : ℕ),
    RL (.run .pmE ![s0, s1, [], s3, s4, s5, rep e, rep m, s8, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, s4, s5, [], rep (m + e), s8, s9, s10, s11]) (e + 1)
  | 0, m => by cs
  | e + 1, m => by
    refine RL.mono ((RL.trans (b := .run .pmE ![s0, s1, [], s3, s4, s5, rep e, rep (m + 1), s8, s9, s10,
      s11]) (by cs) (ph_pmE s0 s1 s3 s4 s5 s8 s9 s10 s11 e (m + 1))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_pm (s0 s1 s3 s4 s5 s9 s10 s11 : List Bool) : ∀ (a e m p : ℕ),
    RL (.run .pm1 ![s0, s1, rep a, s3, s4, s5, rep e, rep m, rep p, s9, s10, s11])
      (.run .h1 ![s0, s1, [], s3, s4, s5, [], rep (m + max a e), rep (p + (a - e)), s9, s10, s11])
      (2 * (a + e) + 3)
  | 0, e, m, p => by
    refine RL.mono ((RL.trans (b := .run .pmE ![s0, s1, [], s3, s4, s5, rep e, rep m, rep p, s9, s10, s11])
      (by cs) (ph_pmE s0 s1 s3 s4 s5 _ s9 s10 s11 e m)).cast (by simp)) (by omega)
  | a + 1, 0, m, p => by
    refine RL.mono ((RL.trans (b := .run .pm2 ![s0, s1, rep a, s3, s4, s5, [], rep m, rep p, s9, s10, s11])
      (by cs) (RL.trans (b := .run .pmA ![s0, s1, rep a, s3, s4, s5, [], rep (m + 1), rep (p + 1), s9, s10, s11])
        (by cs) (ph_pmA s0 s1 s3 s4 s5 s9 s10 s11 a (m + 1) (p + 1)))).cast
        (by simp only [Nat.sub_zero, max_eq_left (Nat.zero_le _)]; congr 2 <;> ring_nf))
      (by omega)
  | a + 1, e + 1, m, p => by
    refine RL.mono ((RL.trans (b := .run .pm2 ![s0, s1, rep a, s3, s4, s5, rep (e + 1), rep m, rep p, s9, s10,
      s11]) (by cs) (RL.trans (b := .run .pm1 ![s0, s1, rep a, s3, s4, s5, rep e, rep (m + 1), rep p, s9, s10,
        s11]) (by cs) (ph_pm s0 s1 s3 s4 s5 s9 s10 s11 a e (m + 1) p))).cast
        (by congr 2 <;> simp <;> omega)) (by omega)

end MCB
