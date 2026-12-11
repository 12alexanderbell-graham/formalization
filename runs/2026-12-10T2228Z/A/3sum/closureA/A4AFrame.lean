import Closure.A4ACore

/-!
# A4, reader A: setup, body and exits together (writer A2, run 2026-12-10T2228Z)

`zero`: for n = 0 (and `1 ≤ e`, so no input cells) the bootstrap computes A = 0, stores cell 1 = 0 at cell 0,
and `jlt 1 0` falls through to `jmp E1`, a halt; cell 0 stays 0. `solve`: a halting run of Anthropic's program `P`
(`hex`) becomes a halting run of `prog sh c' P` on reader A's word RAM (word size `2W`), from `initMem`:
* `boot_run`: cell 0 := A = 2^j n² (`dbl_rep`), cell 1 saved at A, the n = 0 test, cells 2 … 15 saved at
  A+1 … A+14 (`save_rep`), cells 1, 2, 13, 14 := 1, 0, A, 0;
* `recov_run`: n recovered into cell 2 (`recov_loop`, m ↦ m + 1 while m² 2^j < A);
* `wsize_run`: ⌈log₂ (n+2)⌉ by doubling (`clog_loop`), cells 3, 4, 5 := 2^W, 2^W − 1, 2^(W−1);
* `reloc_run`: n into reader cell 2^W, the input masked mod 2^W into cells 2^W + 1 … (`copy_loop`; input i from
  A + i when i < 15, else from cell 1 + i);
* `fix_run` (APSP): absent-edge weights set to 0 (`fix_loop`); then `Regs` and `Inv` hold at the body's start
  (`inv_of`, `fix_region`);
* `core` (A4ACore) runs the body to an exit;
* `exit_dec` / `exit_out`: cell 0 := verdict, or the output loop (`out_loop`, `blk_run`: one output word,
  sign-extended (`sxv`, `sx_enc`), written to its cell `d`, or staged at BASE + d when d < 16 (`dst`)), then
  `unstage_run` and a halt.

Method: one lemma per instruction kind (`s_const`, `s_add`, …) for one step of `Reach` (the new memory given as an
argument); instruction fetches from `fB`, `fRc`, `fW`, `fR`, `fF`, `prog_exits` and `gr` / `gl`. Uses from
A4ACore only `reach_trans`, `reach_run` and `core`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace A4A

namespace Fr

open Reader3SA

theorem gr {α : Type} {l₁ l₂ : List α} {i j : ℕ} (h : i = l₁.length + j) : (l₁ ++ l₂)[i]? = l₂[j]? := by
  subst h; rw [List.getElem?_append_right (by omega)]; simp

theorem gl {α : Type} {l₁ l₂ : List α} {i : ℕ} (h : i < l₁.length) : (l₁ ++ l₂)[i]? = l₁[i]? :=
  List.getElem?_append_left h

theorem reach_cast {w : ℕ} {Q : List Instr} {c d : State} {t t' : ℕ} (h : Reach w Q c t d) (e : t = t') :
    Reach w Q c t' d := e ▸ h

section Steps
variable {w : ℕ} {Q : List Instr} {c d : State} {k : ℕ} {m' : ℕ → ℕ}

theorem s_const {r v : ℕ} (hf : Q[c.pc]? = some (.const r v)) (hm : Function.update c.mem r (wrap w v) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_add {r a b : ℕ} (hf : Q[c.pc]? = some (.add r a b))
    (hm : Function.update c.mem r (wrap w (c.mem a + c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_sub {r a b : ℕ} (hf : Q[c.pc]? = some (.sub r a b))
    (hm : Function.update c.mem r (wrap w (c.mem a + 2 ^ w - c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_mul {r a b : ℕ} (hf : Q[c.pc]? = some (.mul r a b))
    (hm : Function.update c.mem r (wrap w (c.mem a * c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_band {r a b : ℕ} (hf : Q[c.pc]? = some (.band r a b))
    (hm : Function.update c.mem r (wrap w (c.mem a &&& c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_shl {r a b : ℕ} (hf : Q[c.pc]? = some (.shl r a b))
    (hm : Function.update c.mem r (wrap w (c.mem a * 2 ^ c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_shr {r a b : ℕ} (hf : Q[c.pc]? = some (.shr r a b))
    (hm : Function.update c.mem r (wrap w (c.mem a / 2 ^ c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_load {r a : ℕ} (hf : Q[c.pc]? = some (.load r a))
    (hm : Function.update c.mem r (wrap w (c.mem (c.mem a))) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec, State.put]) h

theorem s_store {a b : ℕ} (hf : Q[c.pc]? = some (.store a b))
    (hm : Function.update c.mem (c.mem a) (wrap w (c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by
  subst hm; exact Reach.step _ _ _ _ (by simp [step, hf, exec]) h

theorem s_jlt_t {a b t : ℕ} (hf : Q[c.pc]? = some (.jlt a b t)) (hc : c.mem a < c.mem b)
    (h : Reach w Q ⟨t, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, exec, hc]) h

theorem s_jlt_f {a b t : ℕ} (hf : Q[c.pc]? = some (.jlt a b t)) (hc : ¬ c.mem a < c.mem b)
    (h : Reach w Q ⟨c.pc + 1, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, exec, hc]) h

theorem s_jmp {t : ℕ} (hf : Q[c.pc]? = some (.jmp t))
    (h : Reach w Q ⟨t, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, exec]) h

theorem step_halt (hf : Q[c.pc]? = some .halt) : step w Q c = none := by simp [step, hf, exec]

end Steps

theorem wa {w x : ℕ} (h : x < 2 ^ w) : wrap w x = x := Nat.mod_eq_of_lt h

theorem wsub {w x y : ℕ} (h1 : y ≤ x) (h2 : x < 2 ^ w) : wrap w (x + 2 ^ w - y) = x - y := by
  unfold wrap
  rw [show x + 2 ^ w - y = (x - y) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem wband {w W x : ℕ} (hW : W ≤ w) : wrap w (x &&& (2 ^ W - 1)) = x % 2 ^ W := by
  unfold wrap
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hW))

theorem wwrap {w W x : ℕ} (hW : W ≤ w) : wrap w x % 2 ^ W = x % 2 ^ W :=
  Nat.mod_mod_of_dvd x (pow_dvd_pow 2 hW)

theorem upd_self {f : ℕ → ℕ} {a b : ℕ} (h : f a = b) : Function.update f a b = f := by
  rw [← h, Function.update_eq_self]

/-! ## Repetitions -/

theorem dbl_rep {w : ℕ} {Q : List Instr} (r : ℕ) : ∀ (J p x : ℕ) (c : State), c.pc = p → c.mem r = x →
    (∀ i < J, Q[p + i]? = some (.add r r r)) → x * 2 ^ J < 2 ^ w →
    ∃ d, Reach w Q c J d ∧ d.pc = p + J ∧ d.mem = Function.update c.mem r (x * 2 ^ J) := by
  intro J
  induction J with
  | zero =>
    intro p x c hc h0 _ _
    refine ⟨c, Reach.refl c, by simp [hc], ?_⟩
    rw [pow_zero, Nat.mul_one, ← h0, Function.update_eq_self]
  | succ J ih =>
    intro p x c hc h0 hf hb
    obtain ⟨pc, m⟩ := c
    simp only at hc h0; subst hc
    have f0 : Q[pc]? = some (.add r r r) := by simpa using hf 0 (by omega)
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    have e1 : (x + x) * 2 ^ J = x * 2 ^ (J + 1) := by ring
    have hx2 : x + x < 2 ^ w := by
      have : x + x ≤ (x + x) * 2 ^ J := Nat.le_mul_of_pos_right _ h1
      omega
    obtain ⟨d, hd, hp, hm⟩ := ih (pc + 1) (x + x) ⟨pc + 1, Function.update m r (x + x)⟩
      rfl (by simp)
      (fun i hi => by have := hf (i + 1) (by omega); rwa [show pc + (i + 1) = pc + 1 + i by omega] at this)
      (by rw [e1]; exact hb)
    refine ⟨d, s_add f0 (by simp only; rw [h0, wa hx2]) hd, by rw [hp]; omega, ?_⟩
    rw [hm]; simp only [Function.update_idem, e1]

theorem mul_rep {w : ℕ} {Q : List Instr} {r s : ℕ} (hrs : r ≠ s) (x : ℕ) :
    ∀ (J p y : ℕ) (c : State), c.pc = p → c.mem s = x → c.mem r = y % 2 ^ w →
      (∀ i < J, Q[p + i]? = some (.mul r r s)) →
      ∃ d, Reach w Q c J d ∧ d.pc = p + J ∧ d.mem = Function.update c.mem r (y * x ^ J % 2 ^ w) := by
  intro J
  induction J with
  | zero =>
    intro p y c hc hs hr _
    refine ⟨c, Reach.refl c, by simp [hc], ?_⟩
    rw [pow_zero, Nat.mul_one, ← hr, Function.update_eq_self]
  | succ J ih =>
    intro p y c hc hs hr hf
    obtain ⟨pc, m⟩ := c
    simp only at hc hs hr; subst hc
    have f0 : Q[pc]? = some (.mul r r s) := by simpa using hf 0 (by omega)
    obtain ⟨d, hd, hp, hm⟩ := ih (pc + 1) (y * x) ⟨pc + 1, Function.update m r (wrap w (m r * m s))⟩
      rfl (by simp [Function.update_of_ne hrs.symm, hs])
      (by show Function.update m r _ r = _; rw [Function.update_self]; unfold wrap; rw [hr, hs, Nat.mod_mul_mod])
      (fun i hi => by have := hf (i + 1) (by omega); rwa [show pc + (i + 1) = pc + 1 + i by omega] at this)
    refine ⟨d, s_mul f0 rfl hd, by rw [hp]; omega, ?_⟩
    rw [hm]; simp only [Function.update_idem]; congr 2; rw [pow_succ]; ring

theorem add_rep {w : ℕ} {Q : List Instr} {rr s : ℕ} (hrs : rr ≠ s) (x : ℕ) :
    ∀ (J p y : ℕ) (c : State), c.pc = p → c.mem s = x → c.mem rr = y →
      (∀ i < J, Q[p + i]? = some (.add rr rr s)) → y + J * x < 2 ^ w →
      ∃ d, Reach w Q c J d ∧ d.pc = p + J ∧ d.mem = Function.update c.mem rr (y + J * x) := by
  intro J
  induction J with
  | zero =>
    intro p y c hc hs hr _ _
    refine ⟨c, Reach.refl c, by simp [hc], ?_⟩
    rw [Nat.zero_mul, Nat.add_zero, ← hr, Function.update_eq_self]
  | succ J ih =>
    intro p y c hc hs hr hf hb
    obtain ⟨pc, m⟩ := c
    simp only at hc hs hr; subst pc
    have f0 : Q[p]? = some (.add rr rr s) := by simpa using hf 0 (by omega)
    have hx1 : x ≤ (J + 1) * x := Nat.le_mul_of_pos_left x (by omega)
    have e1 : y + x + J * x = y + (J + 1) * x := by ring
    obtain ⟨d, hd, hp, hm⟩ := ih (p + 1) (y + x) ⟨p + 1, Function.update m rr (y + x)⟩ rfl
      (by simp [Function.update_of_ne hrs.symm, hs]) (by simp)
      (fun i hi => by have := hf (i + 1) (by omega); rwa [show p + (i + 1) = p + 1 + i by omega] at this)
      (by omega)
    refine ⟨d, s_add f0 (by simp only; rw [hr, hs, wa (by omega)]) hd, by rw [hp]; omega, ?_⟩
    rw [hm, Function.update_idem, e1]

/-! ## Layout -/

theorem boot_len (sh : Shape) (E1 : ℕ) : (boot sh E1).length = sh.j + 38 := by
  simp [boot] <;> omega

theorem recov_len (sh : Shape) (q : ℕ) : (recov sh q).length = sh.j + 5 := by
  simp [recov] <;> omega

theorem wsize_len (c' q : ℕ) : (wsize c' q).length = 14 := rfl

theorem reloc_len (sh : Shape) (q : ℕ) : (reloc sh q).length = sh.e + 18 := by
  simp [reloc] <;> omega

theorem fixA_len (q : ℕ) : (fixA q).length = 12 := rfl

theorem setup_eq (sh : Shape) (c' E1 : ℕ) : setup sh c' E1 = boot sh E1 ++ recov sh (sh.j + 38) ++
    wsize c' (2 * sh.j + 43) ++ reloc sh (2 * sh.j + 57) ++
    (if sh.fix then fixA (2 * sh.j + sh.e + 75) else []) := by
  simp only [setup, boot_len, recov_len, wsize_len, reloc_len]
  rw [show sh.j + 38 + (sh.j + 5) = 2 * sh.j + 43 by omega, show 2 * sh.j + 43 + 14 = 2 * sh.j + 57 by omega,
    show 2 * sh.j + 57 + (sh.e + 18) = 2 * sh.j + sh.e + 75 by omega]

theorem setup_len (sh : Shape) (c' E1 : ℕ) :
    (setup sh c' E1).length = 2 * sh.j + sh.e + 75 + (if sh.fix then 12 else 0) := by
  rw [setup_eq]; split_ifs <;> simp [boot_len, recov_len, wsize_len, reloc_len, fixA_len] <;> omega

theorem S_eq (sh : Shape) (c' : ℕ) : S sh c' = 2 * sh.j + sh.e + 75 + (if sh.fix then 12 else 0) := by
  unfold S; rw [setup_len]

theorem cblock_len (S np p : ℕ) (ins : EndStatement.Instr) : (cblock S np p ins).length = 17 := by
  cases ins <;> simp [cblock, pad, arith, addrA]

theorem body_len (S : ℕ) (P : List EndStatement.Instr) : (body S P).length = 17 * P.length := by
  simp [body, List.length_flatten, cblock_len, List.sum_ofFn]; ring

theorem prog_setup (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ}
    (hk : k < 2 * sh.j + sh.e + 75 + (if sh.fix then 12 else 0)) :
    (prog sh c' P)[k]? = (setup sh c' (S sh c' + 17 * P.length + 1))[k]? := by
  unfold prog; rw [List.append_assoc, gl (by rw [setup_len]; exact hk)]

theorem prog_exits (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (k : ℕ) :
    (prog sh c' P)[S sh c' + 17 * P.length + k]? = (exits sh (S sh c' + 17 * P.length))[k]? := by
  unfold prog
  rw [gr (j := k) (by simp only [List.length_append, body_len, setup_len, S_eq] <;> omega)]

theorem fB (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < sh.j + 38) :
    (prog sh c' P)[k]? = (boot sh (S sh c' + 17 * P.length + 1))[k]? := by
  rw [prog_setup sh c' P (by omega), setup_eq]
  simp only [List.append_assoc]
  rw [gl (by rw [boot_len]; exact hk)]

theorem fRc (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < sh.j + 5) :
    (prog sh c' P)[sh.j + 38 + k]? = (recov sh (sh.j + 38))[k]? := by
  rw [prog_setup sh c' P (by omega), setup_eq]
  simp only [List.append_assoc]
  rw [gr (j := k) (by rw [boot_len]), gl (by rw [recov_len]; exact hk)]

theorem fW (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < 14) :
    (prog sh c' P)[2 * sh.j + 43 + k]? = (wsize c' (2 * sh.j + 43))[k]? := by
  rw [prog_setup sh c' P (by omega), setup_eq]
  simp only [List.append_assoc]
  rw [gr (j := sh.j + 5 + k) (by rw [boot_len]; omega), gr (j := k) (by rw [recov_len]),
    gl (by rw [wsize_len]; exact hk)]

theorem fR (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < sh.e + 18) :
    (prog sh c' P)[2 * sh.j + 57 + k]? = (reloc sh (2 * sh.j + 57))[k]? := by
  rw [prog_setup sh c' P (by omega), setup_eq]
  simp only [List.append_assoc]
  rw [gr (j := sh.j + 19 + k) (by rw [boot_len]; omega), gr (j := 14 + k) (by rw [recov_len]; omega),
    gr (j := k) (by rw [wsize_len]), gl (by rw [reloc_len]; exact hk)]

theorem fF (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (hfix : sh.fix = true) {k : ℕ} (hk : k < 12) :
    (prog sh c' P)[2 * sh.j + sh.e + 75 + k]? = (fixA (2 * sh.j + sh.e + 75))[k]? := by
  rw [prog_setup sh c' P (by rw [if_pos hfix]; omega), setup_eq, if_pos hfix]
  simp only [List.append_assoc]
  rw [gr (j := sh.j + sh.e + 37 + k) (by rw [boot_len]; omega), gr (j := sh.e + 32 + k) (by rw [recov_len]; omega),
    gr (j := sh.e + 18 + k) (by rw [wsize_len]; omega), gr (j := k) (by rw [reloc_len])]

/-! boot -/

def FMb : List Instr := (List.range 14).flatMap fun s => [Instr.add 0 0 1, .store 0 (s + 2)]

theorem boot_eq (sh : Shape) (E1 : ℕ) : boot sh E1 = [Instr.mul 0 0 0] ++ (List.replicate sh.j (Instr.add 0 0 0) ++
    ([Instr.store 0 1, .const 1 0, .jlt 1 0 (sh.j + 5), .jmp E1, .const 1 1] ++
    (FMb ++ [Instr.const 15 14, .sub 13 0 15, .const 14 0, .const 2 0]))) := by
  simp [boot, FMb] <;> omega

theorem b_mul (sh : Shape) (E1 : ℕ) : (boot sh E1)[0]? = some (.mul 0 0 0) := by rw [boot_eq]; rfl

theorem b_dbl (sh : Shape) (E1 : ℕ) {i : ℕ} (hi : i < sh.j) : (boot sh E1)[1 + i]? = some (.add 0 0 0) := by
  rw [boot_eq, gr (j := i) (by simp <;> omega), gl (by simp; exact hi)]; simp [hi]

theorem b_five (sh : Shape) (E1 : ℕ) {k : ℕ} (hk : k < 5) : (boot sh E1)[1 + sh.j + k]? =
    ([Instr.store 0 1, .const 1 0, .jlt 1 0 (sh.j + 5), .jmp E1, .const 1 1] : List Instr)[k]? := by
  rw [boot_eq, gr (j := sh.j + k) (by simp <;> omega), gr (j := k) (by simp), gl (by simp; omega)]

theorem fm_pair {s : ℕ} (hs : s < 14) : FMb[2 * s]? = some (.add 0 0 1) ∧ FMb[2 * s + 1]? = some (.store 0 (s + 2)) := by
  interval_cases s <;> exact ⟨rfl, rfl⟩

theorem fmb_len : FMb.length = 28 := by simp [FMb]

theorem b_pair (sh : Shape) (E1 : ℕ) {s : ℕ} (hs : s < 14) :
    (boot sh E1)[sh.j + 6 + 2 * s]? = some (.add 0 0 1) ∧ (boot sh E1)[sh.j + 6 + 2 * s + 1]? = some (.store 0 (s + 2)) := by
  constructor
  · rw [boot_eq, gr (j := sh.j + 5 + 2 * s) (by simp <;> omega), gr (j := 5 + 2 * s) (by simp <;> omega),
      gr (j := 2 * s) (by simp <;> omega), gl (by rw [fmb_len]; omega)]
    exact (fm_pair hs).1
  · rw [boot_eq, gr (j := sh.j + 5 + 2 * s + 1) (by simp <;> omega), gr (j := 5 + 2 * s + 1) (by simp <;> omega),
      gr (j := 2 * s + 1) (by simp <;> omega), gl (by rw [fmb_len]; omega)]
    exact (fm_pair hs).2

theorem b_end (sh : Shape) (E1 : ℕ) {k : ℕ} (_hk : k < 4) : (boot sh E1)[sh.j + 34 + k]? =
    ([Instr.const 15 14, .sub 13 0 15, .const 14 0, .const 2 0] : List Instr)[k]? := by
  rw [boot_eq, gr (j := sh.j + 33 + k) (by simp <;> omega), gr (j := 33 + k) (by simp <;> omega),
    gr (j := 28 + k) (by simp <;> omega), gr (j := k) (by rw [fmb_len])]

/-! recov -/

theorem recov_eq (sh : Shape) (q : ℕ) : recov sh q = [Instr.mul 12 2 2] ++ (List.replicate sh.j (Instr.add 12 12 12) ++
    [Instr.jlt 12 13 (q + sh.j + 3), .jmp (q + sh.j + 5), .add 2 2 1, .jmp q]) := by
  simp only [recov, List.append_assoc]

theorem rc_mul (sh : Shape) (q : ℕ) : (recov sh q)[0]? = some (.mul 12 2 2) := by rw [recov_eq]; rfl

theorem rc_dbl (sh : Shape) (q : ℕ) {i : ℕ} (hi : i < sh.j) : (recov sh q)[1 + i]? = some (.add 12 12 12) := by
  rw [recov_eq, gr (j := i) (by simp <;> omega), gl (by simp; exact hi)]; simp [hi]

theorem rc_tail (sh : Shape) (q : ℕ) {k : ℕ} : (recov sh q)[1 + sh.j + k]? =
    ([Instr.jlt 12 13 (q + sh.j + 3), .jmp (q + sh.j + 5), .add 2 2 1, .jmp q] : List Instr)[k]? := by
  rw [recov_eq, gr (j := sh.j + k) (by simp <;> omega), gr (j := k) (by simp)]

/-! reloc -/

def copyA (r : ℕ) : List Instr :=
  [.jlt 10 11 (r + 2), .jmp (r + 14), .const 15 15, .jlt 10 15 (r + 6), .add 7 10 1, .jmp (r + 7),
   .add 7 13 10, .load 8 7, .band 8 8 4, .add 9 3 10, .add 9 9 1, .store 9 8, .add 10 10 1, .jmp r]

theorem reloc_eq (sh : Shape) (q : ℕ) : reloc sh q = [Instr.add 6 3 14, .store 6 2, .const 11 sh.α] ++
    (List.replicate sh.e (Instr.mul 11 11 2) ++ ([Instr.const 10 0] ++ copyA (q + 4 + sh.e))) := by
  simp [reloc, copyA] <;> omega

theorem r_pre (sh : Shape) (q : ℕ) : (reloc sh q)[0]? = some (.add 6 3 14) ∧ (reloc sh q)[1]? = some (.store 6 2) ∧
    (reloc sh q)[2]? = some (.const 11 sh.α) := by
  rw [reloc_eq]; exact ⟨rfl, rfl, rfl⟩

theorem r_mul (sh : Shape) (q : ℕ) {i : ℕ} (hi : i < sh.e) : (reloc sh q)[3 + i]? = some (.mul 11 11 2) := by
  rw [reloc_eq, gr (j := i) (by simp <;> omega), gl (by simp; exact hi)]; simp [hi]

theorem r_c10 (sh : Shape) (q : ℕ) : (reloc sh q)[3 + sh.e]? = some (.const 10 0) := by
  rw [reloc_eq, gr (j := sh.e) (by simp <;> omega), gr (j := 0) (by simp <;> omega)]; rfl

theorem r_copy (sh : Shape) (q : ℕ) {k : ℕ} : (reloc sh q)[4 + sh.e + k]? = (copyA (q + 4 + sh.e))[k]? := by
  rw [reloc_eq, gr (j := 1 + sh.e + k) (by simp; omega), gr (j := 1 + k) (by simp; omega),
    gr (j := k) (by simp <;> omega)]

/-! exits -/

def preA (sh : Shape) : List Instr :=
  [Instr.halt, .halt, .halt, .const 6 sh.α] ++ List.replicate sh.e (Instr.mul 6 6 2) ++
    [Instr.add 6 6 3, .add 6 6 1, .mul 12 2 2, .const 15 16, .add 13 13 15, .const 10 0]

def loopA (g q : ℕ) : List Instr :=
  [Instr.jlt 10 12 (q + 2), .jmp (q + 2 + ((List.range g).map outLen).sum + 2)] ++
    ((List.range g).flatMap fun r => outOne g r (q + 2 + ((List.range r).map outLen).sum)) ++
    [Instr.add 10 10 1, .jmp q]

theorem exits_none (sh : Shape) (E : ℕ) (h : sh.out = none) :
    exits sh E = [.const 0 0, .halt, .halt, .const 0 1, .halt] := by
  simp [exits, h]

theorem exits_some (sh : Shape) (E g : ℕ) (h : sh.out = some g) :
    exits sh E = preA sh ++ (loopA g (E + (preA sh).length) ++ unstage) := by
  simp only [exits, h, preA, loopA, List.append_assoc]

theorem preA_len (sh : Shape) : (preA sh).length = sh.e + 10 := by simp [preA] <;> omega

theorem loopA_1 (q : ℕ) : loopA 1 q = [Instr.jlt 10 12 (q + 2), .jmp (q + 20)] ++ (outOne 1 0 (q + 2) ++
    [Instr.add 10 10 1, .jmp q]) := by
  simp [loopA, outLen]

theorem loopA_2 (q : ℕ) : loopA 2 q = [Instr.jlt 10 12 (q + 2), .jmp (q + 38)] ++ (outOne 2 0 (q + 2) ++
    (outOne 2 1 (q + 18) ++ [Instr.add 10 10 1, .jmp q])) := by
  simp [loopA, outLen, List.range_succ]

theorem outOne_eq (g r q : ℕ) : outOne g r q = [Instr.const 9 g, .mul 9 9 10, .add 9 9 6] ++
    (List.replicate r (Instr.add 9 9 1) ++ ([Instr.load 8 9] ++ (sext (q + 4 + r) ++ ([Instr.add 9 10 1] ++
    (List.replicate r (Instr.add 9 9 12) ++ [Instr.const 15 16, .jlt 9 15 (q + 14 + 2 * r), .store 9 8,
      .jmp (q + 16 + 2 * r), .add 9 9 13, .store 9 8]))))) := by
  simp [outOne, sext] <;> omega

theorem outOne_len (g r q : ℕ) : (outOne g r q).length = 16 + 2 * r := by simp [outOne, sext] <;> omega

theorem loopA_len1 (q : ℕ) : (loopA 1 q).length = 20 := by rw [loopA_1]; simp [outOne_len]
theorem loopA_len2 (q : ℕ) : (loopA 2 q).length = 38 := by rw [loopA_2]; simp [outOne_len]

theorem unstage_len : unstage.length = 47 := by simp [unstage]


/-! ## Bootstrap -/

theorem save_rep {w : ℕ} {Q : List Instr} (p A : ℕ) (m0 : ℕ → ℕ) (hA : 16 ≤ A) (hAw : A + 14 < 2 ^ w)
    (hf : ∀ s < 14, Q[p + 2 * s]? = some (.add 0 0 1) ∧ Q[p + 2 * s + 1]? = some (.store 0 (s + 2))) :
    ∀ k s (c : State), s + k = 14 → c.pc = p + 2 * s →
      (∀ u, c.mem u = if u = 0 then A + s else if u = 1 then 1 else
        if A ≤ u ∧ u ≤ A + s then wrap w (m0 (u - A + 1)) else m0 u) →
      ∃ d, Reach w Q c (2 * k) d ∧ d.pc = p + 28 ∧
      (∀ u, d.mem u = if u = 0 then A + 14 else if u = 1 then 1 else
        if A ≤ u ∧ u ≤ A + 14 then wrap w (m0 (u - A + 1)) else m0 u) := by
  intro k
  induction k with
  | zero =>
    intro s c hs hc hm
    obtain rfl : s = 14 := by omega
    exact ⟨c, Reach.refl c, by rw [hc], hm⟩
  | succ k ih =>
    intro s c hs hc hm
    obtain ⟨pc, m⟩ := c
    simp only at hc hm; subst hc
    obtain ⟨f0, f1⟩ := hf s (by omega)
    have e0 : wrap w (m 0 + m 1) = A + s + 1 := by
      rw [hm 0, hm 1, if_pos rfl, if_neg (by decide), if_pos rfl]; exact wa (by omega)
    have e3 : m (s + 2) = m0 (s + 2) := by
      rw [hm, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨d, hd, hp, hdm⟩ := ih (s + 1)
      ⟨p + 2 * s + 1 + 1, Function.update (Function.update m 0 (A + s + 1)) (A + s + 1) (wrap w (m0 (s + 2)))⟩
      (by omega) (by simp only; omega) (by
        intro u
        simp only [Function.update_apply]
        by_cases h1 : u = A + s + 1
        · subst h1; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          congr 2; omega
        · rw [if_neg h1, hm u]
          by_cases h0 : u = 0
          · rw [if_pos h0, if_pos h0]; omega
          · rw [if_neg h0, if_neg h0, if_neg h0]
            by_cases h2 : u = 1
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2]
              by_cases h3 : A ≤ u ∧ u ≤ A + s
              · rw [if_pos h3, if_pos (by omega)]
              · rw [if_neg h3, if_neg (by omega)])
    refine ⟨d, ?_, hp, hdm⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    exact s_add f0 (by rw [e0]) (s_store f1 (by
      simp only
      rw [Function.update_self, Function.update_of_ne (show s + 2 ≠ 0 by omega), e3]) hd)

theorem boot_run (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w n : ℕ) (m0 : ℕ → ℕ)
    (h0 : m0 0 = n) (hA : 32 ≤ 2 ^ sh.j * (n * n)) (hAw : 2 ^ sh.j * (n * n) + 15 < 2 ^ w) :
    ∃ d, Reach w (prog sh c' P) ⟨0, m0⟩ (sh.j + 37) d ∧ d.pc = sh.j + 38 ∧ d.mem 1 = 1 ∧ d.mem 2 = 0 ∧
      d.mem 13 = 2 ^ sh.j * (n * n) ∧ d.mem 14 = 0 ∧
      (∀ i < 15, d.mem (2 ^ sh.j * (n * n) + i) = wrap w (m0 (i + 1))) ∧
      (∀ u, 16 ≤ u → u < 2 ^ sh.j * (n * n) → d.mem u = m0 u) ∧
      (∀ u, 2 ^ sh.j * (n * n) + 15 ≤ u → d.mem u = m0 u) := by
  have hAc : n * n * 2 ^ sh.j = 2 ^ sh.j * (n * n) := mul_comm _ _
  have hnn : n * n ≤ 2 ^ sh.j * (n * n) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  set A := 2 ^ sh.j * (n * n) with hAdef
  set Q := prog sh c' P with hQ
  have f0 : Q[0]? = some (.mul 0 0 0) := by rw [hQ, fB sh c' P (by omega), b_mul]
  have f5 : ∀ k < 5, Q[1 + sh.j + k]? =
      ([Instr.store 0 1, .const 1 0, .jlt 1 0 (sh.j + 5), .jmp (S sh c' + 17 * P.length + 1), .const 1 1] :
        List Instr)[k]? := fun k hk => by rw [hQ, fB sh c' P (by omega), b_five _ _ hk]
  have fst : Q[1 + sh.j]? = some (.store 0 1) := by simpa using f5 0 (by omega)
  have fc10 : Q[1 + sh.j + 1]? = some (.const 1 0) := f5 1 (by omega)
  have fjl : Q[1 + sh.j + 1 + 1]? = some (.jlt 1 0 (sh.j + 5)) := f5 2 (by omega)
  have fc11 : Q[sh.j + 5]? = some (.const 1 1) := by
    rw [show sh.j + 5 = 1 + sh.j + 4 by omega]; exact f5 4 (by omega)
  have fe : ∀ k < 4, Q[sh.j + 34 + k]? =
      ([Instr.const 15 14, .sub 13 0 15, .const 14 0, .const 2 0] : List Instr)[k]? := fun k hk => by
    rw [hQ, fB sh c' P (by omega), b_end _ _ hk]
  have g1 : Q[sh.j + 34]? = some (.const 15 14) := by simpa using fe 0 (by omega)
  have g2 : Q[sh.j + 34 + 1]? = some (.sub 13 0 15) := fe 1 (by omega)
  have g3 : Q[sh.j + 34 + 1 + 1]? = some (.const 14 0) := fe 2 (by omega)
  have g4 : Q[sh.j + 34 + 1 + 1 + 1]? = some (.const 2 0) := fe 3 (by omega)
  have h1w : 1 < 2 ^ w := by omega
  -- the products
  have r1 : Reach w Q ⟨0, m0⟩ 1 ⟨1, Function.update m0 0 (n * n)⟩ :=
    s_mul f0 (by simp only; rw [h0, wa (by omega)]) (Reach.refl _)
  obtain ⟨⟨pc1, M1⟩, hr1, hp1, hm1⟩ := dbl_rep (w := w) (Q := Q) 0 sh.j 1 (n * n)
    ⟨1, Function.update m0 0 (n * n)⟩ rfl (by simp)
    (fun i hi => by rw [hQ, fB sh c' P (by omega), b_dbl _ _ hi])
    (by rw [hAc]; omega)
  simp only at hp1 hm1; subst hp1 hm1
  rw [Function.update_idem, hAc] at hr1
  set M2 := Function.update (Function.update m0 0 A) A (wrap w (m0 1)) with hM2
  set M4 := Function.update (Function.update M2 1 0) 1 1 with hM4
  have e0 : M2 0 = A := by rw [hM2, Function.update_of_ne (by omega), Function.update_self]
  have r2 : Reach w Q ⟨1 + sh.j, Function.update m0 0 A⟩ 4 ⟨sh.j + 6, M4⟩ := by
    refine s_store fst (m' := M2) (by simp only; rw [Function.update_self, Function.update_of_ne (by decide)]) ?_
    refine s_const fc10 (m' := Function.update M2 1 0) (by simp only; rw [wa (by omega)]) ?_
    refine s_jlt_t fjl (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), e0]; omega) ?_
    refine s_const fc11 (m' := M4) (by simp only; rw [wa (by omega)]) ?_
    exact Reach.refl _
  have hf : ∀ s < 14, Q[sh.j + 6 + 2 * s]? = some (.add 0 0 1) ∧
      Q[sh.j + 6 + 2 * s + 1]? = some (.store 0 (s + 2)) := fun s hs => by
    rw [hQ, fB sh c' P (by omega), fB sh c' P (by omega)]; exact b_pair _ _ hs
  obtain ⟨⟨pc2, D⟩, hr3, hp3, hD⟩ := save_rep (w := w) (Q := Q) (sh.j + 6) A m0 (by omega) (by omega) hf
    14 0 ⟨sh.j + 6, M4⟩ rfl (by simp) (by
      intro u
      simp only [hM4, hM2, Function.update_apply]
      by_cases h1 : u = 1
      · subst h1; simp
      · by_cases hu : u = A
        · subst hu; simp [show A ≠ 1 by omega, show A ≠ 0 by omega]
        · by_cases h0' : u = 0
          · subst h0'; simp [show (0 : ℕ) ≠ A by omega, show A ≠ 0 by omega]
          · simp only [h1, hu, h0', ↓reduceIte, Nat.add_zero]
            rw [if_neg (by omega)])
  simp only at hp3 hD; subst hp3
  have hD0 : D 0 = A + 14 := by rw [hD]; simp
  set F := Function.update (Function.update (Function.update (Function.update D 15 14) 13 A) 14 0) 2 0 with hF
  have r4 : Reach w Q ⟨sh.j + 6 + 28, D⟩ 4 ⟨sh.j + 38, F⟩ := by
    refine s_const g1 (m' := Function.update D 15 14) (by simp only; rw [wa (by omega)]) ?_
    refine s_sub g2 (m' := Function.update (Function.update D 15 14) 13 A) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), hD0, wsub (by omega) (by omega),
        Nat.add_sub_cancel]) ?_
    refine s_const g3 (m' := Function.update (Function.update (Function.update D 15 14) 13 A) 14 0)
      (by simp only; rw [wa (by omega)]) ?_
    refine s_const g4 (m' := F) (by simp only; rw [wa (by omega)]) ?_
    exact Reach.refl _
  refine ⟨⟨sh.j + 38, F⟩, reach_cast (reach_trans r1 (reach_trans hr1 (reach_trans r2 (reach_trans hr3 r4))))
    (by omega), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hF, Function.update_apply]; simp [hD]
  · simp [hF]
  · simp [hF]
  · simp [hF]
  · intro i hi
    simp only [hF]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hD, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2; omega
  · intro u hu1 hu2
    simp only [hF]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hD, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro u hu
    simp only [hF]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hD, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## Recovering n -/

theorem recov_loop {w : ℕ} {Q : List Instr} (q j n A : ℕ) (hA : A = 2 ^ j * (n * n)) (hAw : A < 2 ^ w)
    (f0 : Q[q]? = some (.mul 12 2 2)) (fd : ∀ i < j, Q[q + 1 + i]? = some (.add 12 12 12))
    (fj : Q[q + 1 + j]? = some (.jlt 12 13 (q + j + 3))) (fe : Q[q + 1 + j + 1]? = some (.jmp (q + j + 5)))
    (fa : Q[q + j + 3]? = some (.add 2 2 1)) (fb : Q[q + j + 3 + 1]? = some (.jmp q)) :
    ∀ k (c : State) (m : ℕ), m + k = n → c.pc = q → c.mem 2 = m → c.mem 1 = 1 → c.mem 13 = A →
      ∃ d, Reach w Q c (k * (j + 4) + (j + 3)) d ∧ d.pc = q + j + 5 ∧ d.mem 2 = n ∧
        ∀ u, u ≠ 2 → u ≠ 12 → d.mem u = c.mem u := by
  intro k
  induction k with
  | zero =>
    intro c m hm hc h2 h1 h13
    obtain ⟨pc, M⟩ := c
    simp only at hc h2 h1 h13 ⊢; subst pc
    have hmn : m = n := by omega
    have hmm : m * m ≤ A := by rw [hA, hmn]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hmm2 : m * m * 2 ^ j = A := by rw [hA, hmn]; ring
    obtain ⟨⟨pc1, M1⟩, hr1, hp1, hm1⟩ := dbl_rep (w := w) (Q := Q) 12 j (q + 1) (m * m)
      ⟨q + 1, Function.update M 12 (m * m)⟩ rfl (by simp) fd (by omega)
    simp only at hp1 hm1; subst hp1 hm1
    have r0 : Reach w Q ⟨q, M⟩ 1 ⟨q + 1, Function.update M 12 (m * m)⟩ :=
      s_mul f0 (by simp only; rw [h2, wa (by omega)]) (Reach.refl _)
    have r2 : Reach w Q ⟨q + 1 + j, Function.update (Function.update M 12 (m * m)) 12 (m * m * 2 ^ j)⟩ 2
        ⟨q + j + 5, Function.update (Function.update M 12 (m * m)) 12 (m * m * 2 ^ j)⟩ := by
      refine s_jlt_f fj (by simp only; rw [Function.update_self, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h13, hmm2]; omega) ?_
      exact s_jmp fe (Reach.refl _)
    refine ⟨_, reach_cast (reach_trans r0 (reach_trans hr1 r2)) (by ring), rfl, ?_, ?_⟩
    · simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h2, hmn]
    · intro u hu2 hu12; simp only; rw [Function.update_of_ne hu12, Function.update_of_ne hu12]
  | succ k ih =>
    intro c m hm hc h2 h1 h13
    obtain ⟨pc, M⟩ := c
    simp only at hc h2 h1 h13 ⊢; subst pc
    have hlt : m < n := by omega
    have hnA : n ≤ A := by
      rw [hA]; exact le_trans (Nat.le_mul_self n) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have hmm : m * m ≤ A := by
      rw [hA]; exact le_trans (Nat.mul_le_mul hlt.le hlt.le) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have hmm2 : m * m * 2 ^ j < A := by
      rw [hA, mul_comm (2 ^ j)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self hlt) (Nat.two_pow_pos j)
    obtain ⟨⟨pc1, M1⟩, hr1, hp1, hm1⟩ := dbl_rep (w := w) (Q := Q) 12 j (q + 1) (m * m)
      ⟨q + 1, Function.update M 12 (m * m)⟩ rfl (by simp) fd (by omega)
    simp only at hp1 hm1; subst hp1 hm1
    set M2 := Function.update (Function.update M 12 (m * m)) 12 (m * m * 2 ^ j) with hM2
    have r0 : Reach w Q ⟨q, M⟩ 1 ⟨q + 1, Function.update M 12 (m * m)⟩ :=
      s_mul f0 (by simp only; rw [h2, wa (by omega)]) (Reach.refl _)
    have e1 : M2 1 = 1 := by rw [hM2, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h1]
    have e2 : M2 2 = m := by rw [hM2, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h2]
    have r2 : Reach w Q ⟨q + 1 + j, M2⟩ 3 ⟨q, Function.update M2 2 (m + 1)⟩ := by
      refine s_jlt_t fj (by simp only; rw [hM2, Function.update_self, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h13]; exact hmm2) ?_
      refine s_add fa (by simp only; rw [e1, e2, wa (by omega)]) ?_
      exact s_jmp fb (Reach.refl _)
    obtain ⟨d, hd, hdp, hd2, hdu⟩ := ih ⟨q, Function.update M2 2 (m + 1)⟩ (m + 1) (by omega) rfl (by simp)
      (by simp only; rw [Function.update_of_ne (by decide), e1])
      (by simp only; rw [Function.update_of_ne (by decide), hM2, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h13])
    refine ⟨d, reach_cast (reach_trans r0 (reach_trans hr1 (reach_trans r2 hd))) (by ring), hdp, hd2, ?_⟩
    intro u hu2 hu12
    rw [hdu u hu2 hu12]; simp only
    rw [Function.update_of_ne hu2, hM2, Function.update_of_ne hu12, Function.update_of_ne hu12]

theorem recov_run (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w n A : ℕ) (hA : A = 2 ^ sh.j * (n * n))
    (hAw : A < 2 ^ w) (c : State) (hc : c.pc = sh.j + 38) (h2 : c.mem 2 = 0) (h1 : c.mem 1 = 1) (h13 : c.mem 13 = A) :
    ∃ d, Reach w (prog sh c' P) c (n * (sh.j + 4) + (sh.j + 3)) d ∧ d.pc = 2 * sh.j + 43 ∧ d.mem 2 = n ∧
      ∀ u, u ≠ 2 → u ≠ 12 → d.mem u = c.mem u := by
  set q := sh.j + 38 with hq
  have ft : ∀ k < 4, (prog sh c' P)[q + 1 + sh.j + k]? =
      ([Instr.jlt 12 13 (q + sh.j + 3), .jmp (q + sh.j + 5), .add 2 2 1, .jmp q] : List Instr)[k]? := fun k hk => by
    rw [show q + 1 + sh.j + k = sh.j + 38 + (1 + sh.j + k) by omega, fRc sh c' P (by omega), rc_tail]
  obtain ⟨d, hd, hp, h2', hu⟩ := recov_loop (w := w) (Q := prog sh c' P) q sh.j n A hA hAw
    (by have := fRc sh c' P (k := 0) (by omega); rw [rc_mul] at this; simpa using this)
    (fun i hi => by
      have := fRc sh c' P (k := 1 + i) (by omega); rw [rc_dbl _ _ hi] at this
      rwa [show sh.j + 38 + (1 + i) = q + 1 + i by omega] at this)
    (by simpa using ft 0 (by omega)) (ft 1 (by omega))
    (by rw [show q + sh.j + 3 = q + 1 + sh.j + 2 by omega]; exact ft 2 (by omega))
    (by rw [show q + sh.j + 3 + 1 = q + 1 + sh.j + 3 by omega]; exact ft 3 (by omega))
    n c 0 (by omega) hc h2 h1 h13
  exact ⟨d, hd, by rw [hp]; omega, h2', hu⟩

/-! ## Word size -/

theorem clog_loop {w : ℕ} {Q : List Instr} (q N b : ℕ) (hb : ∀ i, i < b ↔ 2 ^ i < N) (hbw : 2 ^ b < 2 ^ w)
    (hbw' : b < 2 ^ w)
    (f4 : Q[q + 4]? = some (.jlt 12 15 (q + 6))) (f5 : Q[q + 4 + 1]? = some (.jmp (q + 9)))
    (f6 : Q[q + 6]? = some (.add 12 12 12)) (f7 : Q[q + 6 + 1]? = some (.add 11 11 1))
    (f8 : Q[q + 6 + 1 + 1]? = some (.jmp (q + 4))) :
    ∀ k i (c : State), i + k = b → c.pc = q + 4 → c.mem 12 = 2 ^ i → c.mem 11 = i → c.mem 15 = N →
      c.mem 1 = 1 →
      ∃ d, Reach w Q c (4 * k + 2) d ∧ d.pc = q + 9 ∧ d.mem 11 = b ∧
        ∀ u, u ≠ 11 → u ≠ 12 → d.mem u = c.mem u := by
  intro k
  induction k with
  | zero =>
    intro i c hi hc h12 h11 h15 h1
    obtain ⟨pc, m⟩ := c
    simp only at hc h12 h11 h15 h1 ⊢; subst pc
    have hn : ¬ 2 ^ i < N := fun h => by have := (hb i).2 h; omega
    exact ⟨_, s_jlt_f f4 (by simp only; rw [h12, h15]; exact hn) (s_jmp f5 (Reach.refl _)), rfl,
      by simp only; omega, fun u _ _ => rfl⟩
  | succ k ih =>
    intro i c hi hc h12 h11 h15 h1
    obtain ⟨pc, m⟩ := c
    simp only at hc h12 h11 h15 h1 ⊢; subst pc
    have hlt : 2 ^ i < N := (hb i).1 (by omega)
    have hpow : 2 ^ (i + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
    obtain ⟨d, hd, hp, hd11, hdu⟩ := ih (i + 1)
      ⟨q + 4, Function.update (Function.update m 12 (2 ^ (i + 1))) 11 (i + 1)⟩ (by omega) rfl
      (by simp) (by simp) (by simp [h15]) (by simp [h1])
    refine ⟨d, ?_, hp, hd11, fun u h1' h2' => by rw [hdu u h1' h2']; simp [h1', h2']⟩
    rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 1 + 1 + 1 + 1 by ring]
    refine s_jlt_t f4 (by simp only; rw [h12, h15]; exact hlt) ?_
    refine s_add f6 (m' := Function.update m 12 (2 ^ (i + 1))) (by simp only; rw [h12, e2, wa (by omega)]) ?_
    refine s_add f7 (m' := Function.update (Function.update m 12 (2 ^ (i + 1))) 11 (i + 1)) (by
      simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h11, h1,
        wa (by omega)]) ?_
    exact s_jmp f8 hd

theorem wsize_run {w : ℕ} {Q : List Instr} (c' q n W : ℕ) (hWdef : W = c' * Nat.clog 2 (n + 2))
    (hc' : 1 ≤ c') (hWw : 2 ^ W + 2 ^ W ≤ 2 ^ w) (hW1 : 1 ≤ W) (hn2 : n + 2 < 2 ^ w)
    (hf : ∀ k < 14, Q[q + k]? = (wsize c' q)[k]?) (c : State) (hc : c.pc = q) (h1 : c.mem 1 = 1)
    (h2 : c.mem 2 = n) :
    ∃ d, Reach w Q c (11 + 4 * Nat.clog 2 (n + 2)) d ∧ d.pc = q + 14 ∧ d.mem 3 = 2 ^ W ∧
      d.mem 4 = 2 ^ W - 1 ∧ d.mem 5 = 2 ^ (W - 1) ∧
      ∀ u, u ≠ 3 → u ≠ 4 → u ≠ 5 → u ≠ 11 → u ≠ 12 → u ≠ 15 → d.mem u = c.mem u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 ⊢; subst pc
  set b := Nat.clog 2 (n + 2) with hb
  have hbW : b ≤ W := by rw [hWdef]; exact Nat.le_mul_of_pos_left _ hc'
  have hc'W : c' ≤ W := by
    rw [hWdef]; exact Nat.le_mul_of_pos_right _ (Nat.clog_pos (by norm_num) (by omega))
  have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
  have hbP : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have g0 : Q[q]? = some (.add 15 2 1) := (hf 0 (by norm_num)).trans rfl
  have g1 : Q[q + 1]? = some (.add 15 15 1) := (hf 1 (by norm_num)).trans rfl
  have g2 : Q[q + 1 + 1]? = some (.const 11 0) := (hf 2 (by norm_num)).trans rfl
  have g3 : Q[q + 1 + 1 + 1]? = some (.const 12 1) := (hf 3 (by norm_num)).trans rfl
  have g4 : Q[q + 4]? = some (.jlt 12 15 (q + 6)) := (hf 4 (by norm_num)).trans rfl
  have g5 : Q[q + 4 + 1]? = some (.jmp (q + 9)) := (hf 5 (by norm_num)).trans rfl
  have g6 : Q[q + 6]? = some (.add 12 12 12) := (hf 6 (by norm_num)).trans rfl
  have g7 : Q[q + 6 + 1]? = some (.add 11 11 1) := (hf 7 (by norm_num)).trans rfl
  have g8 : Q[q + 6 + 1 + 1]? = some (.jmp (q + 4)) := (hf 8 (by norm_num)).trans rfl
  have g9 : Q[q + 9]? = some (.const 12 c') := (hf 9 (by norm_num)).trans rfl
  have g10 : Q[q + 9 + 1]? = some (.mul 12 12 11) := (hf 10 (by norm_num)).trans rfl
  have g11 : Q[q + 9 + 1 + 1]? = some (.shl 3 1 12) := (hf 11 (by norm_num)).trans rfl
  have g12 : Q[q + 9 + 1 + 1 + 1]? = some (.sub 4 3 1) := (hf 12 (by norm_num)).trans rfl
  have g13 : Q[q + 9 + 1 + 1 + 1 + 1]? = some (.shr 5 3 1) := (hf 13 (by norm_num)).trans rfl
  set M0 := Function.update (Function.update (Function.update m 15 (n + 2)) 11 0) 12 1 with hM0
  have r0 : Reach w Q ⟨q, m⟩ 4 ⟨q + 4, M0⟩ := by
    refine s_add g0 (m' := Function.update m 15 (n + 1)) (by simp only; rw [h1, h2, wa (by omega)]) ?_
    refine s_add g1 (m' := Function.update m 15 (n + 2)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), h1, wa (by omega),
        Function.update_idem]) ?_
    refine s_const g2 (m' := Function.update (Function.update m 15 (n + 2)) 11 0) (by
      simp only; rw [wa (by omega)]) ?_
    refine s_const g3 (m' := M0) (by simp only; rw [wa (by omega)]) ?_
    exact Reach.refl _
  obtain ⟨⟨pd, D⟩, hr, hpd, hD11, hDu⟩ := clog_loop (w := w) (Q := Q) q (n + 2) b
    (fun i => Nat.lt_clog_iff_pow_lt (by norm_num)) (by omega) (by omega) g4 g5 g6 g7 g8 b 0
    ⟨q + 4, M0⟩ (by omega) rfl (by simp [hM0]) (by simp [hM0]) (by simp [hM0]) (by simp [hM0, h1])
  simp only at hpd hD11 hDu; subst hpd
  have hD1 : D 1 = 1 := by rw [hDu 1 (by decide) (by decide)]; simp [hM0, h1]
  set F := Function.update (Function.update (Function.update (Function.update D 12 W) 3 (2 ^ W)) 4 (2 ^ W - 1))
    5 (2 ^ (W - 1)) with hF
  have r2 : Reach w Q ⟨q + 9, D⟩ 5 ⟨q + 14, F⟩ := by
    refine s_const g9 (m' := Function.update D 12 c') (by simp only; rw [wa (by omega)]) ?_
    refine s_mul g10 (m' := Function.update D 12 W) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), hD11, Function.update_idem,
        ← hWdef, wa (by omega)]) ?_
    refine s_shl g11 (m' := Function.update (Function.update D 12 W) 3 (2 ^ W)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), hD1, Nat.one_mul,
        wa (by omega)]) ?_
    refine s_sub g12 (m' := Function.update (Function.update (Function.update D 12 W) 3 (2 ^ W)) 4 (2 ^ W - 1)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hD1, wsub (by omega) (by omega)]) ?_
    refine s_shr g13 (m' := F) (by
      simp only; rw [Function.update_of_ne (by decide), Function.update_self, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide), hD1,
        Nat.pow_div hW1 (by norm_num), wa (by omega)]) ?_
    exact Reach.refl _
  refine ⟨⟨q + 14, F⟩, reach_cast (reach_trans r0 (reach_trans hr r2)) (by ring), rfl, by simp [hF],
    by simp [hF], by simp [hF], ?_⟩
  intro u h3 h4 h5 h11 h12 h15
  simp only [hF, Function.update_apply, h3, h4, h5, h12, if_false]
  rw [hDu u h11 h12]; simp [hM0, Function.update_apply, h11, h12, h15]

/-! ## Relocation -/

theorem copy_tail {w W : ℕ} {Q : List Instr} (r : ℕ) (hC : ∀ k < 14, Q[r + k]? = (copyA r)[k]?) (hWw : W ≤ w)
    (M : ℕ → ℕ) (a x i : ℕ) (h7 : M 7 = a) (hx : M a = x) (h3 : M 3 = 2 ^ W) (h4 : M 4 = 2 ^ W - 1)
    (h10 : M 10 = i) (h1 : M 1 = 1) (hW : 16 ≤ 2 ^ W) (hb : 2 ^ W + i + 1 < 2 ^ w) :
    ∃ d, Reach w Q ⟨r + 7, M⟩ 7 d ∧ d.pc = r ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → d.mem u = if u = 2 ^ W + i + 1 then x % 2 ^ W else M u := by
  have f7 : Q[r + 7]? = some (.load 8 7) := (hC 7 (by norm_num)).trans rfl
  have f8 : Q[r + 7 + 1]? = some (.band 8 8 4) := (hC 8 (by norm_num)).trans rfl
  have f9 : Q[r + 7 + 1 + 1]? = some (.add 9 3 10) := (hC 9 (by norm_num)).trans rfl
  have f10 : Q[r + 7 + 1 + 1 + 1]? = some (.add 9 9 1) := (hC 10 (by norm_num)).trans rfl
  have f11 : Q[r + 7 + 1 + 1 + 1 + 1]? = some (.store 9 8) := (hC 11 (by norm_num)).trans rfl
  have f12 : Q[r + 7 + 1 + 1 + 1 + 1 + 1]? = some (.add 10 10 1) := (hC 12 (by norm_num)).trans rfl
  have f13 : Q[r + 7 + 1 + 1 + 1 + 1 + 1 + 1]? = some (.jmp r) := (hC 13 (by norm_num)).trans rfl
  have hWw' : 2 ^ W ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWw
  set v := x % 2 ^ W
  have hv : v < 2 ^ W := Nat.mod_lt _ (by positivity)
  set a' := 2 ^ W + i + 1
  have n10 : (10 : ℕ) ≠ a' := by omega
  have n1 : (1 : ℕ) ≠ a' := by omega
  have n8 : (8 : ℕ) ≠ a' := by omega
  refine ⟨⟨r, Function.update (Function.update (Function.update (Function.update M 8 v) 9 a') a' v) 10 (i + 1)⟩,
    ?_, rfl, by simp, ?_⟩
  · refine s_load f7 (m' := Function.update M 8 (wrap w x)) (by simp only; rw [h7, hx]) ?_
    refine s_band f8 (m' := Function.update M 8 v) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), h4, wband hWw, wwrap hWw,
        Function.update_idem]) ?_
    refine s_add f9 (m' := Function.update (Function.update M 8 v) 9 (2 ^ W + i)) (by
      simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h3, h10,
        wa (by omega)]) ?_
    refine s_add f10 (m' := Function.update (Function.update M 8 v) 9 a') (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h1,
        wa (by omega), Function.update_idem]) ?_
    refine s_store f11 (m' := Function.update (Function.update (Function.update M 8 v) 9 a') a' v) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self,
        wa (by omega)]) ?_
    refine s_add f12 (by
      simp only; rw [Function.update_of_ne n10, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h10, Function.update_of_ne n1, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h1,
        wa (by omega)]) ?_
    exact s_jmp f13 (Reach.refl _)
  · intro u h8 h9 h10'
    simp only [Function.update_apply, h8, h9, h10', if_false]

theorem copy_iter {w W : ℕ} {Q : List Instr} (r A L : ℕ) (Base V : ℕ → ℕ)
    (hC : ∀ k < 14, Q[r + k]? = (copyA r)[k]?) (hWw : W ≤ w)
    (hA : 16 ≤ A) (hAW : A + 15 ≤ 2 ^ W) (hLW : L + 2 ≤ 2 ^ W) (hw : 2 ^ W + L + 1 < 2 ^ w)
    (hB1 : Base 1 = 1) (hB3 : Base 3 = 2 ^ W) (hB4 : Base 4 = 2 ^ W - 1) (hB11 : Base 11 = L)
    (hB13 : Base 13 = A)
    (hV : ∀ i < L, (if i < 15 then Base (A + i) else Base (1 + i)) % 2 ^ W = V i)
    (c : State) (i : ℕ) (hc : c.pc = r) (h10 : c.mem 10 = i) (hi : i < L)
    (hm : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
      c.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + i then V (u - 2 ^ W - 1) else Base u) :
    ∃ t ≤ 12, ∃ d, Reach w Q c t d ∧ d.pc = r ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        d.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + (i + 1) then V (u - 2 ^ W - 1) else Base u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 hm ⊢; subst pc
  have hW : 16 ≤ 2 ^ W := by omega
  have hWw' : 2 ^ W ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWw
  have mv : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → u < 2 ^ W + 1 → m u = Base u := by
    intro u a b c d e hu; rw [hm u a b c d e, if_neg (by omega)]
  have m1 : m 1 = 1 := by rw [mv 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB1]
  have m3 : m 3 = 2 ^ W := by
    rw [mv 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB3]
  have m4 : m 4 = 2 ^ W - 1 := by
    rw [mv 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB4]
  have m11 : m 11 = L := by
    rw [mv 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB11]
  have m13 : m 13 = A := by
    rw [mv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB13]
  have f0 : Q[r]? = some (.jlt 10 11 (r + 2)) := (hC 0 (by norm_num)).trans rfl
  have f2 : Q[r + 2]? = some (.const 15 15) := (hC 2 (by norm_num)).trans rfl
  have f3 : Q[r + 2 + 1]? = some (.jlt 10 15 (r + 6)) := (hC 3 (by norm_num)).trans rfl
  have f4 : Q[r + 2 + 1 + 1]? = some (.add 7 10 1) := (hC 4 (by norm_num)).trans rfl
  have f5 : Q[r + 2 + 1 + 1 + 1]? = some (.jmp (r + 7)) := (hC 5 (by norm_num)).trans rfl
  have f6 : Q[r + 6]? = some (.add 7 13 10) := (hC 6 (by norm_num)).trans rfl
  -- the invariant after the tail
  have post : ∀ (M : ℕ → ℕ) (d : State), (∀ u, u ≠ 7 → u ≠ 15 → M u = m u) →
      (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → d.mem u = if u = 2 ^ W + i + 1 then V i else M u) →
      ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        d.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + (i + 1) then V (u - 2 ^ W - 1) else Base u := by
    intro M d hM hd u h7 h8 h9 h10' h15
    rw [hd u h8 h9 h10']
    by_cases hu : u = 2 ^ W + i + 1
    · rw [if_pos hu, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hu, hM u h7 h15, hm u h7 h8 h9 h10' h15]
      by_cases h1 : 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + i
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  by_cases hs : i < 15
  · set M := Function.update (Function.update m 15 15) 7 (A + i)
    have hx : M (A + i) = Base (A + i) := by
      simp only [M]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        mv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨d, hd, hdp, hd10, hdu⟩ := copy_tail (w := w) (W := W) (Q := Q) r hC hWw M (A + i) (Base (A + i)) i
      (by simp [M]) hx (by simp [M, m3]) (by simp [M, m4]) (by simp [M, h10]) (by simp [M, m1]) hW (by omega)
    have hVi : Base (A + i) % 2 ^ W = V i := by have := hV i hi; rwa [if_pos hs] at this
    refine ⟨11, by norm_num, d, ?_, hdp, hd10, post M d (fun u h7 h15 => by simp [M, h7, h15]) (by
      intro u a b c; rw [hdu u a b c, hVi])⟩
    exact s_jlt_t f0 (by simp only; rw [h10, m11]; exact hi)
      (s_const f2 (m' := Function.update m 15 15) (by simp only; rw [wa (by omega)])
      (s_jlt_t f3 (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h10]; exact hs)
      (s_add f6 (m' := M) (by
        simp only [M]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), m13, h10,
          wa (by omega)]) hd)))
  · set M := Function.update (Function.update m 15 15) 7 (i + 1)
    have hx : M (i + 1) = Base (1 + i) := by
      simp only [M]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        mv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), Nat.add_comm]
    obtain ⟨d, hd, hdp, hd10, hdu⟩ := copy_tail (w := w) (W := W) (Q := Q) r hC hWw M (i + 1) (Base (1 + i)) i
      (by simp [M]) hx (by simp [M, m3]) (by simp [M, m4]) (by simp [M, h10]) (by simp [M, m1]) hW (by omega)
    have hVi : Base (1 + i) % 2 ^ W = V i := by have := hV i hi; rwa [if_neg hs] at this
    refine ⟨12, by norm_num, d, ?_, hdp, hd10, post M d (fun u h7 h15 => by simp [M, h7, h15]) (by
      intro u a b c; rw [hdu u a b c, hVi])⟩
    exact s_jlt_t f0 (by simp only; rw [h10, m11]; exact hi)
      (s_const f2 (m' := Function.update m 15 15) (by simp only; rw [wa (by omega)])
      (s_jlt_f f3 (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h10]; exact hs)
      (s_add f4 (m' := M) (by
        simp only [M]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h10,
          m1, wa (by omega)])
      (s_jmp f5 hd))))

theorem copy_loop {w W : ℕ} {Q : List Instr} (r A L : ℕ) (Base V : ℕ → ℕ)
    (hC : ∀ k < 14, Q[r + k]? = (copyA r)[k]?) (hWw : W ≤ w)
    (hA : 16 ≤ A) (hAW : A + 15 ≤ 2 ^ W) (hLW : L + 2 ≤ 2 ^ W) (hw : 2 ^ W + L + 1 < 2 ^ w)
    (hB1 : Base 1 = 1) (hB3 : Base 3 = 2 ^ W) (hB4 : Base 4 = 2 ^ W - 1) (hB11 : Base 11 = L)
    (hB13 : Base 13 = A)
    (hV : ∀ i < L, (if i < 15 then Base (A + i) else Base (1 + i)) % 2 ^ W = V i) :
    ∀ k (c : State) (i : ℕ), i + k = L → c.pc = r → c.mem 10 = i →
      (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        c.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + i then V (u - 2 ^ W - 1) else Base u) →
      ∃ t ≤ 12 * k + 2, ∃ d, Reach w Q c t d ∧ d.pc = r + 14 ∧
        ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
          d.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + L then V (u - 2 ^ W - 1) else Base u := by
  intro k
  induction k with
  | zero =>
    intro c i hi hc h10 hm
    obtain ⟨pc, m⟩ := c
    simp only at hc h10 hm ⊢; subst pc
    have f0 : Q[r]? = some (.jlt 10 11 (r + 2)) := (hC 0 (by norm_num)).trans rfl
    have f1 : Q[r + 1]? = some (.jmp (r + 14)) := (hC 1 (by norm_num)).trans rfl
    have m11 : m 11 = L := by
      rw [hm 11 (by decide) (by decide) (by decide) (by decide) (by decide), if_neg (by omega), hB11]
    obtain rfl : i = L := by omega
    exact ⟨2, by norm_num, _, s_jlt_f f0 (by simp only; omega) (s_jmp f1 (Reach.refl _)), rfl, hm⟩
  | succ k ih =>
    intro c i hi hc h10 hm
    obtain ⟨t1, ht1, d1, hr1, hp1, h101, hm1⟩ := copy_iter (w := w) r A L Base V hC hWw hA hAW hLW hw hB1 hB3 hB4
      hB11 hB13 hV c i hc h10 (by omega) hm
    obtain ⟨t2, ht2, d, hr2, hp2, hm2⟩ := ih d1 (i + 1) (by omega) hp1 h101 hm1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hm2⟩

theorem reloc_run (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w W n A : ℕ) (V : ℕ → ℕ)
    (hA : 16 ≤ A) (hAW : A + 15 ≤ 2 ^ W) (hLW : sh.L n + 2 ≤ 2 ^ W) (hw : 2 ^ W + sh.L n + 1 < 2 ^ w)
    (hWw : W ≤ w) (hα : sh.α < 2 ^ w) (hnw : n < 2 ^ w)
    (c : State) (hc : c.pc = 2 * sh.j + 57) (h1 : c.mem 1 = 1) (h2 : c.mem 2 = n) (h3 : c.mem 3 = 2 ^ W)
    (h4 : c.mem 4 = 2 ^ W - 1) (h13 : c.mem 13 = A) (h14 : c.mem 14 = 0)
    (hV : ∀ i < sh.L n, (if i < 15 then c.mem (A + i) else c.mem (1 + i)) % 2 ^ W = V i)
    (hz : ∀ u, 2 ^ W < u → c.mem u = 0) :
    ∃ t ≤ 4 + sh.e + (12 * sh.L n + 2), ∃ d, Reach w (prog sh c' P) c t d ∧ d.pc = 2 * sh.j + sh.e + 75 ∧
      (∀ u, u < 16 → u ≠ 6 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 15 → d.mem u = c.mem u) ∧
      ∀ u < 2 ^ W, d.mem (2 ^ W + u) = if u = 0 then n else if u ≤ sh.L n then V (u - 1) else 0 := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 h3 h4 h13 h14 hV hz ⊢; subst pc
  set L := sh.L n with hL
  set H := 2 ^ W with hH
  set q := 2 * sh.j + 57 with hq
  have g0 : (prog sh c' P)[q]? = some (.add 6 3 14) := by
    have := fR sh c' P (k := 0) (by omega); rw [(r_pre sh _).1] at this; simpa using this
  have g1 : (prog sh c' P)[q + 1]? = some (.store 6 2) := by
    have := fR sh c' P (k := 1) (by omega); rw [(r_pre sh _).2.1] at this; simpa using this
  have g2 : (prog sh c' P)[q + 1 + 1]? = some (.const 11 sh.α) := by
    have := fR sh c' P (k := 2) (by omega); rw [(r_pre sh _).2.2] at this; simpa using this
  have gm : ∀ i < sh.e, (prog sh c' P)[q + 1 + 1 + 1 + i]? = some (.mul 11 11 2) := by
    intro i hi
    have := fR sh c' P (k := 3 + i) (by omega); rw [r_mul sh _ hi] at this
    rwa [show q + 1 + 1 + 1 + i = 2 * sh.j + 57 + (3 + i) by omega]
  have g10 : (prog sh c' P)[q + 1 + 1 + 1 + sh.e]? = some (.const 10 0) := by
    have := fR sh c' P (k := 3 + sh.e) (by omega); rw [r_c10 sh _] at this
    rwa [show q + 1 + 1 + 1 + sh.e = 2 * sh.j + 57 + (3 + sh.e) by omega]
  have hC : ∀ k < 14, (prog sh c' P)[(q + 4 + sh.e) + k]? = (copyA (q + 4 + sh.e))[k]? := by
    intro k hk
    have := fR sh c' P (k := 4 + sh.e + k) (by omega); rw [r_copy sh _] at this
    rwa [show q + 4 + sh.e + k = 2 * sh.j + 57 + (4 + sh.e + k) by omega]
  have hH16 : 16 ≤ H := by omega
  have hWw' : H ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hWw
  set M2 := Function.update (Function.update m 6 H) H n with hM2
  set Base := Function.update (Function.update M2 11 L) 10 0 with hBase
  -- the straight part
  obtain ⟨⟨pd, D4⟩, hr4, hp4, hD4⟩ := mul_rep (w := w) (Q := prog sh c' P) (r := 11) (s := 2) (by decide) n sh.e
    (q + 1 + 1 + 1) sh.α ⟨q + 1 + 1 + 1, Function.update M2 11 sh.α⟩ rfl
    (by simp [hM2, Function.update_apply, h2] <;> omega) (by simp [Nat.mod_eq_of_lt hα]) gm
  simp only at hp4 hD4; subst hp4 hD4
  have hLw : sh.α * n ^ sh.e % 2 ^ w = L := by rw [hL, Shape.L]; exact Nat.mod_eq_of_lt (by rw [← Shape.L]; omega)
  rw [hLw, Function.update_idem] at hr4
  have hpre : Reach w (prog sh c' P) ⟨q, m⟩ (1 + 1 + 1 + sh.e + 1) ⟨q + 1 + 1 + 1 + sh.e + 1, Base⟩ := by
    have h5 : Reach w (prog sh c' P) ⟨q + 1 + 1 + 1 + sh.e, Function.update M2 11 L⟩ 1
        ⟨q + 1 + 1 + 1 + sh.e + 1, Base⟩ := s_const g10 (by simp only; rw [wa (by omega)]) (Reach.refl _)
    have h6 := reach_trans hr4 h5
    have h7 := s_const (c := ⟨q + 1 + 1, M2⟩) g2 (m' := Function.update M2 11 sh.α)
      (by simp only; rw [wa hα]) h6
    have h8 := s_store (c := ⟨q + 1, Function.update m 6 H⟩) g1 (m' := M2)
      (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h2, wa hnw]) h7
    have h9 := s_add (c := ⟨q, m⟩) g0 (m' := Function.update m 6 H)
      (by simp only; rw [h3, h14, Nat.add_zero, wa (by omega)]) h8
    exact reach_cast h9 (by omega)
  -- Base facts
  have bv : ∀ u, u ≠ 6 → u ≠ 10 → u ≠ 11 → u ≠ H → Base u = m u := by
    intro u a b c d; simp [hBase, hM2, Function.update_apply, a, b, c, d]
  obtain ⟨t, ht, d, hr, hp, hd⟩ := copy_loop (w := w) (W := W) (Q := prog sh c' P) (q + 4 + sh.e) A L Base V hC
    hWw hA hAW hLW hw (by rw [bv 1 (by decide) (by decide) (by decide) (by omega), h1])
    (by rw [bv 3 (by decide) (by decide) (by decide) (by omega), h3])
    (by rw [bv 4 (by decide) (by decide) (by decide) (by omega), h4]) (by simp [hBase])
    (by rw [bv 13 (by decide) (by decide) (by decide) (by omega), h13])
    (by
      intro i hi
      rw [← hV i hi]
      by_cases hs : i < 15
      · rw [if_pos hs, if_pos hs, bv _ (by omega) (by omega) (by omega) (by omega)]
      · rw [if_neg hs, if_neg hs, bv _ (by omega) (by omega) (by omega) (by omega)])
    L ⟨q + 1 + 1 + 1 + sh.e + 1, Base⟩ 0 (by omega) (by show q + 1 + 1 + 1 + sh.e + 1 = q + 4 + sh.e; omega)
    (by simp [hBase])
    (by intro u _ _ _ _ _; simp only; rw [if_neg (by omega)])
  refine ⟨1 + 1 + 1 + sh.e + 1 + t, by omega, d, reach_trans hpre hr, by rw [hp]; omega, ?_, ?_⟩
  · intro u hu a b c e f g h
    rw [hd u b c e f h, if_neg (by omega), bv u a f g (by omega)]
  · intro u hu
    rw [hd _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    by_cases h0 : u = 0
    · subst h0; rw [if_neg (by omega), if_pos rfl, hBase, hM2, Nat.add_zero, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [if_neg h0]
      by_cases hl : u ≤ L
      · rw [if_pos (by omega), if_pos hl]; congr 1; omega
      · rw [if_neg (by omega), if_neg hl, bv _ (by omega) (by omega) (by omega) (by omega), hz _ (by omega)]

/-! ## APSP's fix pass -/

theorem fix_iter {w H N : ℕ} {Q : List Instr} (q : ℕ) (F : ℕ → ℕ) (hF : ∀ k < 12, Q[q + k]? = (fixA q)[k]?)
    (hH : 16 ≤ H) (hw : H + 1 + N + N < 2 ^ w)
    (hF1 : F 1 = 1) (hF3 : F 3 = H) (hF11 : F 11 = N) (hF14 : F 14 = 0) (hFw : ∀ i < N, F (H + i + 1) < 2 ^ w)
    (c : State) (i : ℕ) (hc : c.pc = q + 2) (h10 : c.mem 10 = i) (hi : i < N)
    (hm : ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
      c.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0 then 0 else F u) :
    ∃ t ≤ 9, ∃ d, Reach w Q c t d ∧ d.pc = q + 2 ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
        d.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + (i + 1) ∧ F (u - N) = 0 then 0 else F u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 hm ⊢; subst pc
  have mv : ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → u < H + 1 + N → m u = F u := by
    intro u a b c hu; rw [hm u a b c, if_neg (by omega)]
  have m1 : m 1 = 1 := by rw [mv 1 (by decide) (by decide) (by decide) (by omega), hF1]
  have m3 : m 3 = H := by rw [mv 3 (by decide) (by decide) (by decide) (by omega), hF3]
  have m11 : m 11 = N := by rw [mv 11 (by decide) (by decide) (by decide) (by omega), hF11]
  have m14 : m 14 = 0 := by rw [mv 14 (by decide) (by decide) (by decide) (by omega), hF14]
  have f2 : Q[q + 2]? = some (.jlt 10 11 (q + 4)) := (hF 2 (by norm_num)).trans rfl
  have f4 : Q[q + 4]? = some (.add 9 3 10) := (hF 4 (by norm_num)).trans rfl
  have f5 : Q[q + 4 + 1]? = some (.add 9 9 1) := (hF 5 (by norm_num)).trans rfl
  have f6 : Q[q + 4 + 1 + 1]? = some (.load 8 9) := (hF 6 (by norm_num)).trans rfl
  have f7 : Q[q + 4 + 1 + 1 + 1]? = some (.jlt 14 8 (q + 10)) := (hF 7 (by norm_num)).trans rfl
  have f8 : Q[q + 4 + 1 + 1 + 1 + 1]? = some (.add 9 9 11) := (hF 8 (by norm_num)).trans rfl
  have f9 : Q[q + 4 + 1 + 1 + 1 + 1 + 1]? = some (.store 9 14) := (hF 9 (by norm_num)).trans rfl
  have f10 : Q[q + 10]? = some (.add 10 10 1) := (hF 10 (by norm_num)).trans rfl
  have f10' : Q[q + 4 + 1 + 1 + 1 + 1 + 1 + 1]? = some (.add 10 10 1) := (hF 10 (by norm_num)).trans rfl
  have f11 : Q[q + 10 + 1]? = some (.jmp (q + 2)) := (hF 11 (by norm_num)).trans rfl
  have f11' : Q[q + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1]? = some (.jmp (q + 2)) := (hF 11 (by norm_num)).trans rfl
  set a := H + i + 1
  set x := F a
  have hx : m a = x := mv a (by omega) (by omega) (by omega) (by omega)
  have hxw : x < 2 ^ w := hFw i hi
  set M3 := Function.update (Function.update m 9 a) 8 x
  have pre : ∀ k d, Reach w Q ⟨q + 4 + 1 + 1 + 1, M3⟩ k d → Reach w Q ⟨q + 2, m⟩ (k + 1 + 1 + 1 + 1) d := by
    intro k d h
    exact s_jlt_t f2 (by simp only; rw [h10, m11]; exact hi)
      (s_add f4 (m' := Function.update m 9 (H + i)) (by simp only; rw [m3, h10, wa (by omega)])
      (s_add f5 (m' := Function.update m 9 a) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), m1, wa (by omega),
          Function.update_idem])
      (s_load f6 (m' := M3) (by simp only; rw [Function.update_self, Function.update_of_ne (by omega), hx,
        wa hxw]) h)))
  have M3v : ∀ u, u ≠ 8 → u ≠ 9 → M3 u = m u := fun u a b => by simp [M3, a, b]
  by_cases hz : x = 0
  · set M4 := Function.update (Function.update (Function.update M3 9 (a + N)) (a + N) 0) 10 (i + 1)
    refine ⟨9, by norm_num, ⟨q + 2, M4⟩, ?_, rfl, by simp [M4], ?_⟩
    · apply pre
      refine s_jlt_f f7 (by simp only; rw [M3v 14 (by decide) (by decide), m14]; simp [M3, hz]) ?_
      refine s_add f8 (m' := Function.update M3 9 (a + N)) (by
        simp only; rw [M3v 11 (by decide) (by decide), m11]; simp only [M3]
        rw [Function.update_of_ne (by decide), Function.update_self, wa (by omega)]) ?_
      refine s_store f9 (m' := Function.update (Function.update M3 9 (a + N)) (a + N) 0) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), M3v 14 (by decide) (by decide), m14,
          wa (by omega)]) ?_
      refine s_add f10' (m' := M4) (by
        simp only [M4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by decide),
          M3v 10 (by decide) (by decide), h10, Function.update_of_ne (by omega), Function.update_of_ne (by decide),
          M3v 1 (by decide) (by decide), m1, wa (by omega)]) ?_
      exact s_jmp f11' (Reach.refl _)
    · intro u h8 h9 h10'
      simp only [M4, Function.update_apply, h10', h9, if_false]
      by_cases hu : u = a + N
      · rw [if_pos hu, if_pos ⟨by omega, by omega, by rw [show u - N = a by omega]; exact hz⟩]
      · rw [if_neg hu, M3v u h8 h9, hm u h8 h9 h10']
        by_cases hc : H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0
        · rw [if_pos hc, if_pos ⟨hc.1, by omega, hc.2.2⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, by omega, h.2.2⟩)]
  · set M4 := Function.update M3 10 (i + 1)
    refine ⟨7, by norm_num, ⟨q + 2, M4⟩, ?_, rfl, by simp [M4], ?_⟩
    · apply pre
      refine s_jlt_t f7 (by simp only; rw [M3v 14 (by decide) (by decide), m14]; simp [M3]; omega) ?_
      refine s_add f10 (m' := M4) (by
        simp only [M4]; rw [M3v 10 (by decide) (by decide), h10, M3v 1 (by decide) (by decide), m1,
          wa (by omega)]) ?_
      exact s_jmp f11 (Reach.refl _)
    · intro u h8 h9 h10'
      simp only [M4, Function.update_apply, h10', if_false]
      rw [M3v u h8 h9, hm u h8 h9 h10']
      by_cases hc : H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0
      · rw [if_pos hc, if_pos ⟨hc.1, by omega, hc.2.2⟩]
      · rw [if_neg hc, if_neg ?_]
        rintro ⟨h1, h2, h3⟩
        apply hc
        refine ⟨h1, ?_, h3⟩
        by_contra hlt
        apply hz
        rw [show u - N = a by omega] at h3; exact h3

theorem fix_loop {w H N : ℕ} {Q : List Instr} (q : ℕ) (F : ℕ → ℕ) (hF : ∀ k < 12, Q[q + k]? = (fixA q)[k]?)
    (hH : 16 ≤ H) (hw : H + 1 + N + N < 2 ^ w)
    (hF1 : F 1 = 1) (hF3 : F 3 = H) (hF11 : F 11 = N) (hF14 : F 14 = 0) (hFw : ∀ i < N, F (H + i + 1) < 2 ^ w) :
    ∀ k (c : State) (i : ℕ), i + k = N → c.pc = q + 2 → c.mem 10 = i →
      (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
        c.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0 then 0 else F u) →
      ∃ t ≤ 9 * k + 2, ∃ d, Reach w Q c t d ∧ d.pc = q + 12 ∧
        ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
          d.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + N ∧ F (u - N) = 0 then 0 else F u := by
  intro k
  induction k with
  | zero =>
    intro c i hi hc h10 hm
    obtain ⟨pc, m⟩ := c
    simp only at hc h10 hm ⊢; subst pc
    have f2 : Q[q + 2]? = some (.jlt 10 11 (q + 4)) := (hF 2 (by norm_num)).trans rfl
    have f3 : Q[q + 2 + 1]? = some (.jmp (q + 12)) := (hF 3 (by norm_num)).trans rfl
    have m11 : m 11 = N := by rw [hm 11 (by decide) (by decide) (by decide), if_neg (by omega), hF11]
    obtain rfl : i = N := by omega
    exact ⟨2, by norm_num, _, s_jlt_f f2 (by simp only; omega) (s_jmp f3 (Reach.refl _)), rfl, hm⟩
  | succ k ih =>
    intro c i hi hc h10 hm
    obtain ⟨t1, ht1, d1, hr1, hp1, h101, hm1⟩ := fix_iter q F hF hH hw hF1 hF3 hF11 hF14 hFw c i hc h10 (by omega) hm
    obtain ⟨t2, ht2, d, hr2, hp2, hm2⟩ := ih d1 (i + 1) (by omega) hp1 h101 hm1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hm2⟩

theorem fix_run {w W : ℕ} {Q : List Instr} (q n : ℕ) (hF : ∀ k < 12, Q[q + k]? = (fixA q)[k]?)
    (hH : 16 ≤ 2 ^ W) (hw : 2 ^ W + 1 + n * n + n * n < 2 ^ w)
    (c : State) (hc : c.pc = q) (h1 : c.mem 1 = 1) (h2 : c.mem 2 = n) (h3 : c.mem 3 = 2 ^ W) (h14 : c.mem 14 = 0)
    (hcw : ∀ i < n * n, c.mem (2 ^ W + i + 1) < 2 ^ w) :
    ∃ t ≤ 9 * (n * n) + 4, ∃ d, Reach w Q c t d ∧ d.pc = q + 12 ∧
      (∀ u, u < 16 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → d.mem u = c.mem u) ∧
      ∀ u < 2 ^ W, d.mem (2 ^ W + u) =
        if n * n + 1 ≤ u ∧ u < 2 * (n * n) + 1 ∧ c.mem (2 ^ W + (u - n * n)) = 0 then 0 else c.mem (2 ^ W + u) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 h3 h14 hcw ⊢; subst pc
  obtain ⟨N, hNd⟩ : ∃ N, N = n * n := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = 2 ^ W := ⟨_, rfl⟩
  rw [← hNd, ← hHd] at hw; rw [← hHd] at hH h3; rw [← hNd, ← hHd]; rw [← hNd, ← hHd] at hcw
  have f0 : Q[q]? = some (.mul 11 2 2) := (hF 0 (by norm_num)).trans rfl
  have f1 : Q[q + 1]? = some (.const 10 0) := (hF 1 (by norm_num)).trans rfl
  set F := Function.update (Function.update m 11 N) 10 0
  have Fv : ∀ u, u ≠ 10 → u ≠ 11 → F u = m u := fun u a b => by simp [F, a, b]
  obtain ⟨t, ht, d, hr, hp, hd⟩ := fix_loop (w := w) (H := H) (N := N) (Q := Q) q F hF hH hw
    (by rw [Fv 1 (by decide) (by decide), h1]) (by rw [Fv 3 (by decide) (by decide), h3]) (by simp [F])
    (by rw [Fv 14 (by decide) (by decide), h14])
    (fun i hi => by rw [Fv _ (by omega) (by omega)]; exact hcw i hi) N ⟨q + 1 + 1, F⟩ 0 (by omega) rfl
    (by simp [F]) (by intro u _ _ _; simp only; rw [if_neg (by omega)])
  refine ⟨t + 1 + 1, by omega, d, ?_, hp, ?_, ?_⟩
  · exact s_mul f0 (m' := Function.update m 11 N) (by simp only; rw [h2, ← hNd, wa (by omega)])
      (s_const f1 (m' := F) (by simp only [F]; rw [wa (by omega)]) hr)
  · intro u hu a b c e
    rw [hd u a b c, if_neg (by omega), Fv u c e]
  · intro u hu
    rw [hd _ (by omega) (by omega) (by omega), Fv (H + u) (by omega) (by omega)]
    by_cases hc : N + 1 ≤ u ∧ u < 2 * N + 1
    · rw [show H + u - N = H + (u - N) by omega, Fv (H + (u - N)) (by omega) (by omega)]
      by_cases hz : m (H + (u - N)) = 0
      · rw [if_pos ⟨by omega, by omega, hz⟩, if_pos ⟨hc.1, hc.2, hz⟩]
      · rw [if_neg (fun h => hz h.2.2), if_neg (fun h => hz h.2.2)]
    · rw [if_neg (fun h => hc ⟨by omega, by omega⟩), if_neg (fun h => hc ⟨h.1, h.2.1⟩)]

/-! ## Exits -/

theorem exits_halt1 (sh : Shape) (E : ℕ) : (exits sh E)[1]? = some .halt := by
  rcases h : sh.out with _ | g
  · rw [exits_none sh E h]; rfl
  · rw [exits_some sh E g h]; rfl

theorem exit_dec (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) (hw : 1 < 2 ^ w) (hout : sh.out = none)
    (v : Bool) (d : State) (hp : d.pc = S sh c' + 17 * P.length + (if v then 3 else 0)) :
    ∃ t ≤ 1, ∃ d', Reach w (prog sh c' P) d t d' ∧ Halted w (prog sh c' P) d' ∧
      d'.mem 0 = if v then 1 else 0 := by
  obtain ⟨pc, m⟩ := d
  simp only at hp; subst hp
  have ex : ∀ k, (prog sh c' P)[S sh c' + 17 * P.length + k]? =
      ([.const 0 0, .halt, .halt, .const 0 1, .halt] : List Instr)[k]? := fun k => by
    rw [prog_exits, exits_none sh _ hout]
  cases v
  · have x0 : (prog sh c' P)[S sh c' + 17 * P.length + (if false = true then 3 else 0)]? = some (.const 0 0) := by
      simpa using ex 0
    have x1 : (prog sh c' P)[S sh c' + 17 * P.length + (if false = true then 3 else 0) + 1]? = some .halt := by
      simpa using ex 1
    exact ⟨1, le_rfl, _, s_const x0 rfl (Reach.refl _), step_halt x1, by simp [wrap]⟩
  · have x0 : (prog sh c' P)[S sh c' + 17 * P.length + (if true = true then 3 else 0)]? = some (.const 0 1) := by
      simpa using ex 3
    have x1 : (prog sh c' P)[S sh c' + 17 * P.length + (if true = true then 3 else 0) + 1]? = some .halt := by
      simp only [if_true]; rw [show S sh c' + 17 * P.length + 3 + 1 = S sh c' + 17 * P.length + 4 by omega]
      simpa using ex 4
    exact ⟨1, le_rfl, _, s_const x0 rfl (Reach.refl _), step_halt x1, by simp [wrap, Nat.mod_eq_of_lt hw]⟩

def dst (B a : ℕ) : ℕ := if a < 16 then a + B else a

def sxv (w W x : ℕ) : ℕ := if x < 2 ^ (W - 1) then x else x + 2 ^ w - 2 ^ W

theorem dst_ge {B : ℕ} (hB : 16 ≤ B) (a : ℕ) : 16 ≤ dst B a := by unfold dst; split_ifs <;> omega

theorem dst_lt {B a : ℕ} (ha : a < B) : dst B a < B + 16 := by unfold dst; split_ifs <;> omega

theorem dst_ne {B a a' : ℕ} (ha : a < B) (ha' : a' < B) (h : a ≠ a') : dst B a ≠ dst B a' := by
  unfold dst; split_ifs <;> omega

theorem sxv_lt {w W x : ℕ} (hx : x < 2 ^ W) (hWw : 2 ^ W ≤ 2 ^ w) : sxv w W x < 2 ^ w := by
  unfold sxv; split_ifs <;> omega

theorem ob_head (g r q : ℕ) : (outOne g r q)[0]? = some (.const 9 g) ∧ (outOne g r q)[1]? = some (.mul 9 9 10) ∧
    (outOne g r q)[2]? = some (.add 9 9 6) := by
  rw [outOne_eq]; exact ⟨rfl, rfl, rfl⟩

theorem ob_rep1 (g r q : ℕ) {i : ℕ} (hi : i < r) : (outOne g r q)[3 + i]? = some (.add 9 9 1) := by
  rw [outOne_eq, gr (j := i) (by simp <;> omega), gl (by simp; omega)]; simp [hi]

theorem ob_load (g r q : ℕ) : (outOne g r q)[3 + r]? = some (.load 8 9) := by
  rw [outOne_eq, gr (j := r) (by simp <;> omega), gr (j := 0) (by simp)]; rfl

theorem ob_sext (g r q : ℕ) {k : ℕ} (hk : k < 5) : (outOne g r q)[4 + r + k]? = (sext (q + 4 + r))[k]? := by
  rw [outOne_eq, gr (j := 1 + r + k) (by simp <;> omega), gr (j := 1 + k) (by simp <;> omega),
    gr (j := k) (by simp <;> omega), gl (by simp [sext]; omega)]

theorem ob_t1 (g r q : ℕ) : (outOne g r q)[9 + r]? = some (.add 9 10 1) := by
  rw [outOne_eq, gr (j := 6 + r) (by simp <;> omega), gr (j := 6) (by simp <;> omega),
    gr (j := 5) (by simp <;> omega), gr (j := 0) (by simp [sext])]; rfl

theorem ob_rep2 (g r q : ℕ) {i : ℕ} (hi : i < r) : (outOne g r q)[10 + r + i]? = some (.add 9 9 12) := by
  rw [outOne_eq, gr (j := 7 + r + i) (by simp <;> omega), gr (j := 7 + i) (by simp <;> omega),
    gr (j := 6 + i) (by simp <;> omega), gr (j := 1 + i) (by simp [sext] <;> omega), gr (j := i) (by simp),
    gl (by simp; omega)]; simp [hi]

theorem ob_six (g r q : ℕ) {k : ℕ} : (outOne g r q)[10 + 2 * r + k]? = ([Instr.const 15 16, .jlt 9 15 (q + 14 + 2 * r),
    .store 9 8, .jmp (q + 16 + 2 * r), .add 9 9 13, .store 9 8] : List Instr)[k]? := by
  rw [outOne_eq, gr (j := 7 + 2 * r + k) (by simp <;> omega), gr (j := 7 + r + k) (by simp <;> omega),
    gr (j := 6 + r + k) (by simp <;> omega), gr (j := 1 + r + k) (by simp [sext] <;> omega),
    gr (j := r + k) (by simp <;> omega), gr (j := k) (by simp)]

theorem blk_tail {w : ℕ} {Q : List Instr} (g r p : ℕ) (hB : ∀ k < 16 + 2 * r, Q[p + k]? = (outOne g r p)[k]?)
    (c : State) (hc : c.pc = p + 9 + r) (I N B val : ℕ) (h10 : c.mem 10 = I) (h12 : c.mem 12 = N)
    (h1 : c.mem 1 = 1) (h13 : c.mem 13 = B) (h8 : c.mem 8 = val) (hval : val < 2 ^ w) (hB16 : 16 ≤ B)
    (hout : B + I + 1 + r * N < 2 ^ w) :
    ∃ d, Reach w Q c (r + 5) d ∧ d.pc = p + 16 + 2 * r ∧ d.mem (dst B (I + 1 + r * N)) = val ∧
      ∀ u, u ≠ 9 → u ≠ 15 → u ≠ dst B (I + 1 + r * N) → d.mem u = c.mem u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 h12 h1 h13 h8 ⊢; subst pc
  have ft1 : Q[p + 9 + r]? = some (.add 9 10 1) := by
    have := hB (9 + r) (by omega); rw [ob_t1] at this; rwa [show p + 9 + r = p + (9 + r) by omega]
  have fR2 : ∀ i < r, Q[p + 9 + r + 1 + i]? = some (.add 9 9 12) := fun i hi => by
    have := hB (10 + r + i) (by omega); rw [ob_rep2 g r p hi] at this
    rwa [show p + 9 + r + 1 + i = p + (10 + r + i) by omega]
  have f6 : ∀ k < 6, Q[p + 9 + r + 1 + r + k]? = ([Instr.const 15 16, .jlt 9 15 (p + 14 + 2 * r), .store 9 8,
      .jmp (p + 16 + 2 * r), .add 9 9 13, .store 9 8] : List Instr)[k]? := fun k hk => by
    have := hB (10 + 2 * r + k) (by omega); rw [ob_six] at this
    rwa [show p + 9 + r + 1 + r + k = p + (10 + 2 * r + k) by omega]
  have fc : Q[p + 9 + r + 1 + r]? = some (.const 15 16) := (f6 0 (by omega)).trans rfl
  have fj : Q[p + 9 + r + 1 + r + 1]? = some (.jlt 9 15 (p + 14 + 2 * r)) := (f6 1 (by omega)).trans rfl
  have fs1 : Q[p + 9 + r + 1 + r + 1 + 1]? = some (.store 9 8) := (f6 2 (by omega)).trans rfl
  have fjm : Q[p + 9 + r + 1 + r + 1 + 1 + 1]? = some (.jmp (p + 16 + 2 * r)) := (f6 3 (by omega)).trans rfl
  have fa : Q[p + 14 + 2 * r]? = some (.add 9 9 13) := by
    rw [show p + 14 + 2 * r = p + 9 + r + 1 + r + 4 by omega]; exact (f6 4 (by omega)).trans rfl
  have fs2 : Q[p + 14 + 2 * r + 1]? = some (.store 9 8) := by
    rw [show p + 14 + 2 * r + 1 = p + 9 + r + 1 + r + 5 by omega]; exact (f6 5 (by omega)).trans rfl
  have r0 : Reach w Q ⟨p + 9 + r, m⟩ 1 ⟨p + 9 + r + 1, Function.update m 9 (I + 1)⟩ :=
    s_add ft1 (by simp only; rw [h10, h1, wa (by omega)]) (Reach.refl _)
  obtain ⟨⟨pd, D⟩, hr1, hp1, hD⟩ := add_rep (w := w) (Q := Q) (rr := 9) (s := 12) (by decide) N r (p + 9 + r + 1)
    (I + 1) ⟨p + 9 + r + 1, Function.update m 9 (I + 1)⟩ rfl (by simp [h12]) (by simp) fR2 (by omega)
  simp only at hp1 hD; subst hp1 hD
  rw [Function.update_idem] at hr1
  set M1 := Function.update m 9 (I + 1 + r * N) with hM1
  have e8 : M1 8 = val := by rw [hM1, Function.update_of_ne (by decide), h8]
  have e9 : M1 9 = I + 1 + r * N := by rw [hM1, Function.update_self]
  have e13 : M1 13 = B := by rw [hM1, Function.update_of_ne (by decide), h13]
  have rc : Reach w Q ⟨p + 9 + r + 1 + r, M1⟩ 1 ⟨p + 9 + r + 1 + r + 1, Function.update M1 15 16⟩ :=
    s_const fc (by simp only; rw [wa (by omega)]) (Reach.refl _)
  by_cases ha : I + 1 + r * N < 16
  · have hdst : dst B (I + 1 + r * N) = I + 1 + r * N + B := by unfold dst; rw [if_pos ha]
    set M2 := Function.update (Function.update M1 15 16) 9 (I + 1 + r * N + B) with hM2
    set M3 := Function.update M2 (I + 1 + r * N + B) val with hM3
    have rt : Reach w Q ⟨p + 9 + r + 1 + r + 1, Function.update M1 15 16⟩ 3 ⟨p + 14 + 2 * r + 1 + 1, M3⟩ := by
      refine s_jlt_t fj (by simp only; rw [Function.update_of_ne (by decide), Function.update_self, e9]; exact ha) ?_
      refine s_add fa (m' := M2) (by
        simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), e9, e13,
          wa (by omega)]) ?_
      refine s_store fs2 (m' := M3) (by
        simp only; rw [hM2, Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          e8, wa hval]) ?_
      exact Reach.refl _
    refine ⟨⟨p + 14 + 2 * r + 1 + 1, M3⟩, reach_cast (reach_trans r0 (reach_trans hr1 (reach_trans rc rt)))
      (by omega), by show p + 14 + 2 * r + 1 + 1 = p + 16 + 2 * r; omega, ?_, ?_⟩
    · simp only; rw [hdst, hM3, Function.update_self]
    · intro u h9 h15 hd
      rw [hdst] at hd
      simp only
      rw [hM3, Function.update_of_ne hd, hM2, Function.update_of_ne h9, Function.update_of_ne h15, hM1,
        Function.update_of_ne h9]
  · have hdst : dst B (I + 1 + r * N) = I + 1 + r * N := by unfold dst; rw [if_neg ha]
    set M3 := Function.update (Function.update M1 15 16) (I + 1 + r * N) val with hM3
    have rt : Reach w Q ⟨p + 9 + r + 1 + r + 1, Function.update M1 15 16⟩ 3 ⟨p + 16 + 2 * r, M3⟩ := by
      refine s_jlt_f fj (by simp only; rw [Function.update_of_ne (by decide), Function.update_self, e9]; exact ha) ?_
      refine s_store fs1 (m' := M3) (by
        simp only; rw [Function.update_of_ne (by decide), e9, Function.update_of_ne (by decide), e8, wa hval]) ?_
      exact s_jmp fjm (Reach.refl _)
    refine ⟨⟨p + 16 + 2 * r, M3⟩, reach_cast (reach_trans r0 (reach_trans hr1 (reach_trans rc rt)))
      (by omega), rfl, ?_, ?_⟩
    · simp only; rw [hdst, hM3, Function.update_self]
    · intro u h9 h15 hd
      rw [hdst] at hd
      simp only
      rw [hM3, Function.update_of_ne hd, Function.update_of_ne h15, hM1, Function.update_of_ne h9]

theorem blk_run {w W : ℕ} {Q : List Instr} (g r p : ℕ) (hB : ∀ k < 16 + 2 * r, Q[p + k]? = (outOne g r p)[k]?)
    (c : State) (hc : c.pc = p) (I N S B x : ℕ)
    (h10 : c.mem 10 = I) (h12 : c.mem 12 = N) (h1 : c.mem 1 = 1) (h3 : c.mem 3 = 2 ^ W) (h6 : c.mem 6 = S)
    (h13 : c.mem 13 = B) (hx : c.mem (S + g * I + r) = x) (hxH : x < 2 ^ W) (hW1 : 1 ≤ W) (hB16 : 16 ≤ B)
    (hS16 : 16 ≤ S) (hg : g < 2 ^ w) (hS : S + g * I + r < 2 ^ w) (hout : B + I + 1 + r * N < 2 ^ w)
    (hww : 2 ^ W + 2 ^ W ≤ 2 ^ w) :
    ∃ t ≤ 14 + 2 * r, ∃ d, Reach w Q c t d ∧ d.pc = p + 16 + 2 * r ∧
      d.mem (dst B (I + 1 + r * N)) = sxv w W x ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 15 → u ≠ dst B (I + 1 + r * N) → d.mem u = c.mem u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 h12 h1 h3 h6 h13 hx ⊢; subst pc
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨e0, e1, e2⟩ := ob_head g r p
  have fA : Q[p]? = some (.const 9 g) := by have := hB 0 (by omega); rw [e0] at this; simpa using this
  have fBm : Q[p + 1]? = some (.mul 9 9 10) := by have := hB 1 (by omega); rwa [e1] at this
  have fC : Q[p + 1 + 1]? = some (.add 9 9 6) := by have := hB 2 (by omega); rwa [e2] at this
  have fR : ∀ i < r, Q[p + 3 + i]? = some (.add 9 9 1) := fun i hi => by
    have := hB (3 + i) (by omega); rw [ob_rep1 g r p hi] at this
    rwa [show p + 3 + i = p + (3 + i) by omega]
  have fL : Q[p + 3 + r]? = some (.load 8 9) := by
    have := hB (3 + r) (by omega); rw [ob_load] at this; rwa [show p + 3 + r = p + (3 + r) by omega]
  have fx : ∀ k < 5, Q[p + 3 + r + 1 + k]? = (sext (p + 4 + r))[k]? := fun k hk => by
    have := hB (4 + r + k) (by omega); rw [ob_sext g r p hk] at this
    rwa [show p + 3 + r + 1 + k = p + (4 + r + k) by omega]
  have fSh : Q[p + 3 + r + 1]? = some (.shr 9 3 1) := (fx 0 (by omega)).trans rfl
  have fJ : Q[p + 3 + r + 1 + 1]? = some (.jlt 8 9 (p + 4 + r + 5)) := (fx 1 (by omega)).trans rfl
  have fK : Q[p + 3 + r + 1 + 1 + 1]? = some (.const 9 0) := (fx 2 (by omega)).trans rfl
  have fSu : Q[p + 3 + r + 1 + 1 + 1 + 1]? = some (.sub 9 9 3) := (fx 3 (by omega)).trans rfl
  have fAd : Q[p + 3 + r + 1 + 1 + 1 + 1 + 1]? = some (.add 8 8 9) := (fx 4 (by omega)).trans rfl
  have r0 : Reach w Q ⟨p, m⟩ 3 ⟨p + 3, Function.update m 9 (S + g * I)⟩ := by
    refine s_const fA (m' := Function.update m 9 g) (by simp only; rw [wa hg]) ?_
    refine s_mul fBm (m' := Function.update m 9 (g * I)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), h10, wa (by omega),
        Function.update_idem]) ?_
    refine s_add fC (m' := Function.update m 9 (S + g * I)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), h6, Nat.add_comm (g * I) S,
        wa (by omega), Function.update_idem]) ?_
    exact Reach.refl _
  obtain ⟨⟨pd, D⟩, hr1, hp1, hD⟩ := add_rep (w := w) (Q := Q) (rr := 9) (s := 1) (by decide) 1 r (p + 3)
    (S + g * I) ⟨p + 3, Function.update m 9 (S + g * I)⟩ rfl (by simp [h1]) (by simp) fR (by omega)
  simp only at hp1 hD; subst hp1 hD
  rw [Function.update_idem, Nat.mul_one] at hr1
  set m6 := Function.update (Function.update (Function.update m 9 (S + g * I + r)) 8 x) 9 (2 ^ (W - 1)) with hm6
  have r2 : Reach w Q ⟨p + 3 + r, Function.update m 9 (S + g * I + r)⟩ 2 ⟨p + 3 + r + 1 + 1, m6⟩ := by
    refine s_load fL (m' := Function.update (Function.update m 9 (S + g * I + r)) 8 x) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by omega), hx, wa (by omega)]) ?_
    refine s_shr fSh (m' := m6) (by
      simp only; rw [Function.update_of_ne (show (3 : ℕ) ≠ 8 by decide),
        Function.update_of_ne (show (3 : ℕ) ≠ 9 by decide), h3,
        Function.update_of_ne (show (1 : ℕ) ≠ 8 by decide), Function.update_of_ne (show (1 : ℕ) ≠ 9 by decide), h1,
        Nat.pow_div hW1 (by norm_num), wa (by omega)]) ?_
    exact Reach.refl _
  have head := reach_trans r0 (reach_trans hr1 r2)
  have m6v : ∀ u, u ≠ 8 → u ≠ 9 → m6 u = m u := fun u a b => by simp [m6, a, b]
  have m68 : m6 8 = x := by simp [m6]
  have m69 : m6 9 = 2 ^ (W - 1) := by simp [m6]
  by_cases hs : x < 2 ^ (W - 1)
  · obtain ⟨d, hd, hdp, hdv, hdm⟩ := blk_tail (w := w) g r p hB ⟨p + 4 + r + 5, m6⟩ (by show p + 4 + r + 5 = p + 9 + r; omega) I N B x
      (by show m6 10 = I; rw [m6v 10 (by decide) (by decide), h10])
      (by show m6 12 = N; rw [m6v 12 (by decide) (by decide), h12])
      (by show m6 1 = 1; rw [m6v 1 (by decide) (by decide), h1])
      (by show m6 13 = B; rw [m6v 13 (by decide) (by decide), h13])
      m68 (by omega) hB16 hout
    refine ⟨3 + (r + 2) + (r + 5 + 1), by omega, d, reach_trans head (s_jlt_t fJ (by
      simp only; rw [m68, m69]; exact hs) hd), hdp, ?_, ?_⟩
    · rw [hdv]; simp [sxv, hs]
    · intro u a b c e
      rw [hdm u b c e]; simp only; rw [m6v u a b]
  · set m9 := Function.update (Function.update m6 9 (2 ^ w - 2 ^ W)) 8 (x + 2 ^ w - 2 ^ W) with hm9
    have m9v : ∀ u, u ≠ 8 → u ≠ 9 → m9 u = m u := fun u a b => by
      rw [hm9, Function.update_of_ne a, Function.update_of_ne b, m6v u a b]
    obtain ⟨d, hd, hdp, hdv, hdm⟩ := blk_tail (w := w) g r p hB ⟨p + 3 + r + 1 + 1 + 1 + 1 + 1 + 1, m9⟩
      (by show p + 3 + r + 1 + 1 + 1 + 1 + 1 + 1 = p + 9 + r; omega) I N B (x + 2 ^ w - 2 ^ W)
      (by show m9 10 = I; rw [m9v 10 (by decide) (by decide), h10])
      (by show m9 12 = N; rw [m9v 12 (by decide) (by decide), h12])
      (by show m9 1 = 1; rw [m9v 1 (by decide) (by decide), h1])
      (by show m9 13 = B; rw [m9v 13 (by decide) (by decide), h13])
      (by simp [m9]) (by omega) hB16 hout
    have rs : Reach w Q ⟨p + 3 + r + 1 + 1, m6⟩ 4 ⟨p + 3 + r + 1 + 1 + 1 + 1 + 1 + 1, m9⟩ := by
      refine s_jlt_f fJ (by simp only; rw [m68, m69]; exact hs) ?_
      refine s_const fK (m' := Function.update m6 9 0) (by simp only; rw [wa (by omega)]) ?_
      refine s_sub fSu (m' := Function.update m6 9 (2 ^ w - 2 ^ W)) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), m6v 3 (by decide) (by decide), h3,
          Function.update_idem, Nat.zero_add, wa (by omega)]) ?_
      refine s_add fAd (m' := m9) (by
        simp only [hm9]; rw [Function.update_self, Function.update_of_ne (by decide), m68]
        congr 1
        show (x + (2 ^ w - 2 ^ W)) % 2 ^ w = x + 2 ^ w - 2 ^ W
        rw [Nat.mod_eq_of_lt (by omega)]; omega) ?_
      exact Reach.refl _
    refine ⟨3 + (r + 2) + (4 + (r + 5)), by omega, d, reach_trans head (reach_trans rs hd), hdp, ?_, ?_⟩
    · rw [hdv]; simp [sxv, hs]
    · intro u a b c e
      rw [hdm u b c e]; simp only; rw [m9v u a b]

theorem out_iter {w W : ℕ} {Q : List Instr} (g q N S B : ℕ) (Base val : ℕ → ℕ) (hg : g = 1 ∨ g = 2)
    (hq : ∀ k < (loopA g q).length, Q[q + k]? = (loopA g q)[k]?)
    (hBN : 2 * N + 1 < B) (hB16 : 16 ≤ B) (hSB : B + 16 ≤ S) (hSw : S + 2 * N < 2 ^ w)
    (hBw : B + 3 * N + 16 < 2 ^ w) (hww : 2 ^ W + 2 ^ W ≤ 2 ^ w) (hW1 : 1 ≤ W)
    (hB1 : Base 1 = 1) (hB3 : Base 3 = 2 ^ W) (hB6 : Base 6 = S) (hB12 : Base 12 = N) (hB13 : Base 13 = B)
    (hval : ∀ k < g * N, Base (S + k) = val k ∧ val k < 2 ^ W)
    (c : State) (I : ℕ) (hc : c.pc = q) (hI : I < N) (h10 : c.mem 10 = I)
    (hA : ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → ¬ (16 ≤ u ∧ u < B + 16) → c.mem u = Base u)
    (hO : ∀ I' < I, ∀ r < g, c.mem (dst B (I' + 1 + r * N)) = sxv w W (val (g * I' + r))) :
    ∃ t ≤ 33, ∃ d, Reach w Q c t d ∧ d.pc = q ∧ d.mem 10 = I + 1 ∧
      (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → ¬ (16 ≤ u ∧ u < B + 16) → d.mem u = Base u) ∧
      (∀ I' < I + 1, ∀ r < g, d.mem (dst B (I' + 1 + r * N)) = sxv w W (val (g * I' + r))) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 hA hO ⊢; subst pc
  have hW2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW1
  have fJ : Q[q]? = some (.jlt 10 12 (q + 2)) := by
    have := hq 0 (by rcases hg with rfl | rfl <;> simp [loopA_len1, loopA_len2])
    rcases hg with rfl | rfl
    · rw [loopA_1] at this; simpa using this
    · rw [loopA_2] at this; simpa using this
  have r1 : m 1 = 1 := by rw [hA 1 (by decide) (by decide) (by decide) (by decide) (by omega), hB1]
  have r3 : m 3 = 2 ^ W := by rw [hA 3 (by decide) (by decide) (by decide) (by decide) (by omega), hB3]
  have r6 : m 6 = S := by rw [hA 6 (by decide) (by decide) (by decide) (by decide) (by omega), hB6]
  have r12 : m 12 = N := by rw [hA 12 (by decide) (by decide) (by decide) (by decide) (by omega), hB12]
  have r13 : m 13 = B := by rw [hA 13 (by decide) (by decide) (by decide) (by decide) (by omega), hB13]
  rcases hg with rfl | rfl
  · -- one group
    have hB : ∀ k < 16 + 2 * 0, Q[(q + 2) + k]? = (outOne 1 0 (q + 2))[k]? := fun k hk => by
      have := hq (2 + k) (by rw [loopA_len1]; omega)
      rw [loopA_1, gr (j := k) (by simp <;> omega), gl (by rw [outOne_len]; omega)] at this
      rwa [show q + 2 + k = q + (2 + k) by omega]
    have fAdd : Q[q + 2 + 16 + 2 * 0]? = some (.add 10 10 1) := by
      have := hq 18 (by rw [loopA_len1]; omega)
      rw [loopA_1, gr (j := 16) (by simp), gr (j := 0) (by rw [outOne_len])] at this
      rwa [show q + 2 + 16 + 2 * 0 = q + 18 by omega]
    have fJm : Q[q + 2 + 16 + 2 * 0 + 1]? = some (.jmp q) := by
      have := hq 19 (by rw [loopA_len1]; omega)
      rw [loopA_1, gr (j := 17) (by simp), gr (j := 1) (by rw [outOne_len])] at this
      rwa [show q + 2 + 16 + 2 * 0 + 1 = q + 19 by omega]
    have hv := hval (1 * I + 0) (by omega)
    have hx : m (S + 1 * I + 0) = val (1 * I + 0) := by
      rw [hA _ (by omega) (by omega) (by omega) (by omega) (by omega), show S + 1 * I + 0 = S + (1 * I + 0) by omega,
        hv.1]
    obtain ⟨t0, ht0, ⟨pc0, M0⟩, hr0, hp0, hv0, hf0⟩ := blk_run (w := w) (W := W) 1 0 (q + 2) hB ⟨q + 2, m⟩ rfl
      I N S B (val (1 * I + 0)) h10 r12 r1 r3 r6 r13 hx hv.2 hW1 hB16 (by omega) (by omega) (by omega)
      (by omega) hww
    simp only at hp0 hv0 hf0; subst hp0
    have hd0 := dst_ge hB16 (I + 1 + 0 * N)
    have e10 : M0 10 = I := by rw [hf0 10 (by decide) (by decide) (by decide) (by omega), h10]
    have e1 : M0 1 = 1 := by rw [hf0 1 (by decide) (by decide) (by decide) (by omega), r1]
    set M1 := Function.update M0 10 (I + 1) with hM1
    refine ⟨t0 + (0 + 1 + 1) + 1, by omega, ⟨q, M1⟩, ?_, rfl, by simp [M1], ?_, ?_⟩
    · have hrest := s_add (c := ⟨q + 2 + 16 + 2 * 0, M0⟩) fAdd (m' := M1)
        (by simp only [M1]; rw [e10, e1, wa (by omega)]) (s_jmp fJm (Reach.refl (w := w) (P := Q) _))
      exact s_jlt_t (c := ⟨q, m⟩) fJ (by simp only; rw [h10, r12]; exact hI) (reach_trans hr0 hrest)
    · intro u hu8 hu9 hu10 hu15 hno
      have hlt := dst_lt (B := B) (a := I + 1 + 0 * N) (by omega)
      simp only [M1]
      rw [Function.update_of_ne hu10, hf0 u hu8 hu9 hu15 (by omega), hA u hu8 hu9 hu10 hu15 hno]
    · intro I' hI' r hr
      obtain rfl : r = 0 := by omega
      have hd1 := dst_ge hB16 (I' + 1 + 0 * N)
      simp only [M1]
      rw [Function.update_of_ne (by omega)]
      by_cases hII : I' = I
      · subst hII; exact hv0
      · rw [hf0 _ (by omega) (by omega) (by omega) (dst_ne (by omega) (by omega) (by omega)),
          hO I' (by omega) 0 (by omega)]
  · -- two groups
    have hB : ∀ k < 16 + 2 * 0, Q[(q + 2) + k]? = (outOne 2 0 (q + 2))[k]? := fun k hk => by
      have := hq (2 + k) (by rw [loopA_len2]; omega)
      rw [loopA_2, gr (j := k) (by simp <;> omega), gl (by rw [outOne_len]; omega)] at this
      rwa [show q + 2 + k = q + (2 + k) by omega]
    have hB' : ∀ k < 16 + 2 * 1, Q[(q + 18) + k]? = (outOne 2 1 (q + 18))[k]? := fun k hk => by
      have := hq (18 + k) (by rw [loopA_len2]; omega)
      rw [loopA_2, gr (j := 16 + k) (by simp <;> omega), gr (j := k) (by rw [outOne_len] <;> omega),
        gl (by rw [outOne_len]; omega)] at this
      rwa [show q + 18 + k = q + (18 + k) by omega]
    have fAdd : Q[q + 18 + 16 + 2 * 1]? = some (.add 10 10 1) := by
      have := hq 36 (by rw [loopA_len2]; omega)
      rw [loopA_2, gr (j := 34) (by simp), gr (j := 18) (by rw [outOne_len]),
        gr (j := 0) (by rw [outOne_len])] at this
      rwa [show q + 18 + 16 + 2 * 1 = q + 36 by omega]
    have fJm : Q[q + 18 + 16 + 2 * 1 + 1]? = some (.jmp q) := by
      have := hq 37 (by rw [loopA_len2]; omega)
      rw [loopA_2, gr (j := 35) (by simp), gr (j := 19) (by rw [outOne_len]),
        gr (j := 1) (by rw [outOne_len])] at this
      rwa [show q + 18 + 16 + 2 * 1 + 1 = q + 37 by omega]
    have hv := hval (2 * I + 0) (by omega)
    have hx : m (S + 2 * I + 0) = val (2 * I + 0) := by
      rw [hA _ (by omega) (by omega) (by omega) (by omega) (by omega), show S + 2 * I + 0 = S + (2 * I + 0) by omega,
        hv.1]
    obtain ⟨t0, ht0, ⟨pc0, M0⟩, hr0, hp0, hv0, hf0⟩ := blk_run (w := w) (W := W) 2 0 (q + 2) hB ⟨q + 2, m⟩ rfl
      I N S B (val (2 * I + 0)) h10 r12 r1 r3 r6 r13 hx hv.2 hW1 hB16 (by omega) (by omega) (by omega)
      (by omega) hww
    simp only at hp0 hv0 hf0; subst hp0
    have hd0 := dst_ge hB16 (I + 1 + 0 * N)
    have hl0 := dst_lt (B := B) (a := I + 1 + 0 * N) (by omega)
    have hv1 := hval (2 * I + 1) (by omega)
    have hx1 : M0 (S + 2 * I + 1) = val (2 * I + 1) := by
      rw [hf0 _ (by omega) (by omega) (by omega) (by omega), hA _ (by omega) (by omega) (by omega) (by omega) (by omega),
        show S + 2 * I + 1 = S + (2 * I + 1) by omega, hv1.1]
    obtain ⟨t1, ht1, ⟨pc1, M1⟩, hr1, hp1, hv1', hf1⟩ := blk_run (w := w) (W := W) 2 1 (q + 18) hB'
      ⟨q + 2 + 16 + 2 * 0, M0⟩ (by show q + 2 + 16 + 2 * 0 = q + 18; omega) I N S B (val (2 * I + 1))
      (by simp only; rw [hf0 10 (by decide) (by decide) (by decide) (by omega), h10])
      (by simp only; rw [hf0 12 (by decide) (by decide) (by decide) (by omega), r12])
      (by simp only; rw [hf0 1 (by decide) (by decide) (by decide) (by omega), r1])
      (by simp only; rw [hf0 3 (by decide) (by decide) (by decide) (by omega), r3])
      (by simp only; rw [hf0 6 (by decide) (by decide) (by decide) (by omega), r6])
      (by simp only; rw [hf0 13 (by decide) (by decide) (by decide) (by omega), r13])
      hx1 hv1.2 hW1 hB16 (by omega) (by omega) (by omega) (by omega) hww
    simp only at hp1 hv1' hf1; subst hp1
    have hd1 := dst_ge hB16 (I + 1 + 1 * N)
    have hl1 := dst_lt (B := B) (a := I + 1 + 1 * N) (by omega)
    have e10 : M1 10 = I := by
      rw [hf1 10 (by decide) (by decide) (by decide) (by omega), hf0 10 (by decide) (by decide) (by decide) (by omega), h10]
    have e1 : M1 1 = 1 := by
      rw [hf1 1 (by decide) (by decide) (by decide) (by omega), hf0 1 (by decide) (by decide) (by decide) (by omega), r1]
    set M2 := Function.update M1 10 (I + 1) with hM2
    refine ⟨t0 + (t1 + (0 + 1 + 1)) + 1, by omega, ⟨q, M2⟩, ?_, rfl, by simp [M2], ?_, ?_⟩
    · have hrest := s_add (c := ⟨q + 18 + 16 + 2 * 1, M1⟩) fAdd (m' := M2)
        (by simp only [M2]; rw [e10, e1, wa (by omega)]) (s_jmp fJm (Reach.refl (w := w) (P := Q) _))
      exact s_jlt_t (c := ⟨q, m⟩) fJ (by simp only; rw [h10, r12]; exact hI)
        (reach_trans hr0 (reach_trans hr1 hrest))
    · intro u hu8 hu9 hu10 hu15 hno
      simp only [M2]
      rw [Function.update_of_ne hu10, hf1 u hu8 hu9 hu15 (by omega), hf0 u hu8 hu9 hu15 (by omega),
        hA u hu8 hu9 hu10 hu15 hno]
    · intro I' hI' r hr
      have hd2 := dst_ge hB16 (I' + 1 + r * N)
      simp only [M2]
      rw [Function.update_of_ne (by omega)]
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · by_cases hII : I' = I
        · subst hII
          rw [hf1 _ (by omega) (by omega) (by omega) (dst_ne (by omega) (by omega) (by omega))]; exact hv0
        · rw [hf1 _ (by omega) (by omega) (by omega) (dst_ne (by omega) (by omega) (by omega)),
            hf0 _ (by omega) (by omega) (by omega) (dst_ne (by omega) (by omega) (by omega)),
            hO I' (by omega) 0 (by omega)]
      · by_cases hII : I' = I
        · subst hII; exact hv1'
        · rw [hf1 _ (by omega) (by omega) (by omega) (dst_ne (by omega) (by omega) (by omega)),
            hf0 _ (by omega) (by omega) (by omega) (dst_ne (by omega) (by omega) (by omega)),
            hO I' (by omega) 1 (by omega)]

theorem out_loop {w W : ℕ} {Q : List Instr} (g q N S B : ℕ) (Base val : ℕ → ℕ) (hg : g = 1 ∨ g = 2)
    (hq : ∀ k < (loopA g q).length, Q[q + k]? = (loopA g q)[k]?)
    (hBN : 2 * N + 1 < B) (hB16 : 16 ≤ B) (hSB : B + 16 ≤ S) (hSw : S + 2 * N < 2 ^ w)
    (hBw : B + 3 * N + 16 < 2 ^ w) (hww : 2 ^ W + 2 ^ W ≤ 2 ^ w) (hW1 : 1 ≤ W)
    (hB1 : Base 1 = 1) (hB3 : Base 3 = 2 ^ W) (hB6 : Base 6 = S) (hB12 : Base 12 = N) (hB13 : Base 13 = B)
    (hval : ∀ k < g * N, Base (S + k) = val k ∧ val k < 2 ^ W) :
    ∀ k (c : State) (I : ℕ), I + k = N → c.pc = q → c.mem 10 = I →
      (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → ¬ (16 ≤ u ∧ u < B + 16) → c.mem u = Base u) →
      (∀ I' < I, ∀ r < g, c.mem (dst B (I' + 1 + r * N)) = sxv w W (val (g * I' + r))) →
      ∃ t ≤ 33 * k + 2, ∃ d, Reach w Q c t d ∧ d.pc = q + (loopA g q).length ∧
        (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → ¬ (16 ≤ u ∧ u < B + 16) → d.mem u = Base u) ∧
        ∀ I' < N, ∀ r < g, d.mem (dst B (I' + 1 + r * N)) = sxv w W (val (g * I' + r)) := by
  intro k
  induction k with
  | zero =>
    intro c I hI hc h10 hA hO
    obtain ⟨pc, m⟩ := c
    simp only at hc h10 hA hO ⊢; subst pc
    have r12 : m 12 = N := by rw [hA 12 (by decide) (by decide) (by decide) (by decide) (by omega), hB12]
    obtain rfl : I = N := by omega
    rcases hg with rfl | rfl
    · have fJ : Q[q]? = some (.jlt 10 12 (q + 2)) := by
        have := hq 0 (by rw [loopA_len1]; omega); rw [loopA_1] at this; simpa using this
      have fJm : Q[q + 1]? = some (.jmp (q + 20)) := by
        have := hq 1 (by rw [loopA_len1]; omega); rw [loopA_1] at this; simpa using this
      exact ⟨2, by omega, _, s_jlt_f fJ (by simp only; omega) (s_jmp fJm (Reach.refl _)),
        by rw [loopA_len1], hA, hO⟩
    · have fJ : Q[q]? = some (.jlt 10 12 (q + 2)) := by
        have := hq 0 (by rw [loopA_len2]; omega); rw [loopA_2] at this; simpa using this
      have fJm : Q[q + 1]? = some (.jmp (q + 38)) := by
        have := hq 1 (by rw [loopA_len2]; omega); rw [loopA_2] at this; simpa using this
      exact ⟨2, by omega, _, s_jlt_f fJ (by simp only; omega) (s_jmp fJm (Reach.refl _)),
        by rw [loopA_len2], hA, hO⟩
  | succ k ih =>
    intro c I hI hc h10 hA hO
    obtain ⟨t1, ht1, d1, hr1, hp1, h101, hA1, hO1⟩ := out_iter (w := w) (W := W) g q N S B Base val hg hq hBN hB16
      hSB hSw hBw hww hW1 hB1 hB3 hB6 hB12 hB13 hval c I hc (by omega) h10 hA hO
    obtain ⟨t2, ht2, d, hr2, hp2, hA2, hO2⟩ := ih d1 (I + 1) (by omega) hp1 h101 hA1 hO1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hA2, hO2⟩

/-! unstage -/

def FMu : List Instr := (List.range 15).flatMap fun k => [Instr.const (15 - k) (15 - k), .add (15 - k) (15 - k) 0,
    .load (15 - k) (15 - k)]

theorem unstage_eq : unstage = [Instr.add 0 13 14] ++ (FMu ++ [Instr.halt]) := by
  simp [unstage, FMu]

theorem fmu_len : FMu.length = 45 := by simp [FMu]

theorem fmu_trip {k : ℕ} (hk : k < 15) : FMu[3 * k]? = some (.const (15 - k) (15 - k)) ∧
    FMu[3 * k + 1]? = some (.add (15 - k) (15 - k) 0) ∧ FMu[3 * k + 2]? = some (.load (15 - k) (15 - k)) := by
  interval_cases k <;> exact ⟨rfl, rfl, rfl⟩

theorem us_trip {k : ℕ} (hk : k < 15) : unstage[1 + 3 * k]? = some (.const (15 - k) (15 - k)) ∧
    unstage[1 + 3 * k + 1]? = some (.add (15 - k) (15 - k) 0) ∧
    unstage[1 + 3 * k + 2]? = some (.load (15 - k) (15 - k)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [unstage_eq]
  · rw [gr (j := 3 * k) (by simp <;> omega), gl (by rw [fmu_len]; omega)]; exact (fmu_trip hk).1
  · rw [gr (j := 3 * k + 1) (by simp <;> omega), gl (by rw [fmu_len]; omega)]; exact (fmu_trip hk).2.1
  · rw [gr (j := 3 * k + 2) (by simp <;> omega), gl (by rw [fmu_len]; omega)]; exact (fmu_trip hk).2.2

theorem us_halt : unstage[46]? = some .halt := by
  rw [unstage_eq, gr (j := 45) (by simp), gr (j := 0) (by rw [fmu_len])]; rfl

theorem unstage_loop {w : ℕ} {Q : List Instr} (U B : ℕ) (M : ℕ → ℕ) (hU : ∀ k < 47, Q[U + k]? = unstage[k]?)
    (hB : 16 ≤ B) (hBw : B + 16 < 2 ^ w) :
    ∀ j k (c : State), k + j = 15 → c.pc = U + 1 + 3 * k →
      (∀ u, c.mem u = if u = 0 then B else if 16 - k ≤ u ∧ u ≤ 15 then wrap w (M (u + B)) else M u) →
      ∃ d, Reach w Q c (3 * j) d ∧ d.pc = U + 46 ∧
        ∀ u, d.mem u = if u = 0 then B else if 1 ≤ u ∧ u ≤ 15 then wrap w (M (u + B)) else M u := by
  intro j
  induction j with
  | zero =>
    intro k c hk hc hm
    obtain rfl : k = 15 := by omega
    exact ⟨c, Reach.refl c, by omega, hm⟩
  | succ j ih =>
    intro k c hk hc hm
    obtain ⟨pc, m⟩ := c
    simp only at hc hm; subst pc
    have hk15 : k < 15 := by omega
    obtain ⟨u1, u2, u3⟩ := us_trip hk15
    have f1 : Q[U + 1 + 3 * k]? = some (.const (15 - k) (15 - k)) := by
      rw [show U + 1 + 3 * k = U + (1 + 3 * k) by omega, hU _ (by omega), u1]
    have f2 : Q[U + 1 + 3 * k + 1]? = some (.add (15 - k) (15 - k) 0) := by
      rw [show U + 1 + 3 * k + 1 = U + (1 + 3 * k + 1) by omega, hU _ (by omega), u2]
    have f3 : Q[U + 1 + 3 * k + 1 + 1]? = some (.load (15 - k) (15 - k)) := by
      rw [show U + 1 + 3 * k + 1 + 1 = U + (1 + 3 * k + 2) by omega, hU _ (by omega), u3]
    set rr := 15 - k with hrr
    have m0 : m 0 = B := by rw [hm 0, if_pos rfl]
    have mb : m (rr + B) = M (rr + B) := by rw [hm, if_neg (by omega), if_neg (by omega)]
    obtain ⟨d, hd, hdp, hdm⟩ := ih (k + 1) ⟨U + 1 + 3 * k + 1 + 1 + 1, Function.update m rr (wrap w (M (rr + B)))⟩
      (by omega) (by show U + 1 + 3 * k + 1 + 1 + 1 = U + 1 + 3 * (k + 1); omega) (by
        intro u
        simp only [Function.update_apply]
        by_cases hu : u = rr
        · rw [if_pos hu, if_neg (by omega), if_pos (by omega), hu]
        · rw [if_neg hu, hm u]
          by_cases h0 : u = 0
          · rw [if_pos h0, if_pos h0]
          · rw [if_neg h0, if_neg h0]
            by_cases h1 : 16 - k ≤ u ∧ u ≤ 15
            · rw [if_pos h1, if_pos (by omega)]
            · rw [if_neg h1, if_neg (by omega)])
    refine ⟨d, ?_, hdp, hdm⟩
    rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by ring]
    refine s_const f1 (m' := Function.update m rr rr) (by simp only; rw [wa (by omega)]) ?_
    refine s_add f2 (m' := Function.update m rr (rr + B)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by omega), m0, wa (by omega),
        Function.update_idem]) ?_
    refine s_load f3 (m' := Function.update m rr (wrap w (M (rr + B)))) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by omega), mb, Function.update_idem]) ?_
    exact hd

theorem unstage_run {w : ℕ} {Q : List Instr} (U B : ℕ) (hU : ∀ k < 47, Q[U + k]? = unstage[k]?)
    (c : State) (hc : c.pc = U) (h13 : c.mem 13 = B) (h14 : c.mem 14 = 0) (hB : 16 ≤ B) (hBw : B + 16 < 2 ^ w) :
    ∃ d, Reach w Q c 46 d ∧ Halted w Q d ∧ (∀ u, 16 ≤ u → d.mem u = c.mem u) ∧
      ∀ r, 1 ≤ r → r ≤ 15 → d.mem r = wrap w (c.mem (r + B)) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h13 h14 ⊢; subst pc
  have f0 : Q[U]? = some (.add 0 13 14) := (hU 0 (by norm_num)).trans rfl
  obtain ⟨d, hd, hdp, hdm⟩ := unstage_loop (w := w) (Q := Q) U B m hU hB hBw 15 0
    ⟨U + 1, Function.update m 0 B⟩ (by omega) (by simp) (by
      intro u
      simp only [Function.update_apply]
      by_cases h0 : u = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, if_neg (by omega)])
  refine ⟨d, ?_, step_halt ?_, ?_, ?_⟩
  · exact s_add f0 (by simp only; rw [h13, h14, Nat.add_zero, wa (by omega)]) hd
  · rw [hdp, hU 46 (by norm_num), us_halt]
  · intro u hu; rw [hdm u, if_neg (by omega), if_neg (by omega)]
  · intro r h1 h15; rw [hdm r, if_neg (by omega), if_pos ⟨h1, h15⟩]

/-! ## Values -/

theorem sx_enc {W : ℕ} (hW : 1 ≤ W) (b : BitVec W) :
    (if b.toNat < 2 ^ (W - 1) then b.toNat else b.toNat + 2 ^ (2 * W) - 2 ^ W) = enc (2 * W) b.toInt := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hPP : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have hlt := b.isLt
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hPP2 : 2 ^ W + 2 ^ W ≤ 2 ^ (2 * W) := by rw [hPP]; nlinarith
  rw [BitVec.toInt_eq_toNat_cond]
  unfold enc
  have hc : ((2 : ℤ) ^ (2 * W)) = ((2 ^ (2 * W) : ℕ) : ℤ) := by push_cast; rfl
  rw [hc]
  generalize b.toNat = t at *
  generalize 2 ^ (2 * W) = PP at *
  generalize 2 ^ (W - 1) = h at *
  generalize 2 ^ W = P at *
  subst hP
  by_cases ht : t < h
  · rw [if_pos ht, if_pos (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; simp
  · rw [if_neg ht, if_neg (by omega)]
    have e1 : ((t : ℤ) - ((2 * h : ℕ) : ℤ)) % (PP : ℤ) = (t : ℤ) - ((2 * h : ℕ) : ℤ) + PP := by
      rw [← Int.add_mul_emod_self_left ((t : ℤ) - ((2 * h : ℕ) : ℤ)) (PP : ℤ) 1, Int.mul_one,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e1]; omega

theorem enc_mod (W : ℕ) (x : ℤ) : enc (2 * W) x % 2 ^ W = (BitVec.ofInt W x).toNat := by
  rw [BitVec.toNat_ofInt]
  unfold enc
  have hd : (2 : ℤ) ^ W ∣ (2 : ℤ) ^ (2 * W) := pow_dvd_pow 2 (by omega)
  have key : (x % (2 : ℤ) ^ (2 * W)) % (2 : ℤ) ^ W = x % (2 : ℤ) ^ W := Int.emod_emod_of_dvd x hd
  have h1 : 0 ≤ x % (2 : ℤ) ^ (2 * W) := Int.emod_nonneg _ (by positivity)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h1
  have hc : (((2 ^ W : ℕ)) : ℤ) = (2 : ℤ) ^ W := by push_cast; rfl
  rw [hc, ← key, hk]
  have : ((k : ℤ) % (2 : ℤ) ^ W) = ((k % 2 ^ W : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.toNat_natCast, Int.toNat_natCast]

theorem toInt_small {W u : ℕ} (hW : 1 ≤ W) (h : u < 2 ^ (W - 1)) : (BitVec.ofNat W u).toInt = u := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem inv_of (W n L : ℕ) (hW : 1 ≤ W) (hL : n + L < 2 ^ (W - 1)) (inp : List ℤ) (hlen : inp.length = L)
    (g : ℕ → ℤ) (hinp : ∀ i < L, inp.getD i 0 = g i) (mem : ℕ → ℕ)
    (hm : ∀ u < 2 ^ W, mem (2 ^ W + u) =
      if u = 0 then n else if u ≤ L then (BitVec.ofInt W (g (u - 1))).toNat else 0) :
    Inv W (EndStatement.loadWords W ((n : ℤ) :: inp)) mem := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  intro u hu
  rw [hm u hu, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  unfold EndStatement.loadWords
  by_cases hs : 2 * u < 2 ^ W
  · have hn : ¬ ((u : ℤ) < 0) := by omega
    rw [if_pos hs, if_neg hn, Int.toNat_natCast]
    rcases u with _ | j
    · rw [if_pos rfl, List.getD_cons_zero, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · have h0 : j + 1 ≠ 0 := by omega
      rw [List.getD_cons_succ, if_neg h0]
      by_cases hj : j + 1 ≤ L
      · rw [if_pos hj, hinp j (by omega)]; simp
      · rw [if_neg hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp
  · have hneg : ((u : ℤ) - ((2 ^ W : ℕ) : ℤ)) < 0 := by omega
    rw [if_neg hs, if_pos hneg, if_neg (show u ≠ 0 by omega), if_neg (show ¬ u ≤ L by omega)]
    simp

theorem fix_region (sh : Shape) (W n : ℕ) (hW : 1 ≤ W) (hf : sh.fix = true) (hL : sh.L n = 2 * (n * n))
    (G FX : ℕ → ℤ)
    (hFX : ∀ i, FX i = if sh.fix = true ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧ G (i - n * n) = 0 then 0 else G i)
    (hpres : ∀ i < n * n, G i = 0 ∨ G i = 1) (R : ℕ → ℕ) (u : ℕ)
    (hR : ∀ u', u' ≤ u → R u' = if u' = 0 then n else if u' ≤ sh.L n then (BitVec.ofInt W (G (u' - 1))).toNat
      else 0) :
    (if n * n + 1 ≤ u ∧ u < 2 * (n * n) + 1 ∧ R (u - n * n) = 0 then 0 else R u) =
      if u = 0 then n else if u ≤ sh.L n then (BitVec.ofInt W (FX (u - 1))).toNat else 0 := by
  have h1W : (BitVec.ofInt W 1).toNat = 1 := by
    rw [BitVec.toNat_ofInt]
    have : (1 : ℤ) % ((2 ^ W : ℕ) : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by
      have : 2 ≤ 2 ^ W := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
      omega)
    rw [this]; rfl
  by_cases hr : n * n + 1 ≤ u ∧ u < 2 * (n * n) + 1
  · have hu0 : u ≠ 0 := by omega
    have hle : u ≤ sh.L n := by omega
    have hRN : R (u - n * n) = (BitVec.ofInt W (G (u - 1 - n * n))).toNat := by
      rw [hR _ (by omega), if_neg (by omega), if_pos (by omega)]
      congr 3; omega
    have hRu : R u = (BitVec.ofInt W (G (u - 1))).toNat := by
      rw [hR u le_rfl, if_neg hu0, if_pos hle]
    rw [hRN, hRu, if_neg hu0, if_pos hle]
    rcases hpres (u - 1 - n * n) (by omega) with h0 | h1
    · rw [h0, if_pos ⟨hr.1, hr.2, by simp⟩]
      rw [hFX, if_pos ⟨hf, by omega, by omega, h0⟩]; simp
    · rw [h1, h1W, if_neg (fun h => by omega)]
      rw [hFX, if_neg (fun h => by rw [h.2.2.2] at h1; exact absurd h1 (by norm_num))]
  · rw [if_neg (fun h => hr ⟨h.1, h.2.1⟩), hR u le_rfl]
    split_ifs with h0 h2
    · rfl
    · rw [hFX, if_neg (fun h => hr ⟨by omega, by omega⟩)]
    · rfl

theorem init_zero (w n L : ℕ) (f : Fin L → ℤ) (h : n < 2 ^ w) : initMem w n L f 0 = n := by
  show (if (0 : ℕ) = 0 then wrap w n else if h : 0 - 1 < L then enc w (f ⟨0 - 1, h⟩) else 0) = n
  rw [if_pos rfl]; exact wa h

theorem init_succ (w n L : ℕ) (f : Fin L → ℤ) (i : ℕ) (hi : i < L) :
    initMem w n L f (i + 1) = enc w (f ⟨i, hi⟩) := by
  show (if i + 1 = 0 then wrap w n else if h : i + 1 - 1 < L then enc w (f ⟨i + 1 - 1, h⟩) else 0) = _
  rw [if_neg (by omega), dif_pos (by omega)] <;> rfl

theorem init_big (w n L : ℕ) (f : Fin L → ℤ) (u : ℕ) (hu : L < u) : initMem w n L f u = 0 := by
  show (if u = 0 then wrap w n else if h : u - 1 < L then enc w (f ⟨u - 1, h⟩) else 0) = 0
  rw [if_neg (by omega), dif_neg (by omega)]

theorem tgt_zero' (S np : ℕ) : tgt S np 0 = S := by unfold tgt; split_ifs <;> omega

def tailA : List Instr :=
  [Instr.add 6 6 3, .add 6 6 1, .mul 12 2 2, .const 15 16, .add 13 13 15, .const 10 0]

theorem preA_eq (sh : Shape) : preA sh = [Instr.halt, .halt, .halt, .const 6 sh.α] ++
    (List.replicate sh.e (Instr.mul 6 6 2) ++ tailA) := by
  simp [preA, tailA, List.append_assoc]

theorem pa_c (sh : Shape) : (preA sh)[3]? = some (.const 6 sh.α) := by rw [preA_eq]; rfl

theorem pa_m (sh : Shape) {i : ℕ} (hi : i < sh.e) : (preA sh)[4 + i]? = some (.mul 6 6 2) := by
  rw [preA_eq, gr (j := i) (by simp <;> omega), gl (by simp; omega)]; simp [hi]

theorem pa_t (sh : Shape) (k : ℕ) : (preA sh)[4 + sh.e + k]? = tailA[k]? := by
  rw [preA_eq, gr (j := sh.e + k) (by simp <;> omega), gr (j := k) (by simp)]

theorem exit_out (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n A g : ℕ) (hout : sh.out = some g)
    (hg : g = 1 ∨ g = 2) (hW1 : 1 ≤ W) (hn : 1 ≤ n)
    (hsz : A + 32 + sh.L n + g * (n * n) < 2 ^ (W - 1)) (hAN : 2 * (n * n) + 1 < A) (hαL : sh.α ≤ sh.L n)
    (v : Bool) (m' : ℤ → BitVec W) (d : State) (hp : d.pc = S sh c' + 17 * P.length + (if v then 3 else 0))
    (hR : Regs W n A d.mem) (hI : Inv W m' d.mem) :
    ∃ t ≤ 70 + sh.e + 33 * (n * n), ∃ d', Reach (2 * W) (prog sh c' P) d t d' ∧
      Halted (2 * W) (prog sh c' P) d' ∧ OutOK sh W n v m' d'.mem := by
  obtain ⟨E, hE⟩ : ∃ E, E = S sh c' + 17 * P.length := ⟨_, rfl⟩
  rw [← hE] at hp
  have ex : ∀ k, (prog sh c' P)[E + k]? = (exits sh E)[k]? := fun k => by rw [hE]; exact prog_exits sh c' P k
  have exs := exits_some sh E g hout
  rw [preA_len] at exs
  obtain ⟨pc, m⟩ := d
  simp only at hp; subst hp
  obtain ⟨r1, r2, r3, r4, r5, r13, r14⟩ := hR
  simp only at r1 r2 r3 r4 r5 r13 r14 hI
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hPP : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW1
  have hww : 2 ^ W + 2 ^ W ≤ 2 ^ (2 * W) := by rw [hPP]; nlinarith
  have hN1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hgN : n * n ≤ g * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
  have hgN2 : g * (n * n) ≤ 2 * (n * n) := Nat.mul_le_mul_right _ (by omega)
  cases v
  · refine ⟨0, by omega, _, Reach.refl _, step_halt ?_, ?_⟩
    · simp only [if_false, Bool.false_eq_true, Nat.add_zero]
      have := ex 0; rw [exs] at this; simpa [preA] using this
    · unfold OutOK; rw [hout]; intro h; cases h
  · simp only [if_true]
    set L := sh.L n with hL
    set N := n * n with hNd
    set H := 2 ^ W with hH
    set w := 2 * W with hw
    have x3 : (prog sh c' P)[E + 3]? = some (.const 6 sh.α) := by
      rw [ex, exs, gl (by rw [preA_len]; omega), pa_c]
    have xm : ∀ i < sh.e, (prog sh c' P)[E + 3 + 1 + i]? = some (.mul 6 6 2) := fun i hi => by
      rw [show E + 3 + 1 + i = E + (4 + i) by omega, ex, exs, gl (by simp [preA_len]; omega), pa_m sh hi]
    have xt : ∀ k < 6, (prog sh c' P)[E + 3 + 1 + sh.e + k]? = tailA[k]? := fun k hk => by
      rw [show E + 3 + 1 + sh.e + k = E + (4 + sh.e + k) by omega, ex, exs,
        gl (by simp [preA_len]; omega), pa_t]
    have t0 : (prog sh c' P)[E + 3 + 1 + sh.e]? = some (.add 6 6 3) := (xt 0 (by omega)).trans rfl
    have t1 : (prog sh c' P)[E + 3 + 1 + sh.e + 1]? = some (.add 6 6 1) := (xt 1 (by omega)).trans rfl
    have t2 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1]? = some (.mul 12 2 2) := (xt 2 (by omega)).trans rfl
    have t3 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1]? = some (.const 15 16) := (xt 3 (by omega)).trans rfl
    have t4 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1 + 1]? = some (.add 13 13 15) :=
      (xt 4 (by omega)).trans rfl
    have t5 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1]? = some (.const 10 0) :=
      (xt 5 (by omega)).trans rfl
    have hq : ∀ k < (loopA g (E + (sh.e + 10))).length,
        (prog sh c' P)[(E + (sh.e + 10)) + k]? = (loopA g (E + (sh.e + 10)))[k]? := fun k hk => by
      rw [show E + (sh.e + 10) + k = E + ((preA sh).length + k) by rw [preA_len]; omega, ex, exs,
        gr (j := k) rfl, gl hk]
    have hαw : sh.α < 2 ^ w := by omega
    -- the straight part before the loop
    obtain ⟨⟨pd, D⟩, hr2, hp2, hD⟩ := mul_rep (w := w) (Q := prog sh c' P) (r := 6) (s := 2) (by decide) n sh.e
      (E + 3 + 1) sh.α ⟨E + 3 + 1, Function.update m 6 sh.α⟩ rfl (by simp [r2])
      (by simp [Nat.mod_eq_of_lt hαw]) xm
    simp only at hp2 hD; subst hp2 hD
    have hLw : sh.α * n ^ sh.e % 2 ^ w = L := by
      rw [hL, Shape.L]; exact Nat.mod_eq_of_lt (by rw [← Shape.L]; omega)
    rw [hLw, Function.update_idem] at hr2
    set M2 := Function.update m 6 (L + H + 1) with hM2
    set M3 := Function.update M2 12 N with hM3
    set M4 := Function.update M3 15 16 with hM4
    set M5 := Function.update M4 13 (A + 16) with hM5
    set M6 := Function.update M5 10 0 with hM6
    have e13 : M4 13 = A := by simp [M4, M3, M2, r13]
    have e15 : M4 15 = 16 := by simp [M4]
    have hst : Reach w (prog sh c' P) ⟨E + 3 + 1 + sh.e, Function.update m 6 L⟩ 6
        ⟨E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1, M6⟩ := by
      refine s_add t0 (m' := Function.update m 6 (L + H)) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), r3, wa (by omega),
          Function.update_idem]) ?_
      refine s_add t1 (m' := M2) (by
        simp only [M2]; rw [Function.update_self, Function.update_of_ne (by decide), r1, wa (by omega),
          Function.update_idem]) ?_
      refine s_mul t2 (m' := M3) (by
        simp only [M3, M2]; rw [Function.update_of_ne (by decide), r2, wa (by omega)]) ?_
      refine s_const t3 (m' := M4) (by simp only [M4]; rw [wa (by omega)]) ?_
      refine s_add t4 (m' := M5) (by simp only [M5]; rw [e13, e15, wa (by omega)]) ?_
      refine s_const t5 (m' := M6) (by simp only [M6]; rw [wa (by omega)]) ?_
      exact Reach.refl _
    have hpre := reach_trans hr2 hst
    have hpre' := s_const (c := ⟨E + 3, m⟩) x3 (m' := Function.update m 6 sh.α)
      (by simp only; rw [wa hαw]) hpre
    -- the loop
    have M6v : ∀ u, u ≠ 6 → u ≠ 10 → u ≠ 12 → u ≠ 13 → u ≠ 15 → M6 u = m u := fun u a b c e f => by
      simp [M6, M5, M4, M3, M2, a, b, c, e, f]
    set S' := L + H + 1 with hS'
    have hval : ∀ k < g * N, M6 (S' + k) = (m' ((1 + L + k : ℕ) : ℤ)).toNat ∧
        (m' ((1 + L + k : ℕ) : ℤ)).toNat < 2 ^ W := by
      intro k hk
      refine ⟨?_, (m' _).isLt⟩
      rw [M6v _ (by omega) (by omega) (by omega) (by omega) (by omega),
        show S' + k = H + (1 + L + k) by omega, hI (1 + L + k) (by omega), toInt_small hW1 (by omega)]
    obtain ⟨t, ht, d, hr, hpd, hA, hO⟩ := out_loop (w := w) (W := W) (Q := prog sh c' P) g (E + (sh.e + 10)) N S'
      (A + 16) M6 (fun k => (m' ((1 + L + k : ℕ) : ℤ)).toNat) hg hq (by omega) (by omega) (by omega) (by omega)
      (by omega) hww hW1
      (by rw [M6v 1 (by decide) (by decide) (by decide) (by decide) (by decide), r1])
      (by rw [M6v 3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
      (by simp [M6, M5, M4, M3, M2, S'])
      (by simp [M6, M5, M4, M3])
      (by simp [M6, M5])
      hval N ⟨E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1, M6⟩ 0 (by omega)
      (by show E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1 = E + (sh.e + 10); omega) (by simp [M6])
      (fun u _ _ _ _ _ => rfl) (fun I' hI' => absurd hI' (by omega))
    -- unstage
    have hU : ∀ k < 47, (prog sh c' P)[d.pc + k]? = unstage[k]? := fun k hk => by
      rw [hpd, show E + (sh.e + 10) + (loopA g (E + (sh.e + 10))).length + k =
        E + ((preA sh).length + ((loopA g (E + (sh.e + 10))).length + k)) by rw [preA_len]; omega, ex, exs,
        gr (j := (loopA g (E + (sh.e + 10))).length + k) rfl, gr (j := k) rfl]
    have hd13 : d.mem 13 = A + 16 := by
      rw [hA 13 (by decide) (by decide) (by decide) (by decide) (by omega)]; simp [M6, M5]
    have hd14 : d.mem 14 = 0 := by
      rw [hA 14 (by decide) (by decide) (by decide) (by decide) (by omega),
        M6v 14 (by decide) (by decide) (by decide) (by decide) (by decide), r14]
    obtain ⟨d', hr', hh', hf', hs'⟩ := unstage_run (w := w) (Q := prog sh c' P) d.pc (A + 16) hU d rfl hd13 hd14
      (by omega) (by omega)
    refine ⟨sh.e + 6 + 1 + t + 46, by omega, d', reach_trans (reach_trans hpre' hr) hr', hh', ?_⟩
    unfold OutOK; rw [hout]
    intro _ I hI r hr
    have hO' := hO I hI r hr
    rw [show 1 + L + g * I + r = 1 + L + (g * I + r) by ring]
    rw [← sx_enc hW1, show 1 + r * N + I = I + 1 + r * N by ring]
    have hsx : sxv w W (m' ((1 + L + (g * I + r) : ℕ) : ℤ)).toNat < 2 ^ w :=
      sxv_lt (m' _).isLt (by omega)
    by_cases ha : I + 1 + r * N < 16
    · have hdst : dst (A + 16) (I + 1 + r * N) = I + 1 + r * N + (A + 16) := by unfold dst; rw [if_pos ha]
      rw [hs' _ (by omega) (by omega), ← hdst, hO', wa hsx]; rfl
    · have hdst : dst (A + 16) (I + 1 + r * N) = I + 1 + r * N := by unfold dst; rw [if_neg ha]
      rw [hf' _ (by omega), ← hdst, hO']; rfl

end Fr

open Reader3SA

theorem zero (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) (he : 1 ≤ sh.e)
    (f : Fin (sh.L 0) → ℤ) :
    ∃ t, Halted w (prog sh c' P) (run w (prog sh c' P) t ⟨0, initMem w 0 (sh.L 0) f⟩) ∧
      (run w (prog sh c' P) t ⟨0, initMem w 0 (sh.L 0) f⟩).mem 0 = 0 := by
  have hL : sh.L 0 = 0 := by unfold Shape.L; rw [zero_pow (by omega), Nat.mul_zero]
  set X := initMem w 0 (sh.L 0) f with hX
  have hX0 : X 0 = 0 := Fr.init_zero w 0 (sh.L 0) f (Nat.two_pow_pos w)
  have hX1 : X 1 = 0 := Fr.init_big w 0 (sh.L 0) f 1 (by rw [hL]; omega)
  set Q := prog sh c' P with hQ
  have f0 : Q[0]? = some (.mul 0 0 0) := by rw [hQ, Fr.fB sh c' P (by omega), Fr.b_mul]
  have f5 : ∀ k < 5, Q[1 + sh.j + k]? =
      ([Instr.store 0 1, .const 1 0, .jlt 1 0 (sh.j + 5), .jmp (S sh c' + 17 * P.length + 1), .const 1 1] :
        List Instr)[k]? := fun k hk => by rw [hQ, Fr.fB sh c' P (by omega), Fr.b_five _ _ hk]
  have fst : Q[1 + sh.j]? = some (.store 0 1) := by simpa using f5 0 (by omega)
  have fc10 : Q[1 + sh.j + 1]? = some (.const 1 0) := f5 1 (by omega)
  have fjl : Q[1 + sh.j + 1 + 1]? = some (.jlt 1 0 (sh.j + 5)) := f5 2 (by omega)
  have fjm : Q[1 + sh.j + 1 + 1 + 1]? = some (.jmp (S sh c' + 17 * P.length + 1)) := f5 3 (by omega)
  have r1 : Reach w Q ⟨0, X⟩ 1 ⟨1, X⟩ :=
    Fr.s_mul f0 (m' := X) (Fr.upd_self (by simp only; rw [hX0]; simp [wrap])) (Reach.refl _)
  obtain ⟨⟨pc1, M1⟩, hr1, hp1, hm1⟩ := Fr.dbl_rep (w := w) (Q := Q) 0 sh.j 1 0 ⟨1, X⟩ rfl hX0
    (fun i hi => by rw [hQ, Fr.fB sh c' P (by omega), Fr.b_dbl _ _ hi]) (by simp)
  simp only at hp1 hm1; subst hp1 hm1
  rw [Fr.upd_self (show X 0 = 0 * 2 ^ sh.j by rw [hX0, zero_mul])] at hr1
  have r2 : Reach w Q ⟨1 + sh.j, X⟩ 4 ⟨S sh c' + 17 * P.length + 1, X⟩ := by
    refine Fr.s_store fst (m' := X) (by
      simp only; rw [hX0, hX1]; exact Fr.upd_self (by rw [hX0]; simp [wrap])) ?_
    refine Fr.s_const fc10 (m' := X) (by simp only; exact Fr.upd_self (by rw [hX1]; simp [wrap])) ?_
    refine Fr.s_jlt_f fjl (by simp only; rw [hX0, hX1]; omega) ?_
    exact Fr.s_jmp fjm (Reach.refl _)
  have hall := Fr.reach_cast (reach_trans r1 (reach_trans hr1 r2)) (show 1 + (sh.j + 4) = sh.j + 5 by omega)
  refine ⟨sh.j + 5, ?_⟩
  have he' : run w Q (sh.j + 5) ⟨0, X⟩ = ⟨S sh c' + 17 * P.length + 1, X⟩ := reach_run hall 0
  rw [he']
  refine ⟨Fr.step_halt ?_, hX0⟩
  show Q[S sh c' + 17 * P.length + 1]? = some .halt
  rw [hQ, Fr.prog_exits, Fr.exits_halt1]

theorem solve (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hc' : 1 ≤ c')
    (hWdef : W = c' * Nat.clog 2 (n + 2)) (hW : 4 ≤ W) (hN : A4C.NamesOK W P) (hn : 1 ≤ n)
    (he : 1 ≤ sh.e ∧ sh.e ≤ 2) (hj : 32 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j)
    (hg : ∀ g, sh.out = some g → 1 ≤ g ∧ g ≤ 2)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n) ∧ sh.out = some 2)
    (hsz : 2 ^ sh.j * (n * n) + 32 + sh.L n + sh.M n < 2 ^ (W - 1))
    (f : Fin (sh.L n) → ℤ)
    (hpres : sh.fix = true → ∀ i (h : i < sh.L n), i < n * n → f ⟨i, h⟩ = 0 ∨ f ⟨i, h⟩ = 1)
    (inp : List ℤ) (hinp : inp.length = sh.L n ∧ ∀ i < sh.L n, inp.getD i 0 = fixF sh n f i)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 17 * t + overhead sh n,
      Halted (2 * W) (prog sh c' P) (run (2 * W) (prog sh c' P) t' ⟨0, initMem (2 * W) n (sh.L n) f⟩) ∧
      OutOK sh W n v m' (run (2 * W) (prog sh c' P) t' ⟨0, initMem (2 * W) n (sh.L n) f⟩).mem := by
  obtain ⟨hinpl, hinpv⟩ := hinp
  -- sizes
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hPP : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have hN1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hjA : 32 * (n * n) ≤ 2 ^ sh.j * (n * n) := Nat.mul_le_mul_right _ hj.1
  have hne : n ^ sh.e ≤ n * n := by
    calc n ^ sh.e ≤ n ^ 2 := Nat.pow_le_pow_right hn he.2
      _ = n * n := sq n
  have hLA : sh.L n + 2 * (n * n) ≤ 2 ^ sh.j * (n * n) := by
    have h1 : sh.L n ≤ sh.α * (n * n) := by unfold Shape.L; exact Nat.mul_le_mul_left _ hne
    have h2 : (sh.α + 2) * (n * n) ≤ 2 ^ sh.j * (n * n) := Nat.mul_le_mul_right _ hj.2
    nlinarith
  have hαL : sh.α ≤ sh.L n := by
    unfold Shape.L; exact Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < n) _)
  have hnN : n ≤ n * n := Nat.le_mul_self n
  have hW1 : 1 ≤ W := by omega
  have h2W : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW1
  have hww : 2 ^ W + 2 ^ W ≤ 2 ^ (2 * W) := by rw [hPP]; nlinarith
  have hWw : W ≤ 2 * W := by omega
  have hjn : n * (sh.j + 4) + 2 * sh.j + 40 ≤ 10 * (sh.j + 5) * (n + 1) := by nlinarith
  set A := 2 ^ sh.j * (n * n) with hAdef
  set G : ℕ → ℤ := fun k => if h : k < (sh.L n) then f ⟨k, h⟩ else 0 with hG
  have hGi : ∀ i (hi : i < (sh.L n)), G i = f ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hFX : ∀ i, fixF sh n f i =
      if sh.fix = true ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧ G (i - n * n) = 0 then 0 else G i := fun i => rfl
  set X := initMem (2 * W) n (sh.L n) f with hX
  have hX0 : X 0 = n := Fr.init_zero _ _ _ _ (by omega)
  have hXs : ∀ i < (sh.L n), X (i + 1) = enc (2 * W) (G i) := fun i hi => by
    rw [hX, Fr.init_succ _ _ _ _ i hi, hGi i hi]
  have hXz : ∀ u, (sh.L n) < u → X u = 0 := fun u hu => Fr.init_big _ _ _ _ u hu
  -- bootstrap, n, word size
  obtain ⟨d1, hr1, hp1, h11, h12, h113, h114, hsv, hlow, hhigh⟩ :=
    Fr.boot_run sh c' P (2 * W) n X hX0 (by omega) (by omega)
  rw [← hAdef] at h113 hsv
  obtain ⟨d2, hr2, hp2, h22, hf2⟩ := Fr.recov_run sh c' P (2 * W) n A hAdef (by omega) d1 hp1 h12 h11 h113
  obtain ⟨d3, hr3, hp3, h33, h34, h35, hf3⟩ := Fr.wsize_run (w := 2 * W) (Q := prog sh c' P) c' (2 * sh.j + 43) n W
    hWdef hc' hww hW1 (by omega) (fun k hk => Fr.fW sh c' P hk) d2 hp2
    (by rw [hf2 1 (by decide) (by decide), h11]) h22
  have g3 : ∀ u, 16 ≤ u → d3.mem u = d1.mem u := fun u hu => by
    rw [hf3 u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hf2 u (by omega) (by omega)]
  -- relocation
  obtain ⟨t4, ht4, d4, hr4, hp4, hf4, hreg4⟩ := Fr.reloc_run sh c' P (2 * W) W n A
    (fun i => (BitVec.ofInt W (G i)).toNat) (by omega) (by omega) (by omega) (by omega) hWw (by omega) (by omega)
    d3 (by omega)
    (by rw [hf3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hf2 1 (by decide) (by decide), h11])
    (by rw [hf3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22]) h33 h34
    (by rw [hf3 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hf2 13 (by decide) (by decide), h113])
    (by rw [hf3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hf2 14 (by decide) (by decide), h114])
    (by
      intro i hi
      by_cases hs : i < 15
      · rw [if_pos hs, g3 _ (by omega), hsv i hs, Fr.wwrap hWw, hXs i hi, Fr.enc_mod]
      · rw [if_neg hs, g3 _ (by omega), hlow _ (by omega) (by omega), Nat.add_comm, hXs i hi, Fr.enc_mod])
    (by
      intro u hu
      rw [g3 u (by omega), hhigh u (by omega), hXz u (by omega)])
  have r4 : ∀ u, u < 16 → u ≠ 2 → u ≠ 3 → u ≠ 4 → u ≠ 5 → u ≠ 6 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 →
      u ≠ 12 → u ≠ 15 → d4.mem u = d1.mem u := fun u a b c e f g h i j k l m o => by
    rw [hf4 u a g h i j k l o, hf3 u c e f l m o, hf2 u b m]
  have hr04 := reach_trans (reach_trans (reach_trans hr1 hr2) hr3) hr4
  have hreg4' : ∀ u < 2 ^ W, d4.mem (2 ^ W + u) =
      if u = 0 then n else if u ≤ (sh.L n) then (BitVec.ofInt W (G (u - 1))).toNat else 0 := hreg4
  -- the configuration at the body's start
  obtain ⟨ts, hts, s, hrs, hps, hRs, hIs⟩ : ∃ ts ≤ (sh.j + 37) + (n * (sh.j + 4) + (sh.j + 3)) +
      (11 + 4 * Nat.clog 2 (n + 2)) + (4 + sh.e + (12 * (sh.L n) + 2)) + (if sh.fix then 9 * (n * n) + 4 else 0),
      ∃ s : State, Reach (2 * W) (prog sh c' P) ⟨0, X⟩ ts s ∧ s.pc = S sh c' ∧ Regs W n A s.mem ∧
      Inv W (EndStatement.loadWords W ((n : Int) :: inp)) s.mem := by
    by_cases hf : sh.fix = true
    · obtain ⟨hLf, -⟩ := hfix hf
      obtain ⟨t5, ht5, d5, hr5, hp5, hf5, hreg5⟩ := Fr.fix_run (w := 2 * W) (W := W) (Q := prog sh c' P)
        (2 * sh.j + sh.e + 75) n (fun k hk => Fr.fF sh c' P hf hk) (by omega) (by omega) d4 hp4
        (by rw [r4 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), h11])
        (by rw [hf4 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hf3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22])
        (by rw [hf4 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h33])
        (by rw [r4 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), h114])
        (by
          intro i hi
          rw [show 2 ^ W + i + 1 = 2 ^ W + (i + 1) by omega, hreg4' (i + 1) (by omega), if_neg (by omega),
            if_pos (by omega)]
          have := (BitVec.ofInt W (G (i + 1 - 1))).isLt
          omega)
      refine ⟨_, ?_, d5, reach_trans hr04 hr5, by rw [hp5, Fr.S_eq, if_pos hf], ?_, ?_⟩
      · rw [if_pos hf]; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hf5 1 (by omega) (by decide) (by decide) (by decide) (by decide), r4 1 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), h11]
        · rw [hf5 2 (by omega) (by decide) (by decide) (by decide) (by decide), hf4 2 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hf3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22]
        · rw [hf5 3 (by omega) (by decide) (by decide) (by decide) (by decide), hf4 3 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h33]
        · rw [hf5 4 (by omega) (by decide) (by decide) (by decide) (by decide), hf4 4 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h34]
        · rw [hf5 5 (by omega) (by decide) (by decide) (by decide) (by decide), hf4 5 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h35]
        · rw [hf5 13 (by omega) (by decide) (by decide) (by decide) (by decide), r4 13 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), h113]
        · rw [hf5 14 (by omega) (by decide) (by decide) (by decide) (by decide), r4 14 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), h114]
      · apply Fr.inv_of W n (sh.L n) hW1 (by omega) inp hinpl (fixF sh n f) hinpv
        intro u hu
        rw [hreg5 u hu]
        exact Fr.fix_region sh W n hW1 hf hLf G (fixF sh n f) hFX
          (fun i hi => by
            rw [hGi i (by omega)]; exact hpres hf i (by omega) hi)
          (fun u => d4.mem (2 ^ W + u)) u (fun u' hu' => hreg4' u' (by omega))
    · have hf' : sh.fix = false := by simpa using hf
      refine ⟨_, ?_, d4, hr04, by rw [hp4, Fr.S_eq, if_neg hf, Nat.add_zero], ?_, ?_⟩
      · rw [if_neg hf]; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r4 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), h11]
        · rw [hf4 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hf3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22]
        · rw [hf4 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h33]
        · rw [hf4 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h34]
        · rw [hf4 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h35]
        · rw [r4 13 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), h113]
        · rw [r4 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), h114]
      · apply Fr.inv_of W n (sh.L n) hW1 (by omega) inp hinpl (fixF sh n f) hinpv
        intro u hu
        rw [hreg4' u hu]
        simp [hFX, hf']
  -- the body
  obtain ⟨t1, ht1, d5, hr5, hp5, hR5, hI5⟩ := core sh c' P W n A hW hN t 0 _ v m' hex s
    (by rw [hps, Fr.tgt_zero']) hRs hIs
  have hall := reach_trans hrs hr5
  -- the exits
  have hfinal : ∀ (t2 : ℕ) (d : State), Reach (2 * W) (prog sh c' P) d5 t2 d → Halted (2 * W) (prog sh c' P) d →
      OutOK sh W n v m' d.mem → ts + t1 + t2 ≤ 17 * t + overhead sh n →
      ∃ t' ≤ 17 * t + overhead sh n,
        Halted (2 * W) (prog sh c' P) (run (2 * W) (prog sh c' P) t' ⟨0, X⟩) ∧
        OutOK sh W n v m' (run (2 * W) (prog sh c' P) t' ⟨0, X⟩).mem := by
    intro t2 d hr hst hok hb
    have he' : run (2 * W) (prog sh c' P) (ts + t1 + t2) ⟨0, X⟩ = d := reach_run (reach_trans hall hr) 0
    exact ⟨ts + t1 + t2, hb, by rw [he']; exact hst, by rw [he']; exact hok⟩
  rcases hout : sh.out with _ | g
  · obtain ⟨t2, ht2, d, hr, hst, h0⟩ := Fr.exit_dec sh c' P (2 * W) (by omega) hout v d5 hp5
    refine hfinal t2 d hr hst (by unfold OutOK; rw [hout]; exact h0) ?_
    have hfx : sh.fix = false := by
      cases hfx : sh.fix
      · rfl
      · rw [(hfix hfx).2] at hout; cases hout
    rw [hfx] at hts
    simp only [Bool.false_eq_true, if_false] at hts
    unfold overhead; rw [hfx]; simp only [Bool.false_eq_true, if_false]
    omega
  · have hgg := hg g hout
    have hM : sh.M n = g * (n * n) := by simp [Shape.M, hout]
    have hgN : n * n ≤ g * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨t2, ht2, d, hr, hst, hok⟩ := Fr.exit_out sh c' P W n A g hout (by omega) hW1 hn (by omega) (by omega)
      hαL v m' d5 hp5 hR5 hI5
    refine hfinal t2 d hr hst hok ?_
    unfold overhead
    rw [hM]
    split_ifs at hts ⊢ <;> omega

end A4A

#print axioms A4A.zero
#print axioms A4A.solve
