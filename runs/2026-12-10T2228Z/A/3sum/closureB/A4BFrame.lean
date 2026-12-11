import Closure.A4BCore

/-!
# A4, reader B: setup, body and exits together (writer B2, run 2026-12-10T2228Z)

`zero`: for n = 0 the first instruction jumps to a halt. `solve`: a halting run of Anthropic's program `P`
(`hex`) becomes a halting run of `prog sh c' P` on reader B's word RAM (word size `2W`):
* `boot_run`: cell 0 := A = 2^j n², cells 2 … 15 saved at A … A+13, cell 2 := 1, cell 13 := A, cell 14 := 0;
* `wsize_run`: the bits of n counted (`bits_loop`), cells 3, 4, 5 := 2^W, 2^W − 1, 2^(W−1);
* `reloc_run`: n into reader cell 2^W, the input masked mod 2^W into cells 2^W + 1 … (`copy_loop`);
* `fix_run` (APSP): absent-edge weights set to 0 (`fix_loop`);
  then `Regs` and `Inv` hold at the body's start (`inv_of`, `fix_region`, `nofix_region`);
* `core` (A4BCore) runs the body to an exit;
* `exit_dec` / `exit_out`: cell 0 := verdict, or the output loop (`out_loop`, `blk_run`: one group, with the
  sign extension `sxv`, `sx_enc`) and a halt.

Method: one lemma per instruction kind (`s_const`, `s_op`, …) for one step of `Reach`; the primed forms take the
new memory as an argument; instruction fetches from `fB`, `fW`, `fR`, `fF`, `prog_exits` and `gr` / `gl`.
Uses from the interface only `reach_trans`, `reach_iter` and `core`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace A4B

namespace Fr

open ReaderB3S

theorem gr {α : Type} {l₁ l₂ : List α} {i j : ℕ} (h : i = l₁.length + j) : (l₁ ++ l₂)[i]? = l₂[j]? := by
  subst h; rw [List.getElem?_append_right (by omega)]; simp

theorem gl {α : Type} {l₁ l₂ : List α} {i : ℕ} (h : i < l₁.length) : (l₁ ++ l₂)[i]? = l₁[i]? :=
  List.getElem?_append_left h

section Steps
variable {w : ℕ} {Q : List Instr} {c d : Cfg} {k : ℕ}

theorem s_const {r v : ℕ} (hf : Q[c.pc]? = some (.const r v))
    (h : Reach w Q ⟨c.pc + 1, Function.update c.mem r (v % 2 ^ w)⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf]) h

theorem s_op {o : Op} {r a b : ℕ} (hf : Q[c.pc]? = some (.op o r a b))
    (h : Reach w Q ⟨c.pc + 1, Function.update c.mem r (evalOp w o (c.mem a) (c.mem b))⟩ k d) :
    Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf]) h

theorem s_load {r a : ℕ} (hf : Q[c.pc]? = some (.load r a))
    (h : Reach w Q ⟨c.pc + 1, Function.update c.mem r (c.mem (c.mem a))⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf]) h

theorem s_store {a b : ℕ} (hf : Q[c.pc]? = some (.store a b))
    (h : Reach w Q ⟨c.pc + 1, Function.update c.mem (c.mem a) (c.mem b)⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf]) h

theorem s_jlt_t {a b t : ℕ} (hf : Q[c.pc]? = some (.jlt a b t)) (hc : c.mem a < c.mem b)
    (h : Reach w Q ⟨t, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, hc]) h

theorem s_jlt_f {a b t : ℕ} (hf : Q[c.pc]? = some (.jlt a b t)) (hc : ¬ c.mem a < c.mem b)
    (h : Reach w Q ⟨c.pc + 1, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, hc]) h

theorem s_jeq_t {a b t : ℕ} (hf : Q[c.pc]? = some (.jeq a b t)) (hc : c.mem a = c.mem b)
    (h : Reach w Q ⟨t, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, hc]) h

theorem s_jeq_f {a b t : ℕ} (hf : Q[c.pc]? = some (.jeq a b t)) (hc : c.mem a ≠ c.mem b)
    (h : Reach w Q ⟨c.pc + 1, c.mem⟩ k d) : Reach w Q c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [step, hf, hc]) h

theorem step_halt (hf : Q[c.pc]? = some .halt) : step w Q c = none := by simp [step, hf]

end Steps

theorem ev_add {w x y : ℕ} (h : x + y < 2 ^ w) : evalOp w .add x y = x + y := Nat.mod_eq_of_lt h

theorem ev_mul {w x y : ℕ} (h : x * y < 2 ^ w) : evalOp w .mul x y = x * y := Nat.mod_eq_of_lt h

theorem ev_sub {w x y : ℕ} (h1 : y ≤ x) (h2 : x < 2 ^ w) : evalOp w .sub x y = x - y := by
  show (x + 2 ^ w - y) % 2 ^ w = x - y
  rw [show x + 2 ^ w - y = (x - y) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ev_band {w x W : ℕ} : evalOp w .band x (2 ^ W - 1) = x % 2 ^ W := Nat.and_two_pow_sub_one_eq_mod x W

theorem ev_shr1 {w x : ℕ} : evalOp w .shr x 1 = x / 2 := by
  show x >>> 1 = x / 2
  rw [Nat.shiftRight_eq_div_pow]

theorem ev_shl1 {w W : ℕ} (h : 2 ^ W < 2 ^ w) : evalOp w .shl 1 W = 2 ^ W := by
  show (1 <<< W) % 2 ^ w = 2 ^ W
  rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt h]

theorem ev_const {w v : ℕ} (h : v < 2 ^ w) : v % 2 ^ w = v := Nat.mod_eq_of_lt h

/-! ## Repetitions -/

theorem dbl_rep {w : ℕ} {Q : List Instr} : ∀ (J p x : ℕ) (c : Cfg), c.pc = p → c.mem 0 = x →
    (∀ i < J, Q[p + i]? = some (.op .add 0 0 0)) → x * 2 ^ J < 2 ^ w →
    ∃ d, Reach w Q c J d ∧ d.pc = p + J ∧ d.mem = Function.update c.mem 0 (x * 2 ^ J) := by
  intro J
  induction J with
  | zero =>
    intro p x c hc h0 _ _
    refine ⟨c, Reach.refl c, by simp [hc], ?_⟩
    funext u; by_cases hu : u = 0
    · subst hu; simp [h0]
    · simp [Function.update_of_ne hu]
  | succ J ih =>
    intro p x c hc h0 hf hb
    obtain ⟨pc, m⟩ := c
    simp only at hc h0; subst hc
    have f0 : Q[pc]? = some (.op .add 0 0 0) := by simpa using hf 0 (by omega)
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    have e1 : (x + x) * 2 ^ J = x * 2 ^ (J + 1) := by ring
    have hx2 : x + x < 2 ^ w := by
      have : x + x ≤ (x + x) * 2 ^ J := Nat.le_mul_of_pos_right _ h1
      omega
    obtain ⟨d, hd, hp, hm⟩ := ih (pc + 1) (x + x) ⟨pc + 1, Function.update m 0 (evalOp w .add (m 0) (m 0))⟩
      rfl (by simp [h0, ev_add hx2])
      (fun i hi => by have := hf (i + 1) (by omega); rwa [show pc + (i + 1) = pc + 1 + i by omega] at this)
      (by rw [e1]; exact hb)
    refine ⟨d, s_op f0 hd, by rw [hp]; omega, ?_⟩
    rw [hm]; simp only [Function.update_idem, e1]

theorem mul_rep {w : ℕ} {Q : List Instr} {r s : ℕ} (hrs : r ≠ s) (x : ℕ) :
    ∀ (J p y : ℕ) (c : Cfg), c.pc = p → c.mem s = x → c.mem r = y % 2 ^ w →
      (∀ i < J, Q[p + i]? = some (.op .mul r r s)) →
      ∃ d, Reach w Q c J d ∧ d.pc = p + J ∧ d.mem = Function.update c.mem r (y * x ^ J % 2 ^ w) := by
  intro J
  induction J with
  | zero =>
    intro p y c hc hs hr _
    refine ⟨c, Reach.refl c, by simp [hc], ?_⟩
    funext u; by_cases hu : u = r
    · subst hu; simp [hr]
    · simp [Function.update_of_ne hu]
  | succ J ih =>
    intro p y c hc hs hr hf
    obtain ⟨pc, m⟩ := c
    simp only at hc hs hr; subst hc
    have f0 : Q[pc]? = some (.op .mul r r s) := by simpa using hf 0 (by omega)
    obtain ⟨d, hd, hp, hm⟩ := ih (pc + 1) (y * x) ⟨pc + 1, Function.update m r (evalOp w .mul (m r) (m s))⟩
      rfl (by simp [Function.update_of_ne hrs.symm, hs])
      (by show Function.update m r _ r = _; rw [Function.update_self]; simp only [evalOp]; rw [hr, hs, Nat.mod_mul_mod])
      (fun i hi => by have := hf (i + 1) (by omega); rwa [show pc + (i + 1) = pc + 1 + i by omega] at this)
    refine ⟨d, s_op f0 hd, by rw [hp]; omega, ?_⟩
    rw [hm]; simp only [Function.update_idem]; congr 2; rw [pow_succ]; ring

theorem boot_len (sh : Shape) : (boot sh).length = 32 + sh.j := by
  simp [boot]; omega

theorem reloc_len (sh : Shape) (q : ℕ) : (reloc sh q).length = 19 + sh.e := by
  simp [reloc]; omega

theorem setup_eq (sh : Shape) (c' : ℕ) : setup sh c' = boot sh ++ wsize c' (33 + sh.j) ++ reloc sh (44 + sh.j) ++
    (if sh.fix then fixB (63 + sh.j + sh.e) else []) := by
  simp only [setup]
  rw [show 1 + (boot sh).length = 33 + sh.j by rw [boot_len]; omega,
    show (wsize c' (33 + sh.j)).length = 11 from rfl, show 33 + sh.j + 11 = 44 + sh.j by omega, reloc_len,
    show 44 + sh.j + (19 + sh.e) = 63 + sh.j + sh.e by omega]

theorem setup_len (sh : Shape) (c' : ℕ) :
    (setup sh c').length = 62 + sh.j + sh.e + (if sh.fix then 13 else 0) := by
  rw [setup_eq]; split_ifs <;> simp [boot_len, reloc_len, wsize, fixB] <;> omega

theorem S_eq (sh : Shape) (c' : ℕ) : S sh c' = 63 + sh.j + sh.e + (if sh.fix then 13 else 0) := by
  unfold S; rw [setup_len]; omega

theorem cblock_len (S np p : ℕ) (ins : EndStatement.Instr) : (cblock S np p ins).length = 17 := by
  cases ins <;> simp [cblock, pad, arith, addrB]

theorem body_len (S : ℕ) (P : List EndStatement.Instr) : (body S P).length = 17 * P.length := by
  simp [body, List.length_flatten, cblock_len, List.sum_ofFn]; ring

theorem prog_zero (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) :
    (prog sh c' P)[0]? = some (.jeq 1 0 (S sh c' + 17 * P.length + 1)) := by
  unfold prog; simp

theorem prog_setup (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < (setup sh c').length) :
    (prog sh c' P)[1 + k]? = (setup sh c')[k]? := by
  unfold prog
  rw [List.append_assoc, List.append_assoc, gr (j := k) (by simp <;> omega), List.getElem?_append_left hk]

theorem prog_exits (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (k : ℕ) :
    (prog sh c' P)[S sh c' + 17 * P.length + k]? = (exits sh (S sh c' + 17 * P.length))[k]? := by
  unfold prog; rw [gr (j := k) (by simp [body_len, S]; omega)]

theorem fB (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < 32 + sh.j) :
    (prog sh c' P)[1 + k]? = (boot sh)[k]? := by
  rw [prog_setup sh c' P (by rw [setup_len]; omega), setup_eq, List.append_assoc, List.append_assoc,
    gl (by rw [boot_len]; exact hk)]

theorem fW (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < 11) :
    (prog sh c' P)[33 + sh.j + k]? = (wsize c' (33 + sh.j))[k]? := by
  rw [show 33 + sh.j + k = 1 + (32 + sh.j + k) by omega, prog_setup sh c' P (by rw [setup_len]; omega), setup_eq,
    List.append_assoc, List.append_assoc, gr (j := k) (by rw [boot_len]), gl (by simp [wsize]; omega)]

theorem fR (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < 19 + sh.e) :
    (prog sh c' P)[44 + sh.j + k]? = (reloc sh (44 + sh.j))[k]? := by
  rw [show 44 + sh.j + k = 1 + (43 + sh.j + k) by omega, prog_setup sh c' P (by rw [setup_len]; omega), setup_eq,
    List.append_assoc, List.append_assoc, gr (j := 11 + k) (by rw [boot_len]; omega),
    gr (j := k) (by simp [wsize]), gl (by rw [reloc_len]; exact hk)]

theorem fF (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (hfix : sh.fix = true) {k : ℕ} (hk : k < 13) :
    (prog sh c' P)[63 + sh.j + sh.e + k]? = (fixB (63 + sh.j + sh.e))[k]? := by
  rw [show 63 + sh.j + sh.e + k = 1 + (62 + sh.j + sh.e + k) by omega,
    prog_setup sh c' P (by rw [setup_len, if_pos hfix]; omega), setup_eq, if_pos hfix,
    List.append_assoc, List.append_assoc, gr (j := 30 + sh.e + k) (by rw [boot_len]; omega),
    gr (j := 19 + sh.e + k) (by simp [wsize]; omega), gr (j := k) (by rw [reloc_len])]

/-! boot -/

theorem boot_eq (sh : Shape) : boot sh = [Instr.op .mul 0 1 1] ++ (List.replicate sh.j (Instr.op .add 0 0 0) ++
    ([Instr.store 0 2, .const 2 1] ++ (((List.range 13).flatMap fun s => [Instr.op .add 0 0 2, .store 0 (s + 3)]) ++
    [Instr.const 15 13, .op .sub 13 0 15, .const 14 0]))) := by
  simp [boot]

theorem b_mul (sh : Shape) : (boot sh)[0]? = some (.op .mul 0 1 1) := by rw [boot_eq]; rfl

theorem b_dbl (sh : Shape) {i : ℕ} (hi : i < sh.j) : (boot sh)[1 + i]? = some (.op .add 0 0 0) := by
  rw [boot_eq, gr (j := i) (by simp <;> omega), gl (by simp; exact hi)]; simp [hi]

theorem b_st (sh : Shape) : (boot sh)[1 + sh.j]? = some (.store 0 2) := by
  rw [boot_eq, gr (j := sh.j) (by simp <;> omega), gr (j := 0) (by simp <;> omega)]; rfl

theorem b_c2 (sh : Shape) : (boot sh)[2 + sh.j]? = some (.const 2 1) := by
  rw [boot_eq, gr (j := 1 + sh.j) (by simp; omega), gr (j := 1) (by simp <;> omega)]; rfl

theorem fm_pair {s : ℕ} (hs : s < 13) :
    ((List.range 13).flatMap fun s => [Instr.op .add 0 0 2, .store 0 (s + 3)])[2 * s]? = some (.op .add 0 0 2) ∧
    ((List.range 13).flatMap fun s => [Instr.op .add 0 0 2, .store 0 (s + 3)])[2 * s + 1]? = some (.store 0 (s + 3)) := by
  interval_cases s <;> exact ⟨rfl, rfl⟩

theorem b_pair (sh : Shape) {s : ℕ} (hs : s < 13) :
    (boot sh)[3 + sh.j + 2 * s]? = some (.op .add 0 0 2) ∧ (boot sh)[3 + sh.j + 2 * s + 1]? = some (.store 0 (s + 3)) := by
  constructor
  · rw [boot_eq, gr (j := 2 + sh.j + 2 * s) (by simp; omega), gr (j := 2 + 2 * s) (by simp; omega),
      gr (j := 2 * s) (by simp <;> omega), gl (by simp; omega)]
    exact (fm_pair hs).1
  · rw [boot_eq, gr (j := 2 + sh.j + 2 * s + 1) (by simp; omega),
      gr (j := 2 + 2 * s + 1) (by simp; omega), gr (j := 2 * s + 1) (by simp <;> omega), gl (by simp; omega)]
    exact (fm_pair hs).2

theorem b_end (sh : Shape) : (boot sh)[29 + sh.j]? = some (.const 15 13) ∧
    (boot sh)[30 + sh.j]? = some (.op .sub 13 0 15) ∧ (boot sh)[31 + sh.j]? = some (.const 14 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [boot_eq]
  · rw [gr (j := 28 + sh.j) (by simp; omega), gr (j := 28) (by simp; omega), gr (j := 26) (by simp <;> omega), gr (j := 0) (by simp <;> omega)]; rfl
  · rw [gr (j := 29 + sh.j) (by simp; omega), gr (j := 29) (by simp; omega), gr (j := 27) (by simp <;> omega), gr (j := 1) (by simp <;> omega)]; rfl
  · rw [gr (j := 30 + sh.j) (by simp; omega), gr (j := 30) (by simp; omega), gr (j := 28) (by simp <;> omega), gr (j := 2) (by simp <;> omega)]; rfl

/-! reloc -/

def copyC (r : ℕ) : List Instr :=
  [.jlt 10 11 (r + 2), goto (r + 15), .const 15 14, .jlt 10 15 (r + 7), .op .add 7 10 2, .op .add 7 7 2,
   goto (r + 8), .op .add 7 13 10, .load 8 7, .op .band 8 8 4, .op .add 9 3 10, .op .add 9 9 2, .store 9 8,
   .op .add 10 10 2, goto r]

theorem reloc_eq (sh : Shape) (q : ℕ) : reloc sh q = [Instr.op .add 6 3 14, .store 6 1, .const 11 sh.α] ++
    (List.replicate sh.e (Instr.op .mul 11 11 1) ++ ([Instr.const 10 0] ++ copyC (q + 4 + sh.e))) := by
  simp only [reloc, copyC, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, List.cons_append, List.nil_append]
  rw [show q + (sh.e + (0 + 1) + 1 + 1 + 1) = q + 4 + sh.e by omega]

theorem r_pre (sh : Shape) (q : ℕ) : (reloc sh q)[0]? = some (.op .add 6 3 14) ∧ (reloc sh q)[1]? = some (.store 6 1) ∧
    (reloc sh q)[2]? = some (.const 11 sh.α) := by
  rw [reloc_eq]; exact ⟨rfl, rfl, rfl⟩

theorem r_mul (sh : Shape) (q : ℕ) {i : ℕ} (hi : i < sh.e) : (reloc sh q)[3 + i]? = some (.op .mul 11 11 1) := by
  rw [reloc_eq, gr (j := i) (by simp <;> omega), gl (by simp; exact hi)]; simp [hi]

theorem r_c10 (sh : Shape) (q : ℕ) : (reloc sh q)[3 + sh.e]? = some (.const 10 0) := by
  rw [reloc_eq, gr (j := sh.e) (by simp <;> omega), gr (j := 0) (by simp <;> omega)]; rfl

theorem r_copy (sh : Shape) (q : ℕ) {k : ℕ} : (reloc sh q)[4 + sh.e + k]? = (copyC (q + 4 + sh.e))[k]? := by
  rw [reloc_eq, gr (j := 1 + sh.e + k) (by simp; omega), gr (j := 1 + k) (by simp; omega), gr (j := k) (by simp <;> omega)]

/-! exits -/

def oneB (g r q' : ℕ) : List Instr :=
  [Instr.const 9 g, .op .mul 9 9 0, .op .add 9 9 6] ++ List.replicate r (Instr.op .add 9 9 2) ++
    [Instr.load 8 9] ++ sext (q' + 4 + r) ++ [Instr.op .add 9 7 0] ++ List.replicate r (Instr.op .add 9 9 1) ++
    [Instr.store 9 8]

def preB (sh : Shape) : List Instr :=
  [Instr.halt, .halt, .halt, .const 6 sh.α] ++ List.replicate sh.e (Instr.op .mul 6 6 1) ++
      [Instr.op .add 6 6 3, .op .add 6 6 2, .op .mul 9 1 1, .op .add 7 9 9, .op .add 7 7 2, .op .add 7 7 2,
       .op .add 1 9 14, .const 0 0]

def loopB (g q : ℕ) : List Instr :=
  [Instr.jlt 0 1 (q + 2), .halt] ++ ((List.range g).flatMap fun r =>
    oneB g r (q + 2 + ((List.range r).map fun (r : ℕ) => 4 + r + 5 + 1 + r + 1).sum)) ++
    [Instr.op .add 0 0 2, .jeq 2 2 q]

theorem exits_none (sh : Shape) (E : ℕ) (h : sh.out = none) :
    exits sh E = [.const 0 0, .halt, .halt, .const 0 1, .halt] := by
  simp [exits, h]

theorem exits_some (sh : Shape) (E g : ℕ) (h : sh.out = some g) :
    exits sh E = preB sh ++ loopB g (E + (preB sh).length) := by
  simp only [exits, h, preB, loopB, oneB, List.append_assoc]

theorem preB_len (sh : Shape) : (preB sh).length = 12 + sh.e := by simp [preB]; omega

theorem loopB_1 (q : ℕ) : loopB 1 q = [Instr.jlt 0 1 (q + 2), .halt] ++ (oneB 1 0 (q + 2) ++
    [Instr.op .add 0 0 2, .jeq 2 2 q]) := by
  simp [loopB]

theorem loopB_2 (q : ℕ) : loopB 2 q = [Instr.jlt 0 1 (q + 2), .halt] ++ (oneB 2 0 (q + 2) ++ (oneB 2 1 (q + 13) ++
    [Instr.op .add 0 0 2, .jeq 2 2 q])) := by
  simp [loopB, List.range_succ]

theorem oneB_len (g r q : ℕ) : (oneB g r q).length = 11 + 2 * r := by simp [oneB, sext]; omega

section Steps'
variable {w : ℕ} {Q : List Instr} {c d : Cfg} {k : ℕ} {m' : ℕ → ℕ}

theorem s_const' {r v : ℕ} (hf : Q[c.pc]? = some (.const r v)) (hm : Function.update c.mem r (v % 2 ^ w) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by subst hm; exact s_const hf h

theorem s_op' {o : Op} {r a b : ℕ} (hf : Q[c.pc]? = some (.op o r a b))
    (hm : Function.update c.mem r (evalOp w o (c.mem a) (c.mem b)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by subst hm; exact s_op hf h

theorem s_load' {r a : ℕ} (hf : Q[c.pc]? = some (.load r a)) (hm : Function.update c.mem r (c.mem (c.mem a)) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by subst hm; exact s_load hf h

theorem s_store' {a b : ℕ} (hf : Q[c.pc]? = some (.store a b))
    (hm : Function.update c.mem (c.mem a) (c.mem b) = m')
    (h : Reach w Q ⟨c.pc + 1, m'⟩ k d) : Reach w Q c (k + 1) d := by subst hm; exact s_store hf h

end Steps'

theorem save_rep {w : ℕ} {Q : List Instr} (p A : ℕ) (m0 : ℕ → ℕ) (hA : 16 ≤ A) (hAw : A + 13 < 2 ^ w)
    (hf : ∀ s < 13, Q[p + 2 * s]? = some (.op .add 0 0 2) ∧ Q[p + 2 * s + 1]? = some (.store 0 (s + 3))) :
    ∀ k s (c : Cfg), s + k = 13 → c.pc = p + 2 * s →
      (∀ u, c.mem u = if u = 0 then A + s else if u = 2 then 1 else
        if A ≤ u ∧ u ≤ A + s then m0 (u - A + 2) else m0 u) →
      ∃ d, Reach w Q c (2 * k) d ∧ d.pc = p + 26 ∧
      (∀ u, d.mem u = if u = 0 then A + 13 else if u = 2 then 1 else
        if A ≤ u ∧ u ≤ A + 13 then m0 (u - A + 2) else m0 u) := by
  intro k
  induction k with
  | zero =>
    intro s c hs hc hm
    obtain rfl : s = 13 := by omega
    exact ⟨c, Reach.refl c, by rw [hc], hm⟩
  | succ k ih =>
    intro s c hs hc hm
    obtain ⟨pc, m⟩ := c
    simp only at hc hm; subst hc
    obtain ⟨f0, f1⟩ := hf s (by omega)
    have e0 : evalOp w .add (m 0) (m 2) = A + s + 1 := by
      rw [hm 0, hm 2, if_pos rfl, if_neg (by decide), if_pos rfl]; exact ev_add (by omega)
    have e3 : m (s + 3) = m0 (s + 3) := by
      rw [hm, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨d, hd, hp, hdm⟩ := ih (s + 1)
      ⟨p + 2 * s + 1 + 1, Function.update (Function.update m 0 (A + s + 1)) (A + s + 1) (m0 (s + 3))⟩
      (by omega) (by simp only; omega) (by
        intro u
        simp only [Function.update_apply]
        by_cases h1 : u = A + s + 1
        · subst h1; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
        · rw [if_neg h1, hm u]
          by_cases h0 : u = 0
          · rw [if_pos h0, if_pos h0]; omega
          · rw [if_neg h0, if_neg h0, if_neg h0]
            by_cases h2 : u = 2
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2]
              by_cases h3 : A ≤ u ∧ u ≤ A + s
              · rw [if_pos h3, if_pos (by omega)]
              · rw [if_neg h3, if_neg (by omega)])
    refine ⟨d, ?_, hp, hdm⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    exact s_op' f0 (by rw [e0]) (s_store' f1 (by
      simp only
      rw [Function.update_self, Function.update_of_ne (show s + 3 ≠ 0 by omega), e3]) hd)

theorem boot_run (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w n : ℕ) (m0 : ℕ → ℕ)
    (h1 : m0 1 = n) (hA : 16 ≤ 2 ^ sh.j * (n * n)) (hAw : 2 ^ sh.j * (n * n) + 14 < 2 ^ w) :
    ∃ d, Reach w (prog sh c' P) ⟨1, m0⟩ (32 + sh.j) d ∧ d.pc = 33 + sh.j ∧ d.mem 1 = n ∧ d.mem 2 = 1 ∧
      d.mem 13 = 2 ^ sh.j * (n * n) ∧ d.mem 14 = 0 ∧
      (∀ i < 14, d.mem (2 ^ sh.j * (n * n) + i) = m0 (i + 2)) ∧
      (∀ u, 16 ≤ u → u < 2 ^ sh.j * (n * n) → d.mem u = m0 u) ∧
      (∀ u, 2 ^ sh.j * (n * n) + 14 ≤ u → d.mem u = m0 u) := by
  have hAc : n * n * 2 ^ sh.j = 2 ^ sh.j * (n * n) := mul_comm _ _
  have hnn : n * n ≤ 2 ^ sh.j * (n * n) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  set A := 2 ^ sh.j * (n * n) with hAdef
  have f0 : (prog sh c' P)[1]? = some (.op .mul 0 1 1) := by
    simpa [b_mul] using fB sh c' P (k := 0) (by omega)
  obtain ⟨⟨pc1, M1⟩, hr1, hp1, hm1⟩ := dbl_rep (w := w) (Q := prog sh c' P) sh.j (1 + 1) (n * n)
    ⟨1 + 1, Function.update m0 0 (n * n)⟩ rfl (by simp)
    (fun i hi => by
      have := fB sh c' P (k := 1 + i) (by omega)
      rw [b_dbl sh hi] at this; rwa [show 1 + 1 + i = 1 + (1 + i) by omega])
    (by rw [hAc]; omega)
  simp only at hp1 hm1; subst hp1 hm1
  have f2 : (prog sh c' P)[1 + 1 + sh.j]? = some (.store 0 2) := by
    rw [show 1 + 1 + sh.j = 1 + (1 + sh.j) by omega, fB sh c' P (by omega), b_st]
  have f3 : (prog sh c' P)[1 + 1 + sh.j + 1]? = some (.const 2 1) := by
    rw [show 1 + 1 + sh.j + 1 = 1 + (2 + sh.j) by omega, fB sh c' P (by omega), b_c2]
  have h1w : 1 < 2 ^ w := by omega
  obtain ⟨⟨pc2, D⟩, hr2, hp2, hD⟩ := save_rep (w := w) (Q := prog sh c' P) (4 + sh.j) A m0 hA (by omega)
    (fun s hs => by
      obtain ⟨g1, g2⟩ := b_pair sh hs
      refine ⟨?_, ?_⟩
      · rw [show 4 + sh.j + 2 * s = 1 + (3 + sh.j + 2 * s) by omega, fB sh c' P (by omega), g1]
      · rw [show 4 + sh.j + 2 * s + 1 = 1 + (3 + sh.j + 2 * s + 1) by omega, fB sh c' P (by omega), g2])
    13 0 ⟨1 + 1 + sh.j + 1 + 1, Function.update (Function.update (Function.update m0 0 A) A (m0 2)) 2 1⟩ rfl
    (by simp only; omega) (by
      intro u
      simp only [Function.update_apply]
      by_cases h2 : u = 2
      · simp [h2]
      · rw [if_neg h2, if_neg h2]
        by_cases hu : u = A
        · rw [if_pos hu, if_neg (by omega), if_pos (by omega)]; congr 1; omega
        · rw [if_neg hu]
          by_cases h0 : u = 0
          · rw [if_pos h0, if_pos h0]; omega
          · rw [if_neg h0, if_neg h0, if_neg (by omega)])
  simp only at hp2 hD; subst hp2
  obtain ⟨g1, g2, g3⟩ := b_end sh
  have f4 : (prog sh c' P)[4 + sh.j + 26]? = some (.const 15 13) := by
    rw [show 4 + sh.j + 26 = 1 + (29 + sh.j) by omega, fB sh c' P (by omega), g1]
  have f5 : (prog sh c' P)[4 + sh.j + 26 + 1]? = some (.op .sub 13 0 15) := by
    rw [show 4 + sh.j + 26 + 1 = 1 + (30 + sh.j) by omega, fB sh c' P (by omega), g2]
  have f6 : (prog sh c' P)[4 + sh.j + 26 + 1 + 1]? = some (.const 14 0) := by
    rw [show 4 + sh.j + 26 + 1 + 1 = 1 + (31 + sh.j) by omega, fB sh c' P (by omega), g3]
  have hD0 : D 0 = A + 13 := by rw [hD]; simp
  refine ⟨⟨4 + sh.j + 26 + 1 + 1 + 1, Function.update (Function.update (Function.update D 15 (13 % 2 ^ w)) 13
    (evalOp w .sub (Function.update D 15 (13 % 2 ^ w) 0) (Function.update D 15 (13 % 2 ^ w) 15))) 14 (0 % 2 ^ w)⟩,
    ?_, ?_, ?_⟩
  · rw [show 32 + sh.j = (sh.j + (2 * 13 + (0 + 1 + 1 + 1) + 1 + 1)) + 1 by omega]
    refine s_op' f0 (m' := Function.update m0 0 (n * n)) (by simp only; rw [h1, ev_mul (by omega)]) ?_
    refine reach_trans hr1 ?_
    exact s_store' f2 (by simp only [Function.update_idem, Function.update_self, hAc]; rw [Function.update_of_ne (by decide)]) (s_const' f3 (by simp [Nat.mod_eq_of_lt h1w])
      (reach_trans hr2 (s_const f4 (s_op f5 (s_const f6 (Reach.refl _))))))
  · simp only; omega
  · simp only
    have e1 : evalOp w .sub (Function.update D 15 (13 % 2 ^ w) 0) (Function.update D 15 (13 % 2 ^ w) 15) = A := by
      rw [Function.update_self, Function.update_of_ne (by decide), hD0, Nat.mod_eq_of_lt (by omega),
        ev_sub (by omega) (by omega)]; omega
    rw [e1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hD, h1]; omega
    · simp [Function.update_apply, hD]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hD,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · intro u hu1 hu2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hD,
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · intro u hu
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hD,
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem bits_loop {w : ℕ} {Q : List Instr} (q n b : ℕ) (hb0 : n < 2 ^ b) (hb1 : ∀ i < b, 2 ^ i ≤ n)
    (hbw : b < 2 ^ w)
    (f2 : Q[q + 2]? = some (.jeq 12 14 (q + 6))) (f3 : Q[q + 2 + 1]? = some (.op .shr 12 12 2))
    (f4 : Q[q + 2 + 1 + 1]? = some (.op .add 11 11 2)) (f5 : Q[q + 2 + 1 + 1 + 1]? = some (goto (q + 2))) :
    ∀ k i (c : Cfg), i + k = b → c.pc = q + 2 → c.mem 12 = n / 2 ^ i → c.mem 11 = i → c.mem 14 = 0 →
      c.mem 2 = 1 →
      ∃ d, Reach w Q c (4 * k + 1) d ∧ d.pc = q + 6 ∧ d.mem 11 = b ∧
        ∀ u, u ≠ 11 → u ≠ 12 → d.mem u = c.mem u := by
  intro k
  induction k with
  | zero =>
    intro i c hi hc h12 h11 h14 h2
    obtain ⟨pc, m⟩ := c
    simp only at hc h12 h11 h14 h2 ⊢; subst pc
    have hz : n / 2 ^ i = 0 := Nat.div_eq_of_lt (by rw [show i = b by omega]; exact hb0)
    exact ⟨_, s_jeq_t f2 (by simp only; rw [h12, h14, hz]) (Reach.refl _), rfl, by simp only; omega,
      fun u _ _ => rfl⟩
  | succ k ih =>
    intro i c hi hc h12 h11 h14 h2
    obtain ⟨pc, m⟩ := c
    simp only at hc h12 h11 h14 h2 ⊢; subst pc
    have hpos : 0 < n / 2 ^ i := Nat.div_pos (hb1 i (by omega)) (Nat.two_pow_pos _)
    have hdiv : n / 2 ^ i / 2 = n / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    obtain ⟨d, hd, hp, hd11, hdu⟩ := ih (i + 1)
      ⟨q + 2, Function.update (Function.update m 12 (n / 2 ^ (i + 1))) 11 (i + 1)⟩ (by omega) rfl
      (by simp) (by simp) (by simp [h14]) (by simp [h2])
    refine ⟨d, ?_, hp, hd11, fun u h1 h2' => by rw [hdu u h1 h2']; simp [h1, h2']⟩
    rw [show 4 * (k + 1) + 1 = (((4 * k + 1) + 1) + 1 + 1) + 1 by ring]
    refine s_jeq_f f2 (by simp only; omega) (s_op' f3 (m' := Function.update m 12 (n / 2 ^ (i + 1)))
      (by simp only; rw [h12, h2, ev_shr1, hdiv]) (s_op' f4 (m' := Function.update (Function.update m 12 (n / 2 ^ (i + 1))) 11 (i + 1)) (by
        simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h11, h2,
          ev_add (by omega)]) (s_jeq_t f5 (by simp [h14]) hd)))

theorem log_facts (n : ℕ) (hn : 1 ≤ n) : n < 2 ^ (Nat.log 2 n + 1) ∧ ∀ i < Nat.log 2 n + 1, 2 ^ i ≤ n := by
  refine ⟨Nat.lt_pow_succ_log_self (by norm_num) n, fun i hi => ?_⟩
  calc 2 ^ i ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

theorem wsize_run {w : ℕ} {Q : List Instr} (c' q n W : ℕ) (hn : 1 ≤ n) (hWdef : W = c' * (Nat.log 2 n + 1))
    (hc' : 1 ≤ c') (hWw : 2 ^ W + 2 ^ W ≤ 2 ^ w)
    (hf : ∀ k < 11, Q[q + k]? = (wsize c' q)[k]?) (c : Cfg) (hc : c.pc = q) (h1 : c.mem 1 = n)
    (h2 : c.mem 2 = 1) (h14 : c.mem 14 = 0) :
    ∃ d, Reach w Q c (8 + 4 * (Nat.log 2 n + 1)) d ∧ d.pc = q + 11 ∧ d.mem 3 = 2 ^ W ∧
      d.mem 4 = 2 ^ W - 1 ∧ d.mem 5 = 2 ^ (W - 1) ∧
      ∀ u, u ≠ 3 → u ≠ 4 → u ≠ 5 → u ≠ 11 → u ≠ 12 → d.mem u = c.mem u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 h14 ⊢; subst pc
  obtain ⟨hb0, hb1⟩ := log_facts n hn
  set b := Nat.log 2 n + 1 with hb
  have hbW : b ≤ W := by rw [hWdef]; exact Nat.le_mul_of_pos_left _ hc'
  have hW1 : 1 ≤ W := by omega
  have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
  have hbP : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have g0 : Q[q]? = some (.op .add 12 1 14) := by simpa [wsize] using hf 0 (by norm_num)
  have g1 : Q[q + 1]? = some (.const 11 0) := by simpa [wsize] using hf 1 (by norm_num)
  have g2 : Q[q + 2]? = some (.jeq 12 14 (q + 6)) := by simpa [wsize] using hf 2 (by norm_num)
  have g3 : Q[q + 2 + 1]? = some (.op .shr 12 12 2) := by simpa [wsize] using hf 3 (by norm_num)
  have g4 : Q[q + 2 + 1 + 1]? = some (.op .add 11 11 2) := by simpa [wsize] using hf 4 (by norm_num)
  have g5 : Q[q + 2 + 1 + 1 + 1]? = some (goto (q + 2)) := by simpa [wsize] using hf 5 (by norm_num)
  have g6 : Q[q + 6]? = some (.const 12 c') := by simpa [wsize] using hf 6 (by norm_num)
  have g7 : Q[q + 6 + 1]? = some (.op .mul 12 12 11) := by simpa [wsize] using hf 7 (by norm_num)
  have g8 : Q[q + 6 + 1 + 1]? = some (.op .shl 3 2 12) := by simpa [wsize] using hf 8 (by norm_num)
  have g9 : Q[q + 6 + 1 + 1 + 1]? = some (.op .sub 4 3 2) := by simpa [wsize] using hf 9 (by norm_num)
  have g10 : Q[q + 6 + 1 + 1 + 1 + 1]? = some (.op .shr 5 3 2) := by simpa [wsize] using hf 10 (by norm_num)
  obtain ⟨⟨pd, D⟩, hr, hpd, hD11, hDu⟩ := bits_loop (w := w) q n b hb0 hb1 (by omega) g2 g3 g4 g5 b 0
    ⟨q + 1 + 1, Function.update (Function.update m 12 n) 11 0⟩ (by omega) rfl (by simp) (by simp)
    (by simp [h14]) (by simp [h2])
  simp only at hpd hD11 hDu; subst hpd
  have hD2 : D 2 = 1 := by rw [hDu 2 (by decide) (by decide)]; simp [h2]
  refine ⟨⟨q + 6 + 1 + 1 + 1 + 1 + 1, Function.update (Function.update (Function.update
    (Function.update D 12 W) 3 (2 ^ W)) 4 (2 ^ W - 1)) 5 (2 ^ (W - 1))⟩, ?_, by simp,
    by simp, by simp, by simp, ?_⟩
  · have hrest : Reach w Q ⟨q + 6, D⟩ 5 ⟨q + 6 + 1 + 1 + 1 + 1 + 1, Function.update (Function.update
        (Function.update (Function.update D 12 W) 3 (2 ^ W)) 4 (2 ^ W - 1)) 5 (2 ^ (W - 1))⟩ := by
      refine s_const' g6 (m' := Function.update D 12 c') (by simp only; rw [Nat.mod_eq_of_lt (by
        have : c' ≤ W := by rw [hWdef]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega)]) ?_
      refine s_op' g7 (m' := Function.update D 12 W) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), hD11, Function.update_idem,
          ev_mul (by rw [← hWdef]; omega), hWdef]) ?_
      refine s_op' g8 (m' := Function.update (Function.update D 12 W) 3 (2 ^ W)) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), hD2, ev_shl1 (by omega)]) ?_
      refine s_op' g9 (m' := Function.update (Function.update (Function.update D 12 W) 3 (2 ^ W)) 4 (2 ^ W - 1)) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          hD2, ev_sub (by omega) (by omega)]) ?_
      refine s_op' g10 (m' := Function.update (Function.update (Function.update (Function.update D 12 W) 3 (2 ^ W))
        4 (2 ^ W - 1)) 5 (2 ^ (W - 1))) (by
        simp only; rw [Function.update_of_ne (by decide), Function.update_self, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide), hD2, ev_shr1]
        congr 1; omega) ?_
      exact Reach.refl _
    have h3 := reach_trans hr hrest
    have h4 := s_const' (c := ⟨q + 1, Function.update m 12 n⟩) g1
      (m' := Function.update (Function.update m 12 n) 11 0) (by simp) h3
    have h5 := s_op' (c := ⟨q, m⟩) g0 (m' := Function.update m 12 n)
      (by simp only; rw [h1, h14, ev_add (by omega), Nat.add_zero]) h4
    rw [show 8 + 4 * b = 4 * b + 1 + 5 + 1 + 1 by ring]
    exact h5
  · intro u h3 h4 h5 h11 h12
    simp only [Function.update_apply, h3, h4, h5, h12, if_false]
    rw [hDu u h11 h12]; simp [Function.update_apply, h11, h12]

theorem copy_tail {w W : ℕ} {Q : List Instr} (r : ℕ) (hC : ∀ k < 15, Q[r + k]? = (copyC r)[k]?)
    (M : ℕ → ℕ) (a x i : ℕ) (h7 : M 7 = a) (hx : M a = x) (h3 : M 3 = 2 ^ W) (h4 : M 4 = 2 ^ W - 1)
    (h10 : M 10 = i) (h2 : M 2 = 1) (hW : 16 ≤ 2 ^ W) (hb : 2 ^ W + i + 1 < 2 ^ w) :
    ∃ d, Reach w Q ⟨r + 8, M⟩ 7 d ∧ d.pc = r ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → d.mem u = if u = 2 ^ W + i + 1 then x % 2 ^ W else M u := by
  have f8 : Q[r + 8]? = some (.load 8 7) := by simpa [copyC] using hC 8 (by norm_num)
  have f9 : Q[r + 8 + 1]? = some (.op .band 8 8 4) := by simpa [copyC] using hC 9 (by norm_num)
  have f10 : Q[r + 8 + 1 + 1]? = some (.op .add 9 3 10) := by simpa [copyC] using hC 10 (by norm_num)
  have f11 : Q[r + 8 + 1 + 1 + 1]? = some (.op .add 9 9 2) := by simpa [copyC] using hC 11 (by norm_num)
  have f12 : Q[r + 8 + 1 + 1 + 1 + 1]? = some (.store 9 8) := by simpa [copyC] using hC 12 (by norm_num)
  have f13 : Q[r + 8 + 1 + 1 + 1 + 1 + 1]? = some (.op .add 10 10 2) := by
    simpa [copyC] using hC 13 (by norm_num)
  have f14 : Q[r + 8 + 1 + 1 + 1 + 1 + 1 + 1]? = some (goto r) := by simpa [copyC] using hC 14 (by norm_num)
  set v := x % 2 ^ W
  set a' := 2 ^ W + i + 1
  have n10 : (10 : ℕ) ≠ a' := by omega
  have n2 : (2 : ℕ) ≠ a' := by omega
  have n8 : (8 : ℕ) ≠ a' := by omega
  refine ⟨⟨r, Function.update (Function.update (Function.update (Function.update M 8 v) 9 a') a' v) 10 (i + 1)⟩,
    ?_, rfl, by simp, ?_⟩
  · refine s_load' f8 (m' := Function.update M 8 x) (by simp only; rw [h7, hx]) ?_
    refine s_op' f9 (m' := Function.update M 8 v) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), h4, ev_band, Function.update_idem]) ?_
    refine s_op' f10 (m' := Function.update (Function.update M 8 v) 9 (2 ^ W + i)) (by
      simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h3, h10,
        ev_add (by omega)]) ?_
    refine s_op' f11 (m' := Function.update (Function.update M 8 v) 9 a') (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h2,
        ev_add (by omega), Function.update_idem]) ?_
    refine s_store' f12 (m' := Function.update (Function.update (Function.update M 8 v) 9 a') a' v) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self]) ?_
    refine s_op' f13 (by
      simp only; rw [Function.update_of_ne n10, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h10, Function.update_of_ne n2, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h2,
        ev_add (by omega)]) ?_
    exact s_jeq_t f14 rfl (Reach.refl _)
  · intro u h8 h9 h10'
    simp only [Function.update_apply, h8, h9, h10', if_false]

theorem copy_iter {w W : ℕ} {Q : List Instr} (r A L : ℕ) (Base V : ℕ → ℕ)
    (hC : ∀ k < 15, Q[r + k]? = (copyC r)[k]?)
    (hA : 16 ≤ A) (hAW : A + 14 ≤ 2 ^ W) (hLW : L + 2 ≤ 2 ^ W) (hw : 2 ^ W + L + 1 < 2 ^ w)
    (hB2 : Base 2 = 1) (hB3 : Base 3 = 2 ^ W) (hB4 : Base 4 = 2 ^ W - 1) (hB11 : Base 11 = L)
    (hB13 : Base 13 = A)
    (hV : ∀ i < L, (if i < 14 then Base (A + i) else Base (2 + i)) % 2 ^ W = V i)
    (c : Cfg) (i : ℕ) (hc : c.pc = r) (h10 : c.mem 10 = i) (hi : i < L)
    (hm : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
      c.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + i then V (u - 2 ^ W - 1) else Base u) :
    ∃ t ≤ 13, ∃ d, Reach w Q c t d ∧ d.pc = r ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        d.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + (i + 1) then V (u - 2 ^ W - 1) else Base u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 hm ⊢; subst pc
  have hW : 16 ≤ 2 ^ W := by omega
  have mv : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → u < 2 ^ W + 1 → m u = Base u := by
    intro u a b c d e hu; rw [hm u a b c d e, if_neg (by omega)]
  have m2 : m 2 = 1 := by rw [mv 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB2]
  have m3 : m 3 = 2 ^ W := by
    rw [mv 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB3]
  have m4 : m 4 = 2 ^ W - 1 := by
    rw [mv 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB4]
  have m11 : m 11 = L := by
    rw [mv 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB11]
  have m13 : m 13 = A := by
    rw [mv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB13]
  have f0 : Q[r]? = some (.jlt 10 11 (r + 2)) := by simpa [copyC] using hC 0 (by norm_num)
  have f2 : Q[r + 2]? = some (.const 15 14) := by simpa [copyC] using hC 2 (by norm_num)
  have f3 : Q[r + 2 + 1]? = some (.jlt 10 15 (r + 7)) := by simpa [copyC] using hC 3 (by norm_num)
  have f4 : Q[r + 2 + 1 + 1]? = some (.op .add 7 10 2) := by simpa [copyC] using hC 4 (by norm_num)
  have f5 : Q[r + 2 + 1 + 1 + 1]? = some (.op .add 7 7 2) := by simpa [copyC] using hC 5 (by norm_num)
  have f6 : Q[r + 2 + 1 + 1 + 1 + 1]? = some (goto (r + 8)) := by simpa [copyC] using hC 6 (by norm_num)
  have f7 : Q[r + 7]? = some (.op .add 7 13 10) := by simpa [copyC] using hC 7 (by norm_num)
  have c14 : (14 : ℕ) % 2 ^ w = 14 := Nat.mod_eq_of_lt (by omega)
  -- the invariant after the tail
  have post : ∀ (M : ℕ → ℕ) (d : Cfg), (∀ u, u ≠ 7 → u ≠ 15 → M u = m u) →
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
  by_cases hs : i < 14
  · set M := Function.update (Function.update m 15 14) 7 (A + i)
    have hx : M (A + i) = Base (A + i) := by
      simp only [M]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        mv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨d, hd, hdp, hd10, hdu⟩ := copy_tail (w := w) (W := W) (Q := Q) r hC M (A + i) (Base (A + i)) i
      (by simp [M]) hx (by simp [M, m3]) (by simp [M, m4]) (by simp [M, h10]) (by simp [M, m2]) hW (by omega)
    have hVi : Base (A + i) % 2 ^ W = V i := by have := hV i hi; rwa [if_pos hs] at this
    refine ⟨11, by norm_num, d, ?_, hdp, hd10, post M d (fun u h7 h15 => by simp [M, h7, h15]) (by
      intro u a b c; rw [hdu u a b c, hVi])⟩
    exact s_jlt_t f0 (by simp only; rw [h10, m11]; exact hi)
      (s_const' f2 (m' := Function.update m 15 14) (by simp only; rw [c14])
      (s_jlt_t f3 (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h10]; exact hs)
      (s_op' f7 (m' := M) (by
        simp only [M]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), m13, h10,
          ev_add (by omega)]) hd)))
  · set M := Function.update (Function.update m 15 14) 7 (i + 2)
    have hx : M (i + 2) = Base (2 + i) := by
      simp only [M]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        mv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), Nat.add_comm]
    obtain ⟨d, hd, hdp, hd10, hdu⟩ := copy_tail (w := w) (W := W) (Q := Q) r hC M (i + 2) (Base (2 + i)) i
      (by simp [M]) hx (by simp [M, m3]) (by simp [M, m4]) (by simp [M, h10]) (by simp [M, m2]) hW (by omega)
    have hVi : Base (2 + i) % 2 ^ W = V i := by have := hV i hi; rwa [if_neg hs] at this
    refine ⟨13, by norm_num, d, ?_, hdp, hd10, post M d (fun u h7 h15 => by simp [M, h7, h15]) (by
      intro u a b c; rw [hdu u a b c, hVi])⟩
    exact s_jlt_t f0 (by simp only; rw [h10, m11]; exact hi)
      (s_const' f2 (m' := Function.update m 15 14) (by simp only; rw [c14])
      (s_jlt_f f3 (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h10]; exact hs)
      (s_op' f4 (m' := Function.update (Function.update m 15 14) 7 (i + 1)) (by
        simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h10,
          m2, ev_add (by omega)])
      (s_op' f5 (m' := M) (by
        simp only [M]; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          m2, ev_add (by omega), Function.update_idem])
      (s_jeq_t f6 rfl hd)))))

theorem copy_loop {w W : ℕ} {Q : List Instr} (r A L : ℕ) (Base V : ℕ → ℕ)
    (hC : ∀ k < 15, Q[r + k]? = (copyC r)[k]?)
    (hA : 16 ≤ A) (hAW : A + 14 ≤ 2 ^ W) (hLW : L + 2 ≤ 2 ^ W) (hw : 2 ^ W + L + 1 < 2 ^ w)
    (hB2 : Base 2 = 1) (hB3 : Base 3 = 2 ^ W) (hB4 : Base 4 = 2 ^ W - 1) (hB11 : Base 11 = L)
    (hB13 : Base 13 = A)
    (hV : ∀ i < L, (if i < 14 then Base (A + i) else Base (2 + i)) % 2 ^ W = V i) :
    ∀ k (c : Cfg) (i : ℕ), i + k = L → c.pc = r → c.mem 10 = i →
      (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        c.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + i then V (u - 2 ^ W - 1) else Base u) →
      ∃ t ≤ 13 * k + 2, ∃ d, Reach w Q c t d ∧ d.pc = r + 15 ∧
        ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
          d.mem u = if 2 ^ W + 1 ≤ u ∧ u ≤ 2 ^ W + L then V (u - 2 ^ W - 1) else Base u := by
  intro k
  induction k with
  | zero =>
    intro c i hi hc h10 hm
    obtain ⟨pc, m⟩ := c
    simp only at hc h10 hm ⊢; subst pc
    have f0 : Q[r]? = some (.jlt 10 11 (r + 2)) := by simpa [copyC] using hC 0 (by norm_num)
    have f1 : Q[r + 1]? = some (goto (r + 15)) := by simpa [copyC] using hC 1 (by norm_num)
    have m11 : m 11 = L := by
      rw [hm 11 (by decide) (by decide) (by decide) (by decide) (by decide), if_neg (by omega), hB11]
    obtain rfl : i = L := by omega
    exact ⟨2, by norm_num, _, s_jlt_f f0 (by simp only; omega) (s_jeq_t f1 rfl (Reach.refl _)), rfl, hm⟩
  | succ k ih =>
    intro c i hi hc h10 hm
    obtain ⟨t1, ht1, d1, hr1, hp1, h101, hm1⟩ := copy_iter (w := w) r A L Base V hC hA hAW hLW hw hB2 hB3 hB4
      hB11 hB13 hV c i hc h10 (by omega) hm
    obtain ⟨t2, ht2, d, hr2, hp2, hm2⟩ := ih d1 (i + 1) (by omega) hp1 h101 hm1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hm2⟩

theorem reloc_run (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w W n A : ℕ) (V : ℕ → ℕ)
    (hA : 16 ≤ A) (hAW : A + 14 ≤ 2 ^ W) (hLW : sh.L n + 2 ≤ 2 ^ W) (hw : 2 ^ W + sh.L n + 1 < 2 ^ w)
    (hα : sh.α < 2 ^ w)
    (c : Cfg) (hc : c.pc = 44 + sh.j) (h1 : c.mem 1 = n) (h2 : c.mem 2 = 1) (h3 : c.mem 3 = 2 ^ W)
    (h4 : c.mem 4 = 2 ^ W - 1) (h13 : c.mem 13 = A) (h14 : c.mem 14 = 0)
    (hV : ∀ i < sh.L n, (if i < 14 then c.mem (A + i) else c.mem (2 + i)) % 2 ^ W = V i)
    (hz : ∀ u, 2 ^ W < u → c.mem u = 0) :
    ∃ t ≤ 4 + sh.e + (13 * sh.L n + 2), ∃ d, Reach w (prog sh c' P) c t d ∧ d.pc = 63 + sh.j + sh.e ∧
      (∀ u, u < 16 → u ≠ 6 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 15 → d.mem u = c.mem u) ∧
      ∀ u < 2 ^ W, d.mem (2 ^ W + u) = if u = 0 then n else if u ≤ sh.L n then V (u - 1) else 0 := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 h3 h4 h13 h14 hV hz ⊢; subst pc
  set L := sh.L n with hL
  set H := 2 ^ W with hH
  have g0 : (prog sh c' P)[44 + sh.j]? = some (.op .add 6 3 14) := by
    have := fR sh c' P (k := 0) (by omega); rw [(r_pre sh _).1] at this; simpa using this
  have g1 : (prog sh c' P)[44 + sh.j + 1]? = some (.store 6 1) := by
    have := fR sh c' P (k := 1) (by omega); rw [(r_pre sh _).2.1] at this; simpa using this
  have g2 : (prog sh c' P)[44 + sh.j + 1 + 1]? = some (.const 11 sh.α) := by
    have := fR sh c' P (k := 2) (by omega); rw [(r_pre sh _).2.2] at this; simpa using this
  have gm : ∀ i < sh.e, (prog sh c' P)[44 + sh.j + 1 + 1 + 1 + i]? = some (.op .mul 11 11 1) := by
    intro i hi
    have := fR sh c' P (k := 3 + i) (by omega); rw [r_mul sh _ hi] at this
    rwa [show 44 + sh.j + 1 + 1 + 1 + i = 44 + sh.j + (3 + i) by omega]
  have g10 : (prog sh c' P)[44 + sh.j + 1 + 1 + 1 + sh.e]? = some (.const 10 0) := by
    have := fR sh c' P (k := 3 + sh.e) (by omega); rw [r_c10 sh _] at this
    rwa [show 44 + sh.j + 1 + 1 + 1 + sh.e = 44 + sh.j + (3 + sh.e) by omega]
  have hC : ∀ k < 15, (prog sh c' P)[(44 + sh.j + 4 + sh.e) + k]? = (copyC (44 + sh.j + 4 + sh.e))[k]? := by
    intro k hk
    have := fR sh c' P (k := 4 + sh.e + k) (by omega); rw [r_copy sh _] at this
    rwa [show 44 + sh.j + 4 + sh.e + k = 44 + sh.j + (4 + sh.e + k) by omega]
  have hH16 : 16 ≤ H := by omega
  set M2 := Function.update (Function.update m 6 H) H n with hM2
  set Base := Function.update (Function.update M2 11 L) 10 0 with hBase
  -- the straight part
  obtain ⟨⟨pd, D4⟩, hr4, hp4, hD4⟩ := mul_rep (w := w) (Q := prog sh c' P) (r := 11) (s := 1) (by decide) n sh.e
    (44 + sh.j + 1 + 1 + 1) sh.α ⟨44 + sh.j + 1 + 1 + 1, Function.update M2 11 sh.α⟩ rfl
    (by simp [hM2, Function.update_apply, h1] <;> omega) (by simp [Nat.mod_eq_of_lt hα]) gm
  simp only at hp4 hD4; subst hp4 hD4
  have hLw : sh.α * n ^ sh.e % 2 ^ w = L := by rw [hL, Shape.L]; exact Nat.mod_eq_of_lt (by rw [← Shape.L]; omega)
  rw [hLw, Function.update_idem] at hr4
  have hpre : Reach w (prog sh c' P) ⟨44 + sh.j, m⟩ (1 + 1 + 1 + sh.e + 1) ⟨44 + sh.j + 1 + 1 + 1 + sh.e + 1, Base⟩ := by
    have h5 : Reach w (prog sh c' P) ⟨44 + sh.j + 1 + 1 + 1 + sh.e, Function.update M2 11 L⟩ 1
        ⟨44 + sh.j + 1 + 1 + 1 + sh.e + 1, Base⟩ := s_const' g10 (by simp [hBase]) (Reach.refl _)
    have h6 := reach_trans hr4 h5
    have h7 := s_const' (c := ⟨44 + sh.j + 1 + 1, M2⟩) g2 (m' := Function.update M2 11 sh.α)
      (by simp only; rw [Nat.mod_eq_of_lt hα]) h6
    have h8 := s_store' (c := ⟨44 + sh.j + 1, Function.update m 6 H⟩) g1 (m' := M2)
      (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h1]) h7
    have h9 := s_op' (c := ⟨44 + sh.j, m⟩) g0 (m' := Function.update m 6 H)
      (by simp only; rw [h3, h14, ev_add (by omega), Nat.add_zero]) h8
    rw [show 1 + 1 + 1 + sh.e + 1 = sh.e + 1 + 1 + 1 + 1 by omega]; exact h9
  -- Base facts
  have bv : ∀ u, u ≠ 6 → u ≠ 10 → u ≠ 11 → u ≠ H → Base u = m u := by
    intro u a b c d; simp [hBase, hM2, Function.update_apply, a, b, c, d]
  obtain ⟨t, ht, d, hr, hp, hd⟩ := copy_loop (w := w) (W := W) (Q := prog sh c' P) (44 + sh.j + 4 + sh.e) A L Base V hC
    hA hAW hLW hw (by rw [bv 2 (by decide) (by decide) (by decide) (by omega), h2])
    (by rw [bv 3 (by decide) (by decide) (by decide) (by omega), h3])
    (by rw [bv 4 (by decide) (by decide) (by decide) (by omega), h4]) (by simp [hBase])
    (by rw [bv 13 (by decide) (by decide) (by decide) (by omega), h13])
    (by
      intro i hi
      rw [← hV i hi]
      by_cases hs : i < 14
      · rw [if_pos hs, if_pos hs, bv _ (by omega) (by omega) (by omega) (by omega)]
      · rw [if_neg hs, if_neg hs, bv _ (by omega) (by omega) (by omega) (by omega)])
    L ⟨44 + sh.j + 1 + 1 + 1 + sh.e + 1, Base⟩ 0 (by omega) (by simp only; omega) (by simp [hBase])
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

theorem fix_iter {w H N : ℕ} {Q : List Instr} (q : ℕ) (F : ℕ → ℕ) (hF : ∀ k < 13, Q[q + k]? = (fixB q)[k]?)
    (hH : 16 ≤ H) (hw : H + 1 + N + N < 2 ^ w)
    (hF2 : F 2 = 1) (hF3 : F 3 = H) (hF11 : F 11 = N) (hF14 : F 14 = 0)
    (c : Cfg) (i : ℕ) (hc : c.pc = q + 2) (h10 : c.mem 10 = i) (hi : i < N)
    (hm : ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
      c.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0 then 0 else F u) :
    ∃ t ≤ 9, ∃ d, Reach w Q c t d ∧ d.pc = q + 2 ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
        d.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + (i + 1) ∧ F (u - N) = 0 then 0 else F u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 hm ⊢; subst pc
  have mv : ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → u < H + 1 + N → m u = F u := by
    intro u a b c hu; rw [hm u a b c, if_neg (by omega)]
  have m2 : m 2 = 1 := by rw [mv 2 (by decide) (by decide) (by decide) (by omega), hF2]
  have m3 : m 3 = H := by rw [mv 3 (by decide) (by decide) (by decide) (by omega), hF3]
  have m11 : m 11 = N := by rw [mv 11 (by decide) (by decide) (by decide) (by omega), hF11]
  have m14 : m 14 = 0 := by rw [mv 14 (by decide) (by decide) (by decide) (by omega), hF14]
  have f2 : Q[q + 2]? = some (.jlt 10 11 (q + 4)) := by simpa [fixB] using hF 2 (by norm_num)
  have f4 : Q[q + 4]? = some (.op .add 9 3 10) := by simpa [fixB] using hF 4 (by norm_num)
  have f5 : Q[q + 4 + 1]? = some (.op .add 9 9 2) := by simpa [fixB] using hF 5 (by norm_num)
  have f6 : Q[q + 4 + 1 + 1]? = some (.load 8 9) := by simpa [fixB] using hF 6 (by norm_num)
  have f7 : Q[q + 4 + 1 + 1 + 1]? = some (.jeq 8 14 (q + 9)) := by simpa [fixB] using hF 7 (by norm_num)
  have f8 : Q[q + 4 + 1 + 1 + 1 + 1]? = some (goto (q + 11)) := by simpa [fixB] using hF 8 (by norm_num)
  have f9 : Q[q + 9]? = some (.op .add 9 9 11) := by simpa [fixB] using hF 9 (by norm_num)
  have f10 : Q[q + 9 + 1]? = some (.store 9 14) := by simpa [fixB] using hF 10 (by norm_num)
  have f11 : Q[q + 11]? = some (.op .add 10 10 2) := by simpa [fixB] using hF 11 (by norm_num)
  have f11' : Q[q + 9 + 1 + 1]? = some (.op .add 10 10 2) := by simpa [fixB] using hF 11 (by norm_num)
  have f12 : Q[q + 11 + 1]? = some (goto (q + 2)) := by simpa [fixB] using hF 12 (by norm_num)
  have f12' : Q[q + 9 + 1 + 1 + 1]? = some (goto (q + 2)) := by simpa [fixB] using hF 12 (by norm_num)
  set a := H + i + 1
  set x := F a
  have hx : m a = x := mv a (by omega) (by omega) (by omega) (by omega)
  set M3 := Function.update (Function.update m 9 a) 8 x
  have pre : ∀ k d, Reach w Q ⟨q + 4 + 1 + 1 + 1, M3⟩ k d → Reach w Q ⟨q + 2, m⟩ (k + 1 + 1 + 1 + 1) d := by
    intro k d h
    exact s_jlt_t f2 (by simp only; rw [h10, m11]; exact hi)
      (s_op' f4 (m' := Function.update m 9 (H + i)) (by simp only; rw [m3, h10, ev_add (by omega)])
      (s_op' f5 (m' := Function.update m 9 a) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), m2, ev_add (by omega),
          Function.update_idem])
      (s_load' f6 (m' := M3) (by simp only; rw [Function.update_self, Function.update_of_ne (by omega), hx]) h)))
  have M3v : ∀ u, u ≠ 8 → u ≠ 9 → M3 u = m u := fun u a b => by simp [M3, a, b]
  by_cases hz : x = 0
  · set M4 := Function.update (Function.update (Function.update M3 9 (a + N)) (a + N) 0) 10 (i + 1)
    refine ⟨9, by norm_num, ⟨q + 2, M4⟩, ?_, rfl, by simp [M4], ?_⟩
    · apply pre
      refine s_jeq_t f7 (by simp only; rw [M3v 14 (by decide) (by decide), m14]; simp [M3, hz]) ?_
      refine s_op' f9 (m' := Function.update M3 9 (a + N)) (by
        simp only; rw [M3v 11 (by decide) (by decide), m11]; simp only [M3]
        rw [Function.update_of_ne (by decide), Function.update_self, ev_add (by omega)]) ?_
      refine s_store' f10 (m' := Function.update (Function.update M3 9 (a + N)) (a + N) 0) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), M3v 14 (by decide) (by decide), m14]) ?_
      refine s_op' f11' (m' := M4) (by
        simp only [M4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by decide),
          M3v 10 (by decide) (by decide), h10, Function.update_of_ne (by omega), Function.update_of_ne (by decide),
          M3v 2 (by decide) (by decide), m2, ev_add (by omega)]) ?_
      exact s_jeq_t f12' rfl (Reach.refl _)
    · intro u h8 h9 h10'
      simp only [M4, Function.update_apply, h10', h9, if_false]
      by_cases hu : u = a + N
      · rw [if_pos hu, if_pos ⟨by omega, by omega, by rw [show u - N = a by omega]; exact hz⟩]
      · rw [if_neg hu, M3v u h8 h9, hm u h8 h9 h10']
        by_cases hc : H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0
        · rw [if_pos hc, if_pos ⟨hc.1, by omega, hc.2.2⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, by omega, h.2.2⟩)]
  · set M4 := Function.update M3 10 (i + 1)
    refine ⟨8, by norm_num, ⟨q + 2, M4⟩, ?_, rfl, by simp [M4], ?_⟩
    · apply pre
      refine s_jeq_f f7 (by simp only; rw [M3v 14 (by decide) (by decide), m14]; simp [M3, hz]) ?_
      refine s_jeq_t f8 rfl ?_
      refine s_op' f11 (m' := M4) (by
        simp only [M4]; rw [M3v 10 (by decide) (by decide), h10, M3v 2 (by decide) (by decide), m2,
          ev_add (by omega)]) ?_
      exact s_jeq_t f12 rfl (Reach.refl _)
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

theorem fix_loop {w H N : ℕ} {Q : List Instr} (q : ℕ) (F : ℕ → ℕ) (hF : ∀ k < 13, Q[q + k]? = (fixB q)[k]?)
    (hH : 16 ≤ H) (hw : H + 1 + N + N < 2 ^ w)
    (hF2 : F 2 = 1) (hF3 : F 3 = H) (hF11 : F 11 = N) (hF14 : F 14 = 0) :
    ∀ k (c : Cfg) (i : ℕ), i + k = N → c.pc = q + 2 → c.mem 10 = i →
      (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
        c.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + i ∧ F (u - N) = 0 then 0 else F u) →
      ∃ t ≤ 9 * k + 2, ∃ d, Reach w Q c t d ∧ d.pc = q + 13 ∧
        ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 →
          d.mem u = if H + 1 + N ≤ u ∧ u < H + 1 + N + N ∧ F (u - N) = 0 then 0 else F u := by
  intro k
  induction k with
  | zero =>
    intro c i hi hc h10 hm
    obtain ⟨pc, m⟩ := c
    simp only at hc h10 hm ⊢; subst pc
    have f2 : Q[q + 2]? = some (.jlt 10 11 (q + 4)) := by simpa [fixB] using hF 2 (by norm_num)
    have f3 : Q[q + 2 + 1]? = some (goto (q + 13)) := by simpa [fixB] using hF 3 (by norm_num)
    have m11 : m 11 = N := by rw [hm 11 (by decide) (by decide) (by decide), if_neg (by omega), hF11]
    obtain rfl : i = N := by omega
    exact ⟨2, by norm_num, _, s_jlt_f f2 (by simp only; omega) (s_jeq_t f3 rfl (Reach.refl _)), rfl, hm⟩
  | succ k ih =>
    intro c i hi hc h10 hm
    obtain ⟨t1, ht1, d1, hr1, hp1, h101, hm1⟩ := fix_iter q F hF hH hw hF2 hF3 hF11 hF14 c i hc h10 (by omega) hm
    obtain ⟨t2, ht2, d, hr2, hp2, hm2⟩ := ih d1 (i + 1) (by omega) hp1 h101 hm1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hm2⟩

theorem fix_run {w W : ℕ} {Q : List Instr} (q n : ℕ) (hF : ∀ k < 13, Q[q + k]? = (fixB q)[k]?)
    (hH : 16 ≤ 2 ^ W) (hw : 2 ^ W + 1 + n * n + n * n < 2 ^ w)
    (c : Cfg) (hc : c.pc = q) (h1 : c.mem 1 = n) (h2 : c.mem 2 = 1) (h3 : c.mem 3 = 2 ^ W) (h14 : c.mem 14 = 0) :
    ∃ t ≤ 9 * (n * n) + 4, ∃ d, Reach w Q c t d ∧ d.pc = q + 13 ∧
      (∀ u, u < 16 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → d.mem u = c.mem u) ∧
      ∀ u < 2 ^ W, d.mem (2 ^ W + u) =
        if n * n + 1 ≤ u ∧ u < 2 * (n * n) + 1 ∧ c.mem (2 ^ W + (u - n * n)) = 0 then 0 else c.mem (2 ^ W + u) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 h3 h14 ⊢; subst pc
  obtain ⟨N, hNd⟩ : ∃ N, N = n * n := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = 2 ^ W := ⟨_, rfl⟩
  rw [← hNd, ← hHd] at hw; rw [← hHd] at hH h3; rw [← hNd, ← hHd]
  have f0 : Q[q]? = some (.op .mul 11 1 1) := by simpa [fixB] using hF 0 (by norm_num)
  have f1 : Q[q + 1]? = some (.const 10 0) := by simpa [fixB] using hF 1 (by norm_num)
  set F := Function.update (Function.update m 11 N) 10 0
  have Fv : ∀ u, u ≠ 10 → u ≠ 11 → F u = m u := fun u a b => by simp [F, a, b]
  obtain ⟨t, ht, d, hr, hp, hd⟩ := fix_loop (w := w) (H := H) (N := N) (Q := Q) q F hF hH hw
    (by rw [Fv 2 (by decide) (by decide), h2]) (by rw [Fv 3 (by decide) (by decide), h3]) (by simp [F])
    (by rw [Fv 14 (by decide) (by decide), h14]) N ⟨q + 1 + 1, F⟩ 0 (by omega) rfl (by simp [F])
    (by intro u _ _ _; simp only; rw [if_neg (by omega)])
  refine ⟨t + 1 + 1, by omega, d, ?_, hp, ?_, ?_⟩
  · exact s_op' f0 (m' := Function.update m 11 N) (by simp only; rw [h1, ev_mul (by rw [← hNd]; omega), hNd])
      (s_const' f1 (m' := F) (by simp [F]) hr)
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

theorem add_rep {w : ℕ} {Q : List Instr} {rr s : ℕ} (hrs : rr ≠ s) (x : ℕ) :
    ∀ (J p y : ℕ) (c : Cfg), c.pc = p → c.mem s = x → c.mem rr = y →
      (∀ i < J, Q[p + i]? = some (.op .add rr rr s)) → y + J * x < 2 ^ w →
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
    have f0 : Q[p]? = some (.op .add rr rr s) := by simpa using hf 0 (by omega)
    have hx1 : x ≤ (J + 1) * x := Nat.le_mul_of_pos_left x (by omega)
    have e1 : y + x + J * x = y + (J + 1) * x := by ring
    obtain ⟨d, hd, hp, hm⟩ := ih (p + 1) (y + x) ⟨p + 1, Function.update m rr (y + x)⟩ rfl
      (by simp [Function.update_of_ne hrs.symm, hs]) (by simp)
      (fun i hi => by have := hf (i + 1) (by omega); rwa [show p + (i + 1) = p + 1 + i by omega] at this)
      (by omega)
    refine ⟨d, s_op' f0 (by simp only; rw [hr, hs, ev_add (by omega)]) hd, by rw [hp]; omega, ?_⟩
    rw [hm, Function.update_idem, e1]

def sxv (w W x : ℕ) : ℕ := if x < 2 ^ (W - 1) then x else x + 2 ^ w - 2 ^ W

theorem oneB_eq (g r q : ℕ) : oneB g r q = [Instr.const 9 g, .op .mul 9 9 0, .op .add 9 9 6] ++
    (List.replicate r (Instr.op .add 9 9 2) ++ ([Instr.load 8 9] ++ (sext (q + 4 + r) ++ ([Instr.op .add 9 7 0] ++
    (List.replicate r (Instr.op .add 9 9 1) ++ [Instr.store 9 8]))))) := by
  simp [oneB, List.append_assoc]

theorem ob_head (g r q : ℕ) : (oneB g r q)[0]? = some (.const 9 g) ∧ (oneB g r q)[1]? = some (.op .mul 9 9 0) ∧
    (oneB g r q)[2]? = some (.op .add 9 9 6) := by
  rw [oneB_eq]; exact ⟨rfl, rfl, rfl⟩

theorem ob_rep1 (g r q : ℕ) {i : ℕ} (hi : i < r) : (oneB g r q)[3 + i]? = some (.op .add 9 9 2) := by
  rw [oneB_eq, gr (j := i) (by simp <;> omega), gl (by simp; omega)]; simp [hi]

theorem ob_load (g r q : ℕ) : (oneB g r q)[3 + r]? = some (.load 8 9) := by
  rw [oneB_eq, gr (j := r) (by simp <;> omega), gr (j := 0) (by simp)]; rfl

theorem ob_sext (g r q : ℕ) {k : ℕ} (hk : k < 5) : (oneB g r q)[4 + r + k]? = (sext (q + 4 + r))[k]? := by
  rw [oneB_eq, gr (j := 1 + r + k) (by simp <;> omega), gr (j := 1 + k) (by simp <;> omega),
    gr (j := k) (by simp <;> omega), gl (by simp [sext]; omega)]

theorem ob_tail (g r q : ℕ) : (oneB g r q)[9 + r]? = some (.op .add 9 7 0) := by
  rw [oneB_eq, gr (j := 6 + r) (by simp <;> omega), gr (j := 6) (by simp <;> omega),
    gr (j := 5) (by simp <;> omega), gr (j := 0) (by simp [sext])]; rfl

theorem ob_rep2 (g r q : ℕ) {i : ℕ} (hi : i < r) : (oneB g r q)[10 + r + i]? = some (.op .add 9 9 1) := by
  rw [oneB_eq, gr (j := 7 + r + i) (by simp <;> omega), gr (j := 7 + i) (by simp <;> omega),
    gr (j := 6 + i) (by simp <;> omega), gr (j := 1 + i) (by simp [sext] <;> omega), gr (j := i) (by simp),
    gl (by simp; omega)]; simp [hi]

theorem ob_store (g r q : ℕ) : (oneB g r q)[10 + 2 * r]? = some (.store 9 8) := by
  rw [oneB_eq, gr (j := 7 + 2 * r) (by simp <;> omega), gr (j := 7 + r) (by simp <;> omega),
    gr (j := 6 + r) (by simp <;> omega), gr (j := 1 + r) (by simp [sext] <;> omega), gr (j := r) (by simp),
    gr (j := 0) (by simp)]; rfl

theorem blk_tail {w : ℕ} {Q : List Instr} (g r p : ℕ) (hB : ∀ k < 11 + 2 * r, Q[p + k]? = (oneB g r p)[k]?)
    (c : Cfg) (hc : c.pc = p + 9 + r) (I N : ℕ) (h0 : c.mem 0 = I) (h1 : c.mem 1 = N) (h7 : c.mem 7 = 2 * N + 2)
    (hout : 2 * N + 2 + I + r * N < 2 ^ w) :
    ∃ d, Reach w Q c (r + 2) d ∧ d.pc = p + 11 + 2 * r ∧
      d.mem = Function.update (Function.update c.mem 9 (2 * N + 2 + I + r * N)) (2 * N + 2 + I + r * N) (c.mem 8) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h0 h1 h7 ⊢; subst pc
  have fT : Q[p + 9 + r]? = some (.op .add 9 7 0) := by
    have := hB (9 + r) (by omega); rw [ob_tail] at this; rwa [show p + 9 + r = p + (9 + r) by omega]
  have fR : ∀ i < r, Q[p + 9 + r + 1 + i]? = some (.op .add 9 9 1) := fun i hi => by
    have := hB (10 + r + i) (by omega); rw [ob_rep2 g r p hi] at this
    rwa [show p + 9 + r + 1 + i = p + (10 + r + i) by omega]
  have fS : Q[p + 9 + r + 1 + r]? = some (.store 9 8) := by
    have := hB (10 + 2 * r) (by omega); rw [ob_store] at this
    rwa [show p + 9 + r + 1 + r = p + (10 + 2 * r) by omega]
  obtain ⟨⟨pd, D⟩, hr, hp, hD⟩ := add_rep (w := w) (Q := Q) (rr := 9) (s := 1) (by decide) N r (p + 9 + r + 1)
    (2 * N + 2 + I) ⟨p + 9 + r + 1, Function.update m 9 (2 * N + 2 + I)⟩ rfl (by simp [h1]) (by simp) fR
    (by rw [Nat.mul_comm]; omega)
  simp only at hp hD; subst hp hD
  rw [Function.update_idem] at hr
  have e1 : 2 * N + 2 + I + r * N = 2 * N + 2 + I + r * N := rfl
  have hS := s_store' (c := ⟨p + 9 + r + 1 + r, Function.update m 9 (2 * N + 2 + I + r * N)⟩) fS
    (m' := Function.update (Function.update m 9 (2 * N + 2 + I + r * N)) (2 * N + 2 + I + r * N) (m 8)) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide)]) (Reach.refl (w := w) (P := Q) _)
  have h2 := reach_trans hr hS
  have h3 := s_op' (c := ⟨p + 9 + r, m⟩) fT (m' := Function.update m 9 (2 * N + 2 + I)) (by
    simp only; rw [h7, h0, ev_add (by omega)]) h2
  refine ⟨⟨p + 9 + r + 1 + r + 1, Function.update (Function.update m 9 (2 * N + 2 + I + r * N))
    (2 * N + 2 + I + r * N) (m 8)⟩, ?_, by show p + 9 + r + 1 + r + 1 = p + 11 + 2 * r; omega, rfl⟩
  rw [show r + 2 = r + (0 + 1) + 1 by omega]; exact h3

theorem blk_run {w W : ℕ} {Q : List Instr} (g r p : ℕ) (hB : ∀ k < 11 + 2 * r, Q[p + k]? = (oneB g r p)[k]?)
    (c : Cfg) (hc : c.pc = p) (I N S x : ℕ)
    (h0 : c.mem 0 = I) (h1 : c.mem 1 = N) (h2 : c.mem 2 = 1) (h3 : c.mem 3 = 2 ^ W) (h6 : c.mem 6 = S)
    (h7 : c.mem 7 = 2 * N + 2) (hx : c.mem (S + g * I + r) = x) (hxH : x < 2 ^ W) (hW1 : 1 ≤ W) (hS9 : 9 < S)
    (hg : g < 2 ^ w) (hS : S + g * I + r < 2 ^ w) (hout : 2 * N + 2 + I + r * N < 2 ^ w)
    (hww : 2 ^ W + 2 ^ W ≤ 2 ^ w) :
    ∃ t ≤ 11 + 2 * r, ∃ d, Reach w Q c t d ∧ d.pc = p + 11 + 2 * r ∧
      d.mem (2 * N + 2 + I + r * N) = sxv w W x ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 2 * N + 2 + I + r * N → d.mem u = c.mem u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h0 h1 h2 h3 h6 h7 hx ⊢; subst pc
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨e0, e1, e2⟩ := ob_head g r p
  have fA : Q[p]? = some (.const 9 g) := by have := hB 0 (by omega); rw [e0] at this; simpa using this
  have fB : Q[p + 1]? = some (.op .mul 9 9 0) := by have := hB 1 (by omega); rwa [e1] at this
  have fC : Q[p + 1 + 1]? = some (.op .add 9 9 6) := by have := hB 2 (by omega); rwa [e2] at this
  have fR : ∀ i < r, Q[p + 1 + 1 + 1 + i]? = some (.op .add 9 9 2) := fun i hi => by
    have := hB (3 + i) (by omega); rw [ob_rep1 g r p hi] at this
    rwa [show p + 1 + 1 + 1 + i = p + (3 + i) by omega]
  have fL : Q[p + 1 + 1 + 1 + r]? = some (.load 8 9) := by
    have := hB (3 + r) (by omega); rw [ob_load] at this; rwa [show p + 1 + 1 + 1 + r = p + (3 + r) by omega]
  have fx : ∀ k < 5, Q[p + 1 + 1 + 1 + r + 1 + k]? = (sext (p + 4 + r))[k]? := fun k hk => by
    have := hB (4 + r + k) (by omega); rw [ob_sext g r p hk] at this
    rwa [show p + 1 + 1 + 1 + r + 1 + k = p + (4 + r + k) by omega]
  have fSh : Q[p + 1 + 1 + 1 + r + 1]? = some (.op .shr 9 3 2) := by simpa [sext] using fx 0 (by omega)
  have fJ : Q[p + 1 + 1 + 1 + r + 1 + 1]? = some (.jlt 8 9 (p + 4 + r + 5)) := by
    simpa [sext] using fx 1 (by omega)
  have fK : Q[p + 1 + 1 + 1 + r + 1 + 1 + 1]? = some (.const 9 0) := by simpa [sext] using fx 2 (by omega)
  have fSu : Q[p + 1 + 1 + 1 + r + 1 + 1 + 1 + 1]? = some (.op .sub 9 9 3) := by
    simpa [sext] using fx 3 (by omega)
  have fAd : Q[p + 1 + 1 + 1 + r + 1 + 1 + 1 + 1 + 1]? = some (.op .add 8 8 9) := by
    simpa [sext] using fx 4 (by omega)
  -- the head, up to the shift
  set a := S + g * I + r
  obtain ⟨⟨pd, D⟩, hr, hp, hD⟩ := add_rep (w := w) (Q := Q) (rr := 9) (s := 2) (by decide) 1 r (p + 1 + 1 + 1)
    (S + g * I) ⟨p + 1 + 1 + 1, Function.update m 9 (S + g * I)⟩ rfl (by simp [h2]) (by simp) fR (by omega)
  simp only at hp hD; subst hp hD
  rw [Function.update_idem, Nat.mul_one] at hr
  set m6 := Function.update (Function.update (Function.update m 9 a) 8 x) 9 (2 ^ (W - 1))
  have head : ∀ t d, Reach w Q ⟨p + 1 + 1 + 1 + r + 1 + 1, m6⟩ t d →
      Reach w Q ⟨p, m⟩ (r + (t + 1 + 1) + 1 + 1 + 1) d := by
    intro t d h
    have hS := s_op' (c := ⟨p + 1 + 1 + 1 + r + 1, Function.update (Function.update m 9 a) 8 x⟩) fSh (m' := m6)
      (by simp only; rw [Function.update_of_ne (show (3 : ℕ) ≠ 8 by decide),
        Function.update_of_ne (show (3 : ℕ) ≠ 9 by decide), h3,
        Function.update_of_ne (show (2 : ℕ) ≠ 8 by decide),
        Function.update_of_ne (show (2 : ℕ) ≠ 9 by decide), h2, ev_shr1, show 2 ^ W / 2 = 2 ^ (W - 1) by omega]) h
    have hL := s_load' (c := ⟨p + 1 + 1 + 1 + r, Function.update m 9 a⟩) fL
      (m' := Function.update (Function.update m 9 a) 8 x)
      (by simp only; rw [Function.update_self, Function.update_of_ne (by omega), hx]) hS
    have hR := reach_trans hr hL
    have hC := s_op' (c := ⟨p + 1 + 1, Function.update m 9 (g * I)⟩) fC (m' := Function.update m 9 (S + g * I))
      (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h6, ev_add (by omega),
        Function.update_idem, Nat.add_comm]) hR
    have hB' := s_op' (c := ⟨p + 1, Function.update m 9 g⟩) fB (m' := Function.update m 9 (g * I))
      (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h0, ev_mul (by
        rcases Nat.eq_zero_or_pos I with h | h
        · subst h; simp <;> omega
        · have : g ≤ g * I := Nat.le_mul_of_pos_right g h
          omega), Function.update_idem]) hC
    exact s_const' (c := ⟨p, m⟩) fA (m' := Function.update m 9 g) (by simp only; rw [Nat.mod_eq_of_lt hg]) hB'
  have m6v : ∀ u, u ≠ 8 → u ≠ 9 → m6 u = m u := fun u a b => by simp [m6, a, b]
  by_cases hs : x < 2 ^ (W - 1)
  · obtain ⟨d, hd, hdp, hdm⟩ := blk_tail (w := w) g r p hB ⟨p + 4 + r + 5, m6⟩ (by simp only; omega) I N
      (by simp only; rw [m6v 0 (by decide) (by decide), h0]) (by simp only; rw [m6v 1 (by decide) (by decide), h1])
      (by simp only; rw [m6v 7 (by decide) (by decide), h7]) hout
    refine ⟨r + (r + 2 + 1 + 1 + 1) + 1 + 1 + 1, by omega, d, head _ _ (s_jlt_t fJ (by simp [m6] <;> omega) hd),
      hdp, ?_, ?_⟩
    · rw [hdm]; simp only [Function.update_self]
      simp [m6, sxv, hs]
    · intro u a b c; rw [hdm]; simp only
      rw [Function.update_of_ne c, Function.update_of_ne b, m6v u a b]
  · set m9 := Function.update (Function.update m6 9 (2 ^ w - 2 ^ W)) 8 (x + 2 ^ w - 2 ^ W)
    obtain ⟨d, hd, hdp, hdm⟩ := blk_tail (w := w) g r p hB ⟨p + 1 + 1 + 1 + r + 1 + 1 + 1 + 1 + 1 + 1, m9⟩
      (by simp only; omega) I N
      (by simp only [m9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        m6v 0 (by decide) (by decide), h0])
      (by simp only [m9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        m6v 1 (by decide) (by decide), h1])
      (by simp only [m9]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        m6v 7 (by decide) (by decide), h7]) hout
    have hAd := s_op' (c := ⟨p + 1 + 1 + 1 + r + 1 + 1 + 1 + 1 + 1, Function.update m6 9 (2 ^ w - 2 ^ W)⟩) fAd
      (m' := m9) (by
        simp only [m9]; rw [Function.update_self, Function.update_of_ne (by decide)]
        have : m6 8 = x := by simp [m6]
        rw [this]
        congr 1
        show (x + (2 ^ w - 2 ^ W)) % 2 ^ w = x + 2 ^ w - 2 ^ W
        rw [Nat.mod_eq_of_lt (by omega)]; omega) hd
    have hSu := s_op' (c := ⟨p + 1 + 1 + 1 + r + 1 + 1 + 1 + 1, Function.update m6 9 0⟩) fSu
      (m' := Function.update m6 9 (2 ^ w - 2 ^ W)) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_idem]
        have : m6 3 = 2 ^ W := by rw [m6v 3 (by decide) (by decide), h3]
        rw [this]
        congr 1
        show (0 + 2 ^ w - 2 ^ W) % 2 ^ w = 2 ^ w - 2 ^ W
        rw [Nat.mod_eq_of_lt (by omega)]; omega) hAd
    have hK := s_const' (c := ⟨p + 1 + 1 + 1 + r + 1 + 1 + 1, m6⟩) fK (m' := Function.update m6 9 0)
      (by simp) hSu
    refine ⟨r + (r + 2 + 1 + 1 + 1 + 1 + 1 + 1) + 1 + 1 + 1, by omega, d,
      head _ _ (s_jlt_f fJ (by simp [m6] <;> omega) hK), hdp, ?_, ?_⟩
    · rw [hdm]; simp only [Function.update_self]
      simp [m9, sxv, hs]
    · intro u a b c; rw [hdm]; simp only
      rw [Function.update_of_ne c, Function.update_of_ne b]
      simp only [m9]; rw [Function.update_of_ne a, Function.update_of_ne b, m6v u a b]

theorem loopB_len1 (q : ℕ) : (loopB 1 q).length = 15 := by rw [loopB_1]; simp [oneB_len]
theorem loopB_len2 (q : ℕ) : (loopB 2 q).length = 28 := by rw [loopB_2]; simp [oneB_len]

theorem out_iter {w W : ℕ} {Q : List Instr} (g q N S : ℕ) (Base val : ℕ → ℕ) (hg : g = 1 ∨ g = 2)
    (hq : ∀ k < (loopB g q).length, Q[q + k]? = (loopB g q)[k]?)
    (hN : N = 1 ∨ 4 ≤ N) (hSN : 4 * N + 11 < S) (hSw : S + 2 * N < 2 ^ w) (hww : 2 ^ W + 2 ^ W ≤ 2 ^ w)
    (hW1 : 1 ≤ W)
    (hB1 : Base 1 = N) (hB2 : Base 2 = 1) (hB3 : Base 3 = 2 ^ W) (hB6 : Base 6 = S) (hB7 : Base 7 = 2 * N + 2)
    (hval : ∀ k < g * N, Base (S + k) = val k ∧ val k < 2 ^ W)
    (c : Cfg) (I : ℕ) (hc : c.pc = q) (hI : I < N) (h0 : c.mem 0 = I)
    (hA : ∀ u, u ≠ 0 → u ≠ 8 → u ≠ 9 → ¬ (2 * N + 2 ≤ u ∧ u < 2 * N + 2 + g * N) → c.mem u = Base u)
    (hO : ∀ I' < I, ∀ r < g, c.mem (2 * N + 2 + I' + r * N) = sxv w W (val (g * I' + r))) :
    ∃ t ≤ 27, ∃ d, Reach w Q c t d ∧ d.pc = q ∧ d.mem 0 = I + 1 ∧
      (∀ u, u ≠ 0 → u ≠ 8 → u ≠ 9 → ¬ (2 * N + 2 ≤ u ∧ u < 2 * N + 2 + g * N) → d.mem u = Base u) ∧
      (∀ I' < I + 1, ∀ r < g, d.mem (2 * N + 2 + I' + r * N) = sxv w W (val (g * I' + r))) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h0 hA hO ⊢; subst pc
  have hW2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW1
  have hgw : 2 < 2 ^ w := by omega
  have fJ : Q[q]? = some (.jlt 0 1 (q + 2)) := by
    have := hq 0 (by rcases hg with rfl | rfl <;> simp [loopB_len1, loopB_len2])
    rcases hg with rfl | rfl
    · rw [loopB_1] at this; simpa using this
    · rw [loopB_2] at this; simpa using this
  rcases hg with rfl | rfl
  · -- one group
    have r1 : m 1 = N := by rw [hA 1 (by decide) (by decide) (by decide) (by omega), hB1]
    have r2 : m 2 = 1 := by rw [hA 2 (by decide) (by decide) (by decide) (by omega), hB2]
    have r3 : m 3 = 2 ^ W := by rw [hA 3 (by decide) (by decide) (by decide) (by omega), hB3]
    have r6 : m 6 = S := by rw [hA 6 (by decide) (by decide) (by decide) (by omega), hB6]
    have r7 : m 7 = 2 * N + 2 := by rw [hA 7 (by decide) (by decide) (by decide) (by omega), hB7]
    have hB : ∀ k < 11 + 2 * 0, Q[(q + 2) + k]? = (oneB 1 0 (q + 2))[k]? := fun k hk => by
      have := hq (2 + k) (by rw [loopB_len1]; omega)
      rw [loopB_1, gr (j := k) (by simp <;> omega), gl (by rw [oneB_len]; omega)] at this
      rwa [show q + 2 + k = q + (2 + k) by omega]
    have fAdd : Q[q + 2 + 11 + 2 * 0]? = some (.op .add 0 0 2) := by
      have := hq 13 (by rw [loopB_len1]; omega)
      rw [loopB_1, gr (j := 11) (by simp), gr (j := 0) (by rw [oneB_len])] at this
      rwa [show q + 2 + 11 + 2 * 0 = q + 13 by omega]
    have fJe : Q[q + 2 + 11 + 2 * 0 + 1]? = some (.jeq 2 2 q) := by
      have := hq 14 (by rw [loopB_len1]; omega)
      rw [loopB_1, gr (j := 12) (by simp), gr (j := 1) (by rw [oneB_len])] at this
      rwa [show q + 2 + 11 + 2 * 0 + 1 = q + 14 by omega]
    have hv := hval (1 * I + 0) (by omega)
    have hx : m (S + 1 * I + 0) = val (1 * I + 0) := by
      rw [hA _ (by omega) (by omega) (by omega) (by omega), show S + 1 * I + 0 = S + (1 * I + 0) by omega, hv.1]
    obtain ⟨t0, ht0, ⟨pc0, M0⟩, hr0, hp0, hv0, hf0⟩ := blk_run (w := w) (W := W) 1 0 (q + 2) hB ⟨q + 2, m⟩ rfl
      I N S (val (1 * I + 0)) h0 r1 r2 r3 r6 r7 hx hv.2 hW1 (by omega) (by omega) (by omega) (by omega) hww
    simp only at hp0 hv0 hf0; subst hp0
    have e0 : M0 0 = I := by rw [hf0 0 (by decide) (by decide) (by omega), h0]
    have e2 : M0 2 = 1 := by rw [hf0 2 (by decide) (by decide) (by omega), r2]
    set M1 := Function.update M0 0 (I + 1)
    refine ⟨t0 + (0 + 1 + 1) + 1, by omega, ⟨q, M1⟩, ?_, rfl, by simp [M1], ?_, ?_⟩
    · have hrest := s_op' (c := ⟨q + 2 + 11 + 2 * 0, M0⟩) fAdd (m' := M1)
        (by simp only [M1]; rw [e0, e2, ev_add (by omega)]) (s_jeq_t fJe rfl (Reach.refl (w := w) (P := Q) _))
      exact s_jlt_t (c := ⟨q, m⟩) fJ (by simp only; rw [h0, r1]; exact hI) (reach_trans hr0 hrest)
    · intro u hu0 hu8 hu9 hno
      simp only [M1]
      rw [Function.update_of_ne hu0, hf0 u hu8 hu9 (by omega), hA u hu0 hu8 hu9 hno]
    · intro I' hI' r hr
      obtain rfl : r = 0 := by omega
      simp only [M1]
      rw [Function.update_of_ne (by omega)]
      by_cases hII : I' = I
      · subst hII; exact hv0
      · rw [hf0 _ (by omega) (by omega) (by omega), hO I' (by omega) 0 (by omega)]
  · -- two groups
    have r1 : m 1 = N := by rw [hA 1 (by decide) (by decide) (by decide) (by omega), hB1]
    have r2 : m 2 = 1 := by rw [hA 2 (by decide) (by decide) (by decide) (by omega), hB2]
    have r3 : m 3 = 2 ^ W := by rw [hA 3 (by decide) (by decide) (by decide) (by omega), hB3]
    have r6 : m 6 = S := by rw [hA 6 (by decide) (by decide) (by decide) (by omega), hB6]
    have r7 : m 7 = 2 * N + 2 := by rw [hA 7 (by decide) (by decide) (by decide) (by omega), hB7]
    have hB : ∀ k < 11 + 2 * 0, Q[(q + 2) + k]? = (oneB 2 0 (q + 2))[k]? := fun k hk => by
      have := hq (2 + k) (by rw [loopB_len2]; omega)
      rw [loopB_2, gr (j := k) (by simp <;> omega), gl (by rw [oneB_len]; omega)] at this
      rwa [show q + 2 + k = q + (2 + k) by omega]
    have hB' : ∀ k < 11 + 2 * 1, Q[(q + 2 + 11 + 2 * 0) + k]? = (oneB 2 1 (q + 2 + 11 + 2 * 0))[k]? := fun k hk => by
      have := hq (13 + k) (by rw [loopB_len2]; omega)
      rw [loopB_2, gr (j := 11 + k) (by simp <;> omega), gr (j := k) (by rw [oneB_len] <;> omega),
        gl (by rw [oneB_len]; omega)] at this
      rw [show q + 2 + 11 + 2 * 0 = q + 13 by omega, show q + 13 + k = q + (13 + k) by omega]; exact this
    have fAdd : Q[q + 2 + 11 + 2 * 0 + 11 + 2 * 1]? = some (.op .add 0 0 2) := by
      have := hq 26 (by rw [loopB_len2]; omega)
      rw [loopB_2, gr (j := 24) (by simp), gr (j := 13) (by rw [oneB_len]),
        gr (j := 0) (by rw [oneB_len])] at this
      rwa [show q + 2 + 11 + 2 * 0 + 11 + 2 * 1 = q + 26 by omega]
    have fJe : Q[q + 2 + 11 + 2 * 0 + 11 + 2 * 1 + 1]? = some (.jeq 2 2 q) := by
      have := hq 27 (by rw [loopB_len2]; omega)
      rw [loopB_2, gr (j := 25) (by simp), gr (j := 14) (by rw [oneB_len]),
        gr (j := 1) (by rw [oneB_len])] at this
      rwa [show q + 2 + 11 + 2 * 0 + 11 + 2 * 1 + 1 = q + 27 by omega]
    have hv := hval (2 * I + 0) (by omega)
    have hx : m (S + 2 * I + 0) = val (2 * I + 0) := by
      rw [hA _ (by omega) (by omega) (by omega) (by omega), show S + 2 * I + 0 = S + (2 * I + 0) by omega, hv.1]
    obtain ⟨t0, ht0, ⟨pc0, M0⟩, hr0, hp0, hv0, hf0⟩ := blk_run (w := w) (W := W) 2 0 (q + 2) hB ⟨q + 2, m⟩ rfl
      I N S (val (2 * I + 0)) h0 r1 r2 r3 r6 r7 hx hv.2 hW1 (by omega) (by omega) (by omega) (by omega) hww
    simp only at hp0 hv0 hf0; subst hp0
    have hv1 := hval (2 * I + 1) (by omega)
    have hx1 : M0 (S + 2 * I + 1) = val (2 * I + 1) := by
      rw [hf0 _ (by omega) (by omega) (by omega), hA _ (by omega) (by omega) (by omega) (by omega),
        show S + 2 * I + 1 = S + (2 * I + 1) by omega, hv1.1]
    obtain ⟨t1, ht1, ⟨pc1, M1⟩, hr1, hp1, hv1', hf1⟩ := blk_run (w := w) (W := W) 2 1 (q + 2 + 11 + 2 * 0) hB'
      ⟨q + 2 + 11 + 2 * 0, M0⟩ rfl I N S (val (2 * I + 1))
      (by simp only; rw [hf0 0 (by decide) (by decide) (by omega), h0]) (by simp only; rw [hf0 1 (by decide) (by decide) (by omega), r1])
      (by simp only; rw [hf0 2 (by decide) (by decide) (by omega), r2]) (by simp only; rw [hf0 3 (by decide) (by decide) (by omega), r3])
      (by simp only; rw [hf0 6 (by decide) (by decide) (by omega), r6]) (by simp only; rw [hf0 7 (by decide) (by decide) (by omega), r7])
      hx1 hv1.2 hW1 (by omega) (by omega) (by omega) (by omega) hww
    simp only at hp1 hv1' hf1; subst hp1
    have e0 : M1 0 = I := by
      rw [hf1 0 (by decide) (by decide) (by omega), hf0 0 (by decide) (by decide) (by omega), h0]
    have e2 : M1 2 = 1 := by
      rw [hf1 2 (by decide) (by decide) (by omega), hf0 2 (by decide) (by decide) (by omega), r2]
    set M2 := Function.update M1 0 (I + 1)
    refine ⟨t0 + (t1 + (0 + 1 + 1)) + 1, by omega, ⟨q, M2⟩, ?_, rfl, by simp [M2], ?_, ?_⟩
    · have hrest := s_op' (c := ⟨q + 2 + 11 + 2 * 0 + 11 + 2 * 1, M1⟩) fAdd (m' := M2)
        (by simp only [M2]; rw [e0, e2, ev_add (by omega)]) (s_jeq_t fJe rfl (Reach.refl (w := w) (P := Q) _))
      exact s_jlt_t (c := ⟨q, m⟩) fJ (by simp only; rw [h0, r1]; exact hI)
        (reach_trans hr0 (reach_trans hr1 hrest))
    · intro u hu0 hu8 hu9 hno
      simp only [M2]
      rw [Function.update_of_ne hu0, hf1 u hu8 hu9 (by omega), hf0 u hu8 hu9 (by omega), hA u hu0 hu8 hu9 hno]
    · intro I' hI' r hr
      simp only [M2]
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [Function.update_of_ne (by omega)]
        by_cases hII : I' = I
        · subst hII; rw [hf1 _ (by omega) (by omega) (by omega)]; exact hv0
        · rw [hf1 _ (by omega) (by omega) (by omega), hf0 _ (by omega) (by omega) (by omega),
            hO I' (by omega) 0 (by omega)]
      · rw [Function.update_of_ne (by omega)]
        by_cases hII : I' = I
        · subst hII; exact hv1'
        · rw [hf1 _ (by omega) (by omega) (by omega), hf0 _ (by omega) (by omega) (by omega),
            hO I' (by omega) 1 (by omega)]

theorem out_loop {w W : ℕ} {Q : List Instr} (g q N S : ℕ) (Base val : ℕ → ℕ) (hg : g = 1 ∨ g = 2)
    (hq : ∀ k < (loopB g q).length, Q[q + k]? = (loopB g q)[k]?)
    (hN : N = 1 ∨ 4 ≤ N) (hSN : 4 * N + 11 < S) (hSw : S + 2 * N < 2 ^ w) (hww : 2 ^ W + 2 ^ W ≤ 2 ^ w)
    (hW1 : 1 ≤ W)
    (hB1 : Base 1 = N) (hB2 : Base 2 = 1) (hB3 : Base 3 = 2 ^ W) (hB6 : Base 6 = S) (hB7 : Base 7 = 2 * N + 2)
    (hval : ∀ k < g * N, Base (S + k) = val k ∧ val k < 2 ^ W) :
    ∀ k (c : Cfg) (I : ℕ), I + k = N → c.pc = q → c.mem 0 = I →
      (∀ u, u ≠ 0 → u ≠ 8 → u ≠ 9 → ¬ (2 * N + 2 ≤ u ∧ u < 2 * N + 2 + g * N) → c.mem u = Base u) →
      (∀ I' < I, ∀ r < g, c.mem (2 * N + 2 + I' + r * N) = sxv w W (val (g * I' + r))) →
      ∃ t ≤ 27 * k + 1, ∃ d, Reach w Q c t d ∧ d.pc = q + 1 ∧
        ∀ I' < N, ∀ r < g, d.mem (2 * N + 2 + I' + r * N) = sxv w W (val (g * I' + r)) := by
  intro k
  induction k with
  | zero =>
    intro c I hI hc h0 hA hO
    obtain ⟨pc, m⟩ := c
    simp only at hc h0 hA hO ⊢; subst pc
    have fJ : Q[q]? = some (.jlt 0 1 (q + 2)) := by
      have := hq 0 (by rcases hg with rfl | rfl <;> simp [loopB_len1, loopB_len2])
      rcases hg with rfl | rfl
      · rw [loopB_1] at this; simpa using this
      · rw [loopB_2] at this; simpa using this
    have r1 : m 1 = N := by
      rw [hA 1 (by decide) (by decide) (by decide) (by omega), hB1]
    obtain rfl : I = N := by omega
    exact ⟨1, by omega, _, s_jlt_f fJ (by simp only; omega) (Reach.refl _), rfl, hO⟩
  | succ k ih =>
    intro c I hI hc h0 hA hO
    obtain ⟨t1, ht1, d1, hr1, hp1, h01, hA1, hO1⟩ := out_iter (w := w) (W := W) g q N S Base val hg hq hN hSN hSw
      hww hW1 hB1 hB2 hB3 hB6 hB7 hval c I hc (by omega) h0 hA hO
    obtain ⟨t2, ht2, d, hr2, hp2, hO2⟩ := ih d1 (I + 1) (by omega) hp1 h01 hA1 hO1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hO2⟩

theorem exits_halt1 (sh : Shape) (E : ℕ) : (exits sh E)[1]? = some .halt := by
  rcases h : sh.out with _ | g
  · rw [exits_none sh E h]; rfl
  · rw [exits_some sh E g h]; rfl

theorem exit_dec (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) (hw : 1 < 2 ^ w) (hout : sh.out = none)
    (v : Bool) (d : Cfg) (hp : d.pc = S sh c' + 17 * P.length + (if v then 3 else 0)) :
    ∃ t ≤ 1, ∃ d', Reach w (prog sh c' P) d t d' ∧ step w (prog sh c' P) d' = none ∧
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
    exact ⟨1, le_rfl, _, s_const x0 (Reach.refl _), step_halt x1, by simp⟩
  · have x0 : (prog sh c' P)[S sh c' + 17 * P.length + (if true = true then 3 else 0)]? = some (.const 0 1) := by
      simpa using ex 3
    have x1 : (prog sh c' P)[S sh c' + 17 * P.length + (if true = true then 3 else 0) + 1]? = some .halt := by
      simp only [if_true]; rw [show S sh c' + 17 * P.length + 3 + 1 = S sh c' + 17 * P.length + 4 by omega]
      simpa using ex 4
    exact ⟨1, le_rfl, _, s_const x0 (Reach.refl _), step_halt x1, by simp [Nat.mod_eq_of_lt hw]⟩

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
    (xs : List ℤ) (hpres : ∀ i < n * n, xs.getD i 0 = 0 ∨ xs.getD i 0 = 1) (R : ℕ → ℕ) (u : ℕ)
    (hR : ∀ u', u' ≤ u → R u' = if u' = 0 then n else if u' ≤ sh.L n then (BitVec.ofInt W (xs.getD (u' - 1) 0)).toNat
      else 0) :
    (if n * n + 1 ≤ u ∧ u < 2 * (n * n) + 1 ∧ R (u - n * n) = 0 then 0 else R u) =
      if u = 0 then n else if u ≤ sh.L n then (BitVec.ofInt W (fixList sh n xs (u - 1))).toNat else 0 := by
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
    have hRN : R (u - n * n) = (BitVec.ofInt W (xs.getD (u - 1 - n * n) 0)).toNat := by
      rw [hR _ (by omega), if_neg (by omega), if_pos (by omega)]
      congr 3; omega
    have hRu : R u = (BitVec.ofInt W (xs.getD (u - 1) 0)).toNat := by
      rw [hR u le_rfl, if_neg hu0, if_pos hle]
    rw [hRN, hRu, if_neg hu0, if_pos hle]
    rcases hpres (u - 1 - n * n) (by omega) with h0 | h1
    · rw [h0, if_pos ⟨hr.1, hr.2, by simp⟩]
      unfold fixList; rw [if_pos ⟨hf, by omega, by omega, h0⟩]; simp
    · rw [h1, h1W, if_neg (fun h => by omega)]
      unfold fixList; rw [if_neg (fun h => by rw [h.2.2.2] at h1; exact absurd h1 (by norm_num))]
  · rw [if_neg (fun h => hr ⟨h.1, h.2.1⟩), hR u le_rfl]
    split_ifs with h0 h2
    · rfl
    · unfold fixList; rw [if_neg (fun h => hr ⟨by omega, by omega⟩)]
    · rfl

theorem nofix_region (sh : Shape) (W n : ℕ) (hf : sh.fix = false) (xs : List ℤ) (u : ℕ) :
    (if u = 0 then n else if u ≤ sh.L n then (BitVec.ofInt W (xs.getD (u - 1) 0)).toNat else 0) =
      if u = 0 then n else if u ≤ sh.L n then (BitVec.ofInt W (fixList sh n xs (u - 1))).toNat else 0 := by
  simp [fixList, hf]

def tailB : List Instr :=
  [Instr.op .add 6 6 3, .op .add 6 6 2, .op .mul 9 1 1, .op .add 7 9 9, .op .add 7 7 2, .op .add 7 7 2,
   .op .add 1 9 14, .const 0 0]

theorem preB_eq (sh : Shape) : preB sh = [Instr.halt, .halt, .halt, .const 6 sh.α] ++
    (List.replicate sh.e (Instr.op .mul 6 6 1) ++ tailB) := by
  simp [preB, tailB, List.append_assoc]

theorem pb_c (sh : Shape) : (preB sh)[3]? = some (.const 6 sh.α) := by rw [preB_eq]; rfl

theorem pb_m (sh : Shape) {i : ℕ} (hi : i < sh.e) : (preB sh)[4 + i]? = some (.op .mul 6 6 1) := by
  rw [preB_eq, gr (j := i) (by simp <;> omega), gl (by simp; omega)]; simp [hi]

theorem pb_t (sh : Shape) (k : ℕ) : (preB sh)[4 + sh.e + k]? = tailB[k]? := by
  rw [preB_eq, gr (j := sh.e + k) (by simp <;> omega), gr (j := k) (by simp)]

theorem toInt_small {W u : ℕ} (hW : 1 ≤ W) (h : u < 2 ^ (W - 1)) : (BitVec.ofNat W u).toInt = u := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem exit_out (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n g : ℕ) (hout : sh.out = some g)
    (hg : g = 1 ∨ g = 2) (hW1 : 1 ≤ W) (hn : 1 ≤ n)
    (hsz : 4 * (n * n) + 16 + sh.L n + g * (n * n) < 2 ^ (W - 1)) (hαL : sh.α ≤ sh.L n)
    (v : Bool) (m' : ℤ → BitVec W) (d : Cfg) (hp : d.pc = S sh c' + 17 * P.length + (if v then 3 else 0))
    (hR : Regs W n d.mem) (hI : Inv W m' d.mem) :
    ∃ t ≤ 10 + sh.e + 27 * (n * n), ∃ d', Reach (2 * W) (prog sh c' P) d t d' ∧
      step (2 * W) (prog sh c' P) d' = none ∧ OutOK sh W n v m' d'.mem := by
  obtain ⟨E, hE⟩ : ∃ E, E = S sh c' + 17 * P.length := ⟨_, rfl⟩
  rw [← hE] at hp
  have ex : ∀ k, (prog sh c' P)[E + k]? = (exits sh E)[k]? := fun k => by rw [hE]; exact prog_exits sh c' P k
  have exs := exits_some sh E g hout
  rw [preB_len] at exs
  obtain ⟨pc, m⟩ := d
  simp only at hp; subst hp
  obtain ⟨r1, r2, r3, r4, r5, r14⟩ := hR
  simp only at r1 r2 r3 r4 r5 r14 hI
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hPP : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW1
  have hww : 2 ^ W + 2 ^ W ≤ 2 ^ (2 * W) := by rw [hPP]; nlinarith
  have hN1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNN : n * n = 1 ∨ 4 ≤ n * n := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
    · left; subst h; rfl
    · right; nlinarith
  have hgN : n * n ≤ g * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
  have hgN2 : g * (n * n) ≤ 2 * (n * n) := Nat.mul_le_mul_right _ (by omega)
  cases v
  · -- reject: halt at once
    refine ⟨0, by omega, _, Reach.refl _, step_halt ?_, ?_⟩
    · simp only [if_false, Bool.false_eq_true, Nat.add_zero]
      have := ex 0; rw [exs] at this; simpa [preB] using this
    · unfold OutOK; rw [hout]; intro h; cases h
  · simp only [if_true]
    set L := sh.L n with hL
    set N := n * n with hNd
    set H := 2 ^ W with hH
    set w := 2 * W with hw
    have x3 : (prog sh c' P)[E + 3]? = some (.const 6 sh.α) := by rw [ex, exs, gl (by rw [preB_len]; omega), pb_c]
    have xm : ∀ i < sh.e, (prog sh c' P)[E + 3 + 1 + i]? = some (.op .mul 6 6 1) := fun i hi => by
      rw [show E + 3 + 1 + i = E + (4 + i) by omega, ex, exs, gl (by simp [preB_len]; omega), pb_m sh hi]
    have xt : ∀ k < 8, (prog sh c' P)[E + 3 + 1 + sh.e + k]? = tailB[k]? := fun k hk => by
      rw [show E + 3 + 1 + sh.e + k = E + (4 + sh.e + k) by omega, ex, exs,
        gl (by simp [preB_len]; omega), pb_t]
    have t0 : (prog sh c' P)[E + 3 + 1 + sh.e]? = some (.op .add 6 6 3) := by simpa [tailB] using xt 0 (by omega)
    have t1 : (prog sh c' P)[E + 3 + 1 + sh.e + 1]? = some (.op .add 6 6 2) := by simpa [tailB] using xt 1 (by omega)
    have t2 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1]? = some (.op .mul 9 1 1) := by
      simpa [tailB] using xt 2 (by omega)
    have t3 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1]? = some (.op .add 7 9 9) := by
      simpa [tailB] using xt 3 (by omega)
    have t4 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1 + 1]? = some (.op .add 7 7 2) := by
      simpa [tailB] using xt 4 (by omega)
    have t5 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1]? = some (.op .add 7 7 2) := by
      simpa [tailB] using xt 5 (by omega)
    have t6 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1]? = some (.op .add 1 9 14) := by
      simpa [tailB] using xt 6 (by omega)
    have t7 : (prog sh c' P)[E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1 + 1]? = some (.const 0 0) := by
      simpa [tailB] using xt 7 (by omega)
    have hq : ∀ k < (loopB g (E + (12 + sh.e))).length,
        (prog sh c' P)[(E + (12 + sh.e)) + k]? = (loopB g (E + (12 + sh.e)))[k]? := fun k _ => by
      rw [show E + (12 + sh.e) + k = E + ((preB sh).length + k) by rw [preB_len]; omega, ex, exs,
        gr (j := k) (by rw [preB_len])]
    have hαw : sh.α < 2 ^ w := by omega
    -- the straight part before the loop
    obtain ⟨⟨pd, D⟩, hr2, hp2, hD⟩ := mul_rep (w := w) (Q := prog sh c' P) (r := 6) (s := 1) (by decide) n sh.e
      (E + 3 + 1) sh.α ⟨E + 3 + 1, Function.update m 6 sh.α⟩ rfl (by simp [r1])
      (by simp [Nat.mod_eq_of_lt hαw]) xm
    simp only at hp2 hD; subst hp2 hD
    have hLw : sh.α * n ^ sh.e % 2 ^ w = L := by
      rw [hL, Shape.L]; exact Nat.mod_eq_of_lt (by rw [← Shape.L]; omega)
    rw [hLw, Function.update_idem] at hr2
    set M2 := Function.update m 6 (L + H + 1)
    set M3 := Function.update M2 9 N
    set M6 := Function.update M3 7 (N + N + 1 + 1)
    set M8 := Function.update (Function.update M6 1 N) 0 0
    have hst : Reach w (prog sh c' P) ⟨E + 3 + 1 + sh.e, Function.update m 6 L⟩ 8
        ⟨E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, M8⟩ := by
      refine s_op' t0 (m' := Function.update m 6 (L + H)) (by
        simp only; rw [Function.update_self, Function.update_of_ne (by decide), r3, ev_add (by omega),
          Function.update_idem]) ?_
      refine s_op' t1 (m' := M2) (by
        simp only [M2]; rw [Function.update_self, Function.update_of_ne (by decide), r2, ev_add (by omega),
          Function.update_idem]) ?_
      refine s_op' t2 (m' := M3) (by
        simp only [M3, M2]; rw [Function.update_of_ne (by decide), r1, ev_mul (by omega)]) ?_
      refine s_op' t3 (m' := Function.update M3 7 (N + N)) (by
        simp only [M3]; rw [Function.update_self, ev_add (by omega)]) ?_
      refine s_op' t4 (m' := Function.update M3 7 (N + N + 1)) (by
        simp only [M3, M2]; rw [Function.update_self, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide), r2, ev_add (by omega),
          Function.update_idem]) ?_
      refine s_op' t5 (m' := M6) (by
        simp only [M6, M3, M2]; rw [Function.update_self, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide), r2, ev_add (by omega),
          Function.update_idem]) ?_
      refine s_op' t6 (m' := Function.update M6 1 N) (by
        simp only [M6, M3, M2]; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          r14]; simp only [evalOp, Nat.add_zero, Nat.mod_eq_of_lt (show N < 2 ^ w by omega)]) ?_
      refine s_const' t7 (m' := M8) (by simp [M8]) ?_
      exact Reach.refl _
    have hpre := reach_trans hr2 hst
    have hpre' := s_const' (c := ⟨E + 3, m⟩) x3 (m' := Function.update m 6 sh.α)
      (by simp only; rw [Nat.mod_eq_of_lt hαw]) hpre
    -- the loop
    have M8v : ∀ u, u ≠ 0 → u ≠ 1 → u ≠ 6 → u ≠ 7 → u ≠ 9 → M8 u = m u := fun u a b c e f => by
      simp [M8, M6, M3, M2, a, b, c, e, f]
    set S' := L + H + 1
    have hval : ∀ k < g * N, M8 (S' + k) = (m' ((1 + L + k : ℕ) : ℤ)).toNat ∧
        (m' ((1 + L + k : ℕ) : ℤ)).toNat < 2 ^ W := by
      intro k hk
      refine ⟨?_, (m' _).isLt⟩
      rw [M8v _ (by omega) (by omega) (by omega) (by omega) (by omega),
        show S' + k = H + (1 + L + k) by omega, hI (1 + L + k) (by omega), toInt_small hW1 (by omega)]
    obtain ⟨t, ht, d, hr, hpd, hO⟩ := out_loop (w := w) (W := W) (Q := prog sh c' P) g (E + (12 + sh.e)) N S' M8
      (fun k => (m' ((1 + L + k : ℕ) : ℤ)).toNat) hg hq hNN (by omega) (by omega) hww hW1
      (by simp [M8]) (by rw [M8v 2 (by decide) (by decide) (by decide) (by decide) (by decide), r2])
      (by rw [M8v 3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
      (by simp [M8, M6, M3, M2, S']) (by simp [M8, M6, M3]; omega) hval N
      ⟨E + 3 + 1 + sh.e + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, M8⟩ 0 (by omega) (by simp only; omega) (by simp [M8])
      (fun u _ _ _ _ => rfl) (fun I' hI' => absurd hI' (by omega))
    have xh : (prog sh c' P)[d.pc]? = some .halt := by
      rw [hpd, hq 1 (by rcases hg with rfl | rfl <;> simp [loopB_len1, loopB_len2])]
      rcases hg with rfl | rfl
      · rw [loopB_1]; rfl
      · rw [loopB_2]; rfl
    refine ⟨sh.e + 8 + 1 + t, by omega, d, reach_trans hpre' hr, step_halt xh, ?_⟩
    unfold OutOK; rw [hout]
    intro _ I hI r hr
    rw [show 2 + 2 * N + r * N + I = 2 * N + 2 + I + r * N by ring, hO I hI r hr]
    simp only [sxv]
    rw [show 1 + L + (g * I + r) = 1 + L + g * I + r by ring]
    exact sx_enc hW1 _

theorem memX_two {w : ℕ} (n : ℕ) (xs : List ℤ) (i : ℕ) :
    memOfList ([0, n] ++ xs.map (enc w)) (i + 2) = enc w (xs.getD i 0) := by
  simp only [memOfList, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp), show i + 2 - [0, n].length = i by simp, List.getElem?_map]
  cases xs[i]? <;> simp [enc]

theorem memX_big {w : ℕ} (n : ℕ) (xs : List ℤ) (u : ℕ) (hu : 2 + xs.length ≤ u) :
    memOfList ([0, n] ++ xs.map (enc w)) u = 0 := by
  simp only [memOfList, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem tgt_zero' (S np : ℕ) : tgt S np 0 = S := by unfold tgt; split_ifs <;> omega

end Fr

open ReaderB3S

/-- n = 0: the first instruction jumps to a halt; cell 0 stays 0. -/
theorem zero (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) :
    step w (prog sh c' P) (runFor w (prog sh c' P) 1 (memOfList [0, 0])) = none ∧
      (runFor w (prog sh c' P) 1 (memOfList [0, 0])).mem 0 = 0 := by
  have h1 : step w (prog sh c' P) ⟨0, memOfList [0, 0]⟩ =
      some ⟨S sh c' + 17 * P.length + 1, memOfList [0, 0]⟩ := by
    simp [step, Fr.prog_zero, memOfList]
  have hr : runFor w (prog sh c' P) 1 (memOfList [0, 0]) = ⟨S sh c' + 17 * P.length + 1, memOfList [0, 0]⟩ := by
    simp [runFor, h1]
  rw [hr]
  refine ⟨Fr.step_halt ?_, by simp [memOfList]⟩
  show (prog sh c' P)[S sh c' + 17 * P.length + 1]? = some .halt
  rw [Fr.prog_exits, Fr.exits_halt1]

/-- n ≥ 1: bootstrap, word size, relocation, fix pass, body, exits. -/
theorem solve (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hc' : 1 ≤ c')
    (hWdef : W = c' * (Nat.log 2 n + 1)) (hW : 2 ≤ W) (hN : A4C.NamesOK W P) (hn : 1 ≤ n)
    (he : sh.e ≤ 2) (hj : 16 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j) (hg : ∀ g, sh.out = some g → 1 ≤ g ∧ g ≤ 2)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n) ∧ sh.out = some 2)
    (hsz : 2 ^ sh.j * (n * n) + 16 + sh.L n + sh.M n < 2 ^ (W - 1))
    (xs : List ℤ) (hlen : xs.length = sh.L n)
    (hpres : sh.fix = true → ∀ i < n * n, xs.getD i 0 = 0 ∨ xs.getD i 0 = 1)
    (inp : List ℤ) (hinp : inp.length = sh.L n ∧ ∀ i < sh.L n, inp.getD i 0 = fixList sh n xs i)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 17 * t + overhead sh n,
      step (2 * W) (prog sh c' P) (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))) = none ∧
      OutOK sh W n v m' (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))).mem := by
  obtain ⟨hinpl, hinpv⟩ := hinp
  -- sizes
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hPP : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have hN1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hjA : 16 * (n * n) ≤ 2 ^ sh.j * (n * n) := Nat.mul_le_mul_right _ hj.1
  have hne : n ^ sh.e ≤ n * n := by
    calc n ^ sh.e ≤ n ^ 2 := Nat.pow_le_pow_right hn he
      _ = n * n := sq n
  have hLA : sh.L n + 2 * (n * n) ≤ 2 ^ sh.j * (n * n) := by
    have h1 : sh.L n ≤ sh.α * (n * n) := by unfold Shape.L; exact Nat.mul_le_mul_left _ hne
    have h2 : (sh.α + 2) * (n * n) ≤ 2 ^ sh.j * (n * n) := Nat.mul_le_mul_right _ hj.2
    nlinarith
  have hαL : sh.α ≤ sh.L n := by
    unfold Shape.L; exact Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < n) _)
  have h16 : 16 < 2 ^ (W - 1) := by omega
  have hnN : n ≤ n * n := Nat.le_mul_self n
  have hW4 : 4 ≤ W := by
    by_contra hc
    have : 2 ^ (W - 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hW1 : 1 ≤ W := by omega
  have hww : 2 ^ W + 2 ^ W ≤ 2 ^ (2 * W) := by
    rw [hPP]; have : 2 ≤ 2 ^ W := by omega
    nlinarith
  set A := 2 ^ sh.j * (n * n) with hAdef
  set L := sh.L n with hLdef
  set X := memOfList ([0, n] ++ xs.map (enc (2 * W))) with hX
  have hX0 : X 0 = 0 := by simp [hX, memOfList]
  have hX1 : X 1 = n := by simp [hX, memOfList]
  -- step 0 and the bootstrap
  have r0 : Reach (2 * W) (prog sh c' P) ⟨0, X⟩ 1 ⟨1, X⟩ :=
    Fr.s_jeq_f (Fr.prog_zero sh c' P) (by simp only; omega) (Reach.refl _)
  obtain ⟨d1, hr1, hp1, h11, h12, h113, h114, hsv, hlow, hhigh⟩ :=
    Fr.boot_run sh c' P (2 * W) n X hX1 (by omega) (by omega)
  obtain ⟨d2, hr2, hp2, h23, h24, h25, hf2⟩ := Fr.wsize_run (w := 2 * W) (Q := prog sh c' P) c' (33 + sh.j) n W
    hn hWdef hc' hww (fun k hk => Fr.fW sh c' P hk) d1 hp1 h11 h12 h114
  have g2 : ∀ u, 16 ≤ u → d2.mem u = d1.mem u := fun u hu => hf2 u (by omega) (by omega) (by omega) (by omega) (by omega)
  -- relocation
  obtain ⟨t3, ht3, d3, hr3, hp3, hf3, hreg3⟩ := Fr.reloc_run sh c' P (2 * W) W n A
    (fun i => (BitVec.ofInt W (xs.getD i 0)).toNat) (by omega) (by omega) (by omega) (by omega) (by omega)
    d2 (by rw [hp2]; omega)
    (by rw [hf2 1 (by decide) (by decide) (by decide) (by decide) (by decide), h11])
    (by rw [hf2 2 (by decide) (by decide) (by decide) (by decide) (by decide), h12]) h23 h24
    (by rw [hf2 13 (by decide) (by decide) (by decide) (by decide) (by decide), h113])
    (by rw [hf2 14 (by decide) (by decide) (by decide) (by decide) (by decide), h114])
    (by
      intro i hi
      by_cases hs : i < 14
      · rw [if_pos hs, g2 _ (by omega), hsv i hs, hX, Fr.memX_two, Fr.enc_mod]
      · rw [if_neg hs, g2 _ (by omega), hlow _ (by omega) (by omega), Nat.add_comm, hX, Fr.memX_two, Fr.enc_mod])
    (by
      intro u hu
      rw [g2 u (by omega), hhigh u (by omega), hX, Fr.memX_big n xs u (by omega)])
  have r3 : ∀ u, u < 16 → u ≠ 6 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 15 → u ≠ 3 → u ≠ 4 → u ≠ 5 →
      u ≠ 12 → d3.mem u = d1.mem u := fun u a b c e f g h i j k l m => by
    rw [hf3 u a b c e f g h i, hf2 u j k l h m]
  have hr03 := reach_trans (reach_trans (reach_trans r0 hr1) hr2) hr3
  -- the configuration at the body's start
  obtain ⟨ts, hts, s, hrs, hps, hRs, hIs⟩ : ∃ ts ≤ 1 + (32 + sh.j) + (8 + 4 * (Nat.log 2 n + 1)) +
      (4 + sh.e + (13 * L + 2)) + (if sh.fix then 9 * (n * n) + 4 else 0), ∃ s : Cfg,
      Reach (2 * W) (prog sh c' P) ⟨0, X⟩ ts s ∧ s.pc = S sh c' ∧ Regs W n s.mem ∧
      Inv W (EndStatement.loadWords W ((n : Int) :: inp)) s.mem := by
    by_cases hf : sh.fix = true
    · obtain ⟨hLf, -⟩ := hfix hf
      obtain ⟨t4, ht4, d4, hr4, hp4, hf4, hreg4⟩ := Fr.fix_run (w := 2 * W) (W := W) (Q := prog sh c' P)
        (63 + sh.j + sh.e) n (fun k hk => Fr.fF sh c' P hf hk) (by omega) (by omega) d3 hp3
        (by rw [r3 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), h11])
        (by rw [r3 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), h12])
        (by rw [hf3 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h23])
        (by rw [r3 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), h114])
      refine ⟨_, ?_, d4, reach_trans hr03 hr4, by rw [hp4, Fr.S_eq, if_pos hf], ?_, ?_⟩
      · rw [if_pos hf]; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hf4 1 (by omega) (by decide) (by decide) (by decide) (by decide), r3 1 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), h11]
        · rw [hf4 2 (by omega) (by decide) (by decide) (by decide) (by decide), r3 2 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), h12]
        · rw [hf4 3 (by omega) (by decide) (by decide) (by decide) (by decide), hf3 3 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h23]
        · rw [hf4 4 (by omega) (by decide) (by decide) (by decide) (by decide), hf3 4 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h24]
        · rw [hf4 5 (by omega) (by decide) (by decide) (by decide) (by decide), hf3 5 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h25]
        · rw [hf4 14 (by omega) (by decide) (by decide) (by decide) (by decide), r3 14 (by omega) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), h114]
      · apply Fr.inv_of W n L hW1 (by omega) inp hinpl (fixList sh n xs) hinpv
        intro u hu
        rw [hreg4 u hu]
        exact Fr.fix_region sh W n hW1 hf hLf xs (hpres hf) (fun u => d3.mem (2 ^ W + u)) u
          (fun u' hu' => hreg3 u' (by omega))
    · have hf' : sh.fix = false := by simpa using hf
      refine ⟨_, ?_, d3, hr03, by rw [hp3, Fr.S_eq, if_neg hf, Nat.add_zero], ?_, ?_⟩
      · rw [if_neg hf]; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r3 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide), h11]
        · rw [r3 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide), h12]
        · rw [hf3 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h23]
        · rw [hf3 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h24]
        · rw [hf3 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h25]
        · rw [r3 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide), h114]
      · apply Fr.inv_of W n L hW1 (by omega) inp hinpl (fixList sh n xs) hinpv
        intro u hu
        rw [hreg3 u hu]
        exact Fr.nofix_region sh W n hf' xs u
  -- the body
  obtain ⟨t1, ht1, d5, hr5, hp5, hR5, hI5⟩ := core sh c' P W n hW4 hN t 0 _ v m' hex s
    (by rw [hps, Fr.tgt_zero']) hRs hIs
  have hall := reach_trans hrs hr5
  -- the exits
  have hfinal : ∀ (t2 : ℕ) (d : Cfg), Reach (2 * W) (prog sh c' P) d5 t2 d → step (2 * W) (prog sh c' P) d = none →
      OutOK sh W n v m' d.mem → ts + t1 + t2 ≤ 17 * t + overhead sh n →
      ∃ t' ≤ 17 * t + overhead sh n,
        step (2 * W) (prog sh c' P) (runFor (2 * W) (prog sh c' P) t' X) = none ∧
        OutOK sh W n v m' (runFor (2 * W) (prog sh c' P) t' X).mem := by
    intro t2 d hr hst hok hb
    have he' : runFor (2 * W) (prog sh c' P) (ts + t1 + t2) X = d := reach_iter (reach_trans hall hr)
    exact ⟨ts + t1 + t2, hb, by rw [he']; exact hst, by rw [he']; exact hok⟩
  rcases hout : sh.out with _ | g
  · obtain ⟨t2, ht2, d, hr, hst, h0⟩ := Fr.exit_dec sh c' P (2 * W) (by omega) hout v d5 hp5
    refine hfinal t2 d hr hst (by unfold OutOK; rw [hout]; exact h0) ?_
    have hfx : sh.fix = false := by
      cases hfx : sh.fix
      · rfl
      · rw [(hfix hfx).2] at hout; cases hout
    have hov : overhead sh n = 20 * L + 0 + 40 * sh.M n + 10 * (Nat.log 2 n + 1) + 10 * (sh.j + sh.e) + 200 := by
      unfold overhead; rw [hfx]; rfl
    rw [hfx] at hts
    simp only [Bool.false_eq_true, if_false] at hts
    rw [hov]; omega
  · have hgg := hg g hout
    have hM : sh.M n = g * (n * n) := by simp [Shape.M, hout]
    have hgN : n * n ≤ g * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨t2, ht2, d, hr, hst, hok⟩ := Fr.exit_out sh c' P W n g hout (by omega) hW1 hn (by omega) hαL v m'
      d5 hp5 hR5 hI5
    refine hfinal t2 d hr hst hok ?_
    unfold overhead
    split_ifs at hts ⊢ <;> omega

end A4B

#print axioms A4B.zero
#print axioms A4B.solve
