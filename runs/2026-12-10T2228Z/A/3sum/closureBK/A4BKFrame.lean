import Closure.A4BKCore

/-!
# A4, reader B, Corollary 39: setup, clique copy loop, body and exit together (writer K2, run 2026-12-10T2228Z)

A copy of `A4BFrame` for `A4BKProg`. `zero`: for n = 0 the first instruction jumps to a halt. `solve`: a halting
run of Anthropic's program `P` (`hex`) on the clique input `expand sh.k n xs` becomes a halting run of
`prog sh c' P` on reader B's word RAM (word size `2W`), for the decision shape (`sh.out = none`, no fix pass):
* `boot_run`, `wsize_run`: as in `A4BFrame`;
* `reloc_run`: n into reader cell 2^W, n² into cell 11, then one `blockK` per pair p < q (`k_outer`, induction
  over the ranks; `k_block`: one block, the inner loop `k_loop` / `k_iter` / `k_tail`); the invariant: Anthropic's
  cell 1 + a holds `G k N R V a`, the masked input entry for the blocks of rank < R, 0 elsewhere (`G_zero`,
  `G_succ`); after all blocks it is `expand` (`G_final`, `expand_big`);
* `core` (A4BKCore) runs the body to an exit; `exit_dec`: cell 0 := verdict and a halt.

Uses from Core only `reach_trans`, `reach_iter` and `core`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace A4BK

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

/-! ## The pairs p < q -/

theorem mem_pairs {k p q : ℕ} : (p, q) ∈ pairs k ↔ p < q ∧ q < k := by
  unfold pairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split_ifs at h with hab
    · cases h; exact ⟨hab, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, by omega, q, h2, by simp [h1]⟩

theorem pairs_nodup (k : ℕ) : (pairs k).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · apply List.Nodup.filterMap _ (List.nodup_range)
    intro a a' b hb hb'
    split_ifs at hb hb' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb'
    subst hb; cases hb'; rfl
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := k))
    intro a b hab
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_filterMap, List.mem_range] at hx hx'
    obtain ⟨q, _, hq⟩ := hx
    obtain ⟨q', _, hq'⟩ := hx'
    split_ifs at hq hq'
    simp only [Option.some.injEq] at hq hq'
    subst hq; cases hq'; exact hab rfl

theorem pairs_len_le (k : ℕ) : (pairs k).length ≤ k * k := by
  unfold pairs
  rw [List.length_flatMap]
  have : ∀ p ∈ List.range k, ((List.range k).filterMap fun q => if p < q then some (p, q) else none).length ≤ k :=
    fun p _ => (List.length_filterMap_le _ _).trans (by simp)
  calc ((List.range k).map fun p => ((List.range k).filterMap fun q => if p < q then some (p, q) else none).length).sum
      ≤ ((List.range k).map fun _ => k).sum := List.sum_le_sum (by
        intro i hi; exact this i hi)
    _ = k * k := by simp

theorem pairs_get {k r : ℕ} (hr : r < (pairs k).length) :
    ((pairs k).getD r (0, 0)).1 < ((pairs k).getD r (0, 0)).2 ∧ ((pairs k).getD r (0, 0)).2 < k ∧
      (pairs k).idxOf ((pairs k).getD r (0, 0)) = r := by
  rw [List.getD_eq_getElem _ _ hr]
  have hm : (pairs k)[r] ∈ pairs k := List.getElem_mem hr
  have h2 := mem_pairs.mp hm
  exact ⟨h2.1, h2.2, (pairs_nodup k).idxOf_getElem r hr⟩

/-- Anthropic's block of reader B's block of rank `r`. -/
def bOf (k r : ℕ) : ℕ := ((pairs k).getD r (0, 0)).1 * k + ((pairs k).getD r (0, 0)).2

theorem bOf_lt {k r : ℕ} (hr : r < (pairs k).length) : bOf k r + 1 ≤ k * k := by
  obtain ⟨h1, h2, -⟩ := pairs_get hr
  unfold bOf
  have := Nat.mul_le_mul_right k (show ((pairs k).getD r (0, 0)).1 + 1 ≤ k by omega)
  rw [Nat.succ_mul] at this
  omega

theorem flatMap_get {α : Type} (f : ℕ → List α) (B : ℕ) (hf : ∀ r, (f r).length = B) :
    ∀ n r k, r < n → k < B → ((List.range n).flatMap f)[B * r + k]? = (f r)[k]? := by
  intro n
  induction n with
  | zero => intro r k h; omega
  | succ n ih =>
    intro r k hr hk
    have hl : ((List.range n).flatMap f).length = B * n := by
      rw [List.length_flatMap]; simp [hf, mul_comm]
    rw [List.range_succ, List.flatMap_append]
    by_cases h : r < n
    · rw [List.getElem?_append_left (by rw [hl]; nlinarith), ih r k h hk]
    · obtain rfl : r = n := by omega
      rw [List.getElem?_append_right (by rw [hl]; omega), hl]; simp

theorem reloc_len (sh : Shape) (q : ℕ) : (reloc sh q).length = 3 + 22 * (pairs sh.k).length := by
  simp [reloc, List.length_flatMap, blockK]; ring

theorem setup_eq (sh : Shape) (c' : ℕ) : setup sh c' = boot sh ++ wsize c' (33 + sh.j) ++ reloc sh (44 + sh.j) ++
    (if sh.fix then fixB (47 + sh.j + 22 * (pairs sh.k).length) else []) := by
  simp only [setup]
  rw [show 1 + (boot sh).length = 33 + sh.j by rw [boot_len]; omega,
    show (wsize c' (33 + sh.j)).length = 11 from rfl, show 33 + sh.j + 11 = 44 + sh.j by omega, reloc_len,
    show 44 + sh.j + (3 + 22 * (pairs sh.k).length) = 47 + sh.j + 22 * (pairs sh.k).length by omega]

theorem setup_len (sh : Shape) (c' : ℕ) :
    (setup sh c').length = 46 + sh.j + 22 * (pairs sh.k).length + (if sh.fix then 13 else 0) := by
  rw [setup_eq]; split_ifs <;> simp [boot_len, reloc_len, wsize, fixB] <;> omega

theorem S_eq (sh : Shape) (c' : ℕ) :
    S sh c' = 47 + sh.j + 22 * (pairs sh.k).length + (if sh.fix then 13 else 0) := by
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


theorem fR (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {k : ℕ} (hk : k < 3 + 22 * (pairs sh.k).length) :
    (prog sh c' P)[44 + sh.j + k]? = (reloc sh (44 + sh.j))[k]? := by
  rw [show 44 + sh.j + k = 1 + (43 + sh.j + k) by omega, prog_setup sh c' P (by rw [setup_len]; omega), setup_eq,
    List.append_assoc, List.append_assoc, gr (j := 11 + k) (by rw [boot_len]; omega),
    gr (j := k) (by simp [wsize]), gl (by rw [reloc_len]; exact hk)]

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

theorem reloc_eq (sh : Shape) (q : ℕ) : reloc sh q = [Instr.op .add 6 3 14, .store 6 1, .op .mul 11 1 1] ++
    (List.range (pairs sh.k).length).flatMap (fun r => blockK r (bOf sh.k r) (q + 3 + 22 * r)) := rfl

theorem r_pre (sh : Shape) (q : ℕ) : (reloc sh q)[0]? = some (.op .add 6 3 14) ∧ (reloc sh q)[1]? = some (.store 6 1) ∧
    (reloc sh q)[2]? = some (.op .mul 11 1 1) := by
  rw [reloc_eq]; exact ⟨rfl, rfl, rfl⟩

theorem r_blk (sh : Shape) (q : ℕ) {r j : ℕ} (hr : r < (pairs sh.k).length) (hj : j < 22) :
    (reloc sh q)[3 + 22 * r + j]? = (blockK r (bOf sh.k r) (q + 3 + 22 * r))[j]? := by
  rw [reloc_eq, gr (j := 22 * r + j) (by simp <;> omega)]
  exact flatMap_get (fun r => blockK r (bOf sh.k r) (q + 3 + 22 * r)) 22 (fun r => by simp [blockK]) _ r j hr hj

def loopK (L : ℕ) : List Instr :=
  [.jlt 10 11 (L + 2), goto (L + 15), .op .add 7 12 10, .const 15 14, .jlt 7 15 (L + 8), .op .add 7 7 2,
   .op .add 7 7 2, goto (L + 9), .op .add 7 7 13, .load 8 7, .op .band 8 8 4, .op .add 9 0 10, .store 9 8,
   .op .add 10 10 2, goto L]

theorem blockK_eq (r b q0 : ℕ) : blockK r b q0 = [Instr.const 12 r, .op .mul 12 12 11, .const 0 b, .op .mul 0 0 11,
    .op .add 0 0 3, .op .add 0 0 2, .const 10 0] ++ loopK (q0 + 7) := rfl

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

/-! ## The clique copy loop -/

theorem k_tail {w W : ℕ} {Q : List Instr} (L : ℕ) (hC : ∀ k < 15, Q[L + k]? = (loopK L)[k]?)
    (M : ℕ → ℕ) (a x i D0 : ℕ) (h7 : M 7 = a) (hx : M a = x) (h0 : M 0 = D0) (h4 : M 4 = 2 ^ W - 1)
    (h10 : M 10 = i) (h2 : M 2 = 1) (hD : 16 ≤ D0) (hb : D0 + i + 1 < 2 ^ w) :
    ∃ d, Reach w Q ⟨L + 9, M⟩ 6 d ∧ d.pc = L ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → d.mem u = if u = D0 + i then x % 2 ^ W else M u := by
  have f9 : Q[L + 9]? = some (.load 8 7) := by simpa [loopK] using hC 9 (by norm_num)
  have f10 : Q[L + 9 + 1]? = some (.op .band 8 8 4) := by simpa [loopK] using hC 10 (by norm_num)
  have f11 : Q[L + 9 + 1 + 1]? = some (.op .add 9 0 10) := by simpa [loopK] using hC 11 (by norm_num)
  have f12 : Q[L + 9 + 1 + 1 + 1]? = some (.store 9 8) := by simpa [loopK] using hC 12 (by norm_num)
  have f13 : Q[L + 9 + 1 + 1 + 1 + 1]? = some (.op .add 10 10 2) := by
    simpa [loopK] using hC 13 (by norm_num)
  have f14 : Q[L + 9 + 1 + 1 + 1 + 1 + 1]? = some (goto L) := by simpa [loopK] using hC 14 (by norm_num)
  set v := x % 2 ^ W
  set a' := D0 + i
  have n10 : (10 : ℕ) ≠ a' := by omega
  have n2 : (2 : ℕ) ≠ a' := by omega
  refine ⟨⟨L, Function.update (Function.update (Function.update (Function.update M 8 v) 9 a') a' v) 10 (i + 1)⟩,
    ?_, rfl, by simp, ?_⟩
  · refine s_load' f9 (m' := Function.update M 8 x) (by simp only; rw [h7, hx]) ?_
    refine s_op' f10 (m' := Function.update M 8 v) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), h4, ev_band, Function.update_idem]) ?_
    refine s_op' f11 (m' := Function.update (Function.update M 8 v) 9 a') (by
      simp only; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0, h10,
        ev_add (by omega)]) ?_
    refine s_store' f12 (m' := Function.update (Function.update (Function.update M 8 v) 9 a') a' v) (by
      simp only; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self]) ?_
    refine s_op' f13 (by
      simp only; rw [Function.update_of_ne n10, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h10, Function.update_of_ne n2, Function.update_of_ne (by decide), Function.update_of_ne (by decide), h2,
        ev_add (by omega)]) ?_
    exact s_jeq_t f14 rfl (Reach.refl _)
  · intro u h8 h9 h10'
    simp only [Function.update_apply, h8, h9, h10', if_false]

theorem k_iter {w W : ℕ} {Q : List Instr} (L A R0 D0 N : ℕ) (M V : ℕ → ℕ)
    (hC : ∀ k < 15, Q[L + k]? = (loopK L)[k]?)
    (hA : 16 ≤ A) (hAD : A + 14 ≤ D0) (hRD : R0 + N + 2 ≤ D0) (hw : D0 + N + 1 < 2 ^ w)
    (hM2 : M 2 = 1) (hM4 : M 4 = 2 ^ W - 1) (hM11 : M 11 = N) (hM12 : M 12 = R0) (hM0 : M 0 = D0)
    (hM13 : M 13 = A)
    (hV : ∀ i < N, (if R0 + i < 14 then M (A + (R0 + i)) else M (2 + (R0 + i))) % 2 ^ W = V i)
    (c : Cfg) (i : ℕ) (hc : c.pc = L) (h10 : c.mem 10 = i) (hi : i < N)
    (hm : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
      c.mem u = if D0 ≤ u ∧ u < D0 + i then V (u - D0) else M u) :
    ∃ t ≤ 13, ∃ d, Reach w Q c t d ∧ d.pc = L ∧ d.mem 10 = i + 1 ∧
      ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        d.mem u = if D0 ≤ u ∧ u < D0 + (i + 1) then V (u - D0) else M u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h10 hm ⊢; subst pc
  have mv : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 → u < D0 → m u = M u := by
    intro u a b c d e hu; rw [hm u a b c d e, if_neg (by omega)]
  have m2 : m 2 = 1 := by rw [mv 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hM2]
  have m4 : m 4 = 2 ^ W - 1 := by
    rw [mv 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hM4]
  have m11 : m 11 = N := by
    rw [mv 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hM11]
  have m12 : m 12 = R0 := by
    rw [mv 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hM12]
  have m0 : m 0 = D0 := by
    rw [mv 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hM0]
  have m13 : m 13 = A := by
    rw [mv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hM13]
  have f0 : Q[L]? = some (.jlt 10 11 (L + 2)) := by simpa [loopK] using hC 0 (by norm_num)
  have f2 : Q[L + 2]? = some (.op .add 7 12 10) := by simpa [loopK] using hC 2 (by norm_num)
  have f3 : Q[L + 2 + 1]? = some (.const 15 14) := by simpa [loopK] using hC 3 (by norm_num)
  have f4 : Q[L + 2 + 1 + 1]? = some (.jlt 7 15 (L + 8)) := by simpa [loopK] using hC 4 (by norm_num)
  have f5 : Q[L + 2 + 1 + 1 + 1]? = some (.op .add 7 7 2) := by simpa [loopK] using hC 5 (by norm_num)
  have f6 : Q[L + 2 + 1 + 1 + 1 + 1]? = some (.op .add 7 7 2) := by simpa [loopK] using hC 6 (by norm_num)
  have f7 : Q[L + 2 + 1 + 1 + 1 + 1 + 1]? = some (goto (L + 9)) := by simpa [loopK] using hC 7 (by norm_num)
  have f8 : Q[L + 8]? = some (.op .add 7 7 13) := by simpa [loopK] using hC 8 (by norm_num)
  have c14 : (14 : ℕ) % 2 ^ w = 14 := Nat.mod_eq_of_lt (by omega)
  -- the invariant after the tail
  have post : ∀ (M' : ℕ → ℕ) (d : Cfg), (∀ u, u ≠ 7 → u ≠ 15 → M' u = m u) →
      (∀ u, u ≠ 8 → u ≠ 9 → u ≠ 10 → d.mem u = if u = D0 + i then V i else M' u) →
      ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        d.mem u = if D0 ≤ u ∧ u < D0 + (i + 1) then V (u - D0) else M u := by
    intro M' d hM' hd u h7 h8 h9 h10' h15
    rw [hd u h8 h9 h10']
    by_cases hu : u = D0 + i
    · rw [if_pos hu, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hu, hM' u h7 h15, hm u h7 h8 h9 h10' h15]
      by_cases h1 : D0 ≤ u ∧ u < D0 + i
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  set M1 := Function.update (Function.update m 7 (R0 + i)) 15 14 with hM1
  have pre : ∀ k d, Reach w Q ⟨L + 2 + 1 + 1, M1⟩ k d → Reach w Q ⟨L, m⟩ (k + 1 + 1 + 1) d := by
    intro k d h
    exact s_jlt_t f0 (by simp only; rw [h10, m11]; exact hi)
      (s_op' f2 (m' := Function.update m 7 (R0 + i)) (by simp only; rw [m12, h10, ev_add (by omega)])
      (s_const' f3 (m' := M1) (by simp only; rw [c14]) h))
  have M17 : M1 7 = R0 + i := by simp [M1]
  have M115 : M1 15 = 14 := by simp [M1]
  have M1v : ∀ u, u ≠ 7 → u ≠ 15 → M1 u = m u := fun u a b => by simp [M1, a, b]
  by_cases hs : R0 + i < 14
  · set M' := Function.update M1 7 (A + (R0 + i))
    have hx : M' (A + (R0 + i)) = M (A + (R0 + i)) := by
      simp only [M']; rw [Function.update_of_ne (by omega), M1v _ (by omega) (by omega),
        mv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨d, hd, hdp, hd10, hdu⟩ := k_tail (w := w) (W := W) (Q := Q) L hC M' (A + (R0 + i)) (M (A + (R0 + i)))
      i D0 (by simp [M']) hx (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 0 (by decide) (by decide), m0])
      (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 4 (by decide) (by decide), m4])
      (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 10 (by decide) (by decide), h10])
      (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 2 (by decide) (by decide), m2]) (by omega) (by omega)
    have hVi : M (A + (R0 + i)) % 2 ^ W = V i := by have := hV i hi; rwa [if_pos hs] at this
    refine ⟨11, by norm_num, d, ?_, hdp, hd10, post M' d (fun u h7 h15 => by
      simp only [M']; rw [Function.update_of_ne h7, M1v u h7 h15]) (by
      intro u a b c; rw [hdu u a b c, hVi])⟩
    exact pre 8 d (s_jlt_t f4 (by simp only; rw [M17, M115]; exact hs)
      (s_op' f8 (m' := M') (by
        simp only [M']; rw [M17, M1v 13 (by decide) (by decide), m13, ev_add (by omega)]; congr 1; omega) hd))
  · set M' := Function.update M1 7 (2 + (R0 + i))
    have hx : M' (2 + (R0 + i)) = M (2 + (R0 + i)) := by
      simp only [M']; rw [Function.update_of_ne (by omega), M1v _ (by omega) (by omega),
        mv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨d, hd, hdp, hd10, hdu⟩ := k_tail (w := w) (W := W) (Q := Q) L hC M' (2 + (R0 + i)) (M (2 + (R0 + i)))
      i D0 (by simp [M']) hx (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 0 (by decide) (by decide), m0])
      (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 4 (by decide) (by decide), m4])
      (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 10 (by decide) (by decide), h10])
      (by simp only [M']; rw [Function.update_of_ne (by decide), M1v 2 (by decide) (by decide), m2]) (by omega) (by omega)
    have hVi : M (2 + (R0 + i)) % 2 ^ W = V i := by have := hV i hi; rwa [if_neg hs] at this
    refine ⟨13, by norm_num, d, ?_, hdp, hd10, post M' d (fun u h7 h15 => by
      simp only [M']; rw [Function.update_of_ne h7, M1v u h7 h15]) (by
      intro u a b c; rw [hdu u a b c, hVi])⟩
    exact pre 10 d (s_jlt_f f4 (by simp only; rw [M17, M115]; exact hs)
      (s_op' f5 (m' := Function.update M1 7 (R0 + i + 1)) (by
        simp only; rw [M17, M1v 2 (by decide) (by decide), m2, ev_add (by omega)])
      (s_op' f6 (m' := M') (by
        simp only [M']; rw [Function.update_self, Function.update_of_ne (by decide), M1v 2 (by decide) (by decide), m2,
          ev_add (by omega), Function.update_idem]; congr 1; omega)
      (s_jeq_t f7 rfl hd))))

theorem k_loop {w W : ℕ} {Q : List Instr} (L A R0 D0 N : ℕ) (M V : ℕ → ℕ)
    (hC : ∀ k < 15, Q[L + k]? = (loopK L)[k]?)
    (hA : 16 ≤ A) (hAD : A + 14 ≤ D0) (hRD : R0 + N + 2 ≤ D0) (hw : D0 + N + 1 < 2 ^ w)
    (hM2 : M 2 = 1) (hM4 : M 4 = 2 ^ W - 1) (hM11 : M 11 = N) (hM12 : M 12 = R0) (hM0 : M 0 = D0)
    (hM13 : M 13 = A)
    (hV : ∀ i < N, (if R0 + i < 14 then M (A + (R0 + i)) else M (2 + (R0 + i))) % 2 ^ W = V i) :
    ∀ k (c : Cfg) (i : ℕ), i + k = N → c.pc = L → c.mem 10 = i →
      (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
        c.mem u = if D0 ≤ u ∧ u < D0 + i then V (u - D0) else M u) →
      ∃ t ≤ 13 * k + 2, ∃ d, Reach w Q c t d ∧ d.pc = L + 15 ∧
        ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 15 →
          d.mem u = if D0 ≤ u ∧ u < D0 + N then V (u - D0) else M u := by
  intro k
  induction k with
  | zero =>
    intro c i hi hc h10 hm
    obtain ⟨pc, m⟩ := c
    simp only at hc h10 hm ⊢; subst pc
    have f0 : Q[L]? = some (.jlt 10 11 (L + 2)) := by simpa [loopK] using hC 0 (by norm_num)
    have f1 : Q[L + 1]? = some (goto (L + 15)) := by simpa [loopK] using hC 1 (by norm_num)
    have m11 : m 11 = N := by
      rw [hm 11 (by decide) (by decide) (by decide) (by decide) (by decide), if_neg (by omega), hM11]
    obtain rfl : i = N := by omega
    exact ⟨2, by norm_num, _, s_jlt_f f0 (by simp only; omega) (s_jeq_t f1 rfl (Reach.refl _)), rfl, hm⟩
  | succ k ih =>
    intro c i hi hc h10 hm
    obtain ⟨t1, ht1, d1, hr1, hp1, h101, hm1⟩ := k_iter (w := w) L A R0 D0 N M V hC hA hAD hRD hw hM2 hM4
      hM11 hM12 hM0 hM13 hV c i hc h10 (by omega) hm
    obtain ⟨t2, ht2, d, hr2, hp2, hm2⟩ := ih d1 (i + 1) (by omega) hp1 h101 hm1
    exact ⟨t1 + t2, by omega, d, reach_trans hr1 hr2, hp2, hm2⟩

/-- One block: Anthropic's cells `2^W + 1 + b N + i` (i < N) get reader B's entries `r N + i`, masked. -/
theorem k_block {w W : ℕ} {Q : List Instr} (r b q0 A N : ℕ)
    (hC : ∀ k < 22, Q[q0 + k]? = (blockK r b q0)[k]?)
    (hN : 1 ≤ N) (hA : 16 ≤ A) (hAD : A + 14 ≤ 2 ^ W) (hRD : r * N + N + 2 ≤ 2 ^ W)
    (hw : 2 ^ W + 1 + b * N + N + 1 < 2 ^ w)
    (c : Cfg) (hc : c.pc = q0) (h2 : c.mem 2 = 1) (h3 : c.mem 3 = 2 ^ W) (h4 : c.mem 4 = 2 ^ W - 1)
    (h11 : c.mem 11 = N) (h13 : c.mem 13 = A) :
    ∃ t ≤ 13 * N + 9, ∃ d, Reach w Q c t d ∧ d.pc = q0 + 22 ∧
      ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 15 →
        d.mem u = if 2 ^ W + 1 + b * N ≤ u ∧ u < 2 ^ W + 1 + b * N + N then
          (if r * N + (u - (2 ^ W + 1 + b * N)) < 14 then c.mem (A + (r * N + (u - (2 ^ W + 1 + b * N))))
           else c.mem (2 + (r * N + (u - (2 ^ W + 1 + b * N))))) % 2 ^ W
        else c.mem u := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h2 h3 h4 h11 h13 ⊢; subst pc
  have hb : b ≤ b * N := Nat.le_mul_of_pos_right _ hN
  have hr : r ≤ r * N := Nat.le_mul_of_pos_right _ hN
  set D0 := 2 ^ W + 1 + b * N with hD0
  have g0 : Q[q0]? = some (.const 12 r) := by simpa [blockK] using hC 0 (by norm_num)
  have g1 : Q[q0 + 1]? = some (.op .mul 12 12 11) := by simpa [blockK] using hC 1 (by norm_num)
  have g2 : Q[q0 + 1 + 1]? = some (.const 0 b) := by simpa [blockK] using hC 2 (by norm_num)
  have g3 : Q[q0 + 1 + 1 + 1]? = some (.op .mul 0 0 11) := by simpa [blockK] using hC 3 (by norm_num)
  have g4 : Q[q0 + 1 + 1 + 1 + 1]? = some (.op .add 0 0 3) := by simpa [blockK] using hC 4 (by norm_num)
  have g5 : Q[q0 + 1 + 1 + 1 + 1 + 1]? = some (.op .add 0 0 2) := by simpa [blockK] using hC 5 (by norm_num)
  have g6 : Q[q0 + 1 + 1 + 1 + 1 + 1 + 1]? = some (.const 10 0) := by simpa [blockK] using hC 6 (by norm_num)
  have hL : ∀ k < 15, Q[(q0 + 7) + k]? = (loopK (q0 + 7))[k]? := by
    intro k hk
    rw [show q0 + 7 + k = q0 + (7 + k) by omega, hC (7 + k) (by omega), blockK_eq, gr (j := k) (by simp <;> omega)]
  set m2 := Function.update m 12 (r * N)
  set M := Function.update (Function.update m2 0 D0) 10 0
  have Mv : ∀ u, u ≠ 0 → u ≠ 10 → u ≠ 12 → M u = m u := fun u a b c => by simp [M, m2, a, b, c]
  have hpre : Reach w Q ⟨q0, m⟩ 7 ⟨q0 + 1 + 1 + 1 + 1 + 1 + 1 + 1, M⟩ := by
    refine s_const' g0 (m' := Function.update m 12 r) (by simp only; rw [Nat.mod_eq_of_lt (by omega)]) ?_
    refine s_op' g1 (m' := m2) (by
      simp only [m2]; rw [Function.update_self, Function.update_of_ne (by decide), h11, ev_mul (by
        have : r * N ≤ r * N + N := by omega
        omega), Function.update_idem]) ?_
    refine s_const' g2 (m' := Function.update m2 0 b) (by simp only; rw [Nat.mod_eq_of_lt (by omega)]) ?_
    refine s_op' g3 (m' := Function.update m2 0 (b * N)) (by
      simp only [m2]; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h11, ev_mul (by omega), Function.update_idem]) ?_
    refine s_op' g4 (m' := Function.update m2 0 (b * N + 2 ^ W)) (by
      simp only [m2]; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h3, ev_add (by omega), Function.update_idem]) ?_
    refine s_op' g5 (m' := Function.update m2 0 D0) (by
      simp only [m2]; rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        h2, ev_add (by omega), Function.update_idem]; congr 1; omega) ?_
    refine s_const' g6 (m' := M) (by simp only [M]; rw [Nat.mod_eq_of_lt (by omega)]) ?_
    exact Reach.refl _
  obtain ⟨t, ht, d, hr', hp, hd⟩ := k_loop (w := w) (W := W) (Q := Q) (q0 + 7) A (r * N) D0 N M
    (fun i => (if r * N + i < 14 then m (A + (r * N + i)) else m (2 + (r * N + i))) % 2 ^ W) hL hA (by omega)
    (by omega) (by omega)
    (by rw [Mv 2 (by decide) (by decide) (by decide), h2]) (by rw [Mv 4 (by decide) (by decide) (by decide), h4])
    (by rw [Mv 11 (by decide) (by decide) (by decide), h11]) (by simp [M, m2]) (by simp [M])
    (by rw [Mv 13 (by decide) (by decide) (by decide), h13])
    (by
      intro i hi
      by_cases hs : r * N + i < 14
      · rw [if_pos hs, if_pos hs, Mv _ (by omega) (by omega) (by omega)]
      · rw [if_neg hs, if_neg hs, Mv _ (by omega) (by omega) (by omega)])
    N ⟨q0 + 7, M⟩ 0 (by omega) rfl (by simp [M]) (by intro u _ _ _ _ _; simp only; rw [if_neg (by omega)])
  refine ⟨7 + t, by omega, d, reach_trans hpre hr', by omega, ?_⟩
  intro u h0 h7 h8 h9 h10 h12 h15
  rw [hd u h7 h8 h9 h10 h15, Mv u h0 h10 h12]

/-- Anthropic's cell `1 + a` after the blocks of rank `< R`. -/
def G (k N R : ℕ) (V : ℕ → ℕ) (a : ℕ) : ℕ :=
  if (a / N) / k < (a / N) % k ∧ (pairs k).idxOf ((a / N) / k, (a / N) % k) < R then
    V ((pairs k).idxOf ((a / N) / k, (a / N) % k) * N + a % N) else 0

theorem G_zero (k N : ℕ) (V : ℕ → ℕ) (a : ℕ) : G k N 0 V a = 0 := by simp [G]

theorem G_succ (k N r : ℕ) (V : ℕ → ℕ) (hN : 1 ≤ N) (hr : r < (pairs k).length) (a : ℕ) :
    G k N (r + 1) V a = if bOf k r * N ≤ a ∧ a < bOf k r * N + N then V (r * N + (a - bOf k r * N))
      else G k N r V a := by
  obtain ⟨hpq, hqk, hidx⟩ := pairs_get hr
  have hbd : bOf k r / k = ((pairs k).getD r (0, 0)).1 ∧ bOf k r % k = ((pairs k).getD r (0, 0)).2 := by
    unfold bOf
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hqk, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqk]
  have hma := Nat.mod_add_div a N
  unfold G
  by_cases hin : bOf k r * N ≤ a ∧ a < bOf k r * N + N
  · have hdiv : a / N = bOf k r := Nat.div_eq_of_lt_le hin.1 (by rw [Nat.succ_mul]; exact hin.2)
    rw [hdiv, Nat.mul_comm N] at hma
    rw [if_pos hin, hdiv, hbd.1, hbd.2, Prod.mk.eta, hidx, if_pos ⟨hpq, by omega⟩]
    congr 1; omega
  · rw [if_neg hin]
    by_cases hc : (a / N) / k < (a / N) % k ∧ (pairs k).idxOf ((a / N) / k, (a / N) % k) < r + 1
    · have hne : (pairs k).idxOf ((a / N) / k, (a / N) % k) ≠ r := by
        intro he
        apply hin
        have hlt : (pairs k).idxOf ((a / N) / k, (a / N) % k) < (pairs k).length := by omega
        have hx : (pairs k).getD ((pairs k).idxOf ((a / N) / k, (a / N) % k)) (0, 0) = ((a / N) / k, (a / N) % k) := by
          rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
        rw [he] at hx
        have hb : bOf k r = a / N := by
          unfold bOf; rw [hx]; exact Nat.div_add_mod' (a / N) k
        rw [hb]
        exact ⟨Nat.div_mul_le_self a N, Nat.lt_div_mul_add (by omega)⟩
      rw [if_pos hc, if_pos ⟨hc.1, by omega⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, by omega⟩)]

/-- The blocks of rank `R … np − 1`. -/
theorem k_outer {w W : ℕ} {Q : List Instr} (k q A N : ℕ) (Base V : ℕ → ℕ)
    (hB : ∀ r < (pairs k).length, ∀ j < 22,
      Q[(q + 3 + 22 * r) + j]? = (blockK r (bOf k r) (q + 3 + 22 * r))[j]?)
    (hN : 1 ≤ N) (hA : 16 ≤ A) (hAD : A + 14 ≤ 2 ^ W) (hkN : k * k * N + 2 ≤ 2 ^ W)
    (hw : 2 ^ W + 1 + k * k * N + 1 < 2 ^ w)
    (hB2 : Base 2 = 1) (hB3 : Base 3 = 2 ^ W) (hB4 : Base 4 = 2 ^ W - 1) (hB11 : Base 11 = N)
    (hB13 : Base 13 = A)
    (hV : ∀ s < (pairs k).length * N, (if s < 14 then Base (A + s) else Base (2 + s)) % 2 ^ W = V s) :
    ∀ j (c : Cfg) (R : ℕ), R + j = (pairs k).length → c.pc = q + 3 + 22 * R →
      (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 15 →
        c.mem u = if 2 ^ W < u then G k N R V (u - 2 ^ W - 1) else Base u) →
      ∃ t ≤ (13 * N + 9) * j, ∃ d, Reach w Q c t d ∧ d.pc = q + 3 + 22 * (pairs k).length ∧
        ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 15 →
          d.mem u = if 2 ^ W < u then G k N (pairs k).length V (u - 2 ^ W - 1) else Base u := by
  have hnp := pairs_len_le k
  have hnpN : (pairs k).length * N ≤ k * k * N := Nat.mul_le_mul_right _ hnp
  intro j
  induction j with
  | zero =>
    intro c R hR hc hm
    obtain rfl : R = (pairs k).length := by omega
    exact ⟨0, by omega, c, Reach.refl c, hc, hm⟩
  | succ j ih =>
    intro c R hR hc hm
    have hRn : R < (pairs k).length := by omega
    have hbk := bOf_lt hRn
    have hbN : bOf k R * N + N ≤ k * k * N := by
      have := Nat.mul_le_mul_right N hbk; rw [Nat.succ_mul] at this; exact this
    have hRN : R * N + N ≤ (pairs k).length * N := by
      have := Nat.mul_le_mul_right N (show R + 1 ≤ (pairs k).length by omega); rw [Nat.succ_mul] at this
      exact this
    have cv : ∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 15 → u ≤ 2 ^ W → c.mem u = Base u :=
      fun u a b c' d e f g hu => by rw [hm u a b c' d e f g, if_neg (by omega)]
    obtain ⟨t1, ht1, d1, hr1, hp1, hd1⟩ := k_block (w := w) (W := W) (Q := Q) R (bOf k R) (q + 3 + 22 * R) A N
      (hB R hRn) hN hA hAD (by omega) (by omega) c hc
      (by rw [cv 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB2])
      (by rw [cv 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB3])
      (by rw [cv 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega), hB4])
      (by rw [cv 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega),
        hB11])
      (by rw [cv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega),
        hB13])
    obtain ⟨t2, ht2, d, hr2, hp2, hd⟩ := ih d1 (R + 1) (by omega) (by rw [hp1]; ring) (by
      intro u h0 h7 h8 h9 h10 h12 h15
      rw [hd1 u h0 h7 h8 h9 h10 h12 h15]
      by_cases hin : 2 ^ W + 1 + bOf k R * N ≤ u ∧ u < 2 ^ W + 1 + bOf k R * N + N
      · have e1 : u - 2 ^ W - 1 - bOf k R * N = u - (2 ^ W + 1 + bOf k R * N) := by omega
        rw [if_pos hin, if_pos (show 2 ^ W < u by omega), G_succ k N R V hN hRn,
          if_pos (show bOf k R * N ≤ u - 2 ^ W - 1 ∧ u - 2 ^ W - 1 < bOf k R * N + N by omega), e1,
          ← hV _ (show R * N + (u - (2 ^ W + 1 + bOf k R * N)) < (pairs k).length * N by omega)]
        by_cases hs : R * N + (u - (2 ^ W + 1 + bOf k R * N)) < 14
        · rw [if_pos hs, if_pos hs, cv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
        · rw [if_neg hs, if_neg hs, cv _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
      · rw [if_neg hin, hm u h0 h7 h8 h9 h10 h12 h15]
        by_cases hu : 2 ^ W < u
        · rw [if_pos hu, if_pos hu, G_succ k N R V hN hRn,
            if_neg (show ¬ (bOf k R * N ≤ u - 2 ^ W - 1 ∧ u - 2 ^ W - 1 < bOf k R * N + N) by omega)]
        · rw [if_neg hu, if_neg hu])
    refine ⟨t1 + t2, ?_, d, reach_trans hr1 hr2, hp2, hd⟩
    have : (13 * N + 9) * (j + 1) = (13 * N + 9) * j + (13 * N + 9) := by ring
    omega

theorem G_final (k n W : ℕ) (xs : List ℤ) (V : ℕ → ℕ) (hn : 1 ≤ n)
    (hlen : xs.length = (pairs k).length * (n * n))
    (hV : ∀ s < (pairs k).length * (n * n), V s = (BitVec.ofInt W (xs.getD s 0)).toNat) (a : ℕ) :
    G k (n * n) (pairs k).length V a = (BitVec.ofInt W (expand k n xs a)).toNat := by
  have hN : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold G expand
  simp only
  set N := n * n
  set b := a / N
  have haN : a % N < N := Nat.mod_lt _ (by omega)
  by_cases hpq : b / k < b % k
  · rw [if_pos hpq]
    by_cases hi : (pairs k).idxOf (b / k, b % k) < (pairs k).length
    · rw [if_pos ⟨hpq, hi⟩, hV]
      have := Nat.mul_le_mul_right N (show (pairs k).idxOf (b / k, b % k) + 1 ≤ (pairs k).length by omega)
      rw [Nat.succ_mul] at this; omega
    · rw [if_neg (fun h => hi h.2)]
      have hle : (pairs k).idxOf (b / k, b % k) = (pairs k).length := by
        have := List.idxOf_le_length (l := pairs k) (a := (b / k, b % k)); omega
      rw [hle, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
      simp
  · rw [if_neg (fun h => hpq h.1), if_neg hpq]; simp

theorem expand_big (k n : ℕ) (xs : List ℤ) (hlen : xs.length = (pairs k).length * (n * n)) (a : ℕ)
    (ha : k * k * (n * n) ≤ a) : expand k n xs a = 0 := by
  unfold expand
  simp only
  set N := n * n
  set b := a / N
  split_ifs with hpq
  · by_cases hm : (b / k, b % k) ∈ pairs k
    · exfalso
      obtain ⟨h1, h2⟩ := mem_pairs.mp hm
      have hN : 0 < N := by
        by_contra hN0
        have : N = 0 := by omega
        have hb0 : b = 0 := by simp [b, this]
        rw [hb0] at h1; simp at h1
      have hb : k * k ≤ b := (Nat.le_div_iff_mul_le hN).mpr ha
      have hdm := Nat.div_add_mod b k
      have hk := Nat.mul_le_mul_left k (show b / k + 1 ≤ k by omega)
      rw [Nat.mul_succ] at hk
      omega
    · rw [List.idxOf_eq_length hm, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
      rfl
  · rfl

/-- `reloc`: n into Anthropic's cell 0, n² into cell 11, then the blocks. -/
theorem reloc_run (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w W n A : ℕ) (V : ℕ → ℕ)
    (hn : 1 ≤ n) (hA : 16 ≤ A) (hAW : A + 14 ≤ 2 ^ W) (hkN : sh.k * sh.k * (n * n) + 2 ≤ 2 ^ W)
    (hw : 2 ^ W + 1 + sh.k * sh.k * (n * n) + 1 < 2 ^ w) (hNW : n * n + 2 ≤ 2 ^ W)
    (c : Cfg) (hc : c.pc = 44 + sh.j) (h1 : c.mem 1 = n) (h2 : c.mem 2 = 1) (h3 : c.mem 3 = 2 ^ W)
    (h4 : c.mem 4 = 2 ^ W - 1) (h13 : c.mem 13 = A) (h14 : c.mem 14 = 0)
    (hV : ∀ s < (pairs sh.k).length * (n * n),
      (if s < 14 then c.mem (A + s) else c.mem (2 + s)) % 2 ^ W = V s)
    (hz : ∀ u, 2 ^ W < u → c.mem u = 0) :
    ∃ t ≤ 3 + 13 * ((pairs sh.k).length * (n * n)) + 9 * (pairs sh.k).length, ∃ d,
      Reach w (prog sh c' P) c t d ∧ d.pc = 47 + sh.j + 22 * (pairs sh.k).length ∧
      (∀ u, u < 16 → u ≠ 0 → u ≠ 6 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 15 →
        d.mem u = c.mem u) ∧
      ∀ u < 2 ^ W, d.mem (2 ^ W + u) = if u = 0 then n else G sh.k (n * n) (pairs sh.k).length V (u - 1) := by
  obtain ⟨pc, m⟩ := c
  simp only at hc h1 h2 h3 h4 h13 h14 hV hz ⊢; subst pc
  have hnp := pairs_len_le sh.k
  have hnpN : (pairs sh.k).length * (n * n) ≤ sh.k * sh.k * (n * n) := Nat.mul_le_mul_right _ hnp
  have hN : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set N := n * n with hNd
  set H := 2 ^ W with hH
  have g0 : (prog sh c' P)[44 + sh.j]? = some (.op .add 6 3 14) := by
    have := fR sh c' P (k := 0) (by omega); rw [(r_pre sh _).1] at this; simpa using this
  have g1 : (prog sh c' P)[44 + sh.j + 1]? = some (.store 6 1) := by
    have := fR sh c' P (k := 1) (by omega); rw [(r_pre sh _).2.1] at this; simpa using this
  have g2 : (prog sh c' P)[44 + sh.j + 1 + 1]? = some (.op .mul 11 1 1) := by
    have := fR sh c' P (k := 2) (by omega); rw [(r_pre sh _).2.2] at this; simpa using this
  have hB : ∀ r < (pairs sh.k).length, ∀ j < 22, (prog sh c' P)[(44 + sh.j + 3 + 22 * r) + j]? =
      (blockK r (bOf sh.k r) (44 + sh.j + 3 + 22 * r))[j]? := by
    intro r hr j hj
    have := fR sh c' P (k := 3 + 22 * r + j) (by omega)
    rw [r_blk sh _ hr hj] at this
    rwa [show 44 + sh.j + 3 + 22 * r + j = 44 + sh.j + (3 + 22 * r + j) by omega]
  set M2 := Function.update (Function.update m 6 H) H n with hM2
  set Base := Function.update M2 11 N with hBase
  have hpre : Reach w (prog sh c' P) ⟨44 + sh.j, m⟩ 3 ⟨44 + sh.j + 1 + 1 + 1, Base⟩ := by
    refine s_op' g0 (m' := Function.update m 6 H) (by simp only; rw [h3, h14, ev_add (by omega), Nat.add_zero]) ?_
    refine s_store' g1 (m' := M2) (by simp only; rw [Function.update_self, Function.update_of_ne (by decide), h1]) ?_
    have hM21 : M2 1 = n := by
      rw [hM2, Function.update_of_ne (show (1 : ℕ) ≠ H by omega), Function.update_of_ne (show (1 : ℕ) ≠ 6 by decide), h1]
    refine s_op' g2 (m' := Base) (by simp only; rw [hM21, ev_mul (show n * n < 2 ^ w by rw [← hNd]; omega)]) ?_
    exact Reach.refl _
  have bv : ∀ u, u ≠ 6 → u ≠ 11 → u ≠ H → Base u = m u := by
    intro u a b c; simp [hBase, hM2, Function.update_apply, a, b, c]
  obtain ⟨t, ht, d, hr, hp, hd⟩ := k_outer (w := w) (W := W) (Q := prog sh c' P) sh.k (44 + sh.j) A N Base V hB
    hN hA hAW hkN hw (by rw [bv 2 (by decide) (by decide) (by omega), h2])
    (by rw [bv 3 (by decide) (by decide) (by omega), h3]) (by rw [bv 4 (by decide) (by decide) (by omega), h4])
    (by simp [hBase]) (by rw [bv 13 (by decide) (by decide) (by omega), h13])
    (by
      intro s hs
      rw [← hV s hs]
      by_cases h14 : s < 14
      · rw [if_pos h14, if_pos h14, bv _ (by omega) (by omega) (by omega)]
      · rw [if_neg h14, if_neg h14, bv _ (by omega) (by omega) (by omega)])
    (pairs sh.k).length ⟨44 + sh.j + 1 + 1 + 1, Base⟩ 0 (by omega) (by simp only <;> omega)
    (by
      intro u _ _ _ _ _ _ _
      simp only
      by_cases hu : H < u
      · rw [if_pos hu, G_zero, bv _ (by omega) (by omega) (by omega), hz u hu]
      · rw [if_neg hu])
  refine ⟨3 + t, ?_, d, reach_trans hpre hr, by rw [hp]; omega, ?_, ?_⟩
  · have : (13 * N + 9) * (pairs sh.k).length = 13 * ((pairs sh.k).length * N) + 9 * (pairs sh.k).length := by ring
    omega
  · intro u hu h0 h6 h7 h8 h9 h10 h11 h12 h15
    rw [hd u h0 h7 h8 h9 h10 h12 h15, if_neg (by omega), bv u h6 h11 (by omega)]
  · intro u hu
    rw [hd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    by_cases h0 : u = 0
    · subst h0; rw [if_neg (by omega), if_pos rfl, Nat.add_zero]
      simp only [hBase, hM2]; rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [if_neg h0, if_pos (by omega)]; congr 1; omega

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

/-- n ≥ 1: bootstrap, word size, the clique copy loop, body, exit. -/
theorem solve (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hc' : 1 ≤ c')
    (hWdef : W = c' * (Nat.log 2 n + 1)) (hW : 2 ≤ W) (hN : A4C.NamesOK W P) (hn : 1 ≤ n)
    (hsh : sh.α = sh.k * sh.k ∧ sh.e = 2 ∧ sh.out = none ∧ sh.fix = false)
    (hj : 16 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j)
    (hsz : 2 ^ sh.j * (n * n) + 16 + sh.L n < 2 ^ (W - 1))
    (xs : List ℤ) (hlen : xs.length = (pairs sh.k).length * (n * n))
    (inp : List ℤ) (hinp : inp.length = sh.L n ∧ ∀ a < sh.L n, inp.getD a 0 = expand sh.k n xs a)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 17 * t + overheadK sh n,
      step (2 * W) (prog sh c' P) (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))) = none ∧
      (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))).mem 0 = if v then 1 else 0 := by
  obtain ⟨hα, he, hout, hfix⟩ := hsh
  obtain ⟨hinpl, hinpv⟩ := hinp
  -- sizes
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hPP : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
  have hN1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hjA : 16 * (n * n) ≤ 2 ^ sh.j * (n * n) := Nat.mul_le_mul_right _ hj.1
  have hLe : sh.L n = sh.k * sh.k * (n * n) := by unfold Shape.L; rw [hα, he, sq]
  have hLA : sh.L n + 2 * (n * n) ≤ 2 ^ sh.j * (n * n) := by
    have h2 : (sh.α + 2) * (n * n) ≤ 2 ^ sh.j * (n * n) := Nat.mul_le_mul_right _ hj.2
    rw [hLe, ← hα]; nlinarith
  have hnp := Fr.pairs_len_le sh.k
  have hnpN : (pairs sh.k).length * (n * n) ≤ sh.k * sh.k * (n * n) := Nat.mul_le_mul_right _ hnp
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
    (fun i => (BitVec.ofInt W (xs.getD i 0)).toNat) hn (by omega) (by omega) (by omega) (by omega)
    (by omega) d2 (by rw [hp2]; omega)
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
  have r3 : ∀ u, u < 16 → u ≠ 0 → u ≠ 6 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 10 → u ≠ 11 → u ≠ 12 → u ≠ 15 →
      u ≠ 3 → u ≠ 4 → u ≠ 5 → d3.mem u = d1.mem u := fun u a z b c e f g h i j k l m => by
    rw [hf3 u a z b c e f g h i j, hf2 u k l m h i]
  have hr03 := reach_trans (reach_trans (reach_trans r0 hr1) hr2) hr3
  -- the configuration at the body's start
  have hps : d3.pc = S sh c' := by rw [hp3, Fr.S_eq, hfix]; simp
  have hRs : Regs W n d3.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r3 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11]
    · rw [r3 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h12]
    · rw [hf3 3 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h23]
    · rw [hf3 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h24]
    · rw [hf3 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h25]
    · rw [r3 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h114]
  have hIs : Inv W (EndStatement.loadWords W ((n : Int) :: inp)) d3.mem := by
    apply Fr.inv_of W n L hW1 (by omega) inp hinpl (expand sh.k n xs) hinpv
    intro u hu
    rw [hreg3 u hu]
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, Fr.G_final sh.k n W xs _ hn hlen (fun s _ => rfl)]
      by_cases hl : u ≤ L
      · rw [if_pos hl]
      · rw [if_neg hl, Fr.expand_big sh.k n xs hlen _ (by omega)]; simp
  -- the body
  obtain ⟨t1, ht1, d5, hr5, hp5, hR5, hI5⟩ := core sh c' P W n hW4 hN t 0 _ v m' hex d3
    (by rw [hps, Fr.tgt_zero']) hRs hIs
  have hall := reach_trans hr03 hr5
  -- the exit
  obtain ⟨t2, ht2, d, hr, hst, h0⟩ := Fr.exit_dec sh c' P (2 * W) (by omega) hout v d5 hp5
  have he' : runFor (2 * W) (prog sh c' P) (1 + (32 + sh.j) + (8 + 4 * (Nat.log 2 n + 1)) + t3 + t1 + t2) X = d :=
    reach_iter (reach_trans hall hr)
  refine ⟨1 + (32 + sh.j) + (8 + 4 * (Nat.log 2 n + 1)) + t3 + t1 + t2, ?_, by rw [he']; exact hst,
    by rw [he']; exact h0⟩
  · have hov : overheadK sh n = 20 * L + 30 * (sh.k * sh.k) + 10 * (Nat.log 2 n + 1) + 10 * (sh.j + 2) + 200 := by
      unfold overheadK; rw [he]
    rw [hov]; omega


end A4BK

#print axioms A4BK.zero
#print axioms A4BK.solve
