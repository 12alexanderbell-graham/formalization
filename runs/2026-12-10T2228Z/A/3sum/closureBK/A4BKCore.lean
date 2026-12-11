import Closure.A4BKProg

/-!
# A4, reader B, Corollary 39: the core simulation (writer K1, run 2026-12-10T2228Z)

A copy of `A4BCore` (namespace `A4BK`, importing `A4BKProg`); the proofs are unchanged, since they use `setup`
only through its length. The original module doc follows.

`core`: each instruction of Anthropic's program `P` is simulated by its block of 17 instructions of reader B's
word RAM (`prog sh c' P`, word size `2W`), keeping the constant cells (`Regs`) and the memory invariant `Inv`; so a
halting run of `P` in `t` steps becomes a partial run (`Reach`) of the body in at most `17 t` steps that ends at
the accept or reject exit. `reach_trans`, `reach_iter`: gluing partial runs, and partial runs as iterates.

Method: `sem`/`run` give the effect of straight-line code (`reach_run`); `run_addrB` computes `addrB`; `fetch`
locates block `p` at `S sh c' + 17 p`; a block only writes the scratch cells 6–9 and (for a write of Anthropic's
cell `x`) the cell `cellOf W x = 2^W + x.toNat ≥ 16` (`W ≥ 4`); `block_step` treats one block per instruction kind.
-/

set_option linter.unusedSimpArgs false

namespace A4BK

open ReaderB3S

theorem reach_trans {w : ℕ} {P : List Instr} {c d e : Cfg} {t₁ t₂ : ℕ}
    (h₁ : Reach w P c t₁ d) (h₂ : Reach w P d t₂ e) : Reach w P c (t₁ + t₂) e := by
  induction h₁ with
  | refl c => simpa using h₂
  | step c c' d t hs _ ih =>
    rw [Nat.add_right_comm]
    exact Reach.step _ _ _ _ hs (ih h₂)

theorem reach_iter {w : ℕ} {P : List Instr} {c d : Cfg} {t : ℕ} (h : Reach w P c t d) :
    (fun s => (step w P s).getD s)^[t] c = d := by
  induction h with
  | refl c => rfl
  | step c c' d t hs _ ih => rw [Function.iterate_succ_apply, hs, Option.getD_some, ih]

/-! ## Words -/

/-- Reader B's cell of Anthropic's cell `x.toInt`. -/
def cellOf (W : ℕ) (x : BitVec W) : ℕ := 2 ^ W + x.toNat

theorem pow_two_mul (W : ℕ) : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]

theorem dvd_pow_two_mul (W : ℕ) : 2 ^ W ∣ 2 ^ (2 * W) := ⟨2 ^ W, pow_two_mul W⟩

theorem cellOf_lt {W : ℕ} (hW : 1 ≤ W) (x : BitVec W) : cellOf W x < 2 ^ (2 * W) := by
  have h1 := x.isLt
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have h3 : 2 ^ W * 2 ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_left _ h2
  unfold cellOf
  rw [pow_two_mul]
  omega

theorem cellOf_ge {W : ℕ} (hW : 4 ≤ W) (x : BitVec W) : 16 ≤ cellOf W x := by
  have : 2 ^ 4 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  unfold cellOf; norm_num at this; omega

theorem add_H {W : ℕ} (hW : 1 ≤ W) (x : BitVec W) : (x.toNat + 2 ^ W) % 2 ^ (2 * W) = cellOf W x := by
  rw [Nat.add_comm]
  exact Nat.mod_eq_of_lt (cellOf_lt hW x)

theorem addr_key (M K a : ℕ) (hMK : M ∣ K) (hK : 0 < K) (hM : 0 < M) (i : ℤ) (ha : a = i.natAbs) :
    (if i < 0 then (0 + K - a % K) % K else (0 + a % K) % K) % M = (i % ((M : ℕ) : ℤ)).toNat := by
  have hMKz : (M : ℤ) ∣ (K : ℤ) := Int.natCast_dvd_natCast.mpr hMK
  apply @Nat.cast_injective ℤ _ _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))]
  split_ifs with hi
  · have hle : a % K ≤ K := (Nat.mod_lt _ hK).le
    rw [Nat.mod_mod_of_dvd _ hMK, zero_add, Int.natCast_emod, Nat.cast_sub hle, Int.natCast_emod]
    have h1 : ((K : ℤ) - (a : ℤ) % K) % M = (0 - (a : ℤ)) % M :=
      (Int.ModEq.sub ((Int.emod_eq_zero_of_dvd hMKz).trans (Int.zero_emod _).symm)
        (Int.emod_emod_of_dvd _ hMKz) : _)
    rw [h1, zero_sub, ha, Int.ofNat_natAbs_of_nonpos hi.le, neg_neg]
  · rw [Nat.mod_mod_of_dvd _ hMK, zero_add, Nat.mod_mod_of_dvd _ hMK, Int.natCast_emod, ha,
      Int.natAbs_of_nonneg (not_lt.mp hi)]

theorem addr_val {W : ℕ} (hW : 1 ≤ W) (i : ℤ) :
    (((if i < 0 then (0 + 2 ^ (2 * W) - i.natAbs % 2 ^ (2 * W)) % 2 ^ (2 * W)
      else (0 + i.natAbs % 2 ^ (2 * W)) % 2 ^ (2 * W)) &&& 2 ^ W - 1) + 2 ^ W) % 2 ^ (2 * W) =
      cellOf W (BitVec.ofInt W i) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, addr_key (2 ^ W) (2 ^ (2 * W)) _ (dvd_pow_two_mul W) (by positivity)
    (by positivity) i rfl, ← BitVec.toNat_ofInt]
  exact add_H hW _

theorem val_add {W : ℕ} (x y : BitVec W) :
    (x.toNat + y.toNat) % 2 ^ (2 * W) &&& 2 ^ W - 1 = (x + y).toNat := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (dvd_pow_two_mul W), BitVec.toNat_add]

theorem val_mul {W : ℕ} (x y : BitVec W) :
    (x.toNat * y.toNat) % 2 ^ (2 * W) &&& 2 ^ W - 1 = (x * y).toNat := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (dvd_pow_two_mul W), BitVec.toNat_mul]

theorem val_sub {W : ℕ} (x y : BitVec W) :
    (x.toNat + 2 ^ (2 * W) - y.toNat) % 2 ^ (2 * W) &&& 2 ^ W - 1 = (x - y).toNat := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (dvd_pow_two_mul W), BitVec.toNat_sub,
    pow_two_mul]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ W = M at *
  have h1 : M * M = M * (M - 1) + M := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self M)]
  have : x.toNat + M * M - y.toNat = (M - y.toNat + x.toNat) + M * (M - 1) := by
    generalize M * M = A at *
    generalize M * (M - 1) = B at *
    omega
  rw [this, Nat.add_mul_mod_self_left]

theorem toNat_one' {W : ℕ} (hW : 1 ≤ W) : (1 : BitVec W).toNat = 1 := by
  have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  show (BitVec.ofNat W 1).toNat = 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem bltz_iff {W : ℕ} (hW : 1 ≤ W) (x : BitVec W) : x.toNat < 2 ^ (W - 1) ↔ ¬ x.toInt < 0 := by
  rw [BitVec.toInt_neg_iff]
  have : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-! ## Names and the memory invariant -/

theorem toInt_ofInt_name {W : ℕ} (hW : 1 ≤ W) {i : ℤ}
    (hi : -(2 : ℤ) ^ (W - 1) ≤ i ∧ i < 2 ^ (W - 1)) : (BitVec.ofInt W i).toInt = i :=
  BitVec.toInt_ofInt_eq_self (by omega) hi.1 hi.2

theorem inv_read {W : ℕ} {m : ℤ → BitVec W} {mem : ℕ → ℕ} (h : Inv W m mem) (x : BitVec W) :
    mem (cellOf W x) = (m x.toInt).toNat := by
  have := h x.toNat x.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem inv_write {W : ℕ} {m : ℤ → BitVec W} {mem : ℕ → ℕ} (h : Inv W m mem) (x v : BitVec W) :
    Inv W (fun y => if y = x.toInt then v else m y) (Function.update mem (cellOf W x) v.toNat) := by
  intro u hu
  by_cases hux : u = x.toNat
  · subst hux
    simp [cellOf, BitVec.ofNat_toNat]
  · rw [Function.update_of_ne (by unfold cellOf; omega), h u hu]
    have hne : (BitVec.ofNat W u).toInt ≠ x.toInt := by
      intro he
      apply hux
      rw [← BitVec.toInt_inj.mp he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
    simp [hne]

/-- A memory that differs from `update mem (cellOf W x) v` only in the scratch cells 6–9 keeps `Regs` and
has Anthropic's write in `Inv`. -/
theorem frame_write {W n : ℕ} (hW : 4 ≤ W) {m : ℤ → BitVec W} {mem mem' : ℕ → ℕ} (hR : Regs W n mem)
    (hI : Inv W m mem) (x v : BitVec W)
    (hfr : ∀ a, a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 9 → mem' a = Function.update mem (cellOf W x) v.toNat a) :
    Regs W n mem' ∧ Inv W (fun y => if y = x.toInt then v else m y) mem' := by
  have hx := cellOf_ge hW x
  have e : ∀ a < 6, mem' a = mem a := fun a ha => by
    rw [hfr a (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega)]
  have e14 : mem' 14 = mem 14 := by
    rw [hfr 14 (by omega) (by omega) (by omega) (by omega), Function.update_of_ne (by omega)]
  obtain ⟨h1, h2, h3, h4, h5, h14⟩ := hR
  refine ⟨⟨by rw [e 1 (by omega), h1], by rw [e 2 (by omega), h2], by rw [e 3 (by omega), h3],
    by rw [e 4 (by omega), h4], by rw [e 5 (by omega), h5], by rw [e14, h14]⟩, ?_⟩
  intro u hu
  have : 16 ≤ 2 ^ W := by
    have : 2 ^ 4 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    norm_num at this; exact this
  rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
  exact inv_write hI x v u hu

theorem frame_keep {W n : ℕ} (hW : 4 ≤ W) {m : ℤ → BitVec W} {mem mem' : ℕ → ℕ} (hR : Regs W n mem)
    (hI : Inv W m mem) (hfr : ∀ a, a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 9 → mem' a = mem a) :
    Regs W n mem' ∧ Inv W m mem' := by
  obtain ⟨h1, h2, h3, h4, h5, h14⟩ := hR
  refine ⟨⟨by rw [hfr 1 (by omega) (by omega) (by omega) (by omega), h1],
    by rw [hfr 2 (by omega) (by omega) (by omega) (by omega), h2],
    by rw [hfr 3 (by omega) (by omega) (by omega) (by omega), h3],
    by rw [hfr 4 (by omega) (by omega) (by omega) (by omega), h4],
    by rw [hfr 5 (by omega) (by omega) (by omega) (by omega), h5],
    by rw [hfr 14 (by omega) (by omega) (by omega) (by omega), h14]⟩, ?_⟩
  intro u hu
  have : 16 ≤ 2 ^ W := by
    have : 2 ^ 4 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    norm_num at this; exact this
  rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
  exact hI u hu

/-! ## Straight-line code -/

def straight : Instr → Bool
  | .const _ _ => true
  | .op _ _ _ _ => true
  | .load _ _ => true
  | .store _ _ => true
  | _ => false

def sem (w : ℕ) (c : Cfg) : Instr → Cfg
  | .const d k => ⟨c.pc + 1, Function.update c.mem d (k % 2 ^ w)⟩
  | .op o d a b => ⟨c.pc + 1, Function.update c.mem d (evalOp w o (c.mem a) (c.mem b))⟩
  | .load d a => ⟨c.pc + 1, Function.update c.mem d (c.mem (c.mem a))⟩
  | .store a b => ⟨c.pc + 1, Function.update c.mem (c.mem a) (c.mem b)⟩
  | _ => c

theorem step_sem {w : ℕ} {Q : List Instr} {c : Cfg} {ins : Instr}
    (h : Q[c.pc]? = some ins) (hs : straight ins = true) : step w Q c = some (sem w c ins) := by
  cases ins <;> simp_all [step, sem, straight]

theorem step_jlt {w : ℕ} {Q : List Instr} {c : Cfg} {a b t : ℕ} (h : Q[c.pc]? = some (.jlt a b t)) :
    step w Q c = some ⟨if c.mem a < c.mem b then t else c.pc + 1, c.mem⟩ := by
  simp only [step, h]

theorem step_goto {w : ℕ} {Q : List Instr} {c : Cfg} {t : ℕ} (h : Q[c.pc]? = some (goto t)) :
    step w Q c = some ⟨t, c.mem⟩ := by
  simp [step, h, goto]

theorem sem_pc {w : ℕ} {c : Cfg} {ins : Instr} (hs : straight ins = true) : (sem w c ins).pc = c.pc + 1 := by
  cases ins <;> simp_all [sem, straight]

def run (w : ℕ) (c : Cfg) (l : List Instr) : Cfg := l.foldl (sem w) c

theorem run_nil (w : ℕ) (c : Cfg) : run w c [] = c := rfl

theorem run_cons (w : ℕ) (c : Cfg) (ins : Instr) (l : List Instr) :
    run w c (ins :: l) = run w (sem w c ins) l := rfl

theorem run_append (w : ℕ) (c : Cfg) (l₁ l₂ : List Instr) :
    run w c (l₁ ++ l₂) = run w (run w c l₁) l₂ := List.foldl_append

theorem run_pc {w : ℕ} : ∀ (l : List Instr) (c : Cfg), (∀ ins ∈ l, straight ins = true) →
    (run w c l).pc = c.pc + l.length
  | [], c, _ => rfl
  | ins :: l, c, hs => by
    rw [run_cons, run_pc l _ (fun i hi => hs i (List.mem_cons_of_mem _ hi)),
      sem_pc (hs ins (by simp))]
    simp only [List.length_cons]
    omega

theorem reach_run {w : ℕ} {Q : List Instr} :
    ∀ (l : List Instr) (c : Cfg), (∀ ins ∈ l, straight ins = true) →
      (∀ k < l.length, Q[c.pc + k]? = l[k]?) → Reach w Q c l.length (run w c l)
  | [], c, _, _ => Reach.refl c
  | ins :: l, c, hs, hf => by
    have h0 := hf 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
    have hs0 : straight ins = true := hs ins (by simp)
    have := reach_run (w := w) (Q := Q) l (sem w c ins)
      (fun i hi => hs i (List.mem_cons_of_mem _ hi)) (fun k hk => by
        rw [sem_pc hs0, Nat.add_assoc, Nat.add_comm 1 k]
        have := hf (k + 1) (by simp; omega)
        simpa using this)
    exact Reach.step _ _ _ _ (step_sem h0 hs0) this

theorem run_nops (w : ℕ) : ∀ (k : ℕ) (c : Cfg), c.mem 14 = 0 →
    run w c (List.replicate k nop) = ⟨c.pc + k, c.mem⟩
  | 0, c, _ => by cases c; rfl
  | k + 1, c, h => by
    have hs : sem w c nop = ⟨c.pc + 1, c.mem⟩ := by
      have hr : Function.update c.mem 14 (evalOp w .add (c.mem 14) (c.mem 14)) = c.mem := by
        rw [h]
        simp only [evalOp, Nat.add_zero, Nat.zero_mod]
        rw [← h, Function.update_eq_self]
      simp only [nop, sem, hr]
    rw [List.replicate_succ, run_cons, hs, run_nops w k ⟨c.pc + 1, c.mem⟩ h]
    simp only [Cfg.mk.injEq, and_true]
    omega

theorem run_addrB {W : ℕ} (hW : 1 ≤ W) (c : Cfg) (i : ℤ) (h3 : c.mem 3 = 2 ^ W) (h4 : c.mem 4 = 2 ^ W - 1)
    (h14 : c.mem 14 = 0) :
    run (2 * W) c (addrB i) = ⟨c.pc + 4, Function.update c.mem 6 (cellOf W (BitVec.ofInt W i))⟩ := by
  rw [← addr_val hW i]
  by_cases hi : i < 0
  · simp only [addrB, if_pos hi, run_cons, run_nil, sem, evalOp, Function.update_self, Function.update_idem,
      Function.update_of_ne (show (14 : ℕ) ≠ 6 by decide), Function.update_of_ne (show (4 : ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (3 : ℕ) ≠ 6 by decide), h3, h4, h14]
  · simp only [addrB, if_neg hi, run_cons, run_nil, sem, evalOp, Function.update_self, Function.update_idem,
      Function.update_of_ne (show (14 : ℕ) ≠ 6 by decide), Function.update_of_ne (show (4 : ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (3 : ℕ) ≠ 6 by decide), h3, h4, h14]

/-! ## Blocks of straight-line code -/

theorem pad_length {l : List Instr} (h : l.length ≤ 17) : (pad l).length = 17 := by
  simp only [pad, List.length_append, List.length_replicate]; omega

theorem reach_block {w : ℕ} {Q : List Instr} {c : Cfg} (l : List Instr)
    (hl : l.length ≤ 17) (hs : ∀ ins ∈ l, straight ins = true)
    (hf : ∀ k < 17, Q[c.pc + k]? = (pad l)[k]?) (h14 : (run w c l).mem 14 = 0) :
    Reach w Q c 17 ⟨c.pc + 17, (run w c l).mem⟩ := by
  have hsp : ∀ ins ∈ pad l, straight ins = true := by
    intro ins hi
    simp only [pad, List.mem_append, List.mem_replicate] at hi
    rcases hi with hi | ⟨_, rfl⟩
    · exact hs ins hi
    · rfl
  have := reach_run (w := w) (Q := Q) (pad l) c hsp (by rw [pad_length hl]; exact hf)
  rw [pad_length hl] at this
  have e : run w c (pad l) = ⟨c.pc + 17, (run w c l).mem⟩ := by
    rw [pad, run_append, run_nops w _ _ h14, run_pc l c hs]
    simp only [Cfg.mk.injEq, and_true]
    omega
  rwa [e] at this

/-! ## Where the blocks are -/

theorem getElem?_flatten_append {α : Type} : ∀ (L : List (List α)) (T : List α), (∀ l ∈ L, l.length = 17) →
    ∀ (p k : ℕ), p < L.length → k < 17 → (L.flatten ++ T)[17 * p + k]? = (L[p]?).bind (·[k]?)
  | [], _, _, p, _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | l :: L, T, h, 0, k, _, hk => by
    have hl := h l (by simp)
    rw [List.flatten_cons, List.append_assoc, List.getElem?_append_left (by omega)]
    simp
  | l :: L, T, h, p + 1, k, hp, hk => by
    have hl := h l (by simp)
    rw [List.flatten_cons, List.append_assoc, List.getElem?_append_right (by omega),
      show 17 * (p + 1) + k - l.length = 17 * p + k by omega,
      getElem?_flatten_append L T (fun l' hl' => h l' (by simp [hl'])) p k
        (by simpa using hp) hk]
    simp

theorem cblock_length (S np p : ℕ) (ins : EndStatement.Instr) : (cblock S np p ins).length = 17 := by
  cases ins <;> simp [cblock, pad, addrB, arith]

theorem fetch (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) {p : ℕ} (hp : p < P.length) {k : ℕ}
    (hk : k < 17) : (prog sh c' P)[S sh c' + 17 * p + k]? = (cblock (S sh c') P.length p P[p])[k]? := by
  have e : S sh c' + 17 * p + k = ((setup sh c').length + (17 * p + k)) + 1 := by unfold S; omega
  rw [e]
  unfold prog
  simp only [List.append_assoc, List.singleton_append]
  rw [List.getElem?_append_right (by simp), List.length_cons,
    show (setup sh c').length + (17 * p + k) + 1 - ((setup sh c').length + 1) = 17 * p + k by omega]
  unfold body
  rw [getElem?_flatten_append _ _ _ p k (by simpa using hp) hk]
  · simp [hp]
  · intro l hl
    simp only [List.mem_ofFn] at hl
    obtain ⟨q, rfl⟩ := hl
    exact cblock_length _ _ _ _

theorem tgt_lt {S np pc : ℕ} (h : pc < np) : tgt S np pc = S + 17 * pc := by simp [tgt, h]

theorem tgt_ge {S np pc : ℕ} (h : ¬ pc < np) : tgt S np pc = S + 17 * np := by simp [tgt, h]

theorem tgt_succ {S np pc : ℕ} (h : pc < np) : tgt S np (pc + 1) = S + 17 * pc + 17 := by
  unfold tgt; split_ifs <;> omega

/-! ## One block simulates one instruction -/

theorem write_block {sh : Shape} {c' : ℕ} {P : List EndStatement.Instr} {W n : ℕ} (hW : 4 ≤ W) {pc : ℕ}
    (hpc : pc < P.length) {m : ℤ → BitVec W} {c : Cfg} (hc : c.pc = S sh c' + 17 * pc)
    (hR : Regs W n c.mem) (hI : Inv W m c.mem) (l : List Instr) (hl : l.length ≤ 17)
    (hs : ∀ x ∈ l, straight x = true) (hf : ∀ k < 17, (prog sh c' P)[c.pc + k]? = (pad l)[k]?)
    (x v : BitVec W)
    (hfr : ∀ a, a ≠ 6 → a ≠ 7 → a ≠ 8 → a ≠ 9 →
      (run (2 * W) c l).mem a = Function.update c.mem (cellOf W x) v.toNat a) :
    ∃ d : Cfg, Reach (2 * W) (prog sh c' P) c 17 d ∧ d.pc = tgt (S sh c') P.length (pc + 1) ∧
      Regs W n d.mem ∧ Inv W (fun y => if y = x.toInt then v else m y) d.mem := by
  obtain ⟨hR', hI'⟩ := frame_write hW hR hI x v hfr
  refine ⟨_, reach_block l hl hs hf hR'.2.2.2.2.2, ?_, hR', hI'⟩
  show c.pc + 17 = _
  rw [hc, tgt_succ hpc]

theorem block_step (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hW : 4 ≤ W)
    (hN : A4C.NamesOK W P) (pc : ℕ) (hpc : pc < P.length) (t : ℕ) (m : ℤ → BitVec W) (c : Cfg)
    (hc : c.pc = S sh c' + 17 * pc) (hR : Regs W n c.mem) (hI : Inv W m c.mem) :
    (∃ k ≤ 17, ∃ pc' m₁ d, EndStatement.exec P (t + 1) pc m = EndStatement.exec P t pc' m₁ ∧
      Reach (2 * W) (prog sh c' P) c k d ∧ d.pc = tgt (S sh c') P.length pc' ∧ Regs W n d.mem ∧
      Inv W m₁ d.mem) ∨
    (∃ v d, EndStatement.exec P (t + 1) pc m = some (v, m) ∧ Reach (2 * W) (prog sh c' P) c 1 d ∧
      d.pc = S sh c' + 17 * P.length + (if v then 3 else 0) ∧ d.mem = c.mem) := by
  have hf : ∀ k < 17, (prog sh c' P)[c.pc + k]? = (cblock (S sh c') P.length pc P[pc])[k]? := by
    intro k hk; rw [hc]; exact fetch sh c' P hpc hk
  have hg : P.getD pc .reject = P[pc] := by simp [List.getD_eq_getElem?_getD, hpc]
  have hnm : ∀ i ∈ A4C.names P[pc], -(2 : ℤ) ^ (W - 1) ≤ i ∧ i < 2 ^ (W - 1) :=
    hN _ (List.getElem_mem hpc)
  have hW1 : 1 ≤ W := by omega
  have hge := cellOf_ge hW
  have n2 : ∀ x, cellOf W x ≠ 2 := fun x => by have := hge x; omega
  have n3 : ∀ x, cellOf W x ≠ 3 := fun x => by have := hge x; omega
  have n4 : ∀ x, cellOf W x ≠ 4 := fun x => by have := hge x; omega
  have n5 : ∀ x, cellOf W x ≠ 5 := fun x => by have := hge x; omega
  have n6 : ∀ x, cellOf W x ≠ 6 := fun x => by have := hge x; omega
  have n7 : ∀ x, cellOf W x ≠ 7 := fun x => by have := hge x; omega
  have n8 : ∀ x, cellOf W x ≠ 8 := fun x => by have := hge x; omega
  have n9 : ∀ x, cellOf W x ≠ 9 := fun x => by have := hge x; omega
  have n14 : ∀ x, cellOf W x ≠ 14 := fun x => by have := hge x; omega
  have n2' : ∀ x, 2 ≠ cellOf W x := fun x => (n2 x).symm
  have n3' : ∀ x, 3 ≠ cellOf W x := fun x => (n3 x).symm
  have n4' : ∀ x, 4 ≠ cellOf W x := fun x => (n4 x).symm
  have n5' : ∀ x, 5 ≠ cellOf W x := fun x => (n5 x).symm
  have n6' : ∀ x, 6 ≠ cellOf W x := fun x => (n6 x).symm
  have n7' : ∀ x, 7 ≠ cellOf W x := fun x => (n7 x).symm
  have n8' : ∀ x, 8 ≠ cellOf W x := fun x => (n8 x).symm
  have n9' : ∀ x, 9 ≠ cellOf W x := fun x => (n9 x).symm
  have n14' : ∀ x, 14 ≠ cellOf W x := fun x => (n14 x).symm
  have hrd := inv_read hI
  have hH := add_H hW1
  obtain ⟨h1, h2, h3, h4, h5, h14⟩ := hR
  generalize P[pc] = ins at hf hg hnm
  cases ins with
  | one i =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    left
    obtain ⟨d, hr, hd, hR', hI'⟩ := write_block hW hpc hc ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (addrB i ++ [.store 6 2]) (by simp [addrB])
      (by simp [addrB, straight])
      (fun k hk => by rw [hf k hk]; rfl) (BitVec.ofInt W i) 1
      (by
        intro a a6 a7 a8 a9
        simp only [run_append, run_addrB hW1, run_cons, run_nil, sem, evalOp, Function.update_apply, if_true, if_false, ↓reduceIte, Nat.reduceEqDiff, h1, h2,
          h3, h4, h5, h14, n2, n3, n4, n5, n6, n7, n8, n9, n14, n2', n3', n4', n5', n6', n7', n8', n9', n14',
          a6, a7, a8, a9, hrd, hH, hi, toNat_one' hW1])
    rw [hi] at hI'
    exact ⟨17, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, hR', hI'⟩
  | add i j k =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    have hj := toInt_ofInt_name hW1 (hnm j (by simp [A4C.names]))
    have hk := toInt_ofInt_name hW1 (hnm k (by simp [A4C.names]))
    left
    obtain ⟨d, hr, hd, hR', hI'⟩ := write_block hW hpc hc ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (arith .add i j k) (by simp [arith, addrB])
      (by simp [arith, addrB, straight])
      (fun k hk => by rw [hf k hk]; rfl) (BitVec.ofInt W i) (m j + m k)
      (by
        intro a a6 a7 a8 a9
        simp only [arith, run_append, run_addrB hW1, run_cons, run_nil, sem, evalOp, Function.update_apply, if_true, if_false, ↓reduceIte, Nat.reduceEqDiff,
          h1, h2, h3, h4, h5, h14, n2, n3, n4, n5, n6, n7, n8, n9, n14, n2', n3', n4', n5', n6', n7', n8',
          n9', n14', a6, a7, a8, a9, hrd, hH, hi, hj, hk, val_add])
    rw [hi] at hI'
    exact ⟨17, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, hR', hI'⟩
  | sub i j k =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    have hj := toInt_ofInt_name hW1 (hnm j (by simp [A4C.names]))
    have hk := toInt_ofInt_name hW1 (hnm k (by simp [A4C.names]))
    left
    obtain ⟨d, hr, hd, hR', hI'⟩ := write_block hW hpc hc ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (arith .sub i j k) (by simp [arith, addrB])
      (by simp [arith, addrB, straight])
      (fun k hk => by rw [hf k hk]; rfl) (BitVec.ofInt W i) (m j - m k)
      (by
        intro a a6 a7 a8 a9
        simp only [arith, run_append, run_addrB hW1, run_cons, run_nil, sem, evalOp, Function.update_apply, if_true, if_false, ↓reduceIte, Nat.reduceEqDiff,
          h1, h2, h3, h4, h5, h14, n2, n3, n4, n5, n6, n7, n8, n9, n14, n2', n3', n4', n5', n6', n7', n8',
          n9', n14', a6, a7, a8, a9, hrd, hH, hi, hj, hk, val_sub])
    rw [hi] at hI'
    exact ⟨17, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, hR', hI'⟩
  | mul i j k =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    have hj := toInt_ofInt_name hW1 (hnm j (by simp [A4C.names]))
    have hk := toInt_ofInt_name hW1 (hnm k (by simp [A4C.names]))
    left
    obtain ⟨d, hr, hd, hR', hI'⟩ := write_block hW hpc hc ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (arith .mul i j k) (by simp [arith, addrB])
      (by simp [arith, addrB, straight])
      (fun k hk => by rw [hf k hk]; rfl) (BitVec.ofInt W i) (m j * m k)
      (by
        intro a a6 a7 a8 a9
        simp only [arith, run_append, run_addrB hW1, run_cons, run_nil, sem, evalOp, Function.update_apply, if_true, if_false, ↓reduceIte, Nat.reduceEqDiff,
          h1, h2, h3, h4, h5, h14, n2, n3, n4, n5, n6, n7, n8, n9, n14, n2', n3', n4', n5', n6', n7', n8',
          n9', n14', a6, a7, a8, a9, hrd, hH, hi, hj, hk, val_mul])
    rw [hi] at hI'
    exact ⟨17, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, hR', hI'⟩
  | load i j =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    have hj := toInt_ofInt_name hW1 (hnm j (by simp [A4C.names]))
    left
    obtain ⟨d, hr, hd, hR', hI'⟩ := write_block hW hpc hc ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (addrB j ++ [.load 7 6, .op .add 7 7 3, .load 8 7] ++ addrB i ++ [.store 6 8]) (by simp [addrB])
      (by simp [addrB, straight])
      (fun k hk => by rw [hf k hk]; rfl) (BitVec.ofInt W i) (m (m j).toInt)
      (by
        intro a a6 a7 a8 a9
        simp only [run_append, run_addrB hW1, run_cons, run_nil, sem, evalOp, Function.update_apply, if_true, if_false, ↓reduceIte, Nat.reduceEqDiff,
          h1, h2, h3, h4, h5, h14, n2, n3, n4, n5, n6, n7, n8, n9, n14, n2', n3', n4', n5', n6', n7', n8',
          n9', n14', a6, a7, a8, a9, hrd, hH, hi, hj])
    rw [hi] at hI'
    exact ⟨17, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, hR', hI'⟩
  | store i j =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    have hj := toInt_ofInt_name hW1 (hnm j (by simp [A4C.names]))
    left
    obtain ⟨d, hr, hd, hR', hI'⟩ := write_block hW hpc hc ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (addrB i ++ [.load 7 6, .op .add 7 7 3] ++ addrB j ++ [.load 8 6, .store 7 8]) (by simp [addrB])
      (by simp [addrB, straight])
      (fun k hk => by rw [hf k hk]; rfl) (m i) (m j)
      (by
        intro a a6 a7 a8 a9
        simp only [run_append, run_addrB hW1, run_cons, run_nil, sem, evalOp, Function.update_apply, if_true, if_false, ↓reduceIte, Nat.reduceEqDiff,
          h1, h2, h3, h4, h5, h14, n2, n3, n4, n5, n6, n7, n8, n9, n14, n2', n3', n4', n5', n6', n7', n8',
          n9', n14', a6, a7, a8, a9, hrd, hH, hi, hj])
    exact ⟨17, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, hR', hI'⟩
  | bltz i l =>
    have hi := toInt_ofInt_name hW1 (hnm i (by simp [A4C.names]))
    left
    have hs : ∀ x ∈ addrB i ++ [Instr.load 7 6], straight x = true := by simp [addrB, straight]
    have hlen : (addrB i ++ [Instr.load 7 6]).length = 5 := by simp [addrB]
    have hfpre : ∀ k < (addrB i ++ [Instr.load 7 6]).length,
        (prog sh c' P)[c.pc + k]? = (addrB i ++ [Instr.load 7 6])[k]? := by
      intro k hk
      rw [hlen] at hk
      rw [hf k (by omega)]
      interval_cases k <;> simp [cblock, pad, addrB]
    have r1 := reach_run (w := 2 * W) (Q := prog sh c' P) _ c hs hfpre
    rw [hlen] at r1
    have hrun : run (2 * W) c (addrB i ++ [Instr.load 7 6]) =
        ⟨c.pc + 5, Function.update (Function.update c.mem 6 (cellOf W (BitVec.ofInt W i))) 7 (m i).toNat⟩ := by
      simp only [run_append, run_addrB hW1 _ _ h3 h4 h14, run_cons, run_nil, sem, Function.update_self,
        Function.update_apply, n6, if_false, hrd, hi, Cfg.mk.injEq, and_true]
    rw [hrun] at r1
    obtain ⟨hR', hI'⟩ := frame_keep (mem' := Function.update (Function.update c.mem 6
      (cellOf W (BitVec.ofInt W i))) 7 (m i).toNat) hW ⟨h1, h2, h3, h4, h5, h14⟩ hI
      (fun a a6 a7 _ _ => by simp [Function.update_apply, a6, a7])
    have hj5 : (prog sh c' P)[c.pc + 5]? = some (.jlt 7 5 (S sh c' + 17 * (pc + 1))) := by
      rw [hf 5 (by norm_num)]; simp [cblock, pad, addrB]
    have hj6 : (prog sh c' P)[c.pc + 5 + 1]? = some (goto (tgt (S sh c') P.length l)) := by
      rw [hf 6 (by norm_num)]; simp [cblock, pad, addrB]
    have st1 := step_jlt (w := 2 * W) (c := ⟨c.pc + 5, Function.update (Function.update c.mem 6
      (cellOf W (BitVec.ofInt W i))) 7 (m i).toNat⟩) hj5
    have hex : EndStatement.exec P (t + 1) pc m =
        EndStatement.exec P t (if (m i).toInt < 0 then l else pc + 1) m := by
      simp only [EndStatement.exec, hg]
    have h7 : Function.update (Function.update c.mem 6 (cellOf W (BitVec.ofInt W i))) 7 (m i).toNat 7 =
        (m i).toNat := Function.update_self _ _ _
    have h75 : Function.update (Function.update c.mem 6 (cellOf W (BitVec.ofInt W i))) 7 (m i).toNat 5 =
        2 ^ (W - 1) := by simp [Function.update_apply, h5]
    simp only [h7, h75] at st1
    by_cases hneg : (m i).toInt < 0
    · have hc5 : ¬ (m i).toNat < 2 ^ (W - 1) := fun h => (bltz_iff hW1 (m i)).mp h hneg
      rw [if_neg hc5] at st1
      have st2 := step_goto (w := 2 * W) (c := ⟨c.pc + 5 + 1, Function.update (Function.update c.mem 6
        (cellOf W (BitVec.ofInt W i))) 7 (m i).toNat⟩) hj6
      refine ⟨7, by norm_num, l, m, _, by rw [hex, if_pos hneg],
        reach_trans r1 (Reach.step _ _ _ _ st1 (Reach.step _ _ _ _ st2 (Reach.refl _))), rfl, hR', hI'⟩
    · have hc5 : (m i).toNat < 2 ^ (W - 1) := (bltz_iff hW1 (m i)).mpr hneg
      rw [if_pos hc5] at st1
      refine ⟨6, by norm_num, pc + 1, m, _, by rw [hex, if_neg hneg],
        reach_trans r1 (Reach.step _ _ _ _ st1 (Reach.refl _)), ?_, hR', hI'⟩
      show S sh c' + 17 * (pc + 1) = _
      rw [tgt_succ hpc]; ring
  | accept =>
    right
    have hs : (prog sh c' P)[c.pc]? = some (goto (S sh c' + 17 * P.length + 3)) := by
      have := hf 0 (by norm_num); simpa [cblock, pad] using this
    exact ⟨true, ⟨S sh c' + 17 * P.length + 3, c.mem⟩, by simp only [EndStatement.exec, hg],
      Reach.step _ _ _ _ (step_goto hs) (Reach.refl _), by simp, rfl⟩
  | reject =>
    right
    have hs : (prog sh c' P)[c.pc]? = some (goto (S sh c' + 17 * P.length)) := by
      have := hf 0 (by norm_num); simpa [cblock, pad] using this
    exact ⟨false, ⟨S sh c' + 17 * P.length, c.mem⟩, by simp only [EndStatement.exec, hg],
      Reach.step _ _ _ _ (step_goto hs) (Reach.refl _), by simp, rfl⟩

/-- The body simulates Anthropic's run, at most 17 steps per step. -/
theorem core (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hW : 4 ≤ W)
    (hN : A4C.NamesOK W P) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (v : Bool) (m' : Int → BitVec W),
      EndStatement.exec P t pc m = some (v, m') →
      ∀ s : Cfg, s.pc = tgt (S sh c') P.length pc → Regs W n s.mem → Inv W m s.mem →
      ∃ t' ≤ 17 * t, ∃ d : Cfg, Reach (2 * W) (prog sh c' P) s t' d ∧
        d.pc = S sh c' + 17 * P.length + (if v then 3 else 0) ∧ Regs W n d.mem ∧ Inv W m' d.mem := by
  intro t
  induction t with
  | zero =>
    intro pc m v m' h
    simp [EndStatement.exec] at h
  | succ t ih =>
    intro pc m v m' hex c hc hR hI
    by_cases hpc : pc < P.length
    · rcases block_step sh c' P W n hW hN pc hpc t m c (by rw [hc, tgt_lt hpc]) hR hI with
        ⟨k, hk, pc', m₁, d₁, he, hr, hd1, hdR, hdI⟩ | ⟨v', d₁, he, hr, hd1, hdm⟩
      · rw [he] at hex
        obtain ⟨t', ht', d, hr', hdpc, hdR', hdI'⟩ := ih pc' m₁ v m' hex d₁ hd1 hdR hdI
        exact ⟨k + t', by omega, d, reach_trans hr hr', hdpc, hdR', hdI'⟩
      · rw [he] at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        exact ⟨1, by omega, d₁, hr, hd1, by rw [hdm]; exact hR, by rw [hdm]; exact hI⟩
    · have hex' : EndStatement.exec P (t + 1) pc m = some (false, m) := by
        simp [EndStatement.exec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hpc)]
      rw [hex'] at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      refine ⟨0, by omega, c, Reach.refl c, ?_, hR, hI⟩
      rw [hc, tgt_ge hpc]; simp

end A4BK

#print axioms A4BK.reach_trans
#print axioms A4BK.reach_iter
#print axioms A4BK.core
