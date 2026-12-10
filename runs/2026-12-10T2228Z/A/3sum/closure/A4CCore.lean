import Closure.A4CProg

/-!
# A4, reader C: the core simulation (writer 1, run 2026-12-10T2228Z)

`core`: each instruction of Anthropic's program `P` is simulated by its block of 10 instructions of reader C's
word RAM (`prog sh P`), keeping r0 = 0 and the memory invariant `Inv`; so a halting run of `P` in `t` steps
becomes a partial run (`Reach`) of the body in at most `10 t` steps that ends at the accept or reject exit.
`reach_trans`, `reach_runs`: gluing partial runs.

Method: `sem`/`run` give the effect of straight-line code (`reach_run`); `run_addr` computes `addr`;
`fetch` locates block `p` at `S sh + 10 p`; `block_step` treats one block per instruction kind.
-/

namespace A4C

open Reader3SC

theorem reach_trans {w n : ℕ} {P : List (Instr R)} {inp : ℕ → ℕ} {c d e : Config R} {t₁ t₂ : ℕ}
    (h₁ : Reach w n P inp c t₁ d) (h₂ : Reach w n P inp d t₂ e) : Reach w n P inp c (t₁ + t₂) e := by
  induction h₁ with
  | refl c => simpa using h₂
  | step c c' d t hs _ ih =>
    rw [Nat.add_right_comm]
    exact Reach.step _ _ _ _ hs (ih h₂)

theorem reach_runs {w n : ℕ} {P : List (Instr R)} {inp : ℕ → ℕ} {c d e : Config R} {t₁ t₂ : ℕ}
    (h₁ : Reach w n P inp c t₁ d) (h₂ : Runs w n P inp d t₂ e) : Runs w n P inp c (t₁ + t₂) e := by
  induction h₁ with
  | refl c => simpa using h₂
  | step c c' d t hs _ ih =>
    rw [Nat.add_right_comm]
    exact Runs.step _ _ _ _ hs (ih h₂)

/-! ## Words -/

theorem wrap_cast (w : ℕ) (x : ℤ) : ((wrap w x : ℕ) : ℤ) = x % 2 ^ w :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem wrap_natCast (w a : ℕ) : wrap w (a : ℤ) = a % 2 ^ w := by
  unfold wrap
  rw [show ((2 : ℤ) ^ w) = ((2 ^ w : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem wrap_eq_of_dvd {w : ℕ} {x y : ℤ} (k : ℤ) (h : y - x = 2 ^ w * k) : wrap w x = wrap w y := by
  unfold wrap
  have : x ≡ y [ZMOD 2 ^ w] := Int.modEq_iff_dvd.mpr ⟨k, h⟩
  rw [this]

theorem toNat_add_wrap {W : ℕ} (x y : BitVec W) :
    (x + y).toNat = wrap W ((x.toNat : ℤ) + (y.toNat : ℤ)) := by
  rw [← Nat.cast_add, wrap_natCast, BitVec.toNat_add]

theorem toNat_mul_wrap {W : ℕ} (x y : BitVec W) :
    (x * y).toNat = wrap W ((x.toNat : ℤ) * (y.toNat : ℤ)) := by
  rw [← Nat.cast_mul, wrap_natCast, BitVec.toNat_mul]

theorem toNat_sub_wrap {W : ℕ} (x y : BitVec W) :
    (x - y).toNat = wrap W ((x.toNat : ℤ) - (y.toNat : ℤ)) := by
  rw [BitVec.toNat_sub, ← wrap_natCast]
  apply wrap_eq_of_dvd (-1)
  have := y.isLt
  push_cast [Nat.cast_sub this.le]
  ring

theorem toNat_one_wrap {W : ℕ} (_hW : 1 ≤ W) : (1 : BitVec W).toNat = wrap W ((1 : ℕ) : ℤ) := by
  rw [wrap_natCast]
  exact BitVec.toNat_ofNat 1 W

theorem wrap_eq_toNat_ofInt (W : ℕ) (i : ℤ) : wrap W i = (BitVec.ofInt W i).toNat := by
  unfold wrap
  rw [BitVec.toNat_ofInt]
  norm_cast

theorem bltz_cond {W : ℕ} (x : BitVec W) :
    (wrap W ((x.toNat : ℤ) + (x.toNat : ℤ)) < x.toNat) ↔ x.toInt < 0 := by
  rw [← Nat.cast_add, wrap_natCast, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  generalize x.toNat = u at *
  generalize 2 ^ W = M at *
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro h' <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro h' <;> omega

/-! ## Names and the memory invariant -/

theorem toInt_ofInt_name {W : ℕ} (hW : 1 ≤ W) {i : ℤ}
    (hi : -(2 : ℤ) ^ (W - 1) ≤ i ∧ i < 2 ^ (W - 1)) : (BitVec.ofInt W i).toInt = i :=
  BitVec.toInt_ofInt_eq_self (by omega) hi.1 hi.2

theorem inv_read {W : ℕ} {m : ℤ → BitVec W} {mem : ℕ → ℕ} (h : Inv W m mem) (a : BitVec W) :
    mem a.toNat = (m a.toInt).toNat := by
  have := h a.toNat a.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem inv_write {W : ℕ} {m : ℤ → BitVec W} {mem : ℕ → ℕ} (h : Inv W m mem) (a v : BitVec W) :
    Inv W (fun x => if x = a.toInt then v else m x) (Function.update mem a.toNat v.toNat) := by
  intro u hu
  by_cases hua : u = a.toNat
  · subst hua
    simp [BitVec.ofNat_toNat]
  · rw [Function.update_of_ne hua, h u hu]
    have hne : (BitVec.ofNat W u).toInt ≠ a.toInt := by
      intro he
      apply hua
      rw [← BitVec.toInt_inj.mp he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
    simp [hne]

theorem inv_read_name {W : ℕ} (hW : 1 ≤ W) {m : ℤ → BitVec W} {mem : ℕ → ℕ} (h : Inv W m mem) {i : ℤ}
    (hi : -(2 : ℤ) ^ (W - 1) ≤ i ∧ i < 2 ^ (W - 1)) : mem (wrap W i) = (m i).toNat := by
  rw [wrap_eq_toNat_ofInt, inv_read h, toInt_ofInt_name hW hi]

/-! ## Straight-line code -/

def straight : Instr R → Bool
  | .const _ _ => true
  | .add _ _ _ => true
  | .sub _ _ _ => true
  | .mul _ _ _ => true
  | .lt _ _ _ => true
  | .load _ _ => true
  | .store _ _ => true
  | _ => false

def sem (w : ℕ) (c : Config R) : Instr R → Config R
  | .const r v => ⟨c.pc + 1, Function.update c.regs r (wrap w v), c.mem, c.out⟩
  | .add r s t => ⟨c.pc + 1, Function.update c.regs r (wrap w ((c.regs s : ℤ) + (c.regs t : ℤ))), c.mem, c.out⟩
  | .sub r s t => ⟨c.pc + 1, Function.update c.regs r (wrap w ((c.regs s : ℤ) - (c.regs t : ℤ))), c.mem, c.out⟩
  | .mul r s t => ⟨c.pc + 1, Function.update c.regs r (wrap w ((c.regs s : ℤ) * (c.regs t : ℤ))), c.mem, c.out⟩
  | .lt r s t => ⟨c.pc + 1, Function.update c.regs r (if c.regs s < c.regs t then 1 else 0), c.mem, c.out⟩
  | .load r s => ⟨c.pc + 1, Function.update c.regs r (c.mem (c.regs s)), c.mem, c.out⟩
  | .store s t => ⟨c.pc + 1, c.regs, Function.update c.mem (c.regs s) (c.regs t), c.out⟩
  | _ => c

theorem stepCfg_sem {w n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {c : Config R} {ins : Instr R}
    (h : Q[c.pc]? = some ins) (hs : straight ins = true) :
    stepCfg w n Q inp c = some (sem w c ins) := by
  cases ins <;> simp_all [stepCfg, sem, straight]

theorem stepCfg_jmpz {w n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {c : Config R} {r : Fin R} {tg : ℕ}
    (h : Q[c.pc]? = some (.jmpz r tg)) :
    stepCfg w n Q inp c =
      some (if c.regs r = 0 then { c with pc := tg } else { c with pc := c.pc + 1 }) := by
  simp only [stepCfg, h]
  split_ifs <;> rfl

theorem stepCfg_jmp {w n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {c : Config R} {tg : ℕ}
    (h : Q[c.pc]? = some (.jmp tg)) : stepCfg w n Q inp c = some { c with pc := tg } := by
  simp only [stepCfg, h]

theorem sem_pc {w : ℕ} {c : Config R} {ins : Instr R} (hs : straight ins = true) :
    (sem w c ins).pc = c.pc + 1 := by
  cases ins <;> simp_all [sem, straight]

def run (w : ℕ) (c : Config R) (l : List (Instr R)) : Config R := l.foldl (sem w) c

theorem run_nil (w : ℕ) (c : Config R) : run w c [] = c := rfl

theorem run_cons (w : ℕ) (c : Config R) (ins : Instr R) (l : List (Instr R)) :
    run w c (ins :: l) = run w (sem w c ins) l := rfl

theorem run_append (w : ℕ) (c : Config R) (l₁ l₂ : List (Instr R)) :
    run w c (l₁ ++ l₂) = run w (run w c l₁) l₂ := List.foldl_append

theorem run_pc {w : ℕ} : ∀ (l : List (Instr R)) (c : Config R), (∀ ins ∈ l, straight ins = true) →
    (run w c l).pc = c.pc + l.length
  | [], c, _ => rfl
  | ins :: l, c, hs => by
    rw [run_cons, run_pc l _ (fun i hi => hs i (List.mem_cons_of_mem _ hi)),
      sem_pc (hs ins (by simp))]
    simp only [List.length_cons]
    omega

theorem reach_run {w n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} :
    ∀ (l : List (Instr R)) (c : Config R), (∀ ins ∈ l, straight ins = true) →
      (∀ k < l.length, Q[c.pc + k]? = l[k]?) → Reach w n Q inp c l.length (run w c l)
  | [], c, _, _ => Reach.refl c
  | ins :: l, c, hs, hf => by
    have h0 := hf 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
    have hs0 : straight ins = true := hs ins (by simp)
    have := reach_run (w := w) (n := n) (Q := Q) (inp := inp) l (sem w c ins)
      (fun i hi => hs i (List.mem_cons_of_mem _ hi)) (fun k hk => by
        rw [sem_pc hs0, Nat.add_assoc, Nat.add_comm 1 k]
        have := hf (k + 1) (by simp; omega)
        simpa using this)
    exact Reach.step _ _ _ _ (stepCfg_sem h0 hs0) this

theorem run_nops (w : ℕ) : ∀ (k : ℕ) (c : Config R), c.regs 0 = 0 →
    run w c (List.replicate k nop) = ⟨c.pc + k, c.regs, c.mem, c.out⟩
  | 0, c, _ => by cases c; rfl
  | k + 1, c, h => by
    have hs : sem w c nop = ⟨c.pc + 1, c.regs, c.mem, c.out⟩ := by
      have hr : Function.update c.regs 0 (wrap w ((c.regs 0 : ℤ) + (c.regs 0 : ℤ))) = c.regs := by
        rw [h]
        simp only [Nat.cast_zero, add_zero]
        rw [show wrap w 0 = 0 by simp [wrap], ← h, Function.update_eq_self]
      simp only [nop, sem, hr]
    rw [List.replicate_succ, run_cons, hs, run_nops w k ⟨c.pc + 1, c.regs, c.mem, c.out⟩ h]
    simp only [Config.mk.injEq, and_true]
    omega

theorem run_addr (w : ℕ) (c : Config R) (i : ℤ) :
    run w c (addr 1 i) =
      ⟨c.pc + 2, Function.update c.regs 1 (wrap w ((c.regs 0 : ℤ) + i)), c.mem, c.out⟩ := by
  unfold addr
  split_ifs with hi
  · simp only [run_cons, run_nil, sem, Function.update_idem, Function.update_self,
      Function.update_of_ne (show (0 : Fin R) ≠ 1 by decide), Config.mk.injEq, and_true]
    refine ⟨by trivial, ?_⟩
    congr 1
    apply wrap_eq_of_dvd (-((i.natAbs : ℤ) / 2 ^ w))
    rw [wrap_cast, Int.emod_def, Int.ofNat_natAbs_of_nonpos hi.le]
    ring
  · simp only [run_cons, run_nil, sem, Function.update_idem, Function.update_self,
      Function.update_of_ne (show (0 : Fin R) ≠ 1 by decide), Config.mk.injEq, and_true]
    refine ⟨by trivial, ?_⟩
    congr 1
    apply wrap_eq_of_dvd (((i.natAbs : ℤ) / 2 ^ w))
    rw [wrap_cast, Int.emod_def, Int.natAbs_of_nonneg (not_lt.mp hi)]
    ring


/-! ## Blocks of straight-line code -/

theorem pad_length {l : List (Instr R)} (h : l.length ≤ 10) : (pad l).length = 10 := by
  simp only [pad, List.length_append, List.length_replicate]; omega

theorem reach_block {w n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {c : Config R} (l : List (Instr R))
    (hl : l.length ≤ 10) (hs : ∀ ins ∈ l, straight ins = true)
    (hf : ∀ k < 10, Q[c.pc + k]? = (pad l)[k]?) (h0 : (run w c l).regs 0 = 0) :
    Reach w n Q inp c 10 ⟨c.pc + 10, (run w c l).regs, (run w c l).mem, (run w c l).out⟩ := by
  have hsp : ∀ ins ∈ pad l, straight ins = true := by
    intro ins hi
    simp only [pad, List.mem_append, List.mem_replicate] at hi
    rcases hi with hi | ⟨_, rfl⟩
    · exact hs ins hi
    · rfl
  have := reach_run (w := w) (n := n) (Q := Q) (inp := inp) (pad l) c hsp
    (by rw [pad_length hl]; exact hf)
  rw [pad_length hl] at this
  have e : run w c (pad l) = ⟨c.pc + 10, (run w c l).regs, (run w c l).mem, (run w c l).out⟩ := by
    rw [pad, run_append, run_nops w _ _ h0, run_pc l c hs]
    simp only [Config.mk.injEq, and_true]
    omega
  rwa [e] at this

/-! ## Where the blocks are -/

theorem getElem?_flatten_append {α : Type} : ∀ (L : List (List α)) (T : List α), (∀ l ∈ L, l.length = 10) →
    ∀ (p k : ℕ), p < L.length → k < 10 → (L.flatten ++ T)[10 * p + k]? = (L[p]?).bind (·[k]?)
  | [], _, _, p, _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | l :: L, T, h, 0, k, _, hk => by
    have hl := h l (by simp)
    rw [List.flatten_cons, List.append_assoc, List.getElem?_append_left (by omega)]
    simp
  | l :: L, T, h, p + 1, k, hp, hk => by
    have hl := h l (by simp)
    rw [List.flatten_cons, List.append_assoc, List.getElem?_append_right (by omega),
      show 10 * (p + 1) + k - l.length = 10 * p + k by omega,
      getElem?_flatten_append L T (fun l' hl' => h l' (by simp [hl'])) p k
        (by simpa using hp) hk]
    simp

theorem cblock_length (S np p : ℕ) (ins : EndStatement.Instr) : (cblock S np p ins).length = 10 := by
  cases ins <;> simp [cblock, pad, addr]

theorem fetch (sh : Shape) (P : List EndStatement.Instr) {p : ℕ} (hp : p < P.length) {k : ℕ}
    (hk : k < 10) : (prog sh P)[S sh + 10 * p + k]? = (cblock (S sh) P.length p P[p])[k]? := by
  unfold prog
  rw [List.append_assoc, List.getElem?_append_right (by unfold S; omega),
    show S sh + 10 * p + k - (setup sh).length = 10 * p + k by unfold S; omega]
  unfold body
  rw [getElem?_flatten_append _ _ _ p k (by simpa using hp) hk]
  · simp [hp]
  · intro l hl
    simp only [List.mem_ofFn] at hl
    obtain ⟨q, rfl⟩ := hl
    exact cblock_length _ _ _ _

theorem tgt_lt {S np pc : ℕ} (h : pc < np) : tgt S np pc = S + 10 * pc := by simp [tgt, h]

theorem tgt_ge {S np pc : ℕ} (h : ¬ pc < np) : tgt S np pc = S + 10 * np := by simp [tgt, h]

theorem tgt_succ {S np pc : ℕ} (h : pc < np) : tgt S np (pc + 1) = S + 10 * pc + 10 := by
  unfold tgt; split_ifs <;> omega

/-! ## One block simulates one instruction -/

theorem write_block {sh : Shape} {P : List EndStatement.Instr} {W n : ℕ} {inp : ℕ → ℕ} {pc : ℕ}
    (hpc : pc < P.length) {m : ℤ → BitVec W} {c : Config R} (hc : c.pc = S sh + 10 * pc)
    (hI : Inv W m c.mem) (l : List (Instr R)) (hl : l.length ≤ 10) (hs : ∀ x ∈ l, straight x = true)
    (hf : ∀ k < 10, (prog sh P)[c.pc + k]? = (pad l)[k]?)
    (a v : BitVec W) (h0 : (run W c l).regs 0 = 0)
    (hmem : (run W c l).mem = Function.update c.mem a.toNat v.toNat) (hout : (run W c l).out = c.out) :
    ∃ d : Config R, Reach W n (prog sh P) inp c 10 d ∧ d.pc = tgt (S sh) P.length (pc + 1) ∧
      d.regs 0 = 0 ∧ Inv W (fun x => if x = a.toInt then v else m x) d.mem ∧ d.out = c.out := by
  refine ⟨_, reach_block l hl hs hf h0, ?_, h0, ?_, hout⟩
  · show c.pc + 10 = _
    rw [hc, tgt_succ hpc]
  · show Inv W _ (run W c l).mem
    rw [hmem]
    exact inv_write hI a v

theorem block_step (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (hN : NamesOK W P)
    (inp : ℕ → ℕ) (pc : ℕ) (hpc : pc < P.length) (t : ℕ) (m : ℤ → BitVec W) (c : Config R)
    (hc : c.pc = S sh + 10 * pc) (h0 : c.regs 0 = 0) (hI : Inv W m c.mem) :
    (∃ k ≤ 10, ∃ pc' m₁ d, EndStatement.exec P (t + 1) pc m = EndStatement.exec P t pc' m₁ ∧
      Reach W n (prog sh P) inp c k d ∧ d.pc = tgt (S sh) P.length pc' ∧ d.regs 0 = 0 ∧
      Inv W m₁ d.mem ∧ d.out = c.out) ∨
    (∃ v d, EndStatement.exec P (t + 1) pc m = some (v, m) ∧ Reach W n (prog sh P) inp c 1 d ∧
      d.pc = S sh + 10 * P.length + (if v then 3 else 0) ∧ d.regs 0 = 0 ∧ d.mem = c.mem ∧
      d.out = c.out) := by
  have hf : ∀ k < 10, (prog sh P)[c.pc + k]? = (cblock (S sh) P.length pc P[pc])[k]? := by
    intro k hk; rw [hc]; exact fetch sh P hpc hk
  have hg : P.getD pc .reject = P[pc] := by simp [List.getD_eq_getElem?_getD, hpc]
  have hnm : ∀ i ∈ names P[pc], -(2 : ℤ) ^ (W - 1) ≤ i ∧ i < 2 ^ (W - 1) :=
    hN _ (List.getElem_mem hpc)
  have hW1 : 1 ≤ W := by omega
  generalize P[pc] = ins at hf hg hnm
  cases ins with
  | one i =>
    have hi := hnm i (by simp [names])
    left
    obtain ⟨d, hr, hd, h0', hI', ho'⟩ := write_block (n := n) (inp := inp) hpc hc hI
      (addr 1 i ++ [.const 2 1, .store 1 2]) (by simp [addr])
      (by simp only [addr]; split_ifs <;> simp [straight])
      (fun k hk => by rw [hf k hk]; rfl) (BitVec.ofInt W i) 1
      (by simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0])
      (by
        rw [← wrap_eq_toNat_ofInt, toNat_one_wrap hW1]
        simp only [run_append, run_addr, run_cons, run_nil, sem]
        simp [h0])
      (by simp only [run_append, run_addr, run_cons, run_nil, sem])
    rw [toInt_ofInt_name hW1 hi] at hI'
    exact ⟨10, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, h0', hI', ho'⟩
  | add i j k =>
    have hi := hnm i (by simp [names])
    have e1 := inv_read_name hW1 hI (hnm j (by simp [names]))
    have e2 := inv_read_name hW1 hI (hnm k (by simp [names]))
    left
    obtain ⟨d, hr, hd, h0', hI', ho'⟩ := write_block (n := n) (inp := inp) hpc hc hI
      (addr 1 j ++ [.load 2 1] ++ addr 1 k ++ [.load 3 1, .add 4 2 3] ++ addr 1 i ++ [.store 1 4])
      (by simp [addr]) (by simp only [addr]; split_ifs <;> simp [straight])
      (fun k hk => by rw [hf k hk]; rfl)
      (BitVec.ofInt W i) (m j + m k)
      (by simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0])
      (by
        rw [← wrap_eq_toNat_ofInt, toNat_add_wrap]
        simp only [run_append, run_addr, run_cons, run_nil, sem]
        simp [h0, e1, e2])
      (by simp only [run_append, run_addr, run_cons, run_nil, sem])
    rw [toInt_ofInt_name hW1 hi] at hI'
    exact ⟨10, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, h0', hI', ho'⟩
  | sub i j k =>
    have hi := hnm i (by simp [names])
    have e1 := inv_read_name hW1 hI (hnm j (by simp [names]))
    have e2 := inv_read_name hW1 hI (hnm k (by simp [names]))
    left
    obtain ⟨d, hr, hd, h0', hI', ho'⟩ := write_block (n := n) (inp := inp) hpc hc hI
      (addr 1 j ++ [.load 2 1] ++ addr 1 k ++ [.load 3 1, .sub 4 2 3] ++ addr 1 i ++ [.store 1 4])
      (by simp [addr]) (by simp only [addr]; split_ifs <;> simp [straight])
      (fun k hk => by rw [hf k hk]; rfl)
      (BitVec.ofInt W i) (m j - m k)
      (by simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0])
      (by
        rw [← wrap_eq_toNat_ofInt, toNat_sub_wrap]
        simp only [run_append, run_addr, run_cons, run_nil, sem]
        simp [h0, e1, e2])
      (by simp only [run_append, run_addr, run_cons, run_nil, sem])
    rw [toInt_ofInt_name hW1 hi] at hI'
    exact ⟨10, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, h0', hI', ho'⟩
  | mul i j k =>
    have hi := hnm i (by simp [names])
    have e1 := inv_read_name hW1 hI (hnm j (by simp [names]))
    have e2 := inv_read_name hW1 hI (hnm k (by simp [names]))
    left
    obtain ⟨d, hr, hd, h0', hI', ho'⟩ := write_block (n := n) (inp := inp) hpc hc hI
      (addr 1 j ++ [.load 2 1] ++ addr 1 k ++ [.load 3 1, .mul 4 2 3] ++ addr 1 i ++ [.store 1 4])
      (by simp [addr]) (by simp only [addr]; split_ifs <;> simp [straight])
      (fun k hk => by rw [hf k hk]; rfl)
      (BitVec.ofInt W i) (m j * m k)
      (by simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0])
      (by
        rw [← wrap_eq_toNat_ofInt, toNat_mul_wrap]
        simp only [run_append, run_addr, run_cons, run_nil, sem]
        simp [h0, e1, e2])
      (by simp only [run_append, run_addr, run_cons, run_nil, sem])
    rw [toInt_ofInt_name hW1 hi] at hI'
    exact ⟨10, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, h0', hI', ho'⟩
  | load i j =>
    have hi := hnm i (by simp [names])
    have e1 := inv_read_name hW1 hI (hnm j (by simp [names]))
    have e2 := inv_read hI (m j)
    left
    obtain ⟨d, hr, hd, h0', hI', ho'⟩ := write_block (n := n) (inp := inp) hpc hc hI
      (addr 1 j ++ [.load 2 1, .load 3 2] ++ addr 1 i ++ [.store 1 3])
      (by simp [addr]) (by simp only [addr]; split_ifs <;> simp [straight])
      (fun k hk => by rw [hf k hk]; rfl)
      (BitVec.ofInt W i) (m (m j).toInt)
      (by simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0])
      (by
        rw [← wrap_eq_toNat_ofInt]
        simp only [run_append, run_addr, run_cons, run_nil, sem]
        simp [h0, e1, e2])
      (by simp only [run_append, run_addr, run_cons, run_nil, sem])
    rw [toInt_ofInt_name hW1 hi] at hI'
    exact ⟨10, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, h0', hI', ho'⟩
  | store i j =>
    have e1 := inv_read_name hW1 hI (hnm i (by simp [names]))
    have e2 := inv_read_name hW1 hI (hnm j (by simp [names]))
    left
    obtain ⟨d, hr, hd, h0', hI', ho'⟩ := write_block (n := n) (inp := inp) hpc hc hI
      (addr 1 i ++ [.load 2 1] ++ addr 1 j ++ [.load 3 1, .store 2 3])
      (by simp [addr]) (by simp only [addr]; split_ifs <;> simp [straight])
      (fun k hk => by rw [hf k hk]; rfl)
      (m i) (m j)
      (by simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0])
      (by
        simp only [run_append, run_addr, run_cons, run_nil, sem]
        simp [h0, e1, e2])
      (by simp only [run_append, run_addr, run_cons, run_nil, sem])
    exact ⟨10, le_rfl, pc + 1, _, d, by simp only [EndStatement.exec, hg], hr, hd, h0', hI', ho'⟩
  | bltz i l =>
    have e1 := inv_read_name hW1 hI (hnm i (by simp [names]))
    left
    obtain ⟨pre, hpre⟩ : ∃ pre : List (Instr R),
        pre = addr 1 i ++ [.load 2 1, .add 3 2 2, .lt 4 3 2] := ⟨_, rfl⟩
    have hlen : pre.length = 5 := by simp [hpre, addr]
    have hs : ∀ x ∈ pre, straight x = true := by
      rw [hpre]; simp only [addr]; split_ifs <;> simp [straight]
    have hblk : ∀ k < 10, (prog sh P)[c.pc + k]? = (pre ++ ([.jmpz 4 (S sh + 10 * (pc + 1)),
        .jmp (tgt (S sh) P.length l)] ++ List.replicate 3 nop))[k]? := by
      intro k hk
      rw [hf k hk, hpre]
      simp [cblock, pad, addr]
    have hfpre : ∀ k < pre.length, (prog sh P)[c.pc + k]? = pre[k]? := by
      intro k hk
      rw [hblk k (by omega), List.getElem?_append_left hk]
    have r1 := reach_run (w := W) (n := n) (Q := prog sh P) (inp := inp) pre c hs hfpre
    rw [hlen] at r1
    have hpc5 : (run W c pre).pc = c.pc + 5 := by rw [run_pc pre c hs, hlen]
    have h05 : (run W c pre).regs 0 = 0 := by
      rw [hpre]; simp only [run_append, run_addr, run_cons, run_nil, sem]; simp [h0]
    have h45 : (run W c pre).regs 4 =
        if wrap W (((m i).toNat : ℤ) + ((m i).toNat : ℤ)) < (m i).toNat then 1 else 0 := by
      rw [hpre]; simp only [run_append, run_addr, run_cons, run_nil, sem]
      simp [h0, e1]
    have hm5 : (run W c pre).mem = c.mem := by
      rw [hpre]; simp only [run_append, run_addr, run_cons, run_nil, sem]
    have ho5 : (run W c pre).out = c.out := by
      rw [hpre]; simp only [run_append, run_addr, run_cons, run_nil, sem]
    have hj5 : (prog sh P)[(run W c pre).pc]? = some (.jmpz 4 (S sh + 10 * (pc + 1))) := by
      rw [hpc5, hblk 5 (by norm_num), List.getElem?_append_right (by omega), hlen]
      simp
    have hex : EndStatement.exec P (t + 1) pc m =
        EndStatement.exec P t (if (m i).toInt < 0 then l else pc + 1) m := by
      simp only [EndStatement.exec, hg]
    by_cases hneg : (m i).toInt < 0
    · have h4 : (run W c pre).regs 4 = 1 := by rw [h45, if_pos ((bltz_cond (m i)).mpr hneg)]
      have st1 : stepCfg W n (prog sh P) inp (run W c pre) =
          some { run W c pre with pc := (run W c pre).pc + 1 } := by
        rw [stepCfg_jmpz hj5, if_neg (by rw [h4]; decide)]
      have hj6 : (prog sh P)[({ run W c pre with pc := (run W c pre).pc + 1 } : Config R).pc]? =
          some (.jmp (tgt (S sh) P.length l)) := by
        show (prog sh P)[(run W c pre).pc + 1]? = _
        rw [hpc5, Nat.add_assoc, hblk 6 (by norm_num), List.getElem?_append_right (by omega), hlen]
        simp
      have st2 := stepCfg_jmp (w := W) (n := n) (inp := inp) hj6
      refine ⟨7, by norm_num, l, m, { run W c pre with pc := tgt (S sh) P.length l },
        by rw [hex, if_pos hneg], ?_, rfl, h05, ?_, ho5⟩
      · exact reach_trans r1 (Reach.step _ _ _ _ st1 (Reach.step _ _ _ _ st2 (Reach.refl _)))
      · show Inv W m (run W c pre).mem
        rw [hm5]; exact hI
    · have h4 : (run W c pre).regs 4 = 0 := by
        rw [h45, if_neg (fun h => hneg ((bltz_cond (m i)).mp h))]
      have st1 : stepCfg W n (prog sh P) inp (run W c pre) =
          some { run W c pre with pc := S sh + 10 * (pc + 1) } := by
        rw [stepCfg_jmpz hj5, if_pos h4]
      refine ⟨6, by norm_num, pc + 1, m, { run W c pre with pc := S sh + 10 * (pc + 1) },
        by rw [hex, if_neg hneg], ?_, ?_, h05, ?_, ho5⟩
      · exact reach_trans r1 (Reach.step _ _ _ _ st1 (Reach.refl _))
      · show S sh + 10 * (pc + 1) = _
        rw [tgt_succ hpc]; ring
      · show Inv W m (run W c pre).mem
        rw [hm5]; exact hI
  | accept =>
    right
    have hs : (prog sh P)[c.pc]? = some (.jmp (S sh + 10 * P.length + 3)) := by
      have := hf 0 (by norm_num); simpa [cblock, pad] using this
    exact ⟨true, { c with pc := S sh + 10 * P.length + 3 }, by simp only [EndStatement.exec, hg],
      Reach.step _ _ _ _ (stepCfg_jmp hs) (Reach.refl _), by simp, h0, rfl, rfl⟩
  | reject =>
    right
    have hs : (prog sh P)[c.pc]? = some (.jmp (S sh + 10 * P.length)) := by
      have := hf 0 (by norm_num); simpa [cblock, pad] using this
    exact ⟨false, { c with pc := S sh + 10 * P.length }, by simp only [EndStatement.exec, hg],
      Reach.step _ _ _ _ (stepCfg_jmp hs) (Reach.refl _), by simp, h0, rfl, rfl⟩

/-- The body simulates Anthropic's run, at most 10 steps per step. -/
theorem core (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (hN : NamesOK W P)
    (inp : ℕ → ℕ) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (v : Bool) (m' : Int → BitVec W),
      EndStatement.exec P t pc m = some (v, m') →
      ∀ c : Config R, c.pc = tgt (S sh) P.length pc → c.regs 0 = 0 → Inv W m c.mem →
      ∃ t' ≤ 10 * t, ∃ d : Config R, Reach W n (prog sh P) inp c t' d ∧
        d.pc = S sh + 10 * P.length + (if v then 3 else 0) ∧ d.regs 0 = 0 ∧ Inv W m' d.mem ∧
        d.out = c.out := by
  intro t
  induction t with
  | zero =>
    intro pc m v m' h
    simp [EndStatement.exec] at h
  | succ t ih =>
    intro pc m v m' hex c hc h0 hI
    by_cases hpc : pc < P.length
    · rcases block_step sh P W n hW hN inp pc hpc t m c (by rw [hc, tgt_lt hpc]) h0 hI with
        ⟨k, hk, pc', m₁, d₁, he, hr, hd1, hd0, hdI, hdo⟩ | ⟨v', d₁, he, hr, hd1, hd0, hdm, hdo⟩
      · rw [he] at hex
        obtain ⟨t', ht', d, hr', hdpc, hd0', hdI', hdo'⟩ := ih pc' m₁ v m' hex d₁ hd1 hd0 hdI
        exact ⟨k + t', by omega, d, reach_trans hr hr', hdpc, hd0', hdI', hdo'.trans hdo⟩
      · rw [he] at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        exact ⟨1, by omega, d₁, hr, hd1, hd0, by rw [hdm]; exact hI, hdo⟩
    · have hex' : EndStatement.exec P (t + 1) pc m = some (false, m) := by
        simp [EndStatement.exec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hpc)]
      rw [hex'] at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      refine ⟨0, by omega, c, Reach.refl c, ?_, h0, hI, rfl⟩
      rw [hc, tgt_ge hpc]; simp

end A4C

#print axioms A4C.reach_trans
#print axioms A4C.reach_runs
#print axioms A4C.core
