import Closure.A4CCore

/-!
# A4, reader C: setup, body and exits together (writer 2, run 2026-12-10T2228Z)

`solve`: a halting run of Anthropic's program `P` (`hex`) becomes a halting run of `prog sh P` on reader C's
tape. `setup_reach`: the setup code (`n` into cell 0, copy loop, APSP fix loop) reaches the body's start with
the memory invariant `Inv` for Anthropic's initial memory; `core` (A4CCore) runs the body to an exit;
`exits_dec` / `exits_out`: the exits emit `expectedOut` and halt.

Method: one lemma per instruction kind (`s_const`, …, `s_jmpz`) for one step of `Reach`; loop lemmas
(`copy_loop`, `fix_loop`, `out_loop`, `mul_rep`) by induction on the remaining iterations; instruction fetches
from `setup_eq` / `exits_eq` and `gr`.
-/

namespace A4C

open Reader3SC

section Steps
variable {w n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {c d : Config R} {k : ℕ}

theorem s_const {r : Fin R} {v : ℕ} (hf : Q[c.pc]? = some (.const r v))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r (wrap w v), c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_size {r : Fin R} (hf : Q[c.pc]? = some (.size r))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r n, c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_input {r s : Fin R} (hf : Q[c.pc]? = some (.input r s))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r (inp (c.regs s)), c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_add {r s t : Fin R} (hf : Q[c.pc]? = some (.add r s t))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r (wrap w ((c.regs s : ℤ) + (c.regs t : ℤ))),
      c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_mul {r s t : Fin R} (hf : Q[c.pc]? = some (.mul r s t))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r (wrap w ((c.regs s : ℤ) * (c.regs t : ℤ))),
      c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_lt {r s t : Fin R} (hf : Q[c.pc]? = some (.lt r s t))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r (if c.regs s < c.regs t then 1 else 0),
      c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_load {r s : Fin R} (hf : Q[c.pc]? = some (.load r s))
    (h : Reach w n Q inp ⟨c.pc + 1, Function.update c.regs r (c.mem (c.regs s)), c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_store {s t : Fin R} (hf : Q[c.pc]? = some (.store s t))
    (h : Reach w n Q inp ⟨c.pc + 1, c.regs, Function.update c.mem (c.regs s) (c.regs t), c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_emit {r : Fin R} (hf : Q[c.pc]? = some (.emit r))
    (h : Reach w n Q inp ⟨c.pc + 1, c.regs, c.mem, c.out ++ [c.regs r]⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_jmp {tg : ℕ} (hf : Q[c.pc]? = some (.jmp tg))
    (h : Reach w n Q inp ⟨tg, c.regs, c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf]) h

theorem s_jz {r : Fin R} {tg : ℕ} (hf : Q[c.pc]? = some (.jmpz r tg)) (h0 : c.regs r = 0)
    (h : Reach w n Q inp ⟨tg, c.regs, c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf, h0]) h

theorem s_jnz {r : Fin R} {tg : ℕ} (hf : Q[c.pc]? = some (.jmpz r tg)) (h0 : c.regs r ≠ 0)
    (h : Reach w n Q inp ⟨c.pc + 1, c.regs, c.mem, c.out⟩ k d) :
    Reach w n Q inp c (k + 1) d :=
  Reach.step _ _ _ _ (by simp [stepCfg, hf, h0]) h

theorem r_halt (hf : Q[c.pc]? = some .halt) : Runs w n Q inp c 0 c :=
  Runs.halt c (by simp [stepCfg, hf])

end Steps

theorem wrap_nat_lt {w a : ℕ} (h : a < 2 ^ w) : wrap w (a : ℤ) = a := by
  rw [wrap_natCast, Nat.mod_eq_of_lt h]

theorem wrap_add_lt {w a b : ℕ} (h : a + b < 2 ^ w) : wrap w ((a : ℤ) + (b : ℤ)) = a + b := by
  rw [← Nat.cast_add, wrap_nat_lt h]

theorem wrap_mul_nat {w a b : ℕ} : wrap w ((a : ℤ) * (b : ℤ)) = a * b % 2 ^ w := by
  rw [← Nat.cast_mul, wrap_natCast]

theorem wrap_succ_lt {w a : ℕ} (h : a + 1 < 2 ^ w) : wrap w ((a : ℤ) + 1) = a + 1 := by
  have := wrap_add_lt (w := w) (a := a) (b := 1) h
  simpa using this

theorem wrap_zero (w : ℕ) : wrap w 0 = 0 := by simp [wrap]

theorem setup_eq (sh : Shape) : setup sh = [Instr.size 7, .const 8 1, .const 6 sh.α] ++
    (List.replicate sh.e (Instr.mul 6 6 7) ++ ([Instr.store 0 7, .const 5 0] ++ (copyLoop (5 + sh.e) ++
    (if sh.fix then [Instr.mul 6 7 7, .const 5 0] ++ fixLoop (5 + sh.e + 9) else [])))) := by
  simp [setup]
  rw [show sh.e + 2 + 1 + 1 + 1 = 5 + sh.e by omega]

theorem gr {α : Type} {l₁ l₂ : List α} {i j : ℕ} (h : i = l₁.length + j) : (l₁ ++ l₂)[i]? = l₂[j]? := by
  subst h; rw [List.getElem?_append_right (by omega)]; simp

theorem setup_len (sh : Shape) : (setup sh).length = 12 + sh.e + (if sh.fix then 12 else 0) := by
  rw [setup_eq]; split_ifs <;> simp [copyLoop, fixLoop] <;> omega

theorem body_length (S : ℕ) (P : List EndStatement.Instr) : (body S P).length = 10 * P.length := by
  simp [body, List.length_flatten, cblock_length, List.sum_ofFn]
  ring

theorem prog_setup (sh : Shape) (P : List EndStatement.Instr) {k : ℕ} (hk : k < (setup sh).length) :
    (prog sh P)[k]? = (setup sh)[k]? := by
  unfold prog; rw [List.append_assoc, List.getElem?_append_left hk]

theorem prog_exits (sh : Shape) (P : List EndStatement.Instr) (k : ℕ) :
    (prog sh P)[S sh + 10 * P.length + k]? = (exits sh (S sh + 10 * P.length))[k]? := by
  unfold prog; rw [gr (j := k) (by simp [body_length, S])]

theorem setup_fm (sh : Shape) {i : ℕ} (hi : i < sh.e) : (setup sh)[3 + i]? = some (.mul 6 6 7) := by
  rw [setup_eq, gr (j := i) (by simp), List.getElem?_append_left (by simp; omega)]
  simp [hi]

theorem setup_fst (sh : Shape) : (setup sh)[3 + sh.e]? = some (.store 0 7) := by
  rw [setup_eq, gr (j := sh.e) (by simp), gr (j := 0) (by simp)]; rfl

theorem setup_fc5 (sh : Shape) : (setup sh)[3 + sh.e + 1]? = some (.const 5 0) := by
  rw [setup_eq, gr (j := sh.e + 1) (by simp; omega), gr (j := 1) (by simp)]; rfl

theorem setup_fcopy (sh : Shape) {k : ℕ} (hk : k < 7) :
    (setup sh)[5 + sh.e + k]? = (copyLoop (5 + sh.e))[k]? := by
  rw [setup_eq, gr (j := 2 + sh.e + k) (by simp; omega), gr (j := 2 + k) (by simp; omega),
    gr (j := k) (by simp), List.getElem?_append_left (by simp [copyLoop] <;> omega)]

theorem setup_ffix (sh : Shape) (hfix : sh.fix = true) (k : ℕ) :
    (setup sh)[12 + sh.e + k]? = ([Instr.mul 6 7 7, .const 5 0] ++ fixLoop (5 + sh.e + 9))[k]? := by
  rw [setup_eq, if_pos hfix, gr (j := 9 + sh.e + k) (by simp; omega), gr (j := 9 + k) (by simp; omega),
    gr (j := 7 + k) (by simp; omega), gr (j := k) (by simp [copyLoop])]

theorem copy_iter {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {q : ℕ}
    (hC : ∀ k < 7, Q[q + k]? = (copyLoop q)[k]?) (c : Config R) (hc : c.pc = q)
    (hi : c.regs 5 < c.regs 6) (h8 : c.regs 8 = 1) (hb : c.regs 5 + 1 < 2 ^ W) :
    ∃ d, Reach W n Q inp c 7 d ∧ d.pc = q ∧ d.regs 5 = c.regs 5 + 1 ∧ d.regs 0 = c.regs 0 ∧
      d.regs 6 = c.regs 6 ∧ d.regs 7 = c.regs 7 ∧ d.regs 8 = 1 ∧
      d.mem = Function.update c.mem (c.regs 5 + 1) (inp (c.regs 5)) ∧ d.out = c.out := by
  obtain ⟨pc, rg, mm, o⟩ := c
  simp only at hc hi h8 hb ⊢
  subst hc
  have f0 : Q[pc]? = some (.lt 9 5 6) := by simpa [copyLoop] using hC 0 (by norm_num)
  have f1 : Q[pc + 1]? = some (.jmpz 9 (pc + 7)) := by simpa [copyLoop] using hC 1 (by norm_num)
  have f2 : Q[pc + 2]? = some (.input 2 5) := by simpa [copyLoop] using hC 2 (by norm_num)
  have f3 : Q[pc + 3]? = some (.add 3 5 8) := by simpa [copyLoop] using hC 3 (by norm_num)
  have f4 : Q[pc + 4]? = some (.store 3 2) := by simpa [copyLoop] using hC 4 (by norm_num)
  have f5 : Q[pc + 5]? = some (.add 5 5 8) := by simpa [copyLoop] using hC 5 (by norm_num)
  have f6 : Q[pc + 6]? = some (.jmp pc) := by simpa [copyLoop] using hC 6 (by norm_num)
  refine ⟨_, s_lt f0 (s_jnz f1 ?_ (s_input f2 (s_add f3 (s_store f4 (s_add f5 (s_jmp f6
    (Reach.refl _))))))), ?_⟩
  · simp [hi]
  · simp [Function.update_apply, h8, wrap_succ_lt hb]

theorem wrap_one_eq {w : ℕ} (hw : 1 ≤ w) : wrap w 1 = 1 := by
  have := wrap_nat_lt (w := w) (a := 1) (Nat.one_lt_two_pow (by omega))
  simpa using this

theorem copy_loop {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {q : ℕ}
    (hC : ∀ k < 7, Q[q + k]? = (copyLoop q)[k]?) (B : ℕ → ℕ) (L : ℕ) (hL : L < 2 ^ W) :
    ∀ k (c : Config R), c.pc = q → c.regs 5 + k = L → c.regs 6 = L → c.regs 8 = 1 →
      (∀ u, c.mem u = if 1 ≤ u ∧ u ≤ c.regs 5 then inp (u - 1) else B u) →
      ∃ d, Reach W n Q inp c (7 * k + 2) d ∧ d.pc = q + 7 ∧ d.regs 0 = c.regs 0 ∧ d.regs 6 = L ∧
        d.regs 7 = c.regs 7 ∧ d.regs 8 = 1 ∧
        (∀ u, d.mem u = if 1 ≤ u ∧ u ≤ L then inp (u - 1) else B u) ∧ d.out = c.out := by
  intro k
  induction k with
  | zero =>
    intro c hc h5 h6 h8 hm
    obtain ⟨pc, rg, mm, o⟩ := c
    simp only at hc h5 h6 h8 hm ⊢
    subst hc
    have f0 : Q[pc]? = some (.lt 9 5 6) := by simpa [copyLoop] using hC 0 (by norm_num)
    have f1 : Q[pc + 1]? = some (.jmpz 9 (pc + 7)) := by simpa [copyLoop] using hC 1 (by norm_num)
    have h5' : rg 5 = L := by omega
    refine ⟨_, s_lt f0 (s_jz f1 ?_ (Reach.refl _)), rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [h5', h6]
    · simp
    · simp [h6]
    · simp
    · simp [h8]
    · intro u; show mm u = _; rw [hm u]; simp only [h5']
  | succ k ih =>
    intro c hc h5 h6 h8 hm
    obtain ⟨d1, hr1, hp1, h51, h01, h61, h71, h81, hm1, ho1⟩ :=
      copy_iter (W := W) (n := n) (inp := inp) hC c hc (by omega) h8 (by omega)
    obtain ⟨d, hr, hp, h0, h6', h7, h8', hm', ho⟩ := ih d1 hp1 (by omega) (by omega) h81 (by
      intro u
      rw [hm1, h51]
      by_cases hu : u = c.regs 5 + 1
      · subst hu; simp
      · rw [Function.update_of_ne hu, hm u]
        by_cases h1 : 1 ≤ u ∧ u ≤ c.regs 5
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)])
    refine ⟨d, ?_, hp, by rw [h0, h01], h6', by rw [h7, h71], h8', hm', by rw [ho, ho1]⟩
    rw [show 7 * (k + 1) + 2 = 7 + (7 * k + 2) by ring]
    exact reach_trans hr1 hr

theorem mul_rep {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {r s : Fin R} (hrs : r ≠ s) (x : ℕ) :
    ∀ (j p y : ℕ) (c : Config R), c.pc = p → c.regs s = x → c.regs r = y % 2 ^ W →
      (∀ i < j, Q[p + i]? = some (.mul r r s)) →
      ∃ d, Reach W n Q inp c j d ∧ d.pc = p + j ∧ d.regs r = y * x ^ j % 2 ^ W ∧
        (∀ t, t ≠ r → d.regs t = c.regs t) ∧ d.mem = c.mem ∧ d.out = c.out := by
  intro j
  induction j with
  | zero =>
    intro p y c hc hs hr _
    exact ⟨c, Reach.refl c, by simp [hc], by simp [hr], fun _ _ => rfl, rfl, rfl⟩
  | succ j ih =>
    intro p y c hc hs hr hf
    obtain ⟨pc, rg, mm, o⟩ := c
    simp only at hc hs hr ⊢
    subst hc
    have f0 : Q[pc]? = some (.mul r r s) := by simpa using hf 0 (by omega)
    obtain ⟨d, hd, hp, hdr, hdt, hdm, hdo⟩ := ih (pc + 1) (y * x)
      ⟨pc + 1, Function.update rg r (wrap W ((rg r : ℤ) * (rg s : ℤ))), mm, o⟩ rfl
      (by simp [Function.update_of_ne hrs.symm, hs]) (by show Function.update rg r _ r = _; rw [Function.update_self, wrap_mul_nat, hr, hs, Nat.mod_mul_mod])
      (fun i hi => by
        have := hf (i + 1) (by omega)
        rwa [show pc + (i + 1) = pc + 1 + i by omega] at this)
    refine ⟨d, s_mul f0 hd, by rw [hp]; omega, by rw [hdr, pow_succ]; congr 1; ring,
      fun t ht => by rw [hdt t ht]; simp [Function.update_of_ne ht], hdm, hdo⟩

theorem fix_iter {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {q : ℕ}
    (hF : ∀ k < 10, Q[q + k]? = (fixLoop q)[k]?) (c : Config R) (hc : c.pc = q)
    (hi : c.regs 5 < c.regs 6) (h8 : c.regs 8 = 1) (h0 : c.regs 0 = 0)
    (hb : c.regs 5 + 1 + c.regs 6 < 2 ^ W) :
    ∃ d, Reach W n Q inp c 9 d ∧ d.pc = q ∧ d.regs 5 = c.regs 5 + 1 ∧ d.regs 0 = 0 ∧
      d.regs 6 = c.regs 6 ∧ d.regs 8 = 1 ∧
      d.mem = (if c.mem (c.regs 5 + 1) = 0 then Function.update c.mem (c.regs 5 + 1 + c.regs 6) 0
        else c.mem) ∧ d.out = c.out := by
  obtain ⟨pc, rg, mm, o⟩ := c
  simp only at hc hi h8 h0 hb ⊢
  subst hc
  have hb1 : rg 5 + 1 < 2 ^ W := by omega
  have hw : wrap W ((rg 5 : ℤ) + 1 + (rg 6 : ℤ)) = rg 5 + 1 + rg 6 := by
    have := wrap_add_lt (w := W) (a := rg 5 + 1) (b := rg 6) hb
    push_cast at this
    exact this
  have f0 : Q[pc]? = some (.lt 9 5 6) := by simpa [fixLoop] using hF 0 (by norm_num)
  have f1 : Q[pc + 1]? = some (.jmpz 9 (pc + 10)) := by simpa [fixLoop] using hF 1 (by norm_num)
  have f2 : Q[pc + 2]? = some (.add 3 5 8) := by simpa [fixLoop] using hF 2 (by norm_num)
  have f3 : Q[pc + 3]? = some (.load 2 3) := by simpa [fixLoop] using hF 3 (by norm_num)
  have f4 : Q[pc + 4]? = some (.add 3 3 6) := by simpa [fixLoop] using hF 4 (by norm_num)
  have f5 : Q[pc + 5]? = some (.jmpz 2 (pc + 7)) := by simpa [fixLoop] using hF 5 (by norm_num)
  have f6 : Q[pc + 6]? = some (.jmp (pc + 8)) := by simpa [fixLoop] using hF 6 (by norm_num)
  have f7 : Q[pc + 7]? = some (.store 3 0) := by simpa [fixLoop] using hF 7 (by norm_num)
  have f8 : Q[pc + 8]? = some (.add 5 5 8) := by simpa [fixLoop] using hF 8 (by norm_num)
  have f9 : Q[pc + 9]? = some (.jmp pc) := by simpa [fixLoop] using hF 9 (by norm_num)
  by_cases hz : mm (rg 5 + 1) = 0
  · refine ⟨_, s_lt f0 (s_jnz f1 ?_ (s_add f2 (s_load f3 (s_add f4 (s_jz f5 ?_ (s_store f7 (s_add f8
      (s_jmp f9 (Reach.refl _))))))))), ?_⟩
    · simp [hi]
    · simp [h8, wrap_succ_lt hb1, hz]
    · simp [h8, wrap_succ_lt hb1, hz, hw, h0]
  · refine ⟨_, s_lt f0 (s_jnz f1 ?_ (s_add f2 (s_load f3 (s_add f4 (s_jnz f5 ?_ (s_jmp f6 (s_add f8
      (s_jmp f9 (Reach.refl _))))))))), ?_⟩
    · simp [hi]
    · simp [h8, wrap_succ_lt hb1, hz]
    · simp [h8, wrap_succ_lt hb1, hz, h0]

theorem fix_loop {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {q : ℕ}
    (hF : ∀ k < 10, Q[q + k]? = (fixLoop q)[k]?) (F : ℕ → ℕ) (N : ℕ) (hN : 2 * N + 1 < 2 ^ W) :
    ∀ k (c : Config R), c.pc = q → c.regs 5 + k = N → c.regs 6 = N → c.regs 8 = 1 → c.regs 0 = 0 →
      (∀ u, c.mem u = if N + 1 ≤ u ∧ u < N + 1 + c.regs 5 ∧ F (u - N) = 0 then 0 else F u) →
      ∃ d, Reach W n Q inp c (9 * k + 2) d ∧ d.pc = q + 10 ∧ d.regs 0 = 0 ∧
        (∀ u, d.mem u = if N + 1 ≤ u ∧ u < N + 1 + N ∧ F (u - N) = 0 then 0 else F u) ∧
        d.out = c.out := by
  intro k
  induction k with
  | zero =>
    intro c hc h5 h6 h8 h0 hm
    obtain ⟨pc, rg, mm, o⟩ := c
    simp only at hc h5 h6 h8 h0 hm ⊢
    subst hc
    have f0 : Q[pc]? = some (.lt 9 5 6) := by simpa [fixLoop] using hF 0 (by norm_num)
    have f1 : Q[pc + 1]? = some (.jmpz 9 (pc + 10)) := by simpa [fixLoop] using hF 1 (by norm_num)
    have h5' : rg 5 = N := by omega
    refine ⟨_, s_lt f0 (s_jz f1 ?_ (Reach.refl _)), rfl, ?_, ?_, rfl⟩
    · simp [h5', h6]
    · simp [h0]
    · intro u; show mm u = _; rw [hm u]; simp only [h5']
  | succ k ih =>
    intro c hc h5 h6 h8 h0 hm
    obtain ⟨d1, hr1, hp1, h51, h01, h61, h81, hm1, ho1⟩ :=
      fix_iter (W := W) (n := n) (inp := inp) hF c hc (by omega) h8 h0 (by omega)
    obtain ⟨d, hr, hp, h0', hm', ho⟩ := ih d1 hp1 (by omega) (by omega) h81 h01 (by
      intro u
      rw [hm1, h51, h6]
      have hread : c.mem (c.regs 5 + 1) = F (c.regs 5 + 1) := by rw [hm, if_neg (by omega)]
      rw [hread]
      by_cases hz : F (c.regs 5 + 1) = 0
      · rw [if_pos hz]
        by_cases hu : u = c.regs 5 + 1 + N
        · subst hu
          rw [Function.update_self, if_pos ⟨by omega, by omega, by
            rwa [show c.regs 5 + 1 + N - N = c.regs 5 + 1 by omega]⟩]
        · rw [Function.update_of_ne hu, hm u]
          by_cases hA : N + 1 ≤ u ∧ u < N + 1 + c.regs 5 ∧ F (u - N) = 0
          · rw [if_pos hA, if_pos ⟨hA.1, by omega, hA.2.2⟩]
          · rw [if_neg hA, if_neg (fun h => hA ⟨h.1, by omega, h.2.2⟩)]
      · rw [if_neg hz, hm u]
        by_cases hA : N + 1 ≤ u ∧ u < N + 1 + c.regs 5 ∧ F (u - N) = 0
        · rw [if_pos hA, if_pos ⟨hA.1, by omega, hA.2.2⟩]
        · rw [if_neg hA, if_neg ?_]
          rintro ⟨h1, h2, h3⟩
          apply hA
          refine ⟨h1, ?_, h3⟩
          by_contra hlt
          have hu : u = c.regs 5 + 1 + N := by omega
          subst hu
          apply hz
          rwa [show c.regs 5 + 1 + N - N = c.regs 5 + 1 by omega] at h3)
    refine ⟨d, ?_, hp, h0', hm', by rw [ho, ho1]⟩
    rw [show 9 * (k + 1) + 2 = 9 + (9 * k + 2) by ring]
    exact reach_trans hr1 hr

theorem out_iter {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {q : ℕ}
    (hO : ∀ k < 8, Q[q + k]? = (outLoop q)[k]?) (c : Config R) (hc : c.pc = q)
    (hi : c.regs 5 < c.regs 9) (h8 : c.regs 8 = 1) (hb : c.regs 6 + c.regs 5 < 2 ^ W)
    (hb1 : c.regs 5 + 1 < 2 ^ W) :
    ∃ d, Reach W n Q inp c 7 d ∧ d.pc = q ∧ d.regs 5 = c.regs 5 + 1 ∧ d.regs 6 = c.regs 6 ∧
      d.regs 8 = 1 ∧ d.regs 9 = c.regs 9 ∧ d.mem = c.mem ∧
      d.out = c.out ++ [c.mem (c.regs 6 + c.regs 5)] := by
  obtain ⟨pc, rg, mm, o⟩ := c
  simp only at hc hi h8 hb hb1 ⊢
  subst hc
  have f0 : Q[pc]? = some (.lt 4 5 9) := by simpa [outLoop] using hO 0 (by norm_num)
  have f1 : Q[pc + 1]? = some (.jmpz 4 (pc + 7)) := by simpa [outLoop] using hO 1 (by norm_num)
  have f2 : Q[pc + 2]? = some (.add 3 6 5) := by simpa [outLoop] using hO 2 (by norm_num)
  have f3 : Q[pc + 3]? = some (.load 2 3) := by simpa [outLoop] using hO 3 (by norm_num)
  have f4 : Q[pc + 4]? = some (.emit 2) := by simpa [outLoop] using hO 4 (by norm_num)
  have f5 : Q[pc + 5]? = some (.add 5 5 8) := by simpa [outLoop] using hO 5 (by norm_num)
  have f6 : Q[pc + 6]? = some (.jmp pc) := by simpa [outLoop] using hO 6 (by norm_num)
  refine ⟨_, s_lt f0 (s_jnz f1 ?_ (s_add f2 (s_load f3 (s_emit f4 (s_add f5 (s_jmp f6
    (Reach.refl _))))))), ?_⟩
  · simp [hi]
  · simp [h8, wrap_succ_lt hb1, wrap_add_lt hb]

theorem out_loop {W n : ℕ} {Q : List (Instr R)} {inp : ℕ → ℕ} {q : ℕ}
    (hO : ∀ k < 8, Q[q + k]? = (outLoop q)[k]?) (A : ℕ) :
    ∀ k (c : Config R), c.pc = q → c.regs 5 + k = c.regs 9 → c.regs 6 = A → c.regs 8 = 1 →
      A + c.regs 9 < 2 ^ W →
      ∃ d, Reach W n Q inp c (7 * k + 2) d ∧ d.pc = q + 7 ∧
        d.out = c.out ++ (List.range' (c.regs 5) k).map (fun a => c.mem (A + a)) := by
  intro k
  induction k with
  | zero =>
    intro c hc h5 h6 h8 hb
    obtain ⟨pc, rg, mm, o⟩ := c
    simp only at hc h5 h6 h8 hb ⊢
    subst hc
    have f0 : Q[pc]? = some (.lt 4 5 9) := by simpa [outLoop] using hO 0 (by norm_num)
    have f1 : Q[pc + 1]? = some (.jmpz 4 (pc + 7)) := by simpa [outLoop] using hO 1 (by norm_num)
    refine ⟨_, s_lt f0 (s_jz f1 ?_ (Reach.refl _)), rfl, ?_⟩
    · simp; omega
    · simp
  | succ k ih =>
    intro c hc h5 h6 h8 hb
    obtain ⟨d1, hr1, hp1, h51, h61, h81, h91, hm1, ho1⟩ :=
      out_iter (W := W) (n := n) (inp := inp) hO c hc (by omega) h8 (by omega) (by omega)
    obtain ⟨d, hr, hp, ho⟩ := ih d1 hp1 (by omega) (by omega) h81 (by omega)
    refine ⟨d, ?_, hp, ?_⟩
    · rw [show 7 * (k + 1) + 2 = 7 + (7 * k + 2) by ring]
      exact reach_trans hr1 hr
    · rw [ho, ho1, hm1, h51, h6]
      simp [List.range'_succ]


theorem toInt_ofNat_small {W u : ℕ} (hW : 1 ≤ W) (h : u < 2 ^ (W - 1)) :
    (BitVec.ofNat W u).toInt = u := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem inv_of (W n L : ℕ) (hW : 2 ≤ W) (hL : n + L < 2 ^ (W - 1)) (inp : List ℤ)
    (hlen : inp.length = L) (g : ℕ → ℤ) (hinp : ∀ i < L, inp.getD i 0 = g i) (mem : ℕ → ℕ)
    (hm : ∀ u, mem u = if u = 0 then n else if u ≤ L then wrap W (g (u - 1)) else 0) :
    Inv W (EndStatement.loadWords W ((n : ℤ) :: inp)) mem := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  intro u hu
  rw [hm u, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  unfold EndStatement.loadWords
  by_cases hs : 2 * u < 2 ^ W
  · have hn : ¬ ((u : ℤ) < 0) := by omega
    rw [if_pos hs, if_neg hn, Int.toNat_natCast]
    rcases u with _ | j
    · rw [if_pos rfl, List.getD_cons_zero, ← wrap_eq_toNat_ofInt, wrap_nat_lt (by omega)]
    · have h0 : j + 1 ≠ 0 := by omega
      rw [List.getD_cons_succ, if_neg h0]
      by_cases hj : j + 1 ≤ L
      · rw [if_pos hj, hinp j (by omega), ← wrap_eq_toNat_ofInt]
        simp
      · rw [if_neg hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp
  · have hneg : ((u : ℤ) - ((2 ^ W : ℕ) : ℤ)) < 0 := by omega
    rw [if_neg hs, if_pos hneg, if_neg (show u ≠ 0 by omega), if_neg (show ¬ u ≤ L by omega)]
    simp

theorem nofix_mem (sh : Shape) (W n L : ℕ) (cells : ℕ → ℤ) (hf : sh.fix = false) (u : ℕ) :
    (if 1 ≤ u ∧ u ≤ L then tapeOf W cells (u - 1) else (fun u => if u = 0 then n else 0) u) =
      if u = 0 then n else if u ≤ L then wrap W (fixCells sh n cells (u - 1)) else 0 := by
  have : ∀ i, fixCells sh n cells i = cells i := fun i => by simp [fixCells, hf]
  simp only [this, tapeOf]
  split_ifs <;> first | rfl | omega

theorem fix_mem (sh : Shape) (W n L : ℕ) (hW : 2 ≤ W) (hL : L = 2 * (n * n)) (cells : ℕ → ℤ)
    (hf : sh.fix = true) (hpres : ∀ i < n * n, cells i = 0 ∨ cells i = 1) (F : ℕ → ℕ)
    (hF : ∀ u, F u = if 1 ≤ u ∧ u ≤ L then tapeOf W cells (u - 1)
      else (fun u => if u = 0 then n else 0) u) (u : ℕ) :
    (if n * n + 1 ≤ u ∧ u < n * n + 1 + n * n ∧ F (u - n * n) = 0 then 0 else F u) =
      if u = 0 then n else if u ≤ L then wrap W (fixCells sh n cells (u - 1)) else 0 := by
  subst hL
  have hFu : F u = if u = 0 then n else if u ≤ 2 * (n * n) then wrap W (cells (u - 1)) else 0 := by
    rw [hF]; simp only [tapeOf]; split_ifs <;> first | rfl | omega
  by_cases hr : n * n + 1 ≤ u ∧ u < n * n + 1 + n * n
  · have hFN : F (u - n * n) = wrap W (cells (u - 1 - n * n)) := by
      rw [hF, if_pos (by omega)]; simp only [tapeOf]; congr 2; omega
    have hw1 : wrap W 1 = 1 := wrap_one_eq (by omega)
    rcases hpres (u - 1 - n * n) (by omega) with h0 | h1
    · have hz : F (u - n * n) = 0 := by rw [hFN, h0, wrap_zero]
      have hfc : fixCells sh n cells (u - 1) = 0 := by
        unfold fixCells; rw [if_pos ⟨hf, by omega, by omega, h0⟩]
      have hu0 : u ≠ 0 := by omega
      have hle : u ≤ 2 * (n * n) := by omega
      rw [if_pos ⟨hr.1, hr.2, hz⟩, hfc, wrap_zero]
      simp [hu0, hle]
    · have hne : F (u - n * n) ≠ 0 := by rw [hFN, h1, hw1]; exact one_ne_zero
      have hfc : fixCells sh n cells (u - 1) = cells (u - 1) := by
        unfold fixCells; rw [if_neg]; rintro ⟨-, -, -, h⟩; rw [h1] at h; exact one_ne_zero h
      rw [if_neg (fun h => hne h.2.2), hFu, hfc]
  · rw [if_neg (fun h => hr ⟨h.1, h.2.1⟩), hFu]
    have hfc : fixCells sh n cells (u - 1) = cells (u - 1) := by
      unfold fixCells; rw [if_neg]; rintro ⟨-, h1, h2, -⟩; exact hr ⟨by omega, by omega⟩
    rw [hfc]

theorem tgt_zero (S np : ℕ) : tgt S np 0 = S := by unfold tgt; split_ifs <;> omega

theorem exits_eq (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) :
    exits sh E = [Instr.halt, .halt, .halt, .size 7, .const 8 1, .const 6 sh.α] ++
      (List.replicate sh.e (Instr.mul 6 6 7) ++ ([Instr.const 9 γ] ++ (List.replicate f (Instr.mul 9 9 7) ++
      ([Instr.add 6 6 8, .const 5 0] ++ outLoop (E + 9 + sh.e + f))))) := by
  simp [exits, hout]
  congr 1; omega


theorem exits_fm6 (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) {i : ℕ} (hi : i < sh.e) :
    (exits sh E)[6 + i]? = some (.mul 6 6 7) := by
  rw [exits_eq sh E γ f hout, gr (j := i) (by simp), List.getElem?_append_left (by simp; omega)]
  simp [hi]

theorem exits_fc9 (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) :
    (exits sh E)[6 + sh.e]? = some (.const 9 γ) := by
  rw [exits_eq sh E γ f hout, gr (j := sh.e) (by simp), gr (j := 0) (by simp)]; rfl

theorem exits_fm9 (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) {i : ℕ} (hi : i < f) :
    (exits sh E)[7 + sh.e + i]? = some (.mul 9 9 7) := by
  rw [exits_eq sh E γ f hout, gr (j := 1 + sh.e + i) (by simp <;> omega),
    gr (j := 1 + i) (by simp <;> omega), gr (j := i) (by simp <;> omega),
    List.getElem?_append_left (by simp <;> omega)]
  simp [hi]

theorem exits_fadd (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) :
    (exits sh E)[7 + sh.e + f]? = some (.add 6 6 8) := by
  rw [exits_eq sh E γ f hout, gr (j := 1 + sh.e + f) (by simp <;> omega),
    gr (j := 1 + f) (by simp <;> omega), gr (j := f) (by simp <;> omega), gr (j := 0) (by simp)]; rfl

theorem exits_fc5 (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) :
    (exits sh E)[7 + sh.e + f + 1]? = some (.const 5 0) := by
  rw [exits_eq sh E γ f hout, gr (j := 1 + sh.e + f + 1) (by simp <;> omega),
    gr (j := 1 + f + 1) (by simp <;> omega), gr (j := f + 1) (by simp <;> omega),
    gr (j := 1) (by simp)]; rfl

theorem exits_floop (sh : Shape) (E γ f : ℕ) (hout : sh.out = some (γ, f)) (k : ℕ) :
    (exits sh E)[9 + sh.e + f + k]? = (outLoop (E + 9 + sh.e + f))[k]? := by
  rw [exits_eq sh E γ f hout, gr (j := 3 + sh.e + f + k) (by simp <;> omega),
    gr (j := 3 + f + k) (by simp <;> omega), gr (j := 2 + f + k) (by simp <;> omega),
    gr (j := 2 + k) (by simp <;> omega), gr (j := k) (by simp <;> omega)]


theorem setup_reach (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n))
    (hsz : n + 2 + sh.L n + sh.M n + n * n < 2 ^ (W - 1))
    (cells : ℕ → ℤ) (hpres : sh.fix = true → ∀ i < n * n, cells i = 0 ∨ cells i = 1)
    (inp : List Int) (hlen : inp.length = sh.L n)
    (hinp : ∀ i < sh.L n, inp.getD i 0 = fixCells sh n cells i) :
    ∃ ts ≤ 7 * sh.L n + sh.e + 7 + (if sh.fix then 9 * (n * n) + 4 else 0), ∃ c : Config R,
      Reach W n (prog sh P) (tapeOf W cells) (initConfig R) ts c ∧ c.pc = S sh ∧ c.regs 0 = 0 ∧
      Inv W (EndStatement.loadWords W ((n : Int) :: inp)) c.mem ∧ c.out = [] := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hlenS := setup_len sh
  have pf : ∀ k, k < 12 + sh.e → (prog sh P)[k]? = (setup sh)[k]? := fun k hk =>
    prog_setup sh P (by rw [hlenS]; omega)
  have g0 : (prog sh P)[0]? = some (.size 7) := by rw [pf 0 (by omega), setup_eq]; rfl
  have g1 : (prog sh P)[1]? = some (.const 8 1) := by rw [pf 1 (by omega), setup_eq]; rfl
  have g2 : (prog sh P)[2]? = some (.const 6 sh.α) := by rw [pf 2 (by omega), setup_eq]; rfl
  have hw1 : wrap W 1 = 1 := wrap_one_eq (by omega)
  obtain ⟨c1, hr1, hp1, h17, h18, h16, h10, hm1, ho1⟩ : ∃ c1 : Config R,
      Reach W n (prog sh P) (tapeOf W cells) (initConfig R) 3 c1 ∧ c1.pc = 3 ∧ c1.regs 7 = n ∧
      c1.regs 8 = 1 ∧ c1.regs 6 = sh.α % 2 ^ W ∧ c1.regs 0 = 0 ∧ c1.mem = (fun _ => 0) ∧
      c1.out = [] :=
    ⟨_, s_size g0 (s_const g1 (s_const g2 (Reach.refl _))), rfl, by simp, by simp [hw1],
      by simp [wrap_natCast], by simp [initConfig], rfl, rfl⟩
  obtain ⟨c2, hr2, hp2, h26, h2t, hm2, ho2⟩ := mul_rep (W := W) (n := n) (Q := prog sh P)
    (inp := tapeOf W cells) (r := 6) (s := 7) (by decide) n sh.e 3 sh.α c1 hp1 h17 h16
    (fun i hi => by rw [pf (3 + i) (by omega), setup_fm sh hi])
  have hLW : sh.L n < 2 ^ W := by omega
  have h26' : c2.regs 6 = sh.L n := by rw [h26]; exact Nat.mod_eq_of_lt hLW
  have g3 : (prog sh P)[c2.pc]? = some (.store 0 7) := by rw [hp2, pf _ (by omega), setup_fst]
  have g4 : (prog sh P)[c2.pc + 1]? = some (.const 5 0) := by
    rw [hp2, pf _ (by omega), setup_fc5]
  obtain ⟨c3, hr3, hp3, h35, h36, h37, h38, h30, hm3, ho3⟩ : ∃ c3 : Config R,
      Reach W n (prog sh P) (tapeOf W cells) c2 2 c3 ∧ c3.pc = 5 + sh.e ∧ c3.regs 5 = 0 ∧
      c3.regs 6 = sh.L n ∧ c3.regs 7 = n ∧ c3.regs 8 = 1 ∧ c3.regs 0 = 0 ∧
      (∀ u, c3.mem u = if 1 ≤ u ∧ u ≤ c3.regs 5 then tapeOf W cells (u - 1)
        else (fun u => if u = 0 then n else 0) u) ∧ c3.out = [] := by
    refine ⟨_, s_store g3 (s_const g4 (Reach.refl _)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show c2.pc + 1 + 1 = _; omega
    · simp [wrap_zero]
    · simp [h26']
    · simp [h2t 7 (by decide), h17]
    · simp [h2t 8 (by decide), h18]
    · simp [h2t 0 (by decide), h10]
    · intro u
      by_cases hu : u = 0
      · subst hu; simp [hm2, hm1, h2t 0 (by decide), h2t 7 (by decide), h10, h17]
      · simp [hm2, hm1, h2t 0 (by decide), h2t 7 (by decide), h10, h17, hu, wrap_zero]
    · simp [ho2, ho1]
  have hC : ∀ k < 7, (prog sh P)[(5 + sh.e) + k]? = (copyLoop (5 + sh.e))[k]? := fun k hk => by
    rw [pf _ (by omega), setup_fcopy sh hk]
  obtain ⟨c4, hr4, hp4, h40, h46, h47, h48, hm4, ho4⟩ := copy_loop (W := W) (n := n)
    (inp := tapeOf W cells) hC (fun u => if u = 0 then n else 0) (sh.L n) hLW (sh.L n) c3 hp3
    (by omega) h36 h38 hm3
  have hr34 := reach_trans (reach_trans hr1 hr2) (reach_trans hr3 hr4)
  by_cases hf : sh.fix = true
  · have hLN := hfix hf
    have hpf : ∀ k, k < 24 + sh.e → (prog sh P)[k]? = (setup sh)[k]? := fun k hk =>
      prog_setup sh P (by rw [hlenS, if_pos hf]; omega)
    have g5 : (prog sh P)[c4.pc]? = some (.mul 6 7 7) := by
      rw [hp4, hpf _ (by omega), show 5 + sh.e + 7 = 12 + sh.e + 0 by omega, setup_ffix sh hf]; rfl
    have g6 : (prog sh P)[c4.pc + 1]? = some (.const 5 0) := by
      rw [hp4, hpf _ (by omega), show 5 + sh.e + 7 + 1 = 12 + sh.e + 1 by omega, setup_ffix sh hf]; rfl
    have hnn : n * n < 2 ^ W := by omega
    obtain ⟨c5, hr5, hp5, h55, h56, h58, h50, hm5, ho5⟩ : ∃ c5 : Config R,
        Reach W n (prog sh P) (tapeOf W cells) c4 2 c5 ∧ c5.pc = 5 + sh.e + 9 ∧ c5.regs 5 = 0 ∧
        c5.regs 6 = n * n ∧ c5.regs 8 = 1 ∧ c5.regs 0 = 0 ∧ c5.mem = c4.mem ∧ c5.out = c4.out := by
      refine ⟨_, s_mul g5 (s_const g6 (Reach.refl _)), ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · show c4.pc + 1 + 1 = _; omega
      · simp [wrap_zero]
      · simp [h47, h37, wrap_mul_nat, Nat.mod_eq_of_lt hnn]
      · simp [h48]
      · simp [h40, h30]
    have hF : ∀ k < 10, (prog sh P)[(5 + sh.e + 9) + k]? = (fixLoop (5 + sh.e + 9))[k]? :=
      fun k hk => by
        rw [hpf _ (by omega), show 5 + sh.e + 9 + k = 12 + sh.e + (2 + k) by omega, setup_ffix sh hf,
          gr (j := k) (by simp)]
    obtain ⟨c6, hr6, hp6, h60, hm6, ho6⟩ := fix_loop (W := W) (n := n) (inp := tapeOf W cells) hF
      (fun u => if 1 ≤ u ∧ u ≤ sh.L n then tapeOf W cells (u - 1)
        else (fun u => if u = 0 then n else 0) u)
      (n * n) (by omega) (n * n) c5 hp5 (by omega) h56 h58 h50 (by
        intro u
        rw [hm5]
        simp only [h55]
        rw [if_neg (fun h => absurd h.2.1 (by omega))]
        exact hm4 u)
    refine ⟨3 + sh.e + (2 + (7 * sh.L n + 2)) + (2 + (9 * (n * n) + 2)), by rw [if_pos hf]; omega,
      c6, reach_trans hr34 (reach_trans hr5 hr6), ?_, h60, ?_, by rw [ho6, ho5, ho4, ho3]⟩
    · rw [hp6]; unfold S; rw [hlenS, if_pos hf]; omega
    · apply inv_of W n (sh.L n) hW (by omega) inp hlen _ hinp
      intro u
      rw [hm6 u]
      exact fix_mem sh W n (sh.L n) hW hLN cells hf (hpres hf) _ (fun u => rfl) u
  · have hf' : sh.fix = false := by simpa using hf
    refine ⟨3 + sh.e + (2 + (7 * sh.L n + 2)), by rw [if_neg hf]; omega, c4, hr34, ?_,
      by rw [h40, h30], ?_, by rw [ho4, ho3]⟩
    · rw [hp4]; unfold S; rw [hlenS, if_neg hf]; omega
    · apply inv_of W n (sh.L n) hW (by omega) inp hlen _ hinp
      intro u
      rw [hm4 u]
      exact nofix_mem sh W n (sh.L n) cells hf' u


theorem exits_dec (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (tp : ℕ → ℕ)
    (hout : sh.out = none) (d1 : Config R) (v : Bool)
    (hp : d1.pc = S sh + 10 * P.length + (if v then 3 else 0)) (ho : d1.out = [])
    (m' : ℤ → BitVec W) :
    ∃ t2 ≤ 2, ∃ d, Runs W n (prog sh P) tp d1 t2 d ∧ d.out = expectedOut sh W n v m' := by
  have ex : ∀ k, (prog sh P)[S sh + 10 * P.length + k]? =
      ([Instr.const 2 0, .emit 2, .halt, .const 2 1, .emit 2, .halt] : List (Instr R))[k]? :=
    fun k => by rw [prog_exits]; simp [exits, hout]
  have hw1 : wrap W 1 = 1 := wrap_one_eq (by omega)
  cases v
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hp
    have x0 : (prog sh P)[d1.pc]? = some (.const 2 0) := by rw [hp]; simpa using ex 0
    have x1 : (prog sh P)[d1.pc + 1]? = some (.emit 2) := by rw [hp]; simpa using ex 1
    have x2 : (prog sh P)[d1.pc + 1 + 1]? = some .halt := by
      rw [hp]; show (prog sh P)[S sh + 10 * P.length + 2]? = _; simpa using ex 2
    refine ⟨_, ?_, _, reach_runs (s_const x0 (s_emit x1 (Reach.refl _))) (r_halt x2), ?_⟩
    · norm_num
    · simp [ho, expectedOut, hout, wrap_zero]
  · simp only [if_true] at hp
    have x0 : (prog sh P)[d1.pc]? = some (.const 2 1) := by rw [hp]; simpa using ex 3
    have x1 : (prog sh P)[d1.pc + 1]? = some (.emit 2) := by
      rw [hp]; show (prog sh P)[S sh + 10 * P.length + 4]? = _; simpa using ex 4
    have x2 : (prog sh P)[d1.pc + 1 + 1]? = some .halt := by
      rw [hp]; show (prog sh P)[S sh + 10 * P.length + 5]? = _; simpa using ex 5
    refine ⟨_, ?_, _, reach_runs (s_const x0 (s_emit x1 (Reach.refl _))) (r_halt x2), ?_⟩
    · norm_num
    · simp [ho, expectedOut, hout, hw1]

theorem exits_out (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (tp : ℕ → ℕ)
    (γ f : ℕ) (hout : sh.out = some (γ, f)) (hsz : n + 2 + sh.L n + sh.M n < 2 ^ (W - 1))
    (d1 : Config R) (v : Bool) (hp : d1.pc = S sh + 10 * P.length + (if v then 3 else 0))
    (ho : d1.out = []) (m' : ℤ → BitVec W) (hI : Inv W m' d1.mem) :
    ∃ t2 ≤ 8 + sh.e + f + 7 * sh.M n, ∃ d, Runs W n (prog sh P) tp d1 t2 d ∧
      d.out = expectedOut sh W n v m' := by
  have hP : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hw1 : wrap W 1 = 1 := wrap_one_eq (by omega)
  have hM : sh.M n = γ * n ^ f := by simp [Shape.M, hout]
  obtain ⟨E, hE⟩ : ∃ E, E = S sh + 10 * P.length := ⟨_, rfl⟩
  rw [← hE] at hp
  have ex : ∀ k, (prog sh P)[E + k]? = (exits sh E)[k]? := fun k => by rw [hE]; exact prog_exits sh P k
  cases v
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hp
    have x0 : (prog sh P)[d1.pc]? = some .halt := by
      rw [hp, show E = E + 0 from rfl, ex 0, exits_eq sh E γ f hout]; rfl
    exact ⟨0, by omega, d1, r_halt x0, by simp [ho, expectedOut, hout]⟩
  · simp only [if_true] at hp
    have x3 : (prog sh P)[d1.pc]? = some (.size 7) := by
      rw [hp, ex 3, exits_eq sh E γ f hout]; rfl
    have x4 : (prog sh P)[d1.pc + 1]? = some (.const 8 1) := by
      rw [hp, show E + 3 + 1 = E + 4 by omega, ex 4, exits_eq sh E γ f hout]; rfl
    have x5 : (prog sh P)[d1.pc + 1 + 1]? = some (.const 6 sh.α) := by
      rw [hp, show E + 3 + 1 + 1 = E + 5 by omega, ex 5, exits_eq sh E γ f hout]; rfl
    obtain ⟨c1, hr1, hp1, h17, h18, h16, hm1, ho1⟩ : ∃ c1 : Config R,
        Reach W n (prog sh P) tp d1 3 c1 ∧ c1.pc = E + 6 ∧ c1.regs 7 = n ∧ c1.regs 8 = 1 ∧
        c1.regs 6 = sh.α % 2 ^ W ∧ c1.mem = d1.mem ∧ c1.out = d1.out :=
      ⟨_, s_size x3 (s_const x4 (s_const x5 (Reach.refl _))), by show d1.pc + 1 + 1 + 1 = _; omega,
        by simp, by simp [hw1], by simp [wrap_natCast], rfl, rfl⟩
    obtain ⟨c2, hr2, hp2, h26, h2t, hm2, ho2⟩ := mul_rep (W := W) (n := n) (Q := prog sh P)
      (inp := tp) (r := 6) (s := 7) (by decide) n sh.e (E + 6) sh.α c1 hp1 h17 h16
      (fun i hi => by rw [show E + 6 + i = E + (6 + i) by omega, ex, exits_fm6 sh E γ f hout hi])
    have hLW : sh.L n < 2 ^ W := by omega
    have h26' : c2.regs 6 = sh.L n := by rw [h26]; exact Nat.mod_eq_of_lt hLW
    have x6 : (prog sh P)[c2.pc]? = some (.const 9 γ) := by
      rw [hp2, show E + 6 + sh.e = E + (6 + sh.e) by omega, ex, exits_fc9 sh E γ f hout]
    obtain ⟨c3, hr3, hp3, h39, h3t, hm3, ho3⟩ : ∃ c3 : Config R,
        Reach W n (prog sh P) tp c2 1 c3 ∧ c3.pc = E + 7 + sh.e ∧ c3.regs 9 = γ % 2 ^ W ∧
        (∀ t, t ≠ 9 → c3.regs t = c2.regs t) ∧ c3.mem = c2.mem ∧ c3.out = c2.out :=
      ⟨_, s_const x6 (Reach.refl _), by show c2.pc + 1 = _; omega, by simp [wrap_natCast],
        fun t ht => by simp [Function.update_of_ne ht], rfl, rfl⟩
    obtain ⟨c4, hr4, hp4, h49, h4t, hm4, ho4⟩ := mul_rep (W := W) (n := n) (Q := prog sh P)
      (inp := tp) (r := 9) (s := 7) (by decide) n f (E + 7 + sh.e) γ c3 hp3
      (by rw [h3t 7 (by decide), h2t 7 (by decide), h17]) h39
      (fun i hi => by
        rw [show E + 7 + sh.e + i = E + (7 + sh.e + i) by omega, ex, exits_fm9 sh E γ f hout hi])
    have hMW : sh.M n < 2 ^ W := by omega
    have h49' : c4.regs 9 = sh.M n := by rw [h49, ← hM]; exact Nat.mod_eq_of_lt hMW
    have x7 : (prog sh P)[c4.pc]? = some (.add 6 6 8) := by
      rw [hp4, show E + 7 + sh.e + f = E + (7 + sh.e + f) by omega, ex, exits_fadd sh E γ f hout]
    have x8 : (prog sh P)[c4.pc + 1]? = some (.const 5 0) := by
      rw [hp4, show E + 7 + sh.e + f + 1 = E + (7 + sh.e + f + 1) by omega, ex,
        exits_fc5 sh E γ f hout]
    have hL6 : c4.regs 6 = sh.L n := by
      rw [h4t 6 (by decide), h3t 6 (by decide), h26']
    have hL8 : c4.regs 8 = 1 := by
      rw [h4t 8 (by decide), h3t 8 (by decide), h2t 8 (by decide), h18]
    have hL1 : sh.L n + 1 < 2 ^ W := by omega
    obtain ⟨c5, hr5, hp5, h55, h56, h58, h59, hm5, ho5⟩ : ∃ c5 : Config R,
        Reach W n (prog sh P) tp c4 2 c5 ∧ c5.pc = E + 9 + sh.e + f ∧ c5.regs 5 = 0 ∧
        c5.regs 6 = sh.L n + 1 ∧ c5.regs 8 = 1 ∧ c5.regs 9 = sh.M n ∧ c5.mem = c4.mem ∧
        c5.out = c4.out := by
      refine ⟨_, s_add x7 (s_const x8 (Reach.refl _)), ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · show c4.pc + 1 + 1 = _; omega
      · simp [wrap_zero]
      · simp [hL6, hL8, wrap_succ_lt hL1]
      · simp [hL8]
      · simp [h49']
    have hO : ∀ k < 8, (prog sh P)[(E + 9 + sh.e + f) + k]? = (outLoop (E + 9 + sh.e + f))[k]? :=
      fun k _ => by
        rw [show E + 9 + sh.e + f + k = E + (9 + sh.e + f + k) by omega, ex, exits_floop sh E γ f hout]
    obtain ⟨d, hr6, hp6, ho6⟩ := out_loop (W := W) (n := n) (inp := tp) hO (sh.L n + 1) (sh.M n) c5
      hp5 (by omega) h56 h58 (by omega)
    have xh : (prog sh P)[d.pc]? = some .halt := by rw [hp6, hO 7 (by norm_num)]; rfl
    refine ⟨3 + sh.e + 1 + f + 2 + (7 * sh.M n + 2) + 0, by omega, d,
      reach_runs (reach_trans (reach_trans (reach_trans (reach_trans (reach_trans hr1 hr2) hr3) hr4)
        hr5) hr6) (r_halt xh), ?_⟩
    rw [ho6, ho5, ho4, ho3, ho2, ho1, ho, hm5, hm4, hm3, hm2, hm1, h55]
    simp only [expectedOut, hout, if_true, List.nil_append]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn]
    rw [hI (sh.L n + 1 + (0 + 1 * i)) (by omega), toInt_ofNat_small (by omega) (by omega)]
    congr 3
    omega

theorem solve (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (hN : NamesOK W P)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n))
    (hsz : n + 2 + sh.L n + sh.M n + n * n < 2 ^ (W - 1))
    (cells : ℕ → ℤ) (hpres : sh.fix = true → ∀ i < n * n, cells i = 0 ∨ cells i = 1) (inp : List Int) (hlen : inp.length = sh.L n)
    (hinp : ∀ i < sh.L n, inp.getD i 0 = fixCells sh n cells i)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 10 * t + overhead sh n, ∃ d : Config R,
      Runs W n (prog sh P) (tapeOf W cells) (initConfig R) t' d ∧ d.out = expectedOut sh W n v m' := by
  obtain ⟨ts, hts, c0, hr0, hp0, h00, hI0, ho0⟩ :=
    setup_reach sh P W n hW hfix hsz cells hpres inp hlen hinp
  obtain ⟨t1, ht1, d1, hr1, hp1, -, hI1, ho1⟩ := core sh P W n hW hN (tapeOf W cells) t 0 _ v m' hex
    c0 (by rw [hp0, tgt_zero]) h00 hI0
  obtain ⟨X, hX⟩ : ∃ X, X = (if sh.fix = true then n * n else 0) := ⟨_, rfl⟩
  have hts' : ts ≤ 7 * sh.L n + sh.e + 7 + 9 * X + 4 := by
    rw [hX]; split_ifs at hts ⊢ <;> omega
  rcases hout : sh.out with _ | ⟨γ, f⟩
  · have hov : overhead sh n = 20 * (sh.L n + sh.M n + X) + 40 * (sh.e + 0) + 100 := by
      unfold overhead; rw [hout, hX]; rfl
    obtain ⟨t2, ht2, d, hr2, hd⟩ := exits_dec sh P W n hW (tapeOf W cells) hout d1 v hp1
      (by rw [ho1, ho0]) m'
    exact ⟨ts + t1 + t2, by rw [hov]; omega, d, reach_runs (reach_trans hr0 hr1) hr2, hd⟩
  · have hov : overhead sh n = 20 * (sh.L n + sh.M n + X) + 40 * (sh.e + f) + 100 := by
      unfold overhead; rw [hout, hX]; rfl
    obtain ⟨t2, ht2, d, hr2, hd⟩ := exits_out sh P W n hW (tapeOf W cells) γ f hout (by omega) d1 v
      hp1 (by rw [ho1, ho0]) m' hI1
    exact ⟨ts + t1 + t2, by rw [hov]; omega, d, reach_runs (reach_trans hr0 hr1) hr2, hd⟩

end A4C

#print axioms A4C.solve
