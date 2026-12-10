import Closure.ETHCMachine
import MainResults
import Readings.ETHC

/-!
# Reader C's ETH encoding to the frozen 3-SAT encoding (run 2026-12-10T1628Z, project eth)

`tmT_outputs`: the translator machine `tmT` (compiled from `ETHCMachine.spec`) maps
`ReaderETHC.encInst I` to `MainResults.encClauses 3 (toFrozen I)` within `30 (n+1)² (m+1)` steps,
for every instance whose clauses have at most 3 literals. Also: the frozen word's length,
`m ≤ (2n+1)³` for reader C's 3-CNFs, and `Satisfiable (toFrozen I) ↔ 0 < countSat I`.
-/

open StackMachine StackMachines ETHCMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHCTrans

/-- A reader-C literal as a frozen literal. -/
def pr {n : ℕ} (l : ReaderETHC.Lit n) : MainResults.Lit n := (l.var, l.pos)

theorem pr_inj {n : ℕ} : Function.Injective (pr (n := n)) := by
  intro a b h
  cases a; cases b
  simp only [pr, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Reader C's instance as a frozen CNF. -/
def toFrozen (I : ReaderETHC.Inst) : MainResults.CNF I.n := I.clauses.map (List.map pr)

/-! ## Bit facts -/

theorem bitsFixed_succ (s v : ℕ) :
    ReaderETHC.bitsFixed (s + 1) v = v.testBit 0 :: ReaderETHC.bitsFixed s (v / 2) := by
  simp only [ReaderETHC.bitsFixed, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.testBit_add_one]

theorem incStream_bits : ∀ (s : ℕ) (cy : Bool) (v : ℕ),
    incStream cy (ReaderETHC.bitsFixed s v) = ReaderETHC.bitsFixed s (v + cy.toNat)
  | 0, cy, v => by simp [ReaderETHC.bitsFixed, incStream]
  | s + 1, cy, v => by
    rw [bitsFixed_succ, bitsFixed_succ, incStream, incStream_bits s]
    have k1 : (v + cy.toNat) / 2 = v / 2 + (cy && v.testBit 0).toNat := by
      cases cy <;> rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega
    have k2 : (v + cy.toNat).testBit 0 = xor cy (v.testBit 0) := by
      cases cy <;> rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega
    rw [k1, k2]

theorem w_eq (n : ℕ) : Nat.log2 (2 * n) = Nat.size n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h0 : n ≠ 0 := by omega
    rw [Nat.log2_two_mul h0]
    apply le_antisymm
    · exact Nat.succ_le_of_lt (Nat.lt_size.2 (Nat.log2_self_le h0))
    · exact Nat.size_le.2 Nat.lt_log2_self

/-- One position of a frozen clause. -/
def posBits (n : ℕ) (o : Option (MainResults.Lit n)) : List Bool :=
  (List.range (Nat.log2 (2 * n) + 1)).map (MainResults.slot o).testBit

/-- One frozen clause (the body of `encClauses 3`). -/
def fz (n : ℕ) (C : List (MainResults.Lit n)) : List Bool :=
  (List.range 3).flatMap fun j => posBits n C[j]?

theorem encClauses_eq {n : ℕ} (φ : MainResults.CNF n) :
    MainResults.encClauses 3 φ = List.replicate n true ++ false :: φ.flatMap (fz n) := rfl

theorem posBits_some {n : ℕ} (i : Fin n) (b : Bool) :
    posBits n (some (i, b)) = (!b) :: ReaderETHC.bitsFixed (Nat.size n) (i.val + b.toNat) := by
  have hd : (2 * i.val + 1 + b.toNat) / 2 = i.val + b.toNat := by cases b <;> simp <;> omega
  have hm : (2 * i.val + 1 + b.toNat).testBit 0 = !b := by
    cases b <;> simp <;> omega
  rw [posBits, w_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [MainResults.slot]
  rw [hm]
  congr 1
  simp only [ReaderETHC.bitsFixed]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.testBit_add_one, hd]

theorem posBits_none (n : ℕ) : posBits n none = List.replicate (Nat.size n + 1) false := by
  simp only [posBits, w_eq, MainResults.slot]
  rw [show (Nat.testBit 0) = fun _ => false from funext Nat.zero_testBit]
  simp

theorem posBits_length {n : ℕ} (o : Option (MainResults.Lit n)) :
    (posBits n o).length = Nat.size n + 1 := by
  simp [posBits, w_eq]

theorem range3 : List.range 3 = [0, 1, 2] := rfl

theorem fz_length {n : ℕ} (C : List (MainResults.Lit n)) : (fz n C).length = 3 * (Nat.size n + 1) := by
  simp only [fz, range3, List.flatMap_cons, List.flatMap_nil, List.length_append, posBits_length,
    List.length_nil]
  ring

theorem flatMap_fz_length {n : ℕ} : ∀ L : List (List (MainResults.Lit n)),
    (L.flatMap (fz n)).length = L.length * (3 * (Nat.size n + 1))
  | [] => by simp
  | C :: L => by
    rw [List.flatMap_cons, List.length_append, fz_length, flatMap_fz_length L, List.length_cons]
    ring

/-! ## Machine runs at the level of the encodings -/

section Runs

variable {n : ℕ}

theorem lit_run' (c : Fin 4) (l : ReaderETHC.Lit n) (T : List Bool) (hT : T.length = Nat.size n)
    (rest acc : List Bool) :
    Runs spec (.run (.Cl c) ![ReaderETHC.encLit l ++ rest, acc, T, [], []])
      (.run (.Cl (c + 1)) ![rest, (posBits n (some (pr l))).reverse ++ acc, T, [], []])
      (3 * T.length + 4) := by
  have h := lit_run c l.pos (ReaderETHC.bitsFixed (Nat.size n) l.var) T rest acc
    (by simp [ReaderETHC.bitsFixed, hT])
  rw [incStream_bits] at h
  have e : ReaderETHC.encLit l ++ rest =
      true :: l.pos :: (ReaderETHC.bitsFixed (Nat.size n) l.var ++ rest) := by
    simp [ReaderETHC.encLit]
  rw [e, pr, posBits_some]
  exact h

theorem pad_run' (c : Fin 4) (hc : c ≠ 3) (T : List Bool) (hT : T.length = Nat.size n)
    (In acc : List Bool) :
    Runs spec (.run (.Pad c) ![In, acc, T, [], []])
      (.run (.Pad (c + 1)) ![In, posBits n none ++ acc, T, [], []]) (2 * T.length + 3) := by
  rw [posBits_none, ← hT]
  exact pad_run c hc T In acc

theorem cl_false (c : Fin 4) (In acc T : List Bool) :
    Runs spec (.run (.Cl c) ![false :: In, acc, T, [], []]) (.run (.Pad c) ![In, acc, T, [], []]) 1 := by
  sm_step

theorem clause_run (C : List (ReaderETHC.Lit n)) (hC : C.length ≤ 3) (T : List Bool)
    (hT : T.length = Nat.size n) (rest acc : List Bool) : ∃ t ≤ 15 * T.length + 23,
    Runs spec (.run (.Cl 0) ![ReaderETHC.encClause C ++ rest, acc, T, [], []])
      (.run (.Cl 0) ![rest, (fz n (C.map pr)).reverse ++ acc, T, [], []]) t := by
  have hZ : (posBits n none).reverse = posBits n none := by rw [posBits_none, List.reverse_replicate]
  match C, hC with
  | [], _ =>
    have e : ReaderETHC.encClause ([] : List (ReaderETHC.Lit n)) ++ rest = false :: rest := by
      simp [ReaderETHC.encClause]
    have h0 := cl_false 0 rest acc T
    have h1 := pad_run' 0 (by decide) T hT rest acc
    have h2 := pad_run' 1 (by decide) T hT rest (posBits n none ++ acc)
    have h3 := pad_run' 2 (by decide) T hT rest (posBits n none ++ (posBits n none ++ acc))
    have h4 := pad3_run T rest (posBits n none ++ (posBits n none ++ (posBits n none ++ acc)))
    have ef : (fz n (([] : List (ReaderETHC.Lit n)).map pr)).reverse ++ acc =
        posBits n none ++ (posBits n none ++ (posBits n none ++ acc)) := by
      simp only [fz, range3, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.reverse_append,
        hZ, List.getElem?_nil, List.append_nil, List.append_assoc, List.reverse_nil]
    rw [e, ef]
    exact ⟨_, by omega, (((h0.trans h1).trans h2).trans h3).trans h4⟩
  | [a], _ =>
    have e : ReaderETHC.encClause [a] ++ rest = ReaderETHC.encLit a ++ false :: rest := by
      simp [ReaderETHC.encClause]
    have h0 := lit_run' 0 a T hT (false :: rest) acc
    have h1 := cl_false 1 rest ((posBits n (some (pr a))).reverse ++ acc) T
    have h2 := pad_run' 1 (by decide) T hT rest ((posBits n (some (pr a))).reverse ++ acc)
    have h3 := pad_run' 2 (by decide) T hT rest
      (posBits n none ++ ((posBits n (some (pr a))).reverse ++ acc))
    have h4 := pad3_run T rest
      (posBits n none ++ (posBits n none ++ ((posBits n (some (pr a))).reverse ++ acc)))
    have ef : (fz n ([a].map pr)).reverse ++ acc =
        posBits n none ++ (posBits n none ++ ((posBits n (some (pr a))).reverse ++ acc)) := by
      simp only [fz, range3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.reverse_append, hZ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, List.append_nil, List.append_assoc]
    rw [e, ef]
    exact ⟨_, by omega, (((h0.trans h1).trans h2).trans h3).trans h4⟩
  | [a, b], _ =>
    have e : ReaderETHC.encClause [a, b] ++ rest =
        ReaderETHC.encLit a ++ (ReaderETHC.encLit b ++ false :: rest) := by
      simp [ReaderETHC.encClause]
    have h0 := lit_run' 0 a T hT (ReaderETHC.encLit b ++ false :: rest) acc
    have h1 := lit_run' 1 b T hT (false :: rest) ((posBits n (some (pr a))).reverse ++ acc)
    have h2 := cl_false 2 rest
      ((posBits n (some (pr b))).reverse ++ ((posBits n (some (pr a))).reverse ++ acc)) T
    have h3 := pad_run' 2 (by decide) T hT rest
      ((posBits n (some (pr b))).reverse ++ ((posBits n (some (pr a))).reverse ++ acc))
    have h4 := pad3_run T rest
      (posBits n none ++ ((posBits n (some (pr b))).reverse ++ ((posBits n (some (pr a))).reverse ++ acc)))
    have ef : (fz n ([a, b].map pr)).reverse ++ acc =
        posBits n none ++ ((posBits n (some (pr b))).reverse ++
          ((posBits n (some (pr a))).reverse ++ acc)) := by
      simp only [fz, range3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.reverse_append, hZ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, List.append_nil, List.append_assoc]
    rw [e, ef]
    exact ⟨_, by omega, (((h0.trans h1).trans h2).trans h3).trans h4⟩
  | [a, b, d], _ =>
    have e : ReaderETHC.encClause [a, b, d] ++ rest =
        ReaderETHC.encLit a ++ (ReaderETHC.encLit b ++ (ReaderETHC.encLit d ++ false :: rest)) := by
      simp [ReaderETHC.encClause]
    have h0 := lit_run' 0 a T hT (ReaderETHC.encLit b ++ (ReaderETHC.encLit d ++ false :: rest)) acc
    have h1 := lit_run' 1 b T hT (ReaderETHC.encLit d ++ false :: rest)
      ((posBits n (some (pr a))).reverse ++ acc)
    have h2 := lit_run' 2 d T hT (false :: rest)
      ((posBits n (some (pr b))).reverse ++ ((posBits n (some (pr a))).reverse ++ acc))
    have h3 := cl_false 3 rest ((posBits n (some (pr d))).reverse ++
      ((posBits n (some (pr b))).reverse ++ ((posBits n (some (pr a))).reverse ++ acc))) T
    have h4 := pad3_run T rest ((posBits n (some (pr d))).reverse ++
      ((posBits n (some (pr b))).reverse ++ ((posBits n (some (pr a))).reverse ++ acc)))
    have ef : (fz n ([a, b, d].map pr)).reverse ++ acc =
        (posBits n (some (pr d))).reverse ++ ((posBits n (some (pr b))).reverse ++
          ((posBits n (some (pr a))).reverse ++ acc)) := by
      simp only [fz, range3, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.reverse_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, List.append_nil, List.append_assoc]
    rw [e, ef]
    exact ⟨_, by omega, (((h0.trans h1).trans h2).trans h3).trans h4⟩
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

theorem clauses_run (T : List Bool) (hT : T.length = Nat.size n) :
    ∀ (cls : List (List (ReaderETHC.Lit n))), (∀ C ∈ cls, C.length ≤ 3) → ∀ (rest acc : List Bool),
    ∃ t ≤ cls.length * (15 * T.length + 23),
    Runs spec (.run (.Cl 0) ![cls.flatMap ReaderETHC.encClause ++ rest, acc, T, [], []])
      (.run (.Cl 0) ![rest, ((cls.map (List.map pr)).flatMap (fz n)).reverse ++ acc, T, [], []]) t
  | [], _, rest, acc => ⟨0, by simp, by simpa using Runs.refl spec _⟩
  | C :: cls, h, rest, acc => by
    obtain ⟨t₁, ht₁, h1⟩ := clause_run C (h C (by simp)) T hT
      (cls.flatMap ReaderETHC.encClause ++ rest) acc
    obtain ⟨t₂, ht₂, h2⟩ := clauses_run T hT cls (fun C hC => h C (by simp [hC])) rest
      ((fz n (C.map pr)).reverse ++ acc)
    have e1 : (C :: cls).flatMap ReaderETHC.encClause ++ rest =
        ReaderETHC.encClause C ++ (cls.flatMap ReaderETHC.encClause ++ rest) := by simp
    have e2 : (((C :: cls).map (List.map pr)).flatMap (fz n)).reverse ++ acc =
        ((cls.map (List.map pr)).flatMap (fz n)).reverse ++ ((fz n (C.map pr)).reverse ++ acc) := by
      simp
    rw [e1, e2]
    refine ⟨t₁ + t₂, ?_, h1.trans h2⟩
    simp only [List.length_cons]
    nlinarith

end Runs

theorem trans_run (I : ReaderETHC.Inst) (hI : ∀ C ∈ I.clauses, C.length ≤ 3) :
    ∃ t ≤ 30 * (I.n + 1) ^ 2 * (I.clauses.length + 1),
    Runs spec (.run .H ![ReaderETHC.encInst I, [], [], [], []])
      (.done ![[], [], [], [], MainResults.encClauses 3 (toFrozen I)]) t := by
  have e : ReaderETHC.encInst I =
      List.replicate I.n true ++ false :: I.clauses.flatMap ReaderETHC.encClause := by
    simp [ReaderETHC.encInst, ReaderETHC.unary]
  obtain ⟨t₁, ht₁, h1⟩ := hdr_loop I.n 0 (I.clauses.flatMap ReaderETHC.encClause) []
  have hb0 : Nat.bits 0 = [] := by simp
  rw [hb0, Nat.zero_add, List.append_nil] at h1
  have hT : (Nat.bits I.n).length = Nat.size I.n := Nat.size_eq_bits_len I.n
  obtain ⟨t₂, ht₂, h2⟩ := clauses_run (Nat.bits I.n) hT I.clauses hI []
    (false :: List.replicate I.n true)
  rw [List.append_nil] at h2
  have h3 := end_run 0 (Nat.bits I.n)
    (((I.clauses.map (List.map pr)).flatMap (fz I.n)).reverse ++ false :: List.replicate I.n true)
  have ef : (((I.clauses.map (List.map pr)).flatMap (fz I.n)).reverse ++
      false :: List.replicate I.n true).reverse = MainResults.encClauses 3 (toFrozen I) := by
    rw [encClauses_eq, toFrozen]
    simp
  rw [ef] at h3
  rw [e]
  refine ⟨t₁ + t₂ + _, ?_, (h1.trans h2).trans h3⟩
  have hs : Nat.size I.n ≤ I.n := Nat.size_le.2 (Nat.lt_two_pow_self)
  have hR : (((I.clauses.map (List.map pr)).flatMap (fz I.n)).reverse ++
      false :: List.replicate I.n true).length = I.clauses.length * (3 * (Nat.size I.n + 1)) + I.n + 1 := by
    rw [List.length_append, List.length_reverse, flatMap_fz_length, List.length_map, List.length_cons,
      List.length_replicate]
    ring
  rw [hR, hT]
  have h4 : I.clauses.length * (15 * Nat.size I.n + 23) ≤ I.clauses.length * (15 * I.n + 23) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : I.clauses.length * (3 * (Nat.size I.n + 1)) ≤ I.clauses.length * (3 * (I.n + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [hT] at ht₂
  nlinarith

/-! ## The translator as a TM2 machine -/

/-- The translator: `StackMachine.tm` of `ETHCMachine.spec`, input stack 0, output stack 4. -/
noncomputable abbrev tmT : Turing.FinTM2 := StackMachine.tm spec .H 0 4

/-- **Translator correctness and time.** -/
theorem tmT_outputs (I : ReaderETHC.Inst) (hI : ∀ C ∈ I.clauses, C.length ≤ 3) :
    ∃ t ≤ 30 * (I.n + 1) ^ 2 * (I.clauses.length + 1),
      Nonempty (Turing.TM2OutputsInTime tmT (ReaderETHC.encInst I)
        (some (MainResults.encClauses 3 (toFrozen I))) t) := by
  obtain ⟨t, ht, h⟩ := trans_run I hI
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList tmT (MainResults.encClauses 3 (toFrozen I)))
  rw [init_eq, halt_eq, upd5, upd5']
  exact (tm2_iter spec _ _).trans (congrArg (Option.map emb) h)

/-! ## Facts about reader C's instances -/

theorem encClauses_length (I : ReaderETHC.Inst) :
    (MainResults.encClauses 3 (toFrozen I)).length =
      I.n + 1 + I.clauses.length * (3 * (Nat.size I.n + 1)) := by
  rw [encClauses_eq, List.length_append, List.length_cons, flatMap_fz_length, toFrozen,
    List.length_map, List.length_replicate]
  ring

theorem ofFn_reduce {α : Type} (C : List α) (h : C.length ≤ 3) :
    (List.ofFn fun j : Fin 3 => C[j.val]?).reduceOption = C := by
  match C, h with
  | [], _ => rfl
  | [a], _ => rfl
  | [a, b], _ => rfl
  | [a, b, c], _ => rfl
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

theorem clauses_length_le (I : ReaderETHC.Inst) (hI : ReaderETHC.IsKCNF 3 I) :
    I.clauses.length ≤ (2 * I.n + 1) ^ 3 := by
  classical
  let L : List (Finset (MainResults.Lit I.n)) := (toFrozen I).map List.toFinset
  have hnd : L.Nodup := by
    have h := List.Nodup.map (Finset.image_injective (pr_inj (n := I.n))) hI.2
    have e : L = (I.clauses.map List.toFinset).map (Finset.image pr) := by
      simp only [L, toFrozen, List.map_map]
      apply List.map_congr_left
      intro C _
      ext x; simp
    rw [e]; exact h
  have hlen : L.length = I.clauses.length := by simp [L, toFrozen]
  let G : (Fin 3 → Option (MainResults.Lit I.n)) → Finset (MainResults.Lit I.n) :=
    fun f => (List.ofFn f).reduceOption.toFinset
  have hsub : L.toFinset ⊆ Finset.univ.image G := by
    intro s hs
    simp only [L, toFrozen, List.mem_toFinset, List.mem_map] at hs
    obtain ⟨C', ⟨C, hC, rfl⟩, rfl⟩ := hs
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun j => (C.map pr)[j.val]?, ?_⟩
    simp only [G]
    rw [ofFn_reduce _ (by simpa using (hI.1 C hC).2)]
  calc I.clauses.length = L.toFinset.card := by rw [List.toFinset_card_of_nodup hnd, hlen]
    _ ≤ (Finset.univ.image G).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3 → Option (MainResults.Lit I.n))).card := Finset.card_image_le
    _ = (2 * I.n + 1) ^ 3 := by simp [MainResults.Lit]; ring

theorem isKCNF_toFrozen (I : ReaderETHC.Inst) (hI : ReaderETHC.IsKCNF 3 I) :
    MainResults.IsKCNF 3 (toFrozen I) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    simp only [toFrozen, List.mem_map] at hC
    obtain ⟨C, hC', rfl⟩ := hC
    simpa using (hI.1 C hC').2
  · have h1 : I.clauses.Nodup := List.Nodup.of_map _ hI.2
    exact h1.map (List.map_injective_iff.2 pr_inj)

theorem sat_iff (I : ReaderETHC.Inst) :
    MainResults.Satisfiable (toFrozen I) ↔ 0 < ReaderETHC.countSat I := by
  rw [ReaderETHC.countSat, Nat.card_pos_iff]
  have hS : ∀ a : Fin I.n → Bool,
      ReaderETHC.Sat I a ↔ ∀ C ∈ toFrozen I, ∃ l ∈ C, a l.1 = l.2 := by
    intro a
    simp [ReaderETHC.Sat, toFrozen, pr]
    exact forall₂_congr fun C _ => exists_congr fun l => and_congr_right fun _ => eq_comm
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨⟨a, (hS a).2 ha⟩⟩, inferInstance⟩
  · rintro ⟨⟨⟨a, ha⟩⟩, -⟩
    exact ⟨a, (hS a).1 ha⟩

end ETHCTrans
