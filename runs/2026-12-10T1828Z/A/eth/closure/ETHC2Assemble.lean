import Challenge
import Closure.ETHC2Closure
import Closure.ETHCClosure
import Closure.ETHC2Widen
import Closure.ETHC2Gen

/-!
# Reader C's Theorem 2 from the frozen Main Theorem (run 2026-12-10T1828Z, project eth)

The translator of `ETHC2Closure.Translator` is built as three composed stack machines:
`ETHCTrans.tmT` (reader C's word → `encClauses 3 φ`), `ETHC2Widen.widenTM` (→ `encInput 3` of φ with every
literal lifted to n + 4 variables) and `ETHC2Gen.genTM` (→ appends the unit and tautological clauses of `padT`).
The two encoding identities below say that the composite outputs `encInput 3 (padT φ)`.
`closure_C_thm2 : type_of% @ReaderETHC.reading_thm_2` follows from the frozen `MainResults.mainTheorem`.
-/

open Turing ETHCTrans

namespace ETHC2Assemble

/-! ## Widening: the frozen encoding of the lifted formula -/

theorem bitsFixed_wide (S k v : ℕ) (hv : v < 2 ^ S) :
    ReaderETHC.bitsFixed (S + k) v = ReaderETHC.bitsFixed S v ++ List.replicate k false := by
  simp only [ReaderETHC.bitsFixed, List.range_add, List.map_append, List.map_map]
  congr 1
  rw [show List.replicate k false = (List.range k).map (fun _ => false) by simp]
  apply List.map_congr_left
  intro j _
  exact Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by simp only [Function.comp]; omega)))

theorem size_mono (n : ℕ) : Nat.size n ≤ Nat.size (n + 4) := Nat.size_le_size (by omega)

theorem posBits_lift {n : ℕ} (o : Option (MainResults.Lit n)) :
    posBits (n + 4) (o.map ClosureETH.liftLit) =
      posBits n o ++ List.replicate (Nat.size (n + 4) - Nat.size n) false := by
  have hs := size_mono n
  rcases o with _ | ⟨i, b⟩
  · simp only [Option.map_none, posBits_none]
    rw [← List.replicate_add]
    congr 1
    omega
  · simp only [Option.map_some, ClosureETH.liftLit, posBits_some, Fin.val_castAdd, List.cons_append]
    congr 1
    have hv : i.val + b.toNat < 2 ^ Nat.size n := by
      have h1 := Nat.lt_size_self n
      have h2 := i.isLt
      cases b <;> simp <;> omega
    have hw := bitsFixed_wide (Nat.size n) (Nat.size (n + 4) - Nat.size n) _ hv
    rw [show Nat.size n + (Nat.size (n + 4) - Nat.size n) = Nat.size (n + 4) by omega] at hw
    exact hw

/-- The blocks the widening machine sees: one per position of each clause. -/
def blocks {n : ℕ} (φ : MainResults.CNF n) : List (List Bool) :=
  φ.flatMap fun C => (List.range 3).map fun j => posBits n C[j]?

theorem blocks_length {n : ℕ} (φ : MainResults.CNF n) : (blocks φ).length = 3 * φ.length := by
  induction φ with
  | nil => simp [blocks]
  | cons C φ ih =>
    simp only [blocks, List.flatMap_cons, List.length_append, List.length_map, List.length_range] at ih ⊢
    rw [ih]; simp only [List.length_cons]; ring

theorem blocks_width {n : ℕ} (φ : MainResults.CNF n) : ∀ b ∈ blocks φ, b.length = Nat.size n + 1 := by
  intro b hb
  simp only [blocks, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨C, -, j, -, rfl⟩ := hb
  exact posBits_length _

theorem encClauses_blocks {n : ℕ} (φ : MainResults.CNF n) :
    MainResults.encClauses 3 φ = List.replicate n true ++ false :: (blocks φ).flatten := by
  rw [encClauses_eq]
  congr 2
  induction φ with
  | nil => simp [blocks]
  | cons C φ ih =>
    simp only [blocks, List.flatMap_cons, List.flatten_append] at ih ⊢
    rw [← ih]
    simp only [fz, List.flatMap_def]

/-- The lifted formula (the first part of `pad4`). -/
def liftF {n : ℕ} (φ : MainResults.CNF n) : MainResults.CNF (n + 4) := φ.map (List.map ClosureETH.liftLit)

theorem flatMap_lift {n : ℕ} (φ : MainResults.CNF n) :
    (liftF φ).flatMap (fz (n + 4)) =
      (blocks φ).flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false) := by
  induction φ with
  | nil => simp [liftF, blocks]
  | cons C φ ih =>
    simp only [liftF, blocks] at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih, List.flatMap_map]
    congr 1
    simp only [fz, List.getElem?_map, posBits_lift]

theorem encInput_lift {n : ℕ} (φ : MainResults.CNF n) :
    MainResults.encInput 3 (liftF φ) =
      List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false ::
        (blocks φ).flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false)) := by
  rw [MainResults.encInput, encClauses_eq, flatMap_lift]

/-! ## Generation: the frozen encoding of the added clauses -/

theorem fz_unit {n : ℕ} (j : Fin 4) :
    fz (n + 4) [(Fin.natAdd n j, true)] =
      (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + j.val + 1)) ++
        List.replicate (Nat.size (n + 4) + 1) false ++ List.replicate (Nat.size (n + 4) + 1) false := by
  simp only [fz, range3, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp [posBits_some, posBits_none, ETHC2Gen.bf, ReaderETHC.bitsFixed, Nat.add_assoc]

theorem fz_taut {n : ℕ} (i : Fin n) :
    fz (n + 4) [(Fin.castAdd 4 i, true), (Fin.natAdd n 0, true)] =
      (false :: ETHC2Gen.bf (Nat.size (n + 4)) (i.val + 1)) ++
        (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + 1)) ++ List.replicate (Nat.size (n + 4) + 1) false := by
  simp only [fz, range3, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp [posBits_some, posBits_none, ETHC2Gen.bf, ReaderETHC.bitsFixed]

theorem flatMap_finRange {α : Type} (k : ℕ) (f : ℕ → List α) :
    (List.finRange k).flatMap (fun i => f i.val) = (List.range k).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem gen_eq (n : ℕ) :
    (ClosureETH.unitClauses n ++ ClosureETH.tautClauses n).flatMap (fz (n + 4)) = ETHC2Gen.genBits n := by
  rw [List.flatMap_append, ETHC2Gen.genBits]
  congr 1
  · rw [ClosureETH.unitClauses, List.flatMap_map]
    simp only [fz_unit]
    exact flatMap_finRange 4 (fun j => (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + j + 1)) ++
        List.replicate (Nat.size (n + 4) + 1) false ++ List.replicate (Nat.size (n + 4) + 1) false)
  · rw [ClosureETH.tautClauses, List.flatMap_map]
    simp only [fz_taut]
    exact flatMap_finRange n (fun i => (false :: ETHC2Gen.bf (Nat.size (n + 4)) (i + 1)) ++
        (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + 1)) ++ List.replicate (Nat.size (n + 4) + 1) false)

theorem encInput_padT {n : ℕ} (φ : MainResults.CNF n) :
    MainResults.encInput 3 (ClosureETH.padT φ) =
      List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false ::
        ((blocks φ).flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false) ++
          ETHC2Gen.genBits n)) := by
  rw [MainResults.encInput, encClauses_eq, ClosureETH.padT, ClosureETH.pad4, List.append_assoc,
    List.flatMap_append, gen_eq, ← flatMap_lift]
  rfl

/-! ## The composite translator -/

noncomputable abbrev tm12 : FinTM2 := TM2Compose.comp tmT ETHC2Widen.widenTM (fun s => s)

/-- The translator: `tmT ; widenTM ; genTM`. -/
noncomputable abbrev tmTr : FinTM2 := TM2Compose.comp tm12 ETHC2Gen.genTM (fun s => s)

theorem flatMap_len {α : Type} (L : List α) (f : α → List Bool) (w : ℕ) (h : ∀ b ∈ L, (f b).length = w) :
    (L.flatMap f).length = L.length * w := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb)), List.length_cons]
    ring

theorem total_le (n m s s' t₁ t₂ t₃ : ℕ) (hs : s ≤ n) (hs' : s' ≤ n + 4)
    (hm : m ≤ (2 * n + 1) ^ 3)
    (ht₁ : t₁ ≤ 30 * (n + 1) ^ 2 * (m + 1))
    (ht₂ : t₂ ≤ 100 * (n + 1) ^ 2 * (3 * m + 1))
    (ht₃ : t₃ ≤ 1000 * (n + 1) ^ 2 + 4 * (3 * m * (s' + 1)) + 1000) :
    t₁ + 2 * (n + 1 + m * (3 * (s + 1)) + 1) + t₂ +
      2 * (3 + 1 + (n + 4 + 1 + m * (3 * (s' + 1))) + 1) + t₃ ≤ 24000 * (n + 1) ^ 5 := by
  have hms : m * s ≤ m * n := Nat.mul_le_mul_left _ hs
  have hms' : m * s' ≤ m * n + 4 * m := by
    calc m * s' ≤ m * (n + 4) := Nat.mul_le_mul_left _ hs'
      _ = m * n + 4 * m := by ring
  have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  have hmn : m * n ≤ m * n ^ 2 := Nat.mul_le_mul_left _ hn2
  have e1 : 30 * (n + 1) ^ 2 * (m + 1) = 30 * (m * n ^ 2) + 60 * (m * n) + 30 * m + 30 * n ^ 2 + 60 * n + 30 := by
    ring
  have e2 : 100 * (n + 1) ^ 2 * (3 * m + 1) =
      300 * (m * n ^ 2) + 600 * (m * n) + 300 * m + 100 * n ^ 2 + 200 * n + 100 := by ring
  have e3 : 1000 * (n + 1) ^ 2 = 1000 * n ^ 2 + 2000 * n + 1000 := by ring
  have e4 : 4 * (3 * m * (s' + 1)) = 12 * (m * s') + 12 * m := by ring
  have e5 : 2 * (n + 1 + m * (3 * (s + 1)) + 1) = 2 * n + 6 * (m * s) + 6 * m + 4 := by ring
  have e6 : 2 * (3 + 1 + (n + 4 + 1 + m * (3 * (s' + 1))) + 1) = 2 * n + 6 * (m * s') + 6 * m + 20 := by ring
  have e7 : 3000 * (n + 1) ^ 2 * (m + 1) =
      3000 * (m * n ^ 2) + 6000 * (m * n) + 3000 * m + 3000 * n ^ 2 + 6000 * n + 3000 := by ring
  have hB : t₁ + 2 * (n + 1 + m * (3 * (s + 1)) + 1) + t₂ +
      2 * (3 + 1 + (n + 4 + 1 + m * (3 * (s' + 1))) + 1) + t₃ ≤ 3000 * (n + 1) ^ 2 * (m + 1) := by
    rw [e5, e6, e7]; rw [e1] at ht₁; rw [e2] at ht₂; rw [e3, e4] at ht₃
    generalize m * n ^ 2 = A at *
    generalize m * n = Bm at *
    generalize m * s = Cs at *
    generalize m * s' = Cs' at *
    generalize n ^ 2 = D at *
    omega
  have hm8 : m + 1 ≤ 8 * (n + 1) ^ 3 := by
    have hlt : (2 * n + 1) ^ 3 < (2 * n + 2) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have e : (2 * n + 2) ^ 3 = 8 * (n + 1) ^ 3 := by ring
    omega
  calc _ ≤ 3000 * (n + 1) ^ 2 * (m + 1) := hB
    _ ≤ 3000 * (n + 1) ^ 2 * (8 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ hm8
    _ = 24000 * (n + 1) ^ 5 := by ring

theorem tr_outputs (I : ReaderETHC.Inst) (hI : ReaderETHC.IsKCNF 3 I) :
    ∃ t ≤ 24000 * (I.n + 1) ^ 5, Nonempty (TM2OutputsInTime tmTr (ReaderETHC.encInst I)
      (some (MainResults.encInput 3 (ClosureETH.padT (toFrozen I)))) t) := by
  have hI3 : ∀ C ∈ I.clauses, C.length ≤ 3 := fun C hC => (hI.1 C hC).2
  obtain ⟨t₁, ht₁, ⟨h₁⟩⟩ := tmT_outputs I hI3
  have hy1 := encClauses_length I
  have h₁' := ETHC2Closure.outputs_cast h₁ rfl (congrArg some (encClauses_blocks (toFrozen I)))
  rw [encClauses_blocks] at hy1
  obtain ⟨t₂, ht₂, ⟨h₂⟩⟩ := ETHC2Widen.widen_outputs I.n (blocks (toFrozen I)) (blocks_width _)
  have h₂' := ETHC2Closure.outputs_cast (tm := ETHC2Widen.widenTM) h₂ (List.map_id' _).symm rfl
  have hA := TM2Compose.outputsInTime (M₁ := tmT) (M₂ := ETHC2Widen.widenTM) (fun s => s) _ _ _ _ _ h₁' h₂'
  obtain ⟨t₃, ht₃, ⟨h₃⟩⟩ := ETHC2Gen.gen_outputs I.n ((blocks (toFrozen I)).flatMap
    (fun b => b ++ List.replicate (Nat.size (I.n + 4) - Nat.size I.n) false))
  have h₃' := ETHC2Closure.outputs_cast (tm := ETHC2Gen.genTM) h₃ (List.map_id' _).symm rfl
  have hB := TM2Compose.outputsInTime (M₁ := tm12) (M₂ := ETHC2Gen.genTM) (fun s => s) _ _ _ _ _ hA h₃'
  rw [← encInput_padT] at hB
  refine ⟨_, ?_, ⟨hB⟩⟩
  have hy2 := encInput_lift (toFrozen I)
  have hy2l := congrArg List.length hy2
  rw [ETHC2Closure.encInput_length, liftF, List.length_map, ETHC2Closure.toFrozen_length] at hy2l
  erw [← hy2l, hy1]
  have hbl : (blocks (toFrozen I)).length = 3 * I.clauses.length := by
    rw [blocks_length, ETHC2Closure.toFrozen_length]
  have hsz := size_mono I.n
  have hr : ((blocks (toFrozen I)).flatMap
      (fun b => b ++ List.replicate (Nat.size (I.n + 4) - Nat.size I.n) false)).length =
      3 * I.clauses.length * (Nat.size (I.n + 4) + 1) := by
    rw [flatMap_len _ _ (Nat.size (I.n + 4) + 1), hbl]
    intro b hb
    rw [List.length_append, blocks_width _ b hb, List.length_replicate]
    omega
  rw [hr] at ht₃
  rw [hbl] at ht₂
  exact total_le I.n I.clauses.length (Nat.size I.n) (Nat.size (I.n + 4)) t₁ t₂ t₃
    (Nat.size_le.2 Nat.lt_two_pow_self) (Nat.size_le.2 Nat.lt_two_pow_self)
    (clauses_length_le I hI) ht₁ ht₂ ht₃

def outputs_map_out {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {o : List (tm.Γ tm.k₁)}
    {t : ℕ} (h : TM2OutputsInTime tm l (some o) t) (f : tm.Γ tm.k₁ → tm.Γ tm.k₁) (hf : ∀ x, f x = x) :
    TM2OutputsInTime tm l (some (o.map f)) t := by
  have key : ∀ l' : List (tm.Γ tm.k₁), l'.map f = l' := by
    intro l'
    induction l' with
    | nil => rfl
    | cons x l' ih => rw [List.map_cons, hf, ih]
  rw [key]; exact h

/-- The translator of `ETHC2Closure.Translator`, built. -/
noncomputable def translator : ETHC2Closure.Translator where
  tm := tmTr
  eIn := Equiv.refl Bool
  eOut := Equiv.refl Bool
  fin := by intro k; rcases k with (k | k | u) | k | u <;> exact (inferInstance : Finite Bool)
  K := 24000
  d := 5
  outputs I hI := by
    obtain ⟨t, ht, ⟨h⟩⟩ := tr_outputs I hI
    exact ⟨TM2Compose.TM2OutputsInTime.mono
      (outputs_map_out (ETHCClosure.outputs_map_id h _ (fun _ => rfl)) _ (fun _ => rfl)) ht⟩

/-- **Reader C's Theorem 2, from the frozen Main Theorem.** -/
theorem closure_C_thm2 : type_of% @ReaderETHC.reading_thm_2 :=
  ETHC2Closure.C_thm2_of_translator translator MainResults.mainTheorem

end ETHC2Assemble

#print axioms ETHC2Assemble.closure_C_thm2
#print axioms ETHC2Assemble.translator
