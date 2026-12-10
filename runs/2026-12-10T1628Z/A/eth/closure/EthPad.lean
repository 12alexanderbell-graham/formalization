import MainResults

/-!
# Padding of CNF formulas and the output maps (closure of the frozen ETH statements)

`pad4 φ` adds four fresh variables `y₀ … y₃` (positions `n … n+3`) forced true by unit clauses;
`padT φ` adds, in addition, one clause `(xᵢ ∨ y₀)` per old variable, so every variable occurs.
Neither changes the number of satisfying assignments.
-/

namespace ClosureETH

open MainResults

def liftLit {n : ℕ} (l : Lit n) : Lit (n + 4) := (Fin.castAdd 4 l.1, l.2)
def unitClauses (n : ℕ) : CNF (n + 4) := (List.finRange 4).map fun j => [(Fin.natAdd n j, true)]
def pad4 {n : ℕ} (φ : CNF n) : CNF (n + 4) := φ.map (List.map liftLit) ++ unitClauses n
def tautClauses (n : ℕ) : CNF (n + 4) :=
  (List.finRange n).map fun i => [(Fin.castAdd 4 i, true), (Fin.natAdd n 0, true)]
def padT {n : ℕ} (φ : CNF n) : CNF (n + 4) := pad4 φ ++ tautClauses n

section
variable {n k : ℕ}

theorem liftLit_injective : Function.Injective (@liftLit n) := by
  intro a b h
  simp only [liftLit, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castAdd_injective _ _ h.1) h.2

theorem liftLit_ne (l : Lit n) (j : Fin 4) (b : Bool) : liftLit l ≠ (Fin.natAdd n j, b) := by
  intro h
  have := congrArg (fun p : Lit (n + 4) => p.1.val) h
  simp [liftLit] at this
  have := l.1.isLt
  omega

theorem mem_unitClauses {C : List (Lit (n + 4))} :
    C ∈ unitClauses n ↔ ∃ j : Fin 4, C = [(Fin.natAdd n j, true)] := by
  simp [unitClauses, eq_comm]

theorem mem_tautClauses {C : List (Lit (n + 4))} :
    C ∈ tautClauses n ↔ ∃ i : Fin n, C = [(Fin.castAdd 4 i, true), (Fin.natAdd n 0, true)] := by
  simp [tautClauses, eq_comm]

theorem mem_pad4 {φ : CNF n} {C : List (Lit (n + 4))} :
    C ∈ pad4 φ ↔ (∃ D ∈ φ, D.map liftLit = C) ∨ ∃ j : Fin 4, C = [(Fin.natAdd n j, true)] := by
  simp only [pad4, List.mem_append, List.mem_map, mem_unitClauses]

theorem unitClauses_nodup : (unitClauses n).Nodup := by
  refine (List.nodup_finRange 4).map ?_
  intro a b h
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
  exact Fin.natAdd_injective _ _ h

theorem tautClauses_nodup : (tautClauses n).Nodup := by
  refine (List.nodup_finRange n).map ?_
  intro a b h
  have h' := congrArg List.head? h
  simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq, and_true] at h'
  exact Fin.castAdd_injective _ _ h'

theorem pad4_isKCNF {φ : CNF n} (hk : 1 ≤ k) (h : IsKCNF k φ) : IsKCNF k (pad4 φ) := by
  refine ⟨fun C hC => ?_, ?_⟩
  · rcases mem_pad4.1 hC with ⟨D, hD, rfl⟩ | ⟨j, rfl⟩
    · simpa using h.1 D hD
    · simpa using hk
  · rw [pad4, List.nodup_append]
    refine ⟨h.2.map ((List.map_injective_iff).2 liftLit_injective), unitClauses_nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨D, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj⟩ := mem_unitClauses.1 hb
    have hmem : (Fin.natAdd n j, true) ∈ D.map liftLit := by rw [hj]; simp
    obtain ⟨l, -, hl⟩ := List.mem_map.1 hmem
    exact liftLit_ne l j true hl

theorem pad4_length (φ : CNF n) : (pad4 φ).length = φ.length + 4 := by
  simp [pad4, unitClauses]

theorem pad4_allOccur {φ : CNF n} (h : AllOccur φ) : AllOccur (pad4 φ) := by
  intro i
  refine Fin.addCases (fun i' => ?_) (fun j => ?_) i
  · obtain ⟨C, hC, l, hl, rfl⟩ := h i'
    exact ⟨C.map liftLit, mem_pad4.2 (Or.inl ⟨C, hC, rfl⟩), liftLit l,
      List.mem_map_of_mem hl, rfl⟩
  · exact ⟨[(Fin.natAdd n j, true)], mem_pad4.2 (Or.inr ⟨j, rfl⟩), _, List.mem_singleton_self _, rfl⟩

/-- The extension of an assignment by `true` on the four new variables. -/
def extT (b : Fin n → Bool) : Fin (n + 4) → Bool := Fin.addCases b fun _ => true

theorem pad4_numSat (φ : CNF n) : numSat (pad4 φ) = numSat φ := by
  unfold numSat
  refine Finset.card_bij' (fun a _ => fun j => a (Fin.castAdd 4 j)) (fun b _ => extT b)
    ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro C hC
    obtain ⟨l', hl', hal'⟩ := ha (C.map liftLit) (mem_pad4.2 (Or.inl ⟨C, hC, rfl⟩))
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact ⟨l, hl, hal'⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    intro C hC
    rcases mem_pad4.1 hC with ⟨D, hD, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨l, hl, hbl⟩ := hb D hD
      exact ⟨liftLit l, List.mem_map_of_mem hl, by simp [extT, liftLit, hbl]⟩
    · exact ⟨_, List.mem_singleton_self _, by simp [extT]⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    funext i
    refine Fin.addCases (fun i' => ?_) (fun j => ?_) i
    · simp [extT]
    · obtain ⟨l, hl, hal⟩ := ha _ (mem_pad4.2 (Or.inr ⟨j, rfl⟩))
      rw [List.mem_singleton] at hl
      subst hl
      simpa [extT] using hal.symm
  · intro b _
    funext j
    simp [extT]

theorem padT_isKCNF {φ : CNF n} (hk : 2 ≤ k) (h : IsKCNF k φ) : IsKCNF k (padT φ) := by
  have h4 := pad4_isKCNF (by omega) h
  refine ⟨fun C hC => ?_, ?_⟩
  · rcases List.mem_append.1 hC with hC | hC
    · exact h4.1 C hC
    · obtain ⟨i, rfl⟩ := mem_tautClauses.1 hC
      simpa using hk
  · rw [padT, List.nodup_append]
    refine ⟨h4.2, tautClauses_nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨i, hi⟩ := mem_tautClauses.1 hb
    rcases mem_pad4.1 ha with ⟨D, -, hD⟩ | ⟨j, hj⟩
    · have hmem : (Fin.natAdd n 0, true) ∈ D.map liftLit := by rw [hD, hi]; simp
      obtain ⟨l, -, hl⟩ := List.mem_map.1 hmem
      exact liftLit_ne l 0 true hl
    · have := congrArg List.length (hj.symm.trans hi)
      simp at this

theorem padT_length (φ : CNF n) : (padT φ).length = φ.length + 4 + n := by
  simp [padT, pad4_length, tautClauses]

theorem padT_allOccur (φ : CNF n) : AllOccur (padT φ) := by
  intro i
  refine Fin.addCases (fun i' => ?_) (fun j => ?_) i
  · exact ⟨_, List.mem_append_right _ (mem_tautClauses.2 ⟨i', rfl⟩), _, List.mem_cons_self .., rfl⟩
  · exact ⟨[(Fin.natAdd n j, true)], List.mem_append_left _ (mem_pad4.2 (Or.inr ⟨j, rfl⟩)), _,
      List.mem_singleton_self _, rfl⟩

theorem padT_numSat (φ : CNF n) : numSat (padT φ) = numSat φ := by
  rw [← pad4_numSat φ]
  unfold numSat
  congr 1
  apply Finset.filter_congr
  intro a _
  constructor
  · intro h C hC
    exact h C (List.mem_append_left _ hC)
  · intro h C hC
    rcases List.mem_append.1 hC with hC | hC
    · exact h C hC
    · obtain ⟨i, rfl⟩ := mem_tautClauses.1 hC
      obtain ⟨l, hl, hal⟩ := h _ (mem_pad4.2 (Or.inr ⟨0, rfl⟩))
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hal⟩

theorem satisfiable_iff_numSat_pos (φ : CNF n) : Satisfiable φ ↔ 0 < numSat φ := by
  simp [Satisfiable, numSat, Finset.card_pos, Finset.filter_nonempty_iff]

theorem length_le_of_isKCNF {φ : CNF n} (h : IsKCNF k φ) : φ.length ≤ (2 * n + 1) ^ k := by
  rw [← List.toFinset_card_of_nodup h.2]
  have hcard : (Finset.univ : Finset (Fin k → Option (Lit n))).card = (2 * n + 1) ^ k := by
    simp [Finset.card_univ, Fintype.card_option]
    ring
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun C (j : Fin k) => C[j.val]?) (by intro _ _; simp) ?_
  intro C hC D hD hCD
  simp only [List.coe_toFinset, Set.mem_setOf_eq] at hC hD
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · exact congrFun hCD ⟨i, hi⟩
  · have h1 := h.1 C hC
    have h2 := h.1 D hD
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem binary_take {c : ℕ} (_h : c < 2 ^ (n + 1)) :
    (binary (n + 4) c).take (n + 1) = binary n c := by
  rw [binary, binary, ← List.map_take, List.take_range]
  congr 2
  omega

theorem numSat_lt (φ : CNF n) : numSat φ < 2 ^ (n + 1) := by
  have : numSat φ ≤ 2 ^ n := by
    unfold numSat
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end

theorem rdrop_cons_false (b : Bool) (l : List Bool) (hb : b = false)
    (h : l.rdropWhile (· = false) = []) : (b :: l).rdropWhile (· = false) = [] := by
  subst hb
  unfold List.rdropWhile at h ⊢
  rw [List.reverse_eq_nil_iff] at h
  rw [List.reverse_cons, List.dropWhile_append, h]
  simp

theorem rdrop_cons_keep (b : Bool) (l : List Bool) (h : l.rdropWhile (· = false) ≠ [] ∨ b = true) :
    (b :: l).rdropWhile (· = false) = b :: l.rdropWhile (· = false) := by
  unfold List.rdropWhile at h ⊢
  rw [List.reverse_cons, List.dropWhile_append]
  by_cases hD : List.dropWhile (fun x => decide (x = false)) l.reverse = []
  · rw [hD] at h ⊢
    simp only [List.reverse_nil, ne_eq, not_true_eq_false, false_or] at h
    subst h
    simp
  · have : (List.dropWhile (fun x => decide (x = false)) l.reverse).isEmpty = false := by
      cases h' : List.dropWhile (fun x => decide (x = false)) l.reverse with
      | nil => exact absurd h' hD
      | cons _ _ => rfl
    rw [this]
    simp

theorem binary_succ (n c : ℕ) : binary (n + 1) c = c.testBit 0 :: binary n (c / 2) := by
  simp only [binary]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_div_two]

theorem bits_ne_nil {q : ℕ} (hq : q ≠ 0) : Nat.bits q ≠ [] := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' q
  · rw [Nat.bit0_bits r (by omega)]; simp
  · rw [Nat.bit1_bits]; simp

/-- `strip_binary`, stated with Mathlib's `List.rdropWhile p l = reverse (dropWhile p (reverse l))`. -/
theorem strip_binary (n c : ℕ) (h : c < 2 ^ (n + 1)) :
    (binary n c).rdropWhile (· = false) = Nat.bits c := by
  induction n generalizing c with
  | zero =>
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · simp [binary, List.rdropWhile, Nat.zero_bits]
    · simp [binary, List.rdropWhile, Nat.one_bits]
  | succ n ih =>
    have hc2 : c / 2 < 2 ^ (n + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      have : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
      omega
    rw [binary_succ]
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' c
    · have e : 2 * q / 2 = q := by omega
      rw [e] at hc2 ⊢
      by_cases hq : q = 0
      · subst hq
        rw [rdrop_cons_false _ _ (by simp) (by rw [ih 0 hc2, Nat.zero_bits])]
        simp [Nat.zero_bits]
      · rw [rdrop_cons_keep _ _ (Or.inl (by rw [ih q hc2]; exact bits_ne_nil hq)), ih q hc2,
          Nat.bit0_bits q hq]
        simp
    · have e : (2 * q + 1) / 2 = q := by omega
      rw [e] at hc2 ⊢
      rw [rdrop_cons_keep _ _ (Or.inr (by simp)), ih q hc2, Nat.bit1_bits]
      simp

theorem strip_binary' (n c : ℕ) (h : c < 2 ^ (n + 1)) :
    ((binary n c).reverse.dropWhile (· = false)).reverse = Nat.bits c :=
  strip_binary n c h

end ClosureETH

#print axioms ClosureETH.pad4_isKCNF
#print axioms ClosureETH.pad4_length
#print axioms ClosureETH.pad4_allOccur
#print axioms ClosureETH.pad4_numSat
#print axioms ClosureETH.padT_isKCNF
#print axioms ClosureETH.padT_length
#print axioms ClosureETH.padT_allOccur
#print axioms ClosureETH.padT_numSat
#print axioms ClosureETH.satisfiable_iff_numSat_pos
#print axioms ClosureETH.length_le_of_isKCNF
#print axioms ClosureETH.binary_take
#print axioms ClosureETH.numSat_lt
#print axioms ClosureETH.strip_binary
#print axioms ClosureETH.strip_binary'
