import Machine4.InputXdA

/-!
# Writer G, part B: Anthropic's string of `((n,q,k,m,p,a²), Bᵀ, d)`, and `Nat.bits` lemmas (run 2026-12-11T0428Z)
-/

noncomputable section

namespace Machine4
namespace InXd

open ReaderLat4A

/-- The prefix code of a bit (as a tree). -/
def bitC : Bool → List Bool
  | true => [true, false, false]
  | false => [false]

/-- The prefix code of a natural number given by its bits (lowest first). -/
def natC (l : List Bool) : List Bool := l.flatMap (fun x => true :: bitC x) ++ [false]

/-- The prefix code of an integer. -/
def intC (z : ℤ) : List Bool := true :: (bitC (decide (z < 0)) ++ natC z.natAbs.bits)

/-- The prefix code of a rational. -/
def ratC (r : ℚ) : List Bool := true :: (intC r.num ++ natC r.den.bits)

theorem pc_bit (b : Bool) : (QL.enc b).prefixCode = bitC b := by
  cases b <;> rfl

theorem pc_boollist (l : List Bool) : (QL.enc l).prefixCode = natC l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : (QL.enc (x :: l)) = QL.enc x ⫶ QL.enc l := rfl
    rw [e]
    simp only [QL.BinaryTree.prefixCode, pc_bit, ih, natC, List.flatMap_cons, List.cons_append,
      List.append_assoc]

theorem pc_nat (x : ℕ) : (QL.enc x).prefixCode = natC x.bits := pc_boollist x.bits

theorem pc_int (z : ℤ) : (QL.enc z).prefixCode = intC z := by
  have e : QL.enc z = QL.enc (decide (z < 0)) ⫶ QL.enc z.natAbs := rfl
  rw [e]
  simp only [QL.BinaryTree.prefixCode, pc_bit, pc_nat, intC]

theorem pc_rat (r : ℚ) : (QL.enc r).prefixCode = ratC r := by
  have e : QL.enc r = QL.enc r.num ⫶ QL.enc r.den := rfl
  rw [e]
  simp only [QL.BinaryTree.prefixCode, pc_int, pc_nat, ratC]

theorem pc_pair {α β : Type} [QL.Enc α] [QL.Enc β] (a : α) (b : β) :
    (QL.enc (a, b)).prefixCode = true :: ((QL.enc a).prefixCode ++ (QL.enc b).prefixCode) := rfl

theorem pc_list_sigma {n : ℕ} {β : Type} [QL.Enc β] (l : List (Fin n)) (f : Fin n → β) :
    (QL.BinaryTree.list (l.map fun i => QL.enc (⟨i, f i⟩ : Σ _ : Fin n, β))).prefixCode =
      l.flatMap (fun i => true :: true :: (natC i.1.bits ++ (QL.enc (f i)).prefixCode)) ++ [false] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, QL.BinaryTree.list, List.foldr_cons] at ih ⊢
    simp only [QL.BinaryTree.prefixCode, ih, List.flatMap_cons, List.cons_append, List.append_assoc]
    have e : QL.enc (⟨i, f i⟩ : Σ _ : Fin n, β) = QL.enc i ⫶ QL.enc (f i) := rfl
    rw [e]
    simp only [QL.BinaryTree.prefixCode, List.cons_append, List.append_assoc]
    have e2 : (QL.enc i).prefixCode = natC i.1.bits := pc_nat i.1
    rw [e2]

theorem pc_fun {n : ℕ} {β : Type} [QL.Enc β] (f : Fin n → β) :
    (QL.enc f).prefixCode =
      (List.finRange n).flatMap (fun i => true :: true :: (natC i.1.bits ++ (QL.enc (f i)).prefixCode)) ++
        [false] := by
  have e : (QL.enc f).prefixCode = (QL.BinaryTree.list ((List.finRange n).map fun i =>
      QL.enc (⟨i, f i⟩ : Σ _ : Fin n, β))).prefixCode := by
    show (QL.BinaryTree.list (((QL.Enumeration.list : List (Fin n)).map
      fun i => (⟨i, f i⟩ : Σ _ : Fin n, β)).map QL.enc)).prefixCode = _
    rw [List.map_map]
    rfl
  rw [e, pc_list_sigma]

/-- The matrix part. -/
def matC {n : ℕ} (B : Fin n → Fin n → ℚ) : List Bool :=
  (List.finRange n).flatMap (fun i => true :: true :: (natC i.1.bits ++
    ((List.finRange n).flatMap (fun j => true :: true :: (natC j.1.bits ++ ratC (B j i))) ++ [false]))) ++
    [false]

/-- Anthropic's string of the input, spelled out. -/
def outSpec (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ) : List Bool :=
  [true, true] ++ natC n.bits ++ true :: natC q.bits ++ true :: natC k.bits ++ true :: natC m.bits ++
    true :: natC p.bits ++ ratC a2 ++ true :: matC B ++ ratC d0

theorem bitsOf_eq (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ) :
    QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ),
      (Matrix.of fun i j => B j i : QL.RatMatrix n n), d0) = outSpec n q k m p a2 B d0 := by
  have eM : (QL.enc (Matrix.of fun i j => B j i : QL.RatMatrix n n)).prefixCode =
      (QL.enc (fun i j => B j i : Fin n → Fin n → ℚ)).prefixCode := rfl
  simp only [QL.Enc.bitsOf, pc_pair, eM, pc_fun, pc_nat, pc_rat, outSpec, matC]
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.singleton_append]

/-! ## `Nat.bits` -/

/-- Binary increment, lowest bit first. -/
def incL : List Bool → List Bool
  | [] => [true]
  | true :: l => false :: incL l
  | false :: l => true :: l

/-- The value of a bit list, lowest bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * val l

theorem bits_cases (n : ℕ) : n = 0 ∨ (∃ m, m ≠ 0 ∧ n = 2 * m) ∨ ∃ m, n = 2 * m + 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | h
    · left; rfl
    · right; left; exact ⟨m, by omega, rfl⟩
  · right; right; exact ⟨m, rfl⟩

theorem val_bits : ∀ n : ℕ, val n.bits = n
  | n => by
    rcases bits_cases n with rfl | ⟨m, hm, rfl⟩ | ⟨m, rfl⟩
    · simp [Nat.zero_bits, val]
    · have := val_bits m
      rw [Nat.bit0_bits m hm]; simp [val, this]
    · have := val_bits m
      rw [Nat.bit1_bits m]; simp [val, this]; omega
  decreasing_by all_goals omega

theorem incL_bits : ∀ n : ℕ, incL n.bits = (n + 1).bits
  | n => by
    rcases bits_cases n with rfl | ⟨m, hm, rfl⟩ | ⟨m, rfl⟩
    · simp [Nat.zero_bits, incL, Nat.one_bits]
    · rw [Nat.bit0_bits m hm, show 2 * m + 1 = 2 * m + 1 from rfl, Nat.bit1_bits m]; rfl
    · have := incL_bits m
      rw [Nat.bit1_bits m, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Nat.bit0_bits (m + 1) (by omega)]
      simp [incL, this]
  decreasing_by all_goals omega

theorem bits_length_le : ∀ n : ℕ, n.bits.length ≤ n
  | n => by
    rcases bits_cases n with rfl | ⟨m, hm, rfl⟩ | ⟨m, rfl⟩
    · simp [Nat.zero_bits]
    · have := bits_length_le m
      rw [Nat.bit0_bits m hm]; simp; omega
    · have := bits_length_le m
      rw [Nat.bit1_bits m]; simp; omega
  decreasing_by all_goals omega

theorem natC_cons (x : Bool) (l : List Bool) : natC (x :: l) = true :: (bitC x ++ natC l) := by
  simp [natC]

theorem natC_length (l : List Bool) : (natC l).length ≤ 4 * l.length + 1 := by
  induction l with
  | nil => simp [natC]
  | cons x l ih =>
    rw [natC_cons]
    cases x <;> simp [bitC] <;> omega

end InXd
end Machine4
