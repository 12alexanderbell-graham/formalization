import Readings.ugames

/-!
# O155, reader C's Unique Games output encoding is injective (run 2026-12-09T0228Z, auditor)

ugt.tex: the instance is "explicit and unweighted when the entire vertex and constraint lists are written out,
including the table of each permutation". Reader C's `reading_ugc` asks the machine to output `encUG s (f φ)`. If
`encUG s` merged two instances, the output word would not determine the instance and "explicit" would be weaker
than the text. `encUG_injective`: it does not.
-/

namespace EncUGInj
open ReaderC

/-! ## `binDigits` and `encNum` -/

/-- Big-endian value of a digit list. -/
def val (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0

theorem val_append_single (l : List Bool) (b : Bool) : val (l ++ [b]) = 2 * val l + (if b then 1 else 0) := by
  simp [val, List.foldl_append]

theorem val_binDigits (n : ℕ) : val (binDigits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binDigits]
    by_cases h : n = 0
    · simp [h, val]
    · rw [dif_neg h, val_append_single, ih (n / 2) (by omega)]
      by_cases h2 : n % 2 = 1 <;> simp [h2] <;> omega

theorem binDigits_injective : Function.Injective binDigits := by
  intro a b h
  rw [← val_binDigits a, ← val_binDigits b, h]

theorem rep_false (k k' : ℕ) (x y : List Bool)
    (h : List.replicate k true ++ false :: x = List.replicate k' true ++ false :: y) : k = k' ∧ x = y := by
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => simpa using h
    | succ k' => simp [List.replicate_succ] at h
  | succ k ih =>
    cases k' with
    | zero => simp [List.replicate_succ] at h
    | succ k' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih k' h
      exact ⟨by omega, h2⟩

/-- `encNum` is prefix-decodable. -/
theorem encNum_dec (a b : ℕ) (r r' : List Bool) (h : encNum a ++ r = encNum b ++ r') : a = b ∧ r = r' := by
  unfold encNum at h
  simp only [List.append_assoc, List.cons_append] at h
  obtain ⟨hk, hx⟩ := rep_false _ _ _ _ h
  obtain ⟨h1, h2⟩ := List.append_inj hx hk
  exact ⟨binDigits_injective h1, h2⟩

/-- A list of numbers of known length is prefix-decodable. -/
theorem flatMap_encNum_dec (l l' : List ℕ) (hl : l.length = l'.length) (r r' : List Bool)
    (h : l.flatMap encNum ++ r = l'.flatMap encNum ++ r') : l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp at hl
    | cons b l' =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hab, h'⟩ := encNum_dec _ _ _ _ h
      obtain ⟨hll, hr⟩ := ih l' (by simpa using hl) h'
      exact ⟨by rw [hab, hll], hr⟩

/-! ## `bitsOf` and `idxOf` -/

theorem idxOf_succ (s : ℕ) (x : Fin (s + 1) → ZMod 2) :
    idxOf (s + 1) x = (x 0).val + 2 * idxOf s (Fin.tail x) := by
  unfold idxOf
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem zmod2_val_lt (z : ZMod 2) : z.val < 2 := ZMod.val_lt z

theorem idxOf_lt (s : ℕ) (x : Fin s → ZMod 2) : idxOf s x < 2 ^ s := by
  induction s with
  | zero => simp [idxOf]
  | succ s ih =>
    rw [idxOf_succ]
    have := ih (Fin.tail x)
    have := zmod2_val_lt (x 0)
    rw [pow_succ]; omega

theorem bitsOf_idxOf (s : ℕ) (x : Fin s → ZMod 2) : bitsOf s (idxOf s x) = x := by
  induction s with
  | zero => funext i; exact i.elim0
  | succ s ih =>
    funext i
    unfold bitsOf
    rw [idxOf_succ]
    have hv := zmod2_val_lt (x 0)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [show ((x 0).val + 2 * idxOf s (Fin.tail x)) % 2 = (x 0).val by omega]
      exact ZMod.natCast_zmod_val (x 0)
    · have h1 := congrFun (ih (Fin.tail x)) j
      unfold bitsOf at h1
      simp only [Fin.val_succ, pow_succ]
      rw [mul_comm (2 ^ (j : ℕ)) 2, ← Nat.div_div_eq_div_mul,
        show ((x 0).val + 2 * idxOf s (Fin.tail x)) / 2 = idxOf s (Fin.tail x) by omega]
      exact h1

theorem idxOf_injective (s : ℕ) : Function.Injective (idxOf s) := by
  intro x y h
  rw [← bitsOf_idxOf s x, ← bitsOf_idxOf s y, h]

/-! ## The instance encoding -/

/-- The table of a permutation. -/
def table (s : ℕ) (π : Equiv.Perm (Fin s → ZMod 2)) : List ℕ :=
  (List.range (2 ^ s)).map (fun j => idxOf s (π (bitsOf s j)))

theorem table_injective (s : ℕ) : Function.Injective (table s) := by
  intro π π' h
  ext x : 1
  have hj : idxOf s x ∈ List.range (2 ^ s) := List.mem_range.2 (idxOf_lt s x)
  have := congrArg (fun l => l[(idxOf s x)]?) h
  simp only [table, List.getElem?_map, List.getElem?_range (idxOf_lt s x)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [bitsOf_idxOf] at this
  exact idxOf_injective s this

/-- One constraint's block, as a list of numbers. -/
def block {n s : ℕ} (e : Fin n × Fin n × Equiv.Perm (Fin s → ZMod 2)) : List ℕ :=
  e.1.val :: e.2.1.val :: table s e.2.2

theorem block_flat {n s : ℕ} (e : Fin n × Fin n × Equiv.Perm (Fin s → ZMod 2)) :
    (block e).flatMap encNum = encNum e.1.val ++ encNum e.2.1.val ++
      (List.range (2 ^ s)).flatMap (fun j => encNum (idxOf s (e.2.2 (bitsOf s j)))) := by
  simp [block, table, List.flatMap_map, List.append_assoc]

theorem block_injective {n s : ℕ} : Function.Injective (@block n s) := by
  rintro ⟨u, v, π⟩ ⟨u', v', π'⟩ h
  simp only [block, List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fin.ext h1, Fin.ext h2, table_injective s h3]

theorem block_length {n s : ℕ} (e : Fin n × Fin n × Equiv.Perm (Fin s → ZMod 2)) :
    (block e).length = 2 ^ s + 2 := by
  simp [block, table]

/-- Constraint lists of equal length with equal encodings are equal. -/
theorem cons_dec {n s : ℕ} (c c' : List (Fin n × Fin n × Equiv.Perm (Fin s → ZMod 2)))
    (hl : c.length = c'.length)
    (h : c.flatMap (fun e => (block e).flatMap encNum) = c'.flatMap (fun e => (block e).flatMap encNum)) :
    c = c' := by
  induction c generalizing c' with
  | nil => cases c' <;> simp_all
  | cons e c ih =>
    cases c' with
    | nil => simp at hl
    | cons e' c' =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hb, hr⟩ := flatMap_encNum_dec _ _ (by rw [block_length, block_length]) _ _ h
      rw [block_injective hb, ih c' (by simpa using hl) hr]

/-- **Reader C's Unique Games encoding determines the instance.** -/
theorem encUG_injective (s : ℕ) : Function.Injective (encUG s) := by
  rintro ⟨n, c⟩ ⟨n', c'⟩ h
  simp only [encUG, List.append_assoc] at h
  obtain ⟨hn, h⟩ := encNum_dec _ _ _ _ h
  subst hn
  obtain ⟨hl, h⟩ := encNum_dec _ _ _ _ h
  have hc : c = c' := by
    apply cons_dec c c' hl
    simpa only [block_flat, List.append_assoc] using h
  rw [hc]

end EncUGInj

#print axioms EncUGInj.encUG_injective
