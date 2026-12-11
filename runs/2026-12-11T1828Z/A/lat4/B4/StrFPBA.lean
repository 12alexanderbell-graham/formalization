import B4.Defs

/-! # W3 helper: reader B's word of a view, as bits, in a form built from `List.ofFn` and `flatten`

`wordBits` of reader B's `encRegev` word, rewritten with bit-level pieces (`natB`, `vecB`, `samplesB`) that Anthropic's
`Poly` combinators handle directly (`nat_eq_zero`, `nat_bits`, `list_reverse`, `list_flatMap`, `ofFn_fun`,
`list_flatten`). -/

namespace B4

open ReaderLat4B

namespace StrFPBProof

/-- The bits of `encNatS n`: three bits a binary digit (most significant first, `0` is one digit), then `sep`. -/
def natB (n : ℕ) : List Bool :=
  (if n = 0 then [false, false, false] else (Nat.bits n).reverse.flatMap fun b => [false, false, b]) ++
    [false, true, false]

/-- The bits of a vector of naturals, each followed by `sep`. -/
def vecB {d : ℕ} (f : Fin d → ℕ) : List Bool := (List.ofFn fun j => natB (f j)).flatten

/-- The bits of `encSamples`. -/
def samplesB {m d : ℕ} (A : Fin m → Fin d → ℕ) (b : Fin m → ℕ) : List Bool :=
  (List.ofFn fun r => vecB (A r) ++ natB (b r)).flatten

theorem wordBits_append (a b : List Sym) : wordBits (a ++ b) = wordBits a ++ wordBits b :=
  List.flatMap_append

theorem wordBits_digits (l : List Bool) :
    wordBits (l.map fun b => if b then Sym.one else Sym.zero) = l.flatMap fun b => [false, false, b] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.flatMap_cons, ← ih]
    cases b <;> rfl

theorem wordBits_encNatS (n : ℕ) : wordBits (encNatS n) = natB n := by
  unfold encNatS encNat natB
  rw [wordBits_append]
  split_ifs
  · rfl
  · rw [wordBits_digits]; rfl

theorem wordBits_fin {d : ℕ} (g : Fin d → List Sym) :
    wordBits ((List.finRange d).flatMap g) = (List.ofFn fun j => wordBits (g j)).flatten := by
  rw [List.ofFn_eq_map, wordBits, List.flatMap_assoc, List.flatMap_def]
  rfl

theorem wordBits_vec {d : ℕ} (f : Fin d → ℕ) :
    wordBits ((List.finRange d).flatMap fun j => encNatS (f j)) = vecB f := by
  rw [wordBits_fin]
  simp only [wordBits_encNatS]
  rfl

theorem wordBits_encSamples {m d : ℕ} (A : Fin m → Fin d → ℕ) (b : Fin m → ℕ) :
    wordBits (encSamples m d A b) = samplesB A b := by
  unfold encSamples
  rw [wordBits_fin]
  simp only [wordBits_append, wordBits_vec, wordBits_encNatS]
  rfl

theorem wordBits_encRegev (n k m d : ℕ) (A : Fin m → Fin d → ℕ) (b : Fin m → ℕ) (u : Fin d → ℕ) (v : ℕ) :
    wordBits (encRegev n k m d A b u v) = natB n ++ natB k ++ samplesB A b ++ vecB u ++ natB v := by
  unfold encRegev
  simp only [wordBits_append, wordBits_encNatS, wordBits_encSamples, wordBits_vec]

end StrFPBProof

end B4
