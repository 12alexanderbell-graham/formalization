import Readings.Superstring
import ComparatorChallenges.Superstring
import Closure.TM2Compose

/-!
# O51 (shortest common superstring), reader C: the closure modulo the two encoding translators
(run 2026-12-17T2027Z)

Reader C encodes a symbol label `n ∈ ℕ` as `encNat n` (unary bit-length, `false`, `Nat.bits n`); OpenAI's frozen
`OAI.Superstring.main` takes symbols as bit lists with prefix markers. With the symbol map `n ↦ Nat.bits n`
(injective: `valOf (Nat.bits n) = n`), a machine for the frozen function composed with two translators
(`TransIn`: reader C's input code to OpenAI's, `TransOut`: OpenAI's output code to reader C's, decoding every bit
list by its little-endian value) is a machine for reader C's function, and superstrings and the optimum transfer
(`closure_C_of_trans`). The composition is `TM2Compose.Poly'.compPoly` (run 2026-12-04T0028Z).

`TransIn` and `TransOut` are named Props: polynomial-time TM2 machines for two explicit translations. They are what
remains of O51's blocker; the general tools to build them (pure-step stack machines, one-counter transducers) are in
`runs/2026-12-04T0228Z/tm2/`.
-/

namespace SuperstringC

open OAI.Superstring Turing

/-- Reader C's symbol label as an OpenAI symbol (a bit list): its little-endian binary digits. -/
def symOf (n : ℕ) : Symbol := Nat.bits n

/-- The little-endian value of a bit list (the decoder; any bit list decodes, trailing `false`s are ignored). -/
def valOf (s : Symbol) : ℕ := s.foldr (fun b acc => Nat.bit b acc) 0

theorem valOf_symOf (n : ℕ) : valOf (symOf n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [symOf, valOf, Nat.zero_bits]
  | bit b m h ih =>
    simp only [symOf] at ih ⊢
    rw [Nat.bits_append_bit _ _ h]
    simp only [valOf, List.foldr_cons] at ih ⊢
    rw [ih]

/-- Reader C's instance as an OpenAI instance. -/
def encI (S : List (List ℕ)) : Instance := S.map (List.map symOf)

/-- An OpenAI word as reader C's string. -/
def decW (W : Word) : List ℕ := W.map valOf

theorem decW_map_symOf (s : List ℕ) : decW (s.map symOf) = s := by
  simp [decW, List.map_map, Function.comp_def, valOf_symOf]

/-- **Translator in** (named, not proved here): reader C's input code to OpenAI's. -/
def TransIn : Prop := Nonempty (TM2ComputableInPolyTime ReaderC.encStrings encodeInstance encI)

/-- **Translator out** (named, not proved here): OpenAI's output code to reader C's. -/
def TransOut : Prop := Nonempty (TM2ComputableInPolyTime encodeWord ReaderC.encSyms decW)

theorem superstring_transfer {S : List (List ℕ)} {T : Word} (h : IsCommonSuperstring (encI S) T) :
    ReaderC.IsCommonSuperstring (decW T) S := by
  intro s hs
  have h1 : s.map symOf <:+: T := h _ (List.mem_map.2 ⟨s, hs, rfl⟩)
  have h2 := h1.map valOf
  rwa [List.map_map, show valOf ∘ symOf = id from funext valOf_symOf, List.map_id] at h2

theorem opt_le (S : List (List ℕ)) : opt (encI S) ≤ ReaderC.OPT S := by
  have hne : {n | ∃ T : List ℕ, T.length = n ∧ ReaderC.IsCommonSuperstring T S}.Nonempty :=
    ⟨S.flatten.length, S.flatten, rfl, fun s hs => List.infix_of_mem_flatten hs⟩
  obtain ⟨T, hT, hsup⟩ := Nat.sInf_mem hne
  refine Nat.sInf_le ⟨T.map symOf, fun s hs => ?_, by simpa [ReaderC.OPT] using hT⟩
  obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
  exact (hsup s' hs').map symOf

theorem closure_C_of_trans (hin : TransIn) (hout : TransOut) :
    type_of% @ReaderC.reading_superstring := by
  obtain ⟨f, ⟨M, -⟩, hf⟩ := main
  obtain ⟨Min⟩ := hin
  obtain ⟨Mout⟩ := hout
  refine ⟨decW ∘ (f ∘ encI), TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly Min M) Mout,
    fun S => ⟨superstring_transfer (hf (encI S)).1, ?_⟩⟩
  have hl : (decW (f (encI S))).length = (f (encI S)).length := by simp [decW]
  simp only [Function.comp_apply, hl]
  exact (hf (encI S)).2.trans (Nat.mul_le_mul_left 2 (opt_le S))

end SuperstringC

#print axioms SuperstringC.closure_C_of_trans
