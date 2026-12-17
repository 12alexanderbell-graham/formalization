import Readings.Superstring
import ComparatorChallenges.Superstring
import Closure.TM2Compose
import Closure.AlphaTransducer

/-!
# O51 (shortest common superstring), readers A and B: closed from OpenAI's frozen statement
(run 2026-12-17T2227Z)

Reader A's machine reads and writes the three-letter alphabet `EncSym` (a symbol `a ∈ ℕ` is
`encodeNat a` in `bit`s, then `endSym`; a string ends in `endStr`); reader B's reads and writes
Mathlib's `Γ'` (a symbol `n` is `encodeNat (n + 1)` in `bit`s; a string is `bra`, symbols separated
by `comma`, `ket`). OpenAI's frozen `OAI.Superstring.main` gives a machine over bit codes with
prefix markers. Each closure composes that machine with two letter transducers
(`LetterTransducer.machine`, run 2026-12-17T2227Z, finite alphabets in and out):

* in: the reader's input code to `encodeInstance` of the instance whose symbols are the bit lists
  `encodeNat a` (A) or `encodeNat (n + 1)` (B);
* out: `encodeWord` to the reader's output code of the decoded word, decoding a bit list `s` as
  `decodeNat (canonAux false s)` (A) or `decodeNat (canonAux true s) - 1` (B). `canonAux` appends a
  `true` when `s` ends in `false` (and, for B, to the empty list), which a two-state transducer can
  do while streaming; on the codes of symbols it is the identity, so decoding inverts the symbol map
  and superstrings and the optimum transfer.
-/

namespace SuperstringAB

open OAI.Superstring Turing LetterTransducer Computability

/-! ## OpenAI's codes as flat maps -/

theorem encodeList_eq {α : Type} (enc : α → List Bool) :
    ∀ l, encodeList enc l = l.flatMap (fun x => false :: enc x) ++ [true]
  | [] => rfl
  | a :: as => by simp [encodeList, encodeList_eq enc as]

theorem encodeSymbol_eq (s : Symbol) : encodeSymbol s = s.flatMap (fun b => [false, b]) ++ [true] := by
  simp [encodeSymbol, encodeList_eq]

theorem encodeWord_eq (W : Word) : encodeWord W = W.flatMap (fun s => false :: encodeSymbol s) ++ [true] :=
  encodeList_eq _ W

theorem encodeInstance_cons (w : Word) (S : Instance) :
    encodeInstance (w :: S) = false :: (encodeWord w ++ encodeInstance S) := rfl

/-! ## Canonical bit lists and decoding -/

/-- Copy the list; at its end append `true` if the last bit was `false` (or, with `nt`, if the list
was empty). -/
def canonAux : Bool → List Bool → List Bool
  | nt, [] => if nt then [true] else []
  | _, b :: s => b :: canonAux (!b) s

theorem canonAux_encodePosNum : ∀ (p : PosNum) (nt : Bool), canonAux nt (encodePosNum p) = encodePosNum p
  | .one, _ => rfl
  | .bit0 p, _ => by simp [encodePosNum, canonAux, canonAux_encodePosNum p]
  | .bit1 p, _ => by simp [encodePosNum, canonAux, canonAux_encodePosNum p]

theorem canonAux_false_encodeNat (n : ℕ) : canonAux false (encodeNat n) = encodeNat n := by
  unfold encodeNat
  rcases (n : Num) with _ | p
  · rfl
  · exact canonAux_encodePosNum p false

theorem encode_decode_canon : ∀ (l : List Bool) (nt : Bool), (l ≠ [] ∨ nt = true) →
    encodePosNum (decodePosNum (canonAux nt l)) = canonAux nt l
  | [], nt, h => by
    have : nt = true := h.resolve_left (fun h' => h' rfl)
    subst this; rfl
  | false :: l, nt, _ => by
    simp only [canonAux, Bool.not_false, decodePosNum, encodePosNum]
    rw [encode_decode_canon l true (Or.inr rfl)]
  | true :: l, nt, _ => by
    simp only [canonAux, Bool.not_true, decodePosNum]
    by_cases hl : canonAux false l = []
    · simp [hl, encodePosNum]
    · have hl' : l ≠ [] := by rintro rfl; exact hl rfl
      simp only [hl, if_false, encodePosNum]
      rw [encode_decode_canon l false (Or.inl hl')]

theorem decodeNat_of_ne_nil {l : List Bool} (h : l ≠ []) :
    decodeNat l = ((Num.pos (decodePosNum l) : Num) : ℕ) := by
  simp [decodeNat, decodeNum, h]

theorem encodeNat_numPos (p : PosNum) : encodeNat ((Num.pos p : Num) : ℕ) = encodePosNum p := by
  unfold encodeNat
  rw [Num.of_to_nat]
  rfl

theorem encodeNat_decodeNat_canon (l : List Bool) (nt : Bool) (h : l ≠ [] ∨ nt = true) :
    encodeNat (decodeNat (canonAux nt l)) = canonAux nt l := by
  have hne : canonAux nt l ≠ [] := by
    rcases l with _ | ⟨b, l⟩
    · have : nt = true := h.resolve_left (fun h' => h' rfl)
      subst this; simp [canonAux]
    · simp [canonAux]
  rw [decodeNat_of_ne_nil hne, encodeNat_numPos, encode_decode_canon l nt h]

theorem canonAux_false_nil : canonAux false [] = [] := rfl

theorem encodeNat_decodeNat_canon_false (l : List Bool) :
    encodeNat (decodeNat (canonAux false l)) = canonAux false l := by
  rcases l with _ | ⟨b, l⟩
  · rfl
  · exact encodeNat_decodeNat_canon _ false (Or.inl (List.cons_ne_nil _ _))

/-! ## Transfer of superstrings and the optimum, for any symbol map with a left inverse -/

section Transfer

theorem superstring_transfer (sym : ℕ → Symbol) (dec : Symbol → ℕ) (hd : ∀ n, dec (sym n) = n)
    {S : List (List ℕ)} {T : Word}
    (h : IsCommonSuperstring (S.map (List.map sym)) T) :
    ∀ s ∈ S, s <:+: T.map dec := by
  intro s hs
  have h1 : s.map sym <:+: T := h _ (List.mem_map.2 ⟨s, hs, rfl⟩)
  have h2 := h1.map dec
  rwa [List.map_map, show dec ∘ sym = id from funext hd, List.map_id] at h2

theorem opt_le_of (sym : ℕ → Symbol) {S : List (List ℕ)} {T : List ℕ} (hT : ∀ s ∈ S, s <:+: T) :
    opt (S.map (List.map sym)) ≤ T.length := by
  refine Nat.sInf_le ⟨T.map sym, fun s hs => ?_, by simp⟩
  obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
  exact (hT s' hs').map sym

end Transfer

/-! ## Reader A -/

namespace A

open ReaderA

/-- States of the input translator. -/
inductive Q | s0 | word | sym | dead
  deriving DecidableEq

instance : Fintype Q := ⟨{.s0, .word, .sym, .dead}, fun q => by cases q <;> simp⟩

def δsym : EncSym → Q × List Bool
  | .bit b => (.sym, [false, b])
  | .endSym => (.word, [true])
  | .endStr => (.dead, [])

def δword : EncSym → Q × List Bool
  | .endStr => (.s0, [true])
  | t => ((δsym t).1, false :: (δsym t).2)

def δ : Q → EncSym → Q × List Bool
  | .sym, t => δsym t
  | .word, t => δword t
  | .s0, t => ((δword t).1, false :: (δword t).2)
  | .dead, _ => (.dead, [])

def fin : Q → List Bool
  | .s0 => [true]
  | _ => []

theorem run_sym : ∀ (bits : List Bool) (rest : List EncSym),
    runT δ fin .sym (bits.map EncSym.bit ++ EncSym.endSym :: rest) =
      bits.flatMap (fun b => [false, b]) ++ true :: runT δ fin .word rest
  | [], rest => rfl
  | b :: bits, rest => by
    simp only [List.map_cons, List.cons_append, runT, List.flatMap_cons]
    rw [show (δ Q.sym (EncSym.bit b)) = (.sym, [false, b]) from rfl]
    simp only
    rw [run_sym bits rest]
    simp

theorem run_word_sym (bits : List Bool) (rest : List EncSym) :
    runT δ fin .word ((bits.map EncSym.bit ++ [EncSym.endSym]) ++ rest) =
      false :: (encodeSymbol bits ++ runT δ fin .word rest) := by
  rw [encodeSymbol_eq]
  rcases bits with _ | ⟨b, bits⟩
  · rfl
  · simp only [List.map_cons, List.cons_append, List.append_assoc, runT]
    rw [show (δ Q.word (EncSym.bit b)) = (.sym, [false, false, b]) from rfl]
    simp [run_sym]

theorem run_word_str : ∀ (s : List ℕ) (rest : List EncSym),
    runT δ fin .word ((s.flatMap ReaderA.encodeSymbol ++ [EncSym.endStr]) ++ rest) =
      s.flatMap (fun a => false :: encodeSymbol (encodeNat a)) ++ true :: runT δ fin .s0 rest
  | [], rest => rfl
  | a :: s, rest => by
    have := run_word_sym (encodeNat a) ((s.flatMap ReaderA.encodeSymbol ++ [EncSym.endStr]) ++ rest)
    simp only [ReaderA.encodeSymbol, List.flatMap_cons, List.append_assoc] at this ⊢
    rw [this, ← List.append_assoc, run_word_str s rest]
    simp

theorem run_s0_cons (t : EncSym) (r : List EncSym) :
    runT δ fin .s0 (t :: r) = false :: runT δ fin .word (t :: r) := rfl

/-- Reader A's instance as an OpenAI instance. -/
def encI (S : List (List ℕ)) : Instance := S.map (List.map encodeNat)

theorem run_input : ∀ S : List (List ℕ), runT δ fin .s0 (encodeInput S) = encodeInstance (encI S)
  | [] => rfl
  | s :: S => by
    have hcons : encodeInput (s :: S) = (s.flatMap ReaderA.encodeSymbol ++ [EncSym.endStr]) ++ encodeInput S := by
      simp [encodeInput, encodeString]
    rw [hcons]
    obtain ⟨t, r, htr⟩ : ∃ t r, (s.flatMap ReaderA.encodeSymbol ++ [EncSym.endStr]) ++ encodeInput S = t :: r := by
      cases h : (s.flatMap ReaderA.encodeSymbol ++ [EncSym.endStr]) ++ encodeInput S with
      | nil => simp at h
      | cons t r => exact ⟨t, r, rfl⟩
    rw [htr, run_s0_cons, ← htr, run_word_str, run_input S]
    simp [encI, encodeInstance_cons, encodeWord_eq, List.flatMap_map]

/-- States of the output translator: `w` between symbols, `mk nt` expecting a marker inside a
symbol (`nt`: the bits so far end in `false`), `bt` expecting a bit, `done`. -/
inductive P | w | mk (nt : Bool) | bt | done
  deriving DecidableEq

instance : Fintype P := ⟨{.w, .mk false, .mk true, .bt, .done}, fun q => by
  rcases q with _ | ⟨_ | _⟩ | _ | _ <;> simp⟩

def γ : P → Bool → P × List EncSym
  | .w, false => (.mk false, [])
  | .w, true => (.done, [.endStr])
  | .mk _, false => (.bt, [])
  | .mk nt, true => (.w, (if nt then [EncSym.bit true] else []) ++ [.endSym])
  | .bt, b => (.mk (!b), [.bit b])
  | .done, _ => (.done, [])

def gfin : P → List EncSym := fun _ => []

theorem out_sym : ∀ (s : List Bool) (nt : Bool) (rest : List Bool),
    runT γ gfin (.mk nt) (s.flatMap (fun b => [false, b]) ++ true :: rest) =
      (canonAux nt s).map EncSym.bit ++ EncSym.endSym :: runT γ gfin .w rest
  | [], nt, rest => by cases nt <;> rfl
  | b :: s, nt, rest => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, runT]
    rw [show γ (P.mk nt) false = (.bt, []) from rfl, show γ P.bt b = (.mk (!b), [.bit b]) from rfl]
    simp only [List.nil_append, List.singleton_append]
    rw [out_sym s (!b) rest]
    simp [canonAux]

/-- An OpenAI symbol decoded for reader A. -/
def dec (s : Symbol) : ℕ := decodeNat (canonAux false s)

theorem dec_encodeNat (n : ℕ) : dec (encodeNat n) = n := by
  simp [dec, canonAux_false_encodeNat]

theorem encodeSymbol_dec (s : Symbol) :
    ReaderA.encodeSymbol (dec s) = (canonAux false s).map EncSym.bit ++ [EncSym.endSym] := by
  simp [ReaderA.encodeSymbol, dec, encodeNat_decodeNat_canon_false]

theorem out_word : ∀ W : Word, runT γ gfin .w (encodeWord W) = ReaderA.encodeOutput (W.map dec)
  | [] => rfl
  | s :: W => by
    rw [encodeWord_eq]
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, runT]
    rw [show γ P.w false = (.mk false, []) from rfl]
    simp only [List.nil_append]
    rw [encodeSymbol_eq, List.append_assoc, List.singleton_append, out_sym, ← encodeWord_eq, out_word W]
    simp [ReaderA.encodeOutput, ReaderA.encodeString, encodeSymbol_dec]

noncomputable def machIn : TM2ComputableInPolyTime ReaderA.encodeInput encodeInstance encI :=
  TM2Reencode.reencode (machine δ fin .s0 4 (fun q t => by cases q <;> cases t <;> simp [δ, δword, δsym])
    (fun q => by cases q <;> simp [fin])) run_input

noncomputable def machOut : TM2ComputableInPolyTime encodeWord ReaderA.encodeOutput (List.map dec) :=
  TM2Reencode.reencode (machine γ gfin .w 3 (fun q b => by
      rcases q with _ | ⟨_ | _⟩ | _ | _ <;> cases b <;> simp [γ])
    (fun q => by simp [gfin])) out_word

theorem closure_A_reading : type_of% @ReaderA.readingSuperstring := by
  obtain ⟨f, ⟨M, -⟩, hf⟩ := main
  refine ⟨List.map dec ∘ (f ∘ encI), ⟨TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly machIn M) machOut⟩,
    fun S => ⟨superstring_transfer encodeNat dec dec_encodeNat (hf (encI S)).1, ?_⟩⟩
  simp only [Function.comp_apply, List.length_map]
  refine (hf (encI S)).2.trans (Nat.mul_le_mul_left 2 ?_)
  have hne : ∃ n, ∃ T, ReaderA.IsCommonSuperstring S T ∧ T.length = n :=
    ReaderA.exists_commonSuperstring_length S
  classical
  obtain ⟨T, hT, hl⟩ := Nat.find_spec hne
  have := opt_le_of encodeNat hT
  rw [hl] at this
  simpa [ReaderA.OPT, encI] using this

end A

/-! ## Reader B -/

namespace B

open ReaderB

/-- States of the input translator. -/
inductive Q | s0 | ws | sym | dead
  deriving DecidableEq

instance : Fintype Q := ⟨{.s0, .ws, .sym, .dead}, fun q => by cases q <;> simp⟩

def δ : Q → Γ' → Q × List Bool
  | .s0, .bra => (.ws, [false])
  | .ws, .ket => (.s0, [true])
  | .ws, .bit b => (.sym, [false, false, b])
  | .sym, .bit b => (.sym, [false, b])
  | .sym, .comma => (.ws, [true])
  | .sym, .ket => (.s0, [true, true])
  | _, _ => (.dead, [])

def fin : Q → List Bool
  | .s0 => [true]
  | _ => []

/-- Reader B's symbol as an OpenAI symbol. -/
def symB (n : ℕ) : Symbol := encodeNat (n + 1)

theorem symB_ne_nil (n : ℕ) : symB n ≠ [] := by
  unfold symB encodeNat
  have : ((n + 1 : ℕ) : Num) ≠ 0 := by
    intro h
    have := congrArg (fun x : Num => (x : ℕ)) h
    simp at this
  rcases h : ((n + 1 : ℕ) : Num) with _ | p
  · exact absurd h this
  · exact encodePosNum_nonempty p

theorem run_bits : ∀ (bs : List Bool) (rest : List Γ'),
    runT δ fin .sym (bs.map Γ'.bit ++ rest) = bs.flatMap (fun b => [false, b]) ++ runT δ fin .sym rest
  | [], rest => rfl
  | b :: bs, rest => by
    simp only [List.map_cons, List.cons_append, runT, List.flatMap_cons]
    rw [show δ Q.sym (Γ'.bit b) = (.sym, [false, b]) from rfl]
    simp only
    rw [run_bits bs rest]
    simp

theorem run_ws (x : List Bool) (hx : x ≠ []) (rest : List Γ') :
    runT δ fin .ws (x.map Γ'.bit ++ rest) = false :: (x.flatMap (fun b => [false, b]) ++ runT δ fin .sym rest) := by
  rcases x with _ | ⟨b, bs⟩
  · exact absurd rfl hx
  · simp only [List.map_cons, List.cons_append, runT]
    rw [show δ Q.ws (Γ'.bit b) = (.sym, [false, false, b]) from rfl]
    simp only
    rw [run_bits bs rest]
    simp

theorem run_tail : ∀ (as : List ℕ) (rest : List Γ'),
    runT δ fin .sym (as.flatMap (fun a => Γ'.comma :: ReaderB.encodeSymbol a) ++ Γ'.ket :: rest) =
      true :: (as.flatMap (fun a => false :: encodeSymbol (symB a)) ++ true :: runT δ fin .s0 rest)
  | [], rest => rfl
  | a :: as, rest => by
    have e1 : (a :: as).flatMap (fun a => Γ'.comma :: ReaderB.encodeSymbol a) ++ Γ'.ket :: rest =
        Γ'.comma :: ((symB a).map Γ'.bit ++ (as.flatMap (fun a => Γ'.comma :: ReaderB.encodeSymbol a) ++
          Γ'.ket :: rest)) := by
      simp [ReaderB.encodeSymbol, symB]
    rw [e1]
    show true :: runT δ fin .ws ((symB a).map Γ'.bit ++ _) = _
    rw [run_ws _ (symB_ne_nil a), run_tail as rest]
    simp [encodeSymbol_eq]

theorem flatten_intersperse {γ : Type} (sep : List γ) :
    ∀ (x : List γ) (xs : List (List γ)), ((x :: xs).intersperse sep).flatten = x ++ xs.flatMap (fun y => sep ++ y)
  | x, [] => by simp
  | x, y :: ys => by
    rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons, flatten_intersperse sep y ys]
    simp

theorem run_str (s : List ℕ) (rest : List Γ') :
    runT δ fin .s0 (ReaderB.encodeStr s ++ rest) =
      false :: (encodeWord (s.map symB) ++ runT δ fin .s0 rest) := by
  rcases s with _ | ⟨a, as⟩
  · rfl
  · have e1 : ReaderB.encodeStr (a :: as) ++ rest =
        Γ'.bra :: ((symB a).map Γ'.bit ++ (as.flatMap (fun x => Γ'.comma :: ReaderB.encodeSymbol x) ++
          Γ'.ket :: rest)) := by
      simp [ReaderB.encodeStr, flatten_intersperse, List.flatMap_map, ReaderB.encodeSymbol, symB]
    rw [e1]
    show false :: runT δ fin .ws ((symB a).map Γ'.bit ++ _) = _
    rw [run_ws _ (symB_ne_nil a), run_tail as rest, encodeWord_eq]
    simp [encodeSymbol_eq, List.flatMap_map]

/-- Reader B's instance as an OpenAI instance. -/
def encI (S : List (List ℕ)) : Instance := S.map (List.map symB)

theorem run_input : ∀ S : List (List ℕ), runT δ fin .s0 (encodeCollection S) = encodeInstance (encI S)
  | [] => rfl
  | s :: S => by
    have hcons : encodeCollection (s :: S) = ReaderB.encodeStr s ++ encodeCollection S := by
      simp [encodeCollection]
    rw [hcons, run_str, run_input S]
    rfl

/-- States of the output translator: `st` at the start, `w` between symbols, `mk nt` expecting a
marker inside a symbol, `bt` expecting a bit, `done`. -/
inductive P | st | w | mk (nt : Bool) | bt | done
  deriving DecidableEq

instance : Fintype P := ⟨{.st, .w, .mk false, .mk true, .bt, .done}, fun q => by
  rcases q with _ | _ | ⟨_ | _⟩ | _ | _ <;> simp⟩

def γ : P → Bool → P × List Γ'
  | .st, false => (.mk true, [.bra])
  | .st, true => (.done, [.bra, .ket])
  | .w, false => (.mk true, [.comma])
  | .w, true => (.done, [.ket])
  | .mk _, false => (.bt, [])
  | .mk nt, true => (.w, if nt then [Γ'.bit true] else [])
  | .bt, b => (.mk (!b), [.bit b])
  | .done, _ => (.done, [])

def gfin : P → List Γ' := fun _ => []

theorem out_sym : ∀ (s : List Bool) (nt : Bool) (rest : List Bool),
    runT γ gfin (.mk nt) (s.flatMap (fun b => [false, b]) ++ true :: rest) =
      (canonAux nt s).map Γ'.bit ++ runT γ gfin .w rest
  | [], nt, rest => by cases nt <;> rfl
  | b :: s, nt, rest => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, runT]
    rw [show γ (P.mk nt) false = (.bt, []) from rfl, show γ P.bt b = (.mk (!b), [.bit b]) from rfl]
    simp only [List.nil_append, List.singleton_append]
    rw [out_sym s (!b) rest]
    simp [canonAux]

/-- An OpenAI symbol decoded for reader B. -/
def dec (s : Symbol) : ℕ := decodeNat (canonAux true s) - 1

theorem canonAux_true_ne_nil (s : List Bool) : canonAux true s ≠ [] := by
  rcases s with _ | ⟨b, s⟩ <;> simp [canonAux]

theorem dec_symB (n : ℕ) : dec (symB n) = n := by
  have h : canonAux true (symB n) = symB n := by
    have hne := symB_ne_nil n
    unfold symB encodeNat at hne ⊢
    rcases hp : ((n + 1 : ℕ) : Num) with _ | p
    · rw [hp] at hne; exact absurd rfl hne
    · exact canonAux_encodePosNum p true
  unfold dec
  rw [h, symB, decode_encodeNat]
  simp

theorem dec_succ (s : Symbol) : dec s + 1 = decodeNat (canonAux true s) := by
  have hne := canonAux_true_ne_nil s
  have hpos : 0 < decodeNat (canonAux true s) := by
    rw [decodeNat_of_ne_nil hne]
    exact PosNum.cast_pos _
  unfold dec; omega

theorem encodeSymbol_dec (s : Symbol) : ReaderB.encodeSymbol (dec s) = (canonAux true s).map Γ'.bit := by
  rw [ReaderB.encodeSymbol, dec_succ, encodeNat_decodeNat_canon s true (Or.inr rfl)]

theorem out_tail : ∀ W : Word,
    runT γ gfin .w (W.flatMap (fun s => false :: encodeSymbol s) ++ [true]) =
      W.flatMap (fun s => Γ'.comma :: ReaderB.encodeSymbol (dec s)) ++ [Γ'.ket]
  | [] => rfl
  | s :: W => by
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, runT]
    rw [show γ P.w false = (.mk true, [.comma]) from rfl]
    simp only [List.cons_append, List.nil_append]
    rw [encodeSymbol_eq, List.append_assoc, List.singleton_append, out_sym, out_tail W, encodeSymbol_dec]

theorem out_word : ∀ W : Word, runT γ gfin .st (encodeWord W) = ReaderB.encodeStr (W.map dec)
  | [] => rfl
  | s :: W => by
    rw [encodeWord_eq]
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, runT]
    rw [show γ P.st false = (.mk true, [.bra]) from rfl]
    simp only [List.cons_append, List.nil_append]
    rw [encodeSymbol_eq, List.append_assoc, List.singleton_append, out_sym, out_tail W]
    simp [ReaderB.encodeStr, flatten_intersperse, List.flatMap_map, encodeSymbol_dec]

noncomputable def machIn : TM2ComputableInPolyTime ReaderB.encodeCollection encodeInstance encI :=
  TM2Reencode.reencode (machine δ fin .s0 3 (fun q t => by cases q <;> cases t <;> simp [δ])
    (fun q => by cases q <;> simp [fin])) run_input

noncomputable def machOut : TM2ComputableInPolyTime encodeWord ReaderB.encodeStr (List.map dec) :=
  TM2Reencode.reencode (machine γ gfin .st 2 (fun q b => by
      rcases q with _ | _ | ⟨_ | _⟩ | _ | _ <;> cases b <;> simp [γ])
    (fun q => by simp [gfin])) out_word

theorem closure_B_reading : type_of% @ReaderB.reading_superstring := by
  obtain ⟨f, ⟨M, -⟩, hf⟩ := main
  refine ⟨List.map dec ∘ (f ∘ encI), ⟨TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly machIn M) machOut⟩,
    fun S => ⟨superstring_transfer symB dec dec_symB (hf (encI S)).1, ?_⟩⟩
  simp only [Function.comp_apply, List.length_map]
  refine (hf (encI S)).2.trans (Nat.mul_le_mul_left 2 ?_)
  have hne : {n | ∃ T : ReaderB.Str, ReaderB.IsCommonSuperstring S T ∧ T.length = n}.Nonempty :=
    ⟨S.flatten.length, S.flatten, fun _ hs => List.infix_of_mem_flatten hs, rfl⟩
  obtain ⟨T, hT, hl⟩ := Nat.sInf_mem hne
  have := opt_le_of symB hT
  rw [hl] at this
  simpa [ReaderB.OPT, encI] using this

end B

end SuperstringAB

#print axioms SuperstringAB.A.closure_A_reading
#print axioms SuperstringAB.B.closure_B_reading
