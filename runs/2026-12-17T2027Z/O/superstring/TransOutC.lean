import Closure.SuperstringTransInC

/-!
# O51, reader C: the output translator `TransOut` (run 2026-12-17T2027Z)

OpenAI's `encodeWord W` (per symbol: `false`, each bit `b` as `false, b`, `true`; at the end `true`) is rewritten
into reader C's `encSyms (W.map valOf)` (per symbol: `true`, `1^L`, `false`, the `L` bits of `Nat.bits (valOf s)`,
i.e. `s` without its trailing `false`s, `bits_valOf`). The header needs the length first, so each symbol is
buffered: a pure-step stack machine (`StackMachine.Spec`, run 2026-12-04T0228Z) with five stacks: input, `B` (the
symbol's bits, last on top), `C` (kept bits, first on top), `O` (the output so far, last on top), output.
States: `s0` (element start or word end), `sb`/`sb2` (read a pair `false, b` or the symbol's closing `true`),
`strip` (drop the trailing `false`s from the top of `B`), `xfer` (move `B` to `C`, one header `true` per bit),
`out` (copy `C` to `O`), `flush` (reverse `O` onto the output stack).
`StackMachine.computable` asks for correct runs on every bit string; this machine is only specified on
`encodeWord W`, so `computableEnc` below is the same construction for inputs of the form `ea a` (the proof is
`computable`'s, with `ea a` for `w`).
-/

namespace SuperstringC

open OAI.Superstring StackMachine

set_option linter.unusedSimpArgs false

/-! ## The decoder on bits -/

theorem bits_eq_nil {m : ℕ} (h : Nat.bits m = []) : m = 0 := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit b m hb _ => rw [Nat.bits_append_bit _ _ hb] at h; exact absurd h (List.cons_ne_nil _ _)

theorem bits_valOf : ∀ s : Symbol, Nat.bits (valOf s) = (s.reverse.dropWhile (· == false)).reverse
  | [] => by simp [valOf, Nat.zero_bits]
  | b :: s => by
    have ih := bits_valOf s
    have hv : valOf (b :: s) = Nat.bit b (valOf s) := rfl
    rw [hv, List.reverse_cons, List.dropWhile_append]
    by_cases hd : s.reverse.dropWhile (· == false) = []
    · rw [hd] at ih
      have h0 := bits_eq_nil (by simpa using ih)
      rw [h0, hd, if_pos (show ([] : List Bool).isEmpty = true from rfl)]
      cases b
      · rw [Nat.bit_false_zero]; rfl
      · rw [Nat.bits_append_bit 0 true (fun _ => rfl), Nat.zero_bits]; rfl
    · have hm : valOf s ≠ 0 := by
        intro h0; rw [h0, Nat.zero_bits] at ih
        exact hd (List.reverse_eq_nil_iff.1 ih.symm)
      have hne : (s.reverse.dropWhile (· == false)).isEmpty = false := by
        cases h : s.reverse.dropWhile (· == false) with
        | nil => exact absurd h hd
        | cons _ _ => rfl
      rw [hne, if_neg (by simp), List.reverse_append, Nat.bits_append_bit _ _ (fun h => absurd h hm), ih]
      rfl

theorem rep_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = true :: (List.replicate n true ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

theorem PE_length : ∀ s : List Bool, (PE s).length = 2 * s.length
  | [] => rfl
  | b :: s => by
    have ih := PE_length s
    simp only [PE, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]; ring

/-! ## The machine -/

inductive QO | s0 | sb | sb2 | strip | xfer | out | flush
  deriving DecidableEq

instance : Fintype QO :=
  Fintype.ofList [.s0, .sb, .sb2, .strip, .xfer, .out, .flush] (by intro x; cases x <;> simp)

def soSpec : Spec (Fin 5) QO where
  rd q := match q with
    | .s0 | .sb | .sb2 => some 0
    | .strip | .xfer => some 1
    | .out => some 2
    | .flush => some 3
  δ q o := match q, o with
    | .s0, some false => some (.sb, ![[], [], [], [true], []])
    | .s0, some true => some (.flush, ![[], [], [], [], []])
    | .sb, some false => some (.sb2, ![[], [], [], [], []])
    | .sb, some true => some (.strip, ![[], [], [], [], []])
    | .sb2, some b => some (.sb, ![[], [b], [], [], []])
    | .strip, some false => some (.strip, ![[], [], [], [], []])
    | .strip, some true => some (.xfer, ![[], [], [true], [true], []])
    | .strip, none => some (.s0, ![[], [], [], [false], []])
    | .xfer, some b => some (.xfer, ![[], [], [b], [true], []])
    | .xfer, none => some (.out, ![[], [], [], [false], []])
    | .out, some b => some (.out, ![[], [], [], [b], []])
    | .out, none => some (.s0, ![[], [], [], [], []])
    | .flush, some b => some (.flush, ![[], [], [], [], [b]])
    | _, _ => none

macro "so_step" : tactic => `(tactic| (
  apply Runs.single
  simp [step, popS, soSpec]
  try (funext k; fin_cases k <;> simp)))

theorem so_bits : ∀ (s : List Bool) (rest B C O : List Bool),
    Runs soSpec (.run .sb ![PE s ++ true :: rest, B, C, O, []])
      (.run .strip ![rest, s.reverse ++ B, C, O, []]) (2 * s.length + 1)
  | [], rest, B, C, O => by simp only [PE, List.flatMap_nil, List.nil_append]; so_step
  | b :: s, rest, B, C, O => by
    have hPE : PE (b :: s) ++ true :: rest = false :: b :: (PE s ++ true :: rest) := by simp [PE]
    have h1 : Runs soSpec (.run .sb ![false :: b :: (PE s ++ true :: rest), B, C, O, []])
        (.run .sb2 ![b :: (PE s ++ true :: rest), B, C, O, []]) 1 := by so_step
    have h2 : Runs soSpec (.run .sb2 ![b :: (PE s ++ true :: rest), B, C, O, []])
        (.run .sb ![PE s ++ true :: rest, b :: B, C, O, []]) 1 := by so_step
    have := ((h1.trans h2).trans (so_bits s rest (b :: B) C O)).cast
      (show 1 + 1 + (2 * s.length + 1) = 2 * (b :: s).length + 1 by simp; ring)
    rw [hPE]
    simpa using this

/-- Where `strip` ends: `B` emptied (no kept bit), or the first kept bit moved. -/
def stripEnd (I C O : List Bool) : List Bool → Cfg (Fin 5) QO
  | [] => .run .s0 ![I, [], C, false :: O, []]
  | b :: r => .run .xfer ![I, r, b :: C, true :: O, []]

theorem so_strip : ∀ (r I C O : List Bool),
    Runs soSpec (.run .strip ![I, r, C, O, []]) (stripEnd I C O (r.dropWhile (· == false)))
      ((r.takeWhile (· == false)).length + 1)
  | [], I, C, O => by simp only [List.dropWhile_nil, List.takeWhile_nil, stripEnd]; so_step
  | false :: r, I, C, O => by
    have h1 : Runs soSpec (.run .strip ![I, false :: r, C, O, []]) (.run .strip ![I, r, C, O, []]) 1 := by
      so_step
    have := (h1.trans (so_strip r I C O)).cast
      (show 1 + ((r.takeWhile (· == false)).length + 1) =
        ((false :: r).takeWhile (· == false)).length + 1 by simp; ring)
    simpa using this
  | true :: r, I, C, O => by simp only [List.dropWhile_cons, List.takeWhile_cons, stripEnd]; simp; so_step

theorem so_xfer : ∀ (r I C O : List Bool),
    Runs soSpec (.run .xfer ![I, r, C, O, []])
      (.run .out ![I, [], r.reverse ++ C, false :: (List.replicate r.length true ++ O), []]) (r.length + 1)
  | [], I, C, O => by simp only [List.reverse_nil, List.nil_append, List.length_nil, List.replicate_zero]; so_step
  | b :: r, I, C, O => by
    have h1 : Runs soSpec (.run .xfer ![I, b :: r, C, O, []]) (.run .xfer ![I, r, b :: C, true :: O, []]) 1 := by
      so_step
    have := (h1.trans (so_xfer r I (b :: C) (true :: O))).cast
      (show 1 + (r.length + 1) = (b :: r).length + 1 by simp; ring)
    have e : List.replicate r.length true ++ true :: O = List.replicate (b :: r).length true ++ O := by
      simp [List.replicate_succ']
    rw [e] at this
    simpa using this

theorem so_out : ∀ (c I O : List Bool),
    Runs soSpec (.run .out ![I, [], c, O, []]) (.run .s0 ![I, [], [], c.reverse ++ O, []]) (c.length + 1)
  | [], I, O => by simp only [List.reverse_nil, List.nil_append, List.length_nil]; so_step
  | b :: c, I, O => by
    have h1 : Runs soSpec (.run .out ![I, [], b :: c, O, []]) (.run .out ![I, [], c, b :: O, []]) 1 := by
      so_step
    have := (h1.trans (so_out c I (b :: O))).cast (show 1 + (c.length + 1) = (b :: c).length + 1 by simp; ring)
    simpa using this

theorem so_flush : ∀ (O out : List Bool),
    Runs soSpec (.run .flush ![[], [], [], O, out]) (.done ![[], [], [], [], O.reverse ++ out]) (O.length + 1)
  | [], out => by simp only [List.reverse_nil, List.nil_append, List.length_nil]; so_step
  | b :: O, out => by
    have h1 : Runs soSpec (.run .flush ![[], [], [], b :: O, out]) (.run .flush ![[], [], [], O, b :: out]) 1 := by
      so_step
    have := (h1.trans (so_flush O (b :: out))).cast (show 1 + (O.length + 1) = (b :: O).length + 1 by simp; ring)
    simpa using this

theorem so_sym (s rest O : List Bool) : ∃ t ≤ 3 * (2 * s.length + 2),
    Runs soSpec (.run .s0 ![false :: (PE s ++ true :: rest), [], [], O, []])
      (.run .s0 ![rest, [], [], (true :: ReaderC.encNat (valOf s)).reverse ++ O, []]) t := by
  have h0 : Runs soSpec (.run .s0 ![false :: (PE s ++ true :: rest), [], [], O, []])
      (.run .sb ![PE s ++ true :: rest, [], [], true :: O, []]) 1 := by so_step
  have h1 := so_bits s rest [] [] (true :: O)
  rw [List.append_nil] at h1
  have h2 := so_strip s.reverse rest [] (true :: O)
  have hb := bits_valOf s
  have htw : (s.reverse.takeWhile (· == false)).length ≤ s.length := by
    have := List.takeWhile_prefix (· == false) (l := s.reverse) |>.length_le; simpa using this
  have hdw : (s.reverse.dropWhile (· == false)).length ≤ s.length := by
    have := List.dropWhile_suffix (· == false) (l := s.reverse) |>.length_le; simpa using this
  cases hd : s.reverse.dropWhile (· == false) with
  | nil =>
    rw [hd] at h2 hb
    have e : stripEnd rest [] (true :: O) [] =
        Cfg.run QO.s0 ![rest, [], [], (true :: ReaderC.encNat (valOf s)).reverse ++ O, []] := by
      simp [stripEnd, ReaderC.encNat, hb]
    rw [e] at h2
    exact ⟨_, by omega, (h0.trans h1).trans h2⟩
  | cons b r =>
    rw [hd] at h2 hb hdw
    have h3 := so_xfer r rest [b] (true :: true :: O)
    have h4 := so_out (r.reverse ++ [b]) rest (false :: (List.replicate r.length true ++ true :: true :: O))
    have e : (r.reverse ++ [b]).reverse ++ false :: (List.replicate r.length true ++ true :: true :: O) =
        (true :: ReaderC.encNat (valOf s)).reverse ++ O := by
      simp [ReaderC.encNat, hb, List.replicate_succ', rep_cons]
    rw [e] at h4
    refine ⟨_, ?_, (((h0.trans h1).trans h2).trans h3).trans h4⟩
    simp only [List.length_append, List.length_reverse, List.length_singleton, List.length_cons,
      List.length_nil] at hdw ⊢
    omega

theorem so_word : ∀ (W : Word) (rest O : List Bool),
    ∃ t ≤ 3 * (W.flatMap (fun s => false :: (PE s ++ [true]))).length,
      Runs soSpec (.run .s0 ![W.flatMap (fun s => false :: (PE s ++ [true])) ++ rest, [], [], O, []])
        (.run .s0 ![rest, [], [], (W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).reverse ++ O, []]) t
  | [], rest, O => ⟨0, by simp, by simpa using Runs.refl soSpec _⟩
  | s :: W, rest, O => by
    obtain ⟨t₁, ht₁, h₁⟩ := so_sym s (W.flatMap (fun s => false :: (PE s ++ [true])) ++ rest) O
    obtain ⟨t₂, ht₂, h₂⟩ := so_word W rest ((true :: ReaderC.encNat (valOf s)).reverse ++ O)
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · simp [PE] at ht₁ ht₂ ⊢; nlinarith
    · have e : (s :: W).flatMap (fun s => false :: (PE s ++ [true])) ++ rest =
          false :: (PE s ++ true :: (W.flatMap (fun s => false :: (PE s ++ [true])) ++ rest)) := by simp
      rw [e]
      have := h₁.trans h₂
      simpa [List.reverse_append] using this

/-- `StackMachine.computable`, for inputs of the form `ea a` only. -/
noncomputable def computableEnc {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]
    {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (p : Polynomial ℕ)
    (h : ∀ a, ∃ t ≤ p.eval (ea a).length, Runs M (.run q₀ (Function.update (fun _ => []) k₀ (ea a)))
      (.done (Function.update (fun _ => []) k₁ (eb (f a)))) t) :
    Turing.TM2ComputableInPolyTime ea eb f where
  tm := tm M q₀ k₀ k₁
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := p
  outputsFun a := by
    refine ⟨⟨Classical.choose (h a), ?_⟩, ?_⟩
    · simp only [Option.map_some]
      have e1 : (List.map (Equiv.refl Bool).invFun (ea a) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₀)) = ea a := List.map_id _
      have e2 : (List.map (Equiv.refl Bool).invFun (eb (f a)) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₁)) = eb (f a) := List.map_id _
      rw [e1, e2, init_eq, halt_eq]
      have := (Classical.choose_spec (h a)).2
      unfold Runs at this
      exact (tm2_iter M _ _).trans (congrArg (Option.map emb) this)
    · have hm : (List.map (Equiv.refl Bool).invFun (ea a)).length = (ea a).length := List.length_map _
      simpa only [hm] using (Classical.choose_spec (h a)).1

theorem upd5_0 (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (0 : Fin 5) w = ![w, [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd5_4 (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (4 : Fin 5) w = ![[], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

theorem encodeWord_eq (W : Word) :
    encodeWord W = W.flatMap (fun s => false :: (PE s ++ [true])) ++ [true] := by
  simp [encodeWord, encodeList_eq, encodeSymbol_eq]

/-- **`TransOut` proved.** -/
theorem transOut : TransOut := by
  refine ⟨computableEnc encodeWord ReaderC.encSyms decW soSpec .s0 0 4
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 2) fun W => ?_⟩
  obtain ⟨t, ht, h⟩ := so_word W [true] []
  rw [List.append_nil] at h
  have hs0 : Runs soSpec (.run .s0 ![[true], [], [], (W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).reverse, []])
      (.run .flush ![[], [], [], (W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).reverse, []]) 1 := by
    so_step
  have hf := so_flush (W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).reverse []
  have hout : ReaderC.encSyms (decW W) = W.flatMap (fun s => true :: ReaderC.encNat (valOf s)) := by
    simp [ReaderC.encSyms, decW, List.flatMap_map]
  -- output length ≤ input length, symbol by symbol
  have hlen : (W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).length ≤
      (W.flatMap (fun s => false :: (PE s ++ [true]))).length := by
    simp only [List.length_flatMap]
    refine List.sum_le_sum (fun s _ => ?_)
    have hb := bits_valOf s
    have hdw : (s.reverse.dropWhile (· == false)).length ≤ s.length := by
      have := List.dropWhile_suffix (· == false) (l := s.reverse) |>.length_le; simpa using this
    have hPE := PE_length s
    simp only [List.length_cons, ReaderC.encNat, List.length_append, List.length_replicate, hb,
      List.length_reverse, hPE, List.length_singleton]
    omega
  refine ⟨t + 1 + ((W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).reverse.length + 1), ?_, ?_⟩
  · have hn : (encodeWord W).length = (W.flatMap (fun s => false :: (PE s ++ [true]))).length + 1 := by
      rw [encodeWord_eq]; simp
    have key : t + 1 + ((W.flatMap (fun s => true :: ReaderC.encNat (valOf s))).reverse.length + 1) ≤
        5 * (encodeWord W).length + 2 := by
      rw [hn, List.length_reverse]; omega
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using key
  · rw [upd5_0, upd5_4, encodeWord_eq, hout]
    have := (h.trans hs0).trans hf
    simpa using this

end SuperstringC

#print axioms SuperstringC.transOut
