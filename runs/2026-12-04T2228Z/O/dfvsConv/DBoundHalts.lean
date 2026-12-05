import Closure.DFConvBoundInput

/-!
# O155 reader B, DFVS converter: the machine halts on EVERY word, with every stack but the output empty, within a
polynomial bound (run 2026-12-04T2228Z)

Backward through the phases (`E_fin`, `E_table`, `E_mS`, `E_skS`, `E_hS`, `E_nR`, `E_init`), each an `Ends`
statement with an explicit bound in `L`, a bound on the input length.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem encN_len : ∀ x : ℕ, (encN x).length ≤ 2 * x + 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [encN]
    · rw [encN_succ x (by omega)]
      have := ih (x / 2) (by omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

def MM (L : ℕ) : ℕ := 3 * (L + 3) ^ 2
def EB (L : ℕ) : ℕ := 13 * (MM L + 1) + 1
def EF (L : ℕ) : ℕ := 6 * L + 13 + EB L
def ET (L : ℕ) : ℕ := L * rowC L L L + 1 + EF L
def EM (L : ℕ) : ℕ := L + 1 + ET L
def ES (L c : ℕ) : ℕ := (c + 1) * (L + 2) + EM L

theorem fin_stepN (wk : Bool) (S : Fin 14 → List Bool) :
    RN wk (.run .fin S) (.run (if wk then .hS true else .dr 0) S) 1 := by
  apply RN.single
  simp only [step, popS, spec, Option.some.injEq, Cfg.run.injEq, true_and]
  funext k; simp [P0]

theorem finish_le {wk : Bool} {S : Fin 14 → List Bool} {L : ℕ} (hM : ∀ k, (S k).length ≤ MM L) (h13 : S 13 = []) :
    Ends wk (.run (.dr 0) S) (EB L) :=
  finishN wk (MM L) S hM h13

theorem E_fin (wk : Bool) (L k : ℕ) (S : Fin 14 → List Bool) (hk : k ≤ L) (h2 : S 2 = [])
    (h3 : S 3 = if wk then List.replicate k true else []) (h13 : S 13 = [])
    (hM : ∀ j, (S j).length + 2 * L + 2 ≤ MM L) : Ends wk (.run .fin S) (EF L) := by
  cases wk
  · have h1 : RN false (.run .fin S) (.run (.dr 0) S) 1 := fin_stepN false S
    exact (Ends.of_RN h1 (finish_le (L := L) (fun j => by have := hM j; omega) h13)).mono (by unfold EF; omega)
  · have hh := halve_runN true true k S (by simp [src, h3]) h2
    have h1 : RN true (.run .fin S) (.run (.hS true) S) 1 := fin_stepN true S
    have hf := Ends.of_RN (h1.trans hh) (finish_le (L := L) (S := Function.update
      (Function.update S (src true) []) 12 ((encN k).reverse ++ S 12)) (fun j => by
        have := hM j; have := hM 12; have := encN_len k
        by_cases j12 : j = 12
        · subst j12; simp [Function.update_apply, src]; omega
        · by_cases j3 : j = src true
          · subst j3; simp [Function.update_apply, src]
          · simp [Function.update_apply, j12, j3]; omega)
      (by simp [Function.update_apply, src, h13]))
    exact hf.mono (by unfold EF; omega)

theorem rowC_le {a b c L : ℕ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) : rowC a b c ≤ rowC L L L := by
  unfold rowC
  gcongr

theorem E_table (wk : Bool) (L k n : ℕ) (l : List Bool) (S : Fin 14 → List Bool) (hl : l.length ≤ L) (hn : n ≤ L)
    (hk : k ≤ L) (h0 : S 0 = l) (h1 : S 1 = []) (h2 : S 2 = []) (h3 : S 3 = if wk then List.replicate k true else [])
    (h4 : S 4 = List.replicate n true) (h5 : S 5 = List.replicate n true) (h6 : S 6 = []) (h7 : S 7 = [])
    (h8 : S 8 = []) (h9 : S 9 = []) (h10 : S 10 = []) (h11 : S 11 = []) (h12 : (S 12).length ≤ 2 * L + 2)
    (h13 : S 13 = []) : Ends wk (.run .rowS S) (ET L) := by
  obtain ⟨bs, hbs, hr⟩ := rowLoopN wk l n n 0 S h4 h5 h7 h0 (by simp [h8]) h9 h10 h11
  have hf := E_fin wk L k (Function.update (Function.update (Function.update S 4 []) 8
    (List.replicate (0 + n) true)) 12 (bs ++ S 12)) hk (by simp [Function.update_apply, h2])
    (by simp [Function.update_apply, h3]) (by simp [Function.update_apply, h13]) (fun j => by
      have hnn : n * n ≤ L * L := Nat.mul_le_mul hn hn
      have hM : 2 * L + 2 + 2 * L + 2 + L * L + L ≤ MM L := by unfold MM; nlinarith
      fin_cases j <;> simp [Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, hbs] <;>
        (try split) <;> (try simp) <;> omega)
  refine (Ends.of_RN hr hf).mono ?_
  unfold ET
  have := rowC_le (show l.length ≤ L from hl) hn (show 0 + n ≤ L by omega)
  have := Nat.mul_le_mul hn this
  omega

theorem EB_le_ET (L : ℕ) : EB L ≤ ET L := by unfold ET EF; omega

theorem E_mS (wk : Bool) (L k n : ℕ) (l : List Bool) (S : Fin 14 → List Bool) (hl : l.length ≤ L) (hn : n ≤ L)
    (hk : k ≤ L) (h0 : S 0 = l) (h1 : S 1 = []) (h2 : S 2 = []) (h3 : S 3 = if wk then List.replicate k true else [])
    (h4 : S 4 = List.replicate n true) (h5 : S 5 = List.replicate n true) (h6 : S 6 = []) (h7 : S 7 = [])
    (h8 : S 8 = []) (h9 : S 9 = []) (h10 : S 10 = []) (h11 : S 11 = []) (h12 : (S 12).length ≤ 2 * L + 2)
    (h13 : S 13 = []) : Ends wk (.run .mS S) (EM L) := by
  rcases decomp l with ⟨m, r, rfl⟩ | ⟨m, rfl⟩
  · have hr := mS_runN wk m r S h0
    have he := E_table wk L k n r (Function.update S 0 r) (by simp at hl; omega) hn hk (by simp)
      (by simp [Function.update_apply, h1]) (by simp [Function.update_apply, h2]) (by simp [Function.update_apply, h3])
      (by simp [Function.update_apply, h4]) (by simp [Function.update_apply, h5]) (by simp [Function.update_apply, h6])
      (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h9])
      (by simp [Function.update_apply, h10]) (by simp [Function.update_apply, h11])
      (by simp [Function.update_apply, h12]) (by simp [Function.update_apply, h13])
    exact (Ends.of_RN hr he).mono (by unfold EM; simp at hl; omega)
  · have hr := mS_endN wk m S h0
    have he := finish_le (wk := wk) (L := L) (S := Function.update S 0 []) (fun j => by
      have hM : 2 * L + 2 ≤ MM L := by unfold MM; nlinarith
      fin_cases j <;> simp [Function.update_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13] <;>
        (try split) <;> (try simp) <;> omega) (by simp [Function.update_apply, h13])
    exact (Ends.of_RN hr he).mono (by have := EB_le_ET L; unfold EM; simp at hl; omega)

theorem E_skS (wk : Bool) (L k n : ℕ) : ∀ (c : ℕ) (l : List Bool) (S : Fin 14 → List Bool), c ≤ L → l.length ≤ L → n ≤ L →
    k ≤ L → S 0 = l → S 1 = [] → S 2 = [] → S 3 = (if wk then List.replicate k true else []) →
    S 4 = List.replicate n true → S 5 = List.replicate n true → S 6 = List.replicate c true → S 7 = [] →
    S 8 = [] → S 9 = [] → S 10 = [] → S 11 = [] → (S 12).length ≤ 2 * L + 2 → S 13 = [] →
    Ends wk (.run .skS S) (ES L c)
  | 0, l, S, hc, hl, hn, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13 => by
    have hs : RN wk (.run .skS S) (.run .mS S) 1 := by
      apply RN.single
      simp only [step, popS, spec, h6, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h6]
    exact (Ends.of_RN hs (E_mS wk L k n l S hl hn hk h0 h1 h2 h3 h4 h5 (by simpa using h6) h7 h8 h9 h10 h11 h12
      h13)).mono (by unfold ES; omega)
  | c + 1, l, S, hc, hl, hn, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13 => by
    have hs : RN wk (.run .skS S) (.run .skR (Function.update S 6 (List.replicate c true))) 1 := by
      apply RN.single
      simp only [step, popS, spec, h6, List.replicate_succ, List.head?_cons, List.tail_cons, Option.some.injEq,
        Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P0]
    rcases decomp l with ⟨a, r, rfl⟩ | ⟨a, rfl⟩
    · have hr := skR_runN wk a r (Function.update S 6 (List.replicate c true)) (by simp [Function.update_apply, h0])
      have he := E_skS wk L k n c r (Function.update (Function.update S 6 (List.replicate c true)) 0 r) (by omega)
        (by simp at hl; omega) hn hk (by simp)
        (by simp [Function.update_apply, h1]) (by simp [Function.update_apply, h2]) (by simp [Function.update_apply, h3])
        (by simp [Function.update_apply, h4]) (by simp [Function.update_apply, h5]) (by simp [Function.update_apply])
        (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h9])
        (by simp [Function.update_apply, h10]) (by simp [Function.update_apply, h11])
        (by simp [Function.update_apply, h12]) (by simp [Function.update_apply, h13])
      exact (Ends.of_RN (hs.trans hr) he).mono (by unfold ES; simp at hl; nlinarith)
    · have hr := skR_endN wk a (Function.update S 6 (List.replicate c true)) (by simp [Function.update_apply, h0])
      have he := finish_le (wk := wk) (L := L) (S := Function.update (Function.update S 6 (List.replicate c true)) 0 [])
        (fun j => by
          have hM : 2 * L + 2 ≤ MM L := by unfold MM; nlinarith
          fin_cases j <;> simp [Function.update_apply, h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h13] <;>
            (try split) <;> (try simp) <;> omega) (by simp [Function.update_apply, h13])
      exact (Ends.of_RN (hs.trans hr) he).mono (by have := EB_le_ET L; unfold ES EM; simp at hl; nlinarith)

def EH (L : ℕ) : ℕ := 6 * L + 12 + ES L L
def EN (L : ℕ) : ℕ := L + 1 + EH L
def EI (L : ℕ) : ℕ := L + 1 + EN L

theorem E_hS (wk : Bool) (L k n : ℕ) (l : List Bool) (S : Fin 14 → List Bool) (hl : l.length ≤ L) (hn : n ≤ L)
    (hk : k ≤ L) (h0 : S 0 = l) (h1 : S 1 = List.replicate n true) (h2 : S 2 = [])
    (h3 : S 3 = if wk then List.replicate k true else [])
    (h4 : S 4 = List.replicate n true) (h5 : S 5 = List.replicate n true) (h6 : S 6 = List.replicate n true)
    (h7 : S 7 = []) (h8 : S 8 = []) (h9 : S 9 = []) (h10 : S 10 = []) (h11 : S 11 = []) (h12 : S 12 = [])
    (h13 : S 13 = []) : Ends wk (.run (.hS false) S) (EH L) := by
  have hh := halve_runN wk false n S (by simp [src, h1]) h2
  have he := E_skS wk L k n n l (Function.update (Function.update S (src false) []) 12 ((encN n).reverse ++ S 12))
    hn hl hn hk (by simp [Function.update_apply, src, h0]) (by simp [Function.update_apply, src])
    (by simp [Function.update_apply, src, h2]) (by simp [Function.update_apply, src, h3])
    (by simp [Function.update_apply, src, h4]) (by simp [Function.update_apply, src, h5])
    (by simp [Function.update_apply, src, h6]) (by simp [Function.update_apply, src, h7])
    (by simp [Function.update_apply, src, h8]) (by simp [Function.update_apply, src, h9])
    (by simp [Function.update_apply, src, h10]) (by simp [Function.update_apply, src, h11])
    (by have := encN_len n; simp [Function.update_apply, src, h12]; omega) (by simp [Function.update_apply, src, h13])
  have hc : (n + 1) * (L + 2) ≤ (L + 1) * (L + 2) := Nat.mul_le_mul_right _ (by omega)
  exact (Ends.of_RN hh he).mono (by unfold EH ES; omega)

theorem E_nR (wk : Bool) (L k : ℕ) (l : List Bool) (S : Fin 14 → List Bool) (hl : l.length ≤ L) (hk : k ≤ L)
    (h0 : S 0 = l) (h3 : S 3 = if wk then List.replicate k true else [])
    (hz : ∀ j : Fin 14, j ≠ 0 → j ≠ 3 → S j = []) : Ends wk (.run .nR S) (EN L) := by
  rcases decomp l with ⟨n, r, rfl⟩ | ⟨n, rfl⟩
  · have hr := nR_runN wk n r S h0
    simp at hl
    have he := E_hS wk L k n r (addN n (Function.update S 0 r)) (by omega) (by omega) hk
      (by simp [addN]) (by simp [addN, Function.update_apply, hz 1 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 2 (by decide) (by decide)]) (by simp [addN, Function.update_apply, h3])
      (by simp [addN, Function.update_apply, hz 4 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 5 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 6 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 7 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 8 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 9 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 10 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 11 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 12 (by decide) (by decide)])
      (by simp [addN, Function.update_apply, hz 13 (by decide) (by decide)])
    exact (Ends.of_RN hr he).mono (by unfold EN; omega)
  · have hr := nR_endN wk n S h0
    simp at hl
    have he := finish_le (wk := wk) (L := L) (S := addN n (Function.update S 0 [])) (fun j => by
      have hM : 2 * L + 2 ≤ MM L := by unfold MM; nlinarith
      by_cases j0 : j = 0
      · subst j0; simp [addN]
      · by_cases j3 : j = 3
        · subst j3; simp [addN, h3]; split <;> simp <;> omega
        · simp only [addN, Function.update_apply, j0, if_false, hz j j0 j3]; split <;> simp <;> omega)
      (by simp [addN, Function.update_apply, hz 13 (by decide) (by decide)])
    exact (Ends.of_RN hr he).mono (by
      have h1 := EB_le_ET L
      unfold EN EH ES EM; omega)

/-- **The machine halts on every word**, every stack but the output empty, within `EI |w|` steps. -/
theorem E_init (wk : Bool) (w : List Bool) : Ends wk (init w) (EI w.length) := by
  unfold init
  rcases decomp w with ⟨k, r, rfl⟩ | ⟨k, rfl⟩
  · have hr := kR_runN wk k r (Function.update (fun _ => []) 0 (List.replicate k true ++ false :: r)) (by simp)
    have he := E_nR wk (List.replicate k true ++ false :: r).length k r (Function.update (Function.update
      (Function.update (fun _ => []) 0 (List.replicate k true ++ false :: r)) 0 r) 3
      ((if wk then List.replicate k true else []) ++
        Function.update (fun _ => []) 0 (List.replicate k true ++ false :: r) 3)) (by simp <;> omega)
      (by simp <;> omega)
      (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (fun j j0 j3 => by simp [Function.update_apply, j0, j3])
    exact (Ends.of_RN hr he).mono (by unfold EI; simp <;> omega)
  · have hr := kR_endN wk k (Function.update (fun _ => []) 0 (List.replicate k true)) (by simp)
    have he := finish_le (wk := wk) (L := (List.replicate k true).length) (S := Function.update (Function.update
      (Function.update (fun _ => []) 0 (List.replicate k true)) 0 []) 3
      ((if wk then List.replicate k true else []) ++ Function.update (fun _ => []) 0 (List.replicate k true) 3))
      (fun j => by
        have hM : 2 * k + 2 ≤ MM k := by unfold MM; nlinarith
        by_cases j3 : j = 3
        · subst j3; simp; split <;> simp <;> omega
        · simp [Function.update_apply, j3])
      (by simp [Function.update_apply])
    exact (Ends.of_RN hr (by simpa using he)).mono (by
      have h1 := EB_le_ET k
      unfold EI EN EH ES EM; simp; omega)

end DFConv

#print axioms DFConv.E_init
