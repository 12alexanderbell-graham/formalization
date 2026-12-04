import Closure.MinUncut2CNFRunB
import Closure.MinUncut2CNFIface

/-!
# O155 reader B, graph-to-2CNF converter on a valid input: rows, drain, the whole run (`run_valid`)

On `ReaderB.encGraph G ++ ReaderB.encNat k` the machine halts with `ReaderB.encCNF2 (cnfOf G) ++ ReaderB.encNat k`
on its output stack and every other stack empty.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncut2CNF

/-- The adjacency bit on natural indices (`false` outside the graph). -/
def adjN (G : ReaderB.Graph) (i j : ℕ) : Bool :=
  if h : i < G.n ∧ j < G.n then G.adj ⟨i, h.1⟩ ⟨j, h.2⟩ else false

theorem adjN_val (G : ReaderB.Graph) (i j : Fin G.n) : adjN G i.val j.val = G.adj i j := by
  simp [adjN, i.isLt, j.isLt]

/-- The output of the table bit `(i, j)`. -/
def eo (G : ReaderB.Graph) (i j : ℕ) : List Bool := if adjN G i j then edgeOut i.bits j.bits else []

/-- Row `i` of the table (`j` from `i + 1` to `n - 1`), and its output. -/
def rowTok (G : ReaderB.Graph) (i : ℕ) : List Bool := (List.range' (i + 1) (G.n - (i + 1))).map (adjN G i)
def rowOut (G : ReaderB.Graph) (i : ℕ) : List Bool := (List.range' (i + 1) (G.n - (i + 1))).flatMap (eo G i)

section
variable (G : ReaderB.Graph) (B : List Bool) (hB : B.length = G.n.bits.length) (tail : List Bool)
include hB

theorem tokens_run (i : ℕ) : ∀ (m j f : ℕ) (o : List Bool), j + m = G.n → i < j → 1 ≤ m →
    ∃ f', f + 2 * B.length + 2 ≤ f' ∧
      Reach (.run .tk ![(List.range' j m).map (adjN G i) ++ tail, B, [], rep f, i.bits, j.bits, [], G.n.bits, [],
          [], o, []])
        (.run (.jF true) ![tail, B, [], rep f', (i + 1).bits, (i + 1).bits, [], G.n.bits, [], [],
          ((List.range' j m).flatMap (eo G i)).reverse ++ o, []])
  | 0, j, f, o, _, _, hm => by omega
  | k + 1, j, f, o, hjm, hij, _ => by
    rw [List.range'_succ, List.map_cons, List.cons_append]
    obtain ⟨f1, hf1, h1⟩ := token_run G.n B hB (adjN G i j) i j hij (by omega)
      ((List.range' (j + 1) k).map (adjN G i) ++ tail) o f
    have hx : (if adjN G i j then edgeOut i.bits j.bits else []) = eo G i j := rfl
    rw [hx] at h1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : decide ((j + 1).bits = G.n.bits) = true := by
        simp [bits_eq_iff]; omega
      rw [e] at h1
      simp only [List.range'_zero, List.map_nil, List.nil_append, cNext] at h1
      rw [show j + 1 = G.n by omega] at h1
      obtain ⟨f2, hf2, h2⟩ := rowend_run G.n B hB i (by omega) tail ((eo G i j).reverse ++ o) f1 (by omega)
      refine ⟨f2, by omega, ?_⟩
      simpa [cNext] using h1.trans h2
    · have e : decide ((j + 1).bits = G.n.bits) = false := by
        simp [bits_eq_iff]; omega
      rw [e] at h1
      obtain ⟨f2, hf2, h2⟩ := tokens_run i k (j + 1) f1 ((eo G i j).reverse ++ o) (by omega) (by omega) hk
      refine ⟨f2, by omega, ?_⟩
      have := h1.trans h2
      simpa [cNext, List.flatMap_cons, List.reverse_append, List.append_assoc] using this

theorem rows_run : ∀ (r i f : ℕ) (o : List Bool), i + r = G.n → 1 ≤ r → 2 * B.length + 2 ≤ f →
    ∃ f' I J, Reach (.run (.jF true) ![(List.range' i r).flatMap (rowTok G) ++ tail, B, [], rep f, i.bits, i.bits,
        [], G.n.bits, [], [], o, []])
      (.run .ck ![tail, B, [], rep f', I, J, [], G.n.bits, [], [],
        ((List.range' i r).flatMap (rowOut G)).reverse ++ o, []])
  | 0, i, f, o, _, hr, _ => by omega
  | k + 1, i, f, o, hir, _, hf => by
    obtain ⟨f1, hf1, h1⟩ := rowstart_run G.n B hB i (by omega)
      ((List.range' i (k + 1)).flatMap (rowTok G) ++ tail) o f hf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : decide ((i + 1).bits = G.n.bits) = true := by simp [bits_eq_iff]; omega
      rw [e] at h1
      have hrow : rowTok G i = [] := by simp [rowTok]; omega
      have hout : rowOut G i = [] := by simp [rowOut]; omega
      refine ⟨f1, i.bits, (i + 1).bits, ?_⟩
      simpa [cNext, hrow, hout] using h1
    · have e : decide ((i + 1).bits = G.n.bits) = false := by simp [bits_eq_iff]; omega
      rw [e] at h1
      rw [List.range'_succ, List.flatMap_cons, List.append_assoc] at h1 ⊢
      obtain ⟨f2, hf2, h2⟩ := tokens_run G B hB ((List.range' (i + 1) k).flatMap (rowTok G) ++ tail) i
        (G.n - (i + 1)) (i + 1) f1 o (by omega) (by omega) (by omega)
      obtain ⟨f3, I, J, h3⟩ := rows_run k (i + 1) f2 ((rowOut G i).reverse ++ o) (by omega) hk (by omega)
      refine ⟨f3, I, J, ?_⟩
      have := h1.trans (h2.trans h3)
      simpa [cNext, rowTok, rowOut, List.reverse_append, List.append_assoc] using this

end

/-! ## Drain and flush -/

theorem dr_pop (j : Fin 10) : ∀ (l : List Bool) (S : Fin 12 → List Bool), S ⟨j.val, by omega⟩ = l →
    Reach (.run (.dr j) S) (.run (nextDr j) (Function.update S ⟨j.val, by omega⟩ []))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, List.tail_nil, Option.some.injEq, Cfg.run.injEq]
    constructor <;> (try trivial) <;> (funext k; simp [P0])
  | b :: l, S, h => by
    refine Reach.trans (b := .run (.dr j) (Function.update S ⟨j.val, by omega⟩ l)) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq]
      constructor <;> (try trivial) <;> (funext k; simp [P0])
    · have := dr_pop j l (Function.update S ⟨j.val, by omega⟩ l) (by simp)
      simpa using this

theorem drain_from : ∀ (r : ℕ) (j : ℕ) (hj : j < 10), j + r = 9 → ∀ S : Fin 12 → List Bool,
    (∀ k : Fin 12, k.val < j → S k = []) →
    Reach (.run (.dr ⟨j, hj⟩) S) (.run .fl (fun k => if k.val < 10 then [] else S k))
  | r, j, hj, hr, S, hS => by
    refine Reach.trans (dr_pop ⟨j, hj⟩ _ S rfl) ?_
    by_cases h : j + 1 < 10
    · have e : nextDr ⟨j, hj⟩ = .dr ⟨j + 1, h⟩ := by simp [nextDr, h]
      rw [e]
      have := drain_from (r - 1) (j + 1) h (by omega) (Function.update S ⟨j, by omega⟩ []) (by
        intro k hk
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact hS k (by omega))
      convert this using 2
      funext k; by_cases hk : k.val < 10
      · simp [hk]
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]
    · have e : nextDr ⟨j, hj⟩ = .fl := by simp [nextDr, h]
      rw [e]
      convert Reach.refl _ using 2
      funext k; by_cases hk : k.val < 10
      · simp only [hk, if_true]
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact (hS k (by omega)).symm
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]

theorem flush : ∀ (o out : List Bool) (S : Fin 12 → List Bool), (∀ k : Fin 12, k.val < 10 → S k = []) →
    S 10 = o → S 11 = out →
    Reach (.run .fl S) (.done (Function.update (fun _ => []) 11 (o.reverse ++ out)))
  | [], out, S, h0, h7, h8 => by
    apply Reach.single
    simp only [step, popS, spec, h7, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
    funext k
    by_cases hk : k = 11
    · subst hk; simp [h8]
    · rw [Function.update_of_ne hk]
      by_cases hk7 : k = 10
      · subst hk7; simp [h7]
      · rw [Function.update_of_ne hk7]; exact h0 k (by fin_cases k <;> simp_all)
  | b :: o, out, S, h0, h7, h8 => by
    refine Reach.trans (b := .run .fl (fun k => P 11 [b] k ++ Function.update S 10 o k)) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, h7]
    · have := flush o (b :: out) (fun k => P 11 [b] k ++ Function.update S 10 o k)
        (fun k hk => by
          have h8' : k ≠ 11 := fun e => by subst e; simp at hk
          have h7' : k ≠ 10 := fun e => by subst e; simp at hk
          simp [P, h8', Function.update_of_ne h7', h0 k hk])
        (by simp [P]) (by simp [P, h8])
      simpa using this

theorem drain_all (S : Fin 12 → List Bool) (h8 : S 11 = []) :
    Reach (.run (.dr 0) S) (.done (Function.update (fun _ => []) 11 (S 10).reverse)) := by
  refine (drain_from 9 0 (by norm_num) (by norm_num) S (fun k hk => by simp at hk)).trans ?_
  have := flush (S 10) [] (fun k => if k.val < 10 then [] else S k) (fun k hk => by simp [hk])
    (by simp) (by simp [h8])
  simpa using this

/-! ## The table and the output as rows -/

theorem filter_range (u : ℕ) : ∀ n : ℕ,
    (List.range n).filter (fun j => decide (u < j)) = List.range' (u + 1) (n - (u + 1))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, filter_range u n]
    by_cases h : u < n
    · rw [show n + 1 - (u + 1) = (n - (u + 1)) + 1 by omega, List.range'_concat]
      simp [h] <;> omega
    · rw [show n + 1 - (u + 1) = 0 by omega, show n - (u + 1) = 0 by omega]
      simp [h]

theorem fin_filter_val (n : ℕ) (i : Fin n) :
    ((List.finRange n).filter (fun j => decide (i < j))).map Fin.val = List.range' (i.val + 1) (n - (i.val + 1)) := by
  rw [← filter_range, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  try (apply List.filter_congr; intro j _; simp [Fin.lt_def])

theorem flatMap_single {α β : Type} (f : α → β) : ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | a :: l => by simp [flatMap_single f l]

theorem flatMap_filter {α β : Type} (p : α → Bool) (g : α → List β) : ∀ l : List α,
    (l.filter p).flatMap g = l.flatMap (fun a => if p a then g a else [])
  | [] => rfl
  | a :: l => by
    by_cases h : p a = true
    · simp [List.filter_cons, h, flatMap_filter p g l]
    · simp [List.filter_cons, h, flatMap_filter p g l]

theorem range_fin (n : ℕ) : List.range' 0 n = (List.finRange n).map Fin.val := by
  rw [List.map_coe_finRange_eq_range, List.range_eq_range']

theorem table_eq (G : ReaderB.Graph) :
    (ReaderB.pairsLt G.n).flatMap (fun p => [G.adj p.1 p.2]) = (List.range' 0 G.n).flatMap (rowTok G) := by
  rw [ReaderB.pairsLt, List.flatMap_assoc, range_fin, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [List.flatMap_map, flatMap_single, rowTok, ← fin_filter_val, List.map_map]
  apply List.map_congr_left
  intro j _
  simp [adjN_val]

theorem enc_edge (a b : ℕ) : ReaderB.encCNF2 (edgeClauses a b) = edgeOut a.bits b.bits := by
  simp [ReaderB.encCNF2, edgeClauses, ReaderB.encLit, ReaderB.encNat, edgeOut, encB]

theorem out_eq (G : ReaderB.Graph) :
    ReaderB.encCNF2 (cnfOf G) = (List.range' 0 G.n).flatMap (rowOut G) := by
  have e1 : ∀ L : List (Fin G.n × Fin G.n), ReaderB.encCNF2 (L.flatMap fun p => edgeClauses p.1.val p.2.val) =
      L.flatMap fun p => edgeOut p.1.val.bits p.2.val.bits := by
    intro L
    rw [ReaderB.encCNF2, List.flatMap_assoc]
    apply List.flatMap_congr
    intro p _
    rw [← enc_edge]; rfl
  rw [cnfOf, e1, flatMap_filter, ReaderB.pairsLt, List.flatMap_assoc, range_fin, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [List.flatMap_map, rowOut, ← fin_filter_val, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp [eo, adjN_val]

/-! ## The whole run -/

theorem encNat_eq (m : ℕ) : ReaderB.encNat m = (m.bits.flatMap fun b => [b, b]) ++ [true, false] := rfl

/-- **The converter on a valid input.** -/
theorem run_valid (G : ReaderB.Graph) (k : ℕ) : ∃ t, Runs spec (init (ReaderB.encGraph G ++ ReaderB.encNat k))
    (.done (Function.update (fun _ => []) 11 (ReaderB.encCNF2 (cnfOf G) ++ ReaderB.encNat k))) t := by
  have e0 : ∀ w, init w = .run .h ![w, [], [], rep 0, [], [], [], [], [], [], [], []] := by
    intro w; simp only [init]; congr 1; funext k; fin_cases k <;> rfl
  rw [e0]
  have hw : ReaderB.encGraph G ++ ReaderB.encNat k = (G.n.bits.flatMap fun b => [b, b]) ++ true :: false ::
      ((List.range' 0 G.n).flatMap (rowTok G) ++ ReaderB.encNat k) := by
    simp [ReaderB.encGraph, encNat_eq, table_eq]
  rw [hw, out_eq]
  obtain ⟨f1, hf1, h1⟩ := header_run [] [] [] [] [] [] [] G.n.bits
    ((List.range' 0 G.n).flatMap (rowTok G) ++ ReaderB.encNat k) [] [] 0
  have h2 := rv_run ((List.range' 0 G.n).flatMap (rowTok G) ++ ReaderB.encNat k) (G.n.bits.reverse ++ [])
    [] (rep f1) [] [] [] [] [] [] (G.n.bits.reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse] at h1 h2
  by_cases hm : G.n = 0
  · have hb : G.n.bits = [] := by rw [hm]; rfl
    have hr : List.range' 0 G.n = [] := by simp [hm]
    rw [hb] at h1 h2 ⊢
    rw [hr] at h1 h2 ⊢
    simp only [List.flatMap_nil, List.nil_append, List.reverse_nil] at h1 h2 ⊢
    have h3 : Reach (.run .z0 ![ReaderB.encNat k, [], [], rep f1, [], [], [], [], [], [], [], []])
        (.run .ck ![ReaderB.encNat k, [], [], rep f1, [], [], [], [], [], [], [], []]) := by cq
    have h4 := ck_run [] [] (rep f1) [] [] [] [] [] [] [] (ReaderB.encNat k) []
    have h5 := drain_all ![[], [], [], rep f1, [], [], [], [], [], [], (ReaderB.encNat k).reverse ++ [], []] rfl
    obtain ⟨t, ht⟩ := h1.trans (h2.trans (h3.trans (h4.trans h5)))
    exact ⟨t, by simpa using ht⟩
  · have hpos : 0 < G.n := by omega
    obtain ⟨c, cs, hc⟩ : ∃ c cs, G.n.bits = c :: cs := by
      rcases h : G.n.bits with _ | ⟨c, cs⟩
      · have := Nat.size_pos.2 hpos; rw [← Nat.size_eq_bits_len, h] at this; simp at this
      · exact ⟨c, cs, rfl⟩
    have hB : (G.n.bits.reverse).length = G.n.bits.length := by simp
    have h3 : Reach (.run .z0 ![(List.range' 0 G.n).flatMap (rowTok G) ++ ReaderB.encNat k, G.n.bits.reverse, [],
        rep f1, [], [], [], G.n.bits, [], [], [], []])
        (.run (.jF true) ![(List.range' 0 G.n).flatMap (rowTok G) ++ ReaderB.encNat k, G.n.bits.reverse, [],
        rep f1, (0 : ℕ).bits, (0 : ℕ).bits, [], G.n.bits, [], [], [], []]) := by
      rw [hc]; cq
    obtain ⟨f2, I, J, h4⟩ := rows_run G G.n.bits.reverse hB (ReaderB.encNat k) G.n 0 f1 [] (by omega) hpos
      (by simp at hf1 ⊢; omega)
    have h5 := ck_run G.n.bits.reverse [] (rep f2) I J [] G.n.bits [] [] [] (ReaderB.encNat k)
      (((List.range' 0 G.n).flatMap (rowOut G)).reverse ++ [])
    have h6 := drain_all ![[], G.n.bits.reverse, [], rep f2, I, J, [], G.n.bits, [], [],
      (ReaderB.encNat k).reverse ++ (((List.range' 0 G.n).flatMap (rowOut G)).reverse ++ []), []] rfl
    obtain ⟨t, ht⟩ := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    exact ⟨t, by simpa using ht⟩

end MinUncut2CNF

#print axioms MinUncut2CNF.run_valid
