import Closure.MaxCutAP2RunB

/-!
# O155 reader A, pass 2 on a valid input: rows, drain, the whole run (`run_valid`)

On `MaxCutAP1.p1Out G` the pass-2 machine halts with `ReaderA.encSGraph (MaxCutAConv.toS G)` on its output stack
and every other stack empty. Phase lemmas: `ConvAP2RunA.lean` (refill, counters), `ConvAP2RunB.lean` (header,
tokens of a row).
-/

open StackMachine OAI OAI.OptimalMaxCut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutAP2

theorem finRange_drop_val (n k : ℕ) :
    ((List.finRange n).drop k).map Fin.val = List.range' k ((List.finRange n).drop k).length := by
  rw [List.map_drop, List.map_coe_finRange_eq_range, List.range_eq_range', List.drop_range']
  simp

theorem finRange_drop_cons {n : ℕ} (u : Fin n) :
    (List.finRange n).drop u.val = u :: (List.finRange n).drop (u.val + 1) := by
  rw [List.drop_eq_getElem_cons (by simp)]; simp

section
variable (G : Graph) (B : List Bool) (hB : B.length = G.vertices.bits.length) (hb : 1 ≤ B.length)
include hB hb

/-- Row start: increment `I` unless first row, clear `J`, copy `I` to `J`. -/
theorem rowstart_run (rest : List Bool) (u : Fin G.vertices) (fst : Bool) (I J : List Bool)
    (hI : (fst = true ∧ u.val = 0 ∧ I = []) ∨ (fst = false ∧ 1 ≤ u.val ∧ I = (u.val - 1).bits))
    (F : ℕ) (hF : 2 * B.length + 2 ≤ F) (o : List Bool) :
    ∃ f1, F ≤ f1 + 2 * B.length + 2 ∧
      Reach (.run (go (.rs fst)) ![rest, B, [], rep F, I, J, [], o, []])
        (.run .dx ![rest, B, [], rep f1, u.val.bits, u.val.bits, [], o, []]) := by
  have hu : u.val.bits.length ≤ B.length := hB ▸ bits_len_le (le_of_lt u.isLt)
  rcases hI with ⟨rfl, hu0, rfl⟩ | ⟨rfl, hu1, rfl⟩
  · have e : u.val.bits = [] := by rw [hu0]; rfl
    refine ⟨F - (([] : List Bool).length + 1), by simp; omega, ?_⟩
    have := copy_run rest B [] o [] J [] F (by simp; omega)
    rw [e]; exact this
  · have hv : (u.val - 1).bits.length ≤ B.length := hB ▸ bits_len_le (by have := u.isLt; omega)
    obtain ⟨f', hf', h1⟩ := incI_run rest B [] J o [] (u.val - 1).bits 0 F (by omega)
    have e : StackMachines.incL (u.val - 1).bits = u.val.bits := by
      rw [← StackMachines.bits_succ, Nat.sub_add_cancel hu1]
    simp only [List.replicate_zero, List.nil_append, e] at h1
    have h2 := copy_run rest B [] o [] J u.val.bits f' (by omega)
    exact ⟨f' - (u.val.bits.length + 1), by omega, h1.trans h2⟩

theorem row_run (rest : List Bool) (u : Fin G.vertices) (fst : Bool) (I J : List Bool)
    (hI : (fst = true ∧ u.val = 0 ∧ I = []) ∨ (fst = false ∧ 1 ≤ u.val ∧ I = (u.val - 1).bits))
    (f : ℕ) (o : List Bool) :
    ∃ f', Reach (.run (.rk fst) ![false :: ((((List.finRange G.vertices).drop u.val).map (G.adj u)).flatMap
        MaxCutAP1.eqw ++ rest), B, [], rep f, I, J, [], o, []])
      (.run (.rk false) ![rest, B, [], rep f', u.val.bits, G.vertices.bits, [],
        (rowEdges G u ((List.finRange G.vertices).drop (u.val + 1))).reverse ++ o, []]) := by
  have hu : u.val.bits.length ≤ B.length := hB ▸ bits_len_le (le_of_lt u.isLt)
  have e0 : false :: ((((List.finRange G.vertices).drop u.val).map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest) =
      false :: true :: G.adj u u ::
        (((((List.finRange G.vertices).drop (u.val + 1))).map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest) := by
    rw [finRange_drop_cons]; simp [MaxCutAP1.eqw]
  rw [e0]
  generalize hX : (((((List.finRange G.vertices).drop (u.val + 1))).map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest) = X
  have h0 : Reach (.run (.rk fst) ![false :: true :: G.adj u u :: X, B, [], rep f, I, J, [], o, []])
      (.run (go (.rs fst)) ![G.adj u u :: X, B, [], rep (f + 3 * B.length + 3 * B.length), I, J, [], o, []]) := by
    refine Reach.trans (b := .run (.r1 (.mk fst)) ![true :: G.adj u u :: X, B, [], rep f, I, J, [], o, []])
      (by cz) ?_
    refine (refill (.mk fst) _ _ _ _ _ _ _ _).trans ?_
    refine Reach.trans (b := .run (.r1 (.rs fst)) ![G.adj u u :: X, B, [], rep (f + 3 * B.length), I, J, [], o, []])
      (by cz) ?_
    exact refill (.rs fst) _ _ _ _ _ _ _ _
  obtain ⟨f1, hf1, h1⟩ := rowstart_run G B hB hb (G.adj u u :: X) u fst I J hI
    (f + 3 * B.length + 3 * B.length) (by omega) o
  have h2 : Reach (.run .dx ![G.adj u u :: X, B, [], rep f1, u.val.bits, u.val.bits, [], o, []])
      (.run .jF ![X, B, [], rep (f1 + 3 * B.length), u.val.bits, u.val.bits, [], o, []]) :=
    Reach.trans (b := .run (.r1 .ij) ![X, B, [], rep f1, u.val.bits, u.val.bits, [], o, []]) (by cz)
      (refill .ij _ _ _ _ _ _ _ _)
  obtain ⟨f2, hf2, h3⟩ := incJ_run X B [] u.val.bits o [] u.val.bits 0 (f1 + 3 * B.length) (by omega)
  simp only [List.replicate_zero, List.nil_append, ← StackMachines.bits_succ] at h3
  have hlen : ((List.finRange G.vertices).drop (u.val + 1)).length = G.vertices - (u.val + 1) := by simp
  obtain ⟨f3, h4⟩ := tokens_run G B hB hb rest u ((List.finRange G.vertices).drop (u.val + 1)) (u.val + 1) f2 o
    (finRange_drop_val _ _) (by have := u.isLt; omega)
  rw [show u.val + 1 + ((List.finRange G.vertices).drop (u.val + 1)).length = G.vertices by
    have := u.isLt; omega, hX] at h4
  exact ⟨f3, h0.trans (h1.trans (h2.trans (h3.trans h4)))⟩

theorem rows_run (rest : List Bool) : ∀ (us : List (Fin G.vertices)) (i : ℕ) (fst : Bool) (I J : List Bool) (f : ℕ)
    (o : List Bool), us.map Fin.val = List.range' i us.length → i + us.length = G.vertices →
    ((fst = true ∧ i = 0 ∧ I = []) ∨ (fst = false ∧ 1 ≤ i ∧ I = (i - 1).bits)) →
    ∃ fst' f' I' J', Reach (.run (.rk fst) ![MaxCutAP1.emitRows i (us.map (MaxCutAP1.rowOf G.adj)) ++ rest, B, [],
        rep f, I, J, [], o, []])
      (.run (.rk fst') ![rest, B, [], rep f', I', J', [],
        (us.flatMap fun u => rowEdges G u ((List.finRange G.vertices).drop (u.val + 1))).reverse ++ o, []])
  | [], i, fst, I, J, f, o, _, _, _ => ⟨fst, f, I, J, by simpa [MaxCutAP1.emitRows] using Reach.refl _⟩
  | u :: us, i, fst, I, J, f, o, hus, hi, hI => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hus
    obtain ⟨hui, hus⟩ := hus
    subst hui
    obtain ⟨f1, h1⟩ := row_run G B hB hb (MaxCutAP1.emitRows (u.val + 1) (us.map (MaxCutAP1.rowOf G.adj)) ++ rest)
      u fst I J hI f o
    obtain ⟨fst', f', I', J', h2⟩ := rows_run rest us (u.val + 1) false u.val.bits G.vertices.bits f1
      ((rowEdges G u ((List.finRange G.vertices).drop (u.val + 1))).reverse ++ o) hus (by simp at hi; omega)
      (Or.inr ⟨rfl, by omega, by simp⟩)
    refine ⟨fst', f', I', J', ?_⟩
    have e : MaxCutAP1.emitRows u.val ((u :: us).map (MaxCutAP1.rowOf G.adj)) ++ rest =
        false :: ((((List.finRange G.vertices).drop u.val).map (G.adj u)).flatMap MaxCutAP1.eqw ++
          (MaxCutAP1.emitRows (u.val + 1) (us.map (MaxCutAP1.rowOf G.adj)) ++ rest)) := by
      simp [MaxCutAP1.emitRows, MaxCutAP1.rowOf, List.map_drop]
    rw [e]
    refine h1.trans ?_
    convert h2 using 3
    simp

end

/-! ## Drain and flush -/

theorem dr_pop (j : Fin 7) : ∀ (l : List Bool) (S : Fin 9 → List Bool), S ⟨j.val, by omega⟩ = l →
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

theorem drain_from : ∀ (r : ℕ) (j : ℕ) (hj : j < 7), j + r = 6 → ∀ S : Fin 9 → List Bool,
    (∀ k : Fin 9, k.val < j → S k = []) →
    Reach (.run (.dr ⟨j, hj⟩) S) (.run .fl (fun k => if k.val < 7 then [] else S k))
  | r, j, hj, hr, S, hS => by
    refine Reach.trans (dr_pop ⟨j, hj⟩ _ S rfl) ?_
    by_cases h : j + 1 < 7
    · have e : nextDr ⟨j, hj⟩ = .dr ⟨j + 1, h⟩ := by simp [nextDr, h]
      rw [e]
      have := drain_from (r - 1) (j + 1) h (by omega) (Function.update S ⟨j, by omega⟩ []) (by
        intro k hk
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact hS k (by omega))
      convert this using 2
      funext k; by_cases hk : k.val < 7
      · simp [hk]
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]
    · have e : nextDr ⟨j, hj⟩ = .fl := by simp [nextDr, h]
      rw [e]
      convert Reach.refl _ using 2
      funext k; by_cases hk : k.val < 7
      · simp only [hk, if_true]
        by_cases hk' : k.val = j
        · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
        · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact (hS k (by omega)).symm
      · have : k ≠ ⟨j, by omega⟩ := fun e => by rw [e] at hk; simp at hk; omega
        simp [hk, Function.update_of_ne this]

theorem flush : ∀ (o out : List Bool) (S : Fin 9 → List Bool), (∀ k : Fin 9, k.val < 7 → S k = []) →
    S 7 = o → S 8 = out →
    Reach (.run .fl S) (.done (Function.update (fun _ => []) 8 (o.reverse ++ out)))
  | [], out, S, h0, h7, h8 => by
    apply Reach.single
    simp only [step, popS, spec, h7, List.head?_nil, Option.some.injEq, Cfg.done.injEq]
    funext k
    by_cases hk : k = 8
    · subst hk; simp [h8]
    · rw [Function.update_of_ne hk]
      by_cases hk7 : k = 7
      · subst hk7; simp [h7]
      · rw [Function.update_of_ne hk7]; exact h0 k (by fin_cases k <;> simp_all)
  | b :: o, out, S, h0, h7, h8 => by
    refine Reach.trans (b := .run .fl (fun k => P 8 [b] k ++ Function.update S 7 o k)) ?_ ?_
    · apply Reach.single
      simp [step, popS, spec, h7]
    · have := flush o (b :: out) (fun k => P 8 [b] k ++ Function.update S 7 o k)
        (fun k hk => by
          have h8' : k ≠ 8 := fun e => by subst e; simp at hk
          have h7' : k ≠ 7 := fun e => by subst e; simp at hk
          simp [P, h8', Function.update_of_ne h7', h0 k hk])
        (by simp [P]) (by simp [P, h8])
      simpa using this

theorem drain_all (S : Fin 9 → List Bool) (h8 : S 8 = []) :
    Reach (.run (.dr 0) S) (.done (Function.update (fun _ => []) 8 (S 7).reverse)) := by
  refine (drain_from 6 0 (by norm_num) (by norm_num) S (fun k hk => by simp at hk)).trans ?_
  have := flush (S 7) [] (fun k => if k.val < 7 then [] else S k) (fun k hk => by simp [hk])
    (by simp) (by simp [h8])
  simpa using this

/-! ## The edge list -/

theorem flatMap_filter {α β : Type} (p : α → Bool) (g : α → List β) : ∀ l : List α,
    (l.filter p).flatMap g = l.flatMap (fun a => if p a then g a else [])
  | [] => rfl
  | a :: l => by
    by_cases h : p a = true
    · simp [List.filter_cons, h, flatMap_filter p g l]
    · simp [List.filter_cons, h, flatMap_filter p g l]

theorem row_eq (G : Graph) (u : Fin G.vertices) :
    (List.finRange G.vertices).flatMap (fun v => if (decide (u < v) && G.adj u v) then edgeOut u.val v.val else []) =
      rowEdges G u ((List.finRange G.vertices).drop (u.val + 1)) := by
  conv_lhs => rw [← List.take_append_drop (u.val + 1) (List.finRange G.vertices)]
  rw [List.flatMap_append]
  have h1 : ((List.finRange G.vertices).take (u.val + 1)).flatMap
      (fun v => if (decide (u < v) && G.adj u v) then edgeOut u.val v.val else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro v hv
    have : v.val ∈ ((List.finRange G.vertices).take (u.val + 1)).map Fin.val := List.mem_map_of_mem hv
    rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, List.mem_range] at this
    have : ¬ u < v := fun h => by have : u.val < v.val := h; omega
    simp [this]
  rw [h1, List.nil_append, rowEdges]
  apply List.flatMap_congr
  intro v hv
  have : v.val ∈ ((List.finRange G.vertices).drop (u.val + 1)).map Fin.val := List.mem_map_of_mem hv
  rw [finRange_drop_val, List.mem_range'_1] at this
  have : u < v := by show u.val < v.val; omega
  simp [this]

theorem edges_eq (G : Graph) :
    (List.finRange G.vertices).flatMap (fun u => rowEdges G u ((List.finRange G.vertices).drop (u.val + 1))) =
      (MaxCutAConv.edgesOf G).flatMap (fun e => true :: (ReaderA.encNat e.1 ++ ReaderA.encNat e.2)) := by
  rw [MaxCutAConv.edgesOf, List.flatMap_map, MaxCutAConv.edgePairs, flatMap_filter]
  show _ = ((List.finRange G.vertices).flatMap fun a => (List.finRange G.vertices).map (Prod.mk a)).flatMap _
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro u _
  rw [List.flatMap_map, ← row_eq]
  rfl

/-! ## The whole run -/

theorem encB_eq (n : ℕ) : MaxCutAP1.encB n.bits = ReaderA.encNat n := rfl

/-- **Pass 2 on a valid input.** -/
theorem run_valid (G : Graph) : ∃ t, Runs spec (init (MaxCutAP1.p1Out G))
    (.done (Function.update (fun _ => []) 8 (ReaderA.encSGraph (MaxCutAConv.toS G)))) t := by
  have e0 : ∀ w, init w = .run .h ![w, [], [], rep 0, [], [], [], [], []] := by
    intro w; simp only [init]; congr 1; funext k; fin_cases k <;> rfl
  rw [e0]
  have hgoal : ReaderA.encSGraph (MaxCutAConv.toS G) = MaxCutAP1.encB G.vertices.bits ++
      ((MaxCutAConv.edgesOf G).flatMap (fun e => true :: (ReaderA.encNat e.1 ++ ReaderA.encNat e.2)) ++ [false]) := by
    simp [ReaderA.encSGraph, MaxCutAConv.toS, ReaderA.encList, encB_eq]
  rw [hgoal]
  by_cases hm : G.vertices = 0
  · have hnil : List.finRange G.vertices = [] := List.eq_nil_of_length_eq_zero (by simp [hm])
    have hw : MaxCutAP1.p1Out G = MaxCutAP1.encB G.vertices.bits ++ [] := by
      simp [MaxCutAP1.p1Out, hnil, MaxCutAP1.emitRows, hm]
    have hE : MaxCutAConv.edgesOf G = [] := by
      simp only [MaxCutAConv.edgesOf, MaxCutAConv.edgePairs, hnil]; rfl
    rw [hw, hE]
    obtain ⟨f', h1⟩ := header_run [] [] [] [] G.vertices.bits [] [] [] 0
    have h2 : Reach (.run (.rk true) ![[], G.vertices.bits.reverse ++ [], [], rep f', [], [], [],
        (MaxCutAP1.encB G.vertices.bits).reverse ++ [], []])
        (.run (.dr 0) ![[], G.vertices.bits.reverse ++ [], [], rep f', [], [], [],
        false :: ((MaxCutAP1.encB G.vertices.bits).reverse ++ []), []]) := by cz
    have h3 := drain_all ![[], G.vertices.bits.reverse ++ [], [], rep f', [], [], [],
        false :: ((MaxCutAP1.encB G.vertices.bits).reverse ++ []), []] rfl
    obtain ⟨t, ht⟩ := h1.trans (h2.trans h3)
    refine ⟨t, ?_⟩
    convert ht using 3
    simp
  · have hw : MaxCutAP1.p1Out G = MaxCutAP1.encB G.vertices.bits ++
        (MaxCutAP1.emitRows 0 ((List.finRange G.vertices).map (MaxCutAP1.rowOf G.adj)) ++ [false]) := by
      rw [MaxCutAP1.p1Out, if_neg hm]
    rw [hw]
    obtain ⟨f', h1⟩ := header_run [] [] [] [] G.vertices.bits
      (MaxCutAP1.emitRows 0 ((List.finRange G.vertices).map (MaxCutAP1.rowOf G.adj)) ++ [false]) [] [] 0
    have hB : (G.vertices.bits.reverse ++ []).length = G.vertices.bits.length := by simp
    have hb : 1 ≤ (G.vertices.bits.reverse ++ []).length := by
      rw [hB, Nat.size_eq_bits_len]; exact Nat.size_pos.2 (by omega)
    obtain ⟨fst', f2, I', J', h2⟩ := rows_run G _ hB hb [false] (List.finRange G.vertices) 0 true [] [] f'
      ((MaxCutAP1.encB G.vertices.bits).reverse ++ [])
      (by rw [List.map_coe_finRange_eq_range, List.range_eq_range']; simp)
      (by simp) (Or.inl ⟨rfl, rfl, rfl⟩)
    generalize hO : ((List.finRange G.vertices).flatMap fun u => rowEdges G u ((List.finRange G.vertices).drop
      (u.val + 1))).reverse ++ ((MaxCutAP1.encB G.vertices.bits).reverse ++ []) = O at h2
    generalize hBB : G.vertices.bits.reverse ++ [] = B at h2 h1
    have h3 : Reach (.run (.rk fst') ![[false], B, [], rep f2, I', J', [], O, []])
        (.run (.dr 0) ![[], B, [], rep (f2 + 3 * B.length), I', J', [], false :: O, []]) := by
      refine Reach.trans (b := .run (.r1 (.mk fst')) ![[], B, [], rep f2, I', J', [], O, []]) (by cz) ?_
      refine (refill (.mk fst') _ _ _ _ _ _ _ _).trans ?_
      cz
    have h4 := drain_all ![[], B, [], rep (f2 + 3 * B.length), I', J', [], false :: O, []] rfl
    obtain ⟨t, ht⟩ := h1.trans (h2.trans (h3.trans h4))
    refine ⟨t, ?_⟩
    convert ht using 3
    simp [← hO, edges_eq]

end MaxCutAP2

#print axioms MaxCutAP2.run_valid
