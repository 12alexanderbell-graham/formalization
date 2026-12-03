import Readings.threemachine
import ComparatorChallenges.ThreeMachine

/-!
# Closure of the `threemachine` readings against `OAI.ThreeMachine` (run 2026-12-03T0228Z, target O)

Frozen statement: `OAI.ThreeMachine.main_theorem : ReleaseTheorem` (one multitape `Machine`, input
`encodeInput G deadline`, output on tape 0, `Produces` within `C * (L + 2) ^ 150020`, `CorrectOutput`).

## Audit of the frozen statement (Part 1, Part 4): no weakness found
* `produces_unique`: the output of `Produces` is unique (halting is deterministic, `run` freezes after
  halting, bit symbols `1, 2` are never the blank `0 = default`, so `ListBlank.mk (out.map bitSymbol)`
  determines `out`). The `∃ out` is not a loophole; the left part of tape 0 and the other tapes are
  unconstrained, which is harmless.
* `correct_none_spec`, `correct_none_decodes`: `CorrectOutput G none out` forces `out` to decode
  (uniquely: `encodeAnswer_some_inj`, `slots_injective`) to a feasible `τ` whose makespan
  (`univ.sup τ`) is at most the makespan of every feasible schedule: really minimum makespan.
* `correct_some_spec`: `CorrectOutput G (some T) out` decides exactly (`out = [false] ↔` infeasible)
  and every schedule the output decodes to is feasible by `T`.
* `encodeInput_length_ge`, `encodeInput_length_le`: `n + 2m ≤ L ≤ 1 + (n + 2m + 3)(2 size(n+m) + 1)`
  (`m` = number of listed edges). The frozen code lists the vertex set `1..n` explicitly, so `L` is
  `Θ((n + m) log(n + m))`, the binary length of an explicit listing of `V` and `E`; the bound
  `C (L+2)^150020` is comparable to the paper's. (Any bound must allow `L ≥ n`: the output lists `n` slots.)
* Inputs: `1 ≤ n` (paper: nonempty job set), `G.acyclic` (paper's hypothesis; excludes self-loops),
  `1 ≤ T ≤ n` for a given deadline (paper's valid deadline); duplicate edges are allowed in the list
  and only lengthen `L` (inputs beyond the paper's, never fewer).
* Non-vacuity: `example_correct_none` (one job), `example_infeasible`, `example_not_some`
  (four independent jobs, deadline 1: `[false]` is the only correct output).

## Reader A (Mathlib `TM2ComputableInPolyTime` / `TM2ComputableInTime`, own encoding)
Reader A's input code is `n` in binary followed by the edges, without the vertex list, so on the
edgeless graph with `n = 2^k` the input has length `2k+4` (`4k+8` with the deadline) while every
correct output lists `n` slots (length `≥ 2n`). A TM2 machine pushes at most `maxPush tm` symbols
per step (`tm2_output_len`), so no polynomial or `C (L+2)^150020` bound is possible.
* `reading_main_optimization`: (b) gap proved, `gap_A_main_optimization` (the reading is false).
* `reading_main_decision`: (b) gap proved, `gap_A_main_decision` (false; deadline `T = n` feasible).
* `reading_main_time_bound`: (b) gap proved, `gap_A_main_time_bound` (both conjuncts false, the
  decision conjunct also by `gap_A_main_time_bound_dec`).
* `reading_decision_in_P`: (c) open. Bool output, so the length argument does not apply. Not implied
  by the frozen theorem even with a TM2 simulation: translating Reader A's code to the frozen code is
  exponential (`encodeInput_length_ge`: frozen `L ≥ n`, Reader A's `L = O((m+1) log n)`). Missing
  facts: (1) the scheduling decision in time polynomial in `(m+1) log n` (reduce isolated jobs: they
  only need `3T ≥ n` beside a schedule of the `≤ 2m` non-isolated jobs, which needs a deadline
  argument the paper does not state), (2) a frozen-`Machine` → `FinTM2` simulation with polynomial
  overhead (absent from Mathlib). Not covered by any frozen statement; a strengthening the scope
  document does not disclose (it speaks of the paper's binary input length).

## Reader B (own multitape `MTM`, own encoding without the vertex list)
* `readingOptimization`: closed modulo the named Prop `SimB_opt` (`closure_B_readingOptimization`,
  from `OAI.ThreeMachine.main_theorem`). Everything combinatorial is proved: `toInst` (Reader B's
  edges as a frozen `Instance`), `toInst_acyclic`, `lift_feasible`, `restrict_feasible`, `lift_min`
  (frozen `CorrectOutput none` gives Reader B's `IsMinSchedule`). `SimB_opt` is the missing
  simulation: a Reader B machine parsing Reader B's code, re-encoding it to `encodeInput`, running
  the frozen machine and copying its answer, re-coded, to tape 1 (no time bound needed).
* `readingDecision`: closed modulo the named Prop `SimB_dec` (`closure_B_readingDecision`).
* `readingRunningTime`: (b) gap proved, `gap_B_readingRunningTime` (false): a Reader B machine writes
  at most one cell of tape 1 per step (`write_count`, `output_len_le`), outputs are unique
  (`computes_unique`), and on the edgeless graph with `n = 2^j` the input has length `2j+6`
  (`B_encDAG_len`) while the output has length `≥ 2n` (`B_encSched_len`).
* `readingDecisionInP`: (c) open, for the reason given for Reader A's `reading_decision_in_P`
  (compact input code, so not implied by the frozen theorem; plus a frozen → `MTM` simulation with
  polynomial overhead and recognition of valid codes). Undisclosed strengthening, no frozen statement.

## Reader C (Mathlib TM2, encodings universally quantified over all injective codes)
The readings must hold for EVERY injective `encIn`, `encOut`. With `encInC` (unary code of an
injection into `ℕ`) and the injective output code `encOutC` of length `≥ 2^(|encIn I_j|)` on the
`j+1`-job edgeless instance `I_j`, no polynomial-time TM2 machine exists (`tm2_gap`).
* `reading_thm_1_1_optimization`: (b) gap proved, `gap_C_thm_1_1_optimization` (false).
* `reading_thm_1_1_decision`: (b) gap proved, `gap_C_thm_1_1_decision` (false).
* `reading_time_bound_optimization`: (b) gap proved, `gap_C_time_bound_optimization` (false).
* `reading_time_bound_decision`: (b) gap proved, `gap_C_time_bound_decision` (false).
* `reading_decision_in_P`: (c) open. Bool output; false as stated as well (an adversarial bijective
  `encIn` makes the feasible set an undecidable set of words), but the proof needs a countability
  argument for `FinTM2` machines (not in Mathlib). Not covered by any frozen statement.
-/

namespace ClosureThreeMachine

open OAI.ThreeMachine

/-! ## Part 1. Audit of the frozen statement -/

theorem default_fin (g : ℕ) : (default : Fin (g + 3)) = 0 := rfl

theorem bitSymbol_ne_default {g : ℕ} (b : Bool) : bitSymbol (g := g) b ≠ default := by
  cases b <;> simp [bitSymbol, Fin.ext_iff]

theorem bitSymbol_injective {g : ℕ} : Function.Injective (bitSymbol (g := g)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitSymbol, Fin.ext_iff]

theorem run_succ {k q g : ℕ} (M : Machine k q g) (w : List Bool) (t : ℕ) :
    M.run w (t + 1) = (M.step (M.run w t)).getD (M.run w t) :=
  Function.iterate_succ_apply' _ _ _

theorem run_halted {k q g : ℕ} (M : Machine k q g) (w : List Bool) (t : ℕ)
    (h : M.step (M.run w t) = none) (s : ℕ) : M.run w (t + s) = M.run w t := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc, run_succ, ih, h]; rfl

theorem listBlank_bits_inj {g : ℕ} {a b : List Bool}
    (h : Turing.ListBlank.mk (a.map (bitSymbol (g := g))) = Turing.ListBlank.mk (b.map bitSymbol)) :
    a = b := by
  have key : ∀ i, (a.map (bitSymbol (g := g))).getI i = (b.map bitSymbol).getI i := fun i => by
    have := congrArg (fun L => Turing.ListBlank.nth L i) h
    simpa [Turing.ListBlank.nth_mk] using this
  have hab : ∀ (a b : List Bool), (∀ i, (a.map (bitSymbol (g := g))).getI i =
      (b.map bitSymbol).getI i) → a.length ≤ b.length := by
    intro a b hk
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hk b.length
    rw [List.getI_eq_getElem _ (by simpa using hlt), List.getI_eq_default _ (by simp)] at h1
    simp only [List.getElem_map] at h1
    exact bitSymbol_ne_default _ h1
  have hlen : a.length = b.length :=
    le_antisymm (hab a b key) (hab b a fun i => (key i).symm)
  apply List.ext_getElem hlen
  intro i h1 h2
  have := key i
  rw [List.getI_eq_getElem _ (by simpa using h1), List.getI_eq_getElem _ (by simpa using h2)]
    at this
  simpa using bitSymbol_injective (by simpa using this)

/-- The produced output is unique: halting is deterministic and the output word is read off
tape 0 up to the first blank (bit symbols are never blank). So the existential `∃ out` of the
frozen statement is not a loophole: the machine's single halting configuration determines it. -/
theorem produces_unique {k q g : ℕ} (M : Machine k q g) (w o₁ o₂ : List Bool) (T₁ T₂ : ℕ)
    (h₁ : M.Produces w o₁ T₁) (h₂ : M.Produces w o₂ T₂) : o₁ = o₂ := by
  obtain ⟨t₁, -, hs₁, ho₁⟩ := h₁
  obtain ⟨t₂, -, hs₂, ho₂⟩ := h₂
  have hr : M.run w t₁ = M.run w t₂ := by
    rcases le_total t₁ t₂ with h | h
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h; exact (run_halted M w t₁ hs₁ s).symm
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h; exact run_halted M w t₂ hs₂ s
  rw [hr] at ho₁
  exact listBlank_bits_inj (ho₁.symm.trans ho₂)

/-! ### The output code determines the schedule -/

theorem rep_true_false_inj : ∀ (a b : ℕ) (u v : List Bool),
    List.replicate a true ++ false :: u = List.replicate b true ++ false :: v → a = b ∧ u = v
  | 0, 0, u, v, h => by simpa using h
  | 0, b + 1, u, v, h => by simp [List.replicate_succ] at h
  | a + 1, 0, u, v, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, u, v, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := rep_true_false_inj a b u v h
      exact ⟨by omega, h2⟩

theorem encodeNat_prefix (x y : ℕ) (r s : List Bool)
    (h : encodeNat x ++ r = encodeNat y ++ s) : x = y ∧ r = s := by
  simp only [encodeNat, List.append_assoc, List.cons_append] at h
  obtain ⟨hl, h2⟩ := rep_true_false_inj _ _ _ _ h
  obtain ⟨hb, hr⟩ := List.append_inj h2 hl
  refine ⟨?_, hr⟩
  have := congrArg Computability.decodeNat hb
  simpa using this

theorem flatMap_encodeNat_prefix : ∀ (xs ys : List ℕ) (r s : List Bool),
    xs.length = ys.length → xs.flatMap encodeNat ++ r = ys.flatMap encodeNat ++ s →
      xs = ys ∧ r = s
  | [], [], r, s, _, h => by simpa using h
  | x :: xs, y :: ys, r, s, hl, h => by
      change (encodeNat x ++ xs.flatMap encodeNat) ++ r =
        (encodeNat y ++ ys.flatMap encodeNat) ++ s at h
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := encodeNat_prefix _ _ _ _ h
      obtain ⟨rfl, h''⟩ := flatMap_encodeNat_prefix xs ys r s (by simpa using hl) h'
      exact ⟨rfl, h''⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

theorem encodeAnswer_some_inj (l₁ l₂ : List ℕ)
    (h : encodeAnswer (some l₁) = encodeAnswer (some l₂)) : l₁ = l₂ := by
  simp only [encodeAnswer, encodeList, List.cons.injEq, true_and] at h
  obtain ⟨hl, h'⟩ := encodeNat_prefix _ _ _ _ h
  have := flatMap_encodeNat_prefix l₁ l₂ [] [] hl (by simpa using h')
  exact this.1

theorem encodeAnswer_none_ne_some (l : List ℕ) : encodeAnswer none ≠ encodeAnswer (some l) := by
  simp [encodeAnswer]

theorem slots_injective {n : ℕ} : Function.Injective (slots (n := n)) :=
  List.ofFn_injective

/-- `CorrectOutput G none` really demands a schedule of minimum makespan (makespan = largest
slot used): the output decodes to a feasible `τ` whose makespan is at most that of every feasible
schedule. -/
theorem correct_none_spec {n : ℕ} (G : Instance n) (out : List Bool)
    (h : CorrectOutput G none out) :
    ∃ τ : Fin n → ℕ, (∃ T, Feasible G T τ) ∧ out = encodeAnswer (some (slots τ)) ∧
      ∀ τ' : Fin n → ℕ, (∃ T', Feasible G T' τ') →
        Finset.univ.sup τ ≤ Finset.univ.sup τ' := by
  obtain ⟨T, τ, hF, hmin, rfl⟩ := h
  refine ⟨τ, ⟨T, hF⟩, rfl, ?_⟩
  rintro τ' ⟨T', hF'⟩
  have hF'' : Feasible G (Finset.univ.sup τ') τ' :=
    ⟨fun v => ⟨(hF'.1 v).1, Finset.le_sup (f := τ') (Finset.mem_univ v)⟩, hF'.2.1, hF'.2.2⟩
  have := hmin _ _ hF''
  exact le_trans (Finset.sup_le fun v _ => (hF.1 v).2) this

/-- Any output accepted by `CorrectOutput G none` decodes to exactly one schedule, and that
schedule is feasible and optimal. -/
theorem correct_none_decodes {n : ℕ} (G : Instance n) (out : List Bool)
    (h : CorrectOutput G none out) (τ' : Fin n → ℕ)
    (hτ' : out = encodeAnswer (some (slots τ'))) :
    (∃ T, Feasible G T τ') ∧ ∀ σ : Fin n → ℕ, (∃ T', Feasible G T' σ) →
        Finset.univ.sup τ' ≤ Finset.univ.sup σ := by
  obtain ⟨τ, hF, hout, hmin⟩ := correct_none_spec G out h
  have : τ = τ' := slots_injective (encodeAnswer_some_inj _ _ (hout.symm.trans hτ'))
  subst this
  exact ⟨hF, hmin⟩

/-- `CorrectOutput G (some T)` decides feasibility exactly, and any schedule the output decodes
to is feasible by the deadline. -/
theorem correct_some_spec {n : ℕ} (G : Instance n) (T : ℕ) (out : List Bool)
    (h : CorrectOutput G (some T) out) :
    (out = encodeAnswer none ↔ ¬ ∃ τ, Feasible G T τ) ∧
      ∀ τ' : Fin n → ℕ, out = encodeAnswer (some (slots τ')) → Feasible G T τ' := by
  rcases h with ⟨hout, hno⟩ | ⟨τ, hF, hout⟩
  · subst hout
    exact ⟨⟨fun _ => hno, fun _ => rfl⟩, fun τ' h => absurd h (encodeAnswer_none_ne_some _)⟩
  · subst hout
    refine ⟨⟨fun h => absurd h.symm (encodeAnswer_none_ne_some _), fun h => absurd ⟨τ, hF⟩ h⟩, ?_⟩
    intro τ' h
    rwa [← slots_injective (encodeAnswer_some_inj _ _ h)]

/-! ### Input length: comparable to the binary length of an explicit listing of `V` and `E` -/

theorem encodePosNum_length (p : PosNum) :
    (Computability.encodePosNum p).length = p.natSize := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
  | bit1 p ih => simp [Computability.encodePosNum, PosNum.natSize, ih]

theorem compEncodeNat_length (x : ℕ) : (Computability.encodeNat x).length = Nat.size x := by
  have h1 : ∀ m : Num, (Computability.encodeNum m).length = m.natSize := by
    intro m; cases m with
    | zero => rfl
    | pos p => exact encodePosNum_length p
  rw [Computability.encodeNat, h1, Num.natSize_to_nat, Num.to_of_nat]

theorem encodeNat_length (x : ℕ) : (encodeNat x).length = 2 * Nat.size x + 1 := by
  simp [encodeNat, compEncodeNat_length]; omega

theorem flatMap_length_ge (xs : List ℕ) : xs.length ≤ (xs.flatMap encodeNat).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change _ ≤ (encodeNat x ++ xs.flatMap encodeNat).length
      rw [List.length_append, encodeNat_length, List.length_cons]; omega

theorem flatMap_length_le (xs : List ℕ) (N : ℕ) (hN : ∀ x ∈ xs, x ≤ N) :
    (xs.flatMap encodeNat).length ≤ xs.length * (2 * Nat.size N + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change (encodeNat x ++ xs.flatMap encodeNat).length ≤ _
      rw [List.length_append, encodeNat_length]
      have h1 := Nat.size_le_size (hN x (by simp))
      have h2 := ih fun y hy => hN y (by simp [hy])
      simp only [List.length_cons]
      nlinarith

theorem edges_flat (n : ℕ) (E : List (Fin n × Fin n)) :
    E.flatMap (fun (e : Fin n × Fin n) => encodeNat (e.1.val + 1) ++ encodeNat (e.2.val + 1)) =
      (E.flatMap fun e => [e.1.val + 1, e.2.val + 1]).flatMap encodeNat := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      show encodeNat (e.1.val + 1) ++ encodeNat (e.2.val + 1) ++ E.flatMap
          (fun (e : Fin n × Fin n) => encodeNat (e.1.val + 1) ++ encodeNat (e.2.val + 1)) =
        ([e.1.val + 1, e.2.val + 1] ++ E.flatMap fun (e : Fin n × Fin n) => [e.1.val + 1, e.2.val + 1]).flatMap
          encodeNat
      rw [ih, List.flatMap_append]
      simp

theorem flat_len (n : ℕ) (E : List (Fin n × Fin n)) :
    (E.flatMap fun e => [e.1.val + 1, e.2.val + 1]).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
      show ([e.1.val + 1, e.2.val + 1] ++ E.flatMap fun (e : Fin n × Fin n) => [e.1.val + 1, e.2.val + 1]).length = _
      rw [List.length_append, ih]
      simp only [List.length_cons, List.length_nil]; omega

theorem flat_bound (n : ℕ) (E : List (Fin n × Fin n)) :
    ∀ x ∈ (E.flatMap fun e => [e.1.val + 1, e.2.val + 1]), x ≤ n := by
  intro x hx
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨e, -, rfl | rfl⟩ := hx <;> omega

/-- Lower bound: the frozen input length counts every vertex and every edge. -/
theorem encodeInput_length_ge {n : ℕ} (G : Instance n) (d : Option ℕ) :
    n + 2 * G.edges.length ≤ (encodeInput G d).length := by
  have h1 := flatMap_length_ge ((List.range n).map (· + 1))
  have h2 := flatMap_length_ge (G.edges.flatMap fun e => [e.1.val + 1, e.2.val + 1])
  rw [flat_len] at h2
  simp only [encodeInput, encodeList, List.length_append, edges_flat] at *
  simp only [List.length_map, List.length_range] at h1
  omega

/-- Upper bound: `L ≤ 1 + (n + 2m + 3)(2 ⌈log₂(n + m + 1)⌉ + 1)`, i.e. `O((n + m) log (n + m))`,
the binary length of an explicit listing of `V = {1..n}` and of the `m` edges. -/
theorem encodeInput_length_le {n : ℕ} (G : Instance n) (d : Option ℕ)
    (hd : ∀ T ∈ d, T ≤ n) :
    (encodeInput G d).length ≤
      1 + (n + 2 * G.edges.length + 3) * (2 * Nat.size (n + G.edges.length) + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, m = G.edges.length := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * Nat.size (n + m) + 1 := ⟨_, rfl⟩
  rw [← hm, ← hS]
  have hsz : ∀ x, x ≤ n + m → (encodeNat x).length ≤ S := fun x hx => by
    rw [encodeNat_length, hS]; have := Nat.size_le_size hx; omega
  have h1 := flatMap_length_le ((List.range n).map (· + 1)) (n + m) (by
    intro x hx; simp only [List.mem_map, List.mem_range] at hx; omega)
  have h2 := flatMap_length_le (G.edges.flatMap fun e => [e.1.val + 1, e.2.val + 1]) (n + m)
    (fun x hx => le_trans (flat_bound n G.edges x hx) (by omega))
  rw [flat_len, ← hm, ← hS] at h2
  rw [← hS] at h1
  simp only [List.length_map, List.length_range] at h1
  have hn := hsz n (by omega)
  have hm' := hsz m (by omega)
  have hdl : (match d with | none => [false] | some T => true :: encodeNat T).length ≤ 1 + S := by
    cases d with
    | none => simp
    | some T =>
        have := hsz T (by have := hd T rfl; omega)
        simp; omega
  have hL : (encodeInput G d).length =
      (match d with | none => [false] | some T => true :: encodeNat T).length +
      ((encodeNat n).length + (((List.range n).map (· + 1)).flatMap encodeNat).length) +
      ((encodeNat m).length +
        ((G.edges.flatMap fun e => [e.1.val + 1, e.2.val + 1]).flatMap encodeNat).length) := by
    simp only [encodeInput, encodeList, List.length_append, edges_flat, List.length_map,
      List.length_range, hm] <;> rfl
  rw [hL]
  nlinarith



/-! ## Part 2. TM2 output-length bound and the gaps of readers A and C -/

section TM2

open Turing

/-- Number of `push` instructions on the longest branch of a TM2 statement. -/
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      refine le_trans (ih _ _) ?_
      by_cases h : k = k'
      · (subst h; simp [pushes]) <;> omega
      · simp [Function.update, h, pushes]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      refine le_trans (ih _ _) ?_
      by_cases h : k = k'
      · (subst h; simp [pushes]) <;> omega
      · simp [Function.update, h, pushes]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact le_trans (ih₂ v S) (by omega)
      · exact le_trans (ih₁ v S) (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The largest number of pushes one step of the machine can perform. -/
noncomputable def maxPush (tm : FinTM2) : ℕ :=
  @Finset.sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) fun l => pushes (tm.m l)

theorem step_len (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      refine le_trans (stepAux_len _ _ _ _) (Nat.add_le_add_left ?_ _)
      exact @Finset.le_sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pushes (tm.m l)) l
        (@Finset.mem_univ _ tm.ΛFin l)

theorem iter_len (tm : FinTM2) (c₀ : tm.Cfg) (k : tm.K) : ∀ (s : ℕ) (c : tm.Cfg),
    (flip bind tm.step)^[s] (some c₀) = some c →
      (c.stk k).length ≤ (c₀.stk k).length + maxPush tm * s
  | 0, c, h => by
      simp only [Function.iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | s + 1, c, h => by
      rw [Function.iterate_succ_apply'] at h
      cases h' : (flip bind tm.step)^[s] (some c₀) with
      | none => rw [h'] at h; simp [flip, Option.bind] at h
      | some c₁ =>
          rw [h'] at h
          have h1 := iter_len tm c₀ k s c₁ h'
          have h2 := step_len tm c₁ c h k
          rw [Nat.mul_succ]; omega

theorem initList_len (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split
  · rename_i h; subst h; simp
  · simp

theorem haltList_stk (tm : FinTM2) (l : List (tm.Γ tm.k₁)) : (haltList tm l).stk tm.k₁ = l := by
  simp [haltList]

/-- A TM2 machine that outputs `l'` on input `l` within `m` steps has `|l'| ≤ |l| + K·m`, where
`K` is the largest number of pushes in one statement of the machine. -/
theorem tm2_output_len (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime tm l (some l') m) : l'.length ≤ l.length + maxPush tm * m := by
  obtain ⟨⟨s, hs⟩, hsm⟩ := h
  change _ = some (haltList tm l') at hs
  have h1 := iter_len tm (initList tm l) tm.k₁ s _ hs
  rw [haltList_stk] at h1
  have h2 := initList_len tm l tm.k₁
  have h3 : maxPush tm * s ≤ maxPush tm * m := Nat.mul_le_mul_left _ hsm
  omega

theorem computable_out_len {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : TM2ComputableInTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + maxPush h.tm * h.time (ea a).length := by
  have := tm2_output_len h.tm _ _ _ (h.outputsFun a)
  simpa using this

end TM2

section Growth

open Polynomial

theorem eval_le_nat (p : ℕ[X]) (x : ℕ) (hx : 1 ≤ x) : p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range (x := 1), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by simp at hi; omega))

theorem eval_mono_nat (p : ℕ[X]) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem poly_lt_two_pow (p : ℕ[X]) : ∃ N, ∀ x ≥ N, p.eval x < 2 ^ x := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt p.natDegree (by norm_num : (1 : ℝ) < 2)
  have hev := (tendsto_order.1 hlim).2 (1 / ((p.eval 1 : ℕ) + 1 : ℝ)) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N 1, fun x hx => ?_⟩
  have h1 := hN x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hb := eval_le_nat p x hx1
  have h2 : ((p.eval 1 : ℕ) : ℝ) * (x : ℝ) ^ p.natDegree < 2 ^ x := by
    have hpos : (0 : ℝ) < 2 ^ x := by positivity
    rw [div_lt_div_iff₀ hpos (by positivity)] at h1
    nlinarith [pow_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) p.natDegree]
  have h3 : p.eval 1 * x ^ p.natDegree < 2 ^ x := by exact_mod_cast h2
  omega

/-- The common gap argument: a machine whose time is polynomially bounded cannot produce outputs
of length `≥ 2^x` from inputs of length `≤ u x + v`, for arbitrarily large `x`. -/
theorem tm2_gap {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : Turing.TM2ComputableInTime ea eb f) (p : ℕ[X]) (hp : ∀ L, h.time L ≤ p.eval L)
    (u v : ℕ)
    (hbig : ∀ N, ∃ x ≥ N, ∃ a, (ea a).length ≤ u * x + v ∧ 2 ^ x ≤ (eb (f a)).length) :
    False := by
  obtain ⟨N, hN⟩ := poly_lt_two_pow (C u * X + C v + C (maxPush h.tm) * p.comp (C u * X + C v))
  obtain ⟨x, hx, a, hin, hout⟩ := hbig N
  have h1 := computable_out_len h a
  have h2 := hp (ea a).length
  have h3 := eval_mono_nat p hin
  have h4 := hN x hx
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp] at h4
  have h5 : maxPush h.tm * h.time (ea a).length ≤ maxPush h.tm * p.eval (u * x + v) :=
    Nat.mul_le_mul_left _ (le_trans h2 h3)
  omega

theorem gap_of_poly {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : Turing.TM2ComputableInPolyTime ea eb f) (u v : ℕ)
    (hbig : ∀ N, ∃ x ≥ N, ∃ a, (ea a).length ≤ u * x + v ∧ 2 ^ x ≤ (eb (f a)).length) :
    False :=
  tm2_gap h.toTM2ComputableInTime h.time (fun _ => le_rfl) u v hbig

theorem gap_of_explicit {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : Turing.TM2ComputableInTime ea eb f) (c d : ℕ) (hc : ∀ L, h.time L ≤ c * (L + 2) ^ d)
    (u v : ℕ)
    (hbig : ∀ N, ∃ x ≥ N, ∃ a, (ea a).length ≤ u * x + v ∧ 2 ^ x ≤ (eb (f a)).length) :
    False :=
  tm2_gap h (C c * (X + C 2) ^ d) (fun L => by
    rw [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_C]; exact hc L) u v hbig

end Growth

/-! ### Reader A: the input code omits the vertex list, so `L = O(log n)` on edgeless graphs,
while every output lists `n` slots. -/

section ReaderAGap

open ReaderA

theorem flatTrue_len (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      change ([true, b] ++ l.flatMap fun b => [true, b]).length = _
      rw [List.length_append, ih]; simp; omega

theorem A_encNat_len (m : ℕ) : (encNat m).length = 2 * Nat.size m + 2 := by
  simp only [encNat, List.length_append, flatTrue_len, compEncodeNat_length]; rfl

theorem A_encNats_len (l : List ℕ) : 2 * l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
      change _ ≤ (encNat x ++ l.flatMap encNat).length
      rw [List.length_append, A_encNat_len]
      have : 2 * l.length ≤ (l.flatMap encNat).length := ih
      simp only [List.length_cons]; omega

theorem A_valid_edgeless (n : ℕ) (hn : 1 ≤ n) : (OptInput.mk n []).Valid := by
  refine ⟨hn, by simp, fun v h => ?_⟩
  cases h with
  | single h => simp at h
  | tail _ h => simp at h

def A_inst (k : ℕ) : {I : OptInput // I.Valid} :=
  ⟨⟨2 ^ k, []⟩, A_valid_edgeless _ (Nat.one_le_two_pow)⟩

theorem A_inst_len (k : ℕ) : (encOpt (A_inst k)).length = 2 * k + 4 := by
  simp [encOpt, A_inst, encNats, flatEdges, A_encNat_len, Nat.size_pow] <;> ring

/-- Reader A's optimization reading is false. -/
theorem gap_A_main_optimization : ¬ (type_of% @ReaderA.reading_main_optimization) := by
  rintro ⟨f, hf, ⟨h⟩⟩
  refine gap_of_poly h 2 4 fun N => ⟨N, le_rfl, A_inst N, (A_inst_len N).le, ?_⟩
  have hl : (f (A_inst N)).length = 2 ^ N := (hf (A_inst N)).1.1
  have := A_encNats_len (f (A_inst N))
  rw [hl] at this
  simp only [encSched]
  omega

def A_dec (k : ℕ) : {I : DecInput // I.Valid} :=
  ⟨⟨⟨2 ^ k, []⟩, 2 ^ k⟩, A_valid_edgeless _ Nat.one_le_two_pow, Nat.one_le_two_pow, le_rfl⟩

theorem A_dec_len (k : ℕ) : (encDec (A_dec k)).length = 4 * k + 8 := by
  simp [encDec, A_dec, encNats, flatEdges, A_encNat_len, Nat.size_pow] <;> ring

theorem A_dec_feasible (k : ℕ) : ∃ s, IsFeasibleWithDeadline (A_dec k).1 s := by
  refine ⟨(List.range (2 ^ k)).map (· + 1), ⟨by simp [A_dec], by simp, fun t => ?_, by simp [A_dec]⟩,
    fun x hx => ?_⟩
  · have hnd : ((List.range (2 ^ k)).map (· + 1)).Nodup :=
      (List.nodup_range).map (fun a b h => by simpa using h)
    exact le_trans (List.nodup_iff_count_le_one.1 hnd t) (by norm_num)
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp [A_dec]; omega

theorem A_dec_out (g : {I : DecInput // I.Valid} → Option (List ℕ))
    (hg1 : ∀ I, (g I = none ↔ ¬ ∃ s, IsFeasibleWithDeadline I.1 s))
    (hg2 : ∀ I s, g I = some s → IsFeasibleWithDeadline I.1 s) (k : ℕ) :
    2 ^ k ≤ (encAnswer (g (A_dec k))).length := by
  cases hgk : g (A_dec k) with
  | none => exact absurd ((hg1 _).1 hgk) (not_not.2 (A_dec_feasible k))
  | some s =>
      have hl : s.length = 2 ^ k := (hg2 _ _ hgk).1.1
      have := A_encNats_len s
      rw [hl] at this
      simp only [encAnswer, encSched, List.length_cons]
      omega

/-- Reader A's decision reading is false. -/
theorem gap_A_main_decision : ¬ (type_of% @ReaderA.reading_main_decision) := by
  rintro ⟨g, hg1, hg2, ⟨h⟩⟩
  exact gap_of_poly h 4 8 fun N =>
    ⟨N, le_rfl, A_dec N, (A_dec_len N).le, A_dec_out g hg1 hg2 N⟩

/-- Reader A's explicit running-time reading is false (already its optimization conjunct). -/
theorem gap_A_main_time_bound : ¬ (type_of% @ReaderA.reading_main_time_bound) := by
  rintro ⟨⟨f, hf, M, c, hc⟩, -⟩
  refine gap_of_explicit M c 150020 hc 2 4 fun N => ⟨N, le_rfl, A_inst N, (A_inst_len N).le, ?_⟩
  have hl : (f (A_inst N)).length = 2 ^ N := (hf (A_inst N)).1.1
  have := A_encNats_len (f (A_inst N))
  rw [hl] at this
  simp only [encSched]
  omega

/-- The decision conjunct of reader A's time-bound reading is false as well. -/
theorem gap_A_main_time_bound_dec : ¬ (∃ g : {I : DecInput // I.Valid} → Option (List ℕ),
      (∀ I, (g I = none ↔ ¬ ∃ s, IsFeasibleWithDeadline I.1 s)) ∧
      (∀ I s, g I = some s → IsFeasibleWithDeadline I.1 s) ∧
      ∃ M : Turing.TM2ComputableInTime encDec encAnswer g, BoundedByExplicit M.time) := by
  rintro ⟨g, hg1, hg2, M, c, hc⟩
  exact gap_of_explicit M c 150020 hc 4 8 fun N =>
    ⟨N, le_rfl, A_dec N, (A_dec_len N).le, A_dec_out g hg1 hg2 N⟩

end ReaderAGap

/-! ### Reader C: the encodings are universally quantified (any injective codes), so an
injective output code of exponential length refutes every time-bounded reading. -/

section ReaderCGap

open ReaderC

def instToSigma (I : Inst) : Σ n : ℕ, Finset (Fin n × Fin n) × ℕ := ⟨I.n, I.E, I.T⟩

theorem instToSigma_inj : Function.Injective instToSigma := by
  rintro ⟨n, E, T⟩ ⟨n', E', T'⟩ h
  simp only [instToSigma, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  have h' := eq_of_heq h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

instance : Countable Inst := instToSigma_inj.countable

theorem exists_codeC : ∃ c : ValidInstances → ℕ, Function.Injective c :=
  Countable.exists_injective_nat _

noncomputable def codeC : ValidInstances → ℕ := Classical.choose exists_codeC

theorem codeC_inj : Function.Injective codeC := Classical.choose_spec exists_codeC

def C_inst (j : ℕ) : ValidInstances :=
  ⟨⟨j + 1, ∅, j + 1⟩, Nat.succ_le_succ (Nat.zero_le j), fun v h => by
    cases h with
    | single h => simp at h
    | tail _ h => simp at h, Nat.succ_le_succ (Nat.zero_le j), le_rfl⟩

noncomputable def eC (j : ℕ) : ℕ := codeC (C_inst j)

theorem eC_big (N : ℕ) : ∃ j, N ≤ eC j := by
  have hinj : Function.Injective eC := fun a b h => by
    have := congrArg (fun I : ValidInstances => I.1.n) (codeC_inj h)
    simpa [C_inst] using this
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := (Set.infinite_range_of_injective hinj).exists_gt N
  exact ⟨j, hy.le⟩

noncomputable def encInC (I : ValidInstances) : List Bool := List.replicate (codeC I) true

theorem encInC_inj : Function.Injective encInC := fun a b h => by
  have := congrArg List.length h
  simp only [encInC, List.length_replicate] at this
  exact codeC_inj this

noncomputable def encOutC (l : List ℕ) : List Bool :=
  List.replicate (Nat.pair (2 ^ eC (l.length - 1)) (Encodable.encode l)) true

theorem encOutC_inj : Function.Injective encOutC := fun a b h => by
  have := congrArg List.length h
  simp only [encOutC, List.length_replicate] at this
  exact Encodable.encode_injective (Nat.pair_eq_pair.1 this).2

theorem encOutC_len (l : List ℕ) : 2 ^ eC (l.length - 1) ≤ (encOutC l).length := by
  simp only [encOutC, List.length_replicate]; exact Nat.left_le_pair _ _

noncomputable def encOutCO : Option (List ℕ) → List Bool
  | none => []
  | some l => true :: encOutC l

theorem encOutCO_inj : Function.Injective encOutCO := by
  intro a b h
  cases a <;> cases b <;> simp_all [encOutCO]
  exact encOutC_inj h

theorem C_feasible (j : ℕ) : FeasibleByDeadline (C_inst j).1 := by
  refine ⟨fun v => v.val + 1, ⟨fun v => by simp, fun t => ?_, fun p hp => by
    first
      | exact absurd hp (Finset.notMem_empty p)
      | exact absurd hp (Finset.not_mem_empty p)⟩, fun v => ?_⟩
  · refine le_trans (Finset.card_le_one.2 fun a ha b hb => ?_) (by norm_num)
    simp only [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  · have := v.isLt; simp [C_inst] at this ⊢; omega

theorem C_opt_out (f : ValidInstances → List ℕ)
    (hf : ∀ I : ValidInstances, ∃ τ : Fin I.1.n → ℕ, List.ofFn τ = f I ∧ IsMinMakespan I.1 τ)
    (N : ℕ) : ∃ x ≥ N, ∃ a, (encInC a).length ≤ 1 * x + 0 ∧ 2 ^ x ≤ (encOutC (f a)).length := by
  obtain ⟨j, hj⟩ := eC_big N
  refine ⟨eC j, hj, C_inst j, by simp [encInC, eC], ?_⟩
  obtain ⟨τ, hτ, -⟩ := hf (C_inst j)
  have := encOutC_len (f (C_inst j))
  rw [← hτ] at this ⊢
  rw [List.length_ofFn] at this
  exact this

theorem C_dec_out (f : ValidInstances → Option (List ℕ))
    (hf1 : ∀ I : ValidInstances, f I = none ↔ ¬ FeasibleByDeadline I.1)
    (hf2 : ∀ (I : ValidInstances) (l : List ℕ), f I = some l →
        ∃ τ : Fin I.1.n → ℕ, List.ofFn τ = l ∧ IsSchedule I.1 τ ∧ ∀ v, τ v ≤ I.1.T)
    (N : ℕ) : ∃ x ≥ N, ∃ a, (encInC a).length ≤ 1 * x + 0 ∧ 2 ^ x ≤ (encOutCO (f a)).length := by
  obtain ⟨j, hj⟩ := eC_big N
  refine ⟨eC j, hj, C_inst j, by simp [encInC, eC], ?_⟩
  cases hfj : f (C_inst j) with
  | none => exact absurd ((hf1 _).1 hfj) (not_not.2 (C_feasible j))
  | some l =>
      obtain ⟨τ, hτ, -⟩ := hf2 _ _ hfj
      have := encOutC_len l
      rw [← hτ, List.length_ofFn] at this
      simp only [encOutCO, List.length_cons, ← hτ]
      have h' : 2 ^ eC j ≤ (encOutC (List.ofFn τ)).length := this
      omega

theorem gap_C_thm_1_1_optimization : ¬ (type_of% @ReaderC.reading_thm_1_1_optimization) := by
  intro H
  obtain ⟨f, hf, ⟨h⟩⟩ := H encInC encInC_inj encOutC encOutC_inj
  exact gap_of_poly h 1 0 (C_opt_out f hf)

theorem gap_C_thm_1_1_decision : ¬ (type_of% @ReaderC.reading_thm_1_1_decision) := by
  intro H
  obtain ⟨f, hf1, hf2, ⟨h⟩⟩ := H encInC encInC_inj encOutCO encOutCO_inj
  exact gap_of_poly h 1 0 (C_dec_out f hf1 hf2)

theorem gap_C_time_bound_optimization :
    ¬ (type_of% @ReaderC.reading_time_bound_optimization) := by
  intro H
  obtain ⟨f, hf, h, c, hc⟩ := H encInC encInC_inj encOutC encOutC_inj
  exact gap_of_explicit h c 150020 hc 1 0 (C_opt_out f hf)

theorem gap_C_time_bound_decision : ¬ (type_of% @ReaderC.reading_time_bound_decision) := by
  intro H
  obtain ⟨f, hf1, hf2, h, c, hc⟩ := H encInC encInC_inj encOutCO encOutCO_inj
  exact gap_of_explicit h c 150020 hc 1 0 (C_dec_out f hf1 hf2)

end ReaderCGap



/-! ## Part 3. Reader B -/

section ReaderBMachine

open ReaderB

/-! ### Reader B's machine writes at most one cell of tape 1 per step -/

theorem sym_ne_zero (m : ℕ) (b : Bool) : sym m b ≠ 0 := by
  cases b <;> simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

theorem sym_injective (m : ℕ) : Function.Injective (sym m) := by
  intro a b h
  cases a <;> cases b <;> simp_all [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

theorem write_count (M : MTM) (w : List Bool) : ∀ (t : ℕ) (c : Cfg M),
    stepN M (Cfg.init M w) t = some c → ∃ S : Finset ℤ, S.card ≤ t ∧ ∀ j ∉ S, c.tape 1 j = 0
  | 0, c, h => by
      simp only [stepN, Option.some.injEq] at h
      subst h
      refine ⟨∅, by simp, fun j _ => ?_⟩
      have h10 : (1 : Fin (M.k + 2)) ≠ 0 := by simp [Fin.ext_iff]
      simp [Cfg.init, h10]
  | t + 1, c, h => by
      simp only [stepN] at h
      cases h' : stepN M (Cfg.init M w) t with
      | none => rw [h'] at h; simp at h
      | some c₀ =>
          rw [h'] at h
          obtain ⟨S, hS, hS0⟩ := write_count M w t c₀ h'
          refine ⟨insert (c₀.head 1) S, le_trans (Finset.card_insert_le _ _) (by omega),
            fun j hj => ?_⟩
          rw [Finset.mem_insert, not_or] at hj
          simp only [Option.bind_some, Cfg.step] at h
          split at h
          · simp at h
          · simp only [Option.some.injEq] at h
            subst h
            simp only [Function.update, hj.1, dite_false]
            exact hS0 j hj.2

theorem output_len_le (M : MTM) (w out : List Bool) (t : ℕ) (h : Computes M w out t) :
    out.length ≤ t := by
  obtain ⟨c, hc, -, hout, -⟩ := h
  obtain ⟨S, hS, hS0⟩ := write_count M w t c hc
  have hsub : (Finset.range out.length).map ⟨fun i : ℕ => (i : ℤ), Nat.cast_injective⟩ ⊆ S := by
    intro j hj
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    by_contra hn
    exact sym_ne_zero _ _ ((hout i hi).symm.trans (hS0 _ hn))
  have := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_range] at this
  omega

theorem stepN_after_halt (M : MTM) (c₀ c : Cfg M) (t : ℕ) (h : stepN M c₀ t = some c)
    (hh : c.step = none) : ∀ s, stepN M c₀ (t + s + 1) = none
  | 0 => by simp [stepN, h, hh]
  | s + 1 => by
      have := stepN_after_halt M c₀ c t h hh s
      show (stepN M c₀ (t + s + 1)).bind Cfg.step = none
      rw [this]; rfl

theorem outputIs_unique {M : MTM} (c : Cfg M) (o₁ o₂ : List Bool) (h₁ : OutputIs c o₁)
    (h₂ : OutputIs c o₂) : o₁ = o₂ := by
  have hle : ∀ (a b : List Bool), OutputIs c a → OutputIs c b → a.length ≤ b.length := by
    intro a b ha hb
    by_contra hlt
    rw [not_le] at hlt
    exact sym_ne_zero _ _ ((ha.1 b.length hlt).symm.trans hb.2)
  apply List.ext_getElem (le_antisymm (hle _ _ h₁ h₂) (hle _ _ h₂ h₁))
  intro i hi1 hi2
  exact sym_injective _ ((h₁.1 i hi1).symm.trans (h₂.1 i hi2))

theorem computes_unique (M : MTM) (w o₁ o₂ : List Bool) (t₁ t₂ : ℕ) (h₁ : Computes M w o₁ t₁)
    (h₂ : Computes M w o₂ t₂) : o₁ = o₂ := by
  obtain ⟨c₁, hc₁, hs₁, ho₁⟩ := h₁
  obtain ⟨c₂, hc₂, hs₂, ho₂⟩ := h₂
  have ht : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [stepN_after_halt M _ c₁ t₁ hc₁ hs₁ s] at hc₂; cases hc₂
    · exact h
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [stepN_after_halt M _ c₂ t₂ hc₂ hs₂ s] at hc₁; cases hc₁
  subst ht
  rw [hc₁] at hc₂
  cases hc₂
  exact outputIs_unique _ _ _ ho₁ ho₂

/-! ### Reader B's input code omits the vertex list: `L = 2 log n + 6` on edgeless graphs -/

theorem B_encNat_len (m : ℕ) : (encNat m).length = 2 * Nat.size m + 2 := by
  have : ∀ l : List Bool, (l.flatMap fun b => [b, b]).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih =>
        change ([b, b] ++ l.flatMap fun b => [b, b]).length = _
        rw [List.length_append, ih]; simp; omega
  simp only [encNat, List.length_append, this, Nat.size_eq_bits_len]; rfl

theorem B_encSched_len (n : ℕ) (σ : ℕ → ℕ) : 2 * n ≤ (encSched n σ).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [encSched, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
      have : 2 ≤ ([n].flatMap fun i => encNat (σ (i + 1))).length := by
        simp [B_encNat_len]
      omega

theorem B_valid_edgeless (n : ℕ) (hn : 1 ≤ n) : ValidDAG n [] := by
  refine ⟨hn, by simp, fun v h => ?_⟩
  cases h with
  | single h => simp at h
  | tail _ h => simp at h

theorem B_encDAG_len (j : ℕ) : (encDAG (2 ^ j) []).length = 2 * j + 6 := by
  simp [encDAG, B_encNat_len, Nat.size_pow] <;> omega

theorem gapB_core (C d : ℕ) (hb : ∀ j, 2 * 2 ^ j ≤ C * (2 * j + 8) ^ d) : False := by
  open Polynomial in
  obtain ⟨N, hN⟩ := poly_lt_two_pow (Polynomial.C C * (Polynomial.C 2 * X + Polynomial.C 8) ^ d)
  have h1 := hN N le_rfl
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X] at h1
  have h2 := hb N
  omega

theorem gapB_general (d : ℕ) : ¬ ∃ (M₁ M₂ : MTM) (C : ℕ), OptCorrect M₁ ∧ DecCorrect M₂ ∧
    TimeBounded M₁ OptInputs C d ∧ TimeBounded M₂ DecInputs C d := by
  rintro ⟨M₁, M₂, C, hopt, -, htb, -⟩
  refine gapB_core C d fun j => ?_
  have hv := B_valid_edgeless (2 ^ j) Nat.one_le_two_pow
  obtain ⟨t₁, out₁, hc₁, τ, -, rfl⟩ := hopt _ _ hv
  obtain ⟨t₂, out₂, ht₂, hc₂⟩ := htb (encDAG (2 ^ j) []) ⟨_, _, hv, rfl⟩
  have he := computes_unique M₁ _ _ _ _ _ hc₁ hc₂
  have h1 := B_encSched_len (2 ^ j) τ
  have h2 := output_len_le M₁ _ _ _ hc₂
  rw [B_encDAG_len, show 2 * j + 6 + 2 = 2 * j + 8 by omega] at ht₂
  rw [← he] at h2
  omega

/-- Reader B's running-time reading is false: on the edgeless graph with `n = 2^j` its input has
length `2j + 6` while the output schedule has length `≥ 2n`, and the machine writes at most one
output cell per step. -/
theorem gap_B_readingRunningTime : ¬ (type_of% @ReaderB.readingRunningTime) :=
  gapB_general 150020

end ReaderBMachine

/-! ### Reader B, combinatorial bridge to the frozen definitions -/

section ReaderBBridge

open OAI.ThreeMachine

def toFin (n : ℕ) (e : ℕ × ℕ) : Option (Fin n × Fin n) :=
  if h : 1 ≤ e.1 ∧ e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.2 ≤ n then
    some (⟨e.1 - 1, by omega⟩, ⟨e.2 - 1, by omega⟩) else none

/-- Reader B's edge list on `{1..n}` as a frozen instance on `Fin n`. -/
def toInst (n : ℕ) (E : List (ℕ × ℕ)) : Instance n := ⟨E.filterMap (toFin n)⟩

/-- A frozen schedule `Fin n → ℕ` as Reader B's `ℕ → ℕ` (vertex `v` is `v - 1`). -/
def liftSched {n : ℕ} (τ : Fin n → ℕ) (v : ℕ) : ℕ :=
  if h : 1 ≤ v ∧ v ≤ n then τ ⟨v - 1, by omega⟩ else 0

theorem toInst_edge (n : ℕ) (E : List (ℕ × ℕ)) (u v : Fin n) :
    (toInst n E).edge u v → (u.val + 1, v.val + 1) ∈ E := by
  intro h
  simp only [Instance.edge, toInst, List.mem_filterMap] at h
  obtain ⟨e, he, hfe⟩ := h
  unfold toFin at hfe
  split at hfe
  · simp only [Option.some.injEq, Prod.mk.injEq] at hfe
    obtain ⟨rfl, rfl⟩ := hfe
    rename_i hh
    have : e = (e.1 - 1 + 1, e.2 - 1 + 1) := by ext <;> simp <;> omega
    rw [this] at he
    exact he
  · simp at hfe

theorem toInst_edge_of_mem (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ E)
    (hv : 1 ≤ e.1 ∧ e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.2 ≤ n) :
    (toInst n E).edge ⟨e.1 - 1, by omega⟩ ⟨e.2 - 1, by omega⟩ := by
  simp only [Instance.edge, toInst, List.mem_filterMap]
  exact ⟨e, he, by simp [toFin, hv]⟩

theorem toInst_acyclic (n : ℕ) (E : List (ℕ × ℕ)) (h : ReaderB.ValidDAG n E) :
    (toInst n E).acyclic := by
  have hl : ∀ a b, Relation.TransGen (toInst n E).edge a b →
      Relation.TransGen (fun x y => (x, y) ∈ E) (a.val + 1) (b.val + 1) := by
    intro a b hab
    induction hab with
    | single hab => exact .single (toInst_edge n E _ _ hab)
    | tail _ hab ih => exact ih.tail (toInst_edge n E _ _ hab)
  intro v hv
  exact h.2.2 (v.val + 1) (hl v v hv)

theorem liftSched_val {n : ℕ} (τ : Fin n → ℕ) (u : Fin n) : liftSched τ (u.val + 1) = τ u := by
  have h : 1 ≤ u.val + 1 ∧ u.val + 1 ≤ n := ⟨by omega, u.isLt⟩
  simp only [liftSched, h, and_self, dite_true]
  congr 1

/-- Frozen feasibility by `T` gives Reader B's schedule meeting `T`. -/
theorem lift_feasible {n : ℕ} (E : List (ℕ × ℕ)) (hE : ReaderB.ValidDAG n E) (T : ℕ)
    (τ : Fin n → ℕ) (hF : Feasible (toInst n E) T τ) :
    ReaderB.IsSchedule n E (liftSched τ) ∧ ReaderB.MeetsDeadline n T (liftSched τ) := by
  have key : ∀ v ∈ Finset.Icc 1 n, ∃ u : Fin n, v = u.val + 1 := fun v hv => by
    simp only [Finset.mem_Icc] at hv
    exact ⟨⟨v - 1, by omega⟩, by simp; omega⟩
  refine ⟨⟨fun v hv => ?_, fun t => ?_, fun e he => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨u, rfl⟩ := key v hv; rw [liftSched_val]; exact (hF.1 u).1
  · refine le_trans (Finset.card_le_card (t := ((Finset.univ : Finset (Fin n)).filter
        (fun u => τ u = t)).image (fun u : Fin n => u.val + 1)) ?_)
      (le_trans Finset.card_image_le (hF.2.1 t))
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨u, rfl⟩ := key v hv.1
    rw [liftSched_val] at hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hv.2, rfl⟩
  · have hv := hE.2.1 e he
    have := hF.2.2 _ _ (toInst_edge_of_mem n E e he hv)
    have h1 : e.1 = (e.1 - 1) + 1 := by omega
    have h2 : e.2 = (e.2 - 1) + 1 := by omega
    have e1 := liftSched_val τ ⟨e.1 - 1, by omega⟩
    have e2 := liftSched_val τ ⟨e.2 - 1, by omega⟩
    simp only at e1 e2
    rw [← h1] at e1; rw [← h2] at e2
    rw [e1, e2]; exact this
  · obtain ⟨u, rfl⟩ := key v hv; rw [liftSched_val]; exact (hF.1 u).2

/-- Reader B's schedule meeting `T` restricts to a frozen schedule feasible by `T`. -/
theorem restrict_feasible {n : ℕ} (E : List (ℕ × ℕ)) (T : ℕ) (σ : ℕ → ℕ)
    (hσ : ReaderB.IsSchedule n E σ) (hT : ReaderB.MeetsDeadline n T σ) :
    Feasible (toInst n E) T (fun u => σ (u.val + 1)) := by
  have hmem : ∀ u : Fin n, u.val + 1 ∈ Finset.Icc 1 n := fun u => by
    simp only [Finset.mem_Icc]; omega
  refine ⟨fun u => ⟨hσ.1 _ (hmem u), hT _ (hmem u)⟩, fun t => ?_, fun u v huv => ?_⟩
  · refine le_trans ?_ (hσ.2.1 t)
    rw [← Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h) :
      Function.Injective fun u : Fin n => u.val + 1)]
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact Finset.mem_filter.2 ⟨hmem u, hu⟩
  · exact hσ.2.2 _ (toInst_edge n E u v huv)

theorem lift_min {n : ℕ} (E : List (ℕ × ℕ)) (hE : ReaderB.ValidDAG n E) (T : ℕ) (τ : Fin n → ℕ)
    (hF : Feasible (toInst n E) T τ)
    (hmin : ∀ T' τ', Feasible (toInst n E) T' τ' → T ≤ T') :
    ReaderB.IsMinSchedule n E (liftSched τ) := by
  obtain ⟨hs, hm⟩ := lift_feasible E hE T τ hF
  refine ⟨hs, fun σ hσ => ?_⟩
  have h1 : ReaderB.makespan n (liftSched τ) ≤ T := Finset.sup_le fun v hv => hm v hv
  have h2 := hmin _ _ (restrict_feasible E (ReaderB.makespan n σ) σ hσ
    (fun v hv => Finset.le_sup (f := σ) hv))
  exact le_trans h1 h2

/-! ### Named missing simulation facts (reader B's machine model vs. the frozen one) -/

/-- Missing bridge, optimization: every frozen `Machine` is simulated by one of Reader B's
multitape machines which reads Reader B's input code, re-encodes it in the frozen code, runs the
frozen machine, and writes the frozen answer `encodeAnswer (some (slots τ))` back on tape 1 in Reader
B's schedule code. (A true simulation fact: parsing, re-encoding and copying are machine
constructions; not available in Mathlib or in this file.) -/
def SimB_opt : Prop :=
  ∀ (k q g : ℕ) (M : Machine k q g), ∃ M' : ReaderB.MTM,
    ∀ (n : ℕ) (E : List (ℕ × ℕ)) (τ : Fin n → ℕ) (T : ℕ), ReaderB.ValidDAG n E →
      M.Produces (encodeInput (toInst n E) none) (encodeAnswer (some (slots τ))) T →
        ∃ t, ReaderB.Computes M' (ReaderB.encDAG n E) (ReaderB.encSched n (liftSched τ)) t

/-- Missing bridge, decision: the same simulation for the deadline version. -/
def SimB_dec : Prop :=
  ∀ (k q g : ℕ) (M : Machine k q g), ∃ M' : ReaderB.MTM,
    ∀ (n : ℕ) (E : List (ℕ × ℕ)) (T : ℕ) (out : List Bool) (Tb : ℕ), ReaderB.ValidDec n E T →
      M.Produces (encodeInput (toInst n E) (some T)) out Tb →
        (out = encodeAnswer none → ∃ t, ReaderB.Computes M' (ReaderB.encDec n E T) [false] t) ∧
        ∀ τ : Fin n → ℕ, out = encodeAnswer (some (slots τ)) →
          ∃ t, ReaderB.Computes M' (ReaderB.encDec n E T)
            (true :: ReaderB.encSched n (liftSched τ)) t

theorem closure_B_readingOptimization (hsim : SimB_opt) :
    type_of% @ReaderB.readingOptimization := by
  obtain ⟨k, q, g, M, C, -, hM⟩ := main_theorem
  obtain ⟨M', hM'⟩ := hsim k q g M
  refine ⟨M', fun n E hv => ?_⟩
  obtain ⟨out, hcor, hprod⟩ := hM n (toInst n E) hv.1 (toInst_acyclic n E hv) none
    (fun T hT => by simp at hT)
  obtain ⟨T, τ, hF, hmin, rfl⟩ := hcor
  obtain ⟨t, ht⟩ := hM' n E τ _ hv hprod
  exact ⟨t, _, ht, liftSched τ, lift_min E hv T τ hF hmin, rfl⟩

theorem closure_B_readingDecision (hsim : SimB_dec) :
    type_of% @ReaderB.readingDecision := by
  obtain ⟨k, q, g, M, C, -, hM⟩ := main_theorem
  obtain ⟨M', hM'⟩ := hsim k q g M
  refine ⟨M', fun n E T hv => ?_⟩
  obtain ⟨out, hcor, hprod⟩ := hM n (toInst n E) hv.1.1 (toInst_acyclic n E hv.1) (some T)
    (fun T' hT' => by
      rw [Option.mem_def, Option.some_inj] at hT'
      subst hT'; exact hv.2)
  obtain ⟨hnone, hsome⟩ := hM' n E T out _ hv hprod
  rcases hcor with ⟨hout, hno⟩ | ⟨τ, hF, hout⟩
  · obtain ⟨t, ht⟩ := hnone hout
    refine ⟨t, _, ht, Or.inl ⟨rfl, ?_⟩⟩
    rintro ⟨σ, hσ, hT⟩
    exact hno ⟨_, restrict_feasible E T σ hσ hT⟩
  · obtain ⟨t, ht⟩ := hsome τ hout
    obtain ⟨hs, hm⟩ := lift_feasible E hv.1 T τ hF
    exact ⟨t, _, ht, Or.inr ⟨liftSched τ, hs, hm, rfl⟩⟩

end ReaderBBridge



/-! ## Part 4. Non-vacuity examples for the frozen `CorrectOutput` -/

section Examples

open OAI.ThreeMachine

/-- One job, no edges: the optimal answer `[τ(1)] = [1]` is a correct output. -/
theorem example_correct_none :
    CorrectOutput (⟨[]⟩ : Instance 1) none (encodeAnswer (some [1])) := by
  refine ⟨1, fun _ => 1, ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun t => ?_, fun u v h => by
    simp [Instance.edge] at h⟩, fun T' τ' hF => le_trans (hF.1 0).1 (hF.1 0).2, rfl⟩
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Four independent jobs cannot meet the deadline `1` (three machines): the only correct output
is `encodeAnswer none = [false]`. -/
theorem example_infeasible :
    CorrectOutput (⟨[]⟩ : Instance 4) (some 1) (encodeAnswer none) := by
  refine Or.inl ⟨rfl, ?_⟩
  rintro ⟨τ, hτ, hcap, -⟩
  have h1 : ∀ v, τ v = 1 := fun v => le_antisymm (hτ v).2 (hτ v).1
  have := hcap 1
  simp [h1] at this

theorem example_not_some (l : List ℕ) :
    ¬ CorrectOutput (⟨[]⟩ : Instance 4) (some 1) (encodeAnswer (some l)) := by
  rintro (⟨h, -⟩ | ⟨τ, hF, -⟩)
  · exact encodeAnswer_none_ne_some l h.symm
  · have h1 : ∀ v, τ v = 1 := fun v => le_antisymm (hF.1 v).2 (hF.1 v).1
    have := hF.2.1 1
    simp [h1] at this

end Examples

end ClosureThreeMachine

#print axioms ClosureThreeMachine.produces_unique
#print axioms ClosureThreeMachine.correct_none_spec
#print axioms ClosureThreeMachine.correct_none_decodes
#print axioms ClosureThreeMachine.correct_some_spec
#print axioms ClosureThreeMachine.encodeInput_length_ge
#print axioms ClosureThreeMachine.encodeInput_length_le
#print axioms ClosureThreeMachine.example_correct_none
#print axioms ClosureThreeMachine.example_infeasible
#print axioms ClosureThreeMachine.example_not_some
#print axioms ClosureThreeMachine.gap_A_main_optimization
#print axioms ClosureThreeMachine.gap_A_main_decision
#print axioms ClosureThreeMachine.gap_A_main_time_bound
#print axioms ClosureThreeMachine.gap_A_main_time_bound_dec
#print axioms ClosureThreeMachine.closure_B_readingOptimization
#print axioms ClosureThreeMachine.closure_B_readingDecision
#print axioms ClosureThreeMachine.gap_B_readingRunningTime
#print axioms ClosureThreeMachine.gap_C_thm_1_1_optimization
#print axioms ClosureThreeMachine.gap_C_thm_1_1_decision
#print axioms ClosureThreeMachine.gap_C_time_bound_optimization
#print axioms ClosureThreeMachine.gap_C_time_bound_decision
