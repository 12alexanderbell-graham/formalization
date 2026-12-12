import Closure.TriCore
import Readings.triremoval

/-!
# O93 closure, reader C (run 2026-12-12T0028Z)

Reader C encodes the process by a real-valued law on histories (lists of removed triangles) and states the
three claims with real `tsum`s over all histories. We show that for every nonnegative `g : ℕ → ℝ`,
`∑' hs, law n hs * g (leave n hs) = expectation n (fun G => g G.card)`, by comparing the history law with a
forward chain `evC` on reader C's edge sets (in `ENNReal`, where no summability is needed), whose image under
`gr` is the frozen `evolve`.
-/

namespace TriClosure

open OAI.SharpTerminalLeave ReaderC Finset Filter Topology

variable {n : ℕ}

/-! ## Edges of a vertex set -/

theorem mem_pairEdges {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ pairEdges n t ↔ a ≠ b ∧ a ∈ t ∧ b ∈ t := by
  simp only [pairEdges, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxy.ne, hx, hy⟩
    · exact ⟨hxy.ne', hy, hx⟩
  · rintro ⟨hab, ha, hb⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl⟩
    · exact ⟨b, a, ⟨⟨hb, ha⟩, h⟩, Sym2.eq_swap⟩

theorem not_isDiag_of_mem_pairEdges {t : Finset (Fin n)} {e : Sym2 (Fin n)} (he : e ∈ pairEdges n t) :
    ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff]
    exact (mem_pairEdges.1 he).1

theorem pairEdges_nonempty {t : Finset (Fin n)} (ht : t.card = 3) : (pairEdges n t).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < t.card)
  exact ⟨s(a, b), mem_pairEdges.2 ⟨hab, ha, hb⟩⟩

theorem mem_available_iff {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)} :
    t ∈ available n E ↔ t ∈ triangles (gr E) := by
  rw [mem_triangles_gr]
  simp only [available, mem_filter, mem_powersetCard, subset_univ, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha b hb hab
    exact h (mem_pairEdges.2 ⟨hab, ha, hb⟩)
  · intro h e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨hab, ha, hb⟩ := mem_pairEdges.1 he
      exact h a ha b hb hab

theorem card_sdiff_lt_of_available {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)}
    (ht : t ∈ available n E) : (E \ pairEdges n t).card < E.card := by
  simp only [available, mem_filter, mem_powersetCard] at ht
  apply Finset.card_lt_card
  obtain ⟨e, he⟩ := pairEdges_nonempty ht.1.2
  refine ⟨Finset.sdiff_subset, fun h => ?_⟩
  have := h (ht.2 he)
  exact (mem_sdiff.1 this).2 he

/-! ## Histories from an arbitrary start -/

def stateFrom (n : ℕ) (E : Finset (Sym2 (Fin n))) (hs : List (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  hs.foldl (fun E t => E \ pairEdges n t) E

noncomputable def pathFrom (n : ℕ) (E : Finset (Sym2 (Fin n))) (hs : List (Finset (Fin n))) : ℝ :=
  ∏ i : Fin hs.length, stepProb n (stateFrom n E (hs.take (i : ℕ))) (hs[i])

noncomputable def lawFrom (n : ℕ) (E : Finset (Sym2 (Fin n))) (hs : List (Finset (Fin n))) : ℝ :=
  if available n (stateFrom n E hs) = ∅ then pathFrom n E hs else 0

theorem law_eq_lawFrom (hs : List (Finset (Fin n))) : law n hs = lawFrom n (pairEdges n univ) hs := rfl

theorem state_eq_stateFrom (hs : List (Finset (Fin n))) : state n hs = stateFrom n (pairEdges n univ) hs := rfl

theorem stateFrom_nil (E : Finset (Sym2 (Fin n))) : stateFrom n E [] = E := rfl

theorem stateFrom_cons (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) (l : List (Finset (Fin n))) :
    stateFrom n E (t :: l) = stateFrom n (E \ pairEdges n t) l := rfl

theorem pathFrom_nil (E : Finset (Sym2 (Fin n))) : pathFrom n E [] = 1 := by
  simp [pathFrom]

theorem pathFrom_cons (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) (l : List (Finset (Fin n))) :
    pathFrom n E (t :: l) = stepProb n E t * pathFrom n (E \ pairEdges n t) l := by
  unfold pathFrom
  exact Fin.prod_univ_succ (fun i : Fin (l.length + 1) =>
    stepProb n (stateFrom n E ((t :: l).take (i : ℕ))) ((t :: l)[(i : ℕ)]'(by simp; omega)))

theorem stepProb_nonneg (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : 0 ≤ stepProb n E t := by
  unfold stepProb; split_ifs <;> positivity

theorem pathFrom_nonneg (E : Finset (Sym2 (Fin n))) (hs : List (Finset (Fin n))) : 0 ≤ pathFrom n E hs :=
  Finset.prod_nonneg (fun _ _ => stepProb_nonneg _ _)

theorem lawFrom_nonneg (E : Finset (Sym2 (Fin n))) (hs : List (Finset (Fin n))) : 0 ≤ lawFrom n E hs := by
  unfold lawFrom; split_ifs
  · exact pathFrom_nonneg _ _
  · exact le_rfl

theorem lawFrom_nil (E : Finset (Sym2 (Fin n))) :
    lawFrom n E [] = if available n E = ∅ then 1 else 0 := by
  simp [lawFrom, stateFrom_nil, pathFrom_nil]

theorem lawFrom_cons (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) (l : List (Finset (Fin n))) :
    lawFrom n E (t :: l) = stepProb n E t * lawFrom n (E \ pairEdges n t) l := by
  unfold lawFrom
  rw [stateFrom_cons, pathFrom_cons]
  split_ifs <;> simp

/-! ## Expectations of `ENNReal`-valued functions under a PMF -/

/-- `∑' a, p a * f a`, the `ENNReal` expectation of `f` under `p`. -/
noncomputable def ex {α : Type*} (p : PMF α) (f : α → ENNReal) : ENNReal := ∑' a, p a * f a

theorem ex_pure {α : Type*} (a : α) (f : α → ENNReal) : ex (PMF.pure a) f = f a := by
  unfold ex
  simp [PMF.pure_apply]

theorem ex_bind {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    ex (p.bind q) f = ex p (fun a => ex (q a) f) := by
  unfold ex
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc]

theorem ex_map {α β : Type*} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    ex (p.map g) f = ex p (fun a => f (g a)) := by
  rw [show p.map g = p.bind (PMF.pure ∘ g) from rfl, ex_bind]
  simp [ex_pure]

theorem ex_uniform {α : Type*} (s : Finset α) (h : s.Nonempty) (f : α → ENNReal) :
    ex (PMF.uniformOfFinset s h) f = ∑ t ∈ s, ((s.card : ENNReal))⁻¹ * f t := by
  unfold ex
  rw [tsum_eq_sum (s := s) (fun b hb => by simp [PMF.uniformOfFinset_apply, hb])]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [PMF.uniformOfFinset_apply, ite_eq_left ht]

/-- Splitting a sum over lists into the empty list and the conses. -/
theorem tsum_list_split {α : Type*} (F : List α → ENNReal) :
    ∑' l, F l = F [] + ∑' p : α × List α, F (p.1 :: p.2) := by
  rw [ENNReal.tsum_eq_add_tsum_ite []]
  congr 1
  have hinj : Function.Injective (fun p : α × List α => p.1 :: p.2) := by
    rintro ⟨a, l⟩ ⟨b, m⟩ h
    simp only [List.cons.injEq] at h
    rw [h.1, h.2]
  have hsupp : Function.support (fun x : List α => if x = [] then 0 else F x) ⊆
      Set.range (fun p : α × List α => p.1 :: p.2) := by
    intro x hx
    cases x with
    | nil => simp at hx
    | cons a l => exact ⟨(a, l), rfl⟩
  refine Eq.trans ?_ ((hinj.tsum_eq hsupp).symm.trans (tsum_congr (fun p => by simp)))
  exact tsum_congr (fun x => by congr)

/-! ## The forward chain on reader C's edge sets -/

/-- One step: delete the edges of a uniformly chosen available triangle (stay put if none). -/
noncomputable def stepC (E : Finset (Sym2 (Fin n))) : PMF (Finset (Sym2 (Fin n))) :=
  if h : (available n E).Nonempty then
    (PMF.uniformOfFinset (available n E) h).map (fun t => E \ pairEdges n t)
  else PMF.pure E

/-- The chain run for `N` steps from `E` (first-step recursion). -/
noncomputable def evC (E : Finset (Sym2 (Fin n))) : ℕ → PMF (Finset (Sym2 (Fin n)))
  | 0 => PMF.pure E
  | N + 1 => (stepC E).bind (fun E' => evC E' N)

theorem stepC_of_empty {E : Finset (Sym2 (Fin n))} (h : available n E = ∅) : stepC E = PMF.pure E := by
  unfold stepC
  rw [dite_eq_right (by rw [h]; simp)]

theorem evC_of_empty {E : Finset (Sym2 (Fin n))} (h : available n E = ∅) (N : ℕ) :
    evC E N = PMF.pure E := by
  induction N with
  | zero => rfl
  | succ M ih =>
    show (stepC E).bind (fun E' => evC E' M) = _
    rw [stepC_of_empty h, PMF.pure_bind, ih]

/-! ## The history law equals the forward chain (in `ENNReal`) -/

theorem lhs_split (E : Finset (Sym2 (Fin n))) (f : Finset (Sym2 (Fin n)) → ENNReal) :
    ∑' hs, ENNReal.ofReal (lawFrom n E hs) * f (stateFrom n E hs) =
      (if available n E = ∅ then f E else 0) +
        ∑' t, ENNReal.ofReal (stepProb n E t) *
          ∑' l, ENNReal.ofReal (lawFrom n (E \ pairEdges n t) l) * f (stateFrom n (E \ pairEdges n t) l) := by
  rw [tsum_list_split, lawFrom_nil, stateFrom_nil,
    ENNReal.tsum_prod (f := fun t l => ENNReal.ofReal (lawFrom n E (t :: l)) * f (stateFrom n E (t :: l)))]
  congr 1
  · split_ifs <;> simp
  · refine tsum_congr (fun t => ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr (fun l => ?_)
    rw [lawFrom_cons, stateFrom_cons, ENNReal.ofReal_mul (stepProb_nonneg _ _), mul_assoc]

theorem key_empty {E : Finset (Sym2 (Fin n))} (h : available n E = ∅) (N : ℕ)
    (f : Finset (Sym2 (Fin n)) → ENNReal) :
    ∑' hs, ENNReal.ofReal (lawFrom n E hs) * f (stateFrom n E hs) = ex (evC E N) f := by
  rw [lhs_split, ite_eq_left h, evC_of_empty h, ex_pure]
  have : ∀ t, stepProb n E t = 0 := fun t => by simp [stepProb, h]
  simp [this]

/-- **Key lemma.** The history law of reader C, started at `E`, is the law of the forward chain after any
number `N ≥ #E` of steps. -/
theorem key (N : ℕ) : ∀ (E : Finset (Sym2 (Fin n))), E.card ≤ N → ∀ f : Finset (Sym2 (Fin n)) → ENNReal,
    ∑' hs, ENNReal.ofReal (lawFrom n E hs) * f (stateFrom n E hs) = ex (evC E N) f := by
  induction N with
  | zero =>
    intro E hE f
    apply key_empty
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have := card_sdiff_lt_of_available ht
    omega
  | succ M ih =>
    intro E hE f
    by_cases h : available n E = ∅
    · exact key_empty h _ f
    have hne : (available n E).Nonempty := Finset.nonempty_iff_ne_empty.2 h
    rw [lhs_split, ite_eq_right h, zero_add]
    show _ = ex ((stepC E).bind (fun E' => evC E' M)) f
    rw [ex_bind, stepC, dite_eq_left hne, ex_map, ex_uniform]
    rw [tsum_eq_sum (s := available n E) (fun t ht => by simp [stepProb, ht])]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hc : (0 : ℝ) < ((available n E).card : ℝ) := by exact_mod_cast hne.card_pos
    rw [show stepProb n E t = ((available n E).card : ℝ)⁻¹ by simp [stepProb, ht],
      ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
    congr 1
    apply ih
    have := card_sdiff_lt_of_available ht
    omega

/-! ## The chain maps to the frozen chain; support -/

theorem stepC_map_gr (E : Finset (Sym2 (Fin n))) : (stepC E).map gr = step (gr E) :=
  step_map_gr E (available n E) (fun t => pairEdges n t) (fun _ => mem_available_iff)
    (fun t a b hab => by rw [mem_pairEdges]; simp [hab])
    (fun h => PMF.uniformOfFinset (available n E) h) (fun h t => by convert PMF.uniformOfFinset_apply h t)

theorem evC_map_gr (N : ℕ) : ∀ E : Finset (Sym2 (Fin n)), (evC E N).map gr = evolve (gr E) N := by
  induction N with
  | zero => intro E; simp [evC, evolve, PMF.pure_map]
  | succ M ih =>
    intro E
    show ((stepC E).bind (fun E' => evC E' M)).map gr = _
    rw [PMF.map_bind]
    simp_rw [ih]
    rw [show (fun E' => evolve (gr E') M) = (fun G => evolve G M) ∘ gr from rfl, ← PMF.bind_map,
      stepC_map_gr, evolve_succ']

theorem stepC_support {E E' : Finset (Sym2 (Fin n))} (h : E' ∈ (stepC E).support) : E' ⊆ E := by
  unfold stepC at h
  split_ifs at h with hne
  · rw [PMF.support_map] at h
    obtain ⟨t, _, rfl⟩ := h
    exact Finset.sdiff_subset
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h
    rw [h]

theorem evC_support (N : ℕ) : ∀ E E' : Finset (Sym2 (Fin n)), E' ∈ (evC E N).support → E' ⊆ E := by
  induction N with
  | zero =>
    intro E E' h
    rw [evC, PMF.support_pure, Set.mem_singleton_iff] at h
    rw [h]
  | succ M ih =>
    intro E E' h
    rw [evC, PMF.mem_support_bind_iff] at h
    obtain ⟨E1, h1, h2⟩ := h
    exact (ih E1 E' h2).trans (stepC_support h1)

/-! ## Back to the real `tsum` -/

theorem card_pairEdges_univ : (pairEdges n univ).card ≤ n.choose 2 := by
  have hD : ∀ e ∈ pairEdges n univ, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_pairEdges he
  rw [← card_gr hD, gr_complete (fun a b hab => mem_pairEdges.2 ⟨hab, mem_univ _, mem_univ _⟩),
    completeGraph, card_powersetCard, card_univ, Fintype.card_fin]

theorem tsum_law_eq (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑' hs, law n hs * g (leave n hs) =
      ∑ E, ((evC (pairEdges n univ) (n.choose 2)) E).toReal * g E.card := by
  have hk := key (n.choose 2) (pairEdges n univ) card_pairEdges_univ (fun E => ENNReal.ofReal (g E.card))
  calc ∑' hs, law n hs * g (leave n hs)
      = ∑' hs, (ENNReal.ofReal (lawFrom n (pairEdges n univ) hs) *
          ENNReal.ofReal (g (stateFrom n (pairEdges n univ) hs).card)).toReal := by
        refine tsum_congr (fun hs => ?_)
        rw [← ENNReal.ofReal_mul (lawFrom_nonneg _ _),
          ENNReal.toReal_ofReal (mul_nonneg (lawFrom_nonneg _ _) (hg _))]
        rfl
    _ = (∑' hs, ENNReal.ofReal (lawFrom n (pairEdges n univ) hs) *
          ENNReal.ofReal (g (stateFrom n (pairEdges n univ) hs).card)).toReal :=
        (ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm
    _ = (ex (evC (pairEdges n univ) (n.choose 2)) (fun E => ENNReal.ofReal (g E.card))).toReal := by
        rw [hk]
    _ = ∑ E, ((evC (pairEdges n univ) (n.choose 2)) E).toReal * g E.card := by
        unfold ex
        rw [tsum_fintype, ENNReal.toReal_sum
          (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top)]
        refine Finset.sum_congr rfl (fun E _ => ?_)
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg _)]

/-- **Reader C core.** For every nonnegative `g`, reader C's expectation of `g` of the terminal leave equals
the frozen expectation. -/
theorem C_expect_eq (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑' hs, law n hs * g (leave n hs) = expectation n (fun G => g G.card) := by
  rw [tsum_law_eq g hg]
  apply expect_eq_of_map
  · rw [evC_map_gr, gr_complete (fun a b hab => mem_pairEdges.2 ⟨hab, mem_univ _, mem_univ _⟩)]
    rfl
  · intro E hE e he
    exact not_isDiag_of_mem_pairEdges (evC_support _ _ _ hE he)

/-! ## The three readings of reader C -/

theorem C_L2 (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderC.reading_triremoval_thm_1_1_L2 := by
  refine H.1.congr (fun m => ?_)
  exact (C_expect_eq (n := m) (fun k : ℕ => ((k : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) - 1 / (2 * Real.sqrt 2)) ^ 2)
    (fun _ => sq_nonneg _)).symm

theorem C_prob (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderC.reading_triremoval_thm_1_1_inprob := by
  intro ε hε
  refine (H.2.1 ε hε).congr (fun m => ?_)
  have hk := C_expect_eq (n := m)
    (fun k : ℕ => if ε < |(k : ℝ) / (m : ℝ) ^ ((3 : ℝ) / 2) - 1 / (2 * Real.sqrt 2)| then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
  rw [hk]
  unfold probability expectation
  refine Finset.sum_congr rfl (fun G _ => ?_)
  congr 1

theorem C_expect (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderC.reading_triremoval_thm_1_1_expect := by
  have h3 := H.2.2
  unfold sharpConstant at h3
  refine h3.congr (fun m => ?_)
  rw [C_expect_eq (n := m) (fun k : ℕ => (k : ℝ)) (fun _ => Nat.cast_nonneg _)]
  rfl

end TriClosure

#print axioms TriClosure.C_L2
#print axioms TriClosure.C_prob
#print axioms TriClosure.C_expect
