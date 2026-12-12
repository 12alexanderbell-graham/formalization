import ComparatorChallenges.TriangleRemoval

/-!
# O93 closure core (run 2026-12-12T0028Z, auditor): readers' edge sets ↔ OpenAI's frozen graphs

OpenAI's frozen process (`OAI.SharpTerminalLeave`) stores a graph on `Fin n` as a finset of vertex sets (the
edges are its 2-element members); the three blind readers store `Finset (Sym2 (Fin n))`. `gr E` is the frozen
graph whose edges are the pairs `{a, b}` (`a ≠ b`) with `s(a, b) ∈ E`. This file proves:

* `gr` sends a reader's step (uniform choice among the triangles with all three edges present, delete those
  edges; stay put when none is left) to the frozen `step` (`step_map_gr`), and the complete graph to
  `completeGraph` (`gr_complete`);
* `gr` keeps the number of edges of a diagonal-free edge set (`card_gr`);
* the frozen chain also satisfies the first-step recursion (`evolve_succ'`);
* a pushforward identity for finite expectations (`sum_map_toReal`), and the bridge `expect_eq_of_map`: a reader
  law whose image under `gr` is the frozen terminal law has the frozen expectation of every function of the
  number of edges.
-/

namespace TriClosure

open OAI.SharpTerminalLeave Finset

variable {n : ℕ}

/-- The frozen graph of an edge set: the 2-element vertex sets `{a, b}` with `s(a, b) ∈ E`. -/
def gr (E : Finset (Sym2 (Fin n))) : Graph n :=
  (univ.powersetCard 2).filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → s(a, b) ∈ E)

theorem pair_mem_gr {E : Finset (Sym2 (Fin n))} {a b : Fin n} (hab : a ≠ b) :
    ({a, b} : Finset (Fin n)) ∈ gr E ↔ s(a, b) ∈ E := by
  simp only [gr, mem_filter, mem_powersetCard, subset_univ, true_and, card_pair hab, mem_insert,
    mem_singleton]
  constructor
  · intro h; exact h a (Or.inl rfl) b (Or.inr rfl) hab
  · rintro h x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact h
    · rw [Sym2.eq_swap]; exact h
    · exact absurd rfl hxy

theorem mem_gr {E : Finset (Sym2 (Fin n))} {s : Finset (Fin n)} :
    s ∈ gr E ↔ ∃ a b, a ≠ b ∧ s = {a, b} ∧ s(a, b) ∈ E := by
  constructor
  · intro h
    have h2 : s.card = 2 := (mem_powersetCard.1 (mem_filter.1 h).1).2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
    exact ⟨a, b, hab, rfl, (pair_mem_gr hab).1 h⟩
  · rintro ⟨a, b, hab, rfl, h⟩
    exact (pair_mem_gr hab).2 h

/-- Deleting the edges of a vertex set `t` commutes with `gr`. -/
theorem gr_sdiff (E X : Finset (Sym2 (Fin n))) (t : Finset (Fin n))
    (hX : ∀ a b, a ≠ b → (s(a, b) ∈ X ↔ a ∈ t ∧ b ∈ t)) :
    gr (E \ X) = gr E \ t.powersetCard 2 := by
  ext s
  simp only [mem_sdiff, mem_gr, mem_powersetCard]
  constructor
  · rintro ⟨a, b, hab, rfl, hE, hX'⟩
    refine ⟨⟨a, b, hab, rfl, hE⟩, fun ⟨hsub, _⟩ => hX' ((hX a b hab).2 ⟨?_, ?_⟩)⟩
    · exact hsub (mem_insert_self a {b})
    · exact hsub (mem_insert_of_mem (mem_singleton_self b))
  · rintro ⟨⟨a, b, hab, rfl, hE⟩, hn⟩
    refine ⟨a, b, hab, rfl, hE, fun hx => hn ⟨?_, card_pair hab⟩⟩
    obtain ⟨ha, hb⟩ := (hX a b hab).1 hx
    intro x hx'
    rcases mem_insert.1 hx' with rfl | hx'
    · exact ha
    · rw [mem_singleton.1 hx']; exact hb

/-- The frozen triangles of `gr E`: 3-element vertex sets all of whose pairs are edges of `E`. -/
theorem mem_triangles_gr {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)} :
    t ∈ triangles (gr E) ↔ t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ E := by
  simp only [triangles, mem_filter, mem_powersetCard, subset_univ, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha b hb hab
    have : ({a, b} : Finset (Fin n)) ∈ t.powersetCard 2 := by
      rw [mem_powersetCard]
      refine ⟨?_, card_pair hab⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact hb
    exact (pair_mem_gr hab).1 (h this)
  · intro h s hs
    rw [mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs.2
    rw [pair_mem_gr hab]
    exact h a (hs.1 (mem_insert_self a {b})) b (hs.1 (mem_insert_of_mem (mem_singleton_self b))) hab

/-- An edge set containing every pair of distinct vertices goes to the frozen complete graph. -/
theorem gr_complete {E : Finset (Sym2 (Fin n))} (hE : ∀ a b, a ≠ b → s(a, b) ∈ E) :
    gr E = completeGraph n := by
  ext s
  simp only [completeGraph, mem_powersetCard, subset_univ, true_and]
  constructor
  · intro h; exact (mem_powersetCard.1 (mem_filter.1 h).1).2
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
    exact (pair_mem_gr hab).2 (hE a b hab)

/-- `gr` keeps the number of edges of a diagonal-free edge set. -/
theorem card_gr {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag) : (gr E).card = E.card := by
  classical
  let f : Sym2 (Fin n) → Finset (Fin n) :=
    Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin n)), fun a b => pair_comm a b⟩
  have hf : ∀ a b, f s(a, b) = {a, b} := fun a b => rfl
  have himg : gr E = E.image f := by
    ext s
    rw [mem_gr, mem_image]
    constructor
    · rintro ⟨a, b, _, rfl, h⟩; exact ⟨s(a, b), h, hf a b⟩
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := fun h => hE _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
        exact ⟨a, b, hab, hf a b, he⟩
  rw [himg]
  apply card_image_of_injOn
  intro e he e' he' hee
  induction e using Sym2.ind with
  | h a b =>
  induction e' using Sym2.ind with
  | h c d =>
    have hab : a ≠ b := fun h => hE _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hcd : c ≠ d := fun h => hE _ he' (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    simp only [hf] at hee
    have ha : a ∈ ({c, d} : Finset (Fin n)) := hee ▸ mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset (Fin n)) := hee ▸ mem_insert_of_mem (mem_singleton_self b)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

/-- A reader's step, in the shape all three readers use, goes to the frozen `step` under `gr`. -/
theorem step_map_gr (E : Finset (Sym2 (Fin n))) (T : Finset (Finset (Fin n)))
    (X : Finset (Fin n) → Finset (Sym2 (Fin n)))
    (hT : ∀ t, t ∈ T ↔ t ∈ triangles (gr E))
    (hX : ∀ t, ∀ a b, a ≠ b → (s(a, b) ∈ X t ↔ a ∈ t ∧ b ∈ t))
    (u : T.Nonempty → PMF (Finset (Fin n)))
    (hu : ∀ h t, u h t = if t ∈ T then ((T.card : ENNReal))⁻¹ else 0) :
    (if h : T.Nonempty then (u h).map (fun t => E \ X t) else PMF.pure E).map gr = step (gr E) := by
  have hTe : T = triangles (gr E) := Finset.ext hT
  subst hTe
  unfold step
  by_cases h : (triangles (gr E)).Nonempty
  · rw [dif_pos h, dif_pos h, PMF.map_comp]
    have hfun : (gr ∘ fun t => E \ X t) = fun t => gr E \ t.powersetCard 2 := by
      funext t; exact gr_sdiff E (X t) t (hX t)
    have hun : u h = PMF.uniformOfFinset (triangles (gr E)) h := by
      ext t; rw [hu, PMF.uniformOfFinset_apply]; split_ifs <;> rfl
    rw [hfun, hun]
  · rw [dif_neg h, dif_neg h, PMF.pure_map]

/-- The frozen chain also satisfies the first-step recursion. -/
theorem evolve_succ' (G : Graph n) (k : ℕ) :
    evolve G (k + 1) = (step G).bind (fun G' => evolve G' k) := by
  induction k generalizing G with
  | zero => simp [evolve]
  | succ k ih =>
    rw [evolve, ih, PMF.bind_bind]
    rfl

/-- Pushforward of a finite expectation. -/
theorem sum_map_toReal {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (h : α → β) (f : β → ℝ) :
    ∑ b, ((p.map h) b).toReal * f b = ∑ a, (p a).toReal * f (h a) := by
  classical
  have hmap : ∀ b, (p.map h) b = ∑ a, if b = h a then p a else 0 := by
    intro b; rw [PMF.map_apply, tsum_fintype]
  simp_rw [hmap]
  rw [show (∑ b, (∑ a, if b = h a then p a else 0).toReal * f b)
      = ∑ b, ∑ a, (if b = h a then (p a).toReal * f b else 0) from ?_]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_ite_eq']
    simp
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp

/-- **Bridge.** A reader's terminal law whose image under `gr` is the frozen terminal law, supported on
diagonal-free edge sets, has the frozen expectation of every function of the number of edges. -/
theorem expect_eq_of_map (Q : PMF (Finset (Sym2 (Fin n)))) (hQ : Q.map gr = terminalLaw n)
    (hD : ∀ E ∈ Q.support, ∀ e ∈ E, ¬ e.IsDiag) (g : ℕ → ℝ) :
    ∑ E, (Q E).toReal * g E.card = expectation n (fun G => g G.card) := by
  unfold expectation
  rw [← hQ, sum_map_toReal]
  refine Finset.sum_congr rfl (fun E _ => ?_)
  by_cases hE : Q E = 0
  · simp [hE]
  · rw [card_gr (hD E ((PMF.mem_support_iff Q E).2 hE))]

end TriClosure
