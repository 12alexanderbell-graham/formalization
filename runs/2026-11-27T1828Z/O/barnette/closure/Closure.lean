import Readings.barnette
import ComparatorChallenges.BarnetteHamiltonian

/-! # Target O, family O68 (scope document 180): Barnette's conjecture. Closures of the three blind readings
against the frozen comparator statement `OAI.Barnette.main` (run 2026-12-02T0028Z).

Each closure takes the frozen statement as a hypothesis `hF` (its type taken with `type_of%`) and proves the
reader's theorem: the reader's hypotheses (cubic, bipartite, planar, 3-vertex-connected, each in the reader's own
encoding) imply the frozen ones, and the frozen conclusion (a Mathlib Hamiltonian cycle) implies the reader's.
Bridges proved here:
* planarity: every reader's drawing (A: arcs in `ℝ × ℝ` per ordered pair; B: arcs in the Euclidean plane per
  unordered edge, either orientation; C: curves on `[0,1] ⊆ ℝ` in the Euclidean plane, continuous and
  injective on the interval) gives the frozen `PlaneEmbedding` (`planar_of_curves`), the Euclidean plane
  carried to `ℝ × ℝ` by the continuous linear equivalence `toR2`;
* 3-connectivity: A's chains of edges avoiding the deleted set give connectivity of the induced graph;
* Hamiltonicity: a Mathlib Hamiltonian cycle gives A's cyclic listing `Fin n → V` and C's support conditions;
* cubic and bipartite: A's and C's cardinal and 2-colouring forms. -/

open SimpleGraph unitInterval

namespace TargetO.Barnette

/-- The Euclidean plane carried to `ℝ × ℝ`. -/
noncomputable def toR2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- A family of curves with the frozen properties gives a frozen plane embedding. -/
theorem planar_of_curves {V : Type} (G : SimpleGraph V) (point : V → ℝ × ℝ)
    (hp : Function.Injective point) (c : V → V → I → ℝ × ℝ)
    (hc : ∀ v w, G.Adj v w → Continuous (c v w))
    (hi : ∀ v w, G.Adj v w → Function.Injective (c v w))
    (h0 : ∀ v w, G.Adj v w → c v w 0 = point v)
    (h1 : ∀ v w, G.Adj v w → c v w 1 = point w)
    (hrev : ∀ v w, G.Adj v w → ∀ t, c w v t = c v w (σ t))
    (hav : ∀ v w, G.Adj v w → ∀ t z, c v w t = point z → t = 0 ∨ t = 1)
    (hdis : ∀ v w x y, G.Adj v w → G.Adj x y → ¬ ((v = x ∧ w = y) ∨ (v = y ∧ w = x)) →
      ∀ t s, c v w t = c x y s → t = 0 ∨ t = 1) :
    OAI.Barnette.Planar G := by
  refine ⟨{ point := point, point_injective := hp,
            arc := fun v w h => ⟨⟨c v w, hc v w h⟩, h0 v w h, h1 v w h⟩,
            arc_injective := fun v w h => hi v w h,
            arc_reverse := ?_, arc_avoids_vertices := ?_, interiors_disjoint := ?_ }⟩
  · intro v w h
    refine Path.ext (funext fun t => ?_)
    show c w v t = c v w (σ t)
    exact hrev v w h t
  · intro v w h t z hz
    simp only [Path.coe_mk_mk] at hz
    rcases hav v w h t z hz with rfl | rfl
    · left; exact ⟨rfl, hp (by rw [← hz, h0 v w h])⟩
    · right; exact ⟨rfl, hp (by rw [← hz, h1 v w h])⟩
  · intro v w x y h k t s ht0 ht1 _ _ hts
    simp only [Path.coe_mk_mk] at hts
    by_contra hne
    rcases hdis v w x y h k hne t s hts with h' | h'
    · exact ht0 h'
    · exact ht1 h'

/-- Deleting a set that leaves chains of edges between any two remaining vertices leaves a connected graph. -/
theorem connected_of_chains {V : Type} (G : SimpleGraph V) (S : Set V) (hne : ∃ v, v ∉ S)
    (hch : ∀ u v, u ∉ S → v ∉ S →
      Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) u v) :
    (G.induce {v | v ∉ S}).Connected := by
  have key : ∀ a b, Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) a b →
      ∀ (ha : a ∉ S) (hb : b ∉ S), (G.induce {v | v ∉ S}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b h
    induction h with
    | refl => intro _ _; rfl
    | tail _ hbc ih =>
      intro ha hc
      obtain ⟨hb, _, hadj⟩ := hbc
      exact (ih ha hb).trans
        (SimpleGraph.Adj.reachable (show (G.induce {v | v ∉ S}).Adj ⟨_, hb⟩ ⟨_, hc⟩ from hadj))
  obtain ⟨v, hv⟩ := hne
  haveI : Nonempty {v | v ∉ S} := ⟨⟨v, hv⟩⟩
  exact { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => key a b (hch a b ha hb) ha hb }

/-- A Mathlib Hamiltonian cycle gives a cyclic listing of all vertices (reader A's form). -/
theorem listing_of_ham {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsHamiltonianCycle) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ c : Fin n → V, Function.Bijective c ∧
      ∀ i : Fin n, G.Adj (c i) (c (finRotate n i)) := by
  have hcyc := hp.isCycle
  have hlen : p.length = Fintype.card V := hp.length_eq
  have hnd := hcyc.support_nodup
  refine ⟨p.length, hcyc.isCircuit.three_le_length, fun i => p.getVert (i.val + 1), ?_, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hlen]⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    simp only at hij
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at hij
    have hi' : i.val < p.support.tail.length := by rw [List.length_tail, p.length_support]; omega
    have hj' : j.val < p.support.tail.length := by rw [List.length_tail, p.length_support]; omega
    have : p.support.tail[i.val] = p.support.tail[j.val] := by
      simpa [List.getElem_tail] using hij
    exact Fin.ext ((hnd.getElem_inj_iff).mp this)
  · intro i
    have hi := i.isLt
    have hrotv : (finRotate p.length i).val = (i.val + 1) % p.length := by
      haveI := i.neZero
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases hlast : i.val + 1 < p.length
    · have hrot : (finRotate p.length i).val = i.val + 1 := by
        rw [hrotv, Nat.mod_eq_of_lt hlast]
      simp only [hrot]
      exact p.adj_getVert_succ hlast
    · have hi1 : i.val + 1 = p.length := by omega
      have hrot : (finRotate p.length i).val = 0 := by rw [hrotv, hi1, Nat.mod_self]
      simp only [hrot, hi1, p.getVert_length]
      have := p.adj_getVert_succ (i := 0) (by omega)
      simpa [p.getVert_zero] using this

theorem symm_ends {t : I} (h : σ t = 0 ∨ σ t = 1) : t = 0 ∨ t = 1 := by
  rcases h with h | h
  · right; rw [← symm_symm t, h, symm_zero]
  · left; rw [← symm_symm t, h, symm_one]

theorem closure_A (hF : type_of% @OAI.Barnette.main.{0}) :
    type_of% @ReaderA.reading_theorem_1_1 := by
  intro V hfin G hcub hbip hpl h3
  classical
  haveI := Fintype.ofFinite V
  unfold OAI.Barnette.MainStatement at hF
  have hreg : G.IsRegularOfDegree 3 := by
    intro v
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hcub v
  have hbip' : G.IsBipartite := by
    obtain ⟨S, hS⟩ := hbip
    have C : G.Coloring Bool := Coloring.mk (fun v => decide (v ∈ S)) (fun {u v} h => by
      have := hS u v h
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all)
    simpa using C.colorable
  have hpl' : OAI.Barnette.Planar G := by
    obtain ⟨pos, arc, hpos, H, Hd⟩ := hpl
    have hav : ∀ v w, G.Adj v w → ∀ t z, arc v w t = pos z → t = 0 ∨ t = 1 := by
      intro v w h t z hz
      rcases (H v w h).2.2.2.2.2 t z hz with rfl | rfl
      · left; exact (H z w h).2.1 (by rw [hz, (H z w h).2.2.1])
      · right; exact (H v z h).2.1 (by rw [hz, (H v z h).2.2.2.1])
    refine planar_of_curves G pos hpos arc (fun v w h => (H v w h).1) (fun v w h => (H v w h).2.1)
      (fun v w h => (H v w h).2.2.1) (fun v w h => (H v w h).2.2.2.1)
      (fun v w h t => (H v w h).2.2.2.2.1 t) hav ?_
    intro v w x y h k hne t s hts
    obtain ⟨z, _, _, hz⟩ := Hd v w x y h k hne t s hts
    exact hav v w h t z hz
  have h3' : OAI.Barnette.ThreeVertexConnected G := by
    refine ⟨by rw [← Nat.card_eq_fintype_card]; exact h3.1, fun S hS => ?_⟩
    exact connected_of_chains G (S : Set V) (h3.2 S hS).1 (h3.2 S hS).2
  obtain ⟨v, p, hp⟩ := hF V G hreg hbip' hpl' h3'
  exact listing_of_ham p hp

theorem closure_B (hF : type_of% @OAI.Barnette.main.{0}) :
    type_of% @ReaderB.readingBarnette := by
  intro V _ _ G _ hreg hbip hpl h3
  unfold OAI.Barnette.MainStatement at hF
  have hpl' : OAI.Barnette.Planar G := by
    classical
    obtain ⟨f, arc, hf, Hci, Hend, Hdis, Hav⟩ := hpl
    let a : V → V → I → EuclideanSpace ℝ (Fin 2) := fun v w t =>
      if arc s(v, w) 0 = f v then arc s(v, w) t else arc s(v, w) (σ t)
    have ha : ∀ v w, a v w = fun t => if arc s(v, w) 0 = f v then arc s(v, w) t else arc s(v, w) (σ t) :=
      fun _ _ => rfl
    -- `a v w t` is `arc s(v,w) t'` with `t' = t` or `t' = σ t`
    have hparam : ∀ v w t, ∃ t', a v w t = arc s(v, w) t' ∧ (t' = 0 ∨ t' = 1 → t = 0 ∨ t = 1) := by
      intro v w t
      by_cases hc : arc s(v, w) 0 = f v
      · exact ⟨t, by simp [a, hc], id⟩
      · exact ⟨σ t, by simp [a, hc], symm_ends⟩
    have hfne : ∀ v w, G.Adj v w → f v ≠ f w := fun v w h e => G.ne_of_adj h (hf e)
    refine planar_of_curves G (fun v => toR2 (f v)) (toR2.injective.comp hf)
      (fun v w t => toR2 (a v w t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v w h
      have hc := (Hci s(v, w) h).1
      refine toR2.continuous.comp ?_
      rw [ha]
      split_ifs
      · exact hc
      · exact hc.comp continuous_symm
    · intro v w h
      have hi := (Hci s(v, w) h).2
      refine toR2.injective.comp ?_
      rw [ha]
      split_ifs
      · exact hi
      · exact hi.comp symm_bijective.injective
    · intro v w h
      simp only [a]
      split_ifs with hc
      · rw [hc]
      · rcases Hend v w h with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact absurd h0 hc
        · rw [symm_zero, h1]
    · intro v w h
      simp only [a]
      split_ifs with hc
      · rcases Hend v w h with ⟨_, h1⟩ | ⟨h0, _⟩
        · rw [h1]
        · exact absurd (hc.symm.trans h0) (hfne v w h)
      · rcases Hend v w h with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact absurd h0 hc
        · rw [symm_one, h0]
    · intro v w h t
      show toR2 (a w v t) = toR2 (a v w (σ t))
      simp only [a, Sym2.eq_swap (a := w) (b := v)]
      by_cases hc : arc s(v, w) 0 = f v
      · have hc' : ¬ arc s(v, w) 0 = f w := fun e => hfne v w h (hc.symm.trans e)
        rw [if_neg hc', if_pos hc]
      · have hc' : arc s(v, w) 0 = f w := by
          rcases Hend v w h with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact absurd h0 hc
          · exact h0
        rw [if_pos hc', if_neg hc, symm_symm]
    · intro v w h t z hz
      obtain ⟨t', ht', himp⟩ := hparam v w t
      apply himp
      exact Hav s(v, w) h t' z (by rw [← ht']; exact toR2.injective hz)
    · intro v w x y h k hne t s hts
      obtain ⟨t', ht', himp⟩ := hparam v w t
      obtain ⟨s', hs', _⟩ := hparam x y s
      apply himp
      have hne' : s(v, w) ≠ s(x, y) := by
        intro e; exact hne (Sym2.eq_iff.mp e)
      exact (Hdis s(v, w) h s(x, y) k hne' t' s' (by rw [← ht', ← hs']; exact toR2.injective hts)).1
  obtain ⟨v, p, hp⟩ := hF V G hreg hbip hpl' ⟨h3.1, fun S hS => h3.2 S hS⟩
  exact ⟨v, p, hp⟩

theorem closure_C (hF : type_of% @OAI.Barnette.main.{0}) :
    type_of% @ReaderC.reading_thm_1_1 := by
  intro V _ G hcub hbip hpl h3
  classical
  haveI := Fintype.ofFinite V
  unfold OAI.Barnette.MainStatement at hF
  have hreg : G.IsRegularOfDegree 3 := by
    intro v
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hcub v
  have hbip' : G.IsBipartite := by
    obtain ⟨c, hc⟩ := hbip
    simpa using (Coloring.mk c (fun {u v} h => hc u v h)).colorable
  have hpl' : OAI.Barnette.Planar G := by
    obtain ⟨f, γ, hf, H, Hd⟩ := hpl
    have hav : ∀ v w, G.Adj v w → ∀ (t : I) z, toR2 (γ v w t) = toR2 (f z) → t = 0 ∨ t = 1 := by
      intro v w h t z hz
      by_contra hne
      push_neg at hne
      have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun e => hne.1 (Subtype.ext e.symm))
      have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e => hne.2 (Subtype.ext e))
      exact (H v w h).2.2.2.2.2 t ⟨h0, h1⟩ z (toR2.injective hz)
    refine planar_of_curves G (fun v => toR2 (f v)) (toR2.injective.comp hf)
      (fun v w t => toR2 (γ v w t)) ?_ ?_ ?_ ?_ ?_ hav ?_
    · intro v w h
      exact toR2.continuous.comp
        ((H v w h).1.comp_continuous continuous_subtype_val (fun t => t.2))
    · intro v w h t s hts
      exact Subtype.ext ((H v w h).2.1 t.2 s.2 (toR2.injective hts))
    · intro v w h
      simp [(H v w h).2.2.1]
    · intro v w h
      simp [(H v w h).2.2.2.1]
    · intro v w h t
      simp only [coe_symm_eq]
      rw [(H w v h.symm).2.2.2.2.1 t t.2]
    · intro v w x y h k hne t s hts
      have hne' : s(v, w) ≠ s(x, y) := by
        intro e; exact hne (Sym2.eq_iff.mp e)
      have := (Hd v w x y h k hne' t t.2 s s.2 (toR2.injective hts)).1
      rcases this with e | e
      · left; exact Subtype.ext e
      · right; exact Subtype.ext e
  have h3' : OAI.Barnette.ThreeVertexConnected G := by
    refine ⟨by rw [← Nat.card_eq_fintype_card]; exact h3.1, fun S hS => ?_⟩
    exact h3.2 (S : Set V) (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS)
  obtain ⟨v, p, hp⟩ := hF V G hreg hbip' hpl' h3'
  obtain ⟨hcyc, hcount⟩ := Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mp hp
  exact ⟨v, p, hcyc, hcyc.support_nodup, fun a => List.count_pos_iff.mp (by rw [hcount a]; omega)⟩

end TargetO.Barnette

#print axioms TargetO.Barnette.closure_A
#print axioms TargetO.Barnette.closure_B
#print axioms TargetO.Barnette.closure_C
