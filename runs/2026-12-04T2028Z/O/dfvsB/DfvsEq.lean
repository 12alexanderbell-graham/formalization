import Readings.ugames
import ComparatorChallenges.DirectedFeedback

/-!
# O155 reader B, DFVS: reader B's digraph of a frozen digraph has the same DFVS (run 2026-12-04T2028Z)

`toD G`: OpenAI's arc-list digraph as reader B's adjacency digraph (`adj i j ↔ (i, j)` is an arc).
`isFVS_toD`: reader B's feedback sets (no vertex outside `F` lies on a closed walk avoiding `F`) are exactly
OpenAI's (`F` meets every simple directed cycle): a cycle is a closed walk; a shortest closed walk avoiding `F`
has distinct vertices (a repeated vertex cuts out a shorter closed walk), so it is a simple cycle.
`dfvs_toD`: the two minima agree (`sInf` against `Nat.find`).
-/

open OAI.DirectedFeedback

namespace DFVSB

/-- OpenAI's digraph as reader B's. -/
def toD (G : Digraph) : ReaderB.Digraph where
  n := G.n
  adj i j := decide ((i, j) ∈ G.arcs)
  loopless i := by
    simp only [decide_eq_false_iff_not]
    exact fun h => G.loopless _ h rfl

/-- A closed walk of length `L ≥ 1` along `R`, indexed by `ℕ` (only `0 … L` matter). -/
def ClosedWalk {n : ℕ} (R : Fin n → Fin n → Prop) (L : ℕ) (w : ℕ → Fin n) : Prop :=
  1 ≤ L ∧ (∀ j < L, R (w j) (w (j + 1))) ∧ w L = w 0

theorem walk_of_transGen {n : ℕ} {R : Fin n → Fin n → Prop} {a b : Fin n} (h : Relation.TransGen R a b) :
    ∃ (L : ℕ) (w : ℕ → Fin n), 1 ≤ L ∧ (∀ j < L, R (w j) (w (j + 1))) ∧ w 0 = a ∧ w L = b := by
  induction h with
  | @single b' hab =>
    refine ⟨1, fun j => if j = 0 then a else b', le_rfl, fun j hj => ?_, by simp, by simp⟩
    have : j = 0 := by omega
    subst this; simpa using hab
  | @tail b' c' _ hbc ih =>
    obtain ⟨L, w, hL, hw, h0, hLb⟩ := ih
    refine ⟨L + 1, fun j => if j ≤ L then w j else c', by omega, fun j hj => ?_, by simp [h0], by simp⟩
    dsimp only
    by_cases hjL : j + 1 ≤ L
    · rw [if_pos (by omega), if_pos hjL]; exact hw j (by omega)
    · have : j = L := by omega
      subst this
      rw [if_pos le_rfl, if_neg (by omega), hLb]; exact hbc

theorem transGen_of_walk {n : ℕ} {R : Fin n → Fin n → Prop} (w : ℕ → Fin n) :
    ∀ L, (∀ j < L + 1, R (w j) (w (j + 1))) → Relation.TransGen R (w 0) (w (L + 1))
  | 0, h => Relation.TransGen.single (h 0 (by omega))
  | L + 1, h => (transGen_of_walk w L fun j hj => h j (by omega)).tail (h (L + 1) (by omega))

/-- A shortest closed walk has distinct vertices `w 0, …, w (L-1)`. -/
theorem shortest_injective {n : ℕ} {R : Fin n → Fin n → Prop} (h : ∃ (L : ℕ) (w : ℕ → Fin n), ClosedWalk R L w) :
    ∃ (L : ℕ) (w : ℕ → Fin n), ClosedWalk R L w ∧ ∀ a < L, ∀ b < L, w a = w b → a = b := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).choose, (Nat.find_spec h).choose_spec, ?_⟩
  set L := Nat.find h
  set w := (Nat.find_spec h).choose
  have hw : ClosedWalk R L w := (Nat.find_spec h).choose_spec
  -- a repeated vertex `a < b` gives the shorter closed walk `w (a + ·)` of length `b - a`
  have key : ∀ a b, a < b → b < L → w a = w b → False := by
    intro a b hab hbL he
    have hlt : b - a < L := by omega
    refine Nat.find_min h hlt ⟨fun j => w (a + j), by omega, fun j hj => ?_, ?_⟩
    · have := hw.2.1 (a + j) (by omega)
      simpa [Nat.add_assoc] using this
    · show w (a + (b - a)) = w (a + 0)
      rw [show a + (b - a) = b by omega, Nat.add_zero, he]
  intro a ha b hb he
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact (key a b h1 hb he).elim
  · exact h1
  · exact (key b a h1 ha he.symm).elim

/-- Reader B's feedback sets of `toD G` are OpenAI's feedback sets of `G`. -/
theorem isFVS_toD (G : Digraph) (F : Finset (Fin G.n)) : ReaderB.IsFVS (toD G) F ↔ G.Feedback F := by
  set R : Fin G.n → Fin G.n → Prop := fun a b => a ∉ F ∧ b ∉ F ∧ (toD G).adj a b = true with hR
  constructor
  · -- a simple cycle avoiding `F` is a closed walk avoiding `F`
    intro hB r c hc
    by_contra hno'
    have hno : ∀ i, c i ∉ F := fun i hi => hno' ⟨i, hi⟩
    let w : ℕ → Fin G.n := fun j => c ⟨j % (r + 1), Nat.mod_lt _ (by omega)⟩
    have hsucc : ∀ j : ℕ, (⟨j % (r + 1), Nat.mod_lt _ (by omega)⟩ : Fin (r + 1)) + 1 =
        ⟨(j + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ := fun j => by
      apply Fin.ext
      rw [Fin.val_add]
      simp only [Fin.val_one']
      exact (Nat.add_mod j 1 (r + 1)).symm
    have hstep : ∀ j, R (w j) (w (j + 1)) := fun j => by
      refine ⟨hno _, hno _, ?_⟩
      show decide ((w j, w (j + 1)) ∈ G.arcs) = true
      rw [decide_eq_true_iff]
      have := hc.2 ⟨j % (r + 1), Nat.mod_lt _ (by omega)⟩
      rwa [hsucc] at this
    have ht := transGen_of_walk (R := R) w r (fun j _ => hstep j)
    have e : w (r + 1) = w 0 := by
      show c ⟨(r + 1) % (r + 1), _⟩ = c ⟨0 % (r + 1), _⟩
      congr 1
      apply Fin.ext
      simp
    rw [e] at ht
    exact hB (w 0) (hno _) ht
  · -- a closed walk avoiding `F` contains a simple cycle avoiding `F`
    intro hF v hv ht
    obtain ⟨L, w, hL1, hw, h0, hL⟩ := walk_of_transGen ht
    obtain ⟨L', w', ⟨hL1', hw', hL'⟩, hinj⟩ :=
      shortest_injective (R := R) ⟨L, w, hL1, hw, by rw [hL, h0]⟩
    obtain ⟨r, rfl⟩ : ∃ r, L' = r + 1 := ⟨L' - 1, by omega⟩
    let c : Fin (r + 1) → Fin G.n := fun i => w' i.val
    have hcyc : G.IsCycle c := by
      refine ⟨fun a b he => Fin.ext (hinj a.val a.isLt b.val b.isLt he), fun i => ?_⟩
      have hs := (hw' i.val i.isLt).2.2
      have hs' : (w' i.val, w' (i.val + 1)) ∈ G.arcs := by simpa [toD] using hs
      show (w' i.val, w' (i + 1).val) ∈ G.arcs
      by_cases hi : i.val + 1 < r + 1
      · rw [Fin.val_add_one_of_lt (by rw [Fin.lt_iff_val_lt_val]; simp; omega)]
        exact hs'
      · have hi' : i = Fin.last r := Fin.ext (by simp; omega)
        have : i.val + 1 = r + 1 := by omega
        rw [this, hL'] at hs'
        subst hi'
        rw [Fin.last_add_one]
        simpa using hs'
    obtain ⟨i, hi⟩ := hF r c hcyc
    exact (hw' i.val i.isLt).1 hi

/-- The two minima agree. -/
theorem dfvs_toD (G : Digraph) : (toD G).dfvs = G.dfvs := by
  classical
  unfold ReaderB.Digraph.dfvs Digraph.dfvs
  have e : {k | ∃ F : Finset (Fin (toD G).n), ReaderB.IsFVS (toD G) F ∧ F.card = k} =
      {k | ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k} := by
    ext k
    exact exists_congr fun F => and_congr_left' (isFVS_toD G F)
  rw [e]
  apply le_antisymm
  · exact Nat.sInf_le (Nat.find_spec _)
  · have hne : ({k | ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k} : Set ℕ).Nonempty :=
      ⟨_, Nat.find_spec (show ∃ k : ℕ, ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k from
        ⟨_, Finset.univ, fun r c _ => ⟨0, Finset.mem_univ _⟩, rfl⟩)⟩
    exact Nat.find_min' _ (Nat.sInf_mem hne)

end DFVSB

#print axioms DFVSB.isFVS_toD
#print axioms DFVSB.dfvs_toD
