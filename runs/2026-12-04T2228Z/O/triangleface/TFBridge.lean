import Readings.matchings
import ComparatorChallenges.TriangleFace

/-!
# O154 triangle face: bridges (T1) relabelling and (T2) graph isomorphism (run 2026-12-04T2228Z)

The frozen `TriangleFace198.triangle_expansion_face` builds `G'` as `triangleExpansion (toG ends hl) c v` on the
vertices `V ⊕ Fin 2` (`v` itself is tip `0`), with an existentially chosen labelling `c` of the three edges at
`v`. Readers A and B build `G'` on `{w // w ≠ v} ⊕ Fin 3` with their own labelling (`e3 : Fin 3 → E`). Here:

* `toG`: a reader multigraph as OpenAI's `LooplessGraph` (copied from
  `runs/2026-12-04T0428Z/O/matchings/closure/ClosureMatchingEntropyBounds.lean`: the two challenge files declare the
  same names, so the closures cannot import each other).
* `sig`: the permutation `j ↦ c (e3 j)` of `Fin 3` (a bijection by `LocalLabels` and `hinc`).
* `psi`: reader edges to frozen edges (`inl g ↦ inl g`, `inr j ↦ inr (sig j)`), `Psi` the induced linear
  equivalence `y ↦ y ∘ psi` of coordinate spaces.
* `poly_transport`: reader B's `P(G')` is `Psi '' P(H)`; `cut_transport`: reader B's cut sum is the frozen
  `cutMass` through `Psi`; `map_transport`: reader B's `liftLin e3` is `Psi ∘ localExtension`.
* `expansion_crosses`: every perfect matching of a frozen triangle expansion has an edge crossing the triangle
  (bridge-free fact used for exposedness).
-/

namespace TFBridge

open OAI OAI.MatchingEntropyBounds OAI.MatchingEntropyBounds.LooplessGraph
  OAI.MatchingEntropyBounds.Refined OAI.TriangleFace198

noncomputable section

section Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The frozen loopless graph of a reader multigraph (copied from ClosureMatchingEntropyBounds). -/
def toG (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) : LooplessGraph V E where
  left e := (Quot.out (ends e)).1
  right e := (Quot.out (ends e)).2
  loopless e h := hl e (by
    have h' : (ends e) = s((Quot.out (ends e)).1, (Quot.out (ends e)).2) := (Quot.out_eq (ends e)).symm
    rw [h', Sym2.mk_isDiag_iff]; exact h)

theorem toG_ends (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (e : E) :
    ends e = s((toG ends hl).left e, (toG ends hl).right e) := (Quot.out_eq (ends e)).symm

theorem mem_iff_incident (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (v : V) (e : E) :
    v ∈ ends e ↔ (toG ends hl).Incident v e := by
  rw [toG_ends ends hl e, Sym2.mem_iff]
  unfold LooplessGraph.Incident
  constructor <;> rintro (h | h) <;> simp [h]

theorem card_filter_eq_one_iff {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = 1 ↔ ∃! a, a ∈ s ∧ P a := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ s.filter P := by rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, Finset.mem_filter.1 hmem, fun b hb => ?_⟩
    have : b ∈ s.filter P := Finset.mem_filter.2 hb
    rw [ha] at this
    exact Finset.mem_singleton.1 this
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ha, fun b hb => hu b (Finset.mem_filter.1 hb)⟩⟩

/-- `card_filter_eq_one_iff` with the decidability instance as an explicit argument (unified, not synthesized). -/
theorem card_filter_eq_one_iff' {α : Type} (s : Finset α) (P : α → Prop) (d : DecidablePred P) :
    (@Finset.filter α P d s).card = 1 ↔ ∃! a, a ∈ s ∧ P a := card_filter_eq_one_iff s P

end Bridge

/-! ## Every perfect matching of a triangle expansion crosses the triangle -/

section Crosses

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem tE_left_inl (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (g : E) :
    (triangleExpansion G c v).left (Sum.inl g) = reattach v (c g) (G.left g) := rfl
theorem tE_right_inl (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (g : E) :
    (triangleExpansion G c v).right (Sum.inl g) = reattach v (c g) (G.right g) := rfl
theorem tE_left_inr (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (i : Fin 3) :
    (triangleExpansion G c v).left (Sum.inr i) = triangleTip v (i + 1) := rfl
theorem tE_right_inr (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (i : Fin 3) :
    (triangleExpansion G c v).right (Sum.inr i) = triangleTip v (i + 2) := rfl

theorem tip_inj (v : V) (i j : Fin 3) : triangleTip v i = triangleTip v j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [triangleTip]

theorem mem_tri (v : V) (x : V ⊕ Fin 2) : x ∈ triangleVertices v ↔ ∃ i, triangleTip v i = x := by
  simp [triangleVertices]

theorem reattach_mem (v : V) (i : Fin 3) (w : V) :
    reattach v i w ∈ triangleVertices v ↔ w = v := by
  rw [mem_tri]
  by_cases h : w = v
  · simp only [reattach, h, if_true, iff_true]
    exact ⟨i, rfl⟩
  · simp only [reattach, h, if_false, iff_false]
    rintro ⟨k, hk⟩
    fin_cases k <;> simp [triangleTip] at hk
    exact h hk.symm

theorem old_crosses (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (g : E) :
    (triangleExpansion G c v).Crosses (triangleVertices v) (Sum.inl g) ↔
      (G.left g = v ∨ G.right g = v) := by
  have hl := G.loopless g
  unfold LooplessGraph.Crosses
  rw [tE_left_inl, tE_right_inl, reattach_mem, reattach_mem]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, fun h' => hl (h.trans h'.symm)⟩
    · exact Or.inr ⟨fun h' => hl (h'.trans h.symm), h⟩

theorem old_incident_tip (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (g : E) (j : Fin 3)
    (h : (triangleExpansion G c v).Incident (triangleTip v j) (Sum.inl g)) :
    G.left g = v ∨ G.right g = v := by
  unfold LooplessGraph.Incident at h
  rw [tE_left_inl, tE_right_inl] at h
  rcases h with h | h
  · left; rw [← reattach_mem v (c g), h]; exact (mem_tri v _).2 ⟨j, rfl⟩
  · right; rw [← reattach_mem v (c g), h]; exact (mem_tri v _).2 ⟨j, rfl⟩

theorem tri_incident (G : LooplessGraph V E) (c : E → Fin 3) (v : V) (i j : Fin 3) :
    (triangleExpansion G c v).Incident (triangleTip v j) (Sum.inr i) ↔ i ≠ j := by
  unfold LooplessGraph.Incident
  rw [tE_left_inr, tE_right_inr, tip_inj, tip_inj]
  revert i j; decide

theorem no_A : ∀ A : Finset (Fin 3), ¬ ∀ j, (A.filter (· ≠ j)).card = 1 := by decide

theorem expansion_crosses (G : LooplessGraph V E) (c : E → Fin 3) (v : V)
    (M : (triangleExpansion G c v).Matching) :
    ∃ g ∈ M.val, (triangleExpansion G c v).Crosses (triangleVertices v) g := by
  classical
  by_contra hno
  push_neg at hno
  apply no_A (Finset.univ.filter (fun i => (Sum.inr i : E ⊕ Fin 3) ∈ M.val))
  intro j
  rw [card_filter_eq_one_iff]
  obtain ⟨g, ⟨hgM, hginc⟩, hu⟩ := M.2 (triangleTip v j)
  rcases g with g | i
  · exact absurd ((old_crosses G c v g).2 (old_incident_tip G c v g j hginc)) (hno _ hgM)
  · refine ⟨i, ⟨by simp [hgM], (tri_incident G c v i j).1 hginc⟩, ?_⟩
    rintro i' ⟨hi', hne⟩
    have := hu (Sum.inr i') ⟨by simpa using hi', (tri_incident G c v i' j).2 hne⟩
    exact Sum.inr_injective this

theorem cutMass_indicator {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (H : LooplessGraph V' E') (S : Finset V') (M : H.Matching) :
    H.cutMass (H.indicator M) S = (((H.cut S).filter (· ∈ M.val)).card : ℝ) := by
  unfold LooplessGraph.cutMass LooplessGraph.indicator
  rw [Finset.sum_boole]

end Crosses

/-! ## The relabelling and the vertex bijection -/

section Transport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `j ↦ c (e3 j)`. -/
def sigFun (c : E → Fin 3) (e3 : Fin 3 → E) : Fin 3 → Fin 3 := fun j => c (e3 j)

theorem sig_bijective (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (v : V) (e3 : Fin 3 → E)
    (hinc : ∀ g, v ∈ ends g ↔ ∃ i, e3 i = g) (c : E → Fin 3) (hc : LocalLabels (toG ends hl) v c) :
    Function.Bijective (sigFun c e3) := by
  have hsurj : Function.Surjective (sigFun c e3) := by
    intro i
    obtain ⟨g, ⟨hinc', hci⟩, -⟩ := hc i
    obtain ⟨j, rfl⟩ := (hinc g).1 ((mem_iff_incident ends hl v g).2 hinc')
    exact ⟨j, hci⟩
  exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩

/-- Reader edges to frozen edges. -/
def psi (σ : Fin 3 ≃ Fin 3) : E ⊕ Fin 3 ≃ E ⊕ Fin 3 := Equiv.sumCongr (Equiv.refl E) σ

/-- `y ↦ y ∘ psi`. -/
def Psi (σ : Fin 3 ≃ Fin 3) : ((E ⊕ Fin 3) → ℝ) ≃ₗ[ℝ] ((E ⊕ Fin 3) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (psi σ)

@[simp] theorem Psi_apply (σ : Fin 3 ≃ Fin 3) (y : (E ⊕ Fin 3) → ℝ) (g : E ⊕ Fin 3) :
    Psi σ y g = y (psi σ g) := rfl

/-- The hypotheses of reader B's lemma, with OpenAI's labelling `c`. -/
structure Hyp (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (v : V) (e3 : Fin 3 → E) (u : Fin 3 → V)
    (idx : E → Fin 3) (c : E → Fin 3) : Prop where
  inj : Function.Injective e3
  hinc : ∀ g, v ∈ ends g ↔ ∃ i, e3 i = g
  hends : ∀ i, ends (e3 i) = s(v, u i)
  hidx : ∀ i, idx (e3 i) = i
  hc : LocalLabels (toG ends hl) v c

/-- The permutation `sig`. -/
def sig {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E} {u : Fin 3 → V}
    {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective _ (sig_bijective ends hl v e3 h.hinc c h.hc)

theorem localEdge_sig {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c) (j : Fin 3) :
    localEdge (toG ends hl) c v h.hc (sig h j) = e3 j := by
  have hspec := Classical.choose_spec (h.hc (sig h j))
  symm
  exact hspec.2 (e3 j) ⟨(mem_iff_incident ends hl v (e3 j)).1 ((h.hinc _).2 ⟨j, rfl⟩), rfl⟩

/-- (T1) Reader B's map is OpenAI's `localExtension` followed by the relabelling. -/
theorem map_transport {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c) (x : E → ℝ) :
    ReaderB.liftLin e3 x = Psi (sig h) (localExtension (toG ends hl) c v h.hc x) := by
  funext g
  rcases g with g | j
  · rfl
  · show x (e3 j) = x (localEdge (toG ends hl) c v h.hc (sig h j))
    rw [localEdge_sig h j]

theorem psi_inl (σ : Fin 3 ≃ Fin 3) (g : E) : psi σ (Sum.inl g) = (Sum.inl g : E ⊕ Fin 3) := rfl
theorem psi_inr (σ : Fin 3 ≃ Fin 3) (j : Fin 3) : psi (E := E) σ (Sum.inr j) = Sum.inr (σ j) := rfl

/-- Frozen vertices to reader vertices. -/
def phi (v : V) (σ : Fin 3 ≃ Fin 3) : V ⊕ Fin 2 → {w : V // w ≠ v} ⊕ Fin 3
  | Sum.inl w => if hw : w = v then Sum.inr (σ.symm 0) else Sum.inl ⟨w, hw⟩
  | Sum.inr k => Sum.inr (σ.symm k.succ)

/-- Reader vertices to frozen vertices. -/
def phiInv (v : V) (σ : Fin 3 ≃ Fin 3) : {w : V // w ≠ v} ⊕ Fin 3 → V ⊕ Fin 2
  | Sum.inl w => Sum.inl w.1
  | Sum.inr j => triangleTip v (σ j)

theorem phi_tip (v : V) (σ : Fin 3 ≃ Fin 3) (i : Fin 3) :
    phi v σ (triangleTip v i) = Sum.inr (σ.symm i) := by
  fin_cases i <;> simp [phi, triangleTip]

def phiE (v : V) (σ : Fin 3 ≃ Fin 3) : V ⊕ Fin 2 ≃ {w : V // w ≠ v} ⊕ Fin 3 where
  toFun := phi v σ
  invFun := phiInv v σ
  left_inv x := by
    rcases x with w | k
    · by_cases hw : w = v
      · subst hw; simp [phi, phiInv, triangleTip]
      · simp [phi, phiInv, hw]
    · fin_cases k <;> simp [phi, phiInv, triangleTip]
  right_inv y := by
    rcases y with w | j
    · simp [phi, phiInv, w.2]
    · show phi v σ (triangleTip v (σ j)) = _
      rw [phi_tip, Equiv.symm_apply_apply]

theorem fin3_pair (σ : Fin 3 ≃ Fin 3) (i : Fin 3) :
    s(σ.symm (σ i + 1), σ.symm (σ i + 2)) = s(i + 1, i + 2) := by
  have key : ∀ a b i : Fin 3, a ≠ b → a ≠ i → b ≠ i → s(a, b) = s(i + 1, i + 2) := by decide
  have h12 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have h1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have h2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  apply key
  · exact σ.symm.injective.ne (h12 _)
  · intro heq; have := congrArg σ heq; rw [Equiv.apply_symm_apply] at this; exact h1 _ this
  · intro heq; have := congrArg σ heq; rw [Equiv.apply_symm_apply] at this; exact h2 _ this

theorem old_vertex {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c) (g : E) (w : V)
    (hw : w ∈ ends g) (d : Decidable (w = v)) :
    @dite ({w : V // w ≠ v} ⊕ Fin 3) (w = v) d (fun _ => Sum.inr (idx g)) (fun hne => Sum.inl ⟨w, hne⟩) =
      phi v (sig h) (reattach v (c g) w) := by
  by_cases hwv : w = v
  · rw [dif_pos hwv]
    have hv : v ∈ ends g := hwv ▸ hw
    obtain ⟨j, rfl⟩ := (h.hinc g).1 hv
    have : reattach v (c (e3 j)) w = triangleTip v (c (e3 j)) := if_pos hwv
    rw [this, phi_tip, h.hidx]
    congr 1
    rw [Equiv.eq_symm_apply]; rfl
  · rw [dif_neg hwv, show reattach v (c g) w = Sum.inl w from if_neg hwv]
    simp [phi, hwv]

/-- The reader's `G'` is the frozen expansion, relabelled. -/
theorem endsP_eq {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c) (g : E ⊕ Fin 3) :
    ReaderB.endsP ends v idx g =
      s(phi v (sig h) ((triangleExpansion (toG ends hl) c v).left (psi (sig h) g)),
        phi v (sig h) ((triangleExpansion (toG ends hl) c v).right (psi (sig h) g))) := by
  rcases g with g | i
  · have hLm : (toG ends hl).left g ∈ ends g := by
      rw [toG_ends ends hl g]; exact Sym2.mem_mk_left _ _
    have hRm : (toG ends hl).right g ∈ ends g := by
      rw [toG_ends ends hl g]; exact Sym2.mem_mk_right _ _
    rw [psi_inl, tE_left_inl, tE_right_inl]
    simp only [ReaderB.endsP]
    conv_lhs => rw [toG_ends ends hl g]
    simp only [Sym2.map_mk]
    rw [old_vertex h g _ hLm, old_vertex h g _ hRm]
  · rw [psi_inr, tE_left_inr, tE_right_inr, phi_tip, phi_tip]
    simp only [ReaderB.endsP]
    rw [← fin3_pair (sig h) i, Sym2.map_mk]

theorem mem_endsP_iff {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c)
    (w : {w : V // w ≠ v} ⊕ Fin 3) (g : E ⊕ Fin 3) :
    w ∈ ReaderB.endsP ends v idx g ↔
      (triangleExpansion (toG ends hl) c v).Incident ((phiE v (sig h)).symm w) (psi (sig h) g) := by
  rw [endsP_eq h g, Sym2.mem_iff]
  unfold LooplessGraph.Incident
  have key : ∀ x, w = phi v (sig h) x ↔ x = (phiE v (sig h)).symm w := fun x => by
    rw [Equiv.eq_symm_apply]; exact ⟨fun e => e.symm, fun e => e.symm⟩
  rw [key, key]

theorem pm_iff {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c)
    (M : Finset (E ⊕ Fin 3)) :
    M ∈ ReaderB.PM (ReaderB.endsP ends v idx) ↔
      (triangleExpansion (toG ends hl) c v).IsPerfectMatching (M.map (psi (sig h)).toEmbedding) := by
  unfold ReaderB.PM LooplessGraph.IsPerfectMatching
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hM x
    obtain ⟨g, ⟨hgM, hgw⟩, hu⟩ := (card_filter_eq_one_iff' _ _ _).1 (hM (phiE v (sig h) x))
    rw [mem_endsP_iff h, Equiv.symm_apply_apply] at hgw
    refine ⟨psi (sig h) g, ⟨Finset.mem_map_of_mem _ hgM, hgw⟩, ?_⟩
    rintro g'' ⟨hg''M, hg''inc⟩
    rw [Finset.mem_map_equiv] at hg''M
    have := hu ((psi (sig h)).symm g'') ⟨hg''M, by
      rw [mem_endsP_iff h, Equiv.symm_apply_apply, Equiv.apply_symm_apply]; exact hg''inc⟩
    rw [← this, Equiv.apply_symm_apply]
  · intro hP w
    rw [card_filter_eq_one_iff' _ _ _]
    obtain ⟨g'', ⟨hg''M, hinc⟩, hu⟩ := hP ((phiE v (sig h)).symm w)
    rw [Finset.mem_map_equiv] at hg''M
    refine ⟨(psi (sig h)).symm g'', ⟨hg''M, by rw [mem_endsP_iff h, Equiv.apply_symm_apply]; exact hinc⟩, ?_⟩
    rintro g ⟨hgM, hgw⟩
    rw [mem_endsP_iff h] at hgw
    have := hu (psi (sig h) g) ⟨Finset.mem_map_of_mem _ hgM, hgw⟩
    rw [← this, Equiv.symm_apply_apply]

/-- (T1, T2) Reader B's polytope of `G'` is the frozen one, relabelled. -/
theorem poly_transport {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c) :
    (fun M : Finset (E ⊕ Fin 3) => ReaderB.ind M) '' ↑(ReaderB.PM (ReaderB.endsP ends v idx)) =
      Psi (sig h) '' Set.range (triangleExpansion (toG ends hl) c v).indicator ∧
    ReaderB.Poly (ReaderB.endsP ends v idx) =
      Psi (sig h) '' (triangleExpansion (toG ends hl) c v).polytope := by
  have hv : (fun M : Finset (E ⊕ Fin 3) => ReaderB.ind M) '' ↑(ReaderB.PM (ReaderB.endsP ends v idx)) =
      Psi (sig h) '' Set.range (triangleExpansion (toG ends hl) c v).indicator := by
    ext y
    constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨_, ⟨⟨M.map (psi (sig h)).toEmbedding, (pm_iff h M).1 hM⟩, rfl⟩, ?_⟩
      funext g
      rw [Psi_apply]
      unfold LooplessGraph.indicator ReaderB.ind
      by_cases hg : g ∈ M <;> simp [hg]
    · rintro ⟨_, ⟨M'', rfl⟩, rfl⟩
      have hmm : (M''.val.map (psi (sig h)).symm.toEmbedding).map (psi (sig h)).toEmbedding = M''.val := by
        ext a; simp [Finset.mem_map_equiv]
      refine ⟨M''.val.map (psi (sig h)).symm.toEmbedding, ?_, ?_⟩
      · show _ ∈ ReaderB.PM _
        rw [pm_iff h, hmm]; exact M''.2
      · funext g
        rw [Psi_apply]
        unfold LooplessGraph.indicator ReaderB.ind
        by_cases hg : psi (sig h) g ∈ M''.val <;> simp [hg, Finset.mem_map_equiv]
  refine ⟨hv, ?_⟩
  have himg := (Psi (sig h)).toLinearMap.image_convexHull
    (Set.range (triangleExpansion (toG ends hl) c v).indicator)
  rw [LinearEquiv.coe_coe] at himg
  unfold ReaderB.Poly LooplessGraph.polytope
  rw [hv, himg]

/-- (T2) Reader B's cut sum is the frozen cut mass, relabelled. -/
theorem cut_transport {ends : E → Sym2 V} {hl : ∀ e, ¬ (ends e).IsDiag} {v : V} {e3 : Fin 3 → E}
    {u : Fin 3 → V} {idx : E → Fin 3} {c : E → Fin 3} (h : Hyp ends hl v e3 u idx c)
    (y : (E ⊕ Fin 3) → ℝ) :
    ∑ g ∈ ReaderB.cut (ReaderB.endsP ends v idx) {t | ∃ i : Fin 3, t = Sum.inr i}, y g =
      (triangleExpansion (toG ends hl) c v).cutMass ((Psi (sig h)).symm y) (triangleVertices v) := by
  have hsymm : (Psi (sig h)).symm y = fun g => y ((psi (sig h)).symm g) := by
    rw [LinearEquiv.symm_apply_eq]; funext g; simp
  have hT : ∀ x, phi v (sig h) x ∈ {t : {w : V // w ≠ v} ⊕ Fin 3 | ∃ i : Fin 3, t = Sum.inr i} ↔
      x ∈ triangleVertices v := by
    intro x
    rw [mem_tri]
    constructor
    · rintro ⟨i, hi⟩
      have hx : x = phiInv v (sig h) (Sum.inr i) := by
        rw [← hi]; exact ((phiE v (sig h)).symm_apply_apply x).symm
      exact ⟨sig h i, hx.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(sig h).symm k, phi_tip v (sig h) k⟩
  have hcut : ∀ g, g ∈ ReaderB.cut (ReaderB.endsP ends v idx) {t | ∃ i : Fin 3, t = Sum.inr i} ↔
      psi (sig h) g ∈ (triangleExpansion (toG ends hl) c v).cut (triangleVertices v) := by
    intro g
    unfold ReaderB.cut LooplessGraph.cut
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [endsP_eq h g]
    unfold LooplessGraph.Crosses
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        exact Or.inl ⟨(hT _).1 ha, fun hm => hb ((hT _).2 hm)⟩
      · subst h1; subst h2
        exact Or.inr ⟨fun hm => hb ((hT _).2 hm), (hT _).1 ha⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨_, _, rfl, (hT _).2 h1, fun hm => h2 ((hT _).1 hm)⟩
      · exact ⟨_, _, Sym2.eq_swap, (hT _).2 h2, fun hm => h1 ((hT _).1 hm)⟩
  unfold LooplessGraph.cutMass
  rw [hsymm]
  apply Finset.sum_equiv (psi (sig h)) hcut
  intro g _
  rw [Equiv.symm_apply_apply]

end Transport

end

end TFBridge

