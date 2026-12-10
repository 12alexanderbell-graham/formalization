import Readings.coboundary
import OAI.Combinatorics.Coboundary.Main
-- Run 2026-12-10T0428Z: copy of runs/2026-12-03T0028Z/O/coboundary/closure/Closure.lean with the comparator challenge
-- import replaced by OpenAI's library module (which restates the challenge's declarations), so that library theorems
-- can be used alongside it (a module cannot import both). One further change, needed to compile: the library makes
-- `Complex.Face` reducible (`attribute [reducible] Face`, OAI/Combinatorics/Coboundary/Complex.lean:113), so
-- `Fintype (X.Face i)` would resolve to `Finset.Subtype.fintype` instead of the instance used inside `Complex.norm`;
-- the two `noncomputable local instance` lines after `open Filter` restore the definitional instance, exactly as the library itself
-- does (Complex.lean:115-116, Realization.lean:364-365). Nothing else differs.

/-!
# Closure of the `coboundary` family (challenge `CoboundaryExpanders`, scope document 177)

Frozen statement: `OAI.CoboundaryExpanders.main : OAI.CoboundaryExpanders.MainStatement`
(for every `d ≥ 3` there are `D : ℕ`, `ε > 0` and complexes `X : ℕ → Complex` that are pure
`d`-dimensional and connected, with `|X_m(0)| → ∞`, top-degree at most `D` at every vertex, and
`ε · dist(f, B^i) ≤ ‖δ_i f‖` for all `m`, `i < d`, `f`).

## Bridge

The frozen `Complex` has vertices `Fin n`, contains `∅`, and its cochains live on the subtype of
faces with `i + 1` vertices; the readers' complexes are families of nonempty finsets on `ℕ`
(readers A, C) or on `Fin (n m)` (reader B). For an embedding `φ : Fin n ↪ V` we push the faces
forward, dropping `∅` (`facesV`). The bridge lemmas, proved here for every `φ`:
* `facesV` is nonempty-valued and down-closed (`facesV_nonempty`, `facesV_down`);
* its `i`-level is the image of `X.facesOf i` (`level_eq`), giving an equivalence of face types
  `eqv` under which `⊆` is preserved and reflected (`Finset.map_subset_map`);
* weights, norms and coboundaries agree under this equivalence (`weight*`, `norm*`, `cob*`);
* every frozen coboundary is carried to a reader coboundary (`cobs*`), which is the only direction
  needed: it gives `reader distance ≤ frozen distance` (`dist*`), hence the reader inequality
  `ε · dist ≤ ‖δ f‖` from the frozen one (`ε > 0`);
* frozen purity gives the readers' extra condition "every face has at most `s + 1` vertices"
  (a face lies in a top face), frozen connectedness (with `a ≠ b`) gives the readers' path
  conditions, the degree bound transfers (vertices outside the image of `φ` lie in no face), and the
  vertex counts are equal (`Finset.card_map`).

## Links

| reading theorem | status | frozen theorem used |
| --- | --- | --- |
| `ReaderA.reading_thm_1_1` | (a) closed: `closure_A_reading_thm_1_1` | `OAI.CoboundaryExpanders.main` |
| `ReaderB.reading_thm11` | (a) closed: `closure_B_reading_thm11` | `OAI.CoboundaryExpanders.main` |
| `ReaderC.reading_thm1_1` | (a) closed: `closure_C_reading_thm1_1` | `OAI.CoboundaryExpanders.main` |
| `ReaderA.reading_abstract_every_dimension` | (c) open for `d ∈ {1, 2}`: no frozen statement | `main` for `d ≥ 3` |
| `ReaderB.reading_abstract` | (c) open for `s ∈ {1, 2}`: no frozen statement | `main` for `s ≥ 3` |
| `ReaderC.reading_abstract_every_positive_dimension` | (c) open for `s ∈ {1, 2}`: no frozen statement | `main` for `s ≥ 3` |

(c) The abstract readings ("bounded-degree `𝔽₂` coboundary expanders in every positive dimension")
claim the same property in dimensions 1 and 2 (bounded-degree expander graphs with the paper's
normalised norm; two-dimensional coboundary expanders, which includes `H¹(X; 𝔽₂) = 0`). No frozen
statement covers dimensions 1, 2; this is disclosed: scope document 177 says "The graph and
two-dimensional cases used for the paper's all-positive-dimensions conclusion are separate."
Each abstract reading is proved here modulo the named missing fact (`LowDimsA`, `LowDimsB`,
`LowDimsC`: the reader's property in dimensions 1 and 2), the dimensions `≥ 3` coming from `main`.
These low-dimensional facts are results of earlier literature (expander graphs; known 2-dimensional
coboundary expanders) with the paper's weights; nothing in Mathlib provides an explicit family of
bounded-degree expander graphs, so they are out of reach of a closure.

Degeneracy check: the readers' definitions are not vacuous in the inequality: on pure `d`-complexes
the weight denominators `C(d+1, i+1) · |X(d)|` are positive for `i ≤ d`, the distance is a true
minimum (A, B use `Finset.inf'`; C uses `sInf` of a nonempty set bounded below by `0`, as the
frozen statement does). The readers' definitions agree with the frozen ones (same weights, norm,
coboundary, `B^0` = constants, purity, connectedness, degree); readers add only
"no face has more than `s + 1` vertices", which frozen purity implies.
-/

namespace CoboundaryClosure

open Filter

noncomputable local instance (X : OAI.CoboundaryExpanders.Complex) (i : ℕ) : Fintype (X.Face i) := X.instFintypeFace i
noncomputable local instance (X : OAI.CoboundaryExpanders.Complex) (i : ℕ) : DecidableEq (X.Face i) :=
  X.instDecidableEqFace i

section Generic

/-- `ReflTransGen` along a relation-preserving map (stated here to avoid the changing signature of
`Relation.ReflTransGen.lift` across Mathlib versions). -/
lemma rtg_map {α β : Type*} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

variable (X : OAI.CoboundaryExpanders.Complex) {V : Type} [DecidableEq V]
  (φ : Fin X.vertexCount ↪ V)

/-- Pushing a finset of vertices forward along `φ`. -/
def emb : Finset (Fin X.vertexCount) ↪ Finset V := ⟨Finset.map φ, Finset.map_injective φ⟩

omit [DecidableEq V] in
@[simp] lemma emb_apply (t : Finset (Fin X.vertexCount)) : emb X φ t = t.map φ := rfl

/-- The nonempty faces of `X`, pushed forward along `φ`. -/
def facesV : Finset (Finset V) := (X.faces.erase ∅).map (emb X φ)

lemma mem_facesV {σ : Finset V} :
    σ ∈ facesV X φ ↔ ∃ t ∈ X.faces, t ≠ ∅ ∧ t.map φ = σ := by
  unfold facesV
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, (Finset.mem_erase.1 ht).2, (Finset.mem_erase.1 ht).1, rfl⟩
  · rintro ⟨t, ht, hne, rfl⟩
    exact ⟨t, Finset.mem_erase.2 ⟨hne, ht⟩, rfl⟩

lemma facesV_nonempty : ∀ σ ∈ facesV X φ, σ.Nonempty := by
  intro σ h
  obtain ⟨t, -, hne, rfl⟩ := (mem_facesV X φ).1 h
  exact (Finset.nonempty_iff_ne_empty.2 hne).map

lemma facesV_down :
    ∀ σ ∈ facesV X φ, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ facesV X φ := by
  intro σ h τ hτ hne
  obtain ⟨t, ht, -, rfl⟩ := (mem_facesV X φ).1 h
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hτ
  refine (mem_facesV X φ).2 ⟨u, X.downward ht hu, ?_, rfl⟩
  rintro rfl
  simp at hne

lemma level_eq (i : ℕ) :
    (facesV X φ).filter (fun σ => σ.card = i + 1) = (X.facesOf i).map (emb X φ) := by
  ext σ
  simp only [Finset.mem_filter, mem_facesV, Finset.mem_map, OAI.CoboundaryExpanders.Complex.facesOf,
    emb_apply]
  constructor
  · rintro ⟨⟨t, ht, -, rfl⟩, hc⟩
    exact ⟨t, ⟨ht, by simpa using hc⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
    refine ⟨⟨t, ht, ?_, rfl⟩, by simp [hc]⟩
    rintro rfl
    simp at hc

/-- Faces of `X` of dimension `i` correspond to the pushed-forward faces. -/
noncomputable def eqv (i : ℕ) :
    X.Face i ≃ {σ : Finset V // σ ∈ (X.facesOf i).map (emb X φ)} :=
  Equiv.ofBijective (fun σ => ⟨σ.1.map φ, Finset.mem_map_of_mem (emb X φ) σ.2⟩)
    ⟨fun a b h => Subtype.ext (Finset.map_injective φ (congrArg Subtype.val h)),
     fun ⟨τ, hτ⟩ => by
       obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hτ
       exact ⟨⟨t, ht⟩, rfl⟩⟩

lemma card_filter_sub (s : ℕ) (σ : Finset (Fin X.vertexCount)) (p : Finset V → Prop)
    {_ : DecidablePred p} (hp : ∀ τ, p τ ↔ σ.map φ ⊆ τ) :
    (((X.facesOf s).map (emb X φ)).filter p).card =
      ((X.facesOf s).filter (fun τ => σ ⊆ τ)).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext τ
  simp [hp]

lemma deg_le (s D : ℕ) (h : ∀ a, X.topDegree s a ≤ D) (v : V) (p : Finset V → Prop)
    {_ : DecidablePred p} (hp : ∀ τ, p τ ↔ v ∈ τ) :
    (((X.facesOf s).map (emb X φ)).filter p).card ≤ D := by
  rw [Finset.filter_map, Finset.card_map]
  by_cases hv : ∃ a, φ a = v
  · obtain ⟨a, rfl⟩ := hv
    refine le_trans (le_of_eq ?_) (h a)
    unfold OAI.CoboundaryExpanders.Complex.topDegree
    congr 1
    ext τ
    simp [hp]
  · refine le_trans (le_of_eq ?_) (Nat.zero_le D)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hτ
    simp only [Function.comp_apply, hp, emb_apply, Finset.mem_map] at hτ
    obtain ⟨a, -, ha⟩ := hτ
    exact hv ⟨a, ha⟩

lemma pure_card {s : ℕ} (hp : X.Pure s) : ∀ σ ∈ facesV X φ, σ.card ≤ s + 1 := by
  intro σ h
  obtain ⟨t, ht, -, rfl⟩ := (mem_facesV X φ).1 h
  obtain ⟨τ, hτ, hsub⟩ := hp.2 t ht
  rw [Finset.card_map]
  calc t.card ≤ τ.card := Finset.card_le_card hsub
    _ = s + 1 := (Finset.mem_filter.1 hτ).2

lemma pure_sub {s : ℕ} (hp : X.Pure s) :
    ∀ σ ∈ facesV X φ, ∃ τ ∈ (X.facesOf s).map (emb X φ), σ ⊆ τ := by
  intro σ h
  obtain ⟨t, ht, -, rfl⟩ := (mem_facesV X φ).1 h
  obtain ⟨τ, hτ, hsub⟩ := hp.2 t ht
  exact ⟨τ.map φ, Finset.mem_map_of_mem (emb X φ) hτ, Finset.map_subset_map.2 hsub⟩

lemma conn (hc : X.Connected) (u v : V) (hu : ({u} : Finset V) ∈ facesV X φ)
    (hv : ({v} : Finset V) ∈ facesV X φ) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ ({a, b} : Finset V) ∈ facesV X φ) u v := by
  have key : ∀ w : V, ({w} : Finset V) ∈ facesV X φ → ∃ a, φ a = w := by
    intro w hw
    obtain ⟨t, -, -, ht⟩ := (mem_facesV X φ).1 hw
    have : w ∈ t.map φ := by rw [ht]; exact Finset.mem_singleton_self w
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 this
    exact ⟨a, ha⟩
  obtain ⟨a, rfl⟩ := key u hu
  obtain ⟨b, rfl⟩ := key v hv
  refine rtg_map φ (fun x y hxy => ⟨fun h => hxy.1 (φ.injective h), ?_⟩) (hc.2 a b)
  refine (mem_facesV X φ).2 ⟨{x, y}, hxy.2, Finset.insert_ne_empty _ _, ?_⟩
  simp [Finset.map_insert, Finset.map_singleton]

lemma vertices_nonempty (hc : X.Connected) : (X.facesOf 0).Nonempty := by
  obtain ⟨v⟩ := hc.1
  exact ⟨{v}, Finset.mem_filter.2 ⟨X.vertex_mem v, Finset.card_singleton v⟩⟩

lemma zero_mem_cob (i : ℕ) : (0 : X.Cochain i) ∈ X.coboundaries i := by
  cases i with
  | zero => exact ⟨0, rfl⟩
  | succ j =>
    refine ⟨0, ?_⟩
    funext τ
    simp [OAI.CoboundaryExpanders.Complex.coboundary]

end Generic

/-! ## Reader A (`SComplex ℕ`) -/

section A

variable (X : OAI.CoboundaryExpanders.Complex)

/-- Frozen complex as a reader-A complex on `ℕ`. -/
def toA : ReaderA.SComplex ℕ where
  faces := facesV X Fin.valEmbedding
  nonempty_of_mem := facesV_nonempty X _
  down_closed := facesV_down X _

lemma toA_face (i : ℕ) : (toA X).face i = (X.facesOf i).map (emb X Fin.valEmbedding) :=
  level_eq X _ i

noncomputable def eA (i : ℕ) : X.Face i ≃ (toA X).face i :=
  (eqv X Fin.valEmbedding i).trans (Equiv.subtypeEquivRight (fun τ => by rw [toA_face]))

lemma eA_val (i : ℕ) (σ : X.Face i) :
    ((eA X i σ) : Finset ℕ) = σ.1.map Fin.valEmbedding := rfl

lemma weightA (s i : ℕ) (σ : X.Face i) :
    (toA X).weight s i ((eA X i σ) : Finset ℕ) = X.weight s i σ := by
  unfold ReaderA.SComplex.weight OAI.CoboundaryExpanders.Complex.weight
  have e1 := congrArg Finset.card (toA_face X s)
  rw [Finset.card_map] at e1
  rw [e1]
  congr 2
  rw [toA_face X s]
  exact card_filter_sub X _ s σ.1 _ (fun τ => Iff.rfl)

lemma normA (s i : ℕ) (g : X.Cochain i) :
    (toA X).cnorm s i (g ∘ (eA X i).symm) = X.norm s i g := by
  unfold ReaderA.SComplex.cnorm OAI.CoboundaryExpanders.Complex.norm
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (eA X i).symm _ _ (fun τ => ?_)
  obtain ⟨σ, rfl⟩ := (eA X i).surjective τ
  simp only [Function.comp_apply, Equiv.symm_apply_apply, weightA]

lemma cobA (i : ℕ) (g : X.Cochain i) :
    (toA X).cobdry i (g ∘ (eA X i).symm) = (X.coboundary i g) ∘ (eA X (i + 1)).symm := by
  funext τ
  obtain ⟨τ, rfl⟩ := (eA X (i + 1)).surjective τ
  simp only [ReaderA.SComplex.cobdry, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, Function.comp_apply, Equiv.symm_apply_apply,
    OAI.CoboundaryExpanders.Complex.coboundary]
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (eA X i).symm _ _ (fun σ => ?_)
  obtain ⟨σ, rfl⟩ := (eA X i).surjective σ
  simp only [Equiv.symm_apply_apply, eA_val, Finset.map_subset_map]

lemma cobsA (i : ℕ) (a : X.Cochain i) (ha : a ∈ X.coboundaries i) :
    a ∘ (eA X i).symm ∈ (toA X).coboundaries i := by
  cases i with
  | zero =>
    obtain ⟨c, rfl⟩ := ha
    exact LinearMap.mem_range.2 ⟨c, rfl⟩
  | succ j =>
    obtain ⟨g, rfl⟩ := ha
    exact LinearMap.mem_range.2 ⟨g ∘ (eA X j).symm, cobA X j g⟩

lemma distA (s i : ℕ) (f : (toA X).Cochain i) :
    (toA X).cdist s i f ((toA X).coboundaries i) ≤
      X.distance s i (f ∘ eA X i) (X.coboundaries i) := by
  unfold OAI.CoboundaryExpanders.Complex.distance
  apply le_csInf (Set.Nonempty.image _ ⟨0, zero_mem_cob X i⟩)
  rintro _ ⟨a, ha, rfl⟩
  dsimp only
  have hmem := cobsA X i a ha
  refine le_trans (Finset.inf'_le _ (by simpa using hmem)) (le_of_eq ?_)
  rw [← normA]
  congr 1
  funext τ
  simp

theorem closure_A_dim (d : ℕ) (hd : 3 ≤ d) : ReaderA.BoundedDegreeCoboundaryExpanders d := by
  obtain ⟨D, ε, hε, X, hpc, htend, hdeg, hexp⟩ := OAI.CoboundaryExpanders.main d hd
  refine ⟨D, ε, hε, fun m => toA (X m), fun m => ⟨?_, ?_⟩, fun m => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [toA_face]; exact (vertices_nonempty _ (hpc m).2).map
  · intro u v hu hv
    exact rtg_map id (fun a b h => h.2) (conn (X m) _ (hpc m).2 u v hu hv)
  · rw [toA_face]; exact (hpc m).1.1.map
  · exact pure_card (X m) _ (hpc m).1
  · intro σ hσ
    rw [toA_face]
    exact pure_sub (X m) _ (hpc m).1 σ hσ
  · refine htend.congr (fun m => ?_)
    show _ = ((toA (X m)).face 0).card
    rw [toA_face, Finset.card_map]
  · intro m v
    show (((toA (X m)).face d).filter _).card ≤ D
    rw [toA_face]
    exact deg_le (X m) _ d D (hdeg m) v _ (fun _ => Iff.rfl)
  · intro m i hi f
    have h := hexp m i hi (f ∘ eA (X m) i)
    have hf : f = (f ∘ eA (X m) i) ∘ (eA (X m) i).symm := by funext τ; simp
    calc ε * (toA (X m)).cdist d i f ((toA (X m)).coboundaries i)
        ≤ ε * (X m).distance d i (f ∘ eA (X m) i) ((X m).coboundaries i) :=
          mul_le_mul_of_nonneg_left (distA (X m) d i f) hε.le
      _ ≤ (X m).norm d (i + 1) ((X m).coboundary i (f ∘ eA (X m) i)) := h
      _ = (toA (X m)).cnorm d (i + 1) ((toA (X m)).cobdry i f) := by
          conv_rhs => rw [hf]
          rw [cobA, normA]

theorem closure_A_reading_thm_1_1 : type_of% @ReaderA.reading_thm_1_1 :=
  closure_A_dim

/-- The missing fact for reader A's abstract reading: dimensions 1 and 2 (no frozen statement). -/
def LowDimsA : Prop :=
  ReaderA.BoundedDegreeCoboundaryExpanders 1 ∧ ReaderA.BoundedDegreeCoboundaryExpanders 2

theorem closure_A_reading_abstract_modulo (h : LowDimsA) :
    type_of% @ReaderA.reading_abstract_every_dimension := by
  intro d hd
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · interval_cases d
    · exact h.1
    · exact h.2
  · exact closure_A_dim d h3

end A

/-! ## Reader B (`SC (Fin n)`) -/

section B

variable (X : OAI.CoboundaryExpanders.Complex)

/-- Frozen complex as a reader-B complex on `Fin n`. -/
def toB : ReaderB.SC (Fin X.vertexCount) where
  faces := facesV X (Function.Embedding.refl _)
  nonempty_of_mem := facesV_nonempty X _
  down_closed := facesV_down X _

lemma toB_level (i : ℕ) :
    (toB X).level i = (X.facesOf i).map (emb X (Function.Embedding.refl _)) := by
  rw [← level_eq X (Function.Embedding.refl _) i]
  ext σ
  simp only [ReaderB.SC.level, Finset.mem_filter]
  rfl

noncomputable def eB (i : ℕ) : X.Face i ≃ (toB X).Face i :=
  (eqv X (Function.Embedding.refl _) i).trans
    (Equiv.subtypeEquivRight (fun τ => by rw [toB_level]))

lemma eB_val (i : ℕ) (σ : X.Face i) :
    ((eB X i σ) : Finset (Fin X.vertexCount)) = σ.1.map (Function.Embedding.refl _) := rfl

lemma weightB (s i : ℕ) (σ : X.Face i) : (toB X).weight s i (eB X i σ) = X.weight s i σ := by
  unfold ReaderB.SC.weight OAI.CoboundaryExpanders.Complex.weight
  have e1 := congrArg Finset.card (toB_level X s)
  rw [Finset.card_map] at e1
  rw [e1]
  congr 2
  rw [toB_level X s]
  exact card_filter_sub X _ s σ.1 _ (fun τ => Iff.rfl)

lemma normB (s i : ℕ) (g : X.Cochain i) :
    (toB X).cnorm s i (g ∘ (eB X i).symm) = X.norm s i g := by
  unfold ReaderB.SC.cnorm OAI.CoboundaryExpanders.Complex.norm
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (eB X i).symm _ _ (fun τ => ?_)
  obtain ⟨σ, rfl⟩ := (eB X i).surjective τ
  simp only [Function.comp_apply, Equiv.symm_apply_apply, weightB]

lemma cobB (i : ℕ) (g : X.Cochain i) :
    (toB X).cobound i (g ∘ (eB X i).symm) = (X.coboundary i g) ∘ (eB X (i + 1)).symm := by
  funext τ
  obtain ⟨τ, rfl⟩ := (eB X (i + 1)).surjective τ
  simp only [ReaderB.SC.cobound, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
    OAI.CoboundaryExpanders.Complex.coboundary]
  refine Fintype.sum_equiv (eB X i).symm _ _ (fun σ => ?_)
  obtain ⟨σ, rfl⟩ := (eB X i).surjective σ
  simp only [Equiv.symm_apply_apply, eB_val, Finset.map_subset_map]

lemma cobsB (i : ℕ) (a : X.Cochain i) (ha : a ∈ X.coboundaries i) :
    a ∘ (eB X i).symm ∈ (toB X).coboundaries i := by
  cases i with
  | zero =>
    obtain ⟨c, rfl⟩ := ha
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    funext τ
    simp
  | succ j =>
    obtain ⟨g, rfl⟩ := ha
    exact LinearMap.mem_range.2 ⟨g ∘ (eB X j).symm, cobB X j g⟩

lemma distB (s i : ℕ) (f : (toB X).Cochain i) :
    (toB X).cdist s i f ((toB X).coboundaries i) ≤
      X.distance s i (f ∘ eB X i) (X.coboundaries i) := by
  unfold OAI.CoboundaryExpanders.Complex.distance
  apply le_csInf (Set.Nonempty.image _ ⟨0, zero_mem_cob X i⟩)
  rintro _ ⟨a, ha, rfl⟩
  dsimp only
  have hmem := cobsB X i a ha
  refine le_trans (Finset.inf'_le _ (by simpa using hmem)) (le_of_eq ?_)
  rw [← normB]
  congr 1
  funext τ
  simp

theorem closure_B_dim (d : ℕ) (hd : 3 ≤ d) : ReaderB.BoundedDegreeCoboundaryExpanders d := by
  obtain ⟨D, ε, hε, X, hpc, htend, hdeg, hexp⟩ := OAI.CoboundaryExpanders.main d hd
  refine ⟨D, ε, hε, fun m => (X m).vertexCount, fun m => toB (X m),
    fun m => ⟨?_, ?_, ?_⟩, fun m => ?_, ?_, ?_, ?_⟩
  · rw [toB_level]; exact (hpc m).1.1.map
  · exact pure_card (X m) _ (hpc m).1
  · intro σ hσ
    rw [toB_level]
    exact pure_sub (X m) _ (hpc m).1 σ hσ
  · intro u v hu hv
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact rtg_map id (fun a b h => (SimpleGraph.fromRel_adj _ a b).2 ⟨h.1, Or.inl (by convert h.2; rfl)⟩)
      (conn (X m) _ (hpc m).2 u v hu hv)
  · refine htend.congr (fun m => ?_)
    show _ = ((toB (X m)).level 0).card
    rw [toB_level, Finset.card_map]
  · intro m v
    dsimp only
    rw [toB_level]
    convert deg_le (X m) (Function.Embedding.refl _) d D (hdeg m) v (fun τ => v ∈ τ)
      (fun _ => Iff.rfl)
  · intro m i hi f
    have h := hexp m i hi (f ∘ eB (X m) i)
    have hf : f = (f ∘ eB (X m) i) ∘ (eB (X m) i).symm := by funext τ; simp
    calc ε * (toB (X m)).cdist d i f ((toB (X m)).coboundaries i)
        ≤ ε * (X m).distance d i (f ∘ eB (X m) i) ((X m).coboundaries i) :=
          mul_le_mul_of_nonneg_left (distB (X m) d i f) hε.le
      _ ≤ (X m).norm d (i + 1) ((X m).coboundary i (f ∘ eB (X m) i)) := h
      _ = (toB (X m)).cnorm d (i + 1) ((toB (X m)).cobound i f) := by
          conv_rhs => rw [hf]
          rw [cobB, normB]

theorem closure_B_reading_thm11 : type_of% @ReaderB.reading_thm11 :=
  closure_B_dim

/-- The missing fact for reader B's abstract reading: dimensions 1 and 2 (no frozen statement). -/
def LowDimsB : Prop :=
  ReaderB.BoundedDegreeCoboundaryExpanders 1 ∧ ReaderB.BoundedDegreeCoboundaryExpanders 2

theorem closure_B_reading_abstract_modulo (h : LowDimsB) :
    type_of% @ReaderB.reading_abstract := by
  intro d hd
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · interval_cases d
    · exact h.1
    · exact h.2
  · exact closure_B_dim d h3

end B

/-! ## Reader C (`FinComplex`, vertices `ℕ`) -/

section C

variable (X : OAI.CoboundaryExpanders.Complex)

/-- Frozen complex as a reader-C complex on `ℕ`. -/
def toC : ReaderC.FinComplex where
  faces := facesV X Fin.valEmbedding
  faces_nonempty := facesV_nonempty X _
  down_closed := fun σ h τ hne hτ => facesV_down X _ σ h τ hτ hne

lemma toC_face (i : ℕ) : (toC X).faceSet i = (X.facesOf i).map (emb X Fin.valEmbedding) :=
  level_eq X _ i

noncomputable def eC (i : ℕ) : X.Face i ≃ (toC X).faceSet i :=
  (eqv X Fin.valEmbedding i).trans (Equiv.subtypeEquivRight (fun τ => by rw [toC_face]))

lemma eC_val (i : ℕ) (σ : X.Face i) :
    ((eC X i σ) : Finset ℕ) = σ.1.map Fin.valEmbedding := rfl

lemma weightC (s i : ℕ) (σ : X.Face i) :
    (toC X).weight s i ((eC X i σ) : Finset ℕ) = X.weight s i σ := by
  unfold ReaderC.FinComplex.weight OAI.CoboundaryExpanders.Complex.weight
  have e1 := congrArg Finset.card (toC_face X s)
  rw [Finset.card_map] at e1
  rw [e1]
  congr 2
  rw [toC_face X s]
  exact card_filter_sub X _ s σ.1 _ (fun τ => Iff.rfl)

lemma normC (s i : ℕ) (g : X.Cochain i) :
    (toC X).cnorm s i (g ∘ (eC X i).symm) = X.norm s i g := by
  unfold ReaderC.FinComplex.cnorm OAI.CoboundaryExpanders.Complex.norm
  refine Fintype.sum_equiv (eC X i).symm _ _ (fun τ => ?_)
  obtain ⟨σ, rfl⟩ := (eC X i).surjective τ
  simp only [Function.comp_apply, Equiv.symm_apply_apply, weightC]

lemma cnormC_nonneg (s i : ℕ) (f : (toC X).cochain i) : 0 ≤ (toC X).cnorm s i f := by
  unfold ReaderC.FinComplex.cnorm ReaderC.FinComplex.weight
  refine Finset.sum_nonneg (fun σ _ => ?_)
  split_ifs
  · positivity
  · exact le_rfl

lemma cobC (i : ℕ) (g : X.Cochain i) :
    (toC X).cobound i (g ∘ (eC X i).symm) = (X.coboundary i g) ∘ (eC X (i + 1)).symm := by
  funext τ
  obtain ⟨τ, rfl⟩ := (eC X (i + 1)).surjective τ
  simp only [ReaderC.FinComplex.cobound, Function.comp_apply, Equiv.symm_apply_apply,
    OAI.CoboundaryExpanders.Complex.coboundary]
  refine Fintype.sum_equiv (eC X i).symm _ _ (fun σ => ?_)
  obtain ⟨σ, rfl⟩ := (eC X i).surjective σ
  simp only [Equiv.symm_apply_apply, eC_val, Finset.map_subset_map]

lemma cobsC (i : ℕ) (a : X.Cochain i) (ha : a ∈ X.coboundaries i) :
    a ∘ (eC X i).symm ∈ ReaderC.FinComplex.cobBoundary (toC X) i := by
  cases i with
  | zero =>
    obtain ⟨c, rfl⟩ := ha
    exact ⟨c, fun _ => rfl⟩
  | succ j =>
    obtain ⟨g, rfl⟩ := ha
    exact ⟨g ∘ (eC X j).symm, cobC X j g⟩

lemma distC (s i : ℕ) (f : (toC X).cochain i) :
    ReaderC.FinComplex.cdist (toC X) s i f (ReaderC.FinComplex.cobBoundary (toC X) i) ≤
      X.distance s i (f ∘ eC X i) (X.coboundaries i) := by
  unfold OAI.CoboundaryExpanders.Complex.distance
  apply le_csInf (Set.Nonempty.image _ ⟨0, zero_mem_cob X i⟩)
  rintro _ ⟨a, ha, rfl⟩
  dsimp only
  have hmem := cobsC X i a ha
  unfold ReaderC.FinComplex.cdist
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨_, hmem, rfl⟩) (le_of_eq ?_)
  · rintro _ ⟨b, -, rfl⟩
    exact cnormC_nonneg X s i _
  · rw [← normC]
    dsimp only
    congr 1
    funext τ
    simp

theorem closure_C_dim (d : ℕ) (hd : 3 ≤ d) :
    ∃ (D : ℕ) (ε : ℝ) (Y : ℕ → ReaderC.FinComplex), ReaderC.FamilyOK d D ε Y := by
  obtain ⟨D, ε, hε, X, hpc, htend, hdeg, hexp⟩ := OAI.CoboundaryExpanders.main d hd
  refine ⟨D, ε, fun m => toC (X m), hε, fun m => ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := (hpc m).1.1.map (f := emb (X m) Fin.valEmbedding)
    rw [← toC_face] at hτ
    exact ⟨τ, (Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2⟩
  · intro σ hσ
    refine ⟨pure_card (X m) _ (hpc m).1 σ hσ, ?_⟩
    obtain ⟨τ, hτ, hsub⟩ := pure_sub (X m) _ (hpc m).1 σ hσ
    rw [← toC_face] at hτ
    exact ⟨τ, (Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2, hsub⟩
  · intro u v hu hv
    exact rtg_map id (fun a b h => h.2) (conn (X m) _ (hpc m).2 u v hu hv)
  · intro v
    show (((toC (X m)).faceSet d).filter _).card ≤ D
    rw [toC_face]
    exact deg_le (X m) _ d D (hdeg m) v _ (fun _ => Iff.rfl)
  · refine htend.congr (fun m => ?_)
    show _ = ((toC (X m)).faceSet 0).card
    rw [toC_face, Finset.card_map]
  · intro m i hi f
    have h := hexp m i hi (f ∘ eC (X m) i)
    have hf : f = (f ∘ eC (X m) i) ∘ (eC (X m) i).symm := by funext τ; simp
    calc ε * ReaderC.FinComplex.cdist (toC (X m)) d i f
          (ReaderC.FinComplex.cobBoundary (toC (X m)) i)
        ≤ ε * (X m).distance d i (f ∘ eC (X m) i) ((X m).coboundaries i) :=
          mul_le_mul_of_nonneg_left (distC (X m) d i f) hε.le
      _ ≤ (X m).norm d (i + 1) ((X m).coboundary i (f ∘ eC (X m) i)) := h
      _ = ReaderC.FinComplex.cnorm (toC (X m)) d (i + 1)
            (ReaderC.FinComplex.cobound (toC (X m)) i f) := by
          conv_rhs => rw [hf]
          rw [cobC, normC]

theorem closure_C_reading_thm1_1 : type_of% @ReaderC.reading_thm1_1 :=
  closure_C_dim

/-- The missing fact for reader C's abstract reading: dimensions 1 and 2 (no frozen statement). -/
def LowDimsC : Prop :=
  (∃ (D : ℕ) (ε : ℝ) (Y : ℕ → ReaderC.FinComplex), ReaderC.FamilyOK 1 D ε Y) ∧
    ∃ (D : ℕ) (ε : ℝ) (Y : ℕ → ReaderC.FinComplex), ReaderC.FamilyOK 2 D ε Y

theorem closure_C_reading_abstract_modulo (h : LowDimsC) :
    type_of% @ReaderC.reading_abstract_every_positive_dimension := by
  intro d hd
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · interval_cases d
    · exact h.1
    · exact h.2
  · exact closure_C_dim d h3

end C

end CoboundaryClosure

#print axioms CoboundaryClosure.closure_A_reading_thm_1_1
#print axioms CoboundaryClosure.closure_A_reading_abstract_modulo
#print axioms CoboundaryClosure.closure_B_reading_thm11
#print axioms CoboundaryClosure.closure_B_reading_abstract_modulo
#print axioms CoboundaryClosure.closure_C_reading_thm1_1
#print axioms CoboundaryClosure.closure_C_reading_abstract_modulo
