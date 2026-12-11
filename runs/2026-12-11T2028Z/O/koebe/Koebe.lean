import Closure.KoebeW2
import Closure.KoebeW3
import Closure.KoebeW4

/-!
# O100 closure round (run 2026-12-11T2028Z, auditor): the nine reading claims from the frozen theorems

For readers A, B, C: Koebe's circle-domain theorem (paper 1, Theorem 1.1) and both sentences of
paper 2's Theorem 1.1 (removable boundary ⇒ rigid), each derived from OpenAI's frozen
`koebe_circle_domain` and `removability_implies_rigidity` through the bridges of writers W1–W4.
-/

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint
open Set

/-! ### Glue -/

theorem bijOn_of_equiv {f : Sphere → Sphere} {U V : Set Sphere}
    (h : IsConformalEquivalence f U V) : BijOn f U V := by
  obtain ⟨-, hmaps, g, -, hgmaps, hgf, hfg⟩ := h
  exact InvOn.bijOn ⟨hgf, hfg⟩ hmaps hgmaps

theorem mapsTo_inv {f g : Sphere → Sphere} {U V : Set Sphere} (hf : BijOn f U V)
    (hinv : InvOn g f U V) : MapsTo g V U := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
  rw [hinv.1 hx]; exact hx

theorem frontier_compl_open (U : Set Sphere) : IsOpen (frontier U)ᶜ :=
  isClosed_frontier.isOpen_compl

/-- Any of the readers' removability notions yields the frozen one, given that a frozen conformal map
is holomorphic or conformal in the reader's sense and the reader's Möbius maps are frozen Möbius maps. -/
theorem removable_of {E : Set Sphere} (hc : IsCompact E)
    (P : (Sphere ≃ₜ Sphere) → Prop)
    (hP : ∀ h : Sphere ≃ₜ Sphere, IsConformalOn h Eᶜ → P h)
    (hM : ∀ h : Sphere ≃ₜ Sphere, P h → ∃ M : Mobius, ∀ p, h p = M • p) :
    IsConformallyRemovable E :=
  ⟨hc, fun h _ hconf ↦ hM h (hP h hconf)⟩

/-! ### Reader A -/

theorem A_koebe (H : type_of% @OAI.Problem047.koebe_circle_domain) :
    type_of% @ReaderA.reading_koebe_thm_1_1 := by
  intro G hGo hGc
  obtain ⟨V, f, hV, hf⟩ := H G hGo hGc
  exact ⟨V, (readerA_circle_iff V).1 hV, f,
    fun p hp ↦ readerA_hol_of_conf (hf.1 p hp), bijOn_of_equiv hf⟩

theorem A_removable {E : Set Sphere} (h : ReaderA.ConformallyRemovable E) :
    IsConformallyRemovable E :=
  removable_of h.1 (fun h ↦ ReaderA.IsMobius h)
    (fun k hk ↦ h.2 k (fun p hp ↦ readerA_hol_of_conf (hk p hp)))
    (fun k hk ↦ by
      obtain ⟨M, hM⟩ := (readerA_isMobius_iff k).1 hk
      exact ⟨M, hM⟩)

theorem A_rigid_second (H : type_of% @OAI.Problem047.removability_implies_rigidity) :
    type_of% @ReaderA.reading_rigidity_thm_1_1_second := by
  intro Ω Ω' f hΩ hΩ' hrem hf
  have hΩf := (readerA_circle_iff Ω).2 hΩ
  have hΩ'f := (readerA_circle_iff Ω').2 hΩ'
  have heq : IsConformalEquivalence f Ω Ω' :=
    conformalEquivalence_of_holAtF hΩf.1 hΩ'f.1 hf.2 (fun p hp ↦ holAtF_of_readerA (hf.1 p hp))
  obtain ⟨M, hM⟩ := H Ω Ω' f hΩf hΩ'f (A_removable hrem) heq
  exact ⟨fun p ↦ M • p, (readerA_isMobius_iff _).2 ⟨M, fun _ ↦ rfl⟩, fun p hp ↦ hM p hp⟩

theorem A_rigid_first (H : type_of% @OAI.Problem047.removability_implies_rigidity) :
    type_of% @ReaderA.reading_rigidity_thm_1_1_first := by
  intro Ω hΩ hrem
  exact ⟨hΩ, fun Ω' f hΩ' hf ↦ A_rigid_second H Ω Ω' f hΩ hΩ' hrem hf⟩

/-! ### Reader B -/

theorem B_koebe (H : type_of% @OAI.Problem047.koebe_circle_domain) :
    type_of% @ReaderB.reading_koebe_thm1_1 := by
  intro G hGo hGc
  obtain ⟨V, f, hV, hf⟩ := H G hGo hGc
  exact ⟨V, (readerB_circle_iff V).1 hV, f, bijOn_of_equiv hf,
    fun p hp ↦ readerB_hol_of_conf hGo hp (hf.1 p hp)⟩

theorem B_removable {E : Set Sphere} (h : ReaderB.IsConformallyRemovable E) :
    IsConformallyRemovable E :=
  removable_of h.1 (fun h ↦ ReaderB.IsMobius h)
    (fun k hk ↦ h.2 k (fun p hp ↦
      readerB_hol_of_conf h.1.isClosed.isOpen_compl hp (hk p hp)))
    (fun k hk ↦ hk)

theorem B_rigid_second (H : type_of% @OAI.Problem047.removability_implies_rigidity) :
    type_of% @ReaderB.reading_removable_thm1_1_second := by
  intro Ω Ω' hΩ hΩ' hrem f hf
  have hΩf := (readerB_circle_iff Ω).2 hΩ
  have hΩ'f := (readerB_circle_iff Ω').2 hΩ'
  have heq : IsConformalEquivalence f Ω Ω' :=
    conformalEquivalence_of_holAtF hΩf.1 hΩ'f.1 hf.1 (fun p hp ↦ holAtF_of_readerB (hf.2 p hp))
  obtain ⟨M, hM⟩ := H Ω Ω' f hΩf hΩ'f (B_removable hrem) heq
  exact ⟨fun p ↦ M • p, ⟨M, fun _ ↦ rfl⟩, fun p hp ↦ hM p hp⟩

theorem B_rigid_first (H : type_of% @OAI.Problem047.removability_implies_rigidity) :
    type_of% @ReaderB.reading_removable_thm1_1_first := by
  intro Ω hΩ hrem
  exact ⟨hΩ, fun Ω' hΩ' f hf ↦ B_rigid_second H Ω Ω' hΩ hΩ' hrem f hf⟩

/-! ### Reader C -/

theorem C_koebe (H : type_of% @OAI.Problem047.koebe_circle_domain) :
    type_of% @ReaderC.reading_O100_paper1_thm1_1 := by
  intro G hG
  obtain ⟨V, f, hV, hf⟩ := H G hG.2.2 hG.2.1
  obtain ⟨hfc, hmaps, g, hgc, hgmaps, hgf, hfg⟩ := hf
  exact ⟨V, (readerC_circle_iff V).1 hV, f, g, InvOn.bijOn ⟨hgf, hfg⟩ hmaps hgmaps, ⟨hgf, hfg⟩,
    fun p hp ↦ readerC_conf_of_conf (hfc p hp), fun q hq ↦ readerC_conf_of_conf (hgc q hq)⟩

theorem C_removable {E : Set Sphere} (h : ReaderC.IsConformallyRemovable E) :
    IsConformallyRemovable E :=
  removable_of h.1 (fun h ↦ ∃ M, ReaderC.IsMobius M ∧ ∀ z, h z = M z)
    (fun k hk ↦ h.2 k (fun p hp ↦ readerC_conf_of_conf (hk p hp)))
    (fun k hk ↦ by
      obtain ⟨M, hM, hkM⟩ := hk
      obtain ⟨g, hg⟩ := (readerC_isMobius_iff M).1 hM
      exact ⟨g, fun p ↦ (hkM p).trans (hg p)⟩)

theorem C_rigid_second (H : type_of% @OAI.Problem047.removability_implies_rigidity) :
    type_of% @ReaderC.reading_O100_paper2_thm1_1_sentence2 := by
  intro G G' hG hG' hrem f g hbij hinv hf hg
  have hGf := (readerC_circle_iff G).2 hG
  have hG'f := (readerC_circle_iff G').2 hG'
  have heq : IsConformalEquivalence f G G' :=
    ⟨fun p hp ↦ conf_of_readerC_conf (hf p hp), hbij.mapsTo, g,
      fun q hq ↦ conf_of_readerC_conf (hg q hq), mapsTo_inv hbij hinv, hinv.1, hinv.2⟩
  obtain ⟨M, hM⟩ := H G G' f hGf hG'f (C_removable hrem) heq
  exact ⟨fun p ↦ M • p, (readerC_isMobius_iff _).2 ⟨M, fun _ ↦ rfl⟩, fun p hp ↦ hM p hp⟩

theorem C_rigid_first (H : type_of% @OAI.Problem047.removability_implies_rigidity) :
    type_of% @ReaderC.reading_O100_paper2_thm1_1_sentence1 := by
  intro G hG hrem
  exact ⟨hG, fun G' hG' f g hbij hinv hf hg ↦ C_rigid_second H G G' hG hG' hrem f g hbij hinv hf hg⟩

end KoebeClosure
