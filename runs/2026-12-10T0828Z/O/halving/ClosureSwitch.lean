import Closure.HalvingSwitchLemmas

/-! # Target O, family O74: closures of the three blind readings' Theorem 1.2 (uniform bound on the number of
switches `S_k(P)`) against the frozen comparator statement `OAI.PlanarHalving.power_bounds` (second conjunct)
(run 2026-12-10T0828Z).

Bridge: a reader's finite set `P` is enumerated by `P.equivFin` (`TargetO.Halving.enum`); the readers' genericity
gives OpenAI's `Generic` of the enumeration (`generic_frozen`, through the normalized form `Norm`). Each switch of the
reader's sweep sits at the slope of a unique pair `{p, q}` (distinct slopes); across that slope only `p, q` change
order in `y - s x`, so the marked set changes only when `0 < k < |P|` and exactly `k - 1` points lie strictly below
`p` at that slope (`core`), i.e. at an index pair of OpenAI's `switchCount` (`frozen_mem`). So `S_k(P)` is at most
the number of OpenAI's switch pairs (an image of that set), for every `k`, including `k = 0` and `k = |P|` where the
reader's count is `0`. The frozen constants `ε, C` are used unchanged. -/

open OAI.PlanarHalving Finset

namespace TargetO.HalvingSwitch

open TargetO.Halving
open scoped Classical

/-! ## Reader A -/

theorem normA (P : Finset (ℝ × ℝ)) (hG : ReaderA.IsGeneric P) : Norm P := by
  obtain ⟨hc, hx, hs, hseg⟩ := hG
  refine ⟨fun p hp q hq r hr hpq hpr hqr => orient_ne_zero hpq (hc p hp q hq r hr hpq hpr hqr), hx, ?_, ?_⟩
  · intro a ha b hb c hc' d hd hab hcd he
    by_contra hn
    exact hs a ha b hb c hc' d hd hab hcd (fun h => hn (fpair h))
      (cross_of_slope (hx a ha b hb hab) (hx c hc' d hd hcd) he)
  · intro a ha b hb c hc' d hd e he f hf hab hcd hef h1 h2 h3 z hz1 hz2
    exact hseg a ha b hb c hc' d hd e he f hf hab hcd hef (fun h => h1 (fpair h)) (fun h => h2 (fpair h.symm))
      (fun h => h3 (fpair h.symm)) z hz1 hz2

theorem SA_le (P : Finset (ℝ × ℝ)) (k : ℕ) (hn : Norm P) : ReaderA.S P k ≤ (SW P k).card := by
  obtain ⟨-, hx, hsl, -⟩ := hn
  unfold ReaderA.S
  calc _ ≤ ((SW P k).image (fun ij => slope (enum P ij.1) (enum P ij.2))).card := card_le_card ?_
    _ ≤ _ := card_image_le
  intro σ hσ
  obtain ⟨hσD, s₁, s₂, h1, h2, hD, hne⟩ := mem_filter.mp hσ
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hσD
  obtain ⟨hpqo, hx1⟩ := mem_filter.mp hpq
  obtain ⟨hp, hq, hpq'⟩ := mem_offDiag.mp hpqo
  have hiso : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) →
      slope a b < s₁ ∨ s₂ < slope a b := by
    intro a ha b hb hab n1 n2
    refine hD (slope a b) (mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, hb, hab⟩,
      hx a ha b hb hab⟩, rfl⟩) ?_
    intro he
    rcases hsl a ha b hb p hp q hq hab hpq' he with h | h
    · exact n1 h
    · exact n2 h
  obtain ⟨hk0, hkn, hrp, hrq⟩ := core P k hp hq hx1 hx h1 h2 hiso hne
  obtain ⟨ij, hij, hpair⟩ := frozen_mem P k hp hq hpq' hk0 hkn hrp hrq
  refine mem_image.mpr ⟨ij, hij, ?_⟩
  show slope (enum P ij.1) (enum P ij.2) = slope p q
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, slope_symm]

theorem closure_A_reading_thm_1_2 (hF : type_of% @power_bounds) : type_of% @ReaderA.reading_thm_1_2 := by
  obtain ⟨ε, hε, C, H⟩ := hF.2
  refine ⟨ε, hε, C, fun N hN P hP hG k hk => ?_⟩
  subst hP
  have hn := normA P hG
  have h1 : (ReaderA.S P k : ℝ) ≤ (switchCount (enum P) k : ℝ) := by
    rw [switchCount_eq]; exact_mod_cast SA_le P k hn
  exact h1.trans (H P.card hN (enum P) (generic_frozen P hn) k hk)

/-! ## Reader B -/

theorem normB (P : Finset (ℝ × ℝ)) (hG : ReaderB.Generic P) : Norm P := by
  obtain ⟨hc, hx, hs, hbad⟩ := hG
  refine ⟨fun p hp q hq r hr hpq hpr hqr => orient_ne_zero hpq (hc p hp q hq r hr hpq hpr hqr),
    fun a ha b hb hab h => hab (hx a ha b hb h), ?_, ?_⟩
  · intro a ha b hb c hc' d hd hab hcd he
    exact Sym2.eq_iff.mp (hs a ha b hb c hc' d hd hab hcd
      (cross_of_slope (fun h => hab (hx a ha b hb h)) (fun h => hcd (hx c hc' d hd h)) he))
  · intro a ha b hb c hc' d hd e he f hf hab hcd hef h1 h2 h3 z hz1 hz2 hz3
    exact hbad ⟨a, ha, b, hb, c, hc', d, hd, e, he, f, hf, z, hab, hcd, hef, fun h => h1 (Sym2.eq_iff.mp h),
      fun h => h2 (Sym2.eq_iff.mp h), fun h => h3 (Sym2.eq_iff.mp h), hz1, hz2, hz3⟩

theorem SB_le (P : Finset (ℝ × ℝ)) (k : ℕ) (hn : Norm P) : ReaderB.S P k ≤ (SW P k).card := by
  obtain ⟨-, hx, hsl, -⟩ := hn
  unfold ReaderB.S
  calc _ ≤ ((SW P k).image (fun ij => s(enum P ij.1, enum P ij.2))).card := card_le_card ?_
    _ ≤ _ := card_image_le
  intro e he
  obtain ⟨-, p, q, rfl, hp, hq, hpq1, δ, hδ, hsw⟩ := mem_filter.mp he
  have hsw' : ∀ s s' : ℝ, slope p q - δ < s → s < slope p q → slope p q < s' → s' < slope p q + δ →
      ¬ ReaderB.IsDeterminedSlope P s → ¬ ReaderB.IsDeterminedSlope P s' → mk P k s ≠ mk P k s' := hsw
  have hpq : p ≠ q := fun h => hpq1 (by rw [h])
  obtain ⟨η, hη, hiso⟩ := iso P hsl hp hq hpq
  obtain ⟨η', h0, hδ', hη'⟩ : ∃ η' : ℝ, 0 < η' ∧ η' < δ ∧ η' < η :=
    ⟨min δ η / 2, half_pos (lt_min hδ hη),
      lt_of_lt_of_le (half_lt_self (lt_min hδ hη)) (min_le_left _ _),
      lt_of_lt_of_le (half_lt_self (lt_min hδ hη)) (min_le_right _ _)⟩
  have hnd : ∀ s : ℝ, s ≠ slope p q → slope p q - η < s → s < slope p q + η →
      ¬ ReaderB.IsDeterminedSlope P s := by
    rintro s hs hs1 hs2 ⟨a, ha, b, hb, hab, h⟩
    exact not_det P hx hiso hs hs1 hs2 a ha b hb hab h
  have hne : mk P k (slope p q - η') ≠ mk P k (slope p q + η') :=
    hsw' _ _ (by linarith) (by linarith) (by linarith) (by linarith)
      (hnd _ (by intro h; linarith) (by linarith) (by linarith))
      (hnd _ (by intro h; linarith) (by linarith) (by linarith))
  obtain ⟨hk0, hkn, hrp, hrq⟩ := core P k hp hq hpq1 hx (s₁ := slope p q - η') (s₂ := slope p q + η')
    (by linarith) (by linarith)
    (fun a ha b hb hab n1 n2 => (hiso a ha b hb hab n1 n2).imp (fun h => by linarith) (fun h => by linarith)) hne
  obtain ⟨ij, hij, hpair⟩ := frozen_mem P k hp hq hpq hk0 hkn hrp hrq
  refine mem_image.mpr ⟨ij, hij, ?_⟩
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, Sym2.eq_swap]

theorem closure_B_readingTheorem1_2 (hF : type_of% @power_bounds) :
    type_of% @ReaderB.readingTheorem1_2 := by
  obtain ⟨ε, hε, C, H⟩ := hF.2
  refine ⟨ε, hε, C, fun N hN P hP hG k hk => ?_⟩
  subst hP
  have hn := normB P hG
  have h1 : (ReaderB.S P k : ℝ) ≤ (switchCount (enum P) k : ℝ) := by
    rw [switchCount_eq]; exact_mod_cast SB_le P k hn
  exact h1.trans (H P.card hN (enum P) (generic_frozen P hn) k hk)

/-! ## Reader C -/

theorem normC (P : Finset (ℝ × ℝ)) (hG : ReaderC.IsGeneric P) : Norm P := by
  obtain ⟨hc, hx, hs, K⟩ := hG
  refine ⟨hc, hx, ?_, ?_⟩
  · intro a ha b hb c hc' d hd hab hcd he
    have key : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a.1 < b.1 → c.1 < d.1 → slope a b = slope c d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro a ha b hb c hc d hd o1 o2 he
      by_contra hn
      exact hs a ha b hb c hc d hd o1 o2 hn (cross_of_slope o1.ne o2.ne he)
    rcases lt_or_gt_of_ne (hx a ha b hb hab) with o1 | o1 <;>
      rcases lt_or_gt_of_ne (hx c hc' d hd hcd) with o2 | o2
    · exact key a ha b hb c hc' d hd o1 o2 he
    · rcases key a ha b hb d hd c hc' o1 o2 (he.trans (slope_symm c d).symm) with h | h <;> tauto
    · rcases key b hb a ha c hc' d hd o1 o2 ((slope_symm a b).trans he) with h | h <;> tauto
    · rcases key b hb a ha d hd c hc' o1 o2 ((slope_symm a b).trans (he.trans (slope_symm c d).symm))
        with h | h <;> tauto
  · intro a ha b hb c hc d hd e he f hf hab hcd hef h1 h2 h3 z hz1 hz2 hz3
    rcases lt_or_gt_of_ne (hx a ha b hb hab) with o1 | o1 <;>
      rcases lt_or_gt_of_ne (hx c hc d hd hcd) with o2 | o2 <;>
      rcases lt_or_gt_of_ne (hx e he f hf hef) with o3 | o3
    · exact K a ha b hb c hc d hd e he f hf o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z hz1 hz2 hz3
    · exact K a ha b hb c hc d hd f hf e he o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z hz1 hz2 (by rw [segment_symm]; exact hz3)
    · exact K a ha b hb d hd c hc e he f hf o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z hz1 (by rw [openSegment_symm]; exact hz2) hz3
    · exact K a ha b hb d hd c hc f hf e he o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z hz1 (by rw [openSegment_symm]; exact hz2) (by rw [segment_symm]; exact hz3)
    · exact K b hb a ha c hc d hd e he f hf o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z (by rw [openSegment_symm]; exact hz1) hz2 hz3
    · exact K b hb a ha c hc d hd f hf e he o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z (by rw [openSegment_symm]; exact hz1) hz2 (by rw [segment_symm]; exact hz3)
    · exact K b hb a ha d hd c hc e he f hf o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z (by rw [openSegment_symm]; exact hz1) (by rw [openSegment_symm]; exact hz2) hz3
    · exact K b hb a ha d hd c hc f hf e he o1 o2 o3 (by simpa only [and_comm, or_comm] using h1)
        (by simpa only [and_comm, or_comm] using h2) (by simpa only [and_comm, or_comm] using h3)
        z (by rw [openSegment_symm]; exact hz1) (by rw [openSegment_symm]; exact hz2) (by rw [segment_symm]; exact hz3)

theorem SC_le (P : Finset (ℝ × ℝ)) (k : ℕ) (hn : Norm P) : ReaderC.switchCount P k ≤ (SW P k).card := by
  obtain ⟨-, hx, hsl, -⟩ := hn
  unfold ReaderC.switchCount
  calc _ ≤ ((SW P k).image (fun ij => ({enum P ij.1, enum P ij.2} : Finset (ℝ × ℝ)))).card :=
        card_le_card ?_
    _ ≤ _ := card_image_le
  intro T hT
  obtain ⟨hT2, p, hpT, q, hqT, hpq, ε, hε, hL, hR, hne0⟩ := mem_filter.mp hT
  have hsub := (mem_powersetCard.mp hT2).1
  have hp := hsub hpT
  have hq := hsub hqT
  have hTeq : ({p, q} : Finset (ℝ × ℝ)) = T := by
    refine eq_of_subset_of_card_le ?_ (by rw [(mem_powersetCard.mp hT2).2, card_pair hpq])
    intro x hx'
    rcases mem_insert.mp hx' with rfl | hx'
    · exact hpT
    · rw [mem_singleton.mp hx']; exact hqT
  have hσ : ReaderC.slope p q = slope p q := rfl
  rw [hσ] at hL hR hne0
  have hpq1 : p.1 ≠ q.1 := hx p hp q hq hpq
  obtain ⟨η, hη, hiso⟩ := iso P hsl hp hq hpq
  obtain ⟨η', h0, hε', hη'⟩ : ∃ η' : ℝ, 0 < η' ∧ η' < ε ∧ η' < η :=
    ⟨min ε η / 2, half_pos (lt_min hε hη),
      lt_of_lt_of_le (half_lt_self (lt_min hε hη)) (min_le_left _ _),
      lt_of_lt_of_le (half_lt_self (lt_min hε hη)) (min_le_right _ _)⟩
  have hne : mk P k (slope p q - η') ≠ mk P k (slope p q + η') := by
    intro h
    apply hne0
    have e1 := hL (slope p q - η') ⟨by linarith, by linarith⟩ (slope p q - ε / 2) ⟨by linarith, by linarith⟩
    have e2 := hR (slope p q + η') ⟨by linarith, by linarith⟩ (slope p q + ε / 2) ⟨by linarith, by linarith⟩
    exact e1.symm.trans (h.trans e2)
  obtain ⟨hk0, hkn, hrp, hrq⟩ := core P k hp hq hpq1 hx (s₁ := slope p q - η') (s₂ := slope p q + η')
    (by linarith) (by linarith)
    (fun a ha b hb hab n1 n2 => (hiso a ha b hb hab n1 n2).imp (fun h => by linarith) (fun h => by linarith)) hne
  obtain ⟨ij, hij, hpair⟩ := frozen_mem P k hp hq hpq hk0 hkn hrp hrq
  refine mem_image.mpr ⟨ij, hij, ?_⟩
  rw [← hTeq]
  rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, pair_comm]

theorem closure_C_reading_O74_thm12 (hF : type_of% @power_bounds) :
    type_of% @ReaderC.reading_O74_thm12 := by
  obtain ⟨ε, hε, C, H⟩ := hF.2
  refine ⟨ε, hε, C, fun N hN P hP hG k hk => ?_⟩
  subst hP
  have hn := normC P hG
  have h1 : (ReaderC.switchCount P k : ℝ) ≤ (switchCount (enum P) k : ℝ) := by
    rw [switchCount_eq]; exact_mod_cast SC_le P k hn
  exact h1.trans (H P.card hN (enum P) (generic_frozen P hn) k hk)

end TargetO.HalvingSwitch

#print axioms TargetO.HalvingSwitch.closure_A_reading_thm_1_2
#print axioms TargetO.HalvingSwitch.closure_B_readingTheorem1_2
#print axioms TargetO.HalvingSwitch.closure_C_reading_O74_thm12
