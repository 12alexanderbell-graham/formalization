import Closure.SingleFoldCorCore

/-!
# O24: every reader's Corollary from that reader's Theorem 1.1 (run 2026-12-18T0627Z)

`corA : type_of% @ReaderA.reading_thm_1_1 → type_of% @ReaderA.reading_corollary`, and likewise `corB`, `corC`.
Each reader encodes input polynomials as term lists in its own way (A: exponent lists read with `getD`, `C c * ∏ Xᵢ^eᵢ`;
B: exponent functions, `monomial`; C: exponent lists, `monomial`); `SingleFoldCor.dec_Lst` handles all three through
the term map `τ`. With `TargetO.SingleFold.{A,B,C}_thm` (frozen ⇒ Theorem 1.1, run 2026-11-27T0628Z) this closes the
Corollary from the frozen `OAI.SingleFold.main` (`Closure.SingleFoldCor`).
-/

namespace SingleFoldCor

open MvPolynomial

variable {m : ℕ}

theorem getD_ofFn (f : Fin (m + 1) → ℕ) (i : Fin (m + 1)) : (List.ofFn f).getD (i : ℕ) 0 = f i := by
  have h : (i : ℕ) < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_ofFn]

theorem prod_X_pow (s : Fin (m + 1) →₀ ℕ) :
    (∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℤ) ^ (s i)) =
      s.prod fun n e => (X n : MvPolynomial (Fin (m + 1)) ℤ) ^ e :=
  (Finsupp.prod_fintype s _ (fun _ => pow_zero _)).symm

/-- The fixed part of the list, from the support of `Q`. -/
theorem hQ_gen {T : Type*} (enc : (Fin (m + 1) →₀ ℕ) → T) (τ : T × ℤ → MvPolynomial (Fin (m + 1)) ℤ)
    (hτ : ∀ s c, τ (enc s, c) = monomial s c) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ((((Q P).support.toList.map fun s => (enc s, (Q P).coeff s))).map τ).sum = Q P := by
  rw [List.map_map]
  have e : (τ ∘ fun s => (enc s, (Q P).coeff s)) = fun s => monomial s ((Q P).coeff s) :=
    funext fun s => hτ s _
  rw [e, Finset.sum_map_toList]
  exact (as_sum (Q P)).symm

theorem t1_eq : (monomial (Finsupp.single (Fin.last m) 1) (-2) : MvPolynomial (Fin (m + 1)) ℤ) =
    C (-2) * X (Fin.last m) := by
  rw [X, C_mul_monomial, mul_one]

theorem t2_eq : (monomial 0 1 : MvPolynomial (Fin (m + 1)) ℤ) = 1 := by
  rw [← C_apply, C_1]

/-- From a reader's Theorem 1.1 at `n = 1`, `S = K`: zeros iff membership, and uniqueness. -/
theorem rep_of_encard {P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ}
    (hP : ∀ a : Fin 1 → ℕ, (a ∈ K → {w : Fin m → ℕ | ev P a w = 0}.encard = 1) ∧
      (a ∉ K → {w : Fin m → ℕ | ev P a w = 0}.encard = 0)) :
    (∀ a, a ∈ K ↔ ∃ w, ev P a w = 0) ∧ (∀ a w v, ev P a w = 0 → ev P a v = 0 → w = v) := by
  constructor
  · intro a
    by_cases ha : a ∈ K
    · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 ((hP a).1 ha)
      refine ⟨fun _ => ⟨x, ?_⟩, fun _ => ha⟩
      have : x ∈ ({x} : Set (Fin m → ℕ)) := rfl
      rw [← hx] at this; exact this
    · have h0 := Set.encard_eq_zero.1 ((hP a).2 ha)
      refine ⟨fun h => absurd h ha, fun ⟨w, hw⟩ => ?_⟩
      have : w ∈ {w : Fin m → ℕ | ev P a w = 0} := hw
      rw [h0] at this; exact absurd this (Set.notMem_empty w)
  · intro a w v hw hv
    by_cases ha : a ∈ K
    · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 ((hP a).1 ha)
      have h1 : w ∈ {w : Fin m → ℕ | ev P a w = 0} := hw
      have h2 : v ∈ {w : Fin m → ℕ | ev P a w = 0} := hv
      rw [hx] at h1 h2
      rw [h1, h2]
    · have h0 := Set.encard_eq_zero.1 ((hP a).2 ha)
      have : w ∈ {w : Fin m → ℕ | ev P a w = 0} := hw
      rw [h0] at this; exact absurd this (Set.notMem_empty w)

/-! ## Reader A -/

/-- Reader A's term map. -/
noncomputable def τA (t : List ℕ × ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  C t.2 * ∏ i : Fin (m + 1), X i ^ (t.1.getD (i : ℕ) 0)

theorem τA_enc (s : Fin (m + 1) →₀ ℕ) (c : ℤ) : τA (m := m) (List.ofFn ⇑s, c) = monomial s c := by
  simp only [τA, getD_ofFn]
  rw [prod_X_pow, monomial_eq]

theorem corA (hT : type_of% @ReaderA.reading_thm_1_1) : type_of% @ReaderA.reading_corollary := by
  obtain ⟨m, _, P, hP⟩ := hT 1 le_rfl K K_re
  obtain ⟨hiff, huniq⟩ := rep_of_encard (P := P) hP
  refine ⟨m + 1, 2 * P.totalDegree + 2, by omega, by omega, ?_⟩
  rintro ⟨f, hf, hspec⟩
  let enc : (Fin (m + 1) →₀ ℕ) → List ℕ := fun s => List.ofFn ⇑s
  let LQ := (Q P).support.toList.map fun s => (enc s, (Q P).coeff s)
  let t₁ : List ℕ × ℤ := (enc (Finsupp.single (Fin.last m) 1), -2)
  let t₂ : List ℕ × ℤ := (enc 0, 1)
  have hdec : ∀ ℓ, ReaderA.decodePoly (m + 1) (Lst LQ t₁ t₂ ℓ) = F P ℓ := fun ℓ =>
    dec_Lst τA P LQ (hQ_gen enc τA τA_enc P) t₁ t₂ (by rw [τA_enc, t1_eq]) (by rw [τA_enc, t2_eq]) ℓ
  refine no_partial (fun a => Lst LQ t₁ t₂ (a 0)) (prim_Lst LQ t₁ t₂) f hf (fun a => ?_)
  obtain ⟨hz, hu⟩ := zeros_F hiff huniq a
  obtain ⟨b, hb, hb'⟩ := hspec (Lst LQ t₁ t₂ (a 0)) (by rw [hdec]; exact totalDegree_F_le P (a 0))
    (by rw [hdec]; exact Set.encard_le_one_iff.2 fun w v hw hv => hu w v hw hv)
  refine ⟨b, hb, ?_⟩
  rw [hb']
  simp only [ReaderA.evalW, hdec]
  exact hz

/-! ## Reader B -/

/-- Reader B's term map. -/
noncomputable def τB (t : (Fin (m + 1) → ℕ) × ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  monomial (Finsupp.equivFunOnFinite.symm t.1) t.2

theorem τB_enc (s : Fin (m + 1) →₀ ℕ) (c : ℤ) : τB (m := m) (⇑s, c) = monomial s c := by
  simp only [τB, Finsupp.equivFunOnFinite_symm_coe]

theorem corB (hT : type_of% @ReaderB.reading_singlefold_main) :
    type_of% @ReaderB.reading_singlefold_cor := by
  obtain ⟨m, _, P, hP⟩ := hT 1 le_rfl K K_re
  have hiff : ∀ a, a ∈ K ↔ ∃ w, ev P a w = 0 := by
    intro a
    by_cases ha : a ∈ K
    · obtain ⟨w, hw, _⟩ := (hP a).1 ha
      exact ⟨fun _ => ⟨w, hw⟩, fun _ => ha⟩
    · exact ⟨fun h => absurd h ha, fun ⟨w, hw⟩ => absurd hw ((hP a).2 ha w)⟩
  have huniq : ∀ a w v, ev P a w = 0 → ev P a v = 0 → w = v := by
    intro a w v hw hv
    by_cases ha : a ∈ K
    · obtain ⟨x, _, hx⟩ := (hP a).1 ha
      rw [hx w hw, hx v hv]
    · exact absurd hw ((hP a).2 ha w)
  refine ⟨m + 1, 2 * P.totalDegree + 2, by omega, by omega, ?_⟩
  rintro ⟨f, hf, hspec⟩
  let enc : (Fin (m + 1) →₀ ℕ) → (Fin (m + 1) → ℕ) := fun s => ⇑s
  let LQ := (Q P).support.toList.map fun s => (enc s, (Q P).coeff s)
  let t₁ : (Fin (m + 1) → ℕ) × ℤ := (enc (Finsupp.single (Fin.last m) 1), -2)
  let t₂ : (Fin (m + 1) → ℕ) × ℤ := (enc 0, 1)
  have hdec : ∀ ℓ, ReaderB.polyOfTerms (Lst LQ t₁ t₂ ℓ) = F P ℓ := fun ℓ =>
    dec_Lst τB P LQ (hQ_gen enc τB τB_enc P) t₁ t₂ (by rw [τB_enc, t1_eq]) (by rw [τB_enc, t2_eq]) ℓ
  refine no_total (fun a => Lst LQ t₁ t₂ (a 0)) (prim_Lst LQ t₁ t₂) f hf (fun a => ?_)
  obtain ⟨hz, hu⟩ := zeros_F hiff huniq a
  rw [hspec (Lst LQ t₁ t₂ (a 0)) (by rw [hdec]; exact totalDegree_F_le P (a 0))
    (by rw [hdec]; exact fun w hw v hv => hu w v hw hv), hdec]
  exact hz

/-! ## Reader C -/

/-- Reader C's term map. -/
noncomputable def τC (t : List ℕ × ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  monomial (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) => t.1.getD (i : ℕ) 0) t.2

theorem τC_enc (s : Fin (m + 1) →₀ ℕ) (c : ℤ) : τC (m := m) (List.ofFn ⇑s, c) = monomial s c := by
  simp only [τC, getD_ofFn]
  rw [show (fun i : Fin (m + 1) => s i) = ⇑s from rfl, Finsupp.equivFunOnFinite_symm_coe]

theorem corC (hT : type_of% @ReaderC.reading_singlefold_main) :
    type_of% @ReaderC.reading_singlefold_corollary := by
  obtain ⟨m, _, P, hP⟩ := hT 1 le_rfl K K_re
  obtain ⟨hiff, huniq⟩ := rep_of_encard (P := P) hP
  refine ⟨m + 1, 2 * P.totalDegree + 2, by omega, by omega, ?_⟩
  rintro ⟨g, hg, hspec⟩
  let enc : (Fin (m + 1) →₀ ℕ) → List ℕ := fun s => List.ofFn ⇑s
  let LQ := (Q P).support.toList.map fun s => (enc s, (Q P).coeff s)
  let t₁ : List ℕ × ℤ := (enc (Finsupp.single (Fin.last m) 1), -2)
  let t₂ : List ℕ × ℤ := (enc 0, 1)
  have hdec : ∀ ℓ, ReaderC.polyOfList (m := m + 1) (Lst LQ t₁ t₂ ℓ) = F P ℓ := fun ℓ =>
    dec_Lst τC P LQ (hQ_gen enc τC τC_enc P) t₁ t₂ (by rw [τC_enc, t1_eq]) (by rw [τC_enc, t2_eq]) ℓ
  refine no_partial (fun a => Lst LQ t₁ t₂ (a 0)) (prim_Lst LQ t₁ t₂) g hg (fun a => ?_)
  obtain ⟨hz, hu⟩ := zeros_F hiff huniq a
  obtain ⟨b, hb, hb'⟩ := hspec (Lst LQ t₁ t₂ (a 0)) (by rw [hdec]; exact totalDegree_F_le P (a 0))
    (by rw [hdec]; exact Set.encard_le_one_iff.2 fun w v hw hv => hu w v hw hv)
  refine ⟨b, hb, ?_⟩
  rw [hb', hdec]
  exact hz

end SingleFoldCor
