import Readings.thompson
import ComparatorChallenges.ThompsonNonamenability

/-!
# Closure of the three blind readings of O115 (Thompson's group F is nonamenable)

Frozen challenge: `OAI.ThompsonNonamenability.thompson_F_nonamenable_composition`
(`ComparatorChallenges/ThompsonNonamenability.lean`): there is a group structure on the frozen
`F = {f : IntervalHomeomorph // StrictMono f ∧ HasDyadicPLPieces f}` whose product is composition,
and `F` carries no `InvariantMean` (linear on `lp (fun _ => ℝ) ∞`, positive, `M 1 = 1`,
`M (g ↦ f (h g)) = M f`).

Every reading theorem is closed (option (a)); nothing is left open. The only non-standard axiom
in `#print axioms` is the `sorryAx` of the frozen theorem itself (replaced by OpenAI's proof in
the replay); the Følner theorems, the isomorphisms and the equivalences of the definitions use
no `sorry` at all.

## Bridges proved here (all in Lean, no sorry)

* Model of `F`. With `PLData u` the common normal form (dyadic subdivision `0 = p 0 < ⋯ < p n = 1`,
  `u x - u (p i) = 2 ^ k i * (x - p i)` on each piece) and `extF k` the extension of `k` by the
  identity: `frozen_PL_iff` (frozen `HasDyadicPLPieces ⟨k⟩ ↔ PLData (extF k)`; the frozen
  `cover` field is derived by `exists_piece`), `A_PL_iff`, `B_iff` (reader B's `Monotone` is
  `StrictMono` by injectivity of a homeomorphism). Hence `thompsonSetA_eq`, `thompsonSetB_eq`:
  readers A's and B's carriers equal the frozen carrier `frozenSet` exactly.
  Reader C (permutations of `ℝ`, identity off `[0,1]`): restriction `restrictHomeo` (a strictly
  increasing bijection of `[0,1]`, `PLData_strictMonoOn`, hence a homeomorphism) and extension
  `extPerm` are mutually inverse between reader C's class and `frozenSet` (`restrictHom_inj`,
  `restrictHom_surj`).
  Isomorphisms: `extra_iso_A`, `extra_iso_B`, `iso_C`: each reader's group is isomorphic to the
  frozen `F` for any group law on `F` that is composition (the frozen law is forced by the
  composition clause, so the existential `group` cannot be chosen exotically).
* Amenability. `extra_amenable_iff`: frozen `Nonempty (InvariantMean G)` ↔ reader A's
  `IsAmenable` ↔ reader B's `IsAmenable` ↔ reader C's `IsAmenableGroup`, for every group. Readers
  agree with the frozen notion on every point (left invariance `φ (h g)`, `M 1 = 1`, pointwise
  positivity, `ℝ`-linearity, bounded functions); reader C's values of `M` off bounded functions are
  unconstrained, which is harmless (the bridge extends a mean by `0`). Transfer along a surjective
  homomorphism: `hub_of_surj`.
* Følner. `extra_folner_iff`: for every group, invariant mean ↔ Følner condition (reader A's
  forms), both directions proved:
  forward (`folnerA_of_hub`): if Følner fails, iterating the failure gives a finite `T` with
  `|T A| ≥ 2 |A|` for all finite `A` (`doubling`); Hall's marriage theorem
  (`Finset.all_card_le_biUnion_card_iff_exists_injective`) gives an injection
  `ψ : G × Bool → G` with `ψ (g, b) ∈ T g`; both image halves have mean `1` by left invariance,
  and are disjoint, contradicting `M 1 = 1` and positivity (`false_of_mean_of_doubling`);
  converse (`hub_of_folnerA`): ultrafilter limit of averages over Følner sets.
  Reader C's sum-of-differences form equals reader A's (`folner_sum_iff`); reader B's form is
  literally reader A's.

## Links (reading theorem → proof)

Reader A
* `reading_F_isSubgroup` → closed: the frozen theorem's group makes `frozenSet` the range of a
  hom into `UI ≃ₜ UI` (`exists_subgroup_frozen`), plus `thompsonSetA_eq`. (Uses the frozen
  theorem; closure under composition is not proved independently.)
* `reading_folner_forward` → closed, without the frozen theorem (`folnerA_of_hub`).
* `reading_main` → closed: frozen theorem + `thompsonSetA_eq` + `toFrozen` (surjective hom onto
  the frozen `F`) + `hub_of_surj` + `oai_of_hub` (`not_hub_of_carrier`).
* `reading_main_exists` → closed: `closure_A_reading_F_isSubgroup` + `closure_A_reading_main`.
* `reading_not_folner` → closed: `reading_main` + converse Følner (`hub_of_folnerA`, proved).
* `reading_geoghegan` → closed (= `reading_main`).

Reader B
* `readingThompsonIsSubgroup` → closed (as for A, with `thompsonSetB_eq`).
* `readingMulIsComp` → closed (`rfl`).
* `readingMainTheorem`, `readingGeoghegan` → closed: frozen theorem + `thompsonSetB_eq` +
  `hub_of_B`.
* `readingFolnerForward` → closed, no frozen theorem (`hub_of_B`, `folnerA_of_hub`).
* `readingNotFolner` → closed: main + converse Følner (`hub_of_folnerA`, `B_of_hub`).

Reader C
* `reading_main_theorem`, `reading_abstract_nonamenable`, `reading_geoghegan_conjecture` →
  closed: frozen theorem + `restrictHom` (surjective onto the frozen carrier) + `hub_of_C`.
  Non-vacuity of reader C's hypothesis `hF`: `C_exists_subgroup` (from the frozen theorem).
* `reading_folner_forward`, `reading_folner_forward_F` → closed, no frozen theorem
  (`hub_of_C`, `folnerA_of_hub`, `folner_sum_iff`).
* Extra (reader C chose not to state it): `extra_C_not_folner`.

## Finding

No gap. The frozen `F` is exactly Thompson's group `F` as each reader models it (same carrier,
isomorphic groups), the frozen `InvariantMean` is exactly the text's (and each reader's)
amenability, and the frozen statement is not weaker than the paper's claim: the frozen group
law is forced, so `¬ Nonempty (InvariantMean F)` is the text's nonamenability of `F`.
-/

namespace ThompsonClosure

section Paradox
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The indicator of a set, as a bounded function. -/
noncomputable def ind (U : Set G) : ReaderA.ellInf G :=
  ⟨U.indicator 1, ⟨1, fun g => by by_cases h : g ∈ U <;> simp [h]⟩⟩

lemma ind_apply (U : Set G) (g : G) :
    ((ind U : ReaderA.ellInf G) : G → ℝ) g = U.indicator 1 g := rfl

lemma ellInfOne_apply (g : G) : ((ReaderA.ellInfOne G : ReaderA.ellInf G) : G → ℝ) g = 1 := rfl

lemma leftTranslate_apply (h : G) (φ : ReaderA.ellInf G) (g : G) :
    ((ReaderA.leftTranslate h φ : ReaderA.ellInf G) : G → ℝ) g = (φ : G → ℝ) (h * g) := rfl

/-- Paradoxical-decomposition core: a group with a left-invariant mean (reader A's notion) has
no finite set `T` with `|T A| ≥ 2 |A|` for every finite `A`. (Hall's marriage theorem gives an
injection `ψ : G × Bool → G` with `ψ (g, b) ∈ T g`; its two image halves `X₀, X₁` are disjoint
and each has mean `1`.) -/
theorem false_of_mean_of_doubling [DecidableEq G] (hG : ReaderA.IsAmenable G) (T : Finset G)
    (hT : ∀ A : Finset G, 2 * A.card ≤ (T * A).card) : False := by
  obtain ⟨M, h1, hpos, hinv⟩ := hG
  let t : G × Bool → Finset G := fun p => T.image (· * p.1)
  have hall : ∀ s : Finset (G × Bool), s.card ≤ (s.biUnion t).card := by
    intro s
    let A := s.image Prod.fst
    have h1 : s.card ≤ 2 * A.card := by
      have hs : s ⊆ A ×ˢ (Finset.univ : Finset Bool) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true, A]
        exact Finset.mem_image_of_mem _ hp
      have := Finset.card_le_card hs
      simpa [Finset.card_product, mul_comm] using this
    have h2 : T * A ⊆ s.biUnion t := by
      intro x hx
      obtain ⟨a, ha, g, hg, rfl⟩ := Finset.mem_mul.1 hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hg
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩
    exact h1.trans ((hT A).trans (Finset.card_le_card h2))
  obtain ⟨ψ, hψinj, hψ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hψ' : ∀ p : G × Bool, ∃ a ∈ T, a * p.1 = ψ p := fun p => Finset.mem_image.1 (hψ p)
  choose τ hτT hτ using hψ'
  let X : Bool → Set G := fun b => Set.range (fun g => ψ (g, b))
  have key : ∀ b, M (ind (X b)) = 1 := by
    intro b
    let Gt : G → Set G := fun a => {g | τ (g, b) = a}
    have hsum1 : ∑ a ∈ T, ind (Gt a) = ReaderA.ellInfOne G := by
      apply Subtype.ext; funext y
      rw [Submodule.coe_sum, Finset.sum_apply, ellInfOne_apply]
      simp only [ind_apply, Set.indicator, Set.mem_setOf_eq, Pi.one_apply, Gt]
      simp [Finset.sum_ite_eq, hτT]
    have hX : ind (X b) = ∑ a ∈ T, ReaderA.leftTranslate a⁻¹ (ind (Gt a)) := by
      apply Subtype.ext; funext x
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [leftTranslate_apply, ind_apply]
      by_cases hx : x ∈ X b
      · obtain ⟨g, rfl⟩ := hx
        rw [Set.indicator_of_mem (Set.mem_range_self g)]
        rw [Finset.sum_eq_single (τ (g, b))]
        · rw [Set.indicator_of_mem]
          · rfl
          · show τ ((τ (g, b))⁻¹ * ψ (g, b), b) = τ (g, b)
            rw [← hτ (g, b)]
            simp
        · intro a _ hne
          rw [Set.indicator_of_notMem]
          intro hmem
          apply hne
          have hm : τ (a⁻¹ * ψ (g, b), b) = a := hmem
          have e : ψ (a⁻¹ * ψ (g, b), b) = ψ (g, b) := by
            rw [← hτ (a⁻¹ * ψ (g, b), b), hm]
            simp
          have e2 := congrArg Prod.fst (hψinj e)
          simp only at e2
          have e3 := hτ (g, b)
          simp only at e3
          rw [← e3] at e2
          have : a⁻¹ * τ (g, b) = 1 := by
            have := congrArg (· * g⁻¹) e2
            simpa [mul_assoc] using this
          rw [inv_mul_eq_one] at this
          exact this
        · intro h; exact absurd (hτT _) h
      · rw [Set.indicator_of_notMem hx]
        symm; apply Finset.sum_eq_zero
        intro a _
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        have hm : τ (a⁻¹ * x, b) = a := hmem
        refine ⟨a⁻¹ * x, ?_⟩
        show ψ (a⁻¹ * x, b) = x
        rw [← hτ (a⁻¹ * x, b), hm]
        simp
    rw [hX, map_sum, Finset.sum_congr rfl (fun a _ => hinv a⁻¹ (ind (Gt a))), ← map_sum, hsum1, h1]
  have hdisj : ∀ x, ((ind (X true) : ReaderA.ellInf G) : G → ℝ) x
      + ((ind (X false) : ReaderA.ellInf G) : G → ℝ) x ≤ 1 := by
    intro x
    simp only [ind_apply]
    by_cases h0 : x ∈ X true
    · by_cases h1 : x ∈ X false
      · exfalso
        obtain ⟨g, hg⟩ := h0
        obtain ⟨g', hg'⟩ := h1
        have := congrArg Prod.snd (hψinj (hg.trans hg'.symm))
        simp at this
      · simp [Set.indicator_of_mem h0, Set.indicator_of_notMem h1]
    · by_cases h1 : x ∈ X false
      · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h0]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h0]
  have := hpos (ReaderA.ellInfOne G - ind (X true) - ind (X false)) (fun g => by
    simp only [Submodule.coe_sub, Pi.sub_apply, ellInfOne_apply]
    linarith [hdisj g])
  rw [map_sub, map_sub, h1, key, key] at this
  norm_num at this

/-- If the Følner condition fails (in the sum-of-differences form), some finite `T` doubles
every finite set. -/
theorem doubling [DecidableEq G] (S : Finset G) (ε : ℝ) (hε : 0 < ε)
    (hS : ∀ A : Finset G, A.Nonempty → ∃ h ∈ S,
      ε * A.card ≤ (((A.image (fun a => h * a)) \ A).card + (A \ A.image (fun a => h * a)).card : ℝ)) :
    ∃ T : Finset G, ∀ A : Finset G, 2 * A.card ≤ (T * A).card := by
  set S1 := insert (1 : G) S
  have step : ∀ A : Finset G, (1 + ε / 2) * A.card ≤ ((S1 * A).card : ℝ) := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    obtain ⟨h, hh, hle⟩ := hS A hA
    set B := A.image (fun a => h * a)
    have hB : B.card = A.card := Finset.card_image_of_injective _ (mul_right_injective h)
    have e1 : (B \ A).card = (A \ B).card := by
      have := Finset.card_sdiff_add_card_inter B A
      have := Finset.card_sdiff_add_card_inter A B
      rw [Finset.inter_comm] at this
      omega
    have hsub : A ∪ B ⊆ S1 * A := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_mul.2 ⟨1, Finset.mem_insert_self _ _, x, hx, one_mul x⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_mul.2 ⟨h, Finset.mem_insert_of_mem hh, a, ha, rfl⟩
    have e2 : (A ∪ B).card = A.card + (B \ A).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    have h3 := Finset.card_le_card hsub
    rw [e2] at h3
    have h4 : (A.card : ℝ) + (B \ A).card ≤ (S1 * A).card := by exact_mod_cast h3
    have e1' : ((B \ A).card : ℝ) = (A \ B).card := by exact_mod_cast e1
    rw [← e1'] at hle
    nlinarith
  have iter : ∀ k : ℕ, ∀ A : Finset G, (1 + ε / 2) ^ k * A.card ≤ ((S1 ^ k * A).card : ℝ) := by
    intro k
    induction k with
    | zero => intro A; simp
    | succ k ih =>
      intro A
      rw [show S1 ^ (k + 1) * A = S1 ^ k * (S1 * A) by rw [pow_succ, mul_assoc]]
      calc (1 + ε / 2) ^ (k + 1) * (A.card : ℝ) = (1 + ε / 2) ^ k * ((1 + ε / 2) * A.card) := by ring
        _ ≤ (1 + ε / 2) ^ k * (S1 * A).card :=
            mul_le_mul_of_nonneg_left (step A) (by positivity)
        _ ≤ _ := ih _
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / ε)
  refine ⟨S1 ^ k, fun A => ?_⟩
  have h2 : (2 : ℝ) ≤ (1 + ε / 2) ^ k := by
    have h5 := one_add_mul_le_pow (a := ε / 2) (by linarith) k
    have h6 : (2 / ε) * (ε / 2) ≤ k * (ε / 2) := mul_le_mul_of_nonneg_right hk (by positivity)
    have h7 : (2 / ε) * (ε / 2) = 1 := by field_simp
    linarith
  have h8 := iter k A
  have h9 : (2 * A.card : ℝ) ≤ (S1 ^ k * A).card :=
    (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h8
  exact_mod_cast h9

end Paradox

section Folner

open Filter Topology
open scoped symmDiff

variable {G : Type*} [Group G]

lemma card_symmDiff_eq [DecidableEq G] (s t : Finset G) :
    ((s ∆ t).card : ℝ) = (s \ t).card + (t \ s).card := by
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  push_cast; ring

/-- Forward Følner implication, sum-of-differences form, from reader A's invariant mean. -/
theorem folner_forward_of_sum [DecidableEq G] (hG : ReaderA.IsAmenable G) :
    ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ A : Finset G, A.Nonempty ∧ ∀ h ∈ S,
      (((A.image (fun a => h * a)) \ A).card + (A \ A.image (fun a => h * a)).card : ℝ)
        / (A.card : ℝ) < ε := by
  by_contra hF
  push_neg at hF
  obtain ⟨S, ε, hε, hS⟩ := hF
  obtain ⟨T, hT⟩ := doubling S ε hε (fun A hA => by
    obtain ⟨h, hh, hle⟩ := hS A hA
    refine ⟨h, hh, ?_⟩
    have hpos : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
    rwa [le_div_iff₀ hpos] at hle)
  exact false_of_mean_of_doubling hG T hT

/-- Forward Følner implication (Følner 1955) for reader A's definitions, every group. -/
theorem folnerA_of_hub (hG : ReaderA.IsAmenable G) : ReaderA.FolnerCondition G := by
  classical
  intro S ε hε
  obtain ⟨A, hA, hS⟩ := folner_forward_of_sum hG S ε hε
  refine ⟨A, hA, fun h hh => ?_⟩
  rw [card_symmDiff_eq]
  exact hS h hh

lemma abs_sum_le_card_mul (φ : G → ℝ) (C : ℝ) (hC : ∀ g, |φ g| ≤ C) (s : Finset G) :
    |∑ a ∈ s, φ a| ≤ C * s.card := by
  calc |∑ a ∈ s, φ a| ≤ ∑ a ∈ s, |φ a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ s, C := Finset.sum_le_sum (fun a _ => hC a)
    _ = C * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma translate_sum_bound [DecidableEq G] (φ : G → ℝ) (C : ℝ) (hC : ∀ g, |φ g| ≤ C)
    (A : Finset G) (h : G) :
    |∑ a ∈ A, φ (h * a) - ∑ a ∈ A, φ a| ≤ C * ((A.image (fun a => h * a)) ∆ A).card := by
  have e := Finset.sum_image (f := φ) (s := A) (g := fun a => h * a)
    (fun x _ y _ hxy => mul_left_cancel hxy)
  rw [← e, ← Finset.sum_sdiff_sub_sum_sdiff, card_symmDiff_eq, mul_add]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_le_card_mul φ C hC _)
    (abs_sum_le_card_mul φ C hC _))

/-- Converse Følner implication: the Følner condition (reader A's form) gives an invariant mean
(reader A's form), by an ultrafilter limit of averages over Følner sets. -/
theorem hub_of_folnerA (hF : ReaderA.FolnerCondition G) : ReaderA.IsAmenable G := by
  classical
  have hch : ∀ i : Finset G × ℕ, ∃ A : Finset G, A.Nonempty ∧ ∀ h ∈ i.1,
      (((A.image (fun a => h * a)) ∆ A).card : ℝ) / A.card < 1 / ((i.2 : ℝ) + 1) :=
    fun i => hF i.1 _ (by positivity)
  choose A hAne hA using hch
  let U : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  let avg : (G → ℝ) → Finset G × ℕ → ℝ := fun φ i => (∑ a ∈ A i, φ a) / (A i).card
  have hcard : ∀ i, (0:ℝ) < (A i).card := fun i => by exact_mod_cast (hAne i).card_pos
  have bound : ∀ φ : ReaderA.ellInf G, ∃ C, 0 ≤ C ∧ ∀ g, |(φ : G → ℝ) g| ≤ C := by
    intro φ; obtain ⟨C, hC⟩ := φ.2; exact ⟨C, (abs_nonneg _).trans (hC 1), hC⟩
  have avg_bound : ∀ (φ : G → ℝ) C, (∀ g, |φ g| ≤ C) → ∀ i, |avg φ i| ≤ C := by
    intro φ C hC i
    rw [abs_div, abs_of_pos (hcard i), div_le_iff₀ (hcard i)]
    exact abs_sum_le_card_mul φ C hC _
  have hlim : ∀ φ : ReaderA.ellInf G, ∃ x, Tendsto (avg φ) (U : Filter _) (𝓝 x) := by
    intro φ
    obtain ⟨C, -, hC⟩ := bound φ
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map (avg φ))
      (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact Filter.univ_mem' (fun i => abs_le.1 (avg_bound φ C hC i)))
    rw [Ultrafilter.coe_map] at hx
    exact ⟨x, hx⟩
  let Mf : ReaderA.ellInf G → ℝ := fun φ => limUnder (U : Filter _) (avg φ)
  have hM : ∀ φ : ReaderA.ellInf G, Tendsto (avg φ) (U : Filter _) (𝓝 (Mf φ)) :=
    fun φ => tendsto_nhds_limUnder (hlim φ)
  let M : ReaderA.ellInf G →ₗ[ℝ] ℝ :=
    { toFun := Mf
      map_add' := fun φ ψ => by
        refine tendsto_nhds_unique (hM (φ + ψ)) ?_
        convert (hM φ).add (hM ψ) using 1
        funext i
        simp only [avg, Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib, add_div]
      map_smul' := fun c φ => by
        refine tendsto_nhds_unique (hM (c • φ)) ?_
        convert (hM φ).const_mul c using 1
        funext i
        simp only [avg, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          mul_div_assoc] }
  refine ⟨M, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hM _) ?_
    refine tendsto_const_nhds.congr (fun i => ?_)
    simp only [avg, ellInfOne_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (div_self (hcard i).ne').symm
  · intro φ hφ
    exact ge_of_tendsto' (hM φ) (fun i => div_nonneg (Finset.sum_nonneg (fun a _ => hφ a))
      (hcard i).le)
  · intro h φ
    obtain ⟨C, hC0, hC⟩ := bound φ
    have hsnd : Tendsto (Prod.snd : Finset G × ℕ → ℕ) atTop atTop :=
      tendsto_atTop_atTop.2 (fun b => ⟨(∅, b), fun a ha => ha.2⟩)
    have hb : Tendsto (fun i : Finset G × ℕ => C * (1 / ((i.2 : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd).const_mul C
      simpa using this
    have hd : Tendsto (fun i => avg (ReaderA.leftTranslate h φ) i - avg φ i) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop (({h} : Finset G), (0 : ℕ))] with i hi
      have hh : h ∈ i.1 := hi.1 (Finset.mem_singleton_self h)
      simp only [avg, leftTranslate_apply, Real.norm_eq_abs]
      rw [← sub_div, abs_div, abs_of_pos (hcard i), div_le_iff₀ (hcard i)]
      refine (translate_sum_bound _ C hC (A i) h).trans ?_
      have := hA i h hh
      rw [div_lt_iff₀ (hcard i)] at this
      nlinarith
    have h2 := (hM (ReaderA.leftTranslate h φ)).sub (hM φ)
    have h3 := tendsto_nhds_unique h2 (hd.mono_left (Ultrafilter.of_le _))
    exact sub_eq_zero.1 h3

open Classical in
/-- The sum-of-differences form (reader C) of the Følner condition is reader A's form. -/
theorem folner_sum_iff :
    (∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ A : Finset G, A.Nonempty ∧ ∀ h ∈ S,
      (((A.image (fun a => h * a)) \ A).card + (A \ A.image (fun a => h * a)).card : ℝ)
        / (A.card : ℝ) < ε) ↔ ReaderA.FolnerCondition G := by
  constructor
  · intro hF S ε hε
    obtain ⟨A, hA, hS⟩ := hF S ε hε
    refine ⟨A, hA, fun h hh => ?_⟩
    rw [card_symmDiff_eq]
    exact hS h hh
  · intro hF S ε hε
    obtain ⟨A, hA, hS⟩ := hF S ε hε
    refine ⟨A, hA, fun h hh => ?_⟩
    have := hS h hh
    rw [card_symmDiff_eq] at this
    exact this

end Folner

/-! ## Bridges between the mean definitions -/

section Means

open OAI.ThompsonNonamenability

/-- Inclusion of the frozen `ℓ^∞` (`lp`) into reader A's submodule of bounded functions. -/
noncomputable def lpToEllInf (G : Type*) : BoundedReal G →ₗ[ℝ] ReaderA.ellInf G where
  toFun f := ⟨⇑f, ⟨‖f‖, fun g => by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f g⟩⟩
  map_add' f g := Subtype.ext (lp.coeFn_add f g)
  map_smul' c f := Subtype.ext (lp.coeFn_smul c f)

/-- Reader A's submodule of bounded functions into the frozen `ℓ^∞`. -/
noncomputable def ellInfToLp (G : Type*) : ReaderA.ellInf G →ₗ[ℝ] BoundedReal G where
  toFun φ := ⟨φ.1, memℓp_infty (by
    obtain ⟨C, hC⟩ := φ.2
    exact ⟨C, by rintro _ ⟨g, rfl⟩; simpa [Real.norm_eq_abs] using hC g⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {G : Type*} [Group G]

/-- Reader A's amenability gives a frozen `InvariantMean`. -/
theorem oai_of_hub (h : ReaderA.IsAmenable G) : Nonempty (InvariantMean G) := by
  obtain ⟨M, h1, hpos, hinv⟩ := h
  exact ⟨{ toLinearMap := M ∘ₗ lpToEllInf G
           positive := fun f hf => hpos _ hf
           normalized := by
             show M (lpToEllInf G 1) = 1
             rw [← h1]
             exact congrArg M (Subtype.ext lp.infty_coeFn_one)
           left_invariant := fun h f => by
             show M (lpToEllInf G (leftPull h f)) = M (lpToEllInf G f)
             exact hinv h (lpToEllInf G f) }⟩

/-- A frozen `InvariantMean` gives reader A's amenability (so the two notions agree). -/
theorem hub_of_oai (h : Nonempty (InvariantMean G)) : ReaderA.IsAmenable G := by
  obtain ⟨m⟩ := h
  refine ⟨m.toLinearMap ∘ₗ ellInfToLp G, ?_, fun φ hφ => m.positive _ hφ, fun h φ => ?_⟩
  · show m.toLinearMap (ellInfToLp G (ReaderA.ellInfOne G)) = 1
    rw [← m.normalized]
    exact congrArg m.toLinearMap (lp.ext (by rw [lp.infty_coeFn_one]; rfl))
  · show m.toLinearMap (ellInfToLp G (ReaderA.leftTranslate h φ)) = m.toLinearMap (ellInfToLp G φ)
    exact m.left_invariant h (ellInfToLp G φ)

theorem oai_iff_hub : Nonempty (InvariantMean G) ↔ ReaderA.IsAmenable G :=
  ⟨hub_of_oai, oai_of_hub⟩

theorem hub_of_B (h : ReaderB.IsAmenable G) : ReaderA.IsAmenable G := by
  obtain ⟨M, h1, hpos, hinv⟩ := h
  let ι : ReaderA.ellInf G →ₗ[ℝ] ReaderB.bddFunctions G :=
    { toFun := fun φ => ⟨φ.1, φ.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ⟨M ∘ₗ ι, h1 _ (fun _ => rfl), fun φ hφ => hpos _ hφ,
    fun h φ => hinv h (ι φ) (ι (ReaderA.leftTranslate h φ)) (fun _ => rfl)⟩

theorem B_of_hub (h : ReaderA.IsAmenable G) : ReaderB.IsAmenable G := by
  obtain ⟨M, h1, hpos, hinv⟩ := h
  let ι : ReaderB.bddFunctions G →ₗ[ℝ] ReaderA.ellInf G :=
    { toFun := fun φ => ⟨φ.1, φ.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨M ∘ₗ ι, fun one hone => ?_, fun φ hφ => hpos _ hφ, fun h φ ψ hψ => ?_⟩
  · rw [← h1]
    exact congrArg M (Subtype.ext (funext hone))
  · show M (ι ψ) = M (ι φ)
    rw [← hinv h (ι φ)]
    exact congrArg M (Subtype.ext (funext hψ))

theorem hub_iff_B : ReaderA.IsAmenable G ↔ ReaderB.IsAmenable G := ⟨B_of_hub, hub_of_B⟩

theorem hub_of_C {G : Type} [Group G] (h : ReaderC.IsAmenableGroup G) : ReaderA.IsAmenable G := by
  obtain ⟨M, hlin, h1, hpos, hinv⟩ := h
  let L : ReaderA.ellInf G →ₗ[ℝ] ℝ :=
    { toFun := fun φ => M φ
      map_add' := fun φ ψ => by
        have := hlin φ ψ φ.2 ψ.2 1 1
        simp only [one_mul] at this
        rw [← this]
        rfl
      map_smul' := fun c φ => by
        have := hlin φ φ φ.2 φ.2 c 0
        simp only [zero_mul, add_zero] at this
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← this]
        rfl }
  exact ⟨L, h1, fun φ hφ => hpos φ φ.2 hφ, fun h φ => hinv φ φ.2 h⟩

theorem C_of_hub {G : Type} [Group G] (h : ReaderA.IsAmenable G) : ReaderC.IsAmenableGroup G := by
  classical
  obtain ⟨L, h1, hpos, hinv⟩ := h
  let M : (G → ℝ) → ℝ := fun φ => if hφ : ReaderC.IsBoundedFun φ then L ⟨φ, hφ⟩ else 0
  have hM : ∀ φ : ReaderA.ellInf G, M φ = L φ := fun φ => by
    simp only [M, dif_pos (show ReaderC.IsBoundedFun (φ : G → ℝ) from φ.2)]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro φ ψ hφ hψ a b
    have := hM (a • (⟨φ, hφ⟩ : ReaderA.ellInf G) + b • (⟨ψ, hψ⟩ : ReaderA.ellInf G))
    rw [map_add, map_smul, map_smul, ← hM ⟨φ, hφ⟩, ← hM ⟨ψ, hψ⟩] at this
    exact this
  · exact (hM (ReaderA.ellInfOne G)).trans h1
  · intro φ hφ hφ0
    rw [hM ⟨φ, hφ⟩]
    exact hpos _ hφ0
  · intro φ hφ h
    exact (hM (ReaderA.leftTranslate h ⟨φ, hφ⟩)).trans ((hinv h _).trans (hM ⟨φ, hφ⟩).symm)

theorem hub_iff_C {G : Type} [Group G] : ReaderA.IsAmenable G ↔ ReaderC.IsAmenableGroup G :=
  ⟨C_of_hub, hub_of_C⟩

/-- Amenability (reader A's form) passes to quotients: along a surjective homomorphism. -/
theorem hub_of_surj {G H : Type*} [Group G] [Group H] (π : G →* H)
    (hπ : Function.Surjective π) (h : ReaderA.IsAmenable G) : ReaderA.IsAmenable H := by
  obtain ⟨M, h1, hpos, hinv⟩ := h
  let P : ReaderA.ellInf H →ₗ[ℝ] ReaderA.ellInf G :=
    { toFun := fun φ => ⟨fun g => (φ : H → ℝ) (π g), by
        obtain ⟨C, hC⟩ := φ.2; exact ⟨C, fun g => hC _⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨M ∘ₗ P, h1, fun φ hφ => hpos _ (fun g => hφ _), fun h φ => ?_⟩
  obtain ⟨g, rfl⟩ := hπ h
  show M (P (ReaderA.leftTranslate (π g) φ)) = M (P φ)
  rw [← hinv g (P φ)]
  refine congrArg M (Subtype.ext (funext fun x => ?_))
  show (φ : H → ℝ) (π g * π x) = (φ : H → ℝ) (π (g * x))
  rw [map_mul]

end Means

/-! ## The readers' models of `F` versus the frozen model -/

section Thompson

open OAI.ThompsonNonamenability

/-- The unit interval (the same type as `UnitInterval`, `ReaderA.I`). -/
abbrev UI := Set.Icc (0 : ℝ) 1

/-- Extension of a self-map of `[0,1]` to `ℝ` by the identity. -/
noncomputable def extF (k : UI → UI) : ℝ → ℝ :=
  fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then (k ⟨x, hx⟩ : ℝ) else x

lemma extF_of_mem (k : UI → UI) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extF k x = k ⟨x, hx⟩ := dif_pos hx

lemma extF_of_not_mem (k : UI → UI) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    extF k x = x := dif_neg hx

lemma extF_coe (k : UI → UI) (y : UI) : extF k y = k y := extF_of_mem k y.2

/-- Common normal form of the PL condition: a dyadic subdivision `0 = p 0 < ⋯ < p n = 1` with
`u x - u (p i) = 2 ^ k i * (x - p i)` on each piece (literally reader C's clause). -/
def PLData (u : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → ℝ) (k : Fin n → ℤ),
    (∀ i, ReaderC.IsDyadic (p i)) ∧ p 0 = 0 ∧ p (Fin.last n) = 1 ∧ StrictMono p ∧
    ∀ i : Fin n, ∀ x ∈ Set.Icc (p i.castSucc) (p i.succ),
      u x - u (p i.castSucc) = (2 : ℝ) ^ (k i) * (x - p i.castSucc)

lemma knot_mem {n : ℕ} {p : Fin (n + 1) → ℝ} (h0 : p 0 = 0) (h1 : p (Fin.last n) = 1)
    (hp : StrictMono p) (i : Fin (n + 1)) : p i ∈ Set.Icc (0 : ℝ) 1 := by
  have a := hp.monotone (Fin.zero_le i)
  have b := hp.monotone (Fin.le_last i)
  rw [h0] at a; rw [h1] at b
  exact ⟨a, b⟩

lemma exists_piece {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → ℝ) (hp : Monotone p) (t : ℝ)
    (h0 : p 0 ≤ t) (h1 : t ≤ p (Fin.last n)) :
    ∃ i : Fin n, p i.castSucc ≤ t ∧ t ≤ p i.succ := by
  classical
  let P := (Finset.univ : Finset (Fin n)).filter (fun i => p i.castSucc ≤ t)
  have hP : P.Nonempty := ⟨⟨0, hn⟩, by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
    rw [this]; exact h0⟩
  let i := P.max' hP
  have hi : i ∈ P := P.max'_mem hP
  refine ⟨i, (Finset.mem_filter.1 hi).2, ?_⟩
  by_contra hlt
  push_neg at hlt
  by_cases hlast : (i : ℕ) + 1 < n
  · let j : Fin n := ⟨i + 1, hlast⟩
    have hj : j ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      have : j.castSucc = i.succ := Fin.ext rfl
      rw [this]; exact hlt.le
    have h3 : j ≤ i := P.le_max' j hj
    have h4 : (j : ℕ) ≤ i := h3
    simp [j] at h4
  · have : i.succ = Fin.last n := Fin.ext (by simp; omega)
    rw [this] at hlt
    linarith

lemma PLData_pos {u : ℝ → ℝ} {n : ℕ} {p : Fin (n + 1) → ℝ} (h0 : p 0 = 0)
    (h1 : p (Fin.last n) = 1) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have : (Fin.last 0) = 0 := rfl
    rw [this, h0] at h1
    norm_num at h1
  · exact h

lemma PLData_congr {u v : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = v x) :
    PLData u → PLData v := by
  rintro ⟨n, p, k, hd, h0, h1, hp, haff⟩
  refine ⟨n, p, k, hd, h0, h1, hp, fun i x hx => ?_⟩
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(knot_mem h0 h1 hp _).1.trans hx.1, hx.2.trans (knot_mem h0 h1 hp _).2⟩
  rw [← h x hx01, ← h _ (knot_mem h0 h1 hp _)]
  exact haff i x hx

/-- Positive slopes: a PL map in normal form is strictly increasing on `[0,1]`. -/
lemma PLData_strictMonoOn {u : ℝ → ℝ} (h : PLData u) : StrictMonoOn u (Set.Icc 0 1) := by
  obtain ⟨n, p, k, -, h0, h1, hp, haff⟩ := h
  have piece : ∀ i : Fin n, StrictMonoOn u (Set.Icc (p i.castSucc) (p i.succ)) := by
    intro i x hx y hy hxy
    have a1 := haff i x hx
    have a2 := haff i y hy
    have hpos : (0 : ℝ) < 2 ^ (k i) := zpow_pos (by norm_num) _
    nlinarith
  have main : ∀ j : ℕ, (hj : j < n + 1) → StrictMonoOn u (Set.Icc (p 0) (p ⟨j, hj⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj x hx y hy hxy
      have : p ⟨0, hj⟩ = p 0 := rfl
      rw [this] at hx hy
      exfalso
      have := hx.2.antisymm hx.1
      have := hy.2.antisymm hy.1
      linarith
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      let i : Fin n := ⟨j, hj'⟩
      have e1 : p ⟨j, by omega⟩ = p i.castSucc := rfl
      have e2 : p ⟨j + 1, hj⟩ = p i.succ := rfl
      have hle1 : p 0 ≤ p i.castSucc := hp.monotone (Fin.zero_le _)
      have hle2 : p i.castSucc ≤ p i.succ := (hp (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
      have := (ih (by omega)).union (piece i) (by rw [e1]; exact isGreatest_Icc hle1)
        (isLeast_Icc hle2)
      rw [e1, Set.Icc_union_Icc_eq_Icc hle1 hle2] at this
      rw [e2]
      exact this
  have := main n (by omega)
  have e : p ⟨n, by omega⟩ = p (Fin.last n) := rfl
  rw [e, h0, h1] at this
  exact this

/-- The frozen PL condition is the normal form. -/
theorem frozen_PL_iff (k : UI ≃ₜ UI) :
    HasDyadicPLPieces ⟨k⟩ ↔ PLData (extF k) := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.pieceCount, fun i => (w.knots i : ℝ), w.exponent, fun i => w.dyadic i, ?_, ?_,
      fun a b hab => w.strictMono_knots hab, ?_⟩
    · show ((w.knots 0 : UI) : ℝ) = 0
      rw [w.first]; rfl
    · show ((w.knots (Fin.last _) : UI) : ℝ) = 1
      rw [w.last]; rfl
    · intro i x hx
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(w.knots _).2.1.trans hx.1, hx.2.trans (w.knots _).2.2⟩
      have := w.affine i ⟨x, hx01⟩ hx.1 hx.2
      dsimp only at this
      rw [extF_of_mem k hx01, extF_coe]
      linarith
  · rintro ⟨n, p, e, hd, h0, h1, hp, haff⟩
    have hn : 0 < n := PLData_pos (u := extF k) h0 h1
    refine ⟨{ pieceCount := n
              positive := hn
              knots := fun i => ⟨p i, knot_mem h0 h1 hp i⟩
              strictMono_knots := fun a b hab => hp hab
              first := Subtype.ext h0
              last := Subtype.ext h1
              dyadic := hd
              cover := fun x => exists_piece hn p hp.monotone x (h0 ▸ x.2.1) (h1 ▸ x.2.2)
              exponent := e
              affine := fun i x hx1 hx2 => ?_ }⟩
    have := haff i x ⟨hx1, hx2⟩
    rw [extF_coe, extF_of_mem k (knot_mem h0 h1 hp _)] at this
    show (k x : ℝ) = (k ⟨p i.castSucc, _⟩ : ℝ) + 2 ^ e i * ((x : ℝ) - p i.castSucc)
    linarith

/-- The frozen carrier, as a set of homeomorphisms. -/
def frozenSet : Set (UI ≃ₜ UI) :=
  {k | StrictMono (⟨k⟩ : IntervalHomeomorph) ∧ HasDyadicPLPieces ⟨k⟩}

theorem frozen_mem_iff (k : UI ≃ₜ UI) : k ∈ frozenSet ↔ StrictMono k ∧ PLData (extF k) :=
  and_congr Iff.rfl (frozen_PL_iff k)

theorem A_PL_iff (k : UI ≃ₜ UI) : ReaderA.IsDyadicPL k ↔ PLData (extF k) := by
  constructor
  · rintro ⟨n, p, s, hp, h0, h1, hd, haff⟩
    refine ⟨n, p, s, hd, h0, h1, hp, fun i x hx => ?_⟩
    have hpi := knot_mem h0 h1 hp i.castSucc
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hpi.1.trans hx.1, hx.2.trans (knot_mem h0 h1 hp _).2⟩
    have := haff i ⟨p i.castSucc, hpi⟩ ⟨x, hx01⟩ le_rfl (hp (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le hx.1 hx.2
    rw [extF_of_mem k hx01, extF_of_mem k hpi]
    exact this
  · rintro ⟨n, p, s, hd, h0, h1, hp, haff⟩
    refine ⟨n, p, s, hp, h0, h1, hd, fun i y z hy1 hy2 hz1 hz2 => ?_⟩
    have a1 := haff i y ⟨hy1, hy2⟩
    have a2 := haff i z ⟨hz1, hz2⟩
    rw [extF_coe] at a1 a2
    linarith

theorem B_iff (k : UI ≃ₜ UI) : ReaderB.IsThompson k ↔ StrictMono k ∧ PLData (extF k) := by
  constructor
  · rintro ⟨hmono, n, b, h0, h1, hb, hd, haff⟩
    choose s c hsc using haff
    refine ⟨hmono.strictMono_of_injective k.injective, n, b, s, hd, h0, h1, hb, fun i x hx => ?_⟩
    have hbi := knot_mem h0 h1 hb i.castSucc
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hbi.1.trans hx.1, hx.2.trans (knot_mem h0 h1 hb _).2⟩
    have a1 := hsc i ⟨x, hx01⟩ hx.1 hx.2
    have a2 := hsc i ⟨b i.castSucc, hbi⟩ le_rfl (hb (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
    dsimp only at a1 a2
    rw [extF_of_mem k hx01, extF_of_mem k hbi, a1, a2]
    ring
  · rintro ⟨hmono, n, p, e, hd, h0, h1, hp, haff⟩
    refine ⟨hmono.monotone, n, p, h0, h1, hp, hd, fun i =>
      ⟨e i, extF k (p i.castSucc) - 2 ^ e i * p i.castSucc, fun x hx1 hx2 => ?_⟩⟩
    have := haff i x ⟨hx1, hx2⟩
    rw [extF_coe] at this
    linarith

/-- Reader A's carrier is the frozen carrier. -/
theorem thompsonSetA_eq : ReaderA.thompsonSet = frozenSet :=
  Set.ext fun k => (and_congr Iff.rfl (A_PL_iff k)).trans (frozen_mem_iff k).symm

/-- Reader B's carrier is the frozen carrier. -/
theorem thompsonSetB_eq : ReaderB.thompsonSet = frozenSet :=
  Set.ext fun k => (B_iff k).trans (frozen_mem_iff k).symm

theorem F_ext {a b : F} (h : ∀ x, a.val.toHomeomorph x = b.val.toHomeomorph x) : a = b := by
  obtain ⟨⟨a⟩, ha⟩ := a
  obtain ⟨⟨b⟩, hb⟩ := b
  have : a = b := Homeomorph.ext h
  subst this
  rfl

/-- The frozen theorem's group, whatever it is, is closed under composition: the frozen
carrier is a subgroup of `UI ≃ₜ UI` (consequence of the frozen existence statement). -/
theorem exists_subgroup_frozen : ∃ K : Subgroup (UI ≃ₜ UI), (K : Set (UI ≃ₜ UI)) = frozenSet := by
  obtain ⟨grp, hmul, -⟩ := OAI.ThompsonNonamenability.thompson_F_nonamenable_composition
  letI := grp
  let π : F →* (UI ≃ₜ UI) :=
    MonoidHom.mk' (fun a => a.val.toHomeomorph) (fun a b => Homeomorph.ext (hmul a b))
  refine ⟨π.range, Set.ext fun k => ?_⟩
  simp only [SetLike.mem_coe, MonoidHom.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2
  · intro hk
    exact ⟨⟨⟨k⟩, hk⟩, rfl⟩

/-- Any homomorphism onto the frozen carrier, as a homomorphism into the frozen group. -/
noncomputable def toFrozen {H : Type*} [Group H] [Group F]
    (hmul : ∀ (h g : F) (x : UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x))
    (f : H →* (UI ≃ₜ UI)) (hf : ∀ a, f a ∈ frozenSet) : H →* F :=
  MonoidHom.mk' (fun a => ⟨⟨f a⟩, by exact hf a⟩) (fun a b => F_ext (fun x => by
    refine Eq.trans ?_ (hmul _ _ x).symm
    show f (a * b) x = f a (f b x)
    rw [map_mul]
    rfl))

theorem toFrozen_surjective {H : Type*} [Group H] [Group F]
    (hmul : ∀ (h g : F) (x : UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x))
    (f : H →* (UI ≃ₜ UI)) (hf : ∀ a, f a ∈ frozenSet) (hsurj : ∀ k ∈ frozenSet, ∃ a, f a = k) :
    Function.Surjective (toFrozen hmul f hf) := by
  rintro ⟨⟨k⟩, hk⟩
  obtain ⟨a, ha⟩ := hsurj k hk
  exact ⟨a, F_ext (fun x => by show f a x = k x; rw [ha])⟩

theorem toFrozen_injective {H : Type*} [Group H] [Group F]
    (hmul : ∀ (h g : F) (x : UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x))
    (f : H →* (UI ≃ₜ UI)) (hf : ∀ a, f a ∈ frozenSet) (hinj : Function.Injective f) :
    Function.Injective (toFrozen hmul f hf) := by
  intro a b hab
  apply hinj
  exact Homeomorph.ext (fun x => congrArg (fun c : F => c.val.toHomeomorph x) hab)

/-- Main transfer: a group mapping homomorphically onto the frozen carrier is not amenable
(reader A's notion), by the frozen theorem. -/
theorem not_hub_of_hom {H : Type*} [Group H] (f : H →* (UI ≃ₜ UI)) (hf : ∀ a, f a ∈ frozenSet)
    (hsurj : ∀ k ∈ frozenSet, ∃ a, f a = k) : ¬ ReaderA.IsAmenable H := by
  intro hH
  obtain ⟨grp, hmul, hno⟩ := OAI.ThompsonNonamenability.thompson_F_nonamenable_composition
  letI := grp
  exact hno (oai_of_hub (hub_of_surj _ (toFrozen_surjective hmul f hf hsurj) hH))

/-- A subgroup of `UI ≃ₜ UI` with carrier `frozenSet` is isomorphic to the frozen group (for
any group structure on the frozen `F` whose multiplication is composition). -/
theorem iso_of_carrier (K : Subgroup (UI ≃ₜ UI)) (hK : (K : Set (UI ≃ₜ UI)) = frozenSet)
    [Group F] (hmul : ∀ (h g : F) (x : UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x)) :
    Nonempty (K ≃* F) := by
  have hf : ∀ a : K, K.subtype a ∈ frozenSet := fun a => hK ▸ a.2
  exact ⟨MulEquiv.ofBijective (toFrozen hmul K.subtype hf)
    ⟨toFrozen_injective hmul _ hf Subtype.val_injective,
     toFrozen_surjective hmul _ hf (fun k hk => ⟨⟨k, by rw [← SetLike.mem_coe, hK]; exact hk⟩, rfl⟩)⟩⟩

theorem not_hub_of_carrier (K : Subgroup (UI ≃ₜ UI)) (hK : (K : Set (UI ≃ₜ UI)) = frozenSet) :
    ¬ ReaderA.IsAmenable K :=
  not_hub_of_hom K.subtype (fun a => hK ▸ a.2) (fun k hk => ⟨⟨k, by rw [← SetLike.mem_coe, hK]; exact hk⟩, rfl⟩)

/-! ### Reader C: permutations of `ℝ` that are the identity outside `[0,1]` -/

lemma C_maps {e : Equiv.Perm ℝ} (he : ReaderC.IsFElement e) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : e x ∈ Set.Icc (0 : ℝ) 1 := by
  by_contra h
  have h2 := e.injective (he.1 (e x) h)
  rw [h2] at h
  exact h hx

lemma C_symm_maps {e : Equiv.Perm ℝ} (he : ReaderC.IsFElement e) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : e.symm y ∈ Set.Icc (0 : ℝ) 1 := by
  by_contra h
  have h2 := he.1 _ h
  rw [Equiv.apply_symm_apply] at h2
  rw [← h2] at h
  exact h hy

/-- Restriction of an element of reader C's class to `[0,1]`, as an equivalence. -/
def restrictEquiv (e : Equiv.Perm ℝ) (he : ReaderC.IsFElement e) : UI ≃ UI where
  toFun x := ⟨e x, C_maps he x.2⟩
  invFun y := ⟨e.symm y, C_symm_maps he y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)

lemma restrictEquiv_strictMono (e : Equiv.Perm ℝ) (he : ReaderC.IsFElement e) :
    StrictMono (restrictEquiv e he) :=
  fun a b hab => PLData_strictMonoOn he.2 a.2 b.2 hab

/-- Restriction to `[0,1]` as a homeomorphism (a strictly increasing bijection). -/
noncomputable def restrictHomeo (e : Equiv.Perm ℝ) (he : ReaderC.IsFElement e) : UI ≃ₜ UI :=
  (StrictMono.orderIsoOfSurjective _ (restrictEquiv_strictMono e he)
    (restrictEquiv e he).surjective).toHomeomorph

lemma restrictHomeo_apply (e : Equiv.Perm ℝ) (he : ReaderC.IsFElement e) (x : UI) :
    (restrictHomeo e he x : ℝ) = e x := rfl

lemma restrictHomeo_mem (e : Equiv.Perm ℝ) (he : ReaderC.IsFElement e) :
    restrictHomeo e he ∈ frozenSet := by
  refine (frozen_mem_iff _).2 ⟨fun a b hab => restrictEquiv_strictMono e he hab, ?_⟩
  refine PLData_congr (fun x hx => ?_) he.2
  rw [extF_of_mem _ hx, restrictHomeo_apply]

/-- Extension of a homeomorphism of `[0,1]` by the identity, as a permutation of `ℝ`. -/
noncomputable def extPerm (k : UI ≃ₜ UI) : Equiv.Perm ℝ where
  toFun := extF k
  invFun := extF k.symm
  left_inv x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [extF_of_mem _ hx, extF_coe]; simp
    · rw [extF_of_not_mem _ hx, extF_of_not_mem _ hx]
  right_inv x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [extF_of_mem _ hx, extF_coe]; simp
    · rw [extF_of_not_mem _ hx, extF_of_not_mem _ hx]

lemma extPerm_mem {k : UI ≃ₜ UI} (hk : k ∈ frozenSet) : ReaderC.IsFElement (extPerm k) :=
  ⟨fun _ hx => extF_of_not_mem _ hx, ((frozen_mem_iff k).1 hk).2⟩

lemma restrictHomeo_extPerm {k : UI ≃ₜ UI} (hk : k ∈ frozenSet) :
    restrictHomeo (extPerm k) (extPerm_mem hk) = k :=
  Homeomorph.ext fun x => Subtype.ext (extF_coe k x)

/-- Reader C's subgroup maps onto the frozen carrier by restriction to `[0,1]`. -/
noncomputable def restrictHom (F' : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F' ↔ ReaderC.IsFElement e) : F' →* (UI ≃ₜ UI) :=
  MonoidHom.mk' (fun e => restrictHomeo e.1 ((hF _).1 e.2))
    (fun _ _ => Homeomorph.ext (fun _ => Subtype.ext rfl))

lemma restrictHom_surj (F' : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F' ↔ ReaderC.IsFElement e) :
    ∀ k ∈ frozenSet, ∃ a, restrictHom F' hF a = k :=
  fun k hk => ⟨⟨extPerm k, (hF _).2 (extPerm_mem hk)⟩, restrictHomeo_extPerm hk⟩

lemma restrictHom_inj (F' : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F' ↔ ReaderC.IsFElement e) :
    Function.Injective (restrictHom F' hF) := by
  intro a b hab
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have := congrArg (fun c : UI ≃ₜ UI => (c ⟨x, hx⟩ : ℝ)) hab
    exact this
  · rw [((hF _).1 a.2).1 x hx, ((hF _).1 b.2).1 x hx]

theorem not_hub_C (F' : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F' ↔ ReaderC.IsFElement e) : ¬ ReaderA.IsAmenable F' :=
  not_hub_of_hom (restrictHom F' hF) (fun a => restrictHomeo_mem _ _) (restrictHom_surj F' hF)

/-- Reader C's group is isomorphic to the frozen group. -/
theorem iso_C (F' : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F' ↔ ReaderC.IsFElement e) [Group F]
    (hmul : ∀ (h g : F) (x : UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x)) :
    Nonempty (F' ≃* F) :=
  ⟨MulEquiv.ofBijective (toFrozen hmul (restrictHom F' hF) (fun a => restrictHomeo_mem _ _))
    ⟨toFrozen_injective hmul _ _ (restrictHom_inj F' hF),
     toFrozen_surjective hmul _ _ (restrictHom_surj F' hF)⟩⟩

/-- Reader C's hypothesis `hF` is satisfiable (so reader C's theorems are not vacuous). -/
theorem C_exists_subgroup :
    ∃ F' : Subgroup (Equiv.Perm ℝ), ∀ e : Equiv.Perm ℝ, e ∈ F' ↔ ReaderC.IsFElement e := by
  obtain ⟨K, hK⟩ := exists_subgroup_frozen
  let ext : (UI ≃ₜ UI) →* Equiv.Perm ℝ := MonoidHom.mk' extPerm (fun a b => Equiv.ext fun x => by
    show extF (⇑(a * b)) x = extF (⇑a) (extF (⇑b) x)
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [extF_of_mem _ hx, extF_of_mem _ hx, extF_coe]; rfl
    · rw [extF_of_not_mem _ hx, extF_of_not_mem _ hx, extF_of_not_mem _ hx])
  refine ⟨K.map ext, fun e => ⟨?_, fun he => ?_⟩⟩
  · rintro ⟨k, hk, rfl⟩
    rw [hK] at hk
    exact extPerm_mem hk
  · refine ⟨restrictHomeo e he, ?_, ?_⟩
    · rw [hK]; exact restrictHomeo_mem e he
    · apply Equiv.ext
      intro x
      show extF (restrictHomeo e he) x = e x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [extF_of_mem _ hx]; rfl
      · rw [extF_of_not_mem _ hx, he.1 x hx]

end Thompson

/-! ## Closure theorems -/

section Closure

/-! ### Reader A -/

theorem closure_A_reading_F_isSubgroup : type_of% @ReaderA.reading_F_isSubgroup := by
  obtain ⟨K, hK⟩ := exists_subgroup_frozen
  exact ⟨K, hK.trans thompsonSetA_eq.symm⟩

theorem closure_A_reading_folner_forward.{u} : type_of% @ReaderA.reading_folner_forward.{u} :=
  fun _ _ h => folnerA_of_hub h

theorem closure_A_reading_main : type_of% @ReaderA.reading_main :=
  fun F hF => not_hub_of_carrier F (hF.trans thompsonSetA_eq)

theorem closure_A_reading_main_exists : type_of% @ReaderA.reading_main_exists := by
  obtain ⟨K, hK⟩ := closure_A_reading_F_isSubgroup
  exact ⟨K, hK, closure_A_reading_main K hK⟩

theorem closure_A_reading_not_folner : type_of% @ReaderA.reading_not_folner :=
  fun F hF hfol => closure_A_reading_main F hF (hub_of_folnerA hfol)

theorem closure_A_reading_geoghegan : type_of% @ReaderA.reading_geoghegan :=
  closure_A_reading_main

/-! ### Reader B -/

theorem closure_B_readingThompsonIsSubgroup : type_of% @ReaderB.readingThompsonIsSubgroup := by
  obtain ⟨K, hK⟩ := exists_subgroup_frozen
  exact ⟨K, hK.trans thompsonSetB_eq.symm⟩

theorem closure_B_readingMulIsComp : type_of% @ReaderB.readingMulIsComp :=
  fun _ _ => rfl

theorem closure_B_readingMainTheorem : type_of% @ReaderB.readingMainTheorem :=
  fun H hH hB => not_hub_of_carrier H (hH.trans thompsonSetB_eq) (hub_of_B hB)

theorem closure_B_readingGeoghegan : type_of% @ReaderB.readingGeoghegan :=
  closure_B_readingMainTheorem

theorem closure_B_readingFolnerForward.{u} : type_of% @ReaderB.readingFolnerForward.{u} :=
  fun _ _ h => folnerA_of_hub (hub_of_B h)

theorem closure_B_readingNotFolner : type_of% @ReaderB.readingNotFolner :=
  fun H hH hfol => closure_B_readingMainTheorem H hH (B_of_hub (hub_of_folnerA hfol))

/-! ### Reader C -/

theorem closure_C_reading_main_theorem : type_of% @ReaderC.reading_main_theorem :=
  fun F hF hC => not_hub_C F hF (hub_of_C hC)

theorem closure_C_reading_abstract_nonamenable :
    type_of% @ReaderC.reading_abstract_nonamenable :=
  closure_C_reading_main_theorem

theorem closure_C_reading_geoghegan_conjecture :
    type_of% @ReaderC.reading_geoghegan_conjecture :=
  closure_C_reading_main_theorem

theorem closure_C_reading_folner_forward : type_of% @ReaderC.reading_folner_forward :=
  fun _ _ h => folner_sum_iff.2 (folnerA_of_hub (hub_of_C h))

theorem closure_C_reading_folner_forward_F : type_of% @ReaderC.reading_folner_forward_F :=
  fun F _ h => closure_C_reading_folner_forward F h

/-! ### Extras (not reading theorems) -/

/-- Reader C did not state it, but its `F` also fails its Følner condition. -/
theorem extra_C_not_folner (F : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F ↔ ReaderC.IsFElement e) : ¬ ReaderC.FolnerCondition F :=
  fun hfol => not_hub_C F hF (hub_of_folnerA (folner_sum_iff.1 hfol))

/-- Følner's theorem in both directions, reader A's definitions, every group. -/
theorem extra_folner_iff {G : Type*} [Group G] :
    ReaderA.IsAmenable G ↔ ReaderA.FolnerCondition G :=
  ⟨folnerA_of_hub, hub_of_folnerA⟩

/-- All four amenability notions agree (frozen `InvariantMean`, readers A, B, C). -/
theorem extra_amenable_iff {G : Type} [Group G] :
    (Nonempty (OAI.ThompsonNonamenability.InvariantMean G) ↔ ReaderA.IsAmenable G) ∧
    (ReaderA.IsAmenable G ↔ ReaderB.IsAmenable G) ∧
    (ReaderA.IsAmenable G ↔ ReaderC.IsAmenableGroup G) :=
  ⟨oai_iff_hub, hub_iff_B, hub_iff_C⟩

/-- Readers A's and B's groups are isomorphic to the frozen group (for the frozen group law). -/
theorem extra_iso_A (F' : Subgroup (UI ≃ₜ UI)) (hF : (F' : Set (UI ≃ₜ UI)) = ReaderA.thompsonSet)
    [Group OAI.ThompsonNonamenability.F]
    (hmul : ∀ (h g : OAI.ThompsonNonamenability.F) (x : OAI.ThompsonNonamenability.UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x)) :
    Nonempty (F' ≃* OAI.ThompsonNonamenability.F) :=
  iso_of_carrier F' (hF.trans thompsonSetA_eq) hmul

theorem extra_iso_B (F' : Subgroup (UI ≃ₜ UI)) (hF : (F' : Set (UI ≃ₜ UI)) = ReaderB.thompsonSet)
    [Group OAI.ThompsonNonamenability.F]
    (hmul : ∀ (h g : OAI.ThompsonNonamenability.F) (x : OAI.ThompsonNonamenability.UnitInterval),
      (h * g).val.toHomeomorph x = h.val.toHomeomorph (g.val.toHomeomorph x)) :
    Nonempty (F' ≃* OAI.ThompsonNonamenability.F) :=
  iso_of_carrier F' (hF.trans thompsonSetB_eq) hmul

end Closure

end ThompsonClosure

#print axioms ThompsonClosure.closure_A_reading_F_isSubgroup
#print axioms ThompsonClosure.closure_A_reading_folner_forward
#print axioms ThompsonClosure.closure_A_reading_main
#print axioms ThompsonClosure.closure_A_reading_main_exists
#print axioms ThompsonClosure.closure_A_reading_not_folner
#print axioms ThompsonClosure.closure_A_reading_geoghegan
#print axioms ThompsonClosure.closure_B_readingThompsonIsSubgroup
#print axioms ThompsonClosure.closure_B_readingMulIsComp
#print axioms ThompsonClosure.closure_B_readingMainTheorem
#print axioms ThompsonClosure.closure_B_readingGeoghegan
#print axioms ThompsonClosure.closure_B_readingFolnerForward
#print axioms ThompsonClosure.closure_B_readingNotFolner
#print axioms ThompsonClosure.closure_C_reading_main_theorem
#print axioms ThompsonClosure.closure_C_reading_abstract_nonamenable
#print axioms ThompsonClosure.closure_C_reading_geoghegan_conjecture
#print axioms ThompsonClosure.closure_C_reading_folner_forward
#print axioms ThompsonClosure.closure_C_reading_folner_forward_F
#print axioms ThompsonClosure.extra_C_not_folner
#print axioms ThompsonClosure.extra_folner_iff
#print axioms ThompsonClosure.extra_amenable_iff
#print axioms ThompsonClosure.extra_iso_A
#print axioms ThompsonClosure.extra_iso_B
#print axioms ThompsonClosure.iso_C
#print axioms ThompsonClosure.C_exists_subgroup
