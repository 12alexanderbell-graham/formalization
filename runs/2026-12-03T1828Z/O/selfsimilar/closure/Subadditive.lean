import Closure.SelfSimilarMain

/-!
# Closure, family `selfsimilar` (O148): proof of the bridge `WalkEntropySubadditive`

`H(G_{m+n}) ≤ H(G_m) + H(G_n)`: words of length `m + n` are pairs of words (`Fin.appendEquiv`),
the complete map of the concatenation is the affine composition of the complete maps
(`completeMap_append`), and the weight is the product. So the law of `G_{m+n}` is the push-forward,
under affine composition, of the product of the laws of `G_m` and `G_n`. Entropy does not increase
under a push-forward (`pent_comp_le`, from subadditivity of `negMulLog` on nonnegatives), and the
entropy of a product law is the sum (`pent_prod`, from `Real.negMulLog_mul` and total mass one).

With it, every closure of `Closure.lean` proved modulo `WalkEntropySubadditive` holds outright.
-/

open MeasureTheory Filter Topology

namespace ClosureSelfSimilar

open OAI.EntropyRateDimension

universe u

section Pushforward

variable {X X' Y Z : Type*} [Fintype X] [Fintype X'] [DecidableEq Y] [DecidableEq Z]

/-- Mass of `y` under the push-forward of the weights `q` by `F`. -/
noncomputable def pmass (F : X → Y) (q : X → ℝ) (y : Y) : ℝ :=
  ∑ x ∈ (Finset.univ : Finset X).filter (F · = y), q x

/-- Entropy (natural log) of the push-forward of `q` by `F`. -/
noncomputable def pent (F : X → Y) (q : X → ℝ) : ℝ :=
  ∑ y ∈ (Finset.univ : Finset X).image F, Real.negMulLog (pmass F q y)

lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a * Real.log a ≤ a * Real.log (a + b) := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log ha' (by linarith)) ha
  have h1 := key ha hb
  have h2 := key hb ha
  rw [add_comm b a] at h2
  simp only [Real.negMulLog]
  nlinarith

lemma negMulLog_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc _ ≤ Real.negMulLog (f a) + Real.negMulLog (∑ i ∈ s, f i) :=
          negMulLog_add_le hfa (Finset.sum_nonneg hfs)
      _ ≤ _ := add_le_add_right (ih hfs) _

lemma pmass_nonneg (F : X → Y) {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (y : Y) : 0 ≤ pmass F q y :=
  Finset.sum_nonneg fun x _ => hq x

lemma sum_pmass (F : X → Y) (q : X → ℝ) :
    ∑ y ∈ (Finset.univ : Finset X).image F, pmass F q y = ∑ x, q x := by
  unfold pmass
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem F (Finset.mem_univ x)) q

lemma pmass_comp (φ : Y → Z) (G : X → Y) (q : X → ℝ) (z : Z) :
    pmass (φ ∘ G) q z =
      ∑ y ∈ ((Finset.univ : Finset X).image G).filter (φ · = z), pmass G q y := by
  unfold pmass
  have h : ∀ x ∈ (Finset.univ : Finset X).filter ((φ ∘ G) · = z),
      G x ∈ ((Finset.univ : Finset X).image G).filter (φ · = z) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem G (Finset.mem_univ x), hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : φ y = z := (Finset.mem_filter.1 hy).2
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  simp only [Function.comp_apply]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hy', h⟩

/-- Entropy does not increase under a push-forward. -/
lemma pent_comp_le (φ : Y → Z) (G : X → Y) {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) :
    pent (φ ∘ G) q ≤ pent G q := by
  unfold pent
  rw [← Finset.image_image]
  calc ∑ z ∈ ((Finset.univ : Finset X).image G).image φ, Real.negMulLog (pmass (φ ∘ G) q z)
      = ∑ z ∈ ((Finset.univ : Finset X).image G).image φ, Real.negMulLog
          (∑ y ∈ ((Finset.univ : Finset X).image G).filter (φ · = z), pmass G q y) :=
        Finset.sum_congr rfl fun z _ => by rw [pmass_comp]
    _ ≤ ∑ z ∈ ((Finset.univ : Finset X).image G).image φ,
          ∑ y ∈ ((Finset.univ : Finset X).image G).filter (φ · = z),
            Real.negMulLog (pmass G q y) :=
        Finset.sum_le_sum fun z _ =>
          negMulLog_sum_le _ _ fun y _ => pmass_nonneg G hq y
    _ = ∑ y ∈ (Finset.univ : Finset X).image G, Real.negMulLog (pmass G q y) :=
        Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem φ hy) _

/-- Entropy is invariant under reindexing the sample space by an equivalence. -/
lemma pent_equiv (e : X' ≃ X) (F : X → Y) (q : X → ℝ) : pent (F ∘ e) (q ∘ e) = pent F q := by
  unfold pent
  have him : (Finset.univ : Finset X').image (F ∘ e) = (Finset.univ : Finset X).image F := by
    classical
    rw [← Finset.image_image, Finset.image_univ_of_surjective e.surjective]
  rw [him]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold pmass
  rw [Finset.sum_filter, Finset.sum_filter]
  exact e.sum_comp (fun x => if F x = y then q x else 0)

lemma pmass_prod {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂] [DecidableEq Y₁]
    [DecidableEq Y₂] (F₁ : X₁ → Y₁) (F₂ : X₂ → Y₂) (q₁ : X₁ → ℝ) (q₂ : X₂ → ℝ) (y : Y₁ × Y₂) :
    pmass (Prod.map F₁ F₂) (fun x => q₁ x.1 * q₂ x.2) y = pmass F₁ q₁ y.1 * pmass F₂ q₂ y.2 := by
  unfold pmass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  obtain ⟨y₁, y₂⟩ := y
  simp only [Prod.map_apply, Prod.mk.injEq]
  by_cases h1 : F₁ x₁ = y₁ <;> by_cases h2 : F₂ x₂ = y₂ <;> simp [h1, h2]

/-- Entropy of a product law is the sum of the entropies. -/
lemma pent_prod {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂] [DecidableEq Y₁]
    [DecidableEq Y₂] (F₁ : X₁ → Y₁) (F₂ : X₂ → Y₂) (q₁ : X₁ → ℝ) (q₂ : X₂ → ℝ)
    (h₁ : ∑ x, q₁ x = 1) (h₂ : ∑ x, q₂ x = 1) :
    pent (Prod.map F₁ F₂) (fun x => q₁ x.1 * q₂ x.2) = pent F₁ q₁ + pent F₂ q₂ := by
  unfold pent
  rw [← Finset.univ_product_univ, Finset.prodMap_image_product, Finset.sum_product]
  simp only [pmass_prod, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_pmass, h₁, h₂, one_mul, mul_one]

end Pushforward

section Walk

variable {ι : Type u} [Fintype ι]

/-- Affine composition `(a, b) ∘ (c, d) = (a c, a d + b)`. -/
def affComp (g h : ℝ × ℝ) : ℝ × ℝ := (g.1 * h.1, g.1 * h.2 + g.2)

lemma wordAffine_append (S : System ι) (l₁ l₂ : List ι) :
    S.wordAffine (l₁ ++ l₂) = affComp (S.wordAffine l₁) (S.wordAffine l₂) := by
  induction l₁ with
  | nil => simp [System.wordAffine, affComp]
  | cons i l ih =>
    simp only [List.cons_append, System.wordAffine, ih, affComp]
    refine Prod.ext ?_ ?_ <;> simp <;> ring

lemma completeMap_append (S : System ι) {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) :
    S.completeMap (Fin.append u v) = affComp (S.completeMap u) (S.completeMap v) := by
  unfold System.completeMap
  rw [List.ofFn_fin_append, wordAffine_append]

lemma wordWeight_append (S : System ι) {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) :
    S.wordWeight (Fin.append u v) = S.wordWeight u * S.wordWeight v := by
  unfold System.wordWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma walkEntropy_mul_log (S : System ι) (n : ℕ) :
    S.walkEntropy n * Real.log 2 = pent (S.completeMap (n := n)) S.wordWeight := by
  unfold System.walkEntropy
  rw [div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  rfl

lemma sum_wordWeight (S : System ι) (n : ℕ) : ∑ w : Fin n → ι, S.wordWeight w = 1 :=
  sum_prod_weight S.weight S.weight_sum n

/-- **The bridge**: the walk entropy is subadditive. -/
theorem walkEntropySubadditive : WalkEntropySubadditive.{u} := by
  intro ι _ S m n
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right ?_ hl
  rw [add_mul, walkEntropy_mul_log, walkEntropy_mul_log, walkEntropy_mul_log]
  have hF : S.completeMap (n := m + n) ∘ (Fin.appendEquiv (α := ι) m n) =
      affComp.uncurry ∘ Prod.map (S.completeMap (n := m)) (S.completeMap (n := n)) := by
    funext x
    obtain ⟨u, v⟩ := x
    exact completeMap_append S u v
  have hq : S.wordWeight (n := m + n) ∘ (Fin.appendEquiv (α := ι) m n) =
      fun x => S.wordWeight x.1 * S.wordWeight x.2 := by
    funext x
    obtain ⟨u, v⟩ := x
    exact wordWeight_append S u v
  rw [← pent_equiv (Fin.appendEquiv (α := ι) m n), hF, hq,
    ← pent_prod _ _ _ _ (sum_wordWeight S m) (sum_wordWeight S n)]
  exact pent_comp_le _ _ fun x => mul_nonneg (wordWeight_nonneg S _) (wordWeight_nonneg S _)

end Walk

/-! ## The closures proved modulo `WalkEntropySubadditive`, now unconditional -/

theorem closure_A_hRW_limit_full : type_of% @ReaderA.reading_hRW_limit.{u} :=
  closure_A_hRW_limit.{u} walkEntropySubadditive.{u}

theorem closure_B_hRW_limit_full : type_of% @ReaderB.readingHRW_limit :=
  closure_B_hRW_limit walkEntropySubadditive.{0}

theorem closure_C_rw_rate_exists_full : type_of% @ReaderC.SelfSimilar.rw_rate_exists :=
  closure_C_rw_rate_exists walkEntropySubadditive.{0}

theorem closure_C_rw_rate_lim_iff_inf_full : type_of% @ReaderC.SelfSimilar.rw_rate_lim_iff_inf :=
  closure_C_rw_rate_lim_iff_inf walkEntropySubadditive.{0}

theorem closure_C_thm_main_full : type_of% @ReaderC.SelfSimilar.thm_main :=
  closure_C_thm_main walkEntropySubadditive.{0}

end ClosureSelfSimilar

#print axioms ClosureSelfSimilar.walkEntropySubadditive
#print axioms ClosureSelfSimilar.closure_A_hRW_limit_full
#print axioms ClosureSelfSimilar.closure_B_hRW_limit_full
#print axioms ClosureSelfSimilar.closure_C_rw_rate_exists_full
#print axioms ClosureSelfSimilar.closure_C_rw_rate_lim_iff_inf_full
#print axioms ClosureSelfSimilar.closure_C_thm_main_full
