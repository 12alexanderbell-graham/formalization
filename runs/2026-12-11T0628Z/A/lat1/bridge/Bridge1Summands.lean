import Closure.Bridge1Defs

/-! # A5 paper 1 (Part 1): the bridge for Theorem 1.4 (d) (unimodular summands)

Writer W5 of run 2026-12-11T0628Z. The frozen lattice is `ℤ^m`, whose sublattices are submodules of `Fin m → ℤ`;
both readers write sublattices as subgroups (reader A) or `ℤ`-submodules (reader B) of `ℚ^m`. Everything below
goes through the inclusion `ℤ^m → ℚ^m`, which is injective and carries submodules of `ℤ^m` isomorphically onto the
subgroups of `ℚ^m` inside `ℤ^m`. -/

open QL QL.P01 Matrix

namespace Bridge1

noncomputable section

variable {m : ℕ}

/-! ## The inclusion `ℤ^m → ℚ^m` -/

/-- The inclusion `ℤ^m → ℚ^m` of coordinate vectors. -/
def w5i (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℚ) where
  toFun v := fun i => (v i : ℚ)
  map_add' a b := by funext i; simp
  map_smul' c a := by funext i; simp

@[simp] lemma w5i_apply (v : Fin m → ℤ) (i : Fin m) : w5i m v i = (v i : ℚ) := rfl

lemma w5i_injective : Function.Injective (w5i m) := by
  intro a b h
  funext i
  exact Int.cast_injective (congrFun h i)

lemma w5i_eq_zq (v : Fin m → ℤ) : w5i m v = ReaderLat1A.zq v := rfl

/-! ## The form -/

/-- The form `b` of `G` on `ℚ^m`, as a bilinear form. -/
def w5B (G : Square m) : LinearMap.BilinForm ℚ (Fin m → ℚ) := Matrix.toBilin' (G.map (Int.cast))

lemma w5B_apply (G : Square m) (x y : Fin m → ℚ) : w5B G x y = form G x y :=
  Matrix.toBilin'_apply' _ _ _

lemma w5B_bilA (G : Square m) (x y : Fin m → ℚ) :
    ReaderLat1A.bil (ReaderLat1A.Gq G) x y = w5B G x y := by
  rw [w5B, Matrix.toBilin'_apply]
  rfl

lemma w5B_bfB (G : Square m) (x y : Fin m → ℚ) : ReaderLat1B.bf G x y = w5B G x y := by
  rw [w5B_apply]
  rfl

lemma w5B_int (G : Square m) (u v : Fin m → ℤ) :
    w5B G (w5i m u) (w5i m v) = ((u ⬝ᵥ G *ᵥ v : ℤ) : ℚ) := by
  rw [w5B, Matrix.toBilin'_apply]
  simp only [dotProduct, mulVec, w5i_apply, Int.cast_sum, Finset.mul_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma w5_symm {G : Square m} (hG : IsGramMatrix G) (i j : Fin m) : G i j = G j i := by
  have h := hG.1.apply j i
  simp only [Matrix.map_apply, star_trivial] at h
  exact Int.cast_injective h

lemma w5B_symm {G : Square m} (hG : IsGramMatrix G) (x y : Fin m → ℚ) :
    w5B G x y = w5B G y x := by
  rw [w5B, Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply]
  rw [w5_symm hG j i]
  ring

lemma w5_pos {G : Square m} (hG : IsGramMatrix G) {x : Fin m → ℚ} (hx : x ≠ 0) :
    0 < w5B G x x := by
  have h := hG.dotProduct_mulVec_pos hx
  rw [w5B_apply]
  simpa [form] using h

lemma w5_dot_symm {G : Square m} (hG : IsGramMatrix G) (u v : Fin m → ℤ) :
    u ⬝ᵥ G *ᵥ v = v ⬝ᵥ G *ᵥ u := by
  have h := w5B_symm hG (w5i m u) (w5i m v)
  rw [w5B_int, w5B_int] at h
  exact Int.cast_injective h

/-! ## Bilinearity, and vanishing on a span -/

lemma w5B_sum_left (G : Square m) {k : ℕ} (c : Fin k → ℚ) (e : Fin k → (Fin m → ℚ))
    (y : Fin m → ℚ) : w5B G (∑ i, c i • e i) y = ∑ i, c i * w5B G (e i) y := by
  rw [map_sum]
  simp [LinearMap.sum_apply]

lemma w5B_orth_qspan {G : Square m} (S : Set (Fin m → ℚ)) {y : Fin m → ℚ}
    (h : ∀ x ∈ S, w5B G x y = 0) : ∀ x ∈ Submodule.span ℚ S, w5B G x y = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]
  | smul c a _ ha => simp [map_smul, ha]

lemma w5_eq_zero_of_orth {G : Square m} (hG : IsGramMatrix G) {S : Set (Fin m → ℚ)}
    {y : Fin m → ℚ} (hy : y ∈ Submodule.span ℚ S) (h : ∀ x ∈ S, w5B G x y = 0) : y = 0 := by
  by_contra hne
  have h1 := w5_pos hG hne
  rw [w5B_orth_qspan S h y hy] at h1
  exact lt_irrefl _ h1

lemma w5B_orth_zspan {G : Square m} (S T : Set (Fin m → ℚ))
    (h : ∀ x ∈ S, ∀ y ∈ T, w5B G x y = 0) :
    ∀ x ∈ Submodule.span ℤ S, ∀ y ∈ Submodule.span ℤ T, w5B G x y = 0 := by
  have key : ∀ x ∈ Submodule.span ℤ S, ∀ y ∈ T, w5B G x y = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add a b _ _ ha hb => intro y hy; simp [map_add, ha y hy, hb y hy]
    | smul c a _ ha =>
        intro y hy
        rw [Int.cast_smul_eq_zsmul ℚ c a |>.symm, map_smul]
        simp [ha y hy]
  intro x hx y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact key x hx y hy
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]
  | smul c a _ ha => rw [← Int.cast_smul_eq_zsmul ℚ c a, map_smul]; simp [ha]

/-! ## Sublattices of `ℤ^m` as subgroups of `ℚ^m` -/

/-- The image in `ℚ^m` of a sublattice of `ℤ^m`. -/
def w5m (L : Submodule ℤ (Fin m → ℤ)) : Submodule ℤ (Fin m → ℚ) := L.map (w5i m)

lemma w5m_mem {L : Submodule ℤ (Fin m → ℤ)} {y : Fin m → ℚ} :
    y ∈ w5m L ↔ ∃ v ∈ L, w5i m v = y := by
  simp [w5m, Submodule.mem_map]

lemma w5m_mem_of (L : Submodule ℤ (Fin m → ℤ)) {v : Fin m → ℤ} (hv : v ∈ L) :
    w5i m v ∈ w5m L := w5m_mem.2 ⟨v, hv, rfl⟩

lemma w5m_mem_iff (L : Submodule ℤ (Fin m → ℤ)) (v : Fin m → ℤ) :
    w5i m v ∈ w5m L ↔ v ∈ L := by
  refine ⟨fun h => ?_, w5m_mem_of L⟩
  obtain ⟨w, hw, hwv⟩ := w5m_mem.1 h
  rwa [w5i_injective hwv] at hw

lemma w5m_le_iff {P L : Submodule ℤ (Fin m → ℤ)} : w5m P ≤ w5m L ↔ P ≤ L :=
  Submodule.map_le_map_iff_of_injective w5i_injective _ _

lemma w5m_injective : Function.Injective (w5m (m := m)) :=
  Submodule.map_injective_of_injective w5i_injective

lemma w5m_bot : (w5m (⊥ : Submodule ℤ (Fin m → ℤ))) = ⊥ := by simp [w5m]

lemma w5m_eq_bot_iff {L : Submodule ℤ (Fin m → ℤ)} : w5m L = ⊥ ↔ L = ⊥ := by
  rw [← w5m_bot]
  exact w5m_injective.eq_iff

lemma w5m_span (S : Set (Fin m → ℤ)) :
    w5m (Submodule.span ℤ S) = Submodule.span ℤ (w5i m '' S) := Submodule.map_span _ _

/-- Every subgroup of `ℚ^m` inside `ℤ^m` is the image of a sublattice. -/
lemma w5m_surjective_on {Q : Submodule ℤ (Fin m → ℚ)}
    (hQ : ∀ x ∈ Q, ∃ v : Fin m → ℤ, w5i m v = x) : ∃ L, w5m L = Q := by
  refine ⟨Q.comap (w5i m), le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := w5m_mem.1 hx
    exact hv
  · intro x hx
    obtain ⟨v, rfl⟩ := hQ x hx
    exact w5m_mem_of _ hx

/-! ## The readers' sublattices -/

lemma w5_spanOfA (vs : List (Fin m → ℤ)) :
    ReaderLat1A.spanOf vs = (w5m (Submodule.span ℤ {v | v ∈ vs})).toAddSubgroup := by
  apply AddSubgroup.toIntSubmodule.injective
  rw [ReaderLat1A.spanOf, AddSubgroup.toIntSubmodule_closure, Submodule.toAddSubgroup_toIntSubmodule,
    w5m_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

lemma w5_spanOfB (vs : List (Fin m → ℤ)) :
    ReaderLat1B.spanOf vs = w5m (Submodule.span ℤ {v | v ∈ vs}) := by
  rw [ReaderLat1B.spanOf, w5m_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

lemma w5_latSubA : ReaderLat1A.latSub m = (w5m (⊤ : Submodule ℤ (Fin m → ℤ))).toAddSubgroup := by
  ext x
  simp only [ReaderLat1A.latSub, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, w5m_mem,
    Submodule.mem_top, true_and]
  rfl

lemma w5_InLamB :
    {x : Fin m → ℚ | ReaderLat1B.InLam x} = ((w5m (⊤ : Submodule ℤ (Fin m → ℤ))) : Set (Fin m → ℚ)) := by
  ext x
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, w5m_mem, Submodule.mem_top, true_and,
    ReaderLat1B.InLam]
  constructor
  · intro h
    refine ⟨fun i => (x i).num, ?_⟩
    funext i
    obtain ⟨z, hz⟩ := h i
    rw [w5i_apply, hz]
    simp
  · rintro ⟨v, rfl⟩ i
    exact ⟨v i, rfl⟩

/-! ## Orthogonal summands -/

lemma w5_perp_mem {G : Square m} (P : Submodule ℤ (Fin m → ℤ)) (q : Fin m → ℤ) :
    q ∈ G.toBilin'.perp P ↔ ∀ u ∈ P, u ⬝ᵥ G *ᵥ q = 0 := by
  simp [LinearMap.BilinForm.perp, Submodule.mem_orthogonalBilin, Matrix.toBilin'_apply']

lemma w5_isSummand_iff {G : Square m} (P L : Submodule ℤ (Fin m → ℤ)) :
    G.toBilin'.IsSummand P L ↔
      P ≤ L ∧ ∀ x ∈ L, ∃ p ∈ P, ∃ q ∈ L, (∀ u ∈ P, u ⬝ᵥ G *ᵥ q = 0) ∧ x = p + q := by
  constructor
  · intro h
    refine ⟨by rw [← h]; exact le_sup_left, fun x hx => ?_⟩
    rw [← h, Submodule.mem_sup] at hx
    obtain ⟨p, hp, q, hq, hx⟩ := hx
    exact ⟨p, hp, q, hq.1, (w5_perp_mem P q).1 hq.2, hx.symm⟩
  · rintro ⟨hPL, hdec⟩
    refine le_antisymm (sup_le hPL inf_le_left) fun x hx => ?_
    obtain ⟨p, hp, q, hq, horth, rfl⟩ := hdec x hx
    exact Submodule.add_mem_sup hp ⟨hq, (w5_perp_mem P q).2 horth⟩

/-- The frozen notion of an orthogonal summand, on the image in `ℚ^m`. -/
lemma w5_summand_bridge {G : Square m} (hG : IsGramMatrix G) (P L : Submodule ℤ (Fin m → ℤ)) :
    G.toBilin'.IsSummand P L ↔
      (∀ x ∈ w5m P, x ∈ (w5m L : Set (Fin m → ℚ))) ∧ ∀ x ∈ (w5m L : Set (Fin m → ℚ)),
        ∃ p ∈ w5m P, ∃ q ∈ (w5m L : Set (Fin m → ℚ)),
          (∀ u ∈ w5m P, w5B G q u = 0) ∧ x = p + q := by
  rw [w5_isSummand_iff]
  constructor
  · rintro ⟨hPL, hdec⟩
    refine ⟨fun x hx => w5m_le_iff.2 hPL hx, fun x hx => ?_⟩
    obtain ⟨x', hx', rfl⟩ := w5m_mem.1 hx
    obtain ⟨p, hp, q, hq, horth, hxpq⟩ := hdec x' hx'
    refine ⟨w5i m p, w5m_mem_of _ hp, w5i m q, w5m_mem_of _ hq, fun u hu => ?_, ?_⟩
    · obtain ⟨u', hu', rfl⟩ := w5m_mem.1 hu
      rw [w5B_int, w5_dot_symm hG q u', horth u' hu']
      simp
    · rw [hxpq, map_add]
  · rintro ⟨hPL, hdec⟩
    refine ⟨w5m_le_iff.1 fun x hx => hPL x hx, fun x hx => ?_⟩
    obtain ⟨p, hp, q, hq, horth, hxpq⟩ := hdec (w5i m x) (w5m_mem_of _ hx)
    obtain ⟨p', hp', rfl⟩ := w5m_mem.1 hp
    obtain ⟨q', hq', rfl⟩ := w5m_mem.1 hq
    refine ⟨p', hp', q', hq', fun u hu => ?_, ?_⟩
    · have h := horth (w5i m u) (w5m_mem_of _ hu)
      rw [w5B_int] at h
      have : q' ⬝ᵥ G *ᵥ u = 0 := by exact_mod_cast h
      rw [w5_dot_symm hG u q', this]
    · exact w5i_injective (by rw [hxpq, map_add])

/-! ## Unimodularity -/

lemma w5B_sum_right (G : Square m) {k : ℕ} (c : Fin k → ℚ) (e : Fin k → (Fin m → ℚ))
    (x : Fin m → ℚ) : w5B G x (∑ i, c i • e i) = ∑ i, c i * w5B G x (e i) := by
  rw [map_sum]
  simp

/-- The frozen `IsUnimodular` says that `L` is its own dual inside the `ℚ`-span of `L`. -/
lemma w5_unimod_bridge {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    IsUnimodular G L ↔
      ∀ y : Fin m → ℚ, (y ∈ Submodule.span ℚ ((w5m L : Set (Fin m → ℚ))) ∧
        ∀ u ∈ w5m L, ∃ z : ℤ, w5B G y u = (z : ℚ)) ↔ y ∈ w5m L := by
  constructor
  · -- a functional on `L` is given by a vector of `L`, so a vector of the dual lies in `L`
    intro h y
    constructor
    · rintro ⟨hspan, hint⟩
      have hz' : ∀ v : L, ∃ z : ℤ, w5B G (w5i m (v : Fin m → ℤ)) y = (z : ℚ) := by
        intro v
        obtain ⟨z, hz⟩ := hint _ (w5m_mem_of L v.2)
        exact ⟨z, by rw [w5B_symm hG]; exact hz⟩
      have hFc : ∀ v : L, (((w5B G (w5i m (v : Fin m → ℤ)) y).num : ℤ) : ℚ)
          = w5B G (w5i m (v : Fin m → ℤ)) y := by
        intro v
        obtain ⟨z, hz⟩ := hz' v
        rw [hz]
        simp
      let f : L →ₗ[ℤ] ℤ :=
        { toFun := fun v => (w5B G (w5i m (v : Fin m → ℤ)) y).num
          map_add' := by
            intro a b
            apply Int.cast_injective (α := ℚ)
            rw [Int.cast_add, hFc, hFc, hFc]
            rw [show ((a + b : L) : Fin m → ℤ) = (a : Fin m → ℤ) + (b : Fin m → ℤ) from rfl,
              map_add, map_add]
            simp
          map_smul' := by
            intro c a
            apply Int.cast_injective (α := ℚ)
            rw [RingHom.id_apply, zsmul_eq_mul, Int.cast_mul, hFc, hFc]
            rw [show ((c • a : L) : Fin m → ℤ) = c • (a : Fin m → ℤ) from rfl, map_smul,
              ← Int.cast_smul_eq_zsmul ℚ c (w5i m (a : Fin m → ℤ)), map_smul]
            simp }
      obtain ⟨u, hu, hfu⟩ := h f
      have horth : ∀ x ∈ (w5m L : Set (Fin m → ℚ)), w5B G x (y - w5i m u) = 0 := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := w5m_mem.1 hx
        have h1 : w5B G (w5i m v) y = ((f ⟨v, hv⟩ : ℤ) : ℚ) := (hFc ⟨v, hv⟩).symm
        have h2 : w5B G (w5i m v) (w5i m u) = ((v ⬝ᵥ G *ᵥ u : ℤ) : ℚ) := w5B_int G v u
        have h3 : (f ⟨v, hv⟩ : ℤ) = v ⬝ᵥ G *ᵥ u := hfu ⟨v, hv⟩
        rw [map_sub, h1, h2, h3]
        simp
      have hmem : y - w5i m u ∈ Submodule.span ℚ ((w5m L : Set (Fin m → ℚ))) :=
        Submodule.sub_mem _ hspan (Submodule.subset_span (w5m_mem_of L hu))
      have hy0 : y = w5i m u := sub_eq_zero.mp (w5_eq_zero_of_orth hG hmem horth)
      rw [hy0]
      exact w5m_mem_of L hu
    · intro hy
      refine ⟨Submodule.subset_span hy, fun u hu => ?_⟩
      obtain ⟨v, hv, rfl⟩ := w5m_mem.1 hy
      obtain ⟨w, hw, rfl⟩ := w5m_mem.1 hu
      exact ⟨v ⬝ᵥ G *ᵥ w, w5B_int G v w⟩
  · -- a functional on `L` extends to the `ℚ`-span, where the form represents it by a vector
    intro hD f
    obtain ⟨k, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) L
    set e : Fin k → (Fin m → ℚ) := fun i => w5i m ((bas i : L) : Fin m → ℤ) with he
    have heL : ∀ i, e i ∈ w5m L := fun i => w5m_mem_of L (bas i).2
    have hindepZ : LinearIndependent ℤ e := by
      have h1 : LinearMap.ker ((w5i m).comp L.subtype) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        exact w5i_injective.comp Subtype.coe_injective
      exact bas.linearIndependent.map' ((w5i m).comp L.subtype) h1
    have hindep : LinearIndependent ℚ e := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hindepZ
    set M : Matrix (Fin k) (Fin k) ℚ := fun i j => w5B G (e i) (e j) with hM
    have hdet : IsUnit M.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨c, hc, hcz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hw : (∑ j, c j • e j) = 0 := by
        refine w5_eq_zero_of_orth hG (S := Set.range e) ?_ ?_
        · exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · rintro x ⟨i, rfl⟩
          rw [w5B_sum_right]
          have : ∑ j, c j * w5B G (e i) (e j) = (M *ᵥ c) i := by
            simp only [hM, Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [this, hcz]
          rfl
      exact hc (funext fun i => Fintype.linearIndependent_iff.1 hindep c hw i)
    set cc : Fin k → ℚ := M⁻¹ *ᵥ (fun i => ((f (bas i) : ℤ) : ℚ)) with hcc
    set y : Fin m → ℚ := ∑ j, cc j • e j with hy
    have key1 : ∀ i, w5B G (e i) y = ((f (bas i) : ℤ) : ℚ) := by
      intro i
      rw [hy, w5B_sum_right]
      have h1 : ∑ j, cc j * w5B G (e i) (e j) = (M *ᵥ cc) i := by
        simp only [hM, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h1, hcc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have key2 : ∀ v : L, w5B G (w5i m (v : Fin m → ℤ)) y = ((f v : ℤ) : ℚ) := by
      intro v
      have h0 : ∑ i, (((bas.repr v) i : ℤ) : ℚ) • e i = w5i m (v : Fin m → ℤ) := by
        have h1 : ((w5i m).comp L.subtype) (∑ i, bas.repr v i • bas i)
            = ((w5i m).comp L.subtype) v := by rw [bas.sum_repr]
        rw [map_sum] at h1
        simp only [map_zsmul, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℚ _ _)
      rw [← h0, w5B_sum_left]
      have h2 : ∀ i, (((bas.repr v) i : ℤ) : ℚ) * w5B G (e i) y
          = (((bas.repr v) i * f (bas i) : ℤ) : ℚ) := by
        intro i; rw [key1]; push_cast; ring
      rw [Finset.sum_congr rfl fun i _ => h2 i]
      rw [← Int.cast_sum]
      congr 1
      have h3 : f v = f (∑ i, bas.repr v i • bas i) := by rw [bas.sum_repr]
      rw [h3, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, smul_eq_mul]
    have hyspan : y ∈ Submodule.span ℚ ((w5m L : Set (Fin m → ℚ))) := by
      rw [hy]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (heL j))
    have hyint : ∀ u ∈ w5m L, ∃ z : ℤ, w5B G y u = (z : ℚ) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := w5m_mem.1 hu
      exact ⟨f ⟨v, hv⟩, by rw [w5B_symm hG]; exact key2 ⟨v, hv⟩⟩
    obtain ⟨u, hu, hyu⟩ := w5m_mem.1 ((hD y).1 ⟨hyspan, hyint⟩)
    refine ⟨u, hu, fun v => ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [← key2 v, ← hyu, w5B_int]

/-! ## The three properties, for each reader -/

lemma w5_bot_toAddSubgroup :
    (⊥ : Submodule ℤ (Fin m → ℚ)).toAddSubgroup = (⊥ : AddSubgroup (Fin m → ℚ)) := by
  ext x; simp

/-- Every subgroup of `ℚ^m` whose members have integral coordinates comes from a sublattice. -/
lemma w5_exists_subA {Q : AddSubgroup (Fin m → ℚ)}
    (hQ : ∀ x ∈ Q, ∃ v : Fin m → ℤ, w5i m v = x) : ∃ L, (w5m L).toAddSubgroup = Q := by
  obtain ⟨L, hL⟩ := w5m_surjective_on (Q := AddSubgroup.toIntSubmodule Q) hQ
  exact ⟨L, by rw [hL]; rfl⟩

lemma w5_summandA {G : Square m} (hG : IsGramMatrix G) (P L : Submodule ℤ (Fin m → ℤ)) :
    G.toBilin'.IsSummand P L ↔
      ReaderLat1A.orthSummand (ReaderLat1A.Gq G) (w5m L).toAddSubgroup (w5m P).toAddSubgroup := by
  rw [w5_summand_bridge hG]
  simp only [ReaderLat1A.orthSummand, w5B_bilA, Submodule.mem_toAddSubgroup, SetLike.mem_coe,
    SetLike.le_def]

lemma w5_summandB {G : Square m} (hG : IsGramMatrix G) (P L : Submodule ℤ (Fin m → ℤ)) :
    G.toBilin'.IsSummand P L ↔
      ReaderLat1B.IsOrthSummandIn G ((w5m L : Set (Fin m → ℚ))) (w5m P) := by
  rw [w5_summand_bridge hG]
  simp only [ReaderLat1B.IsOrthSummandIn, w5B_bfB, SetLike.mem_coe]

lemma w5_unimodA {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    IsUnimodular G L ↔
      ReaderLat1A.IsUnimodularLat (ReaderLat1A.Gq G) (w5m L).toAddSubgroup := by
  rw [w5_unimod_bridge hG, ReaderLat1A.IsUnimodularLat, Set.ext_iff]
  simp only [ReaderLat1A.dualIn, Set.mem_setOf_eq, w5B_bilA, Submodule.mem_toAddSubgroup,
    SetLike.mem_coe, Submodule.coe_toAddSubgroup]

lemma w5_unimodB {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    IsUnimodular G L ↔ ReaderLat1B.IsUnimodular G (w5m L) := by
  rw [w5_unimod_bridge hG]
  simp only [ReaderLat1B.IsUnimodular, w5B_bfB]

lemma w5_indecA {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    G.toBilin'.IsIndecomposable L ↔
      ReaderLat1A.IsIndecomposable (ReaderLat1A.Gq G) (w5m L).toAddSubgroup := by
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨fun h => hne (w5m_eq_bot_iff.1 ?_), fun Q hQ => ?_⟩
    · rw [← Submodule.toAddSubgroup_inj, h, w5_bot_toAddSubgroup]
    · obtain ⟨Q', hQ'⟩ : ∃ Q', (w5m Q').toAddSubgroup = Q := by
        refine w5_exists_subA fun x hx => ?_
        obtain ⟨v, _, hv⟩ := w5m_mem.1 ((Submodule.mem_toAddSubgroup _).1 (hQ.1 hx))
        exact ⟨v, hv⟩
      subst hQ'
      rcases hall Q' ((w5_summandA hG Q' L).2 hQ) with h | h
      · exact Or.inl (by rw [h, w5m_bot, w5_bot_toAddSubgroup])
      · exact Or.inr (by rw [h])
  · rintro ⟨hne, hall⟩
    refine ⟨fun h => hne ?_, fun Q hQ => ?_⟩
    · rw [h, w5m_bot, w5_bot_toAddSubgroup]
    · rcases hall (w5m Q).toAddSubgroup ((w5_summandA hG Q L).1 hQ) with h | h
      · refine Or.inl (w5m_eq_bot_iff.1 ?_)
        rw [← Submodule.toAddSubgroup_inj, h, w5_bot_toAddSubgroup]
      · exact Or.inr (w5m_injective ((Submodule.toAddSubgroup_inj _ _).1 h))

lemma w5_indecB {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    G.toBilin'.IsIndecomposable L ↔ ReaderLat1B.IsIndecomposable G (w5m L) := by
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨fun h => hne (w5m_eq_bot_iff.1 h), fun Q hQ => ?_⟩
    obtain ⟨Q', hQ'⟩ : ∃ Q', w5m Q' = Q := by
      refine w5m_surjective_on fun x hx => ?_
      obtain ⟨v, _, hv⟩ := w5m_mem.1 (hQ.1 x hx)
      exact ⟨v, hv⟩
    subst hQ'
    rcases hall Q' ((w5_summandB hG Q' L).2 hQ) with h | h
    · exact Or.inl (by rw [h, w5m_bot])
    · exact Or.inr (by rw [h])
  · rintro ⟨hne, hall⟩
    refine ⟨fun h => hne (by rw [h, w5m_bot]), fun Q hQ => ?_⟩
    rcases hall (w5m Q) ((w5_summandB hG Q L).1 hQ) with h | h
    · exact Or.inl (w5m_eq_bot_iff.1 h)
    · exact Or.inr (w5m_injective h)

/-! ## Orthogonality of generators, and the three properties together -/

lemma w5_orth_lists {G : Square m} (_hG : IsGramMatrix G) (g g' : List (Fin m → ℤ)) :
    (∀ u ∈ g, ∀ v ∈ g', u ⬝ᵥ G *ᵥ v = 0) ↔
      ∀ x ∈ w5m (Submodule.span ℤ {v | v ∈ g}), ∀ y ∈ w5m (Submodule.span ℤ {v | v ∈ g'}),
        w5B G x y = 0 := by
  constructor
  · intro h
    rw [w5m_span, w5m_span]
    refine w5B_orth_zspan _ _ ?_
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    rw [w5B_int, h u hu v hv]
    simp
  · intro h u hu v hv
    have h1 := h (w5i m u) (w5m_mem_of _ (Submodule.subset_span hu)) (w5i m v)
      (w5m_mem_of _ (Submodule.subset_span hv))
    rw [w5B_int] at h1
    exact_mod_cast h1

lemma w5_propsA {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    (G.toBilin'.IsSummand L ⊤ ∧ IsUnimodular G L ∧ G.toBilin'.IsIndecomposable L) ↔
      (ReaderLat1A.orthSummand (ReaderLat1A.Gq G) (ReaderLat1A.latSub m) (w5m L).toAddSubgroup ∧
        ReaderLat1A.IsUnimodularLat (ReaderLat1A.Gq G) (w5m L).toAddSubgroup ∧
        ReaderLat1A.IsIndecomposable (ReaderLat1A.Gq G) (w5m L).toAddSubgroup) := by
  rw [w5_summandA hG L ⊤, w5_unimodA hG L, w5_indecA hG L, w5_latSubA]

lemma w5_propsB {G : Square m} (hG : IsGramMatrix G) (L : Submodule ℤ (Fin m → ℤ)) :
    (G.toBilin'.IsSummand L ⊤ ∧ IsUnimodular G L ∧ G.toBilin'.IsIndecomposable L) ↔
      ReaderLat1B.IsIndecUnimodSummand G (w5m L) := by
  rw [w5_summandB hG L ⊤, w5_unimodB hG L, w5_indecB hG L,
    ReaderLat1B.IsIndecUnimodSummand, ReaderLat1B.IsUnimodSummand, w5_InLamB]
  tauto

/-! ## Theorem 1.4 (d): the four bridges -/

theorem summands_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreUnimodularSummands G l ↔
      (∀ vs ∈ l, ReaderLat1A.orthSummand (ReaderLat1A.Gq G) (ReaderLat1A.latSub m) (ReaderLat1A.spanOf vs) ∧
          ReaderLat1A.IsUnimodularLat (ReaderLat1A.Gq G) (ReaderLat1A.spanOf vs)) ∧
        l.Pairwise fun vs ws => ∀ u ∈ ReaderLat1A.spanOf vs, ∀ w ∈ ReaderLat1A.spanOf ws,
          ReaderLat1A.bil (ReaderLat1A.Gq G) u w = 0 := by
  have key : ∀ a b : List (Fin m → ℤ),
      (∀ u ∈ a, ∀ v ∈ b, u ⬝ᵥ G *ᵥ v = 0) ↔
        (∀ u ∈ ReaderLat1A.spanOf a, ∀ w ∈ ReaderLat1A.spanOf b,
          ReaderLat1A.bil (ReaderLat1A.Gq G) u w = 0) := by
    intro a b
    rw [w5_orth_lists hG a b]
    simp only [w5_spanOfA, w5B_bilA, Submodule.mem_toAddSubgroup]
  rw [AreUnimodularSummands]
  refine and_congr (forall₂_congr fun g hg => ?_) ?_
  · rw [w5_summandA hG _ ⊤, w5_unimodA hG, w5_latSubA, w5_spanOfA]
  · exact ⟨fun h => h.imp fun hab => (key _ _).1 hab,
      fun h => h.imp fun hab => (key _ _).2 hab⟩

theorem allSummands_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreAllUnimodularSummands G l ↔
      {P : AddSubgroup (Fin m → ℚ) | ∃ vs ∈ l, P = ReaderLat1A.spanOf vs} =
        {P | ReaderLat1A.orthSummand (ReaderLat1A.Gq G) (ReaderLat1A.latSub m) P ∧
          ReaderLat1A.IsUnimodularLat (ReaderLat1A.Gq G) P ∧ ReaderLat1A.IsIndecomposable (ReaderLat1A.Gq G) P} := by
  rw [AreAllUnimodularSummands, Set.ext_iff]
  constructor
  · intro h P
    constructor
    · rintro ⟨vs, hvs, rfl⟩
      rw [w5_spanOfA]
      exact (w5_propsA hG _).1 ((h (Submodule.span ℤ {v | v ∈ vs})).1 ⟨vs, hvs, rfl⟩)
    · intro hP
      obtain ⟨L, hL⟩ : ∃ L, (w5m L).toAddSubgroup = P := by
        refine w5_exists_subA fun x hx => ?_
        have hx' := hP.1.1 hx
        rw [w5_latSubA] at hx'
        obtain ⟨v, _, hv⟩ := w5m_mem.1 ((Submodule.mem_toAddSubgroup _).1 hx')
        exact ⟨v, hv⟩
      subst hL
      obtain ⟨g, hg, hspan⟩ := (h L).2 ((w5_propsA hG L).2 hP)
      exact ⟨g, hg, by rw [w5_spanOfA, hspan]⟩
  · intro h L
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (w5_propsA hG _).2
        ((h (w5m (Submodule.span ℤ {v | v ∈ g})).toAddSubgroup).1 ⟨g, hg, (w5_spanOfA g).symm⟩)
    · intro hprops
      obtain ⟨g, hg, hPg⟩ := (h (w5m L).toAddSubgroup).2 ((w5_propsA hG L).1 hprops)
      rw [w5_spanOfA] at hPg
      exact ⟨g, hg, (w5m_injective ((Submodule.toAddSubgroup_inj _ _).1 hPg)).symm⟩

theorem summands_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreUnimodularSummands G l ↔
      ∀ i j (hi : i < l.length) (hj : j < l.length), ReaderLat1B.IsUnimodSummand G (ReaderLat1B.spanOf l[i]) ∧
        (i ≠ j → ReaderLat1B.OrthSubs G (ReaderLat1B.spanOf l[i]) (ReaderLat1B.spanOf l[j])) := by
  have keyU : ∀ g : List (Fin m → ℤ),
      (G.toBilin'.IsSummand (Submodule.span ℤ {v | v ∈ g}) ⊤ ∧
          IsUnimodular G (Submodule.span ℤ {v | v ∈ g}))
        ↔ ReaderLat1B.IsUnimodSummand G (ReaderLat1B.spanOf g) := by
    intro g
    rw [w5_summandB hG _ ⊤, w5_unimodB hG, ReaderLat1B.IsUnimodSummand, w5_spanOfB, w5_InLamB]
  have keyO : ∀ a b : List (Fin m → ℤ),
      (∀ u ∈ a, ∀ v ∈ b, u ⬝ᵥ G *ᵥ v = 0) ↔
        ReaderLat1B.OrthSubs G (ReaderLat1B.spanOf a) (ReaderLat1B.spanOf b) := by
    intro a b
    rw [w5_orth_lists hG a b, ReaderLat1B.OrthSubs]
    simp only [w5_spanOfB, w5B_bfB]
  have hsymmO : ∀ a b : List (Fin m → ℤ),
      (∀ u ∈ a, ∀ v ∈ b, u ⬝ᵥ G *ᵥ v = 0) → (∀ u ∈ b, ∀ v ∈ a, u ⬝ᵥ G *ᵥ v = 0) := by
    intro a b h u hu v hv
    rw [w5_dot_symm hG]
    exact h v hv u hu
  rw [AreUnimodularSummands, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨h1, h2⟩ i j hi hj
    refine ⟨(keyU _).1 (h1 _ (List.getElem_mem hi)), fun hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (keyO _ _).1 (h2 i j hi hj hlt)
    · exact (keyO _ _).1 (hsymmO _ _ (h2 j i hj hi hlt))
  · intro h
    refine ⟨fun g hg => ?_, fun i j hi hj hij => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
      exact (keyU _).2 (h i i hi hi).1
    · exact (keyO _ _).2 ((h i j hi hj).2 (Nat.ne_of_lt hij))

theorem allSummands_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreAllUnimodularSummands G l ↔
      {P | ∃ B ∈ l, P = ReaderLat1B.spanOf B} = {P | ReaderLat1B.IsIndecUnimodSummand G P} := by
  rw [AreAllUnimodularSummands, Set.ext_iff]
  constructor
  · intro h P
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [w5_spanOfB]
      exact (w5_propsB hG _).1 ((h (Submodule.span ℤ {v | v ∈ g})).1 ⟨g, hg, rfl⟩)
    · intro hP
      obtain ⟨L, hL⟩ : ∃ L, w5m L = P := by
        refine w5m_surjective_on fun x hx => ?_
        have hx' := hP.1.1.1 x hx
        rw [w5_InLamB] at hx'
        obtain ⟨v, _, hv⟩ := w5m_mem.1 hx'
        exact ⟨v, hv⟩
      subst hL
      obtain ⟨g, hg, hspan⟩ := (h L).2 ((w5_propsB hG L).2 hP)
      exact ⟨g, hg, by rw [w5_spanOfB, hspan]⟩
  · intro h L
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (w5_propsB hG _).2
        ((h (w5m (Submodule.span ℤ {v | v ∈ g}))).1 ⟨g, hg, (w5_spanOfB g).symm⟩)
    · intro hprops
      obtain ⟨g, hg, hPg⟩ := (h (w5m L)).2 ((w5_propsB hG L).1 hprops)
      rw [w5_spanOfB] at hPg
      exact ⟨g, hg, (w5m_injective hPg).symm⟩

end

#print axioms Bridge1.summands_A
#print axioms Bridge1.allSummands_A
#print axioms Bridge1.summands_B
#print axioms Bridge1.allSummands_B

end Bridge1
