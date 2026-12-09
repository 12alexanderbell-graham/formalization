import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinPlanar
import Closure.LaughlinPlanar
import Closure.LaughlinPlanarB
import Closure.LaughlinPlanarA

/-! # Target O, Laughlin family: reader A's planar reading against the frozen `OAI.Laughlin.planar_gap`
(run 2026-12-09T0428Z).

Frozen statement taken with `type_of%`, never retyped. Main results:
* `A_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLA.reading_cor_plane)`;
* `A_plane_mpr` (converse) and `A_plane_iff`.

Route: reader A's degree-`L` block `PBlock N L` (coordinates on `PCfg N L`, `x : Fin N → Fin (L+1)`, `∑ x = L`) is
identified with reader B's planar tensors supported on total degree `L` by extension by zero (`ext`).
* `inner_ext`: A's inner product is B's `ipPl` of the extensions.
* `ext_HPlane`: `ext (HPlane ψ) = Hpl (ext ψ)`, from `planePairProj_eq`/`Kmat_mulVec` of `ClosurePlanarA.lean` (A's
  projector is the kernel `F(y_i,y_j) F(t, s-t)` on a pair sector) and `B_pairMatPl_eq` + `F_mul_F` (B's matrix
  element is the same product).
* `ext_antisymm`: `PAlt` goes to `IsAntisymmPl`; conversely `ofTens` restricts a degree-`L` B-tensor to A's block.
* `OpLE` is the `ComplexOrder` inequality: real parts from B's block reading (`B_plane_block_iff` of
  `ClosurePlanarB.lean`), imaginary parts both `0` since `HPlane` is symmetric (`HPlane_symm`, sum of the Hermitian
  kernels `Kmat_herm`).
-/

open scoped Matrix ComplexOrder InnerProductSpace ComplexConjugate
open Finset

noncomputable section

namespace TargetO.LaughlinPlanarAfin

open ReaderLA

variable {N L : ℕ}

/-! ## Extension by zero from A's block to B's planar tensors -/

/-- A block configuration as a `ℕ`-valued configuration. -/
def emb' (y : PCfg N L) : Fin N → ℕ := fun i => ((y.1 i : Fin (L + 1)) : ℕ)

theorem emb'_ok (y : PCfg N L) : (∀ i, emb' y i ≤ L) ∧ ∑ i, emb' y i = L :=
  ⟨fun i => Nat.le_of_lt_succ (y.1 i).isLt, y.2⟩

theorem emb'_inj : Function.Injective (emb' (N := N) (L := L)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun h i)

/-- A configuration with entries `≤ L` summing to `L` as a block configuration. -/
def toCfg (z : Fin N → ℕ) (h : (∀ i, z i ≤ L) ∧ ∑ i, z i = L) : PCfg N L :=
  ⟨fun i => ⟨z i, Nat.lt_succ_of_le (h.1 i)⟩, h.2⟩

theorem toCfg_emb' (y : PCfg N L) : toCfg (emb' y) (emb'_ok y) = y := by
  apply Subtype.ext; funext i; rfl

theorem emb'_toCfg (z : Fin N → ℕ) (h : (∀ i, z i ≤ L) ∧ ∑ i, z i = L) : emb' (toCfg z h) = z := rfl

/-- Extension by zero of a block vector to reader B's planar tensors. -/
def ext (ψ : PBlock N L) : ReaderLB.TensPl N := fun z =>
  if h : (∀ i, z i ≤ L) ∧ ∑ i, z i = L then ψ (toCfg z h) else 0

theorem ext_emb' (ψ : PBlock N L) (y : PCfg N L) : ext ψ (emb' y) = ψ y := by
  unfold ext
  split_ifs with h
  · exact congrArg _ (toCfg_emb' y)
  · exact absurd (emb'_ok y) h

theorem ext_off (ψ : PBlock N L) {z : Fin N → ℕ} (hz : ¬ ((∀ i, z i ≤ L) ∧ ∑ i, z i = L)) :
    ext ψ z = 0 := by
  unfold ext; split_ifs; rfl

theorem ext_deg (ψ : PBlock N L) : TargetO.LaughlinPlanarB.Deg L (ext ψ) := by
  intro z hz
  by_contra h
  exact hz (ext_off ψ (fun h' => h h'.2))

theorem ext_box (ψ : PBlock N L) : TargetO.LaughlinPlanarB.Box L (ext ψ) :=
  TargetO.LaughlinPlanarB.box_of_deg (ext_deg ψ)

/-- Degree-`L` tensors are determined by their values on block configurations. -/
theorem tens_ext {f g : ReaderLB.TensPl N} (hf : TargetO.LaughlinPlanarB.Deg L f)
    (hg : TargetO.LaughlinPlanarB.Deg L g) (h : ∀ y : PCfg N L, f (emb' y) = g (emb' y)) : f = g := by
  funext z
  by_cases hz : (∀ i, z i ≤ L) ∧ ∑ i, z i = L
  · rw [← emb'_toCfg z hz]; exact h _
  · have h1 : f z = 0 := by
      by_contra h0; exact hz ⟨TargetO.LaughlinPlanarB.box_of_deg hf z h0, hf z h0⟩
    have h2 : g z = 0 := by
      by_contra h0; exact hz ⟨TargetO.LaughlinPlanarB.box_of_deg hg z h0, hg z h0⟩
    rw [h1, h2]

/-! ## Inner products -/

theorem inner_ext (ψ φ : PBlock N L) : ⟪ψ, φ⟫_ℂ = ReaderLB.ipPl (ext ψ) (ext φ) := by
  unfold ReaderLB.ipPl
  rw [finsum_eq_sum_of_support_subset (s := univ.image (emb' (N := N) (L := L)))]
  · rw [Finset.sum_image (fun a _ b _ h => emb'_inj h)]
    simp only [ext_emb']
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [RCLike.inner_apply, mul_comm]
  · intro z hz
    rw [Function.mem_support] at hz
    by_cases h : (∀ i, z i ≤ L) ∧ ∑ i, z i = L
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨toCfg z h, rfl⟩
    · exfalso; apply hz; rw [ext_off ψ h, map_zero, zero_mul]

/-! ## The Hamiltonians -/

theorem pairs_sum {β : Type*} [AddCommMonoid β] (g : Fin N → Fin N → β) :
    ∑ q ∈ pairs N, g q.1 q.2 = ∑ i, ∑ j ∈ Ioi i, g i j := by
  unfold pairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

theorem upd_mv {i j : Fin N} (hij : i ≠ j) (y : PCfg N L) {t : ℕ}
    (ht : t ≤ TargetO.LaughlinPlanarA.sw i j y) :
    Function.update (Function.update (emb' y) i t) j (emb' y i + emb' y j - t) =
      emb' (TargetO.LaughlinPlanarA.mv hij y t) := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self]
    show _ = (((TargetO.LaughlinPlanarA.mv hij y t).1 k : Fin (L + 1)) : ℕ)
    rw [TargetO.LaughlinPlanarA.mv_j_le hij y ht]; rfl
  · rw [Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      show _ = (((TargetO.LaughlinPlanarA.mv hij y t).1 k : Fin (L + 1)) : ℕ)
      rw [TargetO.LaughlinPlanarA.mv_i_le hij y ht]
    · rw [Function.update_of_ne hki]
      show _ = (((TargetO.LaughlinPlanarA.mv hij y t).1 k : Fin (L + 1)) : ℕ)
      rw [TargetO.LaughlinPlanarA.mv_rest hij y t k hki hkj]; rfl

theorem pair_point {i j : Fin N} (hij : i ≠ j) (ψ : PBlock N L) (y : PCfg N L) :
    planePairProj (L := L) i j ψ y = ReaderLB.pairLiftPl N i j (ext ψ) (emb' y) := by
  rw [TargetO.LaughlinPlanarA.planePairProj_eq hij]
  have h1 := congrFun (TargetO.LaughlinPlanarA.ofLp_toEuclideanLin (TargetO.LaughlinPlanarA.Kmat i j) ψ) y
  refine h1.trans ?_
  rw [TargetO.LaughlinPlanarA.Kmat_mulVec hij]
  unfold ReaderLB.pairLiftPl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ TargetO.LaughlinPlanarA.sw i j y := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [upd_mv hij y ht', ext_emb', TargetO.LaughlinPlanar.B_pairMatPl_eq]
  have hs := TargetO.LaughlinPlanarA.pair_le hij y
  unfold TargetO.LaughlinPlanarA.sw at ht' hs
  rw [← TargetO.LaughlinPlanarA.F_mul_F (emb' y i + emb' y j) (emb' y i) (emb' y j) t
    (emb' y i + emb' y j - t) (by unfold emb'; omega) le_rfl]
  unfold TargetO.LaughlinPlanarA.sw emb'
  push_cast
  ring

theorem ext_HPlane (ψ : PBlock N L) : ext (HPlane N L ψ) = ReaderLB.Hpl N (ext ψ) := by
  refine tens_ext (ext_deg _) (TargetO.LaughlinPlanarB.deg_Hpl (ext_deg ψ)) fun y => ?_
  rw [ext_emb']
  unfold HPlane
  rw [LinearMap.sum_apply]
  show (∑ q ∈ pairs N, planePairProj (L := L) q.1 q.2 ψ) y = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [pairs_sum (fun i j => (planePairProj (L := L) i j ψ) y)]
  show _ = ∑ i, ∑ j ∈ Ioi i, ReaderLB.pairLiftPl N i j (ext ψ) (emb' y)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    pair_point (ne_of_lt (mem_Ioi.mp hj)) ψ y

/-! ## Antisymmetry -/

theorem toCfg_comp (σ : Equiv.Perm (Fin N)) (z : Fin N → ℕ) (h : (∀ i, z i ≤ L) ∧ ∑ i, z i = L)
    (h' : (∀ i, (z ∘ σ) i ≤ L) ∧ ∑ i, (z ∘ σ) i = L) :
    toCfg (z ∘ σ) h' = PCfg.perm σ (toCfg z h) := by
  apply Subtype.ext; funext i; rfl

theorem ok_comp (σ : Equiv.Perm (Fin N)) (z : Fin N → ℕ) :
    ((∀ i, (z ∘ σ) i ≤ L) ∧ ∑ i, (z ∘ σ) i = L) ↔ ((∀ i, z i ≤ L) ∧ ∑ i, z i = L) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by simpa using h1 (σ.symm i), ?_⟩
    rw [← h2]; exact (Equiv.sum_comp σ z).symm
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => h1 (σ i), (Equiv.sum_comp σ z).trans h2⟩

theorem ext_antisymm {ψ : PBlock N L} (hψ : ψ ∈ PAlt N L) : ReaderLB.IsAntisymmPl (ext ψ) := by
  intro σ z
  by_cases h : (∀ i, z i ≤ L) ∧ ∑ i, z i = L
  · have h' := (ok_comp σ z).2 h
    have e1 : ext ψ (z ∘ σ) = ψ (toCfg (z ∘ σ) h') := by
      unfold ext; split_ifs; rfl
    have e2 : ext ψ z = ψ (toCfg z h) := by
      unfold ext; split_ifs; rfl
    rw [e1, e2, toCfg_comp σ z h h']
    exact hψ σ (toCfg z h)
  · have h' : ¬ ((∀ i, (z ∘ σ) i ≤ L) ∧ ∑ i, (z ∘ σ) i = L) := fun h'' => h ((ok_comp σ z).1 h'')
    rw [ext_off ψ h, ext_off ψ h', mul_zero]

/-! ## Symmetry of `HPlane` and the `ComplexOrder` inequality -/

theorem HPlane_symm : (HPlane N L).IsSymmetric := by
  intro x y
  rw [TargetO.LaughlinPlanarA.HPlane_eq, TargetO.LaughlinPlanarA.HPlane_eq, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (TargetO.LaughlinPlanarA.Kmat_herm q.1 q.2) x y

theorem gamma_eq : (γstar : ℝ) = ReaderLB.gammaStar := by
  unfold γstar ReaderLB.gammaStar; rfl

/-- Reader A's quadratic-form inequality on a block vector is reader B's block expression of its extension. -/
theorem opLE_iff (ψ : PBlock N L) :
    (⟪ψ, ((γstar : ℂ) • HPlane N L) ψ⟫_ℂ ≤ ⟪ψ, (HPlane N L ∘ₗ HPlane N L) ψ⟫_ℂ) ↔
      0 ≤ (ReaderLB.ipPl (ext ψ) (ReaderLB.Hpl N (ReaderLB.Hpl N (ext ψ))) -
        (ReaderLB.gammaStar : ℂ) * ReaderLB.ipPl (ext ψ) (ReaderLB.Hpl N (ext ψ))).re := by
  have hs := HPlane_symm (N := N) (L := L)
  have h1 : ⟪ψ, HPlane N L ψ⟫_ℂ = ReaderLB.ipPl (ext ψ) (ReaderLB.Hpl N (ext ψ)) := by
    rw [inner_ext, ext_HPlane]
  have h2 : ⟪ψ, HPlane N L (HPlane N L ψ)⟫_ℂ =
      ReaderLB.ipPl (ext ψ) (ReaderLB.Hpl N (ReaderLB.Hpl N (ext ψ))) := by
    rw [inner_ext, ext_HPlane, ext_HPlane]
  have i1 : (⟪ψ, HPlane N L ψ⟫_ℂ).im = 0 := by
    have h := inner_conj_symm (𝕜 := ℂ) ψ (HPlane N L ψ)
    rw [hs ψ ψ] at h
    exact Complex.conj_eq_iff_im.mp h
  have i2 : (⟪ψ, HPlane N L (HPlane N L ψ)⟫_ℂ).im = 0 := by
    rw [← hs ψ (HPlane N L ψ)]; exact inner_self_im (𝕜 := ℂ) _
  rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right, ← h1, ← h2, ← gamma_eq,
    Complex.le_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    i1, i2]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; exact ⟨by linarith, by simp⟩

/-! ## Main theorems -/

/-- **OpenAI's frozen planar statement implies reader A's `cor:plane`.** -/
theorem A_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLA.reading_cor_plane) := by
  intro hF N hN L ψ hψ
  rw [opLE_iff]
  exact TargetO.LaughlinPlanarB.B_plane_block hF N hN L (ext ψ) (ext_antisymm hψ)
    (fun z hz => ext_off ψ (fun h => hz h.2)) (ext_box ψ)

/-- Restriction of a planar tensor to A's block. -/
def ofTens (f : ReaderLB.TensPl N) : PBlock N L := WithLp.toLp 2 (fun y => f (emb' y))

theorem ext_ofTens {f : ReaderLB.TensPl N} (hf : TargetO.LaughlinPlanarB.Deg L f) :
    ext (ofTens (L := L) f) = f :=
  tens_ext (ext_deg _) hf fun y => by rw [ext_emb']; rfl

theorem ofTens_mem {f : ReaderLB.TensPl N} (hf : ReaderLB.IsAntisymmPl f) : ofTens (L := L) f ∈ PAlt N L := by
  intro σ x
  show f (emb' (PCfg.perm σ x)) = _ * f (emb' x)
  exact hf σ (emb' x)

/-- **Converse: reader A's `cor:plane` implies OpenAI's frozen planar statement** (via reader B's block reading). -/
theorem A_plane_mpr : (type_of% @ReaderLA.reading_cor_plane) → (type_of% @OAI.Laughlin.planar_gap) := by
  intro hA
  apply TargetO.LaughlinPlanarB.B_plane_block_mpr
  intro N hN L f hf hdeg _
  have hd : TargetO.LaughlinPlanarB.Deg L f := fun x hx => by by_contra h; exact hx (hdeg x h)
  have := (opLE_iff (ofTens (L := L) f)).1 (hA N hN L _ (ofTens_mem hf))
  rwa [ext_ofTens hd] at this

theorem A_plane_iff : (type_of% @OAI.Laughlin.planar_gap) ↔ (type_of% @ReaderLA.reading_cor_plane) :=
  ⟨A_plane, A_plane_mpr⟩

end TargetO.LaughlinPlanarAfin

#print axioms TargetO.LaughlinPlanarAfin.A_plane
#print axioms TargetO.LaughlinPlanarAfin.A_plane_mpr
#print axioms TargetO.LaughlinPlanarAfin.A_plane_iff
