import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Readings.Heisenberg
import Closure.HL.HFrozen
import Closure.HL.HBasic
import Closure.HL.HStates
import Closure.HL.HEdges
import Closure.HL.ClosureA
import Closure.HL.HCompareC

/-!
# Closure.HModelC (O157 closure, run 2026-12-09T1228Z)

The frozen model of reader C's quasi-local algebra: reader A's `QLT d n` (norm closure in `B(ℓ²(Conf))`
of the local algebras), a C*-algebra because it is closed (`mA_cstar`), with `ι G = localQL G`
(`mA_iota`: `localOp G` is additive, linear, multiplicative, unital, star-preserving and injective;
compatible with reader C's `liftTo`; the union of its ranges is a star subalgebra, hence dense in
`QLT`) and `T x` = conjugation by reader A's `Uop x`, `Uinv x` (`mA_T`, built from
`Phi`-conjugation of the frozen `operatorRelabel`, which `Phi_transl` identifies with conjugation by
`Uop x`). `toQ := Psi d n` (Closure.HClosureA). Reader C's Hamiltonian is mapped to reader A's `ham`
(`mA_iota_ham`, via the pair-product lemma `mA_pair` and the edge sums of Closure.HEdges), so reader C's
box dynamics is the frozen `finiteDynamics` (`toQ_boxDyn`).
-/

namespace ClosureH

open OAI.Heisenberg
open Filter Topology

attribute [-instance] isClosed_quasiLocal

noncomputable section

variable {n d : ℕ}

theorem mA_localOp_apply (F : Finset (Site d))
    (A : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ)
    (ψ : ReaderHA.Hil d n) (σ : ReaderHA.Conf d n) :
    ReaderHA.localOp F A ψ σ =
      ∑ t, A (ReaderHA.restrict F σ) t * ψ (ReaderHA.replace F σ t) := by
  simp only [ReaderHA.localOp, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, matUnit_apply,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single (ReaderHA.restrict F σ)]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun t _ => if_neg (Ne.symm hb)
  · simp

theorem mA_localOp_mul (F : Finset (Site d))
    (A B : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ) :
    ReaderHA.localOp F (A * B) = ReaderHA.localOp F A * ReaderHA.localOp F B := by
  ext ψ σ
  rw [ContinuousLinearMap.mul_apply, mA_localOp_apply, mA_localOp_apply]
  simp only [mA_localOp_apply, ReaderHA.restrict_replace, ReaderHA.replace_replace,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mA_localOp_add (F : Finset (Site d))
    (A B : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ) :
    ReaderHA.localOp F (A + B) = ReaderHA.localOp F A + ReaderHA.localOp F B := by
  ext ψ σ
  rw [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, mA_localOp_apply,
    mA_localOp_apply, mA_localOp_apply, ← Finset.sum_add_distrib]
  simp only [Matrix.add_apply, add_mul]

theorem mA_localOp_smul (F : Finset (Site d)) (c : ℂ)
    (A : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ) :
    ReaderHA.localOp F (c • A) = c • ReaderHA.localOp F A := by
  ext ψ σ
  rw [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, mA_localOp_apply,
    mA_localOp_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem mA_localOp_one (F : Finset (Site d)) :
    ReaderHA.localOp (twoS := n) F 1 = 1 := by
  ext ψ σ
  rw [mA_localOp_apply, ContinuousLinearMap.one_apply]
  rw [Finset.sum_eq_single (ReaderHA.restrict F σ)]
  · rw [Matrix.one_apply_eq, one_mul, ReaderHA.replace_restrict]
  · intro b _ hb
    rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul]
  · simp

theorem mA_star_matUnit (F : Finset (Site d)) (s t : F → ReaderHA.Lbl n) :
    star (ReaderHA.matUnit (d := d) F s t) = ReaderHA.matUnit F t s := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let e : ReaderHA.Conf d n ≃ ReaderHA.Conf d n :=
    Function.Involutive.toPerm _ (ReaderHA.swapMap_involutive F s t)
  rw [← e.tsum_eq]
  congr 1
  funext σ
  have he : e σ = ReaderHA.replace F σ (Equiv.swap s t (ReaderHA.restrict F σ)) := rfl
  rw [matUnit_apply, matUnit_apply, he, ReaderHA.restrict_replace, ReaderHA.replace_replace]
  by_cases h : ReaderHA.restrict F σ = s
  · have hr : ReaderHA.replace F σ s = σ := h ▸ ReaderHA.replace_restrict F σ
    rw [h, Equiv.swap_apply_left, if_pos rfl, if_pos rfl, hr]
  · have h2 : ¬ (Equiv.swap s t (ReaderHA.restrict F σ) = t) := by
      intro h'
      apply h
      have := congrArg (Equiv.swap s t) h'
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    rw [if_neg h, if_neg h2, inner_zero_left, inner_zero_right]

theorem mA_localOp_star (F : Finset (Site d))
    (A : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ) :
    ReaderHA.localOp F (star A) = star (ReaderHA.localOp F A) := by
  have h1 : ∀ (s : Finset (F → ReaderHA.Lbl n)) (f : (F → ReaderHA.Lbl n) → ReaderHA.BH d n),
      star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := fun s f => star_sum s f
  rw [ReaderHA.localOp, ReaderHA.localOp, h1]
  simp_rw [h1, star_smul, mA_star_matUnit]
  rw [Finset.sum_comm]
  rfl

/-- The reference configuration (all labels `0`). -/
def mA_conf0 : ReaderHA.Conf d n := ⟨fun _ => 0, by simp⟩

open Classical in
theorem mA_localOp_entry (F : Finset (Site d))
    (A : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ) (s t : F → ReaderHA.Lbl n) :
    ReaderHA.localOp F A
      (lp.single 2 (ReaderHA.replace F mA_conf0 t) (1 : ℂ) : ReaderHA.Hil d n)
      (ReaderHA.replace F mA_conf0 s) = A s t := by
  rw [mA_localOp_apply, ReaderHA.restrict_replace, Finset.sum_eq_single t]
  · rw [ReaderHA.replace_replace, lp.single_apply_self, mul_one]
  · intro b _ hb
    rw [ReaderHA.replace_replace, lp.single_apply_ne, mul_zero]
    intro h
    apply hb
    have := congrArg (ReaderHA.restrict F) h
    rwa [ReaderHA.restrict_replace, ReaderHA.restrict_replace] at this
  · simp

theorem mA_localOp_injective (F : Finset (Site d)) :
    Function.Injective (ReaderHA.localOp (d := d) (twoS := n) F) := by
  intro A B h
  ext s t
  rw [← mA_localOp_entry F A s t, ← mA_localOp_entry F B s t, h]

theorem mA_localOp_liftTo (F G : Finset (Site d)) (hFG : F ⊆ G) (B : ReaderHC.LocalAlg n F) :
    ReaderHA.localOp G (ReaderHC.liftTo G F B) = ReaderHA.localOp F B := by
  classical
  ext ψ σ
  rw [mA_localOp_apply, mA_localOp_apply]
  let P : (G → Fin (n + 1)) → Prop := fun g => ∀ z : G, z.1 ∉ F → ReaderHA.restrict G σ z = g z
  have hres : ReaderHC.restrictTo G F (ReaderHA.restrict G σ) = ReaderHA.restrict F σ := by
    funext z
    simp [ReaderHC.restrictTo, ReaderHA.restrict, hFG z.2]
  have hrep : ∀ g, P g → ReaderHA.replace G σ g = ReaderHA.replace F σ (ReaderHC.restrictTo G F g) := by
    intro g hg
    apply Subtype.ext
    funext y
    by_cases hyF : y ∈ F
    · have hyG := hFG hyF
      simp [ReaderHA.replace, ReaderHC.restrictTo, hyF, hyG]
    · by_cases hyG : y ∈ G
      · simp only [ReaderHA.replace, ReaderHC.restrictTo, dif_pos hyG, dif_neg hyF]
        exact (hg ⟨y, hyG⟩ hyF).symm
      · simp [ReaderHA.replace, hyF, hyG]
  have e1 : ∀ g, ReaderHC.liftTo G F B (ReaderHA.restrict G σ) g * ψ (ReaderHA.replace G σ g) =
      if P g then B (ReaderHA.restrict F σ) (ReaderHC.restrictTo G F g) *
        ψ (ReaderHA.replace F σ (ReaderHC.restrictTo G F g)) else 0 := by
    intro g
    by_cases hP : P g
    · rw [if_pos hP, ReaderHC.liftTo, if_pos hP, hres, hrep g hP]
    · rw [if_neg hP, ReaderHC.liftTo, if_neg hP, zero_mul]
  rw [Finset.sum_congr rfl fun g _ => e1 g, ← Finset.sum_filter]
  refine Finset.sum_nbij' (ReaderHC.restrictTo G F)
    (fun u z => if hz : z.1 ∈ F then u ⟨z.1, hz⟩ else σ.1 z.1) ?_ ?_ ?_ ?_ ?_
  · intro g _
    exact Finset.mem_univ _
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun z hz => ?_⟩
    simp [ReaderHA.restrict, hz]
  · intro g hg
    rw [Finset.mem_filter] at hg
    funext z
    by_cases hz : z.1 ∈ F
    · simp [ReaderHC.restrictTo, hz, z.2]
    · simp only [dif_neg hz]
      exact hg.2 z hz
  · intro u _
    funext z
    simp [ReaderHC.restrictTo, z.2, hFG z.2]
  · intro g _
    rfl

/-! ### The pair product -/

theorem mA_pair (x y : Site d) (hxy : x ≠ y) (P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ReaderHC.liftTo {x, y} {x} (ReaderHC.siteMat x P) *
      ReaderHC.liftTo {x, y} {y} (ReaderHC.siteMat y Q) = ReaderHC.pairMat x y P Q := by
  classical
  ext f g
  let h0 : ({x, y} : Finset (Site d)) → Fin (n + 1) := fun z => if z.1 = x then g z else f z
  rw [Matrix.mul_apply, Finset.sum_eq_single h0]
  · have c1 : ∀ z : ({x, y} : Finset (Site d)), z.1 ∉ ({x} : Finset (Site d)) → f z = h0 z := by
      intro z hz
      have : z.1 ≠ x := by simpa using hz
      simp [h0, this]
    have c2 : ∀ z : ({x, y} : Finset (Site d)), z.1 ∉ ({y} : Finset (Site d)) → h0 z = g z := by
      intro z hz
      have hzy : z.1 ≠ y := by simpa using hz
      have hzx : z.1 = x := by
        rcases Finset.mem_insert.mp z.2 with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hzy
      simp [h0, hzx]
    simp only [ReaderHC.liftTo]
    rw [if_pos c1, if_pos c2]
    simp [ReaderHC.siteMat, ReaderHC.pairMat, ReaderHC.restrictTo, h0, hxy, Ne.symm hxy]
  · intro h _ hne
    by_cases c1 : ∀ z : ({x, y} : Finset (Site d)), z.1 ∉ ({x} : Finset (Site d)) → f z = h z
    · by_cases c2 : ∀ z : ({x, y} : Finset (Site d)), z.1 ∉ ({y} : Finset (Site d)) → h z = g z
      · exfalso
        apply hne
        funext z
        simp only [h0]
        split_ifs with hz
        · exact c2 z (by simp [hz, hxy])
        · exact (c1 z (by simpa using hz)).symm
      · simp only [ReaderHC.liftTo]
        rw [if_neg c2, mul_zero]
    · simp only [ReaderHC.liftTo]
      rw [if_neg c1, zero_mul]
  · simp

theorem mA_localOp_pair (x y : Site d) (hxy : x ≠ y) (P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ReaderHA.localOp {x, y} (ReaderHC.pairMat x y P Q) =
      ReaderHA.localOp {x} (ReaderHA.siteMat x P) * ReaderHA.localOp {y} (ReaderHA.siteMat y Q) := by
  rw [← mA_pair x y hxy P Q, mA_localOp_mul, mA_localOp_liftTo _ _ (by simp),
    mA_localOp_liftTo _ _ (by simp)]
  rfl

/-! ### `localOp` as a linear map; the Hamiltonian -/

/-- `localOp F` as a `ℂ`-linear map. -/
def mA_localOpL (F : Finset (Site d)) :
    Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ →ₗ[ℂ] ReaderHA.BH d n where
  toFun := ReaderHA.localOp F
  map_add' := mA_localOp_add F
  map_smul' := mA_localOp_smul F

theorem mA_localOpL_apply (F : Finset (Site d))
    (A : Matrix (F → ReaderHA.Lbl n) (F → ReaderHA.Lbl n) ℂ) :
    mA_localOpL F A = ReaderHA.localOp F A := rfl

theorem mA_Splus_eq : ReaderHC.Splus n = ReaderHA.Splus n := by
  ext r c
  simp only [ReaderHC.Splus, ReaderHA.Splus, Matrix.of_apply]
  by_cases h : (r : ℕ) = (c : ℕ) + 1
  · rw [if_pos h, if_pos h.symm]
    rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem mA_Sx_eq : ReaderHC.Sx n = ReaderHA.Sx n := by
  rw [ReaderHC.Sx, ReaderHA.Sx, one_div, ReaderHC.Sminus, ReaderHA.Sminus, mA_Splus_eq]

theorem mA_Sy_eq : ReaderHC.Sy n = ReaderHA.Sy n := by
  rw [ReaderHC.Sy, ReaderHA.Sy, one_div, ReaderHC.Sminus, ReaderHA.Sminus, mA_Splus_eq]

theorem mA_Sz_eq : ReaderHC.Sz n = ReaderHA.Sz n := rfl

set_option synthInstance.maxHeartbeats 200000 in
theorem mA_Phi_edgeTerm (x y : Site d) (hxy : x ≠ y) :
    Phi d n (ReaderHA.localOp {x, y} (ReaderHC.edgeTerm (n := n) x y)) = edgeTerm n x y := by
  rw [ReaderHC.edgeTerm, mA_localOp_add, mA_localOp_add, mA_localOp_pair x y hxy,
    mA_localOp_pair x y hxy, mA_localOp_pair x y hxy, map_add, map_add, map_mul, map_mul, map_mul,
    Phi_siteMat, Phi_siteMat, Phi_siteMat, Phi_siteMat, Phi_siteMat, Phi_siteMat, edgeTerm,
    Fin.sum_univ_three, mA_Sx_eq, mA_Sy_eq, mA_Sz_eq]
  rfl

theorem mA_mem_edgeSet {Λ : Finset (Site d)} {p : Site d × Site d} (hp : p ∈ ReaderHC.edgeSet Λ) :
    p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ p.1 ≠ p.2 := by
  simp only [ReaderHC.edgeSet, Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨h1, h2⟩, hlt, -⟩ := hp
  exact ⟨h1, h2, fun h => lt_irrefl _ (h ▸ hlt)⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem mA_Phi_hamC (Λ : Finset (Site d)) :
    Phi d n (ReaderHA.localOp Λ (ReaderHC.hamiltonian n Λ)) =
      -∑ e ∈ volumeEdges Λ, edgeTerm n e.1 e.2 := by
  rw [ReaderHC.hamiltonian, ← mA_localOpL_apply, map_neg, map_sum, map_neg, map_sum,
    sum_volumeEdges_eq_C (fun x y => edgeTerm n x y) edgeTerm_symm Λ]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, hne⟩ := mA_mem_edgeSet hp
  rw [mA_localOpL_apply, mA_localOp_liftTo _ _
    (Finset.insert_subset_iff.2 ⟨h1, Finset.singleton_subset_iff.2 h2⟩), mA_Phi_edgeTerm _ _ hne]

theorem mA_coe_hamiltonian (Λ : Finset (Site d)) :
    ((hamiltonian d n Λ : QuasiLocal d n) : SpinOperator d n) =
      -∑ e ∈ volumeEdges Λ, edgeTerm n e.1 e.2 := by
  rw [hamiltonian, NegMemClass.coe_neg, coe_sum_quasiLocal]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [edgeTerm_eq]
  rfl

theorem mA_localOp_ham (Λ : Finset (Site d)) :
    ReaderHA.localOp Λ (ReaderHC.hamiltonian n Λ) =
      ((ReaderHA.ham Λ : ReaderHA.QLT d n) : ReaderHA.BH d n) := by
  have h : Phi d n (ReaderHA.localOp Λ (ReaderHC.hamiltonian n Λ)) =
      Phi d n ((ReaderHA.ham Λ : ReaderHA.QLT d n) : ReaderHA.BH d n) := by
    rw [mA_Phi_hamC, ← coe_Psi, Psi_ham, mA_coe_hamiltonian]
  exact (Phi d n).injective h

/-! ### The local embeddings as star-algebra homomorphisms -/

/-- `ι G = localQL G` as a unital star-algebra homomorphism. -/
def mA_iota (G : Finset (Site d)) : ReaderHC.LocalAlg n G →⋆ₐ[ℂ] ReaderHA.QLT d n where
  toFun B := ReaderHA.localQL G B
  map_one' := Subtype.ext (mA_localOp_one G)
  map_mul' A B := Subtype.ext (mA_localOp_mul G A B)
  map_zero' := Subtype.ext (map_zero (mA_localOpL (d := d) (n := n) G))
  map_add' A B := Subtype.ext (mA_localOp_add G A B)
  commutes' c := by
    apply Subtype.ext
    change ReaderHA.localOp G (algebraMap ℂ _ c) = algebraMap ℂ (ReaderHA.BH d n) c
    rw [Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, mA_localOp_smul, mA_localOp_one]
  map_star' B := Subtype.ext (mA_localOp_star G B)

theorem coe_mA_iota (G : Finset (Site d)) (B : ReaderHC.LocalAlg n G) :
    ((mA_iota G B : ReaderHA.QLT d n) : ReaderHA.BH d n) = ReaderHA.localOp G B := rfl

theorem mA_iota_injective (G : Finset (Site d)) : Function.Injective (mA_iota (d := d) (n := n) G) :=
  fun _ _ h => mA_localOp_injective G (congrArg Subtype.val h)

theorem mA_iota_compat (F G : Finset (Site d)) (h : F ⊆ G) (B : ReaderHC.LocalAlg n F) :
    mA_iota G (ReaderHC.liftTo G F B) = mA_iota F B :=
  Subtype.ext (mA_localOp_liftTo F G h B)

theorem mA_iota_ham (Λ : Finset (Site d)) :
    mA_iota Λ (ReaderHC.hamiltonian n Λ) = ReaderHA.ham Λ :=
  Subtype.ext (mA_localOp_ham Λ)

/-! ### Density -/

/-- The union of the local algebras, a star subalgebra of `B(H)`. -/
def mA_locSub (d n : ℕ) : StarSubalgebra ℂ (ReaderHA.BH d n) where
  carrier := ⋃ G : Finset (Site d), Set.range (ReaderHA.localOp (twoS := n) G)
  mul_mem' := by
    intro a b ha hb
    obtain ⟨F, A, rfl⟩ := Set.mem_iUnion.1 ha
    obtain ⟨G, B, rfl⟩ := Set.mem_iUnion.1 hb
    refine Set.mem_iUnion.2 ⟨F ∪ G, ReaderHC.liftTo (F ∪ G) F A * ReaderHC.liftTo (F ∪ G) G B, ?_⟩
    rw [mA_localOp_mul, mA_localOp_liftTo _ _ Finset.subset_union_left,
      mA_localOp_liftTo _ _ Finset.subset_union_right]
  add_mem' := by
    intro a b ha hb
    obtain ⟨F, A, rfl⟩ := Set.mem_iUnion.1 ha
    obtain ⟨G, B, rfl⟩ := Set.mem_iUnion.1 hb
    refine Set.mem_iUnion.2 ⟨F ∪ G, ReaderHC.liftTo (F ∪ G) F A + ReaderHC.liftTo (F ∪ G) G B, ?_⟩
    rw [mA_localOp_add, mA_localOp_liftTo _ _ Finset.subset_union_left,
      mA_localOp_liftTo _ _ Finset.subset_union_right]
  algebraMap_mem' c := Set.mem_iUnion.2 ⟨∅, algebraMap ℂ _ c,
    congrArg Subtype.val ((mA_iota (d := d) (n := n) ∅).commutes c)⟩
  star_mem' := by
    intro a ha
    obtain ⟨F, A, rfl⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨F, star A, mA_localOp_star F A⟩

theorem mA_QL_le : ReaderHA.QL d n ≤ (mA_locSub d n).topologicalClosure :=
  StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_le (fun _ ha => ha))

theorem mA_dense (a : ReaderHA.QLT d n) :
    a ∈ closure (⋃ G : Finset (Site d), Set.range (mA_iota (d := d) (n := n) G)) := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have h1 : (a : ReaderHA.BH d n) ∈ closure (mA_locSub d n : Set (ReaderHA.BH d n)) := by
    rw [← StarSubalgebra.topologicalClosure_coe]
    exact mA_QL_le a.2
  refine closure_mono ?_ h1
  intro b hb
  obtain ⟨G, B, rfl⟩ := Set.mem_iUnion.1 hb
  exact ⟨mA_iota G B, Set.mem_iUnion.2 ⟨G, B, rfl⟩, rfl⟩

/-! ### Translations -/

/-- Conjugation by reader A's translation unitary, as a star-algebra automorphism of `B(H)`. -/
def mA_conjU (x : Site d) : ReaderHA.BH d n ≃⋆ₐ[ℂ] ReaderHA.BH d n :=
  (Phi d n).trans ((operatorRelabel d n (Equiv.addLeft x)).trans (Phi d n).symm)

theorem mA_conjU_apply (x : Site d) (T : ReaderHA.BH d n) :
    mA_conjU x T = ReaderHA.Uop x * T * ReaderHA.Uinv x := by
  change (Phi d n).symm (operatorRelabel d n (Equiv.addLeft x) (Phi d n T)) = _
  rw [← Phi_transl, StarAlgEquiv.symm_apply_apply]

theorem mA_shift (x : Site d) (G : Finset (Site d)) (B : ReaderHC.LocalAlg n G) :
    ReaderHA.Uop x * ReaderHA.localOp G B * ReaderHA.Uinv x =
      ReaderHA.localOp (ReaderHC.shiftSet x G) (ReaderHC.shiftMat x G B) := by
  ext ψ σ
  change ReaderHA.localOp G B (ReaderHA.Uinv x ψ) (ReaderHA.shiftConf x σ) = _
  rw [mA_localOp_apply, mA_localOp_apply]
  have hmem : ∀ y, y ∈ ReaderHC.shiftSet x G ↔ y + -x ∈ G := by
    intro y
    simp [ReaderHC.shiftSet, Finset.mem_map_equiv]
  let e : ↥G ≃ ↥(ReaderHC.shiftSet x G) :=
    Equiv.subtypeEquiv (Equiv.addRight x) (fun a => by
      simp [ReaderHC.shiftSet, Finset.mem_map_equiv])
  let E := Equiv.arrowCongr e (Equiv.refl (Fin (n + 1)))
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : (ReaderHA.shiftConf x).symm (ReaderHA.replace G (ReaderHA.shiftConf x σ) t) =
      ReaderHA.replace (ReaderHC.shiftSet x G) σ (E t) := by
    apply Subtype.ext
    funext y
    change (ReaderHA.replace G (ReaderHA.shiftConf x σ) t).1 (y + -x) =
      (ReaderHA.replace (ReaderHC.shiftSet x G) σ (E t)).1 y
    by_cases h : y + -x ∈ G
    · have h' := (hmem y).2 h
      simp only [ReaderHA.replace, dif_pos h, dif_pos h']
      rfl
    · have h' : y ∉ ReaderHC.shiftSet x G := fun hh => h ((hmem y).1 hh)
      simp only [ReaderHA.replace, dif_neg h, dif_neg h']
      change σ.1 (y + -x + x) = σ.1 y
      rw [neg_add_cancel_right]
  change B (ReaderHA.restrict G (ReaderHA.shiftConf x σ)) t *
      ψ ((ReaderHA.shiftConf x).symm (ReaderHA.replace G (ReaderHA.shiftConf x σ) t)) = _
  rw [hc]
  simp only [ReaderHC.shiftMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.symm_apply_apply]
  rfl

theorem mA_Uop_Uop_neg (x : Site d) : ReaderHA.Uop (twoS := n) x * ReaderHA.Uop (-x) = 1 := by
  ext ψ σ
  change ψ (ReaderHA.shiftConf (-x) (ReaderHA.shiftConf x σ)) = ψ σ
  have h : ReaderHA.shiftConf (-x) (ReaderHA.shiftConf x σ) = σ := by
    apply Subtype.ext
    funext y
    change σ.1 (y + -x + x) = σ.1 y
    rw [neg_add_cancel_right]
  rw [h]

theorem mA_Uinv_neg_Uinv (x : Site d) : ReaderHA.Uinv (twoS := n) (-x) * ReaderHA.Uinv x = 1 := by
  ext ψ σ
  change ψ ((ReaderHA.shiftConf x).symm ((ReaderHA.shiftConf (-x)).symm σ)) = ψ σ
  have h : (ReaderHA.shiftConf x).symm ((ReaderHA.shiftConf (-x)).symm σ) = σ := by
    apply Subtype.ext
    funext y
    change σ.1 (y + -x + -(-x)) = σ.1 y
    rw [neg_neg, neg_add_cancel_right]
  rw [h]

theorem mA_conjU_symm (x : Site d) (T : ReaderHA.BH d n) :
    (mA_conjU x).symm T = mA_conjU (-x) T := by
  rw [(mA_conjU x).symm_apply_eq, mA_conjU_apply, mA_conjU_apply]
  symm
  simp only [← mul_assoc, mA_Uop_Uop_neg, one_mul]
  rw [mul_assoc, mA_Uinv_neg_Uinv, mul_one]

theorem mA_conjU_mem (x : Site d) {T : ReaderHA.BH d n} (hT : T ∈ ReaderHA.QL d n) :
    mA_conjU x T ∈ ReaderHA.QL d n := by
  let f := (mA_conjU (n := n) x).toStarAlgHom
  have h : StarAlgebra.adjoin ℂ (⋃ F : Finset (Site d), Set.range (ReaderHA.localOp (twoS := n) F)) ≤
      (ReaderHA.QL d n).comap f := by
    apply StarAlgebra.adjoin_le
    intro S hS
    obtain ⟨F, A, rfl⟩ := Set.mem_iUnion.mp hS
    change mA_conjU x (ReaderHA.localOp F A) ∈ ReaderHA.QL d n
    rw [mA_conjU_apply, mA_shift]
    exact ReaderHA.localOp_mem _ _
  have hc : IsClosed ((ReaderHA.QL d n).comap f : Set (ReaderHA.BH d n)) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage
      (StarAlgEquiv.isometry (mA_conjU (n := n) x)).continuous
  exact StarSubalgebra.topologicalClosure_minimal h hc hT

/-- The translation automorphism of reader A's quasi-local algebra. -/
def mA_T (x : Site d) : ReaderHA.QLT d n ≃⋆ₐ[ℂ] ReaderHA.QLT d n :=
  StarAlgEquiv.ofStarAlgHom
    (((mA_conjU x).toStarAlgHom.comp (ReaderHA.QL d n).subtype).codRestrict _
      (fun A => mA_conjU_mem x A.property))
    (((mA_conjU (-x)).toStarAlgHom.comp (ReaderHA.QL d n).subtype).codRestrict _
      (fun A => mA_conjU_mem (-x) A.property))
    (StarAlgHom.ext fun A => Subtype.ext (by
      change mA_conjU (-x) (mA_conjU x (A : ReaderHA.BH d n)) = A
      rw [← mA_conjU_symm, StarAlgEquiv.symm_apply_apply]))
    (StarAlgHom.ext fun A => Subtype.ext (by
      change mA_conjU x (mA_conjU (-x) (A : ReaderHA.BH d n)) = A
      rw [← mA_conjU_symm, StarAlgEquiv.apply_symm_apply]))

theorem coe_mA_T' (x : Site d) (A : ReaderHA.QLT d n) :
    ((mA_T x A : ReaderHA.QLT d n) : ReaderHA.BH d n) = mA_conjU x (A : ReaderHA.BH d n) := rfl

theorem coe_mA_T (x : Site d) (A : ReaderHA.QLT d n) :
    ((mA_T x A : ReaderHA.QLT d n) : ReaderHA.BH d n) =
      ReaderHA.Uop x * (A : ReaderHA.BH d n) * ReaderHA.Uinv x := by
  rw [coe_mA_T', mA_conjU_apply]

theorem mA_T_compat (x : Site d) (G : Finset (Site d)) (B : ReaderHC.LocalAlg n G) :
    mA_T x (mA_iota G B) = mA_iota (ReaderHC.shiftSet x G) (ReaderHC.shiftMat x G B) :=
  Subtype.ext ((coe_mA_T x _).trans (mA_shift x G B))

/-! ### The model -/

/-- Reader A's quasi-local algebra is closed in `B(H)`, hence a C*-algebra. -/
@[instance_reducible]
def mA_cstar (d n : ℕ) : CStarAlgebra (ReaderHA.QLT d n) :=
  haveI : IsClosed ((ReaderHA.QL d n : StarSubalgebra ℂ (ReaderHA.BH d n)) :
      Set (ReaderHA.BH d n)) := StarSubalgebra.isClosed_topologicalClosure _
  StarSubalgebra.cstarAlgebra (ReaderHA.QL d n)

/-- Reader A's quasi-local algebra as a model of reader C's `QLA`. -/
def modelA (n d : ℕ) : ReaderHC.QLA n d where
  A := ReaderHA.QLT d n
  cstar := mA_cstar d n
  ι := mA_iota
  ι_injective := mA_iota_injective
  ι_compat := mA_iota_compat
  ι_dense := mA_dense
  T := mA_T
  T_compat := mA_T_compat

/-- The comparison with the frozen quasi-local algebra. -/
def toQ (n d : ℕ) : (modelA n d).A ≃⋆ₐ[ℂ] QuasiLocal d n := Psi d n

theorem continuous_toQ (n d : ℕ) : Continuous (toQ n d) := Psi_isometry.continuous

theorem continuous_toQ_symm (n d : ℕ) : Continuous (toQ n d).symm :=
  Psi_symm_isometry.continuous

theorem toQ_T (x : OAI.Heisenberg.Site d) (a : (modelA n d).A) :
    toQ n d ((modelA n d).T x a) = translation d n x (toQ n d a) :=
  Psi_transl x a (mA_T x a) (coe_mA_T x a)

theorem toQ_S0z : toQ n d (ReaderHC.S0z (modelA n d)) = spinZ d n 0 :=
  Psi_Sz0

theorem mA_boxDyn_aux (t : ℝ) (Λ : Finset (Site d)) (A : ReaderHA.QLT d n) :
    Psi d n (NormedSpace.exp ((Complex.I * (t : ℂ)) • ReaderHA.ham Λ) * A *
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ReaderHA.ham Λ)) =
      finiteDynamics d n Λ t (Psi d n A) := by
  rw [mul_comm Complex.I]
  exact Psi_tauLoc Λ t A

theorem toQ_boxDyn (t : ℝ) (G : Finset (ReaderHC.Site d)) (B : ReaderHC.LocalAlg n G) (k : ℕ)
    (hG : G ⊆ ReaderHC.box d k) :
    toQ n d ((modelA n d).ι (ReaderHC.box d k)
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • ReaderHC.hamiltonian n (ReaderHC.box d k)) *
        ReaderHC.liftTo (ReaderHC.box d k) G B *
        NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ReaderHC.hamiltonian n (ReaderHC.box d k)))) =
      finiteDynamics d n (box d k) t (toQ n d ((modelA n d).ι G B)) := by
  rw [map_mul ((modelA n d).ι (ReaderHC.box d k)), map_mul ((modelA n d).ι (ReaderHC.box d k)),
    ι_exp (modelA n d), ι_exp (modelA n d), map_smul ((modelA n d).ι (ReaderHC.box d k)),
    map_smul ((modelA n d).ι (ReaderHC.box d k)),
    (modelA n d).ι_compat _ _ hG,
    show (modelA n d).ι (ReaderHC.box d k) (ReaderHC.hamiltonian n (ReaderHC.box d k)) =
      ReaderHA.ham (ReaderHC.box d k) from mA_iota_ham _]
  rw [← box_eq_C]
  exact mA_boxDyn_aux t (ReaderHC.box d k) _

end

#print axioms modelA
#print axioms toQ
#print axioms continuous_toQ
#print axioms continuous_toQ_symm
#print axioms toQ_T
#print axioms toQ_S0z
#print axioms toQ_boxDyn

end ClosureH
