import Mathlib
import Readings.finitistic
import Closure.FinPdBridge

/-!
# Free resolutions of modules of finite projective dimension (O58 reader C, run 2026-12-19T2027Z; general tool)

Reader C of O58 measures projective dimension by free resolutions `⊕_{ι i} A` (`ReaderC.freeResLength`,
`ReaderC.pdFree`). Here: a projective module has a free resolution of length 1 (Eilenberg swindle:
`F = M →₀ A ≅ M × K`, then `0 → (ℕ →₀ M) × (ℕ →₀ K) → (Option ℕ →₀ M) × (ℕ →₀ K) → M → 0` with both terms free,
`free_res_one`), hence `HasProjectiveDimensionLT (of A M) (n + 1)` gives a free resolution of length `n + 1`
(`free_of_pd`), and every free resolution is a projective one (`proj_of_free`). Consequences:
`pdProj ≤ pdFree`, and `pdFree < ⊤ ↔ pdProj < ⊤`.
-/

open CategoryTheory

noncomputable section

namespace TargetO.FinFreeRes

open TargetO.FinPdBridge

variable {A : Type} [Ring A]

/-! ## A projective module is a direct summand of a free one -/

theorem split_of_projective (M : Type) [AddCommGroup M] [Module A M] [Module.Projective A M] :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module A K), Nonempty ((M →₀ A) ≃ₗ[A] M × K) := by
  let π : (M →₀ A) →ₗ[A] M := Finsupp.linearCombination A id
  have hπ : Function.Surjective π := fun m => ⟨Finsupp.single m 1, by simp [π]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hsi : Function.Injective s := by
    intro a b h
    have := congrArg π h
    simpa [← LinearMap.comp_apply, hs] using this
  let p : Submodule A (M →₀ A) := LinearMap.range s
  let f : (M →₀ A) →ₗ[A] p := (s ∘ₗ π).codRestrict p (fun x => LinearMap.mem_range_self s (π x))
  have hf : ∀ x : p, f x = x := by
    rintro ⟨_, ⟨m, rfl⟩⟩
    apply Subtype.ext
    show s (π (s m)) = s m
    rw [← LinearMap.comp_apply π s, hs, LinearMap.id_apply]
  have hc := LinearMap.isCompl_of_proj hf
  let eM : M ≃ₗ[A] p := LinearEquiv.ofInjective s hsi
  exact ⟨LinearMap.ker f, inferInstance, inferInstance,
    ⟨(Submodule.prodEquivOfIsCompl p (LinearMap.ker f) hc).symm ≪≫ₗ
      LinearEquiv.prodCongr eM.symm (LinearEquiv.refl A _)⟩⟩

/-- `ℕ →₀ (M × K) ≃ (ℕ →₀ M) × (ℕ →₀ K)`. -/
def finsuppProdSplit (ι M K : Type) [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K] :
    (ι →₀ M × K) ≃ₗ[A] (ι →₀ M) × (ι →₀ K) where
  toFun f := (f.mapRange Prod.fst rfl, f.mapRange Prod.snd rfl)
  invFun g := g.1.mapRange (fun m => (m, 0)) rfl + g.2.mapRange (fun k => (0, k)) rfl
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp
  left_inv f := by ext <;> simp
  right_inv g := by ext <;> simp

/-! ## The swindle -/

theorem free_res_one (M : Type) [AddCommGroup M] [Module A M] [Module.Projective A M] :
    ReaderC.freeResLength A M 1 := by
  obtain ⟨K, _, _, ⟨τ⟩⟩ := split_of_projective (A := A) M
  let X1 := (ℕ →₀ M) × (ℕ →₀ K)
  let X0 := (Option ℕ →₀ M) × (ℕ →₀ K)
  have hX1 : Module.Free A X1 :=
    Module.Free.of_equiv ((Finsupp.mapRange.linearEquiv τ) ≪≫ₗ finsuppProdSplit ℕ M K)
  have hX0 : Module.Free A X0 :=
    Module.Free.of_equiv (LinearEquiv.prodCongr
      (Finsupp.domLCongr (Denumerable.eqv (Option ℕ)).symm) (LinearEquiv.refl A (ℕ →₀ K)))
  let b1 := Module.Free.chooseBasis A X1
  let b0 := Module.Free.chooseBasis A X0
  let e : X0 →ₗ[A] M := Finsupp.lapply none ∘ₗ LinearMap.fst A _ _
  let d0 : X1 →ₗ[A] X0 := LinearMap.prodMap (Finsupp.lmapDomain M A Option.some) LinearMap.id
  have e_apply : ∀ x : X0, e x = x.1 none := fun x => rfl
  have d0_apply : ∀ x : X1, d0 x = (Finsupp.mapDomain Option.some x.1, x.2) := fun x => rfl
  have hnone : (none : Option ℕ) ∉ Set.range (Option.some : ℕ → Option ℕ) := by simp
  have he : Function.Surjective e := fun m => ⟨(Finsupp.single none m, 0), by
    rw [e_apply]; exact Finsupp.single_eq_same⟩
  have hd0 : Function.Injective d0 := by
    rintro ⟨g, h⟩ ⟨g', h'⟩ hgg
    rw [d0_apply, d0_apply, Prod.mk.injEq] at hgg
    exact Prod.ext (Finsupp.mapDomain_injective (Option.some_injective ℕ) hgg.1) hgg.2
  have hker : LinearMap.ker e = LinearMap.range d0 := by
    ext ⟨g, h⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range, e_apply]
    constructor
    · intro hg
      refine ⟨(g.some, h), ?_⟩
      rw [d0_apply]
      refine Prod.ext ?_ rfl
      ext a
      cases a with
      | none =>
        show Finsupp.mapDomain Option.some g.some none = g none
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnone]
        exact hg.symm
      | some a =>
        show Finsupp.mapDomain Option.some g.some (Option.some a) = g (Option.some a)
        rw [Finsupp.mapDomain_apply_of_injective (Option.some_injective ℕ), Finsupp.some_apply]
    · rintro ⟨⟨g', h'⟩, hy⟩
      rw [← hy, d0_apply]
      exact Finsupp.mapDomain_of_notMem_range _ _ hnone
  let ι : ℕ → Type := fun i => match i with
    | 0 => Module.Free.ChooseBasisIndex A X0
    | 1 => Module.Free.ChooseBasisIndex A X1
    | _ + 2 => Empty
  let d : ∀ i, (ι (i + 1) →₀ A) →ₗ[A] (ι i →₀ A) := fun i => match i with
    | 0 => b0.repr.toLinearMap ∘ₗ d0 ∘ₗ b1.repr.symm.toLinearMap
    | _ + 1 => 0
  refine ⟨ι, d, e ∘ₗ b0.repr.symm.toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨x, hx⟩ := he m
    exact ⟨b0.repr x, by simp [hx]⟩
  · show LinearMap.ker (e ∘ₗ b0.repr.symm.toLinearMap) =
      LinearMap.range (b0.repr.toLinearMap ∘ₗ d0 ∘ₗ b1.repr.symm.toLinearMap)
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · intro hy
      have : b0.repr.symm y ∈ LinearMap.ker e := hy
      rw [hker] at this
      obtain ⟨x, hx⟩ := this
      exact ⟨b1.repr x, by simp [hx]⟩
    · rintro ⟨x, rfl⟩
      simp only [LinearEquiv.symm_apply_apply]
      have : d0 (b1.repr.symm x) ∈ LinearMap.range d0 := LinearMap.mem_range_self _ _
      rw [← hker] at this
      exact this
  · intro i
    cases i with
    | zero =>
      show LinearMap.ker (b0.repr.toLinearMap ∘ₗ d0 ∘ₗ b1.repr.symm.toLinearMap) =
        LinearMap.range (0 : (Empty →₀ A) →ₗ[A] _)
      rw [LinearMap.range_zero, LinearMap.ker_eq_bot]
      exact b0.repr.injective.comp (hd0.comp b1.repr.symm.injective)
    | succ i =>
      cases i with
      | zero => exact Subsingleton.elim (α := Submodule A (Empty →₀ A)) _ _
      | succ i => exact Subsingleton.elim (α := Submodule A (Empty →₀ A)) _ _
  · intro i hi x
    match i, hi with
    | k + 2, _ => exact Subsingleton.elim (α := Empty →₀ A) _ _

/-! ## Splicing free resolutions -/

def sι (J : Type) (ι' : ℕ → Type) : ℕ → Type
  | 0 => J
  | i + 1 => ι' i

def sDf (J : Type) (ι' : ℕ → Type) (d0 : (ι' 0 →₀ A) →ₗ[A] (J →₀ A))
    (d' : ∀ i, (ι' (i + 1) →₀ A) →ₗ[A] (ι' i →₀ A)) : ∀ i, (sι J ι' (i + 1) →₀ A) →ₗ[A] (sι J ι' i →₀ A)
  | 0 => d0
  | i + 1 => d' i

theorem splice_free {M : Type} [AddCommGroup M] [Module A M] (J : Type) (e : (J →₀ A) →ₗ[A] M)
    (hs : Function.Surjective e) (ι' : ℕ → Type) (d' : ∀ i, (ι' (i + 1) →₀ A) →ₗ[A] (ι' i →₀ A))
    (e' : (ι' 0 →₀ A) →ₗ[A] LinearMap.ker e) (hs' : Function.Surjective e')
    (hk' : LinearMap.ker e' = LinearMap.range (d' 0))
    (hex' : ∀ i, LinearMap.ker (d' i) = LinearMap.range (d' (i + 1))) (n : ℕ)
    (hz' : ∀ i, n < i → ∀ x : ι' i →₀ A, x = 0) : ReaderC.freeResLength A M (n + 1) := by
  refine ⟨sι J ι', sDf J ι' ((LinearMap.ker e).subtype ∘ₗ e') d', e, hs, ?_, ?_, ?_⟩
  · show LinearMap.ker e = LinearMap.range ((LinearMap.ker e).subtype ∘ₗ e')
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hs', Submodule.map_top, Submodule.range_subtype]
  · intro i
    cases i with
    | zero =>
      show LinearMap.ker ((LinearMap.ker e).subtype ∘ₗ e') = LinearMap.range (d' 0)
      rw [LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _), hk']
    | succ i => exact hex' i
  · intro i hi x
    cases i with
    | zero => omega
    | succ i => exact hz' i (by omega) x

theorem free_of_pd (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module A M],
    HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1) → ReaderC.freeResLength A M (n + 1) := by
  induction n with
  | zero =>
    intro M _ _ h
    haveI : Module.Projective A M :=
      (IsProjective.iff_projective M).2 ((projective_iff_hasProjectiveDimensionLT_one).2 h)
    exact free_res_one M
  | succ n ih =>
    intro M _ _ h
    let e : (M →₀ A) →ₗ[A] M := Finsupp.linearCombination A id
    have hs : Function.Surjective e := fun m => ⟨Finsupp.single m 1, by simp [e]⟩
    have hS := LinearMap.shortExact_shortComplexKer hs
    haveI : HasProjectiveDimensionLT (ModuleCat.of A (M →₀ A)) 1 := proj_cat inferInstance
    have h2 : HasProjectiveDimensionLT (ModuleCat.of A (M →₀ A)) (n + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    have hK : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.ker e)) (n + 1) :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h
    obtain ⟨ι', d', e', hs', hk', hex', hz'⟩ := ih _ hK
    exact splice_free M e hs ι' d' e' hs' hk' hex' (n + 1) hz'

theorem proj_of_free {M : Type} [AddCommGroup M] [Module A M] {n : ℕ} (h : ReaderC.freeResLength A M n) :
    ReaderCPrime.projResLength A M n := by
  obtain ⟨ι, d, e, hs, hk, hex, hz⟩ := h
  exact ⟨fun i => ι i →₀ A, fun i => inferInstance, fun i => inferInstance, fun i => inferInstance,
    d, e, hs, hk, hex, hz⟩

theorem pdProj_le_pdFree (M : Type) [AddCommGroup M] [Module A M] :
    ReaderCPrime.pdProj A M ≤ ReaderC.pdFree A M :=
  le_iInf₂ fun n h => iInf₂_le n (proj_of_free h)

theorem pdFree_lt_top_iff (M : Type) [AddCommGroup M] [Module A M] :
    ReaderC.pdFree A M < ⊤ ↔ ∃ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of A M) k := by
  constructor
  · intro h
    exact (pdProj_lt_top_iff M).1 (lt_of_le_of_lt (pdProj_le_pdFree M) h)
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt (iInf₂_le (k + 1) (free_of_pd k M hk)) (ENat.coe_lt_top _)

end TargetO.FinFreeRes

#print axioms TargetO.FinFreeRes.pdFree_lt_top_iff
#print axioms TargetO.FinFreeRes.pdProj_le_pdFree
