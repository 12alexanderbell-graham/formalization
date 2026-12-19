import Mathlib
import Closure.FinCPrime

/-!
# Projective resolutions of modules in `Type` versus Mathlib's Ext-based projective dimension
(O58, run 2026-12-19T2027Z; general tool)

For a ring `A` and a left `A`-module `M : Type`, `ReaderCPrime.projResLength A M n` (an exact sequence
`0 → P_n → ⋯ → P_0 → M → 0` of projective modules, `P_i = 0` for `i > n`) holds iff
`HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1)` (`res_iff`). Forward: dimension shifting along
`0 → ker e → P_0 → M → 0` (`ShortExact.hasProjectiveDimensionLT_X₃`). Backward: the free cover `(M →₀ A) → M`,
`ShortExact.hasProjectiveDimensionLT_X₁` for its kernel, and a splice. Consequences for reader C' of O58:
`pdProj_le_iff` (`pdProj A M ≤ n ↔ HasProjectiveDimensionLE (of A M) n`) and `pdProj_lt_top_iff`.
-/

open CategoryTheory

noncomputable section

namespace TargetO.FinPdBridge

open ReaderCPrime

variable {A : Type} [Ring A]

theorem proj_of_res0 {M : Type} [AddCommGroup M] [Module A M] (h : projResLength A M 0) :
    Module.Projective A M := by
  obtain ⟨P, _, _, hP, d, e, hs, hk, -, hz⟩ := h
  have hinj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, hk, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [hz 1 (by norm_num) x, map_zero, LinearMap.zero_apply]
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective e ⟨hinj, hs⟩)

theorem proj_cat {M : Type} [AddCommGroup M] [Module A M] (h : Module.Projective A M) :
    HasProjectiveDimensionLT (ModuleCat.of A M) 1 :=
  (projective_iff_hasProjectiveDimensionLT_one).1 ((IsProjective.iff_projective M).1 h)

theorem fwd (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module A M], projResLength A M n →
    HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1) := by
  induction n with
  | zero =>
    intro M _ _ h
    exact proj_cat (proj_of_res0 h)
  | succ n ih =>
    intro M _ _ h
    obtain ⟨P, iG, iM, hP, d, e, hs, hk, hex, hz⟩ := h
    have hmem : ∀ x, d 0 x ∈ LinearMap.ker e := fun x => by rw [hk]; exact LinearMap.mem_range_self _ x
    have hK : projResLength A (LinearMap.ker e) n := by
      refine ⟨fun i => P (i + 1), fun i => iG (i + 1), fun i => iM (i + 1), fun i => hP (i + 1),
        fun i => d (i + 1), (d 0).codRestrict (LinearMap.ker e) hmem, ?_, ?_, ?_, ?_⟩
      · rintro ⟨y, hy⟩
        rw [hk] at hy
        obtain ⟨x, rfl⟩ := hy
        exact ⟨x, rfl⟩
      · rw [LinearMap.ker_codRestrict]
        exact hex 0
      · intro i
        exact hex (i + 1)
      · intro i hi x
        exact hz (i + 1) (by omega) x
    have h1 := ih (LinearMap.ker e) hK
    have hS := LinearMap.shortExact_shortComplexKer hs
    haveI : HasProjectiveDimensionLT (ModuleCat.of A (P 0)) 1 := proj_cat (hP 0)
    have h2 : HasProjectiveDimensionLT (ModuleCat.of A (P 0)) (n + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (n + 1 + 1) (by omega)
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2

/-! ## The splice -/

/-- `F` at `0`, `Q' i` at `i + 1`. -/
def sQ (F : ModuleCat.{0} A) (Q' : ℕ → ModuleCat.{0} A) : ℕ → ModuleCat.{0} A
  | 0 => F
  | i + 1 => Q' i

def sD (F : ModuleCat.{0} A) (Q' : ℕ → ModuleCat.{0} A) (d0 : Q' 0 →ₗ[A] F)
    (d' : ∀ i, Q' (i + 1) →ₗ[A] Q' i) : ∀ i, sQ F Q' (i + 1) →ₗ[A] sQ F Q' i
  | 0 => d0
  | i + 1 => d' i

theorem splice {M : Type} [AddCommGroup M] [Module A M] (F : ModuleCat.{0} A)
    (hF : Module.Projective A F) (e : F →ₗ[A] M) (hs : Function.Surjective e)
    (Q' : ℕ → ModuleCat.{0} A) (hQ' : ∀ i, Module.Projective A (Q' i))
    (d' : ∀ i, Q' (i + 1) →ₗ[A] Q' i) (e' : Q' 0 →ₗ[A] LinearMap.ker e) (hs' : Function.Surjective e')
    (hk' : LinearMap.ker e' = LinearMap.range (d' 0))
    (hex' : ∀ i, LinearMap.ker (d' i) = LinearMap.range (d' (i + 1))) (n : ℕ)
    (hz' : ∀ i, n < i → ∀ x : Q' i, x = 0) : projResLength A M (n + 1) := by
  refine ⟨fun i => sQ F Q' i, fun i => inferInstance, fun i => inferInstance, fun i => ?_,
    sD F Q' ((LinearMap.ker e).subtype ∘ₗ e') d', e, hs, ?_, ?_, ?_⟩
  · cases i with
    | zero => exact hF
    | succ i => exact hQ' i
  · show LinearMap.ker e = LinearMap.range ((LinearMap.ker e).subtype ∘ₗ e')
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hs', Submodule.map_top, Submodule.range_subtype]
  · intro i
    cases i with
    | zero =>
      show LinearMap.ker ((LinearMap.ker e).subtype ∘ₗ e') = LinearMap.range (d' 0)
      rw [LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _), hk']
    | succ i =>
      exact hex' i
  · intro i hi x
    cases i with
    | zero => omega
    | succ i => exact hz' i (by omega) x

theorem res0 (M : Type) [AddCommGroup M] [Module A M] (h : Module.Projective A M) :
    projResLength A M 0 := by
  refine ⟨fun i => sQ (ModuleCat.of A M) (fun _ => ModuleCat.of A PUnit) i, fun i => inferInstance,
    fun i => inferInstance, fun i => ?_, fun i => 0, LinearMap.id, fun m => ⟨m, rfl⟩, ?_, ?_, ?_⟩
  · cases i with
    | zero => exact h
    | succ i => exact (inferInstance : Module.Projective A PUnit)
  · show LinearMap.ker (LinearMap.id : M →ₗ[A] M) = LinearMap.range (0 : PUnit →ₗ[A] M)
    rw [LinearMap.ker_id, LinearMap.range_zero]
  · intro i
    exact Subsingleton.elim (α := Submodule A PUnit) _ _
  · intro i hi x
    cases i with
    | zero => omega
    | succ i => exact Subsingleton.elim (α := PUnit) _ _

theorem bwd (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module A M],
    HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1) → projResLength A M n := by
  induction n with
  | zero =>
    intro M _ _ h
    exact res0 M ((IsProjective.iff_projective M).2 ((projective_iff_hasProjectiveDimensionLT_one).2 h))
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
    obtain ⟨P', iG, iM, hP', d', e', hs', hk', hex', hz'⟩ := ih _ hK
    exact splice (ModuleCat.of A (M →₀ A)) (inferInstance : Module.Projective A (M →₀ A)) e hs
      (fun i => ModuleCat.of A (P' i)) hP' d' e' hs' hk' hex' n hz'

theorem res_iff (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) :
    projResLength A M n ↔ HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1) :=
  ⟨fwd n M, bwd n M⟩

/-! ## `pdProj` -/

theorem pdProj_le_of_res {M : Type} [AddCommGroup M] [Module A M] {n : ℕ}
    (h : projResLength A M n) : pdProj A M ≤ n :=
  iInf₂_le n h

theorem res_of_pdProj_le {M : Type} [AddCommGroup M] [Module A M] {n : ℕ}
    (h : pdProj A M ≤ n) : ∃ m ≤ n, projResLength A M m := by
  by_contra hc
  push Not at hc
  have hge : (((n + 1 : ℕ)) : ℕ∞) ≤ pdProj A M := by
    refine le_iInf₂ fun m hm => ?_
    have : n < m := by
      by_contra hnm
      exact hc m (by omega) hm
    exact_mod_cast this
  have := hge.trans h
  have : n + 1 ≤ n := by exact_mod_cast this
  omega

theorem pdProj_le_iff (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) :
    pdProj A M ≤ n ↔ HasProjectiveDimensionLE (ModuleCat.of A M) n := by
  constructor
  · intro h
    obtain ⟨m, hm, hr⟩ := res_of_pdProj_le h
    haveI := fwd m M hr
    exact hasProjectiveDimensionLT_of_ge _ (m + 1) (n + 1) (by omega)
  · intro h
    exact pdProj_le_of_res (bwd n M h)

theorem pdProj_lt_top_iff (M : Type) [AddCommGroup M] [Module A M] :
    pdProj A M < ⊤ ↔ ∃ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of A M) k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h.ne
    exact ⟨k, (pdProj_le_iff M k).1 hk.symm.le⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt ((pdProj_le_iff M k).2 hk) (ENat.coe_lt_top k)

end TargetO.FinPdBridge

#print axioms TargetO.FinPdBridge.res_iff
#print axioms TargetO.FinPdBridge.pdProj_le_iff
