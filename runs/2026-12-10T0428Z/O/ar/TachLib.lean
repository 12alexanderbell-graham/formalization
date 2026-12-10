import Readings.ar
import ComparatorChallenges.Tachikawa
import OAI.Algebra.AuslanderReiten.BaseChange.ScalarExtensionDescent
import OAI.Algebra.AuslanderReiten.BaseChange.ScalarExtensionExt
import OAI.Algebra.AuslanderReiten.Complete.FrobeniusGorenstein

/-!
# Closure of family ar (target O): the Tachikawa persistence readings, from the library

Frozen statement used: `OAI.Tachikawa.main_theorem` (hypothesis `hT`). Library lemmas used (OpenAI's
Auslander–Reiten library at the pin, all generic in the field `k`, the extension `E`, the algebra and
the module; none of the imported modules imports `OAI.Algebra.AuslanderReiten.Statement`, and the
challenge `ComparatorChallenges.AuslanderReiten` is not needed):

* `OAI.ArExplicit.nonprojective_scalarExtension`: a finite nonprojective module stays nonprojective
  after scalar extension (projectivity descends along a field extension);
* `OAI.ArExplicit.FrobeniusTrace.finite_gorensteinProjective`: over a Frobenius algebra every
  finite-dimensional module is Gorenstein-projective;
* `OAI.ArExplicit.PositiveExtVanish.scalarExtension`: positive Ext vanishing out of a
  Gorenstein-projective module survives scalar extension.

Links proved here.

* A Frobenius trace from the frozen `SymmetricOver`: `trace := e 1`; `e a b = e 1 (b a)` and the
  injectivity of `e` give the separation property.
* Any module structure on `K ⊗ M` over `K ⊗ A` with the pure-tensor formula is the library's
  `scalarExtensionModule` (by induction on tensors); readers A and B's `baseChangeModule` (`actHom`)
  satisfy the formula, reader C's is existential and receives the library's.
* Symmetry after base change (readers A and B): `ψ := (φ ⊗ K)` followed by Mathlib's
  `IsBaseChange.toDualBaseChange` (base change of the dual of a finite free module) is a
  `K`-linear isomorphism `K ⊗ A ≃ Dual_K (K ⊗ A)`; on pure tensors `ψ x y = ψ 1 (y x)` and
  `ψ 1 (u v) = ψ 1 (v u)`, which give the bimodule identity.

Copied (not imported, since `Closure.AR` imports `ComparatorChallenges.AuslanderReiten`):
`bimodule_of_frozen`, `tach_data`, `actHom_tmul`, under the namespace `TargetO.AR.TachLib`.
-/

open CategoryTheory TensorProduct

namespace TargetO.AR

namespace TachLib

/-! ## Copied helpers -/

section Copied

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

lemma bimodule_of_frozen (e : A ≃ₗ[k] Module.Dual k A)
    (h1 : ∀ a b c : A, e (a * b) c = e b (c * a)) (h2 : ∀ a b c : A, e (a * b) c = e a (b * c)) :
    ∀ a x b y : A, e (a * x * b) y = e x (b * y * a) := by
  intro a x b y
  rw [mul_assoc, h1, h2, mul_assoc]

end Copied

local notation "KK" => FractionRing (MvPolynomial (Fin 3) (ZMod 2))

lemma tach_data (hT : type_of% @OAI.Tachikawa.main_theorem) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra KK A) (M : Type) (_ : AddCommGroup M) (_ : Module A M)
      (_ : Module KK M) (_ : IsScalarTower KK A M),
      FiniteDimensional KK A ∧ FiniteDimensional KK M ∧
      (∃ φ : A ≃ₗ[KK] Module.Dual KK A, ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) ∧
      ¬ Module.Projective A M ∧
      ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M) n) := by
  obtain ⟨A, rA, aA, hfin, ⟨e, h1, h2⟩, M, gM, mA, mk, htow, hfinM, hnp, hext⟩ := hT
  exact ⟨A, rA, aA, M, gM, mA, mk, htow, hfin, hfinM, ⟨e, bimodule_of_frozen e h1 h2⟩, hnp, hext⟩

section BaseChange

variable {k K A Z : Type} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z]

lemma actHom_tmul (c d : K) (a : A) (z : Z) :
    ReaderB.actHom k K A Z (c ⊗ₜ a) (d ⊗ₜ z) = (c * d) ⊗ₜ (a • z) := by
  unfold ReaderB.actHom
  erw [Algebra.TensorProduct.lift_tmul]
  rw [Module.End.mul_apply]
  change (algebraMap K (Module.End K (K ⊗[k] Z)) c)
    (((Algebra.lsmul k k Z a).baseChange K) (d ⊗ₜ z)) = _
  rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

lemma smul_eq_rep (m : Module (K ⊗[k] A) (K ⊗[k] Z))
    (h : ∀ (a b : K) (r : A) (z : Z),
      (a ⊗ₜ[k] r : K ⊗[k] A) • (b ⊗ₜ[k] z : K ⊗[k] Z) = (a * b) ⊗ₜ[k] (r • z))
    (r : K ⊗[k] A) (x : K ⊗[k] Z) :
    r • x = OAI.ArExplicit.scalarExtensionRepresentation k K A Z r x := by
  induction r using TensorProduct.inductionOn with
  | tmul c a =>
    induction x using TensorProduct.inductionOn with
    | tmul d z =>
      rw [h]
      exact (@OAI.ArExplicit.scalarExtension_smul_tmul k _ K _ _ A _ _ Z _ _ _ _ c d a z).symm
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
  | add r s hr hs => rw [add_smul, map_add, LinearMap.add_apply, hr, hs]

/-- Any module structure with the pure-tensor formula is the library's `scalarExtensionModule`. -/
lemma action_eq_lib (m : Module (K ⊗[k] A) (K ⊗[k] Z))
    (h : ∀ (a b : K) (r : A) (z : Z),
      (a ⊗ₜ[k] r : K ⊗[k] A) • (b ⊗ₜ[k] z : K ⊗[k] Z) = (a * b) ⊗ₜ[k] (r • z)) :
    m = OAI.ArExplicit.scalarExtensionModule k K A Z :=
  Module.ext' _ _ fun r x => smul_eq_rep m h r x

end BaseChange

/-! ## A Frobenius trace from a symmetric structure -/

section Frobenius

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def frobeniusTrace (φ : A ≃ₗ[k] Module.Dual k A)
    (hφ : ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) : OAI.ArExplicit.FrobeniusTrace k A where
  trace := φ 1
  separates a h := by
    have h' : φ a = 0 := by
      ext b
      have := hφ a 1 1 b
      simp only [mul_one, one_mul] at this
      rw [this, LinearMap.zero_apply]
      exact h b
    simpa using h'

end Frobenius

/-! ## The core: nonprojectivity and Ext vanishing after scalar extension (library) -/

section Core

variable {k A M : Type} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
  [IsScalarTower k A M] [FiniteDimensional k A] [FiniteDimensional k M]

theorem core (τ : OAI.ArExplicit.FrobeniusTrace k A) (hnp : ¬ Module.Projective A M)
    (hext : ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M) n))
    (K : Type) [Field K] [Algebra k K] :
    letI := OAI.ArExplicit.scalarExtensionModule k K A M
    ¬ Module.Projective (K ⊗[k] A) (K ⊗[k] M) ∧
      ∀ n : ℕ, 0 < n → Subsingleton
        (Abelian.Ext (ModuleCat.of (K ⊗[k] A) (K ⊗[k] M)) (ModuleCat.of (K ⊗[k] A) (K ⊗[k] M)) n) := by
  let := OAI.ArExplicit.scalarExtensionModule k K A M
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  refine ⟨OAI.ArExplicit.nonprojective_scalarExtension k K A hnp, ?_⟩
  exact OAI.ArExplicit.PositiveExtVanish.scalarExtension k K A M M
    (OAI.ArExplicit.FrobeniusTrace.finite_gorensteinProjective τ M) hext

/-- The core, for any module structure with the pure-tensor formula. -/
theorem core_any (τ : OAI.ArExplicit.FrobeniusTrace k A) (hnp : ¬ Module.Projective A M)
    (hext : ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M) n))
    (K : Type) [Field K] [Algebra k K] (m : Module (K ⊗[k] A) (K ⊗[k] M))
    (h : ∀ (a b : K) (r : A) (z : M),
      (a ⊗ₜ[k] r : K ⊗[k] A) • (b ⊗ₜ[k] z : K ⊗[k] M) = (a * b) ⊗ₜ[k] (r • z)) :
    letI := m
    ¬ Module.Projective (K ⊗[k] A) (K ⊗[k] M) ∧
      ∀ n : ℕ, 0 < n → Subsingleton
        (Abelian.Ext (ModuleCat.of (K ⊗[k] A) (K ⊗[k] M)) (ModuleCat.of (K ⊗[k] A) (K ⊗[k] M)) n) := by
  obtain rfl := action_eq_lib m h
  exact core τ hnp hext K

end Core

/-! ## Symmetry after base change -/

section Symm

variable {k A : Type} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  (K : Type) [Field K] [Algebra k K]

/-- `ψ : K ⊗ A ≃ Dual_K (K ⊗ A)`, the base change of `φ` followed by Mathlib's base change of
duals. -/
noncomputable def symmBC (φ : A ≃ₗ[k] Module.Dual k A) : K ⊗[k] A ≃ₗ[K] Module.Dual K (K ⊗[k] A) :=
  (LinearEquiv.baseChange k K A (Module.Dual k A) φ).trans
    (TensorProduct.isBaseChange k A K).toDualBaseChange

lemma symmBC_tmul (φ : A ≃ₗ[k] Module.Dual k A) (c d : K) (a v : A) :
    symmBC K φ (c ⊗ₜ a) (d ⊗ₜ v) = d * (c * algebraMap k K (φ a v)) := by
  have hd : (d ⊗ₜ[k] v : K ⊗[k] A) = d • TensorProduct.mk k K A 1 v := by
    simp [TensorProduct.smul_tmul']
  rw [hd, map_smul, smul_eq_mul]
  congr 1
  exact IsBaseChange.toDualBaseChange_tmul _ c (φ a) v

variable {K}

lemma symmBC_eq (φ : A ≃ₗ[k] Module.Dual k A)
    (hφ : ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) (x y : K ⊗[k] A) :
    symmBC K φ x y = symmBC K φ 1 (y * x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | tmul d v =>
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul, symmBC_tmul,
        symmBC_tmul]
      have := hφ a 1 1 v
      simp only [mul_one, one_mul] at this
      rw [this]
      ring
    | add y y' hy hy' => rw [map_add, add_mul, map_add, hy, hy']
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, mul_add, map_add, hx, hx']

lemma symmBC_one_comm (φ : A ≃ₗ[k] Module.Dual k A)
    (hφ : ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) (u v : K ⊗[k] A) :
    symmBC K φ 1 (u * v) = symmBC K φ 1 (v * u) := by
  have hc : ∀ a b : A, φ 1 (a * b) = φ 1 (b * a) := by
    intro a b
    have h1 := hφ a 1 b 1
    have h2 := hφ (a * b) 1 1 1
    simp only [mul_one, one_mul] at h1 h2
    rw [← h1, h2]
  induction u using TensorProduct.inductionOn with
  | tmul c a =>
    induction v using TensorProduct.inductionOn with
    | tmul d b =>
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, symmBC_tmul, symmBC_tmul, hc, mul_comm c d]
    | add v v' hv hv' => rw [mul_add, add_mul, map_add, map_add, hv, hv']
  | add u u' hu hu' => rw [add_mul, mul_add, map_add, map_add, hu, hu']

theorem symmetric_baseChange (φ : A ≃ₗ[k] Module.Dual k A)
    (hφ : ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) :
    ∃ ψ : K ⊗[k] A ≃ₗ[K] Module.Dual K (K ⊗[k] A),
      ∀ a x b y : K ⊗[k] A, ψ (a * x * b) y = ψ x (b * y * a) := by
  refine ⟨symmBC K φ, fun a x b y => ?_⟩
  rw [symmBC_eq φ hφ, symmBC_eq φ hφ x,
    show y * (a * x * b) = (y * a * x) * b by simp only [mul_assoc],
    symmBC_one_comm φ hφ]
  simp only [mul_assoc]

end Symm

end TachLib

open TachLib

local notation "KK" => FractionRing (MvPolynomial (Fin 3) (ZMod 2))

theorem closure_C_T_persistence_lib (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderC.reading_tach_persistence := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  refine ⟨A, rA, aA, hA, M, gM, mA, mk, tw, hM, ⟨φ, hφ⟩, fun K _ _ => ?_⟩
  obtain ⟨hnpK, hextK⟩ := core (frobeniusTrace φ hφ) hnp hext K
  exact ⟨OAI.ArExplicit.scalarExtensionModule KK K A M,
    OAI.ArExplicit.scalarExtension_smul_tmul KK K A M, hnpK, fun i hi => hextK i (by omega)⟩

theorem closure_A_T_abstract_persistence_lib (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderA.readingT_abstract_persistence := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  refine ⟨A, rA, aA, M, gM, mk, mA, tw, ⟨hA, ⟨φ, hφ⟩, hM, hnp,
    fun i hi x => @Subsingleton.elim _ (hext i hi) x 0⟩, fun K _ _ => ?_⟩
  obtain ⟨hnpK, hextK⟩ := core_any (frobeniusTrace φ hφ) hnp hext K
    (ReaderA.baseChangeModule (k := KK) (Λ := A) (Z := M) K) (fun a b r z => actHom_tmul a b r z)
  exact ⟨inferInstance, symmetric_baseChange φ hφ, inferInstance, hnpK,
    fun i hi x => @Subsingleton.elim _ (hextK i hi) x 0⟩

theorem closure_B_T_persistence_lib (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderB.readingTach_persistence := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  refine ⟨A, rA, aA, M, gM, mA, mk, tw, ⟨hA, ⟨φ, hφ⟩, hM, hnp,
    fun i hi x => @Subsingleton.elim _ (hext i (by omega)) x 0⟩, fun K _ _ => ?_⟩
  obtain ⟨hnpK, hextK⟩ := core_any (frobeniusTrace φ hφ) hnp hext K
    (ReaderB.baseChangeModule KK K A M) (fun a b r z => actHom_tmul a b r z)
  exact ⟨inferInstance, symmetric_baseChange φ hφ, inferInstance, hnpK,
    fun i hi x => @Subsingleton.elim _ (hextK i (by omega)) x 0⟩

end TargetO.AR

#print axioms TargetO.AR.closure_A_T_abstract_persistence_lib
#print axioms TargetO.AR.closure_B_T_persistence_lib
#print axioms TargetO.AR.closure_C_T_persistence_lib
