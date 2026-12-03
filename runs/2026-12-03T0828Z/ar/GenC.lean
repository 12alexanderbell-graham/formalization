import Closure.AR
import Closure.ARProductGen

/-!
# Reader C's generator formulation

Closes `ReaderC.reading_ar_generator_formulation` from the frozen `OAI.ArExplicit.Statement.main`.
The quotient-of-a-product clause comes from `ProductGen.exists_surj_from_pi` (every module over
a finite-dimensional algebra is a quotient of a product of copies of `Λ`), composed with the
pointwise projection `(ι → Z × Λ) → (ι → Λ)`.
-/

namespace TargetO.AR

theorem closure_C_generator (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_generator_formulation := by
  obtain ⟨_, s, hc, -⟩ := hF
  have := hc.1
  have := hc.2.1
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, hc.1, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, hc.2.1, nonproj_prod hc.2.2.1, ?_,
    fun i hi => ext_gen hc i (by omega)⟩
  intro M _ _
  obtain ⟨ι, f, hf⟩ := ProductGen.exists_surj_from_pi ReaderC.Kfield s.algebraCarrier M
  refine ⟨ι, f ∘ₗ LinearMap.pi (fun i => LinearMap.snd _ _ _ ∘ₗ LinearMap.proj i), ?_⟩
  intro m
  obtain ⟨x, rfl⟩ := hf m
  exact ⟨fun i => (0, x i), rfl⟩

end TargetO.AR

#print axioms TargetO.AR.closure_C_generator
