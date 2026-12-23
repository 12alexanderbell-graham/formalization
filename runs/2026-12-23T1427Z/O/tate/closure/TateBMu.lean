import Readings.TateB
import Closure.ExtTransport

/-!
# O176 TateDivisorsSurface, reader B: its Kummer sequence carried to Mathlib's small étale site (run 2026-12-23T1427Z)

Mathlib only (no outside import). Reader B's `kernel.ι` and its transitions, carried by `SheafHTransport.congrU`,
stated with explicit types so that the closure modules that import OpenAI's library never elaborate `kernel.ι`
themselves (in that environment instance search for `Mono (kernel.ι _)` failed at the pin).
-/

open CategoryTheory Limits AlgebraicGeometry

namespace TateBMu

variable (Y : Scheme.{0})

/-- Reader B's `μ_N → 𝔾_m`, carried to Mathlib's small étale site. -/
noncomputable abbrev fB0 (N : ℕ) :
    (SheafHTransport.congrU Y).functor.obj (ReaderTateB.mu Y N) ⟶
      (SheafHTransport.congrU Y).functor.obj (ReaderTateB.Gm Y) :=
  (SheafHTransport.congrU Y).functor.map (kernel.ι (N • 𝟙 (ReaderTateB.Gm Y)))

instance monoFB0 (N : ℕ) :
    Mono ((SheafHTransport.congrU Y).functor.map (kernel.ι (N • 𝟙 (ReaderTateB.Gm Y)))) := by
  have : Mono (kernel.ι (N • 𝟙 (ReaderTateB.Gm Y))) := inferInstance
  exact (SheafHTransport.congrU Y).functor.map_mono _

lemma fB0_comp (N : ℕ) :
    fB0 Y N ≫ (SheafHTransport.congrU Y).functor.map (N • 𝟙 (ReaderTateB.Gm Y)) = 0 :=
  ((SheafHTransport.congrU Y).functor.map_comp _ _).symm.trans
    ((congrArg (SheafHTransport.congrU Y).functor.map (kernel.condition (N • 𝟙 (ReaderTateB.Gm Y)))).trans
      ((SheafHTransport.congrU Y).functor.map_zero _ _))

lemma trans_fB0 (ℓ n : ℕ) :
    (SheafHTransport.congrU Y).functor.map (ReaderTateB.trans Y ℓ n) ≫ fB0 Y (ℓ ^ n) =
      ℓ • fB0 Y (ℓ ^ (n + 1)) := by
  have : (SheafHTransport.congrU Y).functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ((SheafHTransport.congrU Y).functor.map_comp _ _).symm.trans
    ((congrArg (SheafHTransport.congrU Y).functor.map (ReaderTateB.trans_ι Y ℓ n)).trans
      (Functor.map_nsmul _))

/-- Reader B's Kummer complex, carried, is exact (`μ_N` is the kernel of `N`). -/
lemma kB0_exact (N : ℕ) : ((ReaderTateB.kummer Y N).map (SheafHTransport.congrU Y).functor).Exact := by
  have h : (ReaderTateB.kummer Y N).Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  exact h.map (SheafHTransport.congrU Y).functor

end TateBMu
