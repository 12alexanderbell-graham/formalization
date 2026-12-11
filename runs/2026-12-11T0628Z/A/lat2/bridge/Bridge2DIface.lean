import Closure.Bridge2Defs
import Readings.Lat2D

/-! # A5 paper 2, reader D (Corollary 18.2): definitional bridges (statements)

Run 2026-12-11T0628Z. Reader D read Corollary 18.2 blind after reader B's reading of it was settled vacuous for
γ' > 1 (`gapB_defect`). These say that the frozen lattice, λ₁, GapSVP answers and filtration agree with reader D's. -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2D

theorem latD {n : ℕ} (B : RatMatrix n n) :
    ReaderLat2D.latticeOf B = (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) := by
  sorry

theorem lamD {n : ℕ} (B : RatMatrix n n) :
    ReaderLat2D.lam1 (ReaderLat2D.latticeOf B) = successiveMinimum (latticeOf B) 1 := by
  sorry

theorem gapD {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (d : ℚ) (hd : 0 < d) (ans : Bool) :
    (GapSVP n γ).IsSolution (B, d) ans ↔ ReaderLat2D.GapSVPCorrect γ B d ans := by
  sorry

theorem filtD {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (V : RatMatrix n n) :
    (MinimaFiltration n γ).IsSolution B V.col ↔
      ReaderLat2D.ApproxFiltration (ReaderLat2D.latticeOf B) (ReaderLat2D.colVec V) γ := by
  sorry

end Bridge2D
