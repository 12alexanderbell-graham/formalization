import Readings.TateA
import Readings.TateB

/-!
# Blind reader A's hypotheses give blind reader B's (run 2026-12-26T1027Z)

Piece (a0) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface): to close reader A's claims
from reader B's proved ones (`UnivTateBClaims`), reader A's surface and prime hypotheses must give reader B's.

* `isProjectiveOver_of`: reader A's `IsSmoothProjectiveSurface f` gives reader B's `IsProjectiveOver f` (the same
  `Proj` of the same graded `MvPolynomial` ring, the same structure morphism);
* `smooth_of`: and reader B's `SmoothOfRelativeDimension 2 f` (a field of reader A's structure);
* `cast_ne_zero_of`: reader A's `ℓ ≠ ringChar k` gives reader B's `(ℓ : k) ≠ 0` for a prime `ℓ`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace TateAHyp

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}

theorem isProjectiveOver_of (hX : ReaderTateA.IsSmoothProjectiveSurface f) : ReaderTateB.IsProjectiveOver f := by
  obtain ⟨N, i, hi, he⟩ := hX.projective
  exact ⟨N, i, hi, he⟩

theorem smooth_of (hX : ReaderTateA.IsSmoothProjectiveSurface f) : SmoothOfRelativeDimension 2 f :=
  hX.smooth

theorem cast_ne_zero_of (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (h : ℓ ≠ ringChar k) : (ℓ : k) ≠ 0 := by
  intro h0
  rw [CharP.cast_eq_zero_iff k (ringChar k) ℓ] at h0
  rcases (Nat.dvd_prime hℓ.out).1 h0 with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact h h1.symm

end TateAHyp
