import Closure.HarmonicLiouville
import Closure.LiouLiouville

/-!
# O136 reader A closed (run 2026-12-03T0828Z)

`HarmonicdimClosure.LiouvillePoly` (the named analytic fact of `Liouville.lean`) is the general
theorem `HarmonicMV.liouville_poly` (`runs/2026-12-03T0828Z/liouville/`) for reader A's definitions;
hence `EuclideanRankBoundA`, and reader A's thm:main with no named hypothesis.
-/

namespace HarmonicdimClosure

theorem liouvillePoly : LiouvillePoly := by
  intro n k u hu hlap hg
  obtain ⟨q, hq, h⟩ := HarmonicMV.liouville_poly k n u ⟨hu, hlap⟩ hg
  exact ⟨q, hq, h⟩

theorem euclideanRankBoundA : EuclideanRankBoundA := euclideanRankBoundA_of_liouville liouvillePoly

theorem closure_A_reading_thm_main_uncond : type_of% @ReaderA.reading_thm_main :=
  closure_A_reading_thm_main euclideanRankBoundA

end HarmonicdimClosure

#print axioms HarmonicdimClosure.liouvillePoly
#print axioms HarmonicdimClosure.euclideanRankBoundA
#print axioms HarmonicdimClosure.closure_A_reading_thm_main_uncond
