import Readings.FFBSDA
import Readings.FFBSDB
import Closure.FFBSDShaT4
import Closure.FFBSDLocalA
import Closure.FFBSDShaB
import Closure.FFCurveSepT

/-!
# Reader A's Ш claim for FunctionFieldBSD, at universe 0 (row O176, piece (t5))

Run 2026-12-24T2027Z, piece (t5) of `runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`. For a global function field `K`
over a finite field `Fq` with constant field `Fq` (reader A's hypotheses), take a separating transcendental `t`
(`FFCurveFin.exists_sepT`), the model curve `D := curveData (modelBase t ht hconst)` of runs 1427Z-1627Z with
`modelKB : D.K ≃+* K`, reader A's places `placeOfX` and completions `complK` (`complK_toKv`), and one local embedding
of reader A at each place (`FFBSDShaGen.nonempty_localEmb`). Reader A's Ш injects into reader B's Ш of `avB modelKB A`
(`FFBSDShaT4.finite_sha_of`), which is finite by run 0427Z's closure from OpenAI's frozen `TheoremA`
(`FFBSDShaB.reading_ffbsd_sha_B`). So reader A's Ш is finite: **`reading_ffbsd_sha_A`**, the statement of
`ReaderFFBSDA.reading_ffbsd_sha` at universe 0.
-/

namespace FFBSDShaA

open FFBSDLocalA FFBSDCurveA FFCurveFin

/-- **Reader A's Ш claim for FunctionFieldBSD, at universe 0, from OpenAI's frozen `TheoremA`.** Same statement as
`ReaderFFBSDA.reading_ffbsd_sha.{0}`. -/
theorem reading_ffbsd_sha_A (Fq K : Type) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) :
    Finite (ReaderFFBSDA.Sha A) := by
  obtain ⟨t, ht, hfd, hsep⟩ := exists_sepT Fq K
  haveI := hfd
  haveI := hsep
  have E : ∀ x : (curveData (modelBase t ht hconst)).Place, ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x) :=
    fun x => (FFBSDShaGen.nonempty_localEmb _).some
  exact FFBSDShaT4.finite_sha_of (curveData (modelBase t ht hconst)) (modelKB t ht hconst) (placeOfX t ht hconst)
    (complK t ht hconst) (complK_toKv t ht hconst) A E (FFBSDShaB.reading_ffbsd_sha_B _ _ _)

end FFBSDShaA
