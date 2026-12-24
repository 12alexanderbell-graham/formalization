import Closure.FFBSDGalExt
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
#check @AGp.etGerm
#print AGp.etGerm
#check @AGp.et
#print AGp.Sec
#check @AGp.Sec.atPt
#print AGp.Sec.atPt
#check @AGp.et_good_iff
example (K : Type) [Field K] [IsLocallyNoetherian (Sp K)] (G : AGp (Sp K)) (x : (Sp K).GeomPt) : True := trivial
#synth IsLocallyNoetherian (Sp ℚ)
