import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Definition
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Field
open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
#check @Scheme.GeomPt
#print Scheme.GeomPt
#check @Scheme.GeomPt.loc
#check @Scheme.GeomPt.locPoint
#check @AGp.pt
#print AGp.pt
#check @Scheme.pt
#print Scheme.pt
#check @Edge.pt
#check @Scheme.GeomPt.Idx
#check @Scheme.GeomPt.locTower
#check @AGp.etPull
#print AGp
example (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] : True := by
  let x := Edge.pt k Ω
  have := x.locPoint
  trivial
