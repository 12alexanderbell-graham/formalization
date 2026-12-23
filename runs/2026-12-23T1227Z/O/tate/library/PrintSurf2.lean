import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Statement
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
set_option pp.funBinderTypes true
set_option pp.proofs false
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.NumberTheory.Transcendence AlgebraicGeometry
#print AlgebraicGeometry.IsProjective
#print AlgebraicGeometry.SFT
#print AlgebraicGeometry.Sp
#print AlgebraicGeometry.SFT.Cart
#check @Scheme.Hom.SmoothAt.rdim_eq
#check @Scheme.Hom.SmoothAt.rdim_le
#print Scheme.Hom.SmoothAt
