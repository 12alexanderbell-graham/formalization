
section Tamagawa
variable {D : CurveData.{u}} {A : AbelianVariety D.K} (N : NeronModel D A)

/-- the special fibre of the Néron model at the closed point `x`. -/
noncomputable abbrev NeronModel.fibre (x : D.Place) : Scheme := N.X.hom.fiber x.1

/-- geometric special fibre `𝒜_x ×_{k(x)} \bar{k(x)}`. -/
noncomputable abbrev NeronModel.geomFibre (x : D.Place) : Scheme :=
  pullback (N.X.hom.fiberToSpecResidueField x.1)
    (Spec.map (CommRingCat.ofHom (algebraMap (D.C.residueField x.1)
      (AlgebraicClosure (D.C.residueField x.1)))))

/-- `c_x = #Φ_x(k(x))`: the number of connected components of `𝒜_x` that are geometrically
connected, i.e. the `k(x)`-rational points of the finite étale scheme `π₀(𝒜_x)`. -/
noncomputable def NeronModel.tamagawa (x : D.Place) : ℕ :=
  Nat.card {S : Set (N.fibre x) | (∃ y, S = connectedComponent y) ∧
    _root_.IsConnected ((fun z => (pullback.fst (N.X.hom.fiberToSpecResidueField x.1)
      (Spec.map (CommRingCat.ofHom (algebraMap (D.C.residueField x.1)
        (AlgebraicClosure (D.C.residueField x.1)))))) z) ⁻¹' S)}

/-- `τ(A) = ∏_v c_v`. -/
noncomputable def NeronModel.tau : ℕ := ∏ᶠ x : D.Place, N.tamagawa x

end Tamagawa
