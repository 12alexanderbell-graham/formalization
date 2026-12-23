
section LocalFactor
variable {K : Type u} [Field K] {A : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]
  {L : Type u} [Field L] [Algebra K L] {G : Type u} [Group G] {act : G →* (L ≃ₐ[K] L)}

/-- `H¹(A_{K̄}, ℚ_ℓ) = Hom(V_ℓ A, ℚ_ℓ)`, with the contragredient action. -/
abbrev TateData.H1 (T : TateData A ℓ L G act) : Type u := Module.Dual ℚ_[ℓ] T.V

/-- invariants of the contragredient action under the elements satisfying `P`. -/
noncomputable def TateData.inv (T : TateData A ℓ L G act) (P : G → Prop) :
    Submodule ℚ_[ℓ] T.H1 :=
  ⨅ g ∈ {g | P g}, LinearMap.ker ((T.ρ g).toLinearMap.dualMap - LinearMap.id)

/-- the contragredient action of `g` on `H¹`: `λ ↦ λ ∘ ρ(g)⁻¹`. -/
noncomputable def TateData.contra (T : TateData A ℓ L G act) (g : G) : T.H1 →ₗ[ℚ_[ℓ]] T.H1 :=
  ((T.ρ g)⁻¹).toLinearMap.dualMap

/-- `det(1 − Fr · X | H¹(A_{K̄}, ℚ_ℓ)^{I})`, as `reverse` of the characteristic polynomial.
(The `else 1` branch is not reached: `I` is normal in `D`.) -/
noncomputable def TateData.localPoly (T : TateData A ℓ L G act) (isInertia : G → Prop) (F : G) :
    Polynomial ℚ_[ℓ] :=
  open Classical in
  if h : ∀ w ∈ T.inv isInertia, T.contra F w ∈ T.inv isInertia then
    (LinearMap.restrict (T.contra F) h).charpoly.reverse
  else 1

end LocalFactor

section Local
variable (D : CurveData.{u}) (x : D.Place)

/-- `K_v^{sep}`. -/
abbrev Lx : Type u := SeparableClosure (D.Kv x)

/-- `G_{K_v} = Gal(K_v^{sep}/K_v)`. -/
abbrev Gx : Type u := Lx D x ≃ₐ[D.Kv x] Lx D x

noncomputable instance : Algebra D.K (Lx D x) :=
  ((algebraMap (D.Kv x) (Lx D x)).comp (algebraMap D.K (D.Kv x))).toAlgebra

instance : IsScalarTower D.K (D.Kv x) (Lx D x) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- `G_{K_v}` acting on `K_v^{sep}` as `K`-automorphisms. -/
noncomputable def Gx.toAut : Gx D x →* (Lx D x ≃ₐ[D.K] Lx D x) where
  toFun g := g.restrictScalars D.K
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The valuation ring of `K_v` acting on `K_v^{sep}`. -/
noncomputable def intHom : ((D.hv x).adicCompletionIntegers D.K).toSubring →+* Lx D x :=
  (algebraMap (D.Kv x) (Lx D x)).comp
    ((D.hv x).adicCompletionIntegers D.K).toSubring.subtype

/-- `y` lies in the valuation ring `B` of `K_v^{sep}` (integral over `𝒪_v`). -/
def InB (y : Lx D x) : Prop := (intHom D x).IsIntegralElem y

/-- `y` lies in the maximal ideal of `B`: `y ∈ B` and `y` is not a unit of `B`. -/
def InMax (y : Lx D x) : Prop := InB D x y ∧ (y = 0 ∨ ¬ InB D x y⁻¹)

/-- `g ∈ I_v`: `g` acts trivially on the residue field of `B`. -/
def IsInertia (g : Gx D x) : Prop := ∀ y, InB D x y → InMax D x (g y - y)

/-- `g` induces `y ↦ y^{1/q_v}` on the residue field of `B` (geometric Frobenius). -/
def IsGeomFrob (g : Gx D x) : Prop := ∀ y, InB D x y → InMax D x ((g y) ^ (D.qv x) - y)

end Local
