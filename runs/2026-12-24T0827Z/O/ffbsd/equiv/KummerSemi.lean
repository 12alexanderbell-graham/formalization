import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Kummer

/-!
# O176 FunctionFieldBSD: a Kummer map `Dual V_ℓ → H¹` natural for EVERY scheme map compatible with `[n]` and translations

Run 2026-12-24T0827Z. OpenAI's `FFPoly.Kummer.rational` (`FrobeniusPolynomials/Kummer.lean`) is natural only for
morphisms of group schemes over the same base (`rational_pull`); its building blocks (`char`, `raw`, `equiv`) are
private to that module, so its value cannot be unfolded from outside. The Galois action of OpenAI's local factors is a
pullback along a SEMILINEAR automorphism (`LocalPoly.semi`), which is no morphism over the base.

This module rebuilds the same construction from OpenAI's PUBLIC pieces (`Deck.cl`, `division`, `division_cl_pull`'s
proof pattern, `Deck.cl_pull`, `Deck.cl_inj`, the `ATower` API) and proves the general naturality `rational_semi`:
for any scheme map `τ : G.X ⟶ H.X` and additive `f : G(k) → H(k)` with `[n] ≫ τ = τ ≫ [n]` and
`tr x ≫ τ = τ ≫ tr (f x)` for all `n`, `x`,
`rational a (Dual (V f) χ) = pullQ τ (rational b χ)`. Nothing here is specific to OpenAI's semilinear maps: it is the
general tool (any `τ`, any `f`).
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Deep Et Module
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
open Function (Injective)

noncomputable section

namespace FFBSDKummerSemi

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {k : Type} [Field k] [IsAlgClosed k] (hl : (ℓ : k) ≠ 0)
variable {G H : AGp (Sp k)} (a : G.Good) (b : H.Good)

local notation "t" => Tate.tower G.ratPt ℓ
local notation "D" => Dual ℤ_[ℓ] (Tate.T G.ratPt ℓ)

include hl a in
theorem surj (n) : Function.Surjective ((t).proj n) :=
  Tate.proj_surjective _ _ (surj_smul a _ hl) _

/-- Reduction of a dual vector mod `ℓ^n` (as in OpenAI's private `red`). -/
def red (χ : D) (n) :
    {g : Tate.T G.ratPt ℓ →+ ZMod (ℓ^n) // ((t).proj n).toAddMonoidHom.ker ≤ g.ker} :=
  ⟨((ATower.base ℓ).proj n ∘ₗ ATower.baseLift ℓ ∘ₗ χ).toAddMonoidHom, by
    intro x hx
    obtain ⟨y,rfl⟩ := Tate.strict _ _ n x hx
    rw [AddMonoidHom.mem_ker,map_nsmul]
    exact (ATower.base ℓ).kill n _⟩

/-- The character of `ℓ^n`-torsion attached to a dual vector. -/
def char (χ : D) (n) : t n →+ ZMod (ℓ^n) :=
  AddMonoidHom.liftOfSurjective _ (surj hl a n) (red χ n)

theorem char_eval (χ : D) (n) (x : Tate.T G.ratPt ℓ) :
    char hl a χ n (x n) = ATower.baseLift ℓ (χ x) n :=
  congrArg (fun u => u.val x)
    ((AddMonoidHom.liftOfSurjective _ (surj hl a n)).symm_apply_apply (red χ n))

include hl in
omit [IsAlgClosed k] [Fact ℓ.Prime] in
theorem ok (n : ℕ) : ((ℓ^n : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl

/-- The level-`n` classes, compatible in `n`. -/
def raw (χ : D) : cohomZ G.alg.X ℓ 1 where
  val n := (division a (ok hl n)).cl (char hl a χ n)
  compat := by
    intro n m e
    have h : ((ATower.base ℓ).map e).comp (char hl a χ m) =
        (char hl a χ n).comp ((t).map e) := by
      apply AddMonoidHom.ext
      rintro x
      obtain ⟨x,rfl⟩ := surj hl a m x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        ATower.proj_apply, char_eval, ATower.Lim.compat, ATower.Lim.compat, char_eval]
    change (post _ ((ATower.base ℓ).map e)).H 1 _ = _
    rw [← Deck.cl_post, h, division_cl_pull a _ a (ok hl n) _
      (((ℓ ^ (m-n)) : ℕ) : G.End) (𝟙 _) ?_ ?_, AGp.id_alg, SFT.id_hom, pull_id, Cx.Hom.id_H]
    · rfl
    · rw [Category.comp_id,← AGp.end_mul,← Nat.cast_mul,← pow_add,Nat.add_sub_of_le e]
    · intro x
      rw [AGp.natCast_pt]
      rfl

/-- The integral Kummer map `Hom(T_ℓ, ℤ_ℓ) → H¹(G, ℤ_ℓ)`. -/
def integral : D →ₗ[ℤ_[ℓ]] cohomZ G.alg.X ℓ 1 :=
  adicLinear ℓ (.mk' (raw hl a) (fun χ ψ => by
    ext n
    dsimp only [raw, ATower.Lim.add_apply]
    rw [← map_add]
    congr 1
    apply AddMonoidHom.ext
    rintro x
    obtain ⟨x,rfl⟩ := surj hl a n x
    rw [AddMonoidHom.add_apply, ATower.proj_apply, char_eval,char_eval,char_eval,
      LinearMap.add_apply,map_add,ATower.Lim.add_apply]))

theorem integral_inj : Injective (integral hl a) := by
  have := a.geo
  have := a.smooth
  have := GeometricallyConnected.connectedSpace G.alg.π G.alg.π.isOpenMap
  intro χ ψ h
  apply LinearMap.ext
  intro x
  apply (ATower.baseLift_bijective _).1
  ext n
  have hχ : char hl a χ n = char hl a ψ n :=
    (division a (ok hl n)).cl_inj (congrArg ((tower _ _ _).proj n) h)
  rw [← char_eval hl a,← char_eval hl a,hχ]

/-- **General naturality of the integral Kummer map**: for ANY scheme map `τ : G.X ⟶ H.X` (no compatibility with
the base) and any additive `f` on rational points such that `τ` commutes with every multiplication `[n]` and carries
translation by `x` to translation by `f x`. -/
theorem integral_semi (τ : G.alg.X ⟶ H.alg.X) (f : G.ratPt →+ H.ratPt)
    (hp : ∀ n : ℕ, (n : G.End).alg.hom ≫ τ = τ ≫ (n : H.End).alg.hom)
    (hf : ∀ x, (G.ratTranslation x).hom ≫ τ = τ ≫ (H.ratTranslation (f x)).hom) (χ) :
    integral hl a ((Tate.towerMap ℓ f).lim.dualMap χ) = pullZ ℓ 1 τ (integral hl b χ) := by
  ext n
  let u := Tate.towerMap ℓ f
  change (division a (ok hl n)).cl (char hl a (u.lim.dualMap χ) n) =
    (pull _ τ).H 1 ((division b (ok hl n)).cl (char hl b χ n))
  rw [← Deck.cl_pull (division b (ok hl n)) (division a (ok hl n)) (u.f n) τ τ (hp _)
    (fun g => ?_)]
  · congr 1
    apply AddMonoidHom.ext
    rintro x
    obtain ⟨x,rfl⟩ := surj hl a n x
    rw [ATower.proj_apply,char_eval]
    exact (char_eval hl b χ n (u.lim x)).symm
  · exact hf g.val

open scoped TensorProduct

omit [IsAlgClosed k] in
theorem bc : IsBaseChange ℚ_[ℓ] (t).toRat := TensorProduct.isBaseChange ..

/-- `ℚ_ℓ ⊗ Hom(T_ℓ, ℤ_ℓ) ≃ Hom(V_ℓ, ℚ_ℓ)`. -/
def equiv :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] D ≃ₗ[ℚ_[ℓ]] Dual ℚ_[ℓ] (Tate.V G.ratPt ℓ) :=
  have := Tate.finiteT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  have := Tate.freeT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  (bc (G := G) (ℓ := ℓ)).toDualBaseChange

theorem equiv_tmul (q) (χ) (x) :
    equiv hl a (q ⊗ₜ χ) ((t).toRat x) = q * algebraMap ℤ_[ℓ] ℚ_[ℓ] (χ x) := by
  have := Tate.finiteT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  have := Tate.freeT _ _ (finite_torsion a (Sp.pt (.id k)) hl)
  exact (bc (G := G) (ℓ := ℓ)).toDualBaseChange_tmul ..

/-- The rational Kummer map `Hom(V_ℓ, ℚ_ℓ) → H¹(G, ℚ_ℓ)` (same construction as OpenAI's `Kummer.rational`). -/
def rational :
    Dual ℚ_[ℓ] (Tate.V G.ratPt ℓ) →ₗ[ℚ_[ℓ]] cohomQ G.alg.X ℓ 1 :=
  (integral hl a).baseChange ℚ_[ℓ] ∘ₗ (equiv hl a).symm.toLinearMap

theorem rational_inj : Injective (rational hl a) := by
  have := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _
    (integral_inj hl a)).comp (equiv hl a).symm.injective

theorem rational_tmul (q) (χ) :
    rational hl a (equiv hl a (q ⊗ₜ χ)) = q ⊗ₜ integral hl a χ := by
  simp [rational]

/-- **General naturality of the rational Kummer map** along any scheme map compatible with `[n]` and translations. -/
theorem rational_semi (τ : G.alg.X ⟶ H.alg.X) (f : G.ratPt →+ H.ratPt)
    (hp : ∀ n : ℕ, (n : G.End).alg.hom ≫ τ = τ ≫ (n : H.End).alg.hom)
    (hf : ∀ x, (G.ratTranslation x).hom ≫ τ = τ ≫ (H.ratTranslation (f x)).hom)
    (χ : Dual ℚ_[ℓ] (Tate.V H.ratPt ℓ)) :
    rational hl a ((Tate.map ℓ f).dualMap χ) = pullQ ℓ 1 τ (rational hl b χ) := by
  obtain ⟨χ,rfl⟩ := (equiv hl b).surjective χ
  induction χ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul q χ =>
    have e : (Tate.map ℓ f).dualMap (equiv hl b (q ⊗ₜ χ)) =
        equiv hl a (q ⊗ₜ (Tate.towerMap ℓ f).lim.dualMap χ) := by
      apply LinearMap.ext
      intro x
      obtain ⟨r,x,rfl⟩ := ATower.exists_smul_toRat _ x
      rw [map_smul,map_smul,LinearMap.dualMap_apply,Tate.map_toRat,equiv_tmul,equiv_tmul]
      rfl
    rw [e,rational_tmul,rational_tmul,integral_semi hl a b τ f hp hf]
    exact (ATower.Hom.rat_tmul ..).symm

end FFBSDKummerSemi
