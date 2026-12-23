import Closure.TateBKummer

/-!
# O176 TateDivisorsSurface, reader B: `H²(Y, ℤ_ℓ(1))` and the cycle class at one scheme (run 2026-12-23T1427Z)

Piece (b), towers: reader B's `Tl Y ℓ` (compatible families in `∏ₙ H²(Y, μ_{ℓⁿ})`, transitions induced by
`trans`, i.e. `x ↦ x^ℓ`) is OpenAI's `T.HZ Y` (`Adic.limit`: an inverse limit along `T.lower`), `ℤ_ℓ`-linearly.
Then, at one scheme, reader B's family of Kummer boundaries of `x ∈ H¹(Y, 𝔾_m)` is OpenAI's `T.c1` of the
corresponding class of `P.Pic Y` (through `T.picIso`), by `TateBKummer.boundary` and `Kummer.c1_proj`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBTower

noncomputable section

open TateBKummer

variable {Y : Scheme.{0}} {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime]

/-- `trans` carried to Mathlib's site, then `muIso`, is `muIso` then OpenAI's `lower`. -/
lemma trans_muIso (T : Kummer P ℓ) (n : ℕ) :
    (SheafHTransport.congrU Y).functor.map (ReaderTateB.trans Y ℓ n) ≫ (muIso T n).hom =
      (muIso T (n + 1)).hom ≫ T.lower Y n := by
  rw [← cancel_mono (T.incl Y n), Category.assoc, Category.assoc, muIso_incl, T.transition,
    Preadditive.comp_nsmul, muIso_incl]
  rw [← Category.assoc]
  exact (congrArg (· ≫ (gmIso (T.g Y)).hom) (TateBMu.trans_fB0 Y ℓ n)).trans (Preadditive.nsmul_comp _ _ _)

/-- `hIso` is natural for morphisms of coefficients. -/
lemma hIso_map {A B A' B' : EtSh Y} (i : A ≅ B) (i' : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ i'.hom = i.hom ≫ g) (m : ℕ) (x : H A m) :
    hIso i' m (Sheaf.H.map f m x) = Sheaf.H.map g m (hIso i m x) := by
  simp only [hIso, ExtTransport.postIso, AddEquiv.coe_mk, Equiv.coe_fn_mk, Sheaf.H.map_apply]
  rw [Ext.comp_assoc _ _ _ (add_zero m) (add_zero 0) (by simp), Ext.mk₀_comp_mk₀, h,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero m) (add_zero 0) (by simp)]

/-- `muH` commutes with the transition maps (reader B's `trans`, OpenAI's `lower`). -/
lemma muH_trans (T : Kummer P ℓ) (n m : ℕ) (y : ReaderTateB.Hn Y (ReaderTateB.mu Y (ℓ ^ (n + 1))) m) :
    muH T n m (Sheaf.H.map (ReaderTateB.trans Y ℓ n) m y) = Sheaf.H.map (T.lower Y n) m (muH T (n + 1) m y) := by
  simp only [muH, AddEquiv.trans_apply]
  rw [SheafHTransport.hEquivU_map]
  exact hIso_map _ _ _ _ (trans_muIso T n) m _

/-- The level-`n` component, as a `ℤ_ℓ`-linear map out of reader B's tower. -/
def levelMap (T : Kummer P ℓ) (n : ℕ) : ReaderTateB.Tl Y ℓ →+ H (T.F Y n) 2 :=
  (muH T n 2).toAddMonoidHom.comp ((AddMonoidHom.mk' (fun a : ∀ k, ReaderTateB.H2 Y ℓ k => a n)
    (fun _ _ => rfl)).comp (ReaderTateB.Tl Y ℓ).subtype.toAddMonoidHom)

lemma levelMap_compat (T : Kummer P ℓ) (a : ReaderTateB.Tl Y ℓ) (n : ℕ) :
    Sheaf.H.map (T.lower Y n) 2 (levelMap T (n + 1) a) = levelMap T n a := by
  simp only [levelMap, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [← muH_trans]
  exact congrArg _ (a.2 n)

/-- Reader B's tower into OpenAI's `T.HZ Y`, by `Adic.limit`. -/
def toHZ (T : Kummer P ℓ) (a : ReaderTateB.Tl Y ℓ) : T.HZ Y :=
  (T.limit (fun n => levelMap T n a) (levelMap_compat T a)).exists.choose

lemma proj_toHZ (T : Kummer P ℓ) (a : ReaderTateB.Tl Y ℓ) (n : ℕ) :
    T.proj n (toHZ T a) = levelMap T n a :=
  (T.limit (fun n => levelMap T n a) (levelMap_compat T a)).exists.choose_spec n

lemma HZ_ext (T : Kummer P ℓ) {x y : T.HZ Y} (h : ∀ n, T.proj n x = T.proj n y) : x = y := by
  obtain ⟨z, _, hz⟩ := T.limit (fun n => T.proj n y) (fun n => T.compat y n)
  exact (hz x h).trans (hz y (fun _ => rfl)).symm

/-- OpenAI's `T.HZ Y` into reader B's tower. -/
def ofHZ (T : Kummer P ℓ) (x : T.HZ Y) : ReaderTateB.Tl Y ℓ :=
  ⟨fun n => (muH T n 2).symm (T.proj n x), fun n => by
    apply (muH T n 2).injective
    rw [muH_trans, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact T.compat x n⟩

/-- **Piece (b), towers: reader B's `H²(Y, ℤ_ℓ(1))` is OpenAI's `T.HZ Y`, `ℤ_ℓ`-linearly.** -/
def tlEquiv (T : Kummer P ℓ) : ReaderTateB.Tl Y ℓ ≃ₗ[ℤ_[ℓ]] T.HZ Y where
  toFun := toHZ T
  invFun := ofHZ T
  left_inv a := by
    apply Subtype.ext
    funext n
    change (muH T n 2).symm (T.proj n (toHZ T a)) = a.1 n
    rw [proj_toHZ]
    exact (muH T n 2).symm_apply_apply _
  right_inv x := by
    apply HZ_ext T
    intro n
    rw [proj_toHZ]
    exact (muH T n 2).apply_symm_apply _
  map_add' a b := by
    apply HZ_ext T
    intro n
    rw [map_add, proj_toHZ, proj_toHZ, proj_toHZ, map_add]
  map_smul' z a := by
    apply HZ_ext T
    intro n
    rw [RingHom.id_apply, T.smul, proj_toHZ, proj_toHZ]
    simp only [levelMap, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    change muH T n 2 (z • a.1 n) = _
    rw [ReaderTateB.smul_eq_val, map_nsmul]
    rfl

@[simp] lemma proj_tlEquiv (T : Kummer P ℓ) (a : ReaderTateB.Tl Y ℓ) (n : ℕ) :
    T.proj n (tlEquiv T a) = muH T n 2 (a.1 n) := proj_toHZ T a n

/-- Reader B's Pic of `Y` (`H¹(Y_et, 𝔾_m)` on its site) is OpenAI's `P.Pic Y`, through `gmH` and `T.picIso`. -/
def picEquiv (T : Kummer P ℓ) : ReaderTateB.Pic Y ≃+ P.Pic Y :=
  (gmH (T.g Y) 1).trans (T.picIso Y).symm

/-- **The cycle class at one scheme**: for `x ∈ H¹(Y, 𝔾_m)` (reader B), the family of reader B's Kummer
boundaries `n ↦ x.comp hB.extClass`, a point of reader B's tower, goes to OpenAI's `T.c1 h` of the corresponding
class of `P.Pic Y`. -/
theorem c1_eq (T : Kummer P ℓ) (h : IsUnit (ℓ : Γ(Y, ⊤)))
    (hB : ∀ n, (ReaderTateB.kummer Y (ℓ ^ n)).ShortExact)
    (x : ReaderTateB.Pic Y)
    (hmem : (fun n => x.comp (hB n).extClass (rfl : 1 + 1 = 2)) ∈ ReaderTateB.Tl Y ℓ) :
    tlEquiv T ⟨_, hmem⟩ = T.c1 h (picEquiv T x) := by
  apply HZ_ext T
  intro n
  rw [proj_tlEquiv, T.c1_proj]
  simp only [picEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact boundary T n 1 (hB n) _ x

end

end TateBTower
