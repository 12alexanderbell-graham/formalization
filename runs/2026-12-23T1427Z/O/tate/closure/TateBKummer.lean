import OAI.ArithmeticGeometry.FunctionField.TateForDivisors
import Readings.TateB
import Closure.ExtTransport
import Closure.TateBMu

/-!
# O176 TateDivisorsSurface, reader B: 𝔾_m, μ_{ℓⁿ} and the Kummer boundary against OpenAI's comparator (run 2026-12-23T1427Z)

Pieces (a) and (b) of the closure plan of run 2026-12-23T1227Z (`runs/2026-12-23T1227Z/O/tate/library/LIBRARY.md`,
last section), at one scheme `Y`, universe 0.

Reader B (`runs/2026-12-23T0627Z/O/tate/B/reading.lean`) works on `ULiftHom.{u+1} Y.Etale` with sheaves in
`AddCommGrpCat.{u+1}`: `Gm Y` is the sheafification of `U ↦ Γ(U, 𝒪)ˣ`, `mu Y N = kernel (N • 𝟙 (Gm Y))`, and its Kummer
boundary is composition with the `Ext¹` class of `0 → μ_N → 𝔾_m → 𝔾_m → 0` (`ReaderTateB.delta`).
OpenAI's frozen comparator `OAI.ArithmeticGeometry.FunctionField.Surface` quantifies over data `T : Kummer P ℓ` on
Mathlib's `Y.smallEtaleTopology` in `AddCommGrpCat.{1}`: a sheaf `T.g Y` with `sections U : (T.g Y)(U) ≃+ Γ(U, 𝒪)ˣ`
compatible with restriction (`Gm.res`), a mono `T.incl Y n : T.F Y n ⟶ T.g Y` exact against `ℓⁿ`, and
`c1_proj`: the `n`-th component of `T.c1` is composition with the `Ext¹` class of OpenAI's Kummer sequence.

Proved here (Lean facts, standard axioms):
* `gmIso G : (congrU Y).functor.obj (ReaderTateB.Gm Y) ≅ G.sheaf` for EVERY `G : Gm Y` (OpenAI's structure):
  OpenAI's `Gm` is pinned up to isomorphism by its sections and restriction, and it IS reader B's 𝔾_m;
* `muIso T n : (congrU Y).functor.obj (ReaderTateB.mu Y (ℓ ^ n)) ≅ T.F Y n`, commuting with the two inclusions;
* `kummerIso T n`: the transported reader-B Kummer sequence is isomorphic to OpenAI's, as short complexes;
* `boundary`: under `hEquivU` (reader B's site to Mathlib's small étale site) followed by these isomorphisms, reader
  B's Kummer boundary `x ↦ x.comp hB.extClass` IS OpenAI's `x ↦ x.comp hT.extClass`, in every degree.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBKummer

noncomputable section

variable (Y : Scheme.{0})

/-- Reader B's units presheaf before restriction along `down`: a presheaf on `Y.Etale`. -/
abbrev W : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{1} :=
  (Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor ⋙ AddCommGrpCat.uliftFunctor.{1, 0}

lemma unitsPresheaf_eq : ReaderTateB.unitsPresheaf Y = (ReaderTateB.down Y).op ⋙ W Y := rfl

variable {Y}

/-- The component at `U` of `W ≅ G.sheaf.obj`: unlift, then `G.sections`. -/
def compEquiv (G : Gm Y) (U : Y.Etale) : (W Y).obj (op U) ≃+ G.sheaf.obj.obj (op U) :=
  (AddEquiv.ulift : ULift.{1} (Additive (Γ(U.left, ⊤))ˣ) ≃+ Additive (Γ(U.left, ⊤))ˣ).trans (G.sections U).symm

lemma sections_compEquiv (G : Gm Y) (U : Y.Etale) (y : (W Y).obj (op U)) :
    G.sections U (compEquiv G U y) = ULift.down y :=
  (G.sections U).apply_symm_apply _

lemma compEquiv_natural (G : Gm Y) {U V : Y.Etale} (f : U ⟶ V) (x : (W Y).obj (op V)) :
    compEquiv G U ((W Y).map f.op x) = G.sheaf.obj.map f.op (compEquiv G V x) := by
  apply (G.sections U).injective
  apply Additive.toMul.injective
  rw [sections_compEquiv, G.res f, sections_compEquiv]
  rfl

/-- **OpenAI's `Gm` restricted to reader B's site is reader B's units presheaf**, as presheaves on `Y.Etale`. -/
def wIso (G : Gm Y) : W Y ≅ G.sheaf.obj :=
  NatIso.ofComponents (fun U => (compEquiv G U.unop).toAddCommGrpIso) (by
    intro U V f
    ext x
    exact compEquiv_natural G f.unop x)

/-- The units presheaf on reader B's site is the restriction of `G.sheaf` along `down`. -/
def unitsIso (G : Gm Y) :
    ReaderTateB.unitsPresheaf Y ≅ ((SheafHTransport.congrU Y).inverse.obj G.sheaf).obj :=
  Functor.isoWhiskerLeft (ReaderTateB.down Y).op (wIso G)

/-- Reader B's `Gm Y` is `congrU⁻¹ G.sheaf` (sheafification of a presheaf isomorphic to a sheaf). -/
def gmIsoB (G : Gm Y) : ReaderTateB.Gm Y ≅ (SheafHTransport.congrU Y).inverse.obj G.sheaf :=
  (presheafToSheaf (ReaderTateB.J Y) AddCommGrpCat.{1}).mapIso (unitsIso G) ≪≫
    (asIso ((sheafificationAdjunction (ReaderTateB.J Y) AddCommGrpCat.{1}).counit.app
      ((SheafHTransport.congrU Y).inverse.obj G.sheaf)) :
      (presheafToSheaf (ReaderTateB.J Y) AddCommGrpCat.{1}).obj
        ((SheafHTransport.congrU Y).inverse.obj G.sheaf).obj ≅ (SheafHTransport.congrU Y).inverse.obj G.sheaf)

/-- **Rigidity of 𝔾_m**: reader B's 𝔾_m, carried to Mathlib's small étale site, is OpenAI's `G.sheaf`, for every
`G : Gm Y`. -/
def gmIso (G : Gm Y) : (SheafHTransport.congrU Y).functor.obj (ReaderTateB.Gm Y) ≅ G.sheaf :=
  (SheafHTransport.congrU Y).functor.mapIso (gmIsoB G) ≪≫ (SheafHTransport.congrU Y).counitIso.app G.sheaf

instance : (SheafHTransport.congrU Y).functor.Additive := Functor.additive_of_preserves_binary_products _

variable {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime]

/-- OpenAI's Kummer complex `F Y n → g Y → g Y` (as in `Kummer.kernel`, `Kummer.ses`). -/
abbrev kT (T : Kummer P ℓ) (n : ℕ) : ShortComplex (EtSh Y) :=
  ShortComplex.mk (T.incl Y n) (ℓ ^ n • 𝟙 (T.g Y).sheaf) (T.zero Y n)

/-- Reader B's Kummer complex carried to Mathlib's small étale site. -/
abbrev kB (n : ℕ) : ShortComplex (EtSh Y) :=
  (ReaderTateB.kummer Y (ℓ ^ n)).map (SheafHTransport.congrU Y).functor

/-- The inclusion `μ_{ℓⁿ} → 𝔾_m` of reader B, carried to Mathlib's site (explicit type). -/
abbrev fB (n : ℕ) : (SheafHTransport.congrU Y).functor.obj (ReaderTateB.mu Y (ℓ ^ n)) ⟶
    (SheafHTransport.congrU Y).functor.obj (ReaderTateB.Gm Y) :=
  TateBMu.fB0 Y (ℓ ^ n)

lemma g_comm' (G : Gm Y) (n : ℕ) :
    (SheafHTransport.congrU Y).functor.map (ℓ ^ n • 𝟙 (ReaderTateB.Gm Y)) ≫ (gmIso G).hom =
      (gmIso G).hom ≫ (ℓ ^ n • 𝟙 G.sheaf) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

lemma g_comm (T : Kummer P ℓ) (n : ℕ) :
    (kB (ℓ := ℓ) (Y := Y) n).g ≫ (gmIso (T.g Y)).hom = (gmIso (T.g Y)).hom ≫ (kT T n).g :=
  g_comm' (T.g Y) n

lemma fB_zero (G : Gm Y) (n : ℕ) : (fB (ℓ := ℓ) (Y := Y) n ≫ (gmIso G).hom) ≫ (ℓ ^ n • 𝟙 G.sheaf) = 0 := by
  rw [Category.assoc, ← g_comm', ← Category.assoc]
  exact (congrArg (· ≫ (gmIso G).hom) (TateBMu.fB0_comp Y (ℓ ^ n))).trans zero_comp

instance (n : ℕ) : Mono (fB (ℓ := ℓ) (Y := Y) n) := TateBMu.monoFB0 Y _

instance (n : ℕ) : Mono (kB (ℓ := ℓ) (Y := Y) n).f := TateBMu.monoFB0 Y _

lemma kB_exact (n : ℕ) : (kB (ℓ := ℓ) (Y := Y) n).Exact := TateBMu.kB0_exact Y _

lemma kT_exact (T : Kummer P ℓ) (n : ℕ) : (kT (Y := Y) T n).Exact := T.kernel Y n

instance (T : Kummer P ℓ) (n : ℕ) : Mono (kT (Y := Y) T n).f := T.mono Y n

lemma gm_map_eq (G : Gm Y) (n : ℕ) :
    (SheafHTransport.congrU Y).functor.map (ℓ ^ n • 𝟙 (ReaderTateB.Gm Y)) =
      (gmIso G).hom ≫ (ℓ ^ n • 𝟙 G.sheaf) ≫ (gmIso G).inv := by
  rw [← Category.assoc, ← g_comm', Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma incl_zero (T : Kummer P ℓ) (n : ℕ) :
    (T.incl Y n ≫ (gmIso (T.g Y)).inv) ≫
      (SheafHTransport.congrU Y).functor.map (ℓ ^ n • 𝟙 (ReaderTateB.Gm Y)) = 0 := by
  rw [gm_map_eq (T.g Y), Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, T.zero, zero_comp]

/-- `μ_{ℓⁿ}` of reader B, carried, into OpenAI's `T.F Y n`. -/
def muHom (T : Kummer P ℓ) (n : ℕ) :
    (SheafHTransport.congrU Y).functor.obj (ReaderTateB.mu Y (ℓ ^ n)) ⟶ T.F Y n :=
  (kT_exact T n).lift (fB n ≫ (gmIso (T.g Y)).hom) (fB_zero (T.g Y) n)

/-- OpenAI's `T.F Y n` into reader B's `μ_{ℓⁿ}`, carried. -/
def muInv (T : Kummer P ℓ) (n : ℕ) :
    T.F Y n ⟶ (SheafHTransport.congrU Y).functor.obj (ReaderTateB.mu Y (ℓ ^ n)) :=
  (kB_exact (ℓ := ℓ) (Y := Y) n).lift (T.incl Y n ≫ (gmIso (T.g Y)).inv) (incl_zero T n)

lemma muHom_incl (T : Kummer P ℓ) (n : ℕ) :
    muHom T n ≫ T.incl Y n = fB (ℓ := ℓ) (Y := Y) n ≫ (gmIso (T.g Y)).hom :=
  ShortComplex.Exact.lift_f _ _ _

lemma muInv_f (T : Kummer P ℓ) (n : ℕ) :
    muInv T n ≫ fB (ℓ := ℓ) (Y := Y) n = T.incl Y n ≫ (gmIso (T.g Y)).inv :=
  ShortComplex.Exact.lift_f _ _ _

/-- `μ_{ℓⁿ}`: reader B's, carried to Mathlib's site, is OpenAI's `T.F Y n` (both are kernels of `ℓⁿ` on 𝔾_m). -/
def muIso (T : Kummer P ℓ) (n : ℕ) :
    (SheafHTransport.congrU Y).functor.obj (ReaderTateB.mu Y (ℓ ^ n)) ≅ T.F Y n where
  hom := muHom T n
  inv := muInv T n
  hom_inv_id := by
    rw [← cancel_mono (fB (ℓ := ℓ) (Y := Y) n), Category.assoc, muInv_f, ← Category.assoc, muHom_incl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (T.incl Y n), Category.assoc, muHom_incl, ← Category.assoc, muInv_f,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

lemma muIso_incl (T : Kummer P ℓ) (n : ℕ) :
    (muIso T n).hom ≫ T.incl Y n = fB (ℓ := ℓ) (Y := Y) n ≫ (gmIso (T.g Y)).hom :=
  muHom_incl T n

/-- **The two Kummer sequences are isomorphic** (reader B's carried to Mathlib's site, and OpenAI's). -/
def kummerHom (T : Kummer P ℓ) (n : ℕ) : kB (ℓ := ℓ) (Y := Y) n ⟶ kT T n where
  τ₁ := (muIso T n).hom
  τ₂ := (gmIso (T.g Y)).hom
  τ₃ := (gmIso (T.g Y)).hom
  comm₁₂ := muIso_incl T n
  comm₂₃ := (g_comm T n).symm

/-- Transport of `Hⁿ` along an isomorphism of coefficient sheaves (postcomposition with its `Ext⁰` class). -/
abbrev hIso {A B : EtSh Y} (i : A ≅ B) (m : ℕ) : H A m ≃+ H B m := ExtTransport.postIso i m

/-- Reader B's `Hᵐ(Y, 𝔾_m)` is OpenAI's `H (T.g Y).sheaf m`. -/
def gmH (G : Gm Y) (m : ℕ) : ReaderTateB.Hn Y (ReaderTateB.Gm Y) m ≃+ H G.sheaf m :=
  (SheafHTransport.hEquivU Y _ m).trans (hIso (gmIso G) m)

/-- Reader B's `Hᵐ(Y, μ_{ℓⁿ})` is OpenAI's `H (T.F Y n) m`. -/
def muH (T : Kummer P ℓ) (n m : ℕ) : ReaderTateB.Hn Y (ReaderTateB.mu Y (ℓ ^ n)) m ≃+ H (T.F Y n) m :=
  (SheafHTransport.hEquivU Y _ m).trans (hIso (muIso T n) m)

/-- **Piece (a): the Kummer boundaries agree.** For any short-exactness proofs of the two Kummer sequences (reader
B's on its site, OpenAI's on Mathlib's), reader B's boundary `x ↦ x.comp hB.extClass` corresponds, under `gmH` and
`muH`, to OpenAI's `x ↦ x.comp hT.extClass` (the right side of `Kummer.c1_proj`). -/
theorem boundary (T : Kummer P ℓ) (n m : ℕ) (hB : (ReaderTateB.kummer Y (ℓ ^ n)).ShortExact)
    (hT : (kT (Y := Y) T n).ShortExact) (x : ReaderTateB.Hn Y (ReaderTateB.Gm Y) m) :
    muH T n (m + 1) (x.comp hB.extClass rfl) = (gmH (T.g Y) m x).comp hT.extClass rfl := by
  have h1 := SheafHTransport.hEquiv_comp_extClass (SheafHTransport.JU Y) Y.smallEtaleTopology
    (ULiftHom.equiv.symm : SheafHTransport.EtU Y ≌ Y.Etale) (SheafHTransport.isTerminalTopU Y) hB m x
  have nat := ShortComplex.ShortExact.extClass_naturality (hB.map_of_exact (SheafHTransport.congrU Y).functor) hT
    (kummerHom T n)
  calc muH T n (m + 1) (x.comp hB.extClass rfl)
      = (SheafHTransport.hEquivU Y _ (m + 1) (x.comp hB.extClass rfl)).comp
          (Ext.mk₀ (muIso T n).hom) (add_zero _) := rfl
    _ = ((SheafHTransport.hEquivU Y _ m x).comp
          (hB.map_of_exact (SheafHTransport.congrU Y).functor).extClass rfl).comp
          (Ext.mk₀ (muIso T n).hom) (add_zero _) :=
        congrArg (fun y => Ext.comp y (Ext.mk₀ (muIso T n).hom) (add_zero (m + 1))) h1
    _ = (SheafHTransport.hEquivU Y _ m x).comp
          ((hB.map_of_exact (SheafHTransport.congrU Y).functor).extClass.comp
            (Ext.mk₀ (kummerHom T n).τ₁) (add_zero 1)) rfl :=
        Ext.comp_assoc _ _ _ rfl (add_zero 1) (by simp)
    _ = (SheafHTransport.hEquivU Y _ m x).comp
          ((Ext.mk₀ (kummerHom T n).τ₃).comp hT.extClass (zero_add 1)) rfl := by rw [nat]
    _ = (gmH (T.g Y) m x).comp hT.extClass rfl :=
        (Ext.comp_assoc _ _ _ (add_zero m) (zero_add 1) (by simp)).symm

end

end TateBKummer
