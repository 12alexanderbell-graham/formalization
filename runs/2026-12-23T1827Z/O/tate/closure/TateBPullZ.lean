import Closure.TateBKappa
import Closure.ExtSandwich
import Closure.TateBTower

/-!
# O176 TateDivisorsSurface, reader B: OpenAI's `pullZ` IS reader B's `pullH` (run 2026-12-23T1827Z)

Piece (c), step (ii) of the closure plan (`STATE.md`, run 2026-12-23T1627Z). At universe 0.

For every `T : Kummer P ℓ` (OpenAI's existential datum), every `g : Y ⟶ Z`, every `x : T.HZ Z` and every level `n`:
the `n`-th component of OpenAI's `T.pullZ g x` is, under `TateBKummer.muH` (reader B's `Hᵐ(Y, μ_{ℓⁿ})` on its site
carried to OpenAI's `H (T.F Y n) m`), reader B's `pullH g (muMap g (ℓ ^ n)) 2` of the `n`-th component of `x`
(`pullZ_muH`). So on reader B's towers (`TateBTower.tlEquiv`), OpenAI's `pullZ` is reader B's level-wise pullback
(`pullZ_tl`), with no datum of OpenAI's left: the coefficient maps are `TateBCoeff.coeff_eq` and
`TateBKappa.kappa_eq`, the transport is `ExtSandwich.tr_pullExt`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBPullZ

noncomputable section

variable {Y Z : Scheme.{0}} (g : Y ⟶ Z) {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ)

/-- `muH` is `ExtSandwich.tr` along `congrU`, `cI` and `muIso`. -/
lemma muH_eq_tr {X : Scheme.{0}} (n m : ℕ) (y : ReaderTateB.Hn X (ReaderTateB.mu X (ℓ ^ n)) m) :
    TateBKummer.muH (Y := X) T n m y =
      ExtSandwich.tr (SheafHTransport.congrU X) (TateBKappa.cI X) (TateBKummer.muIso (Y := X) T n) y := by
  have e1 : TateBKummer.muH (Y := X) T n m y =
      ((Ext.mk₀ (TateBKappa.cI X).inv).comp
        (ExtTransport.extEquiv (SheafHTransport.congrU X) m y) (zero_add m)).comp
        (Ext.mk₀ (TateBKummer.muIso (Y := X) T n).hom) (add_zero m) := rfl
  rw [e1, ExtTransport.extEquiv_apply]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

/-- Reader B's `pullH` in the normal form of `ExtSandwich.pullExt`. -/
lemma pullH_eq {G : ReaderTateB.Sh Z} {F : ReaderTateB.Sh Y} (φ : (ReaderTateB.pull g).obj G ⟶ F) (m : ℕ)
    (y : ReaderTateB.Hn Z G m) :
    ReaderTateB.pullH g φ m y = ExtSandwich.pullExt (ReaderTateB.pull g) (ReaderTateB.constMap g) φ y := by
  change ((Ext.mk₀ (ReaderTateB.constMap g)).comp (y.mapExactFunctor (ReaderTateB.pull g)) (zero_add m)).comp
    (Ext.mk₀ φ) (add_zero m) = _
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

/-- **OpenAI's `pullZ` is reader B's `pullH`, level by level**, for every `T : Kummer P ℓ`. -/
theorem pullZ_muH (x : T.HZ Z) (n : ℕ) :
    T.proj n (T.pullZ g x) =
      TateBKummer.muH (Y := Y) T n 2 (ReaderTateB.pullH g (ReaderTateB.muMap g (ℓ ^ n)) 2
        ((TateBKummer.muH (Y := Z) T n 2).symm (T.proj n x))) := by
  have hx : T.proj n x = TateBKummer.muH (Y := Z) T n 2 ((TateBKummer.muH (Y := Z) T n 2).symm (T.proj n x)) :=
    (AddEquiv.apply_symm_apply _ _).symm
  rw [TateBKappa.pullZ_proj_eqB]
  conv_lhs => rw [hx]
  rw [muH_eq_tr, muH_eq_tr, pullH_eq]
  exact ExtSandwich.tr_pullExt (SheafHTransport.congrU Z) (SheafHTransport.congrU Y) (ReaderTateB.pull g)
    (TateBKappa.cI Z) (TateBKummer.muIso (Y := Z) T n) (TateBKappa.cI Y) (TateBKummer.muIso (Y := Y) T n)
    (ReaderTateB.constMap g) (ReaderTateB.muMap g (ℓ ^ n)) _

/-- Reader B's level-wise pullback on towers `H²(Z, ℤ_ℓ(1)) → H²(Y, ℤ_ℓ(1))` (`pullH g (muMap g (ℓ ^ n)) 2` at each
level; compatible with the transitions by reader B's `pullH_natural` and `muMap_trans`). -/
def pullTl : ReaderTateB.Tl Z ℓ → ReaderTateB.Tl Y ℓ := fun a =>
  ⟨fun n => ReaderTateB.pullH g (ReaderTateB.muMap g (ℓ ^ n)) 2 (a.1 n), fun n =>
    (ReaderTateB.pullH_natural g (ReaderTateB.muMap g (ℓ ^ (n + 1))) (ReaderTateB.muMap g (ℓ ^ n))
      (ReaderTateB.trans Z ℓ n) (ReaderTateB.trans Y ℓ n) (ReaderTateB.muMap_trans g ℓ n) 2 (a.1 (n + 1))).symm.trans
      (congrArg _ (a.2 n))⟩

/-- **On reader B's towers, OpenAI's `pullZ` is reader B's level-wise pullback**: `tlEquiv⁻¹ ∘ pullZ g ∘ tlEquiv`
is `pullTl g`. -/
theorem pullZ_tl (a : ReaderTateB.Tl Z ℓ) :
    (TateBTower.tlEquiv (Y := Y) T).symm (T.pullZ g (TateBTower.tlEquiv (Y := Z) T a)) = pullTl g a := by
  apply (TateBTower.tlEquiv (Y := Y) T).injective
  rw [LinearEquiv.apply_symm_apply]
  apply TateBTower.HZ_ext T
  intro n
  rw [pullZ_muH, TateBTower.proj_tlEquiv, TateBTower.proj_tlEquiv, AddEquiv.symm_apply_apply]
  rfl

end

end TateBPullZ
