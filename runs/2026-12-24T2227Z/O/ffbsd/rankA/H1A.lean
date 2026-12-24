import Closure.FFBSDTateQZ
import Closure.FFBSDTateExists
import Closure.FFBSDTateChange
import Closure.FFBSDShaGen

/-!
# Reader A's `H¹(A_{K^sep}, ℚ_ℓ)` is reader B's local `H¹` of OpenAI's Tate module (O176, pieces (a3), (a4))

Run 2026-12-24T2227Z, pieces (a3) and (a4) of `RANK_A_ROUTE.md`. Reader A's `H1 ℓ A = Hom_{ℤ_ℓ}(Tate ℓ A, ℚ_ℓ)` with
`Tate ℓ A = Hom(ℚ_ℓ/ℤ_ℓ, A(K^sep))` (global); reader B's local factor at `x` uses a `TateData` on `L_x = K_x^sep`,
for instance OpenAI's (`FFBSDTateExists.tateData`, `V = ℚ_ℓ ⊗ T_ℓ G(L_x)`).

* `tmLin` (general): an additive isomorphism `P ≃+ Q` moves OpenAI's `TateModule`s `ℤ_ℓ`-linearly;
* **`dualEquiv`** (general): for any `ℤ_ℓ`-isomorphism `M ≅ TateModule P ℓ`,
  `Hom_{ℤ_ℓ}(M, ℚ_ℓ) ≅ Hom_{ℚ_ℓ}(Tate.V P ℓ, ℚ_ℓ)` (`Tate.V = ℚ_ℓ ⊗ Tate.T`, `LinearMap.liftBaseChangeEquiv`), with
  `dualEquiv_toRat` computing it on the lattice;
* **`globTate`**: reader A's `Tate ℓ A ≅ T_ℓ G(K^sep)` over a reader-B curve `D` with `e : D.K ≃+* K` and OpenAI's `G`
  covering `avB e A` (`FFBSDTateQZ.tateEquivA`, `globalEquiv`, `ptEquiv`);
* **`h1Loc`**: reader A's `H1 ℓ A ≅ (tateData … (Lx D x) …).H1`, for every `K_x`-embedding `i : D.K^sep → L_x` over
  `D.K` (OpenAI's `changeEquiv`, both fields separably closed, `ℓ` invertible), with `h1Loc_apply`.

So reader A's `H¹` is finite-dimensional and is reader B's local `H¹` at every place; the Galois actions are matched in
piece (a5).
-/

noncomputable section

namespace FFBSDH1A

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity OAI.AlgebraicGeometry.FunctionFieldBSD

section General

variable (ℓ : ℕ) [Fact ℓ.Prime] {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

/-- An additive isomorphism moves OpenAI's Tate modules `ℤ_ℓ`-linearly. -/
def tmLin (f : P ≃+ Q) : TateModule P ℓ ≃ₗ[ℤ_[ℓ]] TateModule Q ℓ :=
  LinearEquiv.ofLinear (TateModule.induced ℓ f.toAddMonoidHom) (TateModule.induced ℓ f.symm.toAddMonoidHom)
    (LinearMap.ext fun x => TateModule.ext fun n => by
      rw [LinearMap.comp_apply, TateModule.induced_ev, TateModule.induced_ev]
      exact f.apply_symm_apply _)
    (LinearMap.ext fun x => TateModule.ext fun n => by
      rw [LinearMap.comp_apply, TateModule.induced_ev, TateModule.induced_ev]
      exact f.symm_apply_apply _)

theorem tmLin_ev (f : P ≃+ Q) (x : TateModule P ℓ) (n : ℕ) : (tmLin ℓ f x).ev n = f (x.ev n) :=
  TateModule.induced_ev x f.toAddMonoidHom n

/-- **`Hom_{ℤ_ℓ}(M, ℚ_ℓ) ≅ Hom_{ℚ_ℓ}(ℚ_ℓ ⊗ T, ℚ_ℓ)`** for any `ℤ_ℓ`-isomorphism `M ≅ TateModule P ℓ`. -/
def dualEquiv {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] (Θ : M ≃ₗ[ℤ_[ℓ]] TateModule P ℓ) :
    (M →ₗ[ℤ_[ℓ]] ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (Tate.V P ℓ) :=
  (LinearEquiv.congrLeft ℚ_[ℓ] ℚ_[ℓ] (Θ.trans (Tate.limEquiv P ℓ).symm)).trans
    (LinearMap.liftBaseChangeEquiv ℚ_[ℓ])

theorem dualEquiv_toRat {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] (Θ : M ≃ₗ[ℤ_[ℓ]] TateModule P ℓ)
    (f : M →ₗ[ℤ_[ℓ]] ℚ_[ℓ]) (t : Tate.T P ℓ) :
    dualEquiv ℓ Θ f ((Tate.tower P ℓ).toRat t) = f (Θ.symm (Tate.limEquiv P ℓ t)) := by
  change (LinearMap.liftBaseChange ℚ_[ℓ] _) ((1 : ℚ_[ℓ]) ⊗ₜ t) = _
  rw [LinearMap.liftBaseChange_one_tmul]
  rfl

end General

section Model

open ReaderFFBSDB
open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

variable {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)
  (G : AGp (AlgebraicGeometry.Sp D.K)) (he : G.over = (FFBSDTransA.avB e A).X)
  (hg : (he ▸ G.overGrp : CategoryTheory.GrpObj (FFBSDTransA.avB e A).X) = (FFBSDTransA.avB e A).grp)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Reader A's `A(K^sep)` is OpenAI's `G(D.K^sep)`. -/
def ptsG : ReaderFFBSDA.MKs A ≃+ G.pt (FFBSDPtEquiv.sL (SeparableClosure D.K)) :=
  (FFBSDTransA.globalEquiv e A).trans (FFBSDPtEquiv.ptEquiv G (FFBSDTransA.avB e A) he hg _).symm

/-- **Reader A's `T_ℓ A` is OpenAI's `T_ℓ G(D.K^sep)`, `ℤ_ℓ`-linearly.** -/
def globTate : ReaderFFBSDA.Tate ℓ A ≃ₗ[ℤ_[ℓ]] TateModule (G.pt (FFBSDPtEquiv.sL (SeparableClosure D.K))) ℓ :=
  (FFBSDTateQZ.tateEquivA A).trans (tmLin ℓ (ptsG D e A G he hg))

theorem globTate_ev (t : ReaderFFBSDA.Tate ℓ A) (n : ℕ) :
    (globTate D e A G he hg ℓ t).ev n =
      ptsG D e A G he hg ((show ReaderFFBSDA.QZ ℓ →+ ReaderFFBSDA.MKs A from t) (FFBSDTateQZ.gen ℓ n)) :=
  tmLin_ev ℓ _ _ n

/-- Reader A's `H¹` is the dual of OpenAI's `V_ℓ G(D.K^sep)`. -/
def h1Glob : ReaderFFBSDA.H1 ℓ A ≃ₗ[ℚ_[ℓ]]
    Module.Dual ℚ_[ℓ] (Tate.V (G.pt (FFBSDPtEquiv.sL (SeparableClosure D.K))) ℓ) :=
  dualEquiv ℓ (globTate D e A G he hg ℓ)

/-- **Reader A's `H¹` is reader B's local `H¹` at `x`** (of OpenAI's `TateData` on `L_x`), along any embedding
`i : D.K^sep → L_x` over `D.K`. -/
def h1Loc (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (x : D.Place) (i : SeparableClosure D.K →ₐ[D.K] Lx D x) :
    ReaderFFBSDA.H1 ℓ A ≃ₗ[ℚ_[ℓ]]
      (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).H1 :=
  (h1Glob D e A G he hg ℓ).trans (FFBSDTateChange.changeEquiv G ℓ a hℓ i).symm.dualMap

theorem h1Loc_apply (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (x : D.Place) (i : SeparableClosure D.K →ₐ[D.K] Lx D x)
    (f : ReaderFFBSDA.H1 ℓ A) (v : Tate.V (G.pt (FFBSDPtEquiv.sL (Lx D x))) ℓ) :
    h1Loc D e A G he hg ℓ a hℓ x i f v =
      h1Glob D e A G he hg ℓ f ((FFBSDTateChange.changeEquiv G ℓ a hℓ i).symm v) := rfl

include he hg in
/-- Reader A's `H¹` is finite-dimensional. -/
theorem finiteDimensional_h1 (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (x : D.Place)
    (i : SeparableClosure D.K →ₐ[D.K] Lx D x) : FiniteDimensional ℚ_[ℓ] (ReaderFFBSDA.H1 ℓ A) :=
  LinearEquiv.finiteDimensional (h1Loc D e A G he hg ℓ a hℓ x i).symm

end Model

end FFBSDH1A
