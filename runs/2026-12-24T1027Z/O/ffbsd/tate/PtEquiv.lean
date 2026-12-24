import Closure.FFBSDGalStalk
import OAI.NumberTheory.Transcendence.Modularity.EC.Tate

/-!
# Reader B's points over ANY `K`-algebra are OpenAI's points, naturally

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route piece (a) of `../../../../2026-12-24T0827Z/O/ffbsd/ROUTE.md`.
Run 0227Z identified OpenAI's stalk at one geometric point with reader B's `A(K^sep)` (`FFBSDStalk.stalkEquiv`). Here
the same for every commutative `K`-algebra `L`, with naturality: for any `G : AGp (Sp K)` whose `Over`-object is reader
B's `AB.X` with the same group object (what OpenAI's `BSD.Covers` provides),

* **`ptEquiv L : G.pt (Sp.pt (algebraMap K L)) ≃+ ReaderFFBSDB.AP AB L`** (OpenAI's `evalOver` and `G.over = AB.X`);
* **`ptEquiv_map`**: for every `K`-algebra map `φ : L →ₐ[K] L'`, `ptEquiv L' (G.map φ _ m) = ptMap AB φ (ptEquiv L m)`:
  OpenAI's functoriality of points is reader B's `ptMap` (so OpenAI's Galois action on points, `G.map σ`, is reader
  B's `galAct`);
* **`tateEquiv L`**: reader B's `TateGroup AB ℓ L ≃+ TateModule (G.pt _) ℓ` (OpenAI's compatible `ℓ`-power
  sequences), with **`tateEquiv_act`**: reader B's `TateGroup.act g` is OpenAI's `G.map g` level by level.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj

noncomputable section

namespace FFBSDPtEquiv

variable {K : Type} [Field K] {G : AGp (Sp K)}

/-- The `K`-point `Spec L → Spec K` of a `K`-algebra `L`. -/
abbrev sL (L : Type) [CommRing L] [Algebra K L] : (Sp K).pt L := Sp.pt (algebraMap K L)

lemma symm_left' {L : Type} [CommRing L] [Algebra K L] (m : G.pt (sL (K := K) L)) :
    ((G.evalOver (sL L)).symm m).left = m.val.hom := by
  have h := AGp.evalOver_val G ((G.evalOver (sL L)).symm m)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma symm_add' {L : Type} [CommRing L] [Algebra K L] (m m' : G.pt (sL (K := K) L)) :
    (G.evalOver (sL L)).symm (m + m') = (G.evalOver (sL L)).symm m * (G.evalOver (sL L)).symm m' := by
  apply (G.evalOver (sL L)).injective
  rw [AGp.evalOver_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (G) (AB : ReaderFFBSDB.AbelianVariety K) (he : G.over = AB.X)
  (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp)

/-- **OpenAI's `L`-points are reader B's `A(L)`.** -/
def ptEquiv (L : Type) [CommRing L] [Algebra K L] : G.pt (sL (K := K) L) ≃+ ReaderFFBSDB.AP AB L where
  toFun m := Additive.ofMul ((G.evalOver (sL L)).symm m ≫ eqToHom he)
  invFun P := G.evalOver (sL L) (P.toMul ≫ eqToHom he.symm)
  left_inv m := by
    show G.evalOver (sL L) (((G.evalOver (sL L)).symm m ≫ eqToHom he) ≫ eqToHom he.symm) = m
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Equiv.apply_symm_apply]
  right_inv P := by
    show Additive.ofMul ((G.evalOver (sL L)).symm (G.evalOver (sL L) (P.toMul ≫ eqToHom he.symm)) ≫
      eqToHom he) = P
    rw [Equiv.symm_apply_apply]
    erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  map_add' m m' := by
    show Additive.ofMul ((G.evalOver (sL L)).symm (m + m') ≫ eqToHom he) = _
    rw [symm_add', FFBSDStalk.comp_eqToHom_mul he hg]
    rfl

lemma ptEquiv_left (L : Type) [CommRing L] [Algebra K L] (m : G.pt (sL (K := K) L)) :
    ((ptEquiv G AB he hg L m).toMul).left = m.val.hom ≫ (eqToHom he : G.over ⟶ AB.X).left := by
  change ((G.evalOver (sL L)).symm m ≫ eqToHom he).left = _
  rw [Over.comp_left, symm_left']
  rfl

/-- **Naturality**: OpenAI's map of points along `φ` is reader B's `ptMap φ`. -/
theorem ptEquiv_map {L L' : Type} [CommRing L] [Algebra K L] [CommRing L'] [Algebra K L'] (φ : L →ₐ[K] L')
    (h : (sL (K := K) L).map φ.toRingHom = sL L') (m : G.pt (sL (K := K) L)) :
    ptEquiv G AB he hg L' (G.map φ.toRingHom h m) = ReaderFFBSDB.ptMap AB φ (ptEquiv G AB he hg L m) := by
  apply Additive.toMul.injective
  ext1
  change ((ptEquiv G AB he hg L' (G.map φ.toRingHom h m)).toMul).left =
    (ReaderFFBSDB.specMap φ ≫ (ptEquiv G AB he hg L m).toMul).left
  rw [ptEquiv_left, Over.comp_left, ptEquiv_left, AGp.val_map]
  change (Sp.map φ.toRingHom ≫ m.val.hom) ≫ _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (m.val.hom ≫ _)
  exact Category.assoc _ _ _

/-- The point condition of `ptEquiv_map`, for every `K`-algebra map. -/
theorem sL_map {L L' : Type} [CommRing L] [Algebra K L] [CommRing L'] [Algebra K L'] (φ : L →ₐ[K] L') :
    (sL (K := K) L).map φ.toRingHom = sL L' := by
  rw [Sp.pt_map]
  exact congrArg Sp.pt (RingHom.ext fun c => φ.commutes c)

section Tate

open OAI.NumberTheory.Transcendence.Modularity

variable {ℓ : ℕ}

/-- A group isomorphism carries compatible `ℓ`-power sequences to compatible sequences. -/
def tmEquiv {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] (e : P ≃+ Q) : TateModule P ℓ ≃+ TateModule Q ℓ where
  toFun x := ⟨fun n => e (x.ev n), by simp, fun n => by rw [← map_nsmul, x.step]⟩
  invFun y := ⟨fun n => e.symm (y.ev n), by simp, fun n => by rw [← map_nsmul, y.step]⟩
  left_inv x := TateModule.ext fun n => e.symm_apply_apply _
  right_inv y := TateModule.ext fun n => e.apply_symm_apply _
  map_add' x y := TateModule.ext fun n => map_add e _ _

/-- Reader B's `TateGroup` (sequences `x` with `x 0 = 0`, `ℓ • x (n+1) = x n`) is OpenAI's `TateModule`. -/
def tgEquiv {L : Type} [Field L] [Algebra K L] (AB : ReaderFFBSDB.AbelianVariety K) :
    ReaderFFBSDB.TateGroup AB ℓ L ≃+ TateModule (ReaderFFBSDB.AP AB L) ℓ where
  toFun x := ⟨x.1, x.2.1, x.2.2⟩
  invFun y := ⟨y.ev, y.ev_zero, y.step⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Reader B's `T_ℓ A(L)` is OpenAI's `TateModule` of `G`'s `L`-points.** -/
def tateEquiv (L : Type) [Field L] [Algebra K L] :
    ReaderFFBSDB.TateGroup AB ℓ L ≃+ TateModule (G.pt (sL (K := K) L)) ℓ :=
  (tgEquiv AB).trans (tmEquiv (ptEquiv G AB he hg L).symm)

theorem tateEquiv_ev (L : Type) [Field L] [Algebra K L] (x : ReaderFFBSDB.TateGroup AB ℓ L) (n : ℕ) :
    (tateEquiv G AB he hg L x).ev n = (ptEquiv G AB he hg L).symm (x.1 n) := rfl

/-- **Galois equivariance**: reader B's action of `g` on `T_ℓ` is OpenAI's `G.map g` on each level. -/
theorem tateEquiv_act (L : Type) [Field L] [Algebra K L] (g : L ≃ₐ[K] L)
    (x : ReaderFFBSDB.TateGroup AB ℓ L) (n : ℕ) :
    (tateEquiv G AB he hg L (ReaderFFBSDB.TateGroup.act g x)).ev n =
      G.map g.toAlgHom.toRingHom (sL_map g.toAlgHom) ((tateEquiv G AB he hg L x).ev n) := by
  rw [tateEquiv_ev, tateEquiv_ev]
  apply (ptEquiv G AB he hg L).injective
  rw [AddEquiv.apply_symm_apply, ptEquiv_map, AddEquiv.apply_symm_apply]
  rfl

end Tate

end FFBSDPtEquiv
