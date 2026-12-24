/-! DRAFT (run 2026-12-24T1827Z), NOT in the manifest: (t3) over the concrete model curve. Elaborates (with `set_option debug.skipKernelTC true` it compiles in seconds); the kernel check of `localEquiv_locPush` runs out of memory (exit 137 at 8 GB). Superseded by `../ShaGen.lean` (`FFBSDShaGen.localE_locPush`, over a variable curve). -/
import Closure.FFBSDLocalA

/-!
# Reader A's push along a local embedding is reader B's `ptMap` along `sigmaOf` (row O176, piece t3)

Run 2026-12-24T1827Z, the statement run 1627Z could not compile (`runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`,
(t3)): `localEquiv (locPush A e' P) = ptMap (sigmaOf e') (globalEquiv P)` (**`localEquiv_locPush`**). Route: a general
square lemma **`FFBSDTransA.ptsEquiv_push_push`** stated over abstract rings (no `algKs` instance in its statement),
instantiated with every argument explicit.
-/

namespace FFBSDTransA

universe u

variable {L K : Type u} [Field L] [Field K] (e : L ≃+* K)

/-- **A commuting square of ring maps moves reader A's pushes to reader B's `ptMap`.** -/
theorem ptsEquiv_push_push (A : ReaderFFBSDA.AbelianVariety K)
    {M₀ N M M' : Type u} [CommRing M₀] [CommRing N] [CommRing M] [CommRing M'] [Algebra L M] [Algebra L M']
    (φ₀ : K →+* M₀) (χ : K →+* N) (φ : K →+* M) (ψ : K →+* M')
    (hφ : φ.comp e.toRingHom = algebraMap L M) (hψ : ψ.comp e.toRingHom = algebraMap L M')
    (j : M₀ →+* M) (hj : j.comp φ₀ = φ) (h : M₀ →+* N) (hh : h.comp φ₀ = χ)
    (j' : N →+* M') (hj' : j'.comp χ = ψ) (σ : M →ₐ[L] M') (hc : σ.toRingHom.comp j = j'.comp h)
    (P : ReaderFFBSDA.PtsAdd A φ₀) :
    ptsEquiv e A ψ hψ (ReaderFFBSDA.push A χ ψ j' hj' (ReaderFFBSDA.push A φ₀ χ h hh P)) =
      ReaderFFBSDB.ptMap (avB e A) σ (ptsEquiv e A φ hφ (ReaderFFBSDA.push A φ₀ φ j hj P)) := by
  have hσ : σ.toRingHom.comp φ = ψ := by
    rw [← hj, ← RingHom.comp_assoc, hc, RingHom.comp_assoc, hh, hj']
  rw [← ptsEquiv_push e A φ ψ hφ hψ σ hσ, push_comp, push_comp]
  congr 1
  exact push_congr A _ _ _ _ hc.symm _ _ P

end FFBSDTransA

namespace FFBSDLocalA

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD FFCurveFin FFBSDCurveA IntermediateField

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)
  [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
  (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)

theorem sigmaOf_comp (x : (curveData (modelBase t ht hconst)).Place)
    (e' : ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x)) :
    (sigmaOf t ht hconst x e').toRingHom.comp
        (letI := FFBSDTransA.algKs (eD t ht hconst); (FFBSDTransA.ksEquiv (eD t ht hconst)).toRingEquiv.toRingHom) =
      (letI := FFBSDTransA.algKs (complK t ht hconst x).symm; (kvsEquiv t ht hconst x).toRingEquiv.toRingHom).comp
        e'.emb := by
  exact RingHom.ext fun y => sigmaOf_ks t ht hconst x e' y

/-- **(t3) Reader A's restriction along a local embedding is reader B's `ptMap` along `sigmaOf`.** -/
theorem localEquiv_locPush (A : ReaderFFBSDA.AbelianVariety K) (x : (curveData (modelBase t ht hconst)).Place)
    (e' : ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x)) (P : ReaderFFBSDA.MKs A) :
    localEquiv t ht hconst A x (ReaderFFBSDA.locPush A e' P) =
      ReaderFFBSDB.ptMap (FFBSDTransA.avB (eD t ht hconst) A) (sigmaOf t ht hconst x e')
        (FFBSDTransA.globalEquiv (eD t ht hconst) A P) := by
  rw [locPush_eq, localEquiv_apply, FFBSDTransA.globalEquiv_apply]
  exact FFBSDTransA.ptsEquiv_push_push (eD t ht hconst) A (M := ReaderFFBSDB.Ksep (curveData (modelBase t ht hconst)))
    (algebraMap K (ReaderFFBSDA.Ks K))
    (placeOfX t ht hconst x).toKvs (FFBSDTransA.phiS (eD t ht hconst)) (phiL t ht hconst x)
    (FFBSDTransA.phiS_comp (eD t ht hconst)) (phiL_comp t ht hconst x)
    (letI := FFBSDTransA.algKs (eD t ht hconst); (FFBSDTransA.ksEquiv (eD t ht hconst)).toRingEquiv.toRingHom) rfl
    e'.emb e'.hemb
    (letI := FFBSDTransA.algKs (complK t ht hconst x).symm; (kvsEquiv t ht hconst x).toRingEquiv.toRingHom) rfl
    (sigmaOf t ht hconst x e') (sigmaOf_comp t ht hconst x e') P

end FFBSDLocalA
