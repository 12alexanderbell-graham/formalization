import Closure.UnivTlEquiv
import Closure.UnivClLift
import Closure.UnivTateBIsoH
import Closure.UnivXbarLift
import Closure.UnivTateBDeltaPull
import Closure.TateClaimTransport

/-!
# O176 TateDivisorsSurface, reader B: the assembly of the universe route (run 2026-12-26T0427Z)

Step (c) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` ("Status after run 2026-12-26T0227Z"). Mathlib and
reader B only (no OpenAI import). For the data that `UnivReaderLower.reader_lower` produces from reader B's surface
hypotheses at universe `u` (`c : k₀ ≃+* k`, `f₀ : X₀ ⟶ Spec k₀` at universe 0, `eX : L X₀ ≅ X` with
`L f₀ = eX.hom ≫ f ≫ (specLiftIso c).hom`), any algebraic closure `K` of `k` and `k₀̄ = AlgebraicClosure k₀`:

* `hGmEquiv`: `UnivPicLift.hGm` as an additive equivalence (as `UnivTlLift.hMuEquiv`, with `eGm` for `muOf eGm`);
* **`phi : Pic X₀ ≃+ Pic X`**: `hGmEquiv`, then reader B's `pullH` along `eX⁻¹` (`UnivTateBIsoH.pullHIso`);
* **`psi : Tl (X₀,k₀̄) ≃ₗ[ℤ_ℓ] Tl (X_K)`**: `UnivTlLift.tlEquiv`, then `UnivTateBIsoH.tlIso` along `xbarIso`;
* **`psi_cl`**: `psi ∘ cl₀ = cl ∘ phi` (the cycle classes; from `clFam_lift`, `delta_pull`, `pullH_comp`,
  `xbarIso_fst`);
* **`psi_gal`**: `psi ∘ gal₀ (autLow σ) = gal σ ∘ psi` (the Galois actions; from `pullH_muMap_lift`,
  `pullH_comp_mu`, `xbarIso_conj`);
* **`integral_lift`**, **`rational_lift`**: reader B's two claims at `(k₀, X₀, f₀, k₀̄)` (universe 0) imply them at
  `(k, X, f, K)` (universe `u`), by `TateClaimTransport.integral_iff`, `rational_iff` with `β = autE⁻¹`.
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivTateBAssembly

noncomputable section

attribute [local instance] UnivGmLift.additive_liftSh UnivGmLift.preservesFiniteLimits_liftSh
  UnivGmLift.preservesFiniteColimits_liftSh

/-- `hGm` as an additive equivalence: `Hⁿ(X, 𝔾_m) ≃+ Hⁿ(L X, 𝔾_m)`. -/
def hGmEquiv (X₀ : Scheme.{v}) (n : ℕ) : ReaderTateB.Hn X₀ (ReaderTateB.Gm X₀) n ≃+
    ReaderTateB.Hn (schemeLift.{w, v}.obj X₀) (ReaderTateB.Gm (schemeLift.{w, v}.obj X₀)) n :=
  ((UnivEtaleSheaf.extEquivLift.{w, v} X₀ _ _ n).trans
    (UnivTlLift.precompIso (UnivKappaLift.ell.{w, v} X₀).symm n)).trans
      (UnivTlLift.postcompIso (UnivGmEll.eGm.{w, v} X₀) n)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done hGmEquiv"

theorem hGmEquiv_apply (X₀ : Scheme.{v}) (n : ℕ) (x : ReaderTateB.Hn X₀ (ReaderTateB.Gm X₀) n) :
    hGmEquiv.{w, v} X₀ n x = UnivPicLift.hGm.{w, v} X₀ n x := rfl

/-! ## Cycle classes along a morphism (general, any universe) -/

section ClFam

variable {Y Y' X' : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime]

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done hGmEquiv_apply"

/-- Pulling the levels of reader B's cycle class back along `e` is the cycle class along `e ≫ g`. -/
theorem clFam_pull (e : Y ⟶ Y') (g : Y' ⟶ X') (hS : ∀ n, (ReaderTateB.kummer Y' (ℓ ^ n)).ShortExact)
    (hT : ∀ n, (ReaderTateB.kummer Y (ℓ ^ n)).ShortExact) (x : ReaderTateB.Pic X') (n : ℕ) :
    ReaderTateB.pullH e (ReaderTateB.muMap e (ℓ ^ n)) 2 (UnivClLift.clFam ℓ g hS x n) =
      UnivClLift.clFam ℓ (e ≫ g) hT x n := by
  change ReaderTateB.pullH e (ReaderTateB.muMap e (ℓ ^ n)) (1 + 1)
      ((ReaderTateB.pullH g (ReaderTateB.gmMap g) 1 x).comp (hS n).extClass rfl) =
    (ReaderTateB.pullH (e ≫ g) (ReaderTateB.gmMap (e ≫ g)) 1 x).comp (hT n).extClass rfl
  rw [UnivTateBDeltaPull.delta_pull e (ℓ ^ n) (hS n) (hT n) 1, UnivTateBInv.pullH_comp]

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done clFam_pull"

/-- The cycle class along `a ≫ b` is the cycle class along `a` of the pullback along `b`. -/
theorem clFam_comp (a : Y ⟶ Y') (b : Y' ⟶ X') (hT : ∀ n, (ReaderTateB.kummer Y (ℓ ^ n)).ShortExact)
    (x : ReaderTateB.Pic X') (n : ℕ) :
    UnivClLift.clFam ℓ (a ≫ b) hT x n =
      UnivClLift.clFam ℓ a hT (ReaderTateB.pullH b (ReaderTateB.gmMap b) 1 x) n := by
  change (ReaderTateB.pullH (a ≫ b) (ReaderTateB.gmMap (a ≫ b)) 1 x).comp (hT n).extClass rfl =
    (ReaderTateB.pullH a (ReaderTateB.gmMap a) 1 (ReaderTateB.pullH b (ReaderTateB.gmMap b) 1 x)).comp
      (hT n).extClass rfl
  rw [UnivTateBInv.pullH_comp]

end ClFam

/-! ## Over variable schemes: the composite on `Tl`, Kummer exactness, the two squares

Every statement about reader B's objects is proved here over VARIABLE schemes and only instantiated below: the same
composite written directly at `Xbar f₀ k₀̄` and `xbarIso` (`(tlEquiv _ ℓ).trans (tlIso xbarIso ℓ)`) was killed for
memory (8 GB) in the KERNEL (it elaborates and passes with `debug.skipKernelTC`; over variables and instantiated it
passes at once: `bisect/T2.lean`). -/

section Gen

variable (ℓ : ℕ) [Fact ℓ.Prime] (Y₀ : Scheme.{0}) {Y : Scheme.{u}} (e : Y ≅ schemeLift.{u, 0}.obj Y₀)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done clFam_comp"

/-- `Tl Y₀ ≃ₗ[ℤ_ℓ] Tl Y` for `e : Y ≅ L Y₀`: `tlEquiv`, then `tlIso e`. -/
def tlLiftIso : ReaderTateB.Tl Y₀ ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl Y ℓ :=
  (UnivTlLift.tlEquiv.{u, 0} Y₀ ℓ).trans (UnivTateBIsoH.tlIso e ℓ)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done tlLiftIso"

theorem tlLiftIso_apply (a : ReaderTateB.Tl Y₀ ℓ) (n : ℕ) :
    (tlLiftIso ℓ Y₀ e a : ∀ n, ReaderTateB.H2 Y ℓ n) n =
      ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2
        (UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2 ((a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) n)) :=
  (UnivTateBIsoH.tlIso_apply e ℓ _ n).trans (congrArg _ (UnivTlLift.tlEquiv_apply.{u, 0} Y₀ ℓ a n))

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done tlLiftIso_apply"

/-- The Kummer sequences on `L Y₀` are exact when `Y ≅ L Y₀` lies over a field in which `N ≠ 0`. -/
theorem kummer_of_iso (K : Type u) [Field K] (s : Y ⟶ Spec (.of K)) (N : ℕ) (hN : (N : K) ≠ 0) :
    (ReaderTateB.kummer (schemeLift.{u, 0}.obj Y₀) N).ShortExact :=
  ReaderTateB.kummer_shortExact _ K (e.inv ≫ s) N hN

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done kummer_of_iso"

/-- **The cycle-class square over variables**: along `e : Y ≅ L Y₀` and `eX : L X₀ ≅ X` with
`e ≫ L g₀ = g ≫ eX⁻¹`, the lifted and pulled-back levels of the cycle class along `g₀` are those along `g` of the
lifted and pulled-back class. -/
theorem cl_square {X₀ : Scheme.{0}} {X : Scheme.{u}} (eX : schemeLift.{u, 0}.obj X₀ ≅ X) (g₀ : Y₀ ⟶ X₀) (g : Y ⟶ X)
    (hfst : e.hom ≫ schemeLift.{u, 0}.map g₀ = g ≫ eX.inv)
    (hS₀ : ∀ n, (ReaderTateB.kummer Y₀ (ℓ ^ n)).ShortExact)
    (hSL : ∀ n, (ReaderTateB.kummer (schemeLift.{u, 0}.obj Y₀) (ℓ ^ n)).ShortExact)
    (hT : ∀ n, (ReaderTateB.kummer Y (ℓ ^ n)).ShortExact) (x : ReaderTateB.Pic X₀) (n : ℕ) :
    ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2
        (UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2 (UnivClLift.clFam ℓ g₀ hS₀ x n)) =
      UnivClLift.clFam ℓ g hT
        (ReaderTateB.pullH eX.inv (ReaderTateB.gmMap eX.inv) 1 (UnivPicLift.hGm.{u, 0} X₀ 1 x)) n := by
  have h1 : UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2 (UnivClLift.clFam ℓ g₀ hS₀ x n) =
      UnivClLift.clFam ℓ (schemeLift.{u, 0}.map g₀) hSL (UnivPicLift.hGm.{u, 0} X₀ 1 x) n :=
    congrFun (UnivClLift.clFam_lift.{u, 0} ℓ g₀ hS₀ hSL x) n
  rw [h1, clFam_pull ℓ _ _ _ hT]
  refine (congrArg (fun g' => UnivClLift.clFam ℓ g' hT (UnivPicLift.hGm.{u, 0} X₀ 1 x) n) hfst).trans ?_
  exact clFam_comp ℓ g eX.inv hT _ n

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done cl_square"

/-- **The Galois square over variables**: along `e : Y ≅ L Y₀` with `e ≫ L c₀ = c ≫ e`. -/
theorem gal_square (c₀ : Y₀ ⟶ Y₀) (c : Y ⟶ Y) (hc : e.hom ≫ schemeLift.{u, 0}.map c₀ = c ≫ e.hom)
    (a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) (n : ℕ) :
    ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2
        (UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2 (UnivClLift.galFam ℓ c₀ a n)) =
      UnivClLift.galFam ℓ c (fun n => ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2
        (UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2 (a n))) n := by
  change ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2 (UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2
      (ReaderTateB.pullH c₀ (ReaderTateB.muMap c₀ (ℓ ^ n)) 2 (a n))) =
    ReaderTateB.pullH c (ReaderTateB.muMap c (ℓ ^ n)) 2 (ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2
      (UnivPicLift.hMu.{u, 0} Y₀ (ℓ ^ n) 2 (a n)))
  rw [UnivPicLift.pullH_muMap_lift.{u, 0} c₀ (ℓ ^ n) 2 (a n), UnivTateBInv.pullH_comp_mu, hc,
    ← UnivTateBInv.pullH_comp_mu]

end Gen

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done gal_square"

/-- Reader B's Galois action on `Tl`, as a family: `galPi` (by definition). -/
theorem gal_val {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : K ≃ₐ[k] K) (a : ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) :
    (ReaderTateB.gal f K ℓ σ a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f K) ℓ n) =
      ReaderTateB.galPi f K ℓ σ (a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f K) ℓ n) := rfl

/-! ## The lowering data and the three identifications (instances of the above) -/

variable {k₀ : Type} [Field k₀] {k : Type u} [Field k] (c : k₀ ≃+* k)
  {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (eX : schemeLift.{u, 0}.obj X₀ ≅ X)
  (h : schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (specLiftIso.{u, 0} c).hom)
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  (ℓ : ℕ) [Fact ℓ.Prime]

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done gal_val"

/-- **`Pic X₀ ≃+ Pic X`**: along the lift (`hGmEquiv`), then reader B's pullback along `eX⁻¹`. -/
def phi : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X :=
  (hGmEquiv.{u, 0} X₀ 1).trans (UnivTateBIsoH.pullHIso eX.symm 1)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done phi"

theorem phi_apply (x : ReaderTateB.Pic X₀) :
    phi eX x = ReaderTateB.pullH eX.inv (ReaderTateB.gmMap eX.inv) 1 (UnivPicLift.hGm.{u, 0} X₀ 1 x) := rfl

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done phi_apply"

/-- **`Tl (X₀,k₀̄) ≃ₗ[ℤ_ℓ] Tl (X_K)`**: `tlLiftIso` at `xbarIso`. -/
def psi : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ :=
  tlLiftIso ℓ (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (UnivXbarLift.xbarIso c f₀ f eX h K)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psi"

theorem psi_apply (a : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ) (n : ℕ) :
    (psi c f₀ f eX h K ℓ a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f K) ℓ n) n =
      ReaderTateB.pullH (UnivXbarLift.xbarIso c f₀ f eX h K).hom
        (ReaderTateB.muMap (UnivXbarLift.xbarIso c f₀ f eX h K).hom (ℓ ^ n)) 2
        (UnivPicLift.hMu.{u, 0} (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (ℓ ^ n) 2
          ((a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ n) n)) :=
  tlLiftIso_apply ℓ (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (UnivXbarLift.xbarIso c f₀ f eX h K) a n

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psi_apply"

theorem psi_val (a : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ) :
    (psi c f₀ f eX h K ℓ a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f K) ℓ n) = fun n =>
      ReaderTateB.pullH (UnivXbarLift.xbarIso c f₀ f eX h K).hom
        (ReaderTateB.muMap (UnivXbarLift.xbarIso c f₀ f eX h K).hom (ℓ ^ n)) 2
        (UnivPicLift.hMu.{u, 0} (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (ℓ ^ n) 2
          ((a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ n) n)) :=
  funext (psi_apply c f₀ f eX h K ℓ a)

variable (hℓ : (ℓ : k) ≠ 0)

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psi_val"

include c hℓ in
theorem hℓ₀ : (ℓ : k₀) ≠ 0 := fun h0 => hℓ (by rw [← map_natCast c, h0, map_zero])

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done hℓ₀"

include hℓ in
theorem hℓK (n : ℕ) : ((ℓ ^ n : ℕ) : K) ≠ 0 := by
  rw [Nat.cast_pow]
  refine pow_ne_zero _ ?_
  rw [← map_natCast (algebraMap k K)]
  exact (map_ne_zero _).2 hℓ

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done hℓK"

/-- **`psi` intertwines the cycle classes**: `psi (cl₀ x) = cl (phi x)`. -/
theorem psi_cl (x : ReaderTateB.Pic X₀) :
    psi c f₀ f eX h K ℓ (ReaderTateB.cl f₀ (AlgebraicClosure k₀) ℓ (hℓ₀ c ℓ hℓ) x) =
      ReaderTateB.cl f K ℓ hℓ (phi eX x) := by
  apply Subtype.ext
  funext n
  rw [psi_apply, ← UnivClLift.clFam_eq_cl, ← UnivClLift.clFam_eq_cl, phi_apply]
  exact cl_square ℓ (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (UnivXbarLift.xbarIso c f₀ f eX h K) eX _ _ (UnivXbarLift.xbarIso_fst c f₀ f eX h K) _
    (fun n => kummer_of_iso (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (UnivXbarLift.xbarIso c f₀ f eX h K) K
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) _ (hℓK K ℓ hℓ n)) _ x n

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psi_cl"

/-- **`psi` intertwines the Galois actions**: `psi (gal₀ (autLow σ) a) = gal σ (psi a)`. -/
theorem psi_gal (σ : K ≃ₐ[k] K) (a : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ) :
    psi c f₀ f eX h K ℓ (ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ (UnivAlgClosureLower.autLow c K σ) a) =
      ReaderTateB.gal f K ℓ σ (psi c f₀ f eX h K ℓ a) := by
  apply Subtype.ext
  funext n
  rw [psi_apply, gal_val, gal_val, ← UnivClLift.galFam_eq_galPi, ← UnivClLift.galFam_eq_galPi, psi_val]
  exact gal_square ℓ (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) (UnivXbarLift.xbarIso c f₀ f eX h K) _ _ (UnivXbarLift.xbarIso_conj c f₀ f eX h K σ) _ n

/-! ## The two claims move from universe 0 to universe `u` -/

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psi_gal"

/-- **Reader B's two claims move along `(Φ, Ψ, β)`, over variable surfaces and fields**
(`TateClaimTransport.integral_iff`, `rational_iff` in reader B's own terms). Stated over variables because the same
step written at `AlgebraicClosure k₀` and `xbarIso` (`integral_lift` below, as first written) was killed for memory
(8 GB): the identification of reader B's `clZ`, `clQ` with the general ones is a definitional check across modules. -/
theorem integral_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀) = {a | ∀ τ : K₀ ≃ₐ[k₀] K₀, ReaderTateB.gal f₀ K₀ ℓ τ a = a}) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} :=
  (TateClaimTransport.integral_iff (R := ℤ_[ℓ]) (g := fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (g' := fun σ => ReaderTateB.gal f K ℓ σ) Φ Ψ β hcl hg).1 h₀

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done integral_transport"

theorem rational_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀) =
      {v | ∀ τ : K₀ ≃ₐ[k₀] K₀, (ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} :=
  (TateClaimTransport.rational_iff (R := ℤ_[ℓ]) (S := ℚ_[ℓ]) (g := fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (g' := fun σ => ReaderTateB.gal f K ℓ σ) Φ Ψ β hcl hg).1 h₀

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done rational_transport"

include c f₀ f eX h K in
/-- `psi_gal` in the form the transport takes (`β = autE⁻¹`). -/
theorem psi_gal' (τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀)
    (a : ReaderTateB.Tl (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) ℓ) :
    psi c f₀ f eX h K ℓ (ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ a) =
      ReaderTateB.gal f K ℓ ((UnivAlgClosureLower.autE c K).symm.toEquiv τ) (psi c f₀ f eX h K ℓ a) := by
  have := psi_gal c f₀ f eX h K ℓ ((UnivAlgClosureLower.autE c K).symm τ) a
  rw [show UnivAlgClosureLower.autLow c K ((UnivAlgClosureLower.autE c K).symm τ) = τ from
    (UnivAlgClosureLower.autE c K).apply_symm_apply τ] at this
  exact this

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done psi_gal'"

include eX h in
/-- **Reader B's integral claim at `(k₀, X₀, f₀, k₀̄)` gives it at `(k, X, f, K)`.** -/
theorem integral_lift
    (h₀ : Set.range (ReaderTateB.clZ f₀ (AlgebraicClosure k₀) ℓ (hℓ₀ c ℓ hℓ)) =
      {a | ∀ τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀, ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ a = a}) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} :=
  integral_transport f₀ (AlgebraicClosure k₀) f K ℓ (hℓ₀ c ℓ hℓ) hℓ (phi eX) (psi c f₀ f eX h K ℓ)
    (UnivAlgClosureLower.autE c K).symm.toEquiv (psi_cl c f₀ f eX h K ℓ hℓ) (psi_gal' c f₀ f eX h K ℓ) h₀

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done integral_lift"

include eX h in
/-- **Reader B's rational claim at `(k₀, X₀, f₀, k₀̄)` gives it at `(k, X, f, K)`.** -/
theorem rational_lift
    (h₀ : Set.range (ReaderTateB.clQ f₀ (AlgebraicClosure k₀) ℓ (hℓ₀ c ℓ hℓ)) =
      {v | ∀ τ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀,
        (ReaderTateB.gal f₀ (AlgebraicClosure k₀) ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} :=
  rational_transport f₀ (AlgebraicClosure k₀) f K ℓ (hℓ₀ c ℓ hℓ) hℓ (phi eX) (psi c f₀ f eX h K ℓ)
    (UnivAlgClosureLower.autE c K).symm.toEquiv (psi_cl c f₀ f eX h K ℓ hℓ) (psi_gal' c f₀ f eX h K ℓ) h₀

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "done all"

end

end UnivTateBAssembly

#print axioms UnivTateBAssembly.psi_cl
#print axioms UnivTateBAssembly.psi_gal
#print axioms UnivTateBAssembly.integral_lift
#print axioms UnivTateBAssembly.rational_lift
