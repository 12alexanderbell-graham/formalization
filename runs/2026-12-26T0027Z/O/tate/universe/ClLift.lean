import Closure.UnivTlLift

/-!
# Reader B's cycle classes and Galois action along the universe lift, for any morphism (run 2026-12-26T0027Z)

Piece (u4)(b) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Reader B's `cl` is, level by level,
`x ↦ (pullH g (gmMap g) 1 x).comp (kummer n).extClass` for `g = pullback.fst : Xbar f K ⟶ X`, and its `galLevel` is
`pullH c (muMap c ℓⁿ) 2` for `c = conj σ`. Both are stated here for ANY `g : Y₀ ⟶ X₀`, `c : Y₀ ⟶ Y₀` (with any proofs
of the exactness of the Kummer sequences), so that the identification of `Xbar` along the lift is a separate step:

* `clFam g hS`: the levels of reader B's `cl` along `g`; `clFam_eq_cl`: at `g = pullback.fst` it is reader B's `cl`
  (`rfl`);
* **`clFam_lift`**: `piEquiv` (levelwise `hMu`) of `clFam g hS x` is `clFam (L g) hS' (hGm x)`;
* `galFam c`: the levels of reader B's `galPi` along `c`; `galFam_eq_galPi` (`rfl`);
* **`galFam_lift`**: `piEquiv (galFam c a) = galFam (L c) (piEquiv a)`;
* the `Tl`-valued forms follow through `UnivTlLift.tlEquiv` once it compiles (`TlEquiv.lean` of this run: its
  kernel check was killed for memory, see the run record).
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivClLift

noncomputable section

variable {Y₀ X₀ : Scheme.{v}} (ℓ : ℕ) [Fact ℓ.Prime]

/-- The levels of reader B's cycle class along `g`. -/
def clFam (g : Y₀ ⟶ X₀) (hS : ∀ n, (ReaderTateB.kummer Y₀ (ℓ ^ n)).ShortExact)
    (x : ReaderTateB.Pic X₀) : ∀ n, ReaderTateB.H2 Y₀ ℓ n :=
  fun n => (ReaderTateB.pullH g (ReaderTateB.gmMap g) 1 x).comp (hS n).extClass rfl

/-- At `g = pullback.fst`, `clFam` is reader B's `cl`. -/
theorem clFam_eq_cl {k K : Type v} [Field k] [Field K] [Algebra k K] (f : X₀ ⟶ Spec (.of k))
    (hℓ : (ℓ : k) ≠ 0) (x : ReaderTateB.Pic X₀) :
    clFam ℓ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (fun n => ReaderTateB.kummerBar f K ℓ hℓ n) x =
      (ReaderTateB.cl f K ℓ hℓ x : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f K) ℓ n) := rfl

/-- **Reader B's cycle class along the universe lift, for any `g`.** -/
theorem clFam_lift (g : Y₀ ⟶ X₀) (hS : ∀ n, (ReaderTateB.kummer Y₀ (ℓ ^ n)).ShortExact)
    (hS' : ∀ n, (ReaderTateB.kummer (schemeLift.{w, v}.obj Y₀) (ℓ ^ n)).ShortExact) (x : ReaderTateB.Pic X₀) :
    UnivTlLift.piEquiv.{w, v} Y₀ ℓ (clFam ℓ g hS x) =
      clFam ℓ (schemeLift.{w, v}.map g) hS' (UnivPicLift.hGm.{w, v} X₀ 1 x) := by
  funext n
  change UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 ((ReaderTateB.pullH g (ReaderTateB.gmMap g) 1 x).comp (hS n).extClass rfl) =
    (ReaderTateB.pullH (schemeLift.{w, v}.map g) (ReaderTateB.gmMap (schemeLift.{w, v}.map g)) 1
      (UnivPicLift.hGm.{w, v} X₀ 1 x)).comp (hS' n).extClass rfl
  exact (UnivPicLift.extClass_lift.{w, v} Y₀ (ℓ ^ n) (hS n) (hS' n)
    (ReaderTateB.pullH g (ReaderTateB.gmMap g) 1 x)).trans
      (congrArg (fun y => y.comp (hS' n).extClass rfl) (UnivPicLift.pullH_gmMap_lift.{w, v} g 1 x))

/-- The levels of reader B's Galois action along an endomorphism `c`. -/
def galFam (c : Y₀ ⟶ Y₀) (a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) : ∀ n, ReaderTateB.H2 Y₀ ℓ n :=
  fun n => ReaderTateB.pullH c (ReaderTateB.muMap c (ℓ ^ n)) 2 (a n)

theorem galFam_eq_galPi {k K : Type v} [Field k] [Field K] [Algebra k K] (f : X₀ ⟶ Spec (.of k))
    (σ : K ≃ₐ[k] K) (a : ∀ n, ReaderTateB.H2 (ReaderTateB.Xbar f K) ℓ n) :
    galFam ℓ (ReaderTateB.conj f K σ) a = ReaderTateB.galPi f K ℓ σ a := rfl

/-- **Reader B's Galois action along the universe lift, for any endomorphism `c`.** -/
theorem galFam_lift (c : Y₀ ⟶ Y₀) (a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) :
    UnivTlLift.piEquiv.{w, v} Y₀ ℓ (galFam ℓ c a) =
      galFam ℓ (schemeLift.{w, v}.map c) (UnivTlLift.piEquiv.{w, v} Y₀ ℓ a) := by
  funext n
  exact UnivPicLift.pullH_muMap_lift.{w, v} c (ℓ ^ n) 2 (a n)

end

end UnivClLift
