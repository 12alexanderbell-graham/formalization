import Closure.ShaFinH1
import Closure.ShaDecC
import Closure.DecConj

/-!
# O176 ShaFiniteness, reader C: the frozen statement transported to reader C's terms (run 2026-12-23T0227Z)

Same piece (T3) as `Closure.ShaTransA`, for reader C (Haiku, `runs/2026-12-23T0027Z/O/sha/C/reading.lean`): reader C's
`H¹` is a `Quotient` of cocycles with open fibres, the real embedding `ℚ̄ → ℝ̄` is an instance argument of the claim,
and at every prime the condition is required for EVERY embedding `ℚ̄ → ℚ̄_p`. `DecConj` shows the embedding does not
matter, so `Ψ` maps the frozen statement's Sha (crossed form) onto reader C's `ShaDec W` for every choice; with
`Closure.ShaDecC` this gives reader C's claim from OpenAI's theorem and the named bridge `LocalInj` only.
-/

namespace ShaTransC
open ReaderShaC WeierstrassCurve NumberField IsDedekindDomain Field
open scoped Classical
noncomputable section

variable (W : WeierstrassCurve ℚ)

/-- The frozen Galois module of reader C's curve. -/
abbrev A : TopRep ℤ (absoluteGaloisGroup ℚ) := (W.toAffine).galoisRepresentation

lemma rho_eq (σ : absoluteGaloisGroup ℚ) (P : A W) : (A W).ρ σ P = (galAct W σ P : Pts W ℚ) := rfl

lemma galAct_mul (g h : absoluteGaloisGroup ℚ) (m : Pts W ℚ) : galAct W (g * h) m = galAct W g (galAct W h m) := by
  show (A W).ρ (g * h) m = (A W).ρ g ((A W).ρ h m)
  rw [map_mul]; rfl

lemma galAct_one (m : Pts W ℚ) : galAct W (1 : absoluteGaloisGroup ℚ) m = m := by
  show (A W).ρ 1 m = m
  rw [map_one]; rfl

lemma ratCompat {X Y : Type*} [Field X] [Field Y] (fX : ℚ →+* X) [Algebra ℚ Y]
    (e : X ≃+* Y) (k : ℚ) : e (fX k) = algebraMap ℚ Y k :=
  RingHom.congr_fun (Subsingleton.elim (e.toRingHom.comp fX) (algebraMap ℚ Y)) k

/-- The frozen local condition along `map f₁` on a field isomorphic to `L` is reader C's `DecTriv` at `L`, for the
embedding given by the instances (any one). -/
lemma loc_iff_dec {L₁ : Type} [Field L₁] (f₁ : ℚ →+* L₁) (L : Type) [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)] [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    (e : L₁ ≃+* L) (c : Z1 W) :
    (∃ Q, ∀ σ : absoluteGaloisGroup L₁, c.1 (absoluteGaloisGroup.map f₁ σ) =
      galAct W (absoluteGaloisGroup.map f₁ σ) Q - Q) ↔ DecTriv (L := L) W c.1 :=
  DecConj.locTriv_map_iff f₁ L e (ratCompat f₁ e) (galAct W) (galAct_mul W) (galAct_one W) c.2.1

/-- A crossed homomorphism of the frozen statement is a cocycle of reader C. -/
def toZ1 (c : C(absoluteGaloisGroup ℚ, A W)) (hc : ShaH1.IsCrossed c) : Z1 W :=
  ⟨fun σ => (c σ : Pts W ℚ), fun σ τ => hc σ τ, fun P => by
    haveI : DiscreteTopology (A W) := ⟨rfl⟩
    exact (isOpen_discrete ({P} : Set (A W))).preimage c.continuous⟩

/-- One embedding `ℚ̄ → ℚ̄_p` with its tower (Mathlib's `IsAlgClosed.lift`, as inside `absoluteGaloisGroup.map`). -/
noncomputable abbrev liftAlg (L : Type) [Field L] [Algebra ℚ L] : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L) :=
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L).toAlgebra

lemma locTriv_iff [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    (c : C(absoluteGaloisGroup ℚ, A W)) (hc : ShaH1.IsCrossed c) :
    (ShaH1.LocTrivAt (fun v : InfinitePlace ℚ => v.Completion) (A W) c ∧
      ShaH1.LocTrivAt (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (A W) c) ↔
    (DecTriv (L := ℝ) W (toZ1 W c hc).1 ∧
      ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
        [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))],
        DecTriv (L := Padic p) W (toZ1 W c hc).1) := by
  have key : ∀ {L₁ : Type} [Field L₁] (f₁ : ℚ →+* L₁),
      (∃ P : A W, ∀ g, c (absoluteGaloisGroup.map f₁ g) = (A W).ρ (absoluteGaloisGroup.map f₁ g) P - P) ↔
      (∃ Q, ∀ σ : absoluteGaloisGroup L₁, (toZ1 W c hc).1 (absoluteGaloisGroup.map f₁ σ) =
        galAct W (absoluteGaloisGroup.map f₁ σ) Q - Q) := fun _ => Iff.rfl
  constructor
  · rintro ⟨hinf, hfin⟩
    refine ⟨(loc_iff_dec W _ ℝ
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) _).1
      ((key _).1 (hinf Rat.infinitePlace)), fun p hp _ _ => ?_⟩
    let q : Nat.Primes := ⟨p, hp.out⟩
    exact (loc_iff_dec W _ (Padic p) (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm.toRingEquiv _).1
      ((key _).1 (hfin _))
  · rintro ⟨hR, hp⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain rfl : v = Rat.infinitePlace := Subsingleton.elim _ _
      exact (key _).2 ((loc_iff_dec W _ ℝ
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) _).2 hR)
    · let q := Rat.HeightOneSpectrum.primesEquiv v
      haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
      letI := liftAlg (Padic q)
      exact (key _).2 ((loc_iff_dec W _ (Padic q)
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv _).2 (hp q))

/-- The frozen statement's Sha (crossed form) to reader C's `H¹(ℚ, E)`. -/
def Ψ : ShaH1.NFCrossedSha ℚ (A W) → H1 W :=
  Quotient.lift (fun a => (Quotient.mk (cocycleSetoid W) (toZ1 W a.1 a.2.1) : H1 W)) (by
    rintro a b ⟨P, hP⟩
    apply Quotient.sound
    refine ⟨-P, fun σ => ?_⟩
    have h : ∀ x y Q : Pts W ℚ, x - y = galAct W σ Q - Q → y = x + (galAct W σ (-Q) - -Q) := fun x y Q hxy => by
      rw [map_neg, show galAct W σ Q = x - y + Q by rw [hxy]; abel]; abel
    exact h _ _ P (hP σ))

/-- Its range contains reader C's `ShaDec W`, for every real embedding. -/
lemma shaDec_subset_range [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)] : ShaDec W ⊆ Set.range (Ψ W) := by
  rintro x ⟨c0, rfl, hR, hp⟩
  haveI : DiscreteTopology (A W) := ⟨rfl⟩
  let f : absoluteGaloisGroup ℚ → A W := c0.1
  let c : C(absoluteGaloisGroup ℚ, A W) := ⟨f, continuous_def.2 fun s _ => by
    rw [← Set.biUnion_preimage_singleton f s]
    exact isOpen_biUnion fun P _ => c0.2.2 P⟩
  have hc : ShaH1.IsCrossed c := fun σ τ => c0.2.1 σ τ
  have hL := (locTriv_iff W c hc).2 ⟨hR, hp⟩
  exact ⟨Quotient.mk _ ⟨c, hc, hL⟩, rfl⟩

/-- **Statement level**: finiteness of the frozen Sha (crossed form) gives finiteness of reader C's `ShaDec`, for every
real embedding. -/
theorem shaDec_finite_of_crossed
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite (ShaH1.NFCrossedSha ℚ E.galoisRepresentation)) :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], (ShaDec W).Finite := fun W _ _ _ => by
  haveI := h W.toAffine
  exact (Set.finite_range (Ψ W)).subset (shaDec_subset_range W)

/-- **Reader C from the frozen statement** and the named bridge `LocalInj` (at ℝ and every `ℚ_[p]`, every embedding). -/
theorem readerC_of_frozen
    (hR : ∀ [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], LocalInj ℝ)
    (hp : ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))], LocalInj (Padic p))
    (hF : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite ↥E.tateShafarevich) :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], (Sha W).Finite :=
  sha_finite_of_shaDec hR hp (shaDec_finite_of_crossed fun E _ =>
    (ShaH1.nfShaEquiv ℚ E.galoisRepresentation).finite_iff.1 (hF E))

/-- **Reader C, closed from OpenAI's theorem, conditional on `LocalInj` only.** -/
theorem readerC_of_localInj
    (hR : ∀ [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], LocalInj ℝ)
    (hp : ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))], LocalInj (Padic p)) :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], (Sha W).Finite :=
  sha_finite_of_shaDec hR hp (shaDec_finite_of_crossed closure_shaFin_textbook)

end
end ShaTransC

#print axioms ShaTransC.shaDec_finite_of_crossed
#print axioms ShaTransC.readerC_of_frozen
#print axioms ShaTransC.readerC_of_localInj
