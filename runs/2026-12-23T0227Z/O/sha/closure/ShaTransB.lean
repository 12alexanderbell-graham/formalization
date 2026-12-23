import Closure.ShaFinH1
import Closure.ShaDecB
import Closure.DecConj

/-!
# O176 ShaFiniteness, reader B: the frozen statement transported to reader B's terms (run 2026-12-23T0227Z)

Same piece (T3) as `Closure.ShaTransA`, for reader B (Sonnet, `runs/2026-12-23T0027Z/O/sha/B/reading.lean`): reader B's
`H¹` is a `Quot` of locally constant cocycles, its `Sha`/`ShaDec` are subtypes, primes are `(p : ℕ) [Fact p.Prime]`.
`Ψ` sends the frozen statement's Sha (crossed form) onto reader B's `ShaDec E`; with `Closure.ShaDecB` this gives
reader B's claim from OpenAI's theorem and the named bridge `LocalInj` only.
-/

namespace ShaTransB
open ReaderShaB WeierstrassCurve NumberField IsDedekindDomain Field
open scoped Classical
noncomputable section

variable (E : WeierstrassCurve ℚ)

/-- The frozen Galois module of reader B's curve. -/
abbrev A : TopRep ℤ (absoluteGaloisGroup ℚ) := (E.toAffine).galoisRepresentation

/-- Reader B's action on `E(ℚ̄)`, bundled. -/
def ρB (σ : absoluteGaloisGroup ℚ) : Pts E ℚ →+ Pts E ℚ :=
  Affine.Point.map (R := ℚ) (S := ℚ) (W' := E.toAffine) σ.toAlgHom

lemma ρB_apply (σ : absoluteGaloisGroup ℚ) (P : Pts E ℚ) : ρB E σ P = act E ℚ σ P := rfl

lemma rho_eq (σ : absoluteGaloisGroup ℚ) (P : A E) : (A E).ρ σ P = (ρB E σ P : Pts E ℚ) := rfl

lemma ρB_mul (g h : absoluteGaloisGroup ℚ) (m : Pts E ℚ) : ρB E (g * h) m = ρB E g (ρB E h m) := by
  show (A E).ρ (g * h) m = (A E).ρ g ((A E).ρ h m)
  rw [map_mul]; rfl

lemma ρB_one (m : Pts E ℚ) : ρB E 1 m = m := by
  show (A E).ρ 1 m = m
  rw [map_one]; rfl

lemma ratCompat {X Y : Type*} [Field X] [Field Y] (fX : ℚ →+* X) [Algebra ℚ Y]
    (e : X ≃+* Y) (k : ℚ) : e (fX k) = algebraMap ℚ Y k :=
  RingHom.congr_fun (Subsingleton.elim (e.toRingHom.comp fX) (algebraMap ℚ Y)) k

/-- The frozen local condition along `map f₁` on a field isomorphic to `L` is reader B's `DecTriv L`. -/
lemma loc_iff_dec {L₁ : Type} [Field L₁] (f₁ : ℚ →+* L₁) (L : Type) [Field L] [Algebra ℚ L]
    (e : L₁ ≃+* L) (c : Z1 E) :
    (∃ Q, ∀ σ : absoluteGaloisGroup L₁, c.1 (absoluteGaloisGroup.map f₁ σ) =
      ρB E (absoluteGaloisGroup.map f₁ σ) Q - Q) ↔ DecTriv L E c := by
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L) := (emb L).toRingHom.toAlgebra
  exact DecConj.locTriv_map_iff f₁ L e (ratCompat f₁ e) (ρB E) (ρB_mul E) (ρB_one E) c.2.1

/-- A crossed homomorphism of the frozen statement is a cocycle of reader B. -/
def toZ1 (c : C(absoluteGaloisGroup ℚ, A E)) (hc : ShaH1.IsCrossed c) : Z1 E :=
  ⟨fun σ => (c σ : Pts E ℚ), fun σ τ => hc σ τ, by
    haveI : DiscreteTopology (A E) := ⟨rfl⟩
    exact (IsLocallyConstant.iff_continuous (c : absoluteGaloisGroup ℚ → A E)).2 c.continuous⟩

lemma locTriv_iff (c : C(absoluteGaloisGroup ℚ, A E)) (hc : ShaH1.IsCrossed c) :
    (ShaH1.LocTrivAt (fun v : InfinitePlace ℚ => v.Completion) (A E) c ∧
      ShaH1.LocTrivAt (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (A E) c) ↔
    (DecTriv ℝ E (toZ1 E c hc) ∧ ∀ (p : ℕ) [Fact p.Prime], DecTriv ℚ_[p] E (toZ1 E c hc)) := by
  have key : ∀ {L₁ : Type} [Field L₁] (f₁ : ℚ →+* L₁),
      (∃ P : A E, ∀ g, c (absoluteGaloisGroup.map f₁ g) = (A E).ρ (absoluteGaloisGroup.map f₁ g) P - P) ↔
      (∃ Q, ∀ σ : absoluteGaloisGroup L₁, (toZ1 E c hc).1 (absoluteGaloisGroup.map f₁ σ) =
        ρB E (absoluteGaloisGroup.map f₁ σ) Q - Q) := fun _ => Iff.rfl
  constructor
  · rintro ⟨hinf, hfin⟩
    refine ⟨(loc_iff_dec E _ ℝ
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) _).1
      ((key _).1 (hinf Rat.infinitePlace)), fun p hp => ?_⟩
    let q : Nat.Primes := ⟨p, hp.out⟩
    exact (loc_iff_dec E _ ℚ_[p] (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm.toRingEquiv _).1
      ((key _).1 (hfin _))
  · rintro ⟨hR, hp⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain rfl : v = Rat.infinitePlace := Subsingleton.elim _ _
      exact (key _).2 ((loc_iff_dec E _ ℝ
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) _).2 hR)
    · let q := Rat.HeightOneSpectrum.primesEquiv v
      haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
      exact (key _).2 ((loc_iff_dec E _ ℚ_[q]
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv _).2 (hp q))

/-- The frozen statement's Sha (crossed form) to reader B's `H¹(ℚ, E)`. -/
def Ψ : ShaH1.NFCrossedSha ℚ (A E) → H1 E :=
  Quotient.lift (fun a => (Quot.mk _ (toZ1 E a.1 a.2.1) : H1 E)) (by
    rintro a b ⟨P, hP⟩
    apply Quot.sound
    refine ⟨P, fun σ => ?_⟩
    have h : ∀ x y Q : Pts E ℚ, x - y = ρB E σ Q - Q → x = y + (act E ℚ σ Q - Q) := fun x y Q hxy => by
      rw [← ρB_apply, ← hxy]; abel
    exact h _ _ P (hP σ))

/-- Its range contains reader B's `ShaDec E`. -/
lemma shaDec_subset_range (x : ShaDec E) : x.1 ∈ Set.range (Ψ E) := by
  obtain ⟨c0, hc0, hR, hp⟩ := x.2
  haveI : DiscreteTopology (A E) := ⟨rfl⟩
  let c : C(absoluteGaloisGroup ℚ, A E) := ⟨c0.1, (IsLocallyConstant.iff_continuous (Y := A E) c0.1).1 c0.2.2⟩
  have hc : ShaH1.IsCrossed c := fun σ τ => c0.2.1 σ τ
  have he : toZ1 E c hc = c0 := rfl
  have hL := (locTriv_iff E c hc).2 ⟨he ▸ hR, fun p _ => he ▸ hp p⟩
  exact ⟨Quotient.mk _ ⟨c, hc, hL⟩, by rw [← hc0]; exact congrArg (Quot.mk _) he⟩

/-- **Statement level**: finiteness of the frozen Sha (crossed form) gives finiteness of reader B's `ShaDec`. -/
theorem shaDec_finite_of_crossed
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite (ShaH1.NFCrossedSha ℚ E.galoisRepresentation)) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (ShaDec E) := fun E _ => by
  haveI := h E.toAffine
  haveI : Finite (Set.range (Ψ E)) := Set.finite_range (Ψ E)
  exact Finite.of_injective (fun x : ShaDec E => (⟨x.1, shaDec_subset_range E x⟩ : Set.range (Ψ E)))
    (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :))

/-- **Reader B from the frozen statement** and the named bridge `LocalInj` (at ℝ and every `ℚ_[p]`). -/
theorem readerB_of_frozen (hR : LocalInj ℝ) (hp : ∀ (p : ℕ) [Fact p.Prime], LocalInj ℚ_[p])
    (hF : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite ↥E.tateShafarevich) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (Sha E) :=
  sha_finite_of_shaDec hR hp (shaDec_finite_of_crossed fun E _ =>
    (ShaH1.nfShaEquiv ℚ E.galoisRepresentation).finite_iff.1 (hF E))

/-- **Reader B, closed from OpenAI's theorem, conditional on `LocalInj` only.** -/
theorem readerB_of_localInj (hR : LocalInj ℝ) (hp : ∀ (p : ℕ) [Fact p.Prime], LocalInj ℚ_[p]) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite (Sha E) :=
  sha_finite_of_shaDec hR hp (shaDec_finite_of_crossed closure_shaFin_textbook)

end
end ShaTransB

#print axioms ShaTransB.shaDec_finite_of_crossed
#print axioms ShaTransB.readerB_of_frozen
#print axioms ShaTransB.readerB_of_localInj
