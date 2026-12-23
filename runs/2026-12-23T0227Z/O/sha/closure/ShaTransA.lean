import Closure.ShaFinH1
import Closure.ShaDecA
import Closure.DecConj

/-!
# O176 ShaFiniteness, reader A: the frozen statement transported to reader A's terms (run 2026-12-23T0227Z)

Piece (T3) of `runs/2026-12-23T0027Z/README.md`. `ShaH1.NFCrossedSha ℚ E.galoisRepresentation` (the frozen statement's
Sha as crossed homomorphisms, `Closure.ShaH1`, run 0827Z; finite by OpenAI's theorem through `Closure.ShaFinH1`) maps
ONTO reader A's `ShaDec E` (`Closure.ShaDecA`: classes of reader A's `H¹(ℚ, E)` whose cocycle is a coboundary of a
point of `E(ℚ̄)` on every decomposition group). The local conditions are matched place by place with
`DecConj.locTriv_map_iff` (the frozen `absoluteGaloisGroup.map` on `InfinitePlace.Completion ℚ` and `adicCompletion ℚ v`
against reader A's `mapOfAlgebra` on `ℝ` and `ℚ_[p]`, through Mathlib's `ringEquivRealOfIsReal` and
`Padic.adicCompletionEquiv`; the embeddings `ℚ̄ → F̄` differ and do not matter). Results:

* `shaDec_finite_of_crossed`: finiteness of the frozen Sha (crossed form) gives finiteness of `ShaDec` (statement level);
* `readerA_of_localInj`: reader A's claim (finiteness of the textbook Ш(E/ℚ)) follows from OpenAI's theorem and the
  named bridge `LocalInj` at ℝ and every `ℚ_[p]`; nothing else is assumed;
* `readerA_of_frozen`: the same from the frozen STATEMENT (as a hypothesis) and `LocalInj`.
-/

namespace ShaTransA
open ReaderShaA WeierstrassCurve NumberField IsDedekindDomain Field
open scoped Classical
noncomputable section

variable (W : WeierstrassCurve ℚ)

/-- The frozen Galois module, written for reader A's curve. -/
abbrev A : TopRep ℤ (absoluteGaloisGroup ℚ) := (W.toAffine).galoisRepresentation

/-- The frozen Galois module's action is reader A's `galAct` (same carrier `E(ℚ̄)`). -/
lemma rho_eq (σ : absoluteGaloisGroup ℚ) (P : A W) :
    (A W).ρ σ P = (galAct W ℚ σ P : Pts W (AlgebraicClosure ℚ)) := by
  show Affine.Point.map _ P = Affine.Point.map _ P
  congr 1

lemma galAct_mul (g h : absoluteGaloisGroup ℚ) (m : Pts W (AlgebraicClosure ℚ)) :
    galAct W ℚ (g * h) m = galAct W ℚ g (galAct W ℚ h m) := by
  show (A W).ρ (g * h) m = (A W).ρ g ((A W).ρ h m)
  rw [map_mul]; rfl

lemma galAct_one (m : Pts W (AlgebraicClosure ℚ)) : galAct W ℚ 1 m = m := by
  show (A W).ρ 1 m = m
  rw [map_one]; rfl

/-- `ℚ`-compatibility of any ring isomorphism. -/
lemma ratCompat {A B : Type*} [Field A] [Field B] (fA : ℚ →+* A) [Algebra ℚ B]
    (e : A ≃+* B) (k : ℚ) : e (fA k) = algebraMap ℚ B k :=
  RingHom.congr_fun (Subsingleton.elim (e.toRingHom.comp fA) (algebraMap ℚ B)) k

/-- The frozen local condition along `map f₁` on a field isomorphic to `K` is reader A's `DecTriv W K`. -/
lemma loc_iff_dec {L₁ : Type} [Field L₁] (f₁ : ℚ →+* L₁) (K : Type) [Field K] [Algebra ℚ K]
    (e : L₁ ≃+* K) {c : absoluteGaloisGroup ℚ → Pts W (AlgebraicClosure ℚ)}
    (hc : ∀ g h, c (g * h) = c g + galAct W ℚ g (c h)) :
    (∃ Q, ∀ σ : absoluteGaloisGroup L₁, c (absoluteGaloisGroup.map f₁ σ) =
      galAct W ℚ (absoluteGaloisGroup.map f₁ σ) Q - Q) ↔ DecTriv W K c := by
  letI := embAlgebra K
  haveI := tower K
  exact DecConj.locTriv_map_iff f₁ K e (ratCompat f₁ e) (galAct W ℚ) (galAct_mul W) (galAct_one W) hc

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- A crossed homomorphism of the frozen statement is a cocycle of reader A. -/
def toCoc (c : C(absoluteGaloisGroup ℚ, A W)) (hc : ShaH1.IsCrossed c) : cocycles _ _ (galAct W ℚ) :=
  ⟨fun σ => (c σ : Pts W (AlgebraicClosure ℚ)), fun σ τ => by
    exact hc σ τ, c.continuous⟩

/-- The frozen local condition in reader A's terms (both place families). -/
lemma locTriv_iff (c : C(absoluteGaloisGroup ℚ, A W)) (hc : ShaH1.IsCrossed c) :
    (ShaH1.LocTrivAt (fun v : InfinitePlace ℚ => v.Completion) (A W) c ∧
      ShaH1.LocTrivAt (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (A W) c) ↔
    (DecTriv W ℝ (toCoc W c hc).1 ∧ ∀ p : Nat.Primes, DecTriv W ℚ_[p] (toCoc W c hc).1) := by
  have hc' : ∀ g h, (toCoc W c hc).1 (g * h) = (toCoc W c hc).1 g + galAct W ℚ g ((toCoc W c hc).1 h) :=
    (toCoc W c hc).2.1
  have key : ∀ {L₁ : Type} [Field L₁] (f₁ : ℚ →+* L₁),
      (∃ P : A W, ∀ g, c (absoluteGaloisGroup.map f₁ g) = (A W).ρ (absoluteGaloisGroup.map f₁ g) P - P) ↔
      (∃ Q, ∀ σ : absoluteGaloisGroup L₁, (toCoc W c hc).1 (absoluteGaloisGroup.map f₁ σ) =
        galAct W ℚ (absoluteGaloisGroup.map f₁ σ) Q - Q) := by
    intro L₁ _ f₁
    exact Iff.rfl
  constructor
  · rintro ⟨hinf, hfin⟩
    refine ⟨(loc_iff_dec W _ ℝ
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) hc').1
      ((key _).1 (hinf Rat.infinitePlace)), fun p => ?_⟩
    exact (loc_iff_dec W _ ℚ_[p] (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toRingEquiv hc').1
      ((key _).1 (hfin _))
  · rintro ⟨hR, hp⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain rfl : v = Rat.infinitePlace := Subsingleton.elim _ _
      exact (key _).2 ((loc_iff_dec W _ ℝ
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) hc').2 hR)
    · exact (key _).2 ((loc_iff_dec W _ ℚ_[Rat.HeightOneSpectrum.primesEquiv v]
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv hc').2
        (hp (Rat.HeightOneSpectrum.primesEquiv v)))

/-- The map from the frozen statement's Sha (crossed form) to reader A's `H¹(ℚ, E)`. -/
def Ψ : ShaH1.NFCrossedSha ℚ (A W) → H1Gal W ℚ :=
  Quotient.lift (fun a => (QuotientAddGroup.mk (toCoc W a.1 a.2.1) : H1Gal W ℚ)) (by
    rintro a b ⟨P, hP⟩
    apply QuotientAddGroup.eq.2
    rw [AddSubgroup.mem_addSubgroupOf]
    refine ⟨-P, fun σ => ?_⟩
    have h : ∀ x y Q : Pts W (AlgebraicClosure ℚ), x - y = galAct W ℚ σ Q - Q →
        -x + y = galAct W ℚ σ (-Q) - -Q := fun x y Q hxy => by
      rw [map_neg, show -x + y = -(x - y) by abel, hxy]; abel
    exact h _ _ P (hP σ))

/-- Its range contains reader A's `ShaDec E`. -/
lemma shaDec_subset_range : ShaDec W ⊆ Set.range (Ψ W) := by
  rintro x ⟨f, rfl, hR, hp⟩
  let c : C(absoluteGaloisGroup ℚ, A W) := ⟨f.1, f.2.2⟩
  have hc : ShaH1.IsCrossed c := fun σ τ => by
    exact f.2.1 σ τ
  have hL := (locTriv_iff W c hc).2 ⟨hR, hp⟩
  exact ⟨Quotient.mk _ ⟨c, hc, hL⟩, rfl⟩

/-- **Statement level**: finiteness of the frozen Sha (crossed form) for every elliptic curve gives finiteness of
reader A's `ShaDec`. -/
theorem shaDec_finite_of_crossed
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite (ShaH1.NFCrossedSha ℚ E.galoisRepresentation)) :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → (ShaDec E).Finite := fun E hE => by
  haveI := hE
  haveI := h E.toAffine
  exact (Set.finite_range (Ψ E)).subset (shaDec_subset_range E)

/-- **Reader A from the frozen statement**: the frozen statement and the named bridge `LocalInj` (at ℝ and every
`ℚ_[p]`) give reader A's claim, finiteness of the textbook Ш(E/ℚ). -/
theorem readerA_of_frozen (hR : LocalInj ℝ) (hp : ∀ p : Nat.Primes, LocalInj ℚ_[p])
    (hF : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite ↥E.tateShafarevich) :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → Finite (Sha E) :=
  sha_finite_of_shaDec hR hp (shaDec_finite_of_crossed fun E _ =>
    (ShaH1.nfShaEquiv ℚ E.galoisRepresentation).finite_iff.1 (hF E))

/-- **Reader A, closed from OpenAI's theorem, conditional on `LocalInj` only.** -/
theorem readerA_of_localInj (hR : LocalInj ℝ) (hp : ∀ p : Nat.Primes, LocalInj ℚ_[p]) :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → Finite (Sha E) :=
  sha_finite_of_shaDec hR hp (shaDec_finite_of_crossed closure_shaFin_textbook)

end
end ShaTransA

#print axioms ShaTransA.shaDec_finite_of_crossed
#print axioms ShaTransA.readerA_of_frozen
#print axioms ShaTransA.readerA_of_localInj
