import Mathlib
import Readings.ShaC

/-!
# O176 ShaFiniteness, reader C: frozen-shape local condition versus the textbook one (run 2026-12-23T0027Z)

Same piece as `Closure.ShaDecB` for reader C (`runs/2026-12-23T0027Z/O/sha/C/reading.lean`, Haiku). Reader C's `Sha`
asks the textbook local condition (`LocTriv`, a coboundary in `E(L̄)`) at the real place for the embedding given as
instance binders and at every prime for EVERY embedding `ℚ̄ → ℚ̄_p`. `ShaDec` asks the frozen statement's condition
(`DecTriv`: a coboundary of a point of `E(ℚ̄)` on the decomposition group) with the same quantifiers. Proved, Mathlib
only: `ShaDec ⊆ Sha`; with the named bridge `LocalInj` (OPEN, for every embedding) the two are equal. Still open for
this reader besides the bridge: embedding independence (`DecTriv` for one embedding gives it for all; plain
cocycle algebra, `ι' = ι ∘ g`), needed because the frozen statement fixes one embedding (Mathlib's
`IsAlgClosed.lift` inside `absoluteGaloisGroup.map`).
-/

namespace ReaderShaC
open WeierstrassCurve
open scoped Classical
noncomputable section

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

def DecTriv {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    (f : Field.absoluteGaloisGroup ℚ → Pts W ℚ) : Prop :=
  ∃ Q : Pts W ℚ, ∀ g : Field.absoluteGaloisGroup L,
    f (decomp (L := L) g) = galAct W (decomp (L := L) g) Q - Q

lemma decomp_commutes {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure ℚ) :
    algebraMap (AlgebraicClosure ℚ) (AlgebraicClosure L) ((galEquiv (decomp (L := L) g)) x) =
      (galEquiv g) (algebraMap (AlgebraicClosure ℚ) (AlgebraicClosure L) x) :=
  AlgEquiv.restrictNormal_commutes ((galEquiv g).restrictScalars ℚ) (AlgebraicClosure ℚ) x

lemma map_galAct {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    (g : Field.absoluteGaloisGroup L) (Q : Pts W ℚ) :
    Affine.Point.map (W' := W) (IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L))
        (galAct W (decomp (L := L) g) Q) =
      galAct W g (Affine.Point.map (W' := W)
        (IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)) Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · rfl
  · simp only [galAct, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨decomp_commutes g x, decomp_commutes g y⟩

lemma locTriv_of_decTriv {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    (f : Field.absoluteGaloisGroup ℚ → Pts W ℚ) (h : DecTriv (L := L) W f) : LocTriv (L := L) W f := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨_, fun g => by rw [hQ g, map_sub, map_galAct]⟩

/-- **Named bridge (OPEN)** at `L`, for the embedding given by the instances. -/
def LocalInj (L : Type) [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)] : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (f : Z1 W), LocTriv (L := L) W f.1 → DecTriv (L := L) W f.1

def ShaDec
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)] : Set (H1 W) :=
  {c | ∃ f : Z1 W, c = Quotient.mk (cocycleSetoid W) f ∧ DecTriv (L := ℝ) W f.1 ∧
    ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))],
      DecTriv (L := Padic p) W f.1}

lemma shaDec_subset [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)] : ShaDec W ⊆ Sha W := by
  rintro c ⟨f, rfl, hR, hp⟩
  exact ⟨f, rfl, locTriv_of_decTriv W f.1 hR, fun p _ _ _ => locTriv_of_decTriv W f.1 (hp p)⟩

lemma sha_subset [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)] (hR : LocalInj ℝ)
    (hp : ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))], LocalInj (Padic p)) :
    Sha W ⊆ ShaDec W := by
  rintro c ⟨f, rfl, h1, h2⟩
  exact ⟨f, rfl, hR W f h1, fun p _ _ _ => hp p W f (h2 p)⟩

/-- Reader C's claim from the frozen-shape finiteness and the bridge. -/
theorem sha_finite_of_shaDec
    (hR : ∀ [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], LocalInj ℝ)
    (hp : ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))], LocalInj (Padic p))
    (hD : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], (ShaDec W).Finite) :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)], (Sha W).Finite :=
  fun W _ _ _ => (hD W).subset (sha_subset W hR hp)

end
end ReaderShaC

#print axioms ReaderShaC.sha_finite_of_shaDec
