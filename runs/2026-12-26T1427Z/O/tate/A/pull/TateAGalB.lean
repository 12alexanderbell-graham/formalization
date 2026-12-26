import Closure.TateAGmEq
import Closure.TateAGal

/-!
# Reader A's Galois action and cycle class level maps, as reader B's, given the unit equation (run 2026-12-26T1427Z)

Piece (a6) (iii) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind reader A):
`TateAGmEq.psi_pull` at the two morphisms reader A's claims use.

* **`psi_galLvl`**: at `γ = galAut f σ` (whose underlying scheme map is reader B's `conj f K σ`, `TateAGal.galAut_left`),
  reader A's `galLvl` is reader B's `galLevel` under `TateANatB.psi`;
* **`psi_cycleLvl`**: at `γ = proj f K` (reader B's first projection, `TateAGal.proj_left`), reader A's level cycle
  class `cycleLvl` is reader B's `pullH` along the projection of reader B's Kummer class of the transported line
  bundle (`TateANatB.psi_kummer`).

Both assume `TateAPullB.UnitEq` at that morphism (the one equation of a6 still open).
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateAGalB

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ ReaderTateA.SpecK k)
  {K : Type u} [Field K] [Algebra k K] (ℓ : ℕ)

/-- `X_K → Spec k`, reader A's structure map of `XKo f K`. -/
abbrev gK : ReaderTateB.Xbar f K ⟶ ReaderTateA.SpecK k := pullback.fst f (ReaderTateA.specMap K) ≫ f

/-- **Reader A's Galois action on `H²(X_K, μ_{ℓⁿ})` is reader B's `galLevel`**, given the unit equation. -/
theorem psi_galLvl (σ : K ≃ₐ[k] K) (hc : TateAPullB.UnitEq (gK f) (gK f) (ReaderTateA.galAut f σ)) (n : ℕ)
    (x : ReaderTateA.Lvl f ℓ K n) :
    TateANatB.psi (gK f) ℓ n (ReaderTateA.galLvl f ℓ σ n x) =
      ReaderTateB.galLevel f K ℓ σ n (TateANatB.psi (gK f) ℓ n x) := by
  have h := TateAGmEq.psi_pull (gK f) (gK f) (ReaderTateA.galAut f σ) hc ℓ n x
  rw [TateAGal.galAut_left] at h
  exact h

variable {ℓ}

/-- **Reader A's level cycle class is reader B's pullback of reader B's Kummer class**, given the unit equation at
the projection. -/
theorem psi_cycleLvl (hK : ReaderTateA.KummerEpi k ℓ) (K : Type u) [Field K] [Algebra k K]
    (hc : TateAPullB.UnitEq f (gK (K := K) f) (ReaderTateA.proj f K)) (n : ℕ)
    (hB : (ReaderTateB.kummer (ReaderTateA.Xo f).left (ℓ ^ n)).ShortExact)
    (x : ReaderTateA.Pic f) :
    TateANatB.psi (gK (K := K) f) ℓ n (ReaderTateA.cycleLvl f K hK n x) =
      ReaderTateB.pullH (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (ReaderTateB.muMap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (ℓ ^ n)) 2
        ((TateANatB.phi f x).comp hB.extClass rfl) := by
  have h := TateAGmEq.psi_pull f (gK (K := K) f) (ReaderTateA.proj f K) hc ℓ n (ReaderTateA.kummerBoundary f hK n x)
  rw [TateANatB.psi_kummer f hK n hB x] at h
  exact h

end

end TateAGalB

#print axioms TateAGalB.psi_galLvl
#print axioms TateAGalB.psi_cycleLvl
