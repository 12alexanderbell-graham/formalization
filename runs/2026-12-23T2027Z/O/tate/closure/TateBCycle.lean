import Closure.TateBPullZ
import Closure.TateBDeltaPull
import Closure.TateBGal

/-!
# O176 TateDivisorsSurface, reader B: OpenAI's cycle class IS reader B's (run 2026-12-23T2027Z)

Piece (c), step (iii) of the closure plan (`STATE.md`, run 2026-12-23T1827Z). At universe 0.

OpenAI's integral cycle class (`OAI.ArithmeticGeometry.FunctionField.cycleZ`) is "Kummer boundary on `X`
(`T.c1`), then pull back to `X̄ = X ×_k Ω` (`T.pullZ (pullback.fst _ _)`)", extended `ℤ_ℓ`-linearly. Reader B's
`clZ` is "pull back to `X̄` (`picBar`), then the Kummer boundary on `X̄` (`delta`)", extended `ℤ_ℓ`-linearly.
For EVERY `T : Kummer P ℓ` (OpenAI's existential datum) they agree under the identifications proved earlier
(`TateBTower.tlEquiv` on towers, `TateBTower.picEquiv` on Pic):

* `cycle_level`: level by level (`TateBPullZ.pullZ_muH`, `Kummer.c1_proj`, `TateBKummer.boundary` on `X`,
  `TateBDeltaPull.delta_pull` along `pullback.fst`);
* **`cycle_tl`**: `tlEquiv (cl L) = T.pullZ fst (T.c1 _ (picEquiv L))`;
* **`cycleZ_eq`**: `cycleZ f Ω T hℓ (picZ T t) = tlEquiv (clZ f Ω ℓ hℓ t)`, where `picZ T = ℤ_ℓ ⊗ picEquiv T`;
* `range_cycleZ`: the range of OpenAI's `cycleZ` is the image of the range of reader B's `clZ`;
* `pullZ_galMap`: OpenAI's `T.pullZ (galMap f σ)` is reader B's `gal f Ω ℓ σ` on towers, for every `σ`;
* **`integral_supset`**: if OpenAI's integral conclusion holds for `(X, f, Ω)` (range of `cycleZ` = geometric
  Frobenius invariants), then every tower of reader B invariant under every `σ ∈ Gal(Ω/k)` is in the range of reader
  B's `clZ` (the surjectivity half of `ReaderTateB.reading_tate_integral`).

Not proved here: the other half (cycle classes are invariant under every `σ`, which needs reader B's `pullH`
functorial for `conj σ ≫ fst = fst`), the rational form, and the surface hypotheses (piece (d)).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
open OAI.ArithmeticGeometry.FunctionField

namespace TateBCycle

noncomputable section

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]
  {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ) (hℓ : (ℓ : k) ≠ 0)

omit [Fact ℓ.Prime] in
include f hℓ in
/-- Reader B's Kummer sequence on `X` is short exact (reader B's own `kummer_shortExact`, over `k`). -/
lemma kummerX (n : ℕ) : (ReaderTateB.kummer X (ℓ ^ n)).ShortExact :=
  ReaderTateB.kummer_shortExact X k f (ℓ ^ n) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ)

/-- OpenAI's `T.c1` of the class corresponding to `L`, read back on reader B's `H²(X, μ_{ℓⁿ})`, is reader B's
Kummer boundary of `L` on `X`. -/
lemma c1_back (L : ReaderTateB.Pic X) (n : ℕ) :
    (TateBKummer.muH (Y := X) T n 2).symm
        (T.proj n (T.c1 (OAI.ArithmeticGeometry.FunctionField.unit f hℓ) (TateBTower.picEquiv T L))) =
      L.comp (kummerX f hℓ n).extClass (rfl : 1 + 1 = 2) := by
  apply (TateBKummer.muH (Y := X) T n 2).injective
  rw [AddEquiv.apply_symm_apply, T.c1_proj]
  have hp : (T.picIso X) (TateBTower.picEquiv T L) = TateBKummer.gmH (T.g X) 1 L := by
    simp only [TateBTower.picEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [hp]
  exact (TateBKummer.boundary T n 1 (kummerX f hℓ n) _ L).symm

/-- **The cycle class, level by level.** -/
theorem cycle_level (L : ReaderTateB.Pic X) (n : ℕ) :
    T.proj n (T.pullZ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
        (T.c1 (OAI.ArithmeticGeometry.FunctionField.unit f hℓ) (TateBTower.picEquiv T L))) =
      TateBKummer.muH (Y := ReaderTateB.Xbar f Ω) T n 2 ((ReaderTateB.cl f Ω ℓ hℓ L).1 n) := by
  rw [TateBPullZ.pullZ_muH, c1_back f T hℓ L n]
  exact congrArg (TateBKummer.muH (Y := ReaderTateB.Xbar f Ω) T n 2) <| TateBDeltaPull.delta_pull (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) (ℓ ^ n)
    (kummerX f hℓ n) (ReaderTateB.kummerBar f Ω ℓ hℓ n) 1 L

/-- **OpenAI's cycle class of `L` is reader B's**, on towers. -/
theorem cycle_tl (L : ReaderTateB.Pic X) :
    TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T (ReaderTateB.cl f Ω ℓ hℓ L) =
      T.pullZ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
        (T.c1 (OAI.ArithmeticGeometry.FunctionField.unit f hℓ) (TateBTower.picEquiv T L)) := by
  apply TateBTower.HZ_ext T
  intro n
  rw [TateBTower.proj_tlEquiv]
  exact (cycle_level f Ω T hℓ L n).symm

/-- `ℤ_ℓ ⊗ Pic`: reader B's to OpenAI's. -/
def picZ : ℤ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] ⊗[ℤ] P.Pic X :=
  LinearEquiv.baseChange ℤ ℤ_[ℓ] _ _ (TateBTower.picEquiv (Y := X) T).toIntLinearEquiv

@[simp] lemma picZ_tmul (a : ℤ_[ℓ]) (L : ReaderTateB.Pic X) :
    picZ T (a ⊗ₜ L) = a ⊗ₜ TateBTower.picEquiv T L := rfl

/-- **OpenAI's integral cycle class map is reader B's**: `cycleZ ∘ picZ = tlEquiv ∘ clZ`. -/
theorem cycleZ_eq (t : ℤ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X) :
    cycleZ f Ω T hℓ (picZ T t) = TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T (ReaderTateB.clZ f Ω ℓ hℓ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a L =>
    rw [picZ_tmul]
    simp only [cycleZ, ReaderTateB.clZ, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.liftBaseChange_tmul, map_smul]
    exact congrArg (a • ·) (cycle_tl f Ω T hℓ L).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The range of OpenAI's `cycleZ` is the image of the range of reader B's `clZ` under `tlEquiv`. -/
theorem range_cycleZ :
    Set.range (cycleZ f Ω T hℓ) =
      TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T '' Set.range (ReaderTateB.clZ f Ω ℓ hℓ) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨ReaderTateB.clZ f Ω ℓ hℓ ((picZ T).symm s), ⟨_, rfl⟩, ?_⟩
    rw [← cycleZ_eq, LinearEquiv.apply_symm_apply]
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨picZ T t, cycleZ_eq f Ω T hℓ t⟩

/-- Reader B's level-wise pullback along `conj σ` is reader B's Galois action `gal σ`. -/
lemma pullTl_conj (σ : Ω ≃ₐ[k] Ω) (a : ReaderTateB.Tl (ReaderTateB.Xbar f Ω) ℓ) :
    TateBPullZ.pullTl (ReaderTateB.conj f Ω σ) a = ReaderTateB.gal f Ω ℓ σ a := rfl

/-- **OpenAI's Galois action on towers is reader B's**, for every `σ`. -/
theorem pullZ_galMap (σ : Ω ≃ₐ[k] Ω) (a : ReaderTateB.Tl (ReaderTateB.Xbar f Ω) ℓ) :
    T.pullZ (galMap f σ) (TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T a) =
      TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T (ReaderTateB.gal f Ω ℓ σ a) := by
  rw [TateBGal.galMap_eq f Ω σ, ← pullTl_conj]
  rw [← TateBPullZ.pullZ_tl (ReaderTateB.conj f Ω σ) T a, LinearEquiv.apply_symm_apply]

/-- **The surjectivity half of reader B's integral claim, from OpenAI's integral conclusion at `(X, f, Ω)`.**
Every tower of reader B fixed by every `σ ∈ Gal(Ω/k)` (in particular by OpenAI's geometric Frobenius) is a cycle
class of reader B. -/
theorem integral_supset [Finite k] [IsAlgClosure k Ω]
    (hT : Set.range (cycleZ f Ω T hℓ) = {x | T.pullZ (galMap f (geometric k Ω)) x = x})
    (a : ReaderTateB.Tl (ReaderTateB.Xbar f Ω) ℓ) (ha : ∀ σ : Ω ≃ₐ[k] Ω, ReaderTateB.gal f Ω ℓ σ a = a) :
    a ∈ Set.range (ReaderTateB.clZ f Ω ℓ hℓ) := by
  have hx : TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T a ∈ Set.range (cycleZ f Ω T hℓ) := by
    rw [hT]
    change T.pullZ (galMap f (geometric k Ω)) (TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T a) = _
    rw [pullZ_galMap, ha]
  rw [range_cycleZ] at hx
  obtain ⟨b, hb, hba⟩ := hx
  rw [← (TateBTower.tlEquiv (Y := ReaderTateB.Xbar f Ω) T).injective hba]
  exact hb

end

end TateBCycle
