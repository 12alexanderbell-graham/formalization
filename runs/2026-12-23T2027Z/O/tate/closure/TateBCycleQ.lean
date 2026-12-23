import Closure.TateBCycle

/-!
# O176 TateDivisorsSurface, reader B: the rational cycle class (run 2026-12-23T2027Z)

Piece (c), step (v) of the closure plan (`STATE.md`, run 2026-12-23T1827Z). At universe 0.

OpenAI's `T.HQ Y = ℚ_ℓ ⊗[ℤ_ℓ] T.HZ Y`, `T.pullQ g = (T.pullZ g).baseChange ℚ_ℓ`, `T.c1Q = 1 ⊗ T.c1` and `cycleQ`
(pull back along `fst` after `c1Q`, extended `ℚ_ℓ`-linearly). Reader B's `H²(X_K, ℚ_ℓ(1)) = ℚ_ℓ ⊗[ℤ_ℓ] Tl` and
`clQ = liftBaseChange (1 ⊗ cl)`. Under `tlQ T = ℚ_ℓ ⊗ tlEquiv T` and `picQ T = ℚ_ℓ ⊗ picEquiv T`:

* **`cycleQ_eq`**: `cycleQ f Ω T hℓ (picQ T t) = tlQ T (clQ f Ω ℓ hℓ t)`;
* `range_cycleQ`; `pullQ_galMap`: OpenAI's `T.pullQ (galMap f σ)` is reader B's `(gal f Ω ℓ σ).baseChange ℚ_ℓ`;
* **`rational_supset`**: if OpenAI's rational conclusion holds at `(X, f, Ω)`, every vector of reader B's
  `ℚ_ℓ ⊗ Tl` fixed by every `σ` is in the range of reader B's `clQ` (the surjectivity half of
  `ReaderTateB.reading_tate_rational`).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
open OAI.ArithmeticGeometry.FunctionField

namespace TateBCycleQ

noncomputable section

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]
  {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ) (hℓ : (ℓ : k) ≠ 0)

/-- `ℚ_ℓ ⊗ tlEquiv`: reader B's `H²(Y, ℚ_ℓ(1))` is OpenAI's `T.HQ Y`. -/
def tlQ (Y : Scheme.{0}) : ℚ_[ℓ] ⊗[ℤ_[ℓ]] ReaderTateB.Tl Y ℓ ≃ₗ[ℚ_[ℓ]] T.HQ Y :=
  LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (TateBTower.tlEquiv (Y := Y) T)

@[simp] lemma tlQ_tmul (Y : Scheme.{0}) (q : ℚ_[ℓ]) (a : ReaderTateB.Tl Y ℓ) :
    tlQ T Y (q ⊗ₜ a) = q ⊗ₜ TateBTower.tlEquiv (Y := Y) T a := rfl

/-- `ℚ_ℓ ⊗ Pic`: reader B's to OpenAI's. -/
def picQ : ℚ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ] P.Pic X :=
  LinearEquiv.baseChange ℤ ℚ_[ℓ] _ _ (TateBTower.picEquiv (Y := X) T).toIntLinearEquiv

@[simp] lemma picQ_tmul (q : ℚ_[ℓ]) (L : ReaderTateB.Pic X) :
    picQ T (q ⊗ₜ L) = q ⊗ₜ TateBTower.picEquiv T L := rfl

/-- **OpenAI's rational cycle class map is reader B's**: `cycleQ ∘ picQ = tlQ ∘ clQ`. -/
theorem cycleQ_eq (t : ℚ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X) :
    cycleQ f Ω T hℓ (picQ T t) = tlQ T (ReaderTateB.Xbar f Ω) (ReaderTateB.clQ f Ω ℓ hℓ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul q L =>
    rw [picQ_tmul]
    simp only [cycleQ, ReaderTateB.clQ, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    change (T.pullZ _).baseChange ℚ_[ℓ] ((1 : ℚ_[ℓ]) ⊗ₜ T.c1 _ (TateBTower.picEquiv T L)) =
      tlQ T (ReaderTateB.Xbar f Ω) ((1 : ℚ_[ℓ]) ⊗ₜ ReaderTateB.cl f Ω ℓ hℓ L)
    rw [LinearMap.baseChange_tmul, tlQ_tmul, TateBCycle.cycle_tl f Ω T hℓ L]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The range of OpenAI's `cycleQ` is the image of the range of reader B's `clQ` under `tlQ`. -/
theorem range_cycleQ :
    Set.range (cycleQ f Ω T hℓ) =
      tlQ T (ReaderTateB.Xbar f Ω) '' Set.range (ReaderTateB.clQ f Ω ℓ hℓ) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨ReaderTateB.clQ f Ω ℓ hℓ ((picQ T).symm s), ⟨_, rfl⟩, ?_⟩
    rw [← cycleQ_eq, LinearEquiv.apply_symm_apply]
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨picQ T t, cycleQ_eq f Ω T hℓ t⟩

/-- **OpenAI's rational Galois action is reader B's**, for every `σ`. -/
theorem pullQ_galMap (σ : Ω ≃ₐ[k] Ω) (v : ℚ_[ℓ] ⊗[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f Ω) ℓ) :
    T.pullQ (galMap f σ) (tlQ T (ReaderTateB.Xbar f Ω) v) =
      tlQ T (ReaderTateB.Xbar f Ω) ((ReaderTateB.gal f Ω ℓ σ).baseChange ℚ_[ℓ] v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul q a =>
    rw [tlQ_tmul, LinearMap.baseChange_tmul, tlQ_tmul]
    change (T.pullZ (galMap f σ)).baseChange ℚ_[ℓ] (q ⊗ₜ TateBTower.tlEquiv T a) = _
    rw [LinearMap.baseChange_tmul, TateBCycle.pullZ_galMap]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The surjectivity half of reader B's rational claim, from OpenAI's rational conclusion at `(X, f, Ω)`.** -/
theorem rational_supset [Finite k] [IsAlgClosure k Ω]
    (hT : Set.range (cycleQ f Ω T hℓ) = {x | T.pullQ (galMap f (geometric k Ω)) x = x})
    (v : ℚ_[ℓ] ⊗[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f Ω) ℓ)
    (hv : ∀ σ : Ω ≃ₐ[k] Ω, (ReaderTateB.gal f Ω ℓ σ).baseChange ℚ_[ℓ] v = v) :
    v ∈ Set.range (ReaderTateB.clQ f Ω ℓ hℓ) := by
  have hx : tlQ T (ReaderTateB.Xbar f Ω) v ∈ Set.range (cycleQ f Ω T hℓ) := by
    rw [hT]
    change T.pullQ (galMap f (geometric k Ω)) (tlQ T (ReaderTateB.Xbar f Ω) v) = _
    rw [pullQ_galMap, hv]
  rw [range_cycleQ] at hx
  obtain ⟨b, hb, hba⟩ := hx
  rw [← (tlQ T (ReaderTateB.Xbar f Ω)).injective hba]
  exact hb

end

end TateBCycleQ
