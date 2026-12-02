import Mathlib
import Readings.ppt
import ComparatorChallenges.DimensionTenPair
import ComparatorChallenges.DimensionTenChannel

/-!
# Target O, family `ppt` (O113): closure of readers A, B, C against `DimensionTenPair` and `DimensionTenChannel`

Frozen statements (taken by name, never retyped): `OAI.DimensionTen.main_pair` (challenge `DimensionTenPair`) and
`OAI.DimensionTen.exists_channel_fin21` (challenge `DimensionTenChannel`). The two challenges declare disjoint names
(`OAI.DimensionTen.*` versus `OAI.ChannelCompletion.*` plus the single theorem `exists_channel_fin21`) and are
imported together here. Every theorem that uses a frozen statement takes it as a hypothesis
`(frozen : type_of% @OAI…)`; the instantiations live in `InstPair.lean` (only `main_pair`) and `InstChannel.lean`
(only `exists_channel_fin21`), so a replay of one challenge never meets the other's placeholder proof.

## Bridges proved here (generic, any finite index types)

* Amplification. Every reader's `id_k ⊗ F` (`idTensor`, `idTimes`) and both frozen `amplify`s are the same term
  `amp F W = fun u v => F (fun i j => W (u.1, i) (v.1, j)) u.2 v.2` (block `(u.1, v.1)` sent through `F`, `k`-index
  first): definitional.
* Choi matrix. The readers' `∑ᵢⱼ Eᵢⱼ ⊗ₖ F(Eᵢⱼ)` (A, C `Matrix.kronecker`/`⊗ₖ`, B `kroneckerMap (· * ·)`) equals the
  frozen entrywise `choi F u v = F (single u.1 v.1 1) u.2 v.2` (`choi_sum_eq`): input index first in both.
* Linearity. `amp_eq_sum`: for a linear `F`, `amp F W (x,p) (y,q) = ∑ⱼₗ W (x,j) (y,l) · J(F) (j,p) (l,q)`.
  The frozen pair's predicate `IsComplexLinear` packages its functions as `→ₗ[ℂ]` maps (`pair_facts`).
* Choi's theorem, both directions (`cpFin_iff`, and `cp_of_choi_psd` for every Fintype `k`): the key lemma
  `psd_contract` writes `J = ∑ vvᴴ` (`Matrix.posSemidef_iff_eq_sum_vecMulVec`) and the amplified matrix as
  `∑ Bᴴ W B`. `J(F) = amp F (ΩΩᴴ)` (`ch_eq_amp`), dimension `0` handled separately (`ch_zero_dim`).
* Entanglement breaking, HSR Theorem 4 for CP maps (`ebFin_iff`, and `sep_of_choi_sep` for every Fintype `k`):
  if `J(F) = ∑ Aᵢ ⊗ Bᵢ` then `amp F W = ∑ Cᵢ ⊗ Bᵢ` with `Cᵢ(x,y) = ∑ⱼₗ W(x,j)(y,l) Aᵢ(j,l)` positive.
* CP over `k : ℕ, 0 < k` with `Fin k` (frozen pair, readers, `1 ≤ k` is the same proposition) versus over every
  `Fintype` type (frozen channel): the channel's CP gives the readers' by `k := Fin k`; conversely the readers'
  `IsEB` gives the channel's `EntanglementBreaking` through the Choi matrix (`channel_facts`).
* Separability. Reader A and the frozen channel use separate `∀ i, PSD` clauses (`Sep`), reader B, reader C and the
  frozen pair one paired clause (`sepPair_iff`). PPT: `F` and `T ∘ F` CP in all five; the readers' transposes
  (`transposeMap`, `Tr` from `transposeLinearEquiv`) have coercion `Xᵀ`, definitionally.
* No nonzero product vector in the range. The frozen form `Z *ᵥ w = u ⊗ v → u = 0 ∨ v = 0` (`NP`) gives reader A's
  `u ⊗ w ∈ range (mulVecLin Z) → u ⊗ w = 0` (`npA`), B's `x ≠ 0 → y ≠ 0 → ¬∃ w` (`npB`) and C's
  `x ⊗ y ≠ 0 → ¬∃ w` (`npC`).

## Links (reader theorem → frozen theorem used)

* `ReaderA.reading_main_pair`, `ReaderB.readingMainPair`, `ReaderC.reading_main_pair` → `main_pair`
  (`pair_facts`). Closed.
* `ReaderA.reading_not_conjecture`, `ReaderA.reading_not_conjecture_square`, `ReaderB.readingConjectureFalse`,
  `ReaderC.reading_negation_of_conjecture` → `main_pair` through the readers' main pair at `a = b = c = 10`.
  Closed.
* `ReaderA.reading_main_state`, `ReaderB.readingMainState`, `ReaderC.reading_main_state` → `main_pair`
  (`state_facts`): `Z = J(Φ₂ ∘ Φ₁)` is positive (Choi, the composition of CP maps is CP), `tr Z > 0` because
  `Z ≠ 0` (`PosSemidef.trace_eq_zero_iff`), `ρ = (tr Z)⁻¹ Z` is a density operator; `ρ` separable would make `Z`
  separable, hence (HSR direction proved here) `Φ₂ ∘ Φ₁` entanglement breaking, against the frozen `¬ EB`; the range
  of `ρ` is that of `Z`. Closed. (The frozen statement does not say `ρ = Z / tr Z` is entangled; it gives the Choi
  matrix's properties and `¬ EB`, from which the bridges above derive it.)
* `ReaderA.reading_main_channel`, `ReaderB.readingMainChannel`, `ReaderC.reading_main_channel` →
  `exists_channel_fin21` (`channel_facts`). Closed.
* `ReaderA.reading_choi_criterion`, `ReaderA.reading_choi_cp`, `ReaderB.readingChoiCriterion`,
  `ReaderC.reading_choi_criterion`: proved here outright (no frozen theorem; they are cited lemmas). Closed.

No gap and no missing bridge remains. Findings: both frozen statements are at least as strong as every reading
(the pair is pinned to `phiOne`, `phiTwo`; the channel's CP and `EntanglementBreaking` quantify over every finite
type); neither frozen statement says anything about `K_D(ρ) = 0` or the secret-key gap of Theorem main-state, which
no reader formalized either.
-/

namespace TargetO.PPT

open Matrix
open scoped ComplexOrder Kronecker

def amp {k a b : Type} (F : Matrix a a ℂ → Matrix b b ℂ) (W : Matrix (k × a) (k × a) ℂ) :
    Matrix (k × b) (k × b) ℂ :=
  fun u v => F (fun i j => W (u.1, i) (v.1, j)) u.2 v.2

def ch {a b : Type} [DecidableEq a] (F : Matrix a a ℂ → Matrix b b ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  fun u v => F (Matrix.single u.1 v.1 1) u.2 v.2

def Sep {k b : Type} [Fintype k] [Fintype b] (Z : Matrix (k × b) (k × b) ℂ) : Prop :=
  ∃ (r : ℕ) (A : Fin r → Matrix k k ℂ) (B : Fin r → Matrix b b ℂ),
    (∀ i, (A i).PosSemidef) ∧ (∀ i, (B i).PosSemidef) ∧ Z = ∑ i, A i ⊗ₖ B i

section Core

variable {k a b : Type} [Fintype k] [Fintype a] [Fintype b] [DecidableEq a]

theorem amp_eq_sum (F : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (W : Matrix (k × a) (k × a) ℂ)
    (u v : k × b) :
    amp F W u v = ∑ j, ∑ l, W (u.1, j) (v.1, l) * ch F (j, u.2) (l, v.2) := by
  unfold amp ch
  conv_lhs => rw [matrix_eq_sum_single (fun i j => W (u.1, i) (v.1, j))]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (W (u.1, i) (v.1, j)) = W (u.1, i) (v.1, j) • Matrix.single i j (1 : ℂ) by
    rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

theorem psd_contract (W : Matrix (k × a) (k × a) ℂ) (J : Matrix (a × b) (a × b) ℂ)
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    (Matrix.of fun (u v : k × b) => ∑ j, ∑ l, W (u.1, j) (v.1, l) * J (j, u.2) (l, v.2)).PosSemidef := by
  classical
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hJ
  let B : Fin m → Matrix (k × a) (k × b) ℂ := fun i =>
    Matrix.of fun y w => if y.1 = w.1 then star (v i (y.2, w.2)) else 0
  have key : (Matrix.of fun (u w : k × b) => ∑ j, ∑ l,
      W (u.1, j) (w.1, l) * (∑ i, vecMulVec (v i) (star (v i))) (j, u.2) (l, w.2)) =
      ∑ i, (B i)ᴴ * W * B i := by
    ext u w
    simp [B, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type,
      apply_ite star, Finset.sum_ite_irrel, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [key]
  exact posSemidef_sum _ fun i _ => hW.conjTranspose_mul_mul_same (B i)

omit [DecidableEq a] in
theorem cp_of_choi_psd [DecidableEq a] (F : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hJ : (ch F).PosSemidef)
    (W : Matrix (k × a) (k × a) ℂ) (hW : W.PosSemidef) : (amp F W).PosSemidef := by
  have h : amp F W = Matrix.of fun u v => ∑ j, ∑ l, W (u.1, j) (v.1, l) * ch F (j, u.2) (l, v.2) := by
    ext u v; exact amp_eq_sum F W u v
  rw [h]; exact psd_contract W _ hW hJ

theorem sep_of_choi_sep (F : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hJ : Sep (ch F))
    (W : Matrix (k × a) (k × a) ℂ) (hW : W.PosSemidef) : Sep (amp F W) := by
  obtain ⟨r, A, B, hA, hB, hJ⟩ := hJ
  refine ⟨r, fun i => Matrix.of fun x y => ∑ j, ∑ l, W (x, j) (y, l) * A i j l, B, fun i => ?_, hB, ?_⟩
  · have h := (psd_contract (b := Unit) W ((A i).submatrix Prod.fst Prod.fst) hW
      ((hA i).submatrix _)).submatrix (fun x : k => (x, ()))
    exact h
  · ext u v
    rw [amp_eq_sum, hJ]
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The (unnormalised) maximally entangled projector `ΩΩ*`. -/
def omegaProj (a : Type) [DecidableEq a] : Matrix (a × a) (a × a) ℂ :=
  vecMulVec (fun p : a × a => if p.1 = p.2 then (1 : ℂ) else 0)
    (star fun p : a × a => if p.1 = p.2 then (1 : ℂ) else 0)

theorem omegaProj_psd : (omegaProj a).PosSemidef := posSemidef_vecMulVec_self_star _

theorem ch_eq_amp (F : Matrix a a ℂ → Matrix b b ℂ) : ch F = amp F (omegaProj a) := by
  ext u v
  unfold ch amp omegaProj
  congr 1
  ext i j
  simp [vecMulVec_apply, single_apply, ite_and]
  split_ifs <;> rfl

theorem Sep_smul {Z : Matrix (k × b) (k × b) ℂ} (hZ : Sep Z) {c : ℂ} (hc : 0 ≤ c) : Sep (c • Z) := by
  obtain ⟨r, A, B, hA, hB, rfl⟩ := hZ
  refine ⟨r, fun i => c • A i, B, fun i => (hA i).smul hc, hB, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext u v
  simp [mul_assoc]

theorem sep_zero : Sep (0 : Matrix (k × b) (k × b) ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

end Core

section Nat

/-- CP as all readers and the frozen `DimensionTen` file state it (`Fin k`, `k ≥ 1`). -/
def cpFin {a b : ℕ} (F : Matrix (Fin a) (Fin a) ℂ → Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    W.PosSemidef → (amp F W).PosSemidef

def ebFin {a b : ℕ} (F : Matrix (Fin a) (Fin a) ℂ → Matrix (Fin b) (Fin b) ℂ) : Prop :=
  cpFin F ∧ ∀ k : ℕ, 1 ≤ k → ∀ W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    W.PosSemidef → Sep (amp F W)

theorem ch_zero_dim {b : ℕ} (F : Matrix (Fin 0) (Fin 0) ℂ → Matrix (Fin b) (Fin b) ℂ) : ch F = 0 := by
  ext u; exact u.1.elim0

theorem cpFin_iff {a b : ℕ} (F : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ) :
    cpFin F ↔ (ch F).PosSemidef := by
  refine ⟨fun h => ?_, fun h k _ W hW => cp_of_choi_psd F h W hW⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [ch_zero_dim]; exact PosSemidef.zero
  · rw [ch_eq_amp]; exact h a ha _ omegaProj_psd

theorem ebFin_iff {a b : ℕ} (F : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ)
    (hF : cpFin F) : ebFin F ↔ Sep (ch F) := by
  refine ⟨fun h => ?_, fun h => ⟨hF, fun k _ W hW => sep_of_choi_sep F h W hW⟩⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [ch_zero_dim]; exact sep_zero
  · rw [ch_eq_amp]; exact h.2 a ha _ omegaProj_psd

theorem cpFin_comp {a b c : ℕ} {F : Matrix (Fin a) (Fin a) ℂ → Matrix (Fin b) (Fin b) ℂ}
    {G : Matrix (Fin b) (Fin b) ℂ → Matrix (Fin c) (Fin c) ℂ} (hF : cpFin F) (hG : cpFin G) :
    cpFin (G ∘ F) := fun k hk W hW => hG k hk _ (hF k hk W hW)

theorem choi_sum_eq {a b : ℕ} (F : Matrix (Fin a) (Fin a) ℂ → Matrix (Fin b) (Fin b) ℂ) :
    (∑ i : Fin a, ∑ j : Fin a, Matrix.single i j (1 : ℂ) ⊗ₖ F (Matrix.single i j 1)) = ch F := by
  ext u v
  simp [Matrix.sum_apply, single_apply, ch, ite_and]

end Nat


section Shapes

/-- The paired form of separability (readers B, C and the frozen `DimensionTen.separable`). -/
theorem sepPair_iff {k b : Type} [Fintype k] [Fintype b] (Z : Matrix (k × b) (k × b) ℂ) :
    (∃ (r : ℕ) (A : Fin r → Matrix k k ℂ) (B : Fin r → Matrix b b ℂ),
      (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧ Z = ∑ i, A i ⊗ₖ B i) ↔ Sep Z :=
  ⟨fun ⟨r, A, B, h, hZ⟩ => ⟨r, A, B, fun i => (h i).1, fun i => (h i).2, hZ⟩,
   fun ⟨r, A, B, hA, hB, hZ⟩ => ⟨r, A, B, fun i => ⟨hA i, hB i⟩, hZ⟩⟩

/-- "No nonzero product vector in the range", in the frozen shape. -/
def NP {a b : ℕ} (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∀ (u : Fin a → ℂ) (v : Fin b → ℂ) (w : Fin a × Fin b → ℂ),
    X *ᵥ w = (fun ij => u ij.1 * v ij.2) → u = 0 ∨ v = 0

end Shapes

section Frozen

/-- Everything the frozen pair statement gives, in the generic shapes. -/
theorem pair_facts (frozen : type_of% @OAI.DimensionTen.main_pair) :
    ∃ Φ₁ Φ₂ : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ,
      cpFin Φ₁ ∧ cpFin (fun X => (Φ₁ X)ᵀ) ∧ cpFin Φ₂ ∧ cpFin (fun X => (Φ₂ X)ᵀ) ∧
      ch (Φ₂ ∘ₗ Φ₁) ≠ 0 ∧ NP (ch (Φ₂ ∘ₗ Φ₁)) ∧ ¬ ebFin (Φ₂ ∘ₗ Φ₁) := by
  obtain ⟨Φ₁, Φ₂, -, -, h1, h2, hZ0, hNP, hEB⟩ := frozen
  let L1 : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ :=
    { toFun := Φ₁, map_add' := h1.1.1, map_smul' := h1.1.2 }
  let L2 : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ :=
    { toFun := Φ₂, map_add' := h2.1.1, map_smul' := h2.1.2 }
  refine ⟨L1, L2, fun k hk W hW => h1.2.1 k hk W hW, fun k hk W hW => h1.2.2 k hk W hW,
    fun k hk W hW => h2.2.1 k hk W hW, fun k hk W hW => h2.2.2 k hk W hW, hZ0, hNP, ?_⟩
  rintro ⟨hcp, hsep⟩
  exact hEB ⟨fun k hk W hW => hcp k hk W hW,
    fun k hk W hW => (sepPair_iff _).mpr (hsep k hk W hW)⟩

/-- The main-state reading from the frozen pair: `ρ = Z / tr Z`. -/
theorem state_facts (frozen : type_of% @OAI.DimensionTen.main_pair) :
    ∃ ρ : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ Sep ρ ∧ NP ρ := by
  obtain ⟨Φ₁, Φ₂, h1, -, h2, -, hZ0, hNP, hEB⟩ := pair_facts frozen
  have hcp : cpFin (Φ₂ ∘ₗ Φ₁) := cpFin_comp (F := ⇑Φ₁) (G := ⇑Φ₂) h1 h2
  have hZ : (ch (Φ₂ ∘ₗ Φ₁)).PosSemidef := (cpFin_iff _).mp hcp
  set Z := ch (Φ₂ ∘ₗ Φ₁) with hZdef
  have htr0 : 0 ≤ Z.trace := hZ.trace_nonneg
  have htrne : Z.trace ≠ 0 := fun h => hZ0 (hZ.trace_eq_zero_iff.mp h)
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp htr0
  have htr : Z.trace = ((Z.trace.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have ht : 0 < Z.trace.re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [htr, ← h]; simp) htrne
  generalize Z.trace.re = t at htr ht
  refine ⟨((t⁻¹ : ℝ) : ℂ) • Z, hZ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ht.le)), ?_, ?_, ?_⟩
  · rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one]
  · intro hs
    have hsZ : Sep Z := by
      have := Sep_smul hs (c := (t : ℂ)) (Complex.zero_le_real.mpr ht.le)
      rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one,
        one_smul] at this
    exact hEB ((ebFin_iff _ hcp).mpr hsZ)
  · intro u v w hw
    apply hNP u v (((t⁻¹ : ℝ) : ℂ) • w)
    rw [mulVec_smul, ← hw, smul_mulVec]

/-- Everything the frozen channel statement gives, in the generic shapes. -/
theorem channel_facts (frozen : type_of% @OAI.DimensionTen.exists_channel_fin21) :
    ∃ Θ : Matrix (Fin 21) (Fin 21) ℂ →ₗ[ℂ] Matrix (Fin 21) (Fin 21) ℂ,
      cpFin Θ ∧ cpFin (fun X => (Θ X)ᵀ) ∧ (∀ X, (Θ X).trace = X.trace) ∧
      ¬ ebFin (Θ ∘ₗ Θ) := by
  obtain ⟨Θ, ⟨hcp, hcpT⟩, hTP, hEB⟩ := frozen
  refine ⟨Θ, fun k _ W hW => hcp (Fin k) W hW, fun k _ W hW => hcpT (Fin k) W hW, hTP, ?_⟩
  intro h
  have hJ : (ch (Θ ∘ₗ Θ)).PosSemidef := (cpFin_iff _).mp h.1
  have hS : Sep (ch (Θ ∘ₗ Θ)) := (ebFin_iff _ h.1).mp h
  exact hEB ⟨fun k _ X hX => cp_of_choi_psd _ hJ X hX, fun k _ X hX => sep_of_choi_sep _ hS X hX⟩

end Frozen

section ReaderBridges

theorem npA {a b : ℕ} {X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (h : NP X) :
    ReaderA.NoProductVectorInRange X := by
  rintro u w ⟨x, hx⟩
  rcases h u w x hx with rfl | rfl <;> funext p <;> simp [ReaderA.prodVec]

theorem npB {a b : ℕ} {X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (h : NP X) :
    ReaderB.NoProductInRange X :=
  fun x y hx hy ⟨w, hw⟩ => (h x y w hw).elim hx hy

theorem npC {a b : ℕ} {X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (h : NP X) :
    ReaderC.NoProductInRange X := by
  rintro x y hxy ⟨w, hw⟩
  rcases h x y w hw with rfl | rfl <;> exact hxy (by funext p; simp [ReaderC.productVec])

theorem choiA {a b : ℕ} (F : ReaderA.Mat a →ₗ[ℂ] ReaderA.Mat b) : ReaderA.choi F = ch F :=
  choi_sum_eq F
theorem choiB {a b : ℕ} (F : ReaderB.M a →ₗ[ℂ] ReaderB.M b) : ReaderB.Choi F = ch F :=
  choi_sum_eq F
theorem choiC {a b : ℕ} (F : ReaderC.Mat a →ₗ[ℂ] ReaderC.Mat b) : ReaderC.choi F = ch F :=
  choi_sum_eq F

theorem ebA {a b : ℕ} (F : ReaderA.Mat a →ₗ[ℂ] ReaderA.Mat b) : ReaderA.IsEB F ↔ ebFin F := Iff.rfl
theorem ebB {a b : ℕ} (F : ReaderB.M a →ₗ[ℂ] ReaderB.M b) :
    ReaderB.EntanglementBreaking F ↔ ebFin F :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => sepPair_iff _)
theorem ebC {a b : ℕ} (F : ReaderC.Mat a →ₗ[ℂ] ReaderC.Mat b) : ReaderC.IsEB F ↔ ebFin F :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => sepPair_iff _)

end ReaderBridges

/-! ## Closures that need no frozen statement (the cited Choi criteria) -/

theorem closure_A_choi_criterion : type_of% @ReaderA.reading_choi_criterion := by
  intro a b F hF
  rw [ebA, choiA]; exact ebFin_iff F hF

theorem closure_A_choi_cp : type_of% @ReaderA.reading_choi_cp := by
  intro a b F
  rw [choiA]; exact cpFin_iff F

theorem closure_B_choi_criterion : type_of% @ReaderB.readingChoiCriterion := by
  intro a b F hF
  rw [ebB, choiB]; exact (ebFin_iff F hF).trans (sepPair_iff _).symm

theorem closure_C_choi_criterion : type_of% @ReaderC.reading_choi_criterion := by
  intro a b F hF
  rw [ebC, choiC]; exact (ebFin_iff F hF).trans (sepPair_iff _).symm

/-! ## Closures from the frozen pair `OAI.DimensionTen.main_pair` -/

theorem closure_A_main_pair (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderA.reading_main_pair := by
  obtain ⟨Φ₁, Φ₂, h1, h1T, h2, h2T, hZ, hNP, hEB⟩ := pair_facts frozen
  exact ⟨Φ₁, Φ₂, ⟨h1, h1T⟩, ⟨h2, h2T⟩, by rwa [choiA], by rw [choiA]; exact npA hNP,
    fun h => hEB ((ebA _).mp h)⟩

theorem closure_A_not_conjecture_square (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderA.reading_not_conjecture_square := by
  intro h
  obtain ⟨Φ₁, Φ₂, h1, h2, -, -, hEB⟩ := closure_A_main_pair frozen
  exact hEB (h 10 Φ₁ Φ₂ h1 h2)

theorem closure_A_not_conjecture (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderA.reading_not_conjecture := by
  intro h
  obtain ⟨Φ₁, Φ₂, h1, h2, -, -, hEB⟩ := closure_A_main_pair frozen
  exact hEB (h 10 10 10 Φ₁ Φ₂ h1 h2)

theorem closure_A_main_state (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderA.reading_main_state := by
  obtain ⟨ρ, hρ, htr, hns, hnp⟩ := state_facts frozen
  exact ⟨ρ, ⟨⟨hρ, htr⟩, hns⟩, npA hnp⟩

theorem closure_B_main_pair (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderB.readingMainPair := by
  obtain ⟨Φ₁, Φ₂, h1, h1T, h2, h2T, hZ, hNP, hEB⟩ := pair_facts frozen
  exact ⟨Φ₁, Φ₂, ⟨h1, h1T⟩, ⟨h2, h2T⟩, by rwa [choiB], by rw [choiB]; exact npB hNP,
    fun h => hEB ((ebB _).mp h)⟩

theorem closure_B_conjecture_false (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderB.readingConjectureFalse := by
  intro h
  obtain ⟨Φ₁, Φ₂, h1, h2, -, -, hEB⟩ := closure_B_main_pair frozen
  exact hEB (h 10 10 10 Φ₁ Φ₂ h1 h2)

theorem closure_B_main_state (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderB.readingMainState := by
  obtain ⟨ρ, hρ, htr, hns, hnp⟩ := state_facts frozen
  exact ⟨ρ, ⟨⟨hρ, htr⟩, fun h => hns ((sepPair_iff _).mp h)⟩, npB hnp⟩

theorem closure_C_main_pair (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderC.reading_main_pair := by
  obtain ⟨Φ₁, Φ₂, h1, h1T, h2, h2T, hZ, hNP, hEB⟩ := pair_facts frozen
  exact ⟨Φ₁, Φ₂, ⟨h1, h1T⟩, ⟨h2, h2T⟩, by rwa [choiC], by rw [choiC]; exact npC hNP,
    fun h => hEB ((ebC _).mp h)⟩

theorem closure_C_negation_of_conjecture (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderC.reading_negation_of_conjecture := by
  intro h
  obtain ⟨Φ₁, Φ₂, h1, h2, -, -, hEB⟩ := closure_C_main_pair frozen
  exact hEB (h 10 10 10 Φ₁ Φ₂ h1 h2)

theorem closure_C_main_state (frozen : type_of% @OAI.DimensionTen.main_pair) :
    type_of% @ReaderC.reading_main_state := by
  obtain ⟨ρ, hρ, htr, hns, hnp⟩ := state_facts frozen
  exact ⟨ρ, ⟨hρ, htr⟩, fun h => hns ((sepPair_iff _).mp h), npC hnp⟩

/-! ## Closures from the frozen channel `OAI.DimensionTen.exists_channel_fin21` -/

theorem closure_A_main_channel (frozen : type_of% @OAI.DimensionTen.exists_channel_fin21) :
    type_of% @ReaderA.reading_main_channel := by
  obtain ⟨Θ, h, hT, hTP, hEB⟩ := channel_facts frozen
  exact ⟨Θ, hTP, ⟨h, hT⟩, fun h => hEB ((ebA _).mp h)⟩

theorem closure_B_main_channel (frozen : type_of% @OAI.DimensionTen.exists_channel_fin21) :
    type_of% @ReaderB.readingMainChannel := by
  obtain ⟨Θ, h, hT, hTP, hEB⟩ := channel_facts frozen
  exact ⟨Θ, ⟨h, hT⟩, hTP, fun h => hEB ((ebB _).mp h)⟩

theorem closure_C_main_channel (frozen : type_of% @OAI.DimensionTen.exists_channel_fin21) :
    type_of% @ReaderC.reading_main_channel := by
  obtain ⟨Θ, h, hT, hTP, hEB⟩ := channel_facts frozen
  exact ⟨Θ, ⟨h, hT⟩, hTP, fun h => hEB ((ebC _).mp h)⟩

end TargetO.PPT

#print axioms TargetO.PPT.closure_A_choi_criterion
#print axioms TargetO.PPT.closure_A_choi_cp
#print axioms TargetO.PPT.closure_B_choi_criterion
#print axioms TargetO.PPT.closure_C_choi_criterion
#print axioms TargetO.PPT.closure_A_main_pair
#print axioms TargetO.PPT.closure_A_not_conjecture
#print axioms TargetO.PPT.closure_A_not_conjecture_square
#print axioms TargetO.PPT.closure_A_main_state
#print axioms TargetO.PPT.closure_B_main_pair
#print axioms TargetO.PPT.closure_B_conjecture_false
#print axioms TargetO.PPT.closure_B_main_state
#print axioms TargetO.PPT.closure_C_main_pair
#print axioms TargetO.PPT.closure_C_negation_of_conjecture
#print axioms TargetO.PPT.closure_C_main_state
#print axioms TargetO.PPT.closure_A_main_channel
#print axioms TargetO.PPT.closure_B_main_channel
#print axioms TargetO.PPT.closure_C_main_channel
