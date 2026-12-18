import Mathlib
import Readings.Lech
import ComparatorChallenges.DuttaDomain
import Closure.LechCx
import Closure.LechHS
import Closure.LechHom

/-! # Target O, family O104: the Dutta corollary, closed for readers A, B, C (run 2026-12-18T1427Z)

Each blind reading of the corollary ("for a complete Noetherian local domain `R` of characteristic `p > 0` and a
short complex `F`, `χ_∞(F) ≥ e(R)`") is derived from OpenAI's frozen `OAI.Lech.dutta_domain`. A reader's matrix
complex becomes OpenAI's ℤ-indexed cochain complex (`LechCx.cochainOf`), which is short in OpenAI's sense; its
Frobenius base changes are the readers' Frobenius complexes (`LechHom.mapCochainOfIso`); homology in degree `-i` is
the readers' `Z_i ⧸ B_i` (`LechHom.homologyEquiv`); so OpenAI's Dutta sequence is the reader's sequence term by
term, the reader's limit `c` is OpenAI's `duttaMultiplicity`, the reader's `e` is OpenAI's `multiplicity`
(`LechHS`), and the frozen inequality is the reading. -/

universe u

namespace TargetO.Lech

open CategoryTheory Limits Filter Topology IsLocalRing LechHom

/-- The readers' explicit homology `Z ⧸ B`. -/
abbrev Q {R : Type u} [CommRing R] {n : ℕ} (Z B : Submodule R (Fin n → R)) : Type u :=
  ↥Z ⧸ Submodule.comap Z.subtype B

theorem length_quot_eq {R : Type u} [CommRing R] {n : ℕ} {Z Z' B B' : Submodule R (Fin n → R)}
    (h : Z = Z') (hB : B = B') : Module.length R (Q Z B) = Module.length R (Q Z' B') :=
  (quotCongr h hB).length_eq

section Core

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (hD : ∀ i, D i * D (i + 1) = 0)

/-- The Frobenius matrices `(D i).map Frob^n`. -/
abbrev Dn (n : ℕ) : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R := fun i => (D i).map (iterateFrobenius R p n)

theorem length_homology (i : ℕ) :
    Module.length R ((LechCx.cochainOf r D hD).homology (-(i : ℤ))) =
      Module.length R (Q (cyc r D i) (bnd r D i)) :=
  (homologyEquiv r D hD i).length_eq

theorem length_frob_homology (n i : ℕ) :
    Module.length R ((OAI.Lech.frobeniusComplex R p n (LechCx.cochainOf r D hD)).homology (-(i : ℤ))) =
      Module.length R (Q (cyc r (Dn p r D n) i) (bnd r (Dn p r D n) i)) := by
  rw [← length_homology r (Dn p r D n) (hD_map (iterateFrobenius R p n) r D hD) i]
  exact (HomologicalComplex.homologyMapIso
    (mapCochainOfIso (iterateFrobenius R p n) r D hD) (-(i : ℤ))).toLinearEquiv.length_eq

theorem isShort (d : ℕ) (hd : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞)) (hr : ∀ i, d < i → r i = 0)
    (hfin : ∀ i, Module.length R (Q (cyc r D i) (bnd r D i)) ≠ ⊤)
    (hnz : Nontrivial (Q (cyc r D 0) (bnd r D 0))) :
    OAI.Lech.IsShortComplex R (LechCx.cochainOf r D hD) where
  term_free i := (LechCx.free_finite r D hD i).1
  term_finite i := (LechCx.free_finite r D hD i).2
  bounded i hi := by
    rw [LechHS.dimension_eq hd] at hi
    rcases hi with hi | hi
    · exact LechCx.isZero_cochainOf_low r D hD d hr i hi
    · exact LechCx.isZero_cochainOf_pos r D hD i hi
  homology_finite_length i := by
    rw [← Module.length_ne_top_iff]
    by_cases hi : 0 < i
    · have hz := isZero_homology_pos r D hD i hi
      rw [ModuleCat.isZero_iff_subsingleton] at hz
      rw [Module.length_eq_zero]
      exact ENat.zero_ne_top
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
      rw [length_homology]
      exact hfin n
  homology_zero_nonzero := by
    rw [ModuleCat.isZero_iff_subsingleton]
    intro hs
    have hs' : Subsingleton ((LechCx.cochainOf r D hD).homology (-((0 : ℕ) : ℤ))) := hs
    have : Subsingleton (Q (cyc r D 0) (bnd r D 0)) := (homologyEquiv r D hD 0).symm.toEquiv.subsingleton
    exact not_nontrivial _ hnz

end Core

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (d : ℕ) (hd : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞))
  (r : ℕ → ℕ) (hr : ∀ i, d < i → r i = 0)
  (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (hD : ∀ i, D i * D (i + 1) = 0)

include hd hr hD in
/-- The core: for the matrix complex, any limit `c` of the readers' normalized Euler characteristics bounds the
frozen multiplicity from above. -/
theorem core (hfroz : type_of% @OAI.Lech.dutta_domain.{u}) (hfin : ∀ i, Module.length R (Q (cyc r D i) (bnd r D i)) ≠ ⊤)
    (hnz : Nontrivial (Q (cyc r D 0) (bnd r D 0))) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => ((p : ℝ) ^ (n * d))⁻¹ *
      (((∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i *
        ((Module.length R (Q (cyc r (Dn p r D n) i) (bnd r (Dn p r D n) i))).toNat : ℤ)) : ℤ) : ℝ))
      atTop (𝓝 c)) :
    OAI.Lech.multiplicity R ≤ c := by
  have hG := isShort r D hD d hd hr hfin hnz
  obtain ⟨-, hlim, hle⟩ := hfroz R p (LechCx.cochainOf r D hD) hG
  have hseq : OAI.Lech.duttaSequence R p (LechCx.cochainOf r D hD) = fun n : ℕ => ((p : ℝ) ^ (n * d))⁻¹ *
      (((∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i *
        ((Module.length R (Q (cyc r (Dn p r D n) i) (bnd r (Dn p r D n) i))).toNat : ℤ)) : ℤ) : ℝ) := by
    funext n
    simp only [OAI.Lech.duttaSequence, OAI.Lech.shortEuler, LechHS.dimension_eq hd, length_frob_homology]
    push_cast
    congr 1
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]
  rw [hseq] at hlim
  rw [tendsto_nhds_unique hlim hc] at hle
  exact hle

/-! ## Reader A -/

theorem homA {R : Type} [CommRing R] {len : ℕ} (F : ReaderA.FreeComplex R len) (i : ℕ) :
    Module.length R (F.homology i) = Module.length R (Q (cyc F.rank F.diff i) (bnd F.rank F.diff i)) :=
  length_quot_eq (by cases i <;> rfl) rfl

end TargetO.Lech

namespace TargetO.Lech

open Filter Topology IsLocalRing LechHom

/-- Reader A's corollary, from the frozen `dutta_domain`. -/
theorem closure_A (hfroz : type_of% @OAI.Lech.dutta_domain.{0}) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : ℕ) (hd : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞))
    (F : ReaderA.FreeComplex R d) (hF : F.IsShort)
    (c e : ℝ) (hc : F.IsDuttaMultiplicity p d c) (he : ReaderA.IsHSMultiplicity R e) :
    e ≤ c := by
  rw [← LechHS.multiplicity_eq_A he]
  refine core p d hd F.rank F.rank_eq_zero F.diff F.diff_comp hfroz
    (fun i => by rw [← homA]; exact hF.1 i) ?_ c ?_
  · exact @Equiv.nontrivial _ _ (quotCongr (Z' := F.cycles 0) (B' := F.boundaries 0) rfl rfl).toEquiv hF.2
  · refine (hc.2.congr fun n => ?_)
    rw [div_eq_inv_mul]
    congr 2

/-! ## Reader B -/

theorem homB {R : Type u} [CommRing R] {len : ℕ} (F : ReaderB.FreeComplex R len) (i : ℕ) :
    Module.length R (F.homology i) = Module.length R (Q (cyc F.r F.D i) (bnd F.r F.D i)) :=
  length_quot_eq (by cases i <;> rfl) rfl

/-- Reader B's corollary, from the frozen `dutta_domain`. -/
theorem closure_B (hfroz : type_of% @OAI.Lech.dutta_domain.{u}) (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (hd : ringKrullDim R = d)
    (F : ReaderB.FreeComplex R d) (hF : F.IsShort)
    (eR chiInf : ℝ) (hR : ReaderB.IsHSMultiplicity R eR) (hF' : F.IsDuttaMultiplicity p chiInf) :
    eR ≤ chiInf := by
  rw [← LechHS.multiplicity_eq_B hR]
  have hd' : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞) := by rw [hd]; rfl
  refine core p d hd' F.r F.r_zero F.D F.D_comp hfroz
    (fun i => by rw [← homB]; exact hF.1 i) ?_ chiInf ?_
  · exact @Equiv.nontrivial _ _ (quotCongr (Z' := F.cycles 0) (B' := F.boundaries 0) rfl rfl).toEquiv hF.2
  · refine (hF'.2.congr fun n => ?_)
    congr 2

/-! ## Reader C -/

theorem homC {R : Type} [CommRing R] {len : ℕ} (F : ReaderC.FFComplex R len) (i : ℕ) :
    Module.length R (F.homology i) = Module.length R (Q (cyc F.rk F.diff i) (bnd F.rk F.diff i)) :=
  length_quot_eq (by cases i <;> rfl) rfl

theorem frobC {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] {len : ℕ} (F : ReaderC.FFComplex R len) (n : ℕ) :
    (F.frob p n).diff = Dn p F.rk F.diff n := by
  funext i
  change (F.diff i).map (fun x => x ^ (p ^ n)) = (F.diff i).map (iterateFrobenius R p n)
  congr 1

/-- Reader C's corollary, from the frozen `dutta_domain`. -/
theorem closure_C (hfroz : type_of% @OAI.Lech.dutta_domain.{0}) : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (p : ℕ) [CharP R p], p.Prime →
      ∀ (d : ℕ) (F : ReaderC.FFComplex R d), ReaderC.IsShortComplex F →
      ∀ (e c : ℝ), ReaderC.IsHSMultiplicity R d e → ReaderC.HasDuttaMultiplicity p F c → e ≤ c := by
  intro R _ _ _ _ _ p _ hp d F hF e c he hc
  have : Fact p.Prime := ⟨hp⟩
  rw [← LechHS.multiplicity_eq_C he]
  refine core p d he.1 F.rk F.rk_zero F.diff hF.1 hfroz
    (fun i => by rw [← homC]; exact hF.2.1 i) ?_ c ?_
  · have h : Nontrivial (F.homology 0) := not_subsingleton_iff_nontrivial.mp hF.2.2
    exact @Equiv.nontrivial _ _ (quotCongr (Z' := F.cycles 0) (B' := F.boundaries 0) rfl rfl).toEquiv h
  · refine (hc.2.congr fun n => ?_)
    congr 2

/-! ## The closures in the coverage form: frozen statement ⇒ reading -/

theorem A_dutta : (type_of% @OAI.Lech.dutta_domain.{0}) → (type_of% @ReaderA.reading_cor_dutta_domain) :=
  fun h => @closure_A h

theorem B_dutta : (type_of% @OAI.Lech.dutta_domain.{u}) → (type_of% @ReaderB.reading_dutta_domain.{u}) :=
  fun h => @closure_B h

theorem C_dutta : (type_of% @OAI.Lech.dutta_domain.{0}) → (type_of% @ReaderC.reading_dutta_domain_corollary) :=
  fun h => closure_C h

end TargetO.Lech

#print axioms TargetO.Lech.A_dutta
#print axioms TargetO.Lech.B_dutta
#print axioms TargetO.Lech.C_dutta
