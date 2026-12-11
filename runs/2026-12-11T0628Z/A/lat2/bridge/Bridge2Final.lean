import Closure.Bridge2Basic
import Closure.Bridge2Nd
import Closure.Bridge2Eta
import Closure.Bridge2Sis
import Closure.Bridge2RlA
import Closure.Bridge2RlB

/-! # A5 paper 2: definitional bridges between Anthropic's frozen definitions and readers A and B

Run 2026-12-11T0628Z (auditor). Assembled: each statement below is the text of `Bridge2Iface.lean`, elaborated afresh
and closed by the writers' theorem of the same name. Each statement says that a frozen notion (`PaperDefs/P02.lean`,
`PaperDefs/Common/Lattices.lean`, `Encodings.lean`, `Probability.lean` at Anthropic's pin 6bb031d7) is the same as
the blind reader's notion of the same printed object of paper 2 (Theorems A, B, C, Corollary 18.2). A false statement
here would be a meaning gap. `gapB_defect` instead tests a suspected defect of reader B's GapSVP circuit condition.

Conventions: a basis is the columns of `B` on every side. -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2Final

open Bridge2

/-! ## 1. The lattice of a basis, and its successive minima -/

theorem lat_A {n : ℕ} (B : RatMatrix n n) :
    ev '' (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) = ReaderLat2A.latOf B := by
  exact Bridge2.lat_A ..

theorem lat_B {n : ℕ} (B : RatMatrix n n) : subB (latticeOf B) = ReaderLat2B.latt B := by
  exact Bridge2.lat_B ..

theorem min_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (j : ℕ) :
    successiveMinimum (latticeOf B) j = ReaderLat2A.minimum (ReaderLat2A.latOf B) j := by
  exact Bridge2.min_A ..

theorem min_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (j : ℕ) :
    successiveMinimum (latticeOf B) j = ReaderLat2B.succMin (ReaderLat2B.latt B) j := by
  exact Bridge2.min_B ..

/-! ## 2. Approximating the filtration by minima (Definition 1.2), SVP, SIVP, CVP -/

theorem filt_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (MinimaFiltration n γ).IsSolution B v ↔ ReaderLat2A.ApproxFiltration (ReaderLat2A.latOf B) (rvs v) γ := by
  exact Bridge2.filt_A ..

theorem filt_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (MinimaFiltration n γ).IsSolution B v ↔ ReaderLat2B.ApproxFilt (ReaderLat2B.latt B) (rvs v) γ := by
  exact Bridge2.filt_B ..

theorem svp_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : RatVector n) :
    (SVP n γ).IsSolution B v ↔ ReaderLat2A.SVPsol (ReaderLat2A.latOf B) γ (rv v) := by
  exact Bridge2.svp_A ..

theorem sivp_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (SIVP n γ).IsSolution B v ↔ ReaderLat2A.SIVPsol (ReaderLat2A.latOf B) γ (rvs v) := by
  exact Bridge2.sivp_A ..

theorem sivp_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (v : Fin n → RatVector n) :
    (SIVP n γ).IsSolution B v ↔ ReaderLat2B.SolvesSIVP (ReaderLat2B.latt B) (rvs v) γ := by
  exact Bridge2.sivp_B ..

theorem cvp_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (t v : RatVector n) :
    (CVP n γ).IsSolution (B, t) v ↔ ReaderLat2A.CVPsol (ReaderLat2A.latOf B) γ (rv t) (rv v) := by
  exact Bridge2.cvp_A ..

theorem cvp_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (t v : RatVector n) :
    (CVP n γ).IsSolution (B, t) v ↔ (rv v ∈ ReaderLat2B.latt B ∧
      ReaderLat2B.vnorm (rv v - rv t) ≤ γ * ⨅ x : ReaderLat2B.latt B, ReaderLat2B.vnorm (x.1 - rv t)) := by
  exact Bridge2.cvp_B ..

/-! ## 3. The normalized determinant and Hermite-SVP (Definition 12.1) -/

theorem nd_A {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = ReaderLat2A.ndOf B := by
  exact Bridge2.nd_A ..

theorem nd_B {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    normalizedDet (latticeOf B) = ReaderLat2B.nd B := by
  exact Bridge2.nd_B ..

theorem hsvp_A {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ) (v : RatVector n) :
    (HSVP n g).IsSolution B v ↔
      rv v ∈ ReaderLat2A.latOf B ∧ rv v ≠ 0 ∧ ReaderLat2A.eucl (rv v) ≤ g * ReaderLat2A.ndOf B := by
  exact Bridge2.hsvp_A ..

theorem hsvp_B {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ) (v : RatVector n) :
    (HSVP n g).IsSolution B v ↔
      rv v ∈ ReaderLat2B.latt B ∧ rv v ≠ 0 ∧ ReaderLat2B.vnorm (rv v) ≤ g * ReaderLat2B.nd B := by
  exact Bridge2.hsvp_B ..

theorem hsvpDual_A {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ)
    (v : RatVector n) :
    (HermiteSVPOrDual n g).IsSolution B (v, true) ↔
      rv v ∈ ReaderLat2A.dualSet (ReaderLat2A.latOf B) ∧ rv v ≠ 0 ∧
        ReaderLat2A.eucl (rv v) ≤ g / ReaderLat2A.ndOf B := by
  exact Bridge2.hsvpDual_A ..

theorem hsvpDual_B {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) (hB : HasIndependentColumns B) (g : ℝ)
    (v : RatVector n) :
    (HermiteSVPOrDual n g).IsSolution B (v, true) ↔
      rv v ∈ ReaderLat2B.dualIn (ReaderLat2B.latt B) ∧ rv v ≠ 0 ∧ ReaderLat2B.vnorm (rv v) ≤ g / ReaderLat2B.nd B := by
  exact Bridge2.hsvpDual_B ..

/-! ## 4. The smoothing parameter, and the vectors of Theorems A and C -/

theorem eta_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hL : L ≤ latticeOf B) (ε : ℝ) (hε : 0 < ε) :
    smoothingParameter ε L = ReaderLat2A.smoothing ε (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) := by
  exact Bridge2.eta_A ..

theorem eta_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hL : L ≤ latticeOf B) (ε : ℝ) (hε : 0 < ε) :
    smoothingParameter ε L = ReaderLat2B.eta ε (subB L) := by
  exact Bridge2.eta_B ..

theorem cover_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ c ε : ℝ) (hε : 0 < ε)
    (v : Fin n → RatVector n) :
    (AllSublattices n γ c ε).IsSolution B v ↔
      ReaderLat2A.ApproxFiltration (ReaderLat2A.latOf B) (rvs v) γ ∧
        ReaderLat2A.SmoothCover (ReaderLat2A.latOf B) (rvs v) (fun L' => c * ReaderLat2A.smoothing ε L') := by
  exact Bridge2.cover_A ..

theorem cover_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ c ε : ℝ) (hε : 0 < ε)
    (v : Fin n → RatVector n) :
    (AllSublattices n γ c ε).IsSolution B v ↔
      ReaderLat2B.ApproxFilt (ReaderLat2B.latt B) (rvs v) γ ∧
        ReaderLat2B.SmoothCover (ReaderLat2B.latt B) (rvs v) (fun L' => c * ReaderLat2B.eta ε L') := by
  exact Bridge2.cover_B ..

/-! ## 5. SIS (Definition 1.1) and GapSVP -/

theorem sis_A {n m q : ℕ} [NeZero q] (βsq : ℕ) (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) :
    (SIS n m q √βsq).IsSolution A z ↔ ReaderLat2A.SISsol n m q βsq (fun i j => zf (A i j)) z := by
  exact Bridge2.sis_A ..

theorem sis_B {n m q : ℕ} [NeZero q] (βsq : ℕ) (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) :
    (SIS n m q √βsq).IsSolution A z ↔ ReaderLat2B.IsSISSol m q βsq n (fun i j => zf (A i j)) z := by
  exact Bridge2.sis_B ..

theorem gap_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (d : ℚ) (hd : 0 < d) (ans : Bool) :
    (GapSVP n γ).IsSolution (B, d) ans ↔ ReaderLat2A.GapSVPcorrect (ReaderLat2A.latOf B) γ d ans := by
  exact Bridge2.gap_A ..

/-- Suspected reader-B defect: its GapSVP circuit must be right with probability `2/3` on gap instances too, where no
answer is right, so for `γ' > 1` and a bit bound admitting the instance `(1, 1/γ')` no circuit satisfies it. -/
theorem gapB_defect (G : ReaderLat2B.GateSet) (m : ℕ) (γ' : ℚ) (hγ : 1 < γ') (b : ℕ)
    (hb : ReaderLat2B.bitLen (ReaderLat2B.matList (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ), γ'⁻¹) ≤ b)
    (D : ReaderLat2B.Circuit) : ¬ ReaderLat2B.IsGapSVPCircuit G m γ' b D := by
  exact Bridge2.gapB_defect ..

/-! ## 6. Random lattices (Definition 12.2) -/

theorem rl_A {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hH : ReaderLat2A.IsHNF H) :
    randomLattice n (H.map (↑)) =
      ReaderLat2A.Wweight n H / ∑' H' : {H' : Matrix (Fin n) (Fin n) ℤ // ReaderLat2A.IsHNF H'}, ReaderLat2A.Wweight n H'.1 := by
  exact Bridge2.rl_A ..

theorem rlSupp_A {n : ℕ} (B : RatMatrix n n) (hB : randomLattice n B ≠ 0) :
    ∃ H, ReaderLat2A.IsHNF H ∧ B = ReaderLat2A.hnfQ H := by
  exact Bridge2.rlSupp_A ..

theorem rl_B {n : ℕ} (L : ReaderLat2B.FiniteIdx n) :
    randomLattice n (ReaderLat2B.hnfQ (ReaderLat2B.hnf L.1)) =
      ReaderLat2B.wnWeight n L / ∑' L' : ReaderLat2B.FiniteIdx n, ReaderLat2B.wnWeight n L' := by
  exact Bridge2.rl_B ..

theorem rlSupp_B {n : ℕ} (B : RatMatrix n n) (hB : randomLattice n B ≠ 0) :
    ∃ L : ReaderLat2B.FiniteIdx n, B = ReaderLat2B.hnfQ (ReaderLat2B.hnf L.1) := by
  exact Bridge2.rlSupp_B ..

theorem hnfInj_B {n : ℕ} : Function.Injective fun L : ReaderLat2B.FiniteIdx n => ReaderLat2B.hnf L.1 := by
  exact Bridge2.hnfInj_B ..

end Bridge2Final

#print axioms Bridge2Final.lat_A
#print axioms Bridge2Final.lat_B
#print axioms Bridge2Final.min_A
#print axioms Bridge2Final.min_B
#print axioms Bridge2Final.filt_A
#print axioms Bridge2Final.filt_B
#print axioms Bridge2Final.svp_A
#print axioms Bridge2Final.sivp_A
#print axioms Bridge2Final.sivp_B
#print axioms Bridge2Final.cvp_A
#print axioms Bridge2Final.cvp_B
#print axioms Bridge2Final.nd_A
#print axioms Bridge2Final.nd_B
#print axioms Bridge2Final.hsvp_A
#print axioms Bridge2Final.hsvp_B
#print axioms Bridge2Final.hsvpDual_A
#print axioms Bridge2Final.hsvpDual_B
#print axioms Bridge2Final.eta_A
#print axioms Bridge2Final.eta_B
#print axioms Bridge2Final.cover_A
#print axioms Bridge2Final.cover_B
#print axioms Bridge2Final.sis_A
#print axioms Bridge2Final.sis_B
#print axioms Bridge2Final.gap_A
#print axioms Bridge2Final.gapB_defect
#print axioms Bridge2Final.rl_A
#print axioms Bridge2Final.rlSupp_A
#print axioms Bridge2Final.rl_B
#print axioms Bridge2Final.rlSupp_B
#print axioms Bridge2Final.hnfInj_B
