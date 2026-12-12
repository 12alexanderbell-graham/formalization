import G3.Defs
import Closure.Bridge3Final

/-! # S: reader G's SIVP solutions are frozen SIVP solutions (run 2026-12-12T0428Z). Statement fixed.

Route: reader A's form (`ReaderLat3A.IsSIVPSolution (qaryPerp (colsOf A')) γ`, `lambdaLast` an `sInf` over real
families of the lattice) is equivalent to the frozen `IsSIVP` by run 2026-12-11T1028Z's `Bridge3Final.sivpKernel_A`;
reader G's form (`ReaderLat3G.IsSIVPSolution`: integer vectors, `ZMOD q` kernel condition, and `‖z_i‖ ≤ γ r` for every
`r` that bounds some independent family of the lattice) gives reader A's: the set in `lambdaLast` is nonempty (`z`
itself) and every real family of `qaryPerp` is a family of integer vectors (`le_csInf`, `γ > 0`). -/

namespace G3

open QL QL.Common QL.P03

theorem s_cols {k N q : ℕ} [NeZero q] (A : Fin k → Fin N → Fin q) :
    Bridge3.colsOf (Matrix.of fun r i => (((A r i : Fin q) : ℕ) : ZMod q)) = fun i r => A r i := by
  funext i r
  apply Fin.ext
  simp [Bridge3.colsOf, ZMod.val_natCast, Nat.mod_eq_of_lt (A r i).isLt]

theorem s_inLattice {k N q : ℕ} (A : Fin k → Fin N → Fin q) (v : Fin N → ℤ)
    (h : ReaderLat3G.inLattice A v) : ∀ r : Fin k, (∑ i, (((A r i : Fin q) : ℕ) : ℤ) * v i) % (q : ℤ) = 0 := by
  intro r
  have := h r
  unfold Int.ModEq at this
  simpa using this

theorem s_eNorm {N : ℕ} (v : Fin N → ℤ) :
    ReaderLat3A.eNorm (fun l => (v l : ℝ)) = ReaderLat3G.vecNorm v := rfl

theorem sivp_G {k N q : ℕ} (hq : 2 ≤ q) (A : Fin k → Fin N → Fin q) (γ : ℝ) (hγ : 1 ≤ γ)
    (z : Fin N → Fin N → ℤ) (h : ReaderLat3G.IsSIVPSolution γ A z) :
    IsSIVP γ (kernelLattice (Matrix.of fun r i => (((A r i : Fin q) : ℕ) : ZMod q))) (zQ z) := by
  have : NeZero q := ⟨by omega⟩
  have hγ0 : (0 : ℝ) < γ := by linarith
  have key : zQ z = fun i j => (z i j : ℚ) := rfl
  rw [key, Bridge3Final.sivpKernel_A, s_cols]
  obtain ⟨hlat, hind, hnorm⟩ := h
  refine ⟨hind, fun i => ⟨⟨z i, rfl, s_inLattice A (z i) (hlat i)⟩, ?_⟩⟩
  unfold ReaderLat3A.lambdaLast
  obtain ⟨R, hR⟩ := (Set.finite_range fun j => ReaderLat3G.vecNorm (z j)).bddAbove
  have hne : {r : ℝ | ∃ v : Fin N → (Fin N → ℝ), LinearIndependent ℝ v ∧
      ∀ i, v i ∈ ReaderLat3A.qaryPerp (fun i r => A r i) ∧ ReaderLat3A.eNorm (v i) ≤ r}.Nonempty := by
    refine ⟨R, fun j l => (z j l : ℝ), hind, fun j => ⟨⟨z j, rfl, s_inLattice A (z j) (hlat j)⟩, ?_⟩⟩
    rw [s_eNorm]
    exact hR ⟨j, rfl⟩
  have hle : ReaderLat3A.eNorm (fun l => (z i l : ℝ)) / γ ≤ sInf {r : ℝ | ∃ v : Fin N → (Fin N → ℝ),
      LinearIndependent ℝ v ∧ ∀ i, v i ∈ ReaderLat3A.qaryPerp (fun i r => A r i) ∧
        ReaderLat3A.eNorm (v i) ≤ r} := by
    apply le_csInf hne
    rintro r ⟨v, hv, hvr⟩
    choose w hw hwc using fun j => (hvr j).1
    have hvw : v = fun j c => ((w j c : ℤ) : ℝ) := funext hw
    subst hvw
    have hwl : ∀ j, ReaderLat3G.inLattice A (w j) := by
      intro j c
      have := hwc j c
      unfold Int.ModEq
      simpa using this
    have hwn : ∀ j, ReaderLat3G.vecNorm (w j) ≤ r := by
      intro j
      rw [← s_eNorm]
      exact (hvr j).2
    have := hnorm r ⟨w, hwl, hv, hwn⟩ i
    rw [div_le_iff₀ hγ0, s_eNorm]
    linarith
  rw [div_le_iff₀ hγ0] at hle
  linarith

end G3

#print axioms G3.sivp_G
