import Checked.FSSep.SCellWC
import Checked.FSRev.RCell

/-! Falkner–Skan adverse pressure gradient with a free scaled coefficient, the overshooting branch that returns to the
edge value from above (run 2026-12-02T1828Z): the end condition of a chain that ends in the upper slow region (velocity
above one and below five quarters, shear negative and above minus half the excess of the velocity, stream function
above one half and at most four) and the enclosure it gives. Module `RUpBase`. -/

namespace Checked.FSRev.RUpBase
open Set Checked.Sim Checked.Sim.QPoly Checked.FSSep.SCellWC Checked.FSRev.RCell

/-- End of an upper slow chain: the last cell ends at `T` with 1 < p < 5/4, −(p − 1)/2 < q < 0, 1/2 < g ≤ 4. -/
def endUS (T : ℚ) (c : Cell) : Bool :=
  decide (c.t0 + c.h = T ∧ 1 < qeval c.pp c.h - c.r2 ∧ qeval c.pp c.h + c.r2 < 5 / 4 ∧
    qeval c.pq c.h + c.B < 0 ∧ -((qeval c.pp c.h - c.r2) - 1) / 2 < qeval c.pq c.h - c.B ∧
    1 / 2 < qeval c.pg c.h - c.r1 ∧ qeval c.pg c.h + c.r1 ≤ 4)

theorem endUS_q0 {K T : ℚ} {side : Cell → Bool} {Φ : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop}
    (hside : ∀ c, cellOK K T c = true → side c = true → ∀ {g p q : ℝ → ℝ}, SolC (K : ℝ) T c.t0 g p q →
      InBox c g p q → ∀ t ∈ Icc (c.t0 : ℝ) (c.t0 + c.h), Φ g p q t)
    (l : List Cell) (c : Cell) (hok : chainS K T side (endUS T) (c :: l) = true)
    {g p q : ℝ → ℝ} (hs : SolC (K : ℝ) T 0 g p q) (h0 : InBox c g p q) :
    (1 < p T ∧ p T < 5 / 4 ∧ q T < 0 ∧ -(p T - 1) / 2 < q T ∧ 1 / 2 < g T ∧ g T ≤ 4) ∧
      ∀ t ∈ Icc (c.t0 : ℝ) T, Φ g p q t := by
  obtain ⟨e, he, b1, b2, b3, hΦ⟩ := end_encl hside
    (fun e he => (of_decide_eq_true he).1) l c hok hs h0
  obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := of_decide_eq_true he
  have k1' : (1 : ℝ) < ((qeval e.pp e.h - e.r2 : ℚ) : ℝ) := by exact_mod_cast k1
  have k2' : ((qeval e.pp e.h + e.r2 : ℚ) : ℝ) < ((5 / 4 : ℚ) : ℝ) := by exact_mod_cast k2
  have k3' : ((qeval e.pq e.h + e.B : ℚ) : ℝ) < 0 := by exact_mod_cast k3
  have k4' : ((-((qeval e.pp e.h - e.r2) - 1) / 2 : ℚ) : ℝ) < ((qeval e.pq e.h - e.B : ℚ) : ℝ) := by
    exact_mod_cast k4
  have k5' : ((1 / 2 : ℚ) : ℝ) < ((qeval e.pg e.h - e.r1 : ℚ) : ℝ) := by exact_mod_cast k5
  have k6' : ((qeval e.pg e.h + e.r1 : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) := by exact_mod_cast k6
  push_cast at k1' k2' k3' k4' k5' k6'
  have a1 := abs_le.1 b1; have a2 := abs_le.1 b2; have a3 := abs_le.1 b3
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩, hΦ⟩

end Checked.FSRev.RUpBase
