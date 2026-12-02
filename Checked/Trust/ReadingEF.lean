import Checked.Trust.Reading
import Checked.Trust.JunkImmaterial
import Checked.Chemistry.RKAcentric
import Checked.Chemistry.PRAcentric
import Checked.Chemistry.PR78Acentric
import Checked.Chemistry.SRKAcentric
import Checked.Sim.Duffing
import Checked.Sim.MichaelisMenten
import Checked.Sim.Robertson
import Checked.Sim.RobLong

/-!
# Readers E's and F's disagreements do not reach any headline that uses the disputed definitions
(run 2026-12-02T1428Z, part 3 (a) of `runs/2026-11-27T1028Z/README.md`)

Readers E and F (run 2026-11-27T0228Z, from memory) wrote their own specifications of the program's
critical-point condition `IsCriticalIsotherm`, its equal-area condition `IsMaxwellCoexistence` and (reader F) the
three ODE solution predicates `IsDuffingSolution`, `IsMMSolution`, `IsRobSolution`. The program's definitions do
not meet them (`Checked.Trust.SpecAgreement.not_meets_*_E/F`): Lean's junk values (`deriv` is zero where no
derivative exists, `∫` is zero for a non-integrable function) for the two chemistry conditions, and an empty time
interval (`T < 0`) for the ODE predicates, which reader F's specification excludes and the program's admits.

For every headline that uses one of these definitions, this file proves the obligation `reading% headline, d, S`
(`Checked/Trust/Reading.lean`): with `d` replaced by any predicate meeting the reader's specification `S`, the
headline's statement says exactly what it says with `d`. So the disagreements do not reach any listed headline:
* the chemistry headlines use the two conditions only for a generalized cubic isotherm `cubicP R a b u w T` at
  volumes above the co-volume, with `0 < b` and `(u, w)` one of `(0, 0)`, `(1, 0)`, `(2, −1)`; there the two
  conditions and the readers' specifications agree (`Checked/Trust/JunkImmaterial.lean`); the gas volume is above
  the co-volume because both readings and the program's condition order the volumes;
* the simulator headlines fix a positive final time, where reader F's specification and the program's predicate
  agree (`pins_*_F`, which assume `0 ≤ T`).
-/

namespace Checked.Trust.Reading

open Checked.Chemistry.CubicEOS Checked.Chemistry.Coexistence Checked.Trust.JunkImmaterial
  Checked.Trust.SpecAgreement Checked.Trust.SecondReadingSpecE Checked.Trust.SecondReadingSpecF
  Checked.Sim.Duffing Checked.Sim.MichaelisMenten Checked.Sim.Robertson

/-! ## Agreement at the states the headlines use -/

lemma crit_iff_E (P : (ℝ → ℝ) → ℝ → Prop) (h : CriticalSpecE P) (R a b u w T v : ℝ) (hv : b < v)
    (hD : v ^ 2 + u * b * v + w * b ^ 2 ≠ 0) :
    P (cubicP R a b u w T) v ↔ IsCriticalIsotherm (cubicP R a b u w T) v :=
  pins_IsCriticalIsotherm_E P h _ v (cubicP_diff R a b u w T v hv hD) (cubicP_deriv_diff R a b u w T v hv hD)

lemma crit_iff_F (P : (ℝ → ℝ) → ℝ → Prop) (h : CriticalSpecF P) (R a b u w T v : ℝ) (hv : b < v)
    (hD : v ^ 2 + u * b * v + w * b ^ 2 ≠ 0) :
    P (cubicP R a b u w T) v ↔ IsCriticalIsotherm (cubicP R a b u w T) v :=
  pins_IsCriticalIsotherm_F P h _ v (cubicP_diff R a b u w T v hv hD) (cubicP_deriv_diff R a b u w T v hv hD)

lemma coex_iff_E (P : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop) (h : CoexistenceSpecE P) (R a b u w T vl vg ps : ℝ)
    (hb : 0 < b) (hu : -2 < u) (h1 : 0 < 1 + u + w) (hl : b < vl) :
    P (cubicP R a b u w T) vl vg ps ↔ IsMaxwellCoexistence (cubicP R a b u w T) vl vg ps := by
  constructor
  · intro hp
    have hg : b < vg := hl.trans ((h.iff_ _ _ _ _).1 hp).1
    exact (coexistence_agrees_E P h R a b u w T vl vg ps hb hu h1 hl hg).1 hp
  · exact coexistence_agrees_of_liquid_E P h R a b u w T vl vg ps hb hu h1 hl

lemma coex_iff_F (P : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop) (h : CoexistenceSpecF P) (R a b u w T vl vg ps : ℝ)
    (hb : 0 < b) (hu : -2 < u) (h1 : 0 < 1 + u + w) (hl : b < vl) :
    P (cubicP R a b u w T) vl vg ps ↔ IsMaxwellCoexistence (cubicP R a b u w T) vl vg ps := by
  constructor
  · intro hp
    have hg : b < vg := hl.trans ((h.iff_equal_area _ _ _ _).1 hp).1
    exact (coexistence_agrees_F P h R a b u w T vl vg ps hb hu h1 hl hg).1 hp
  · exact coexistence_agrees_of_liquid_F P h R a b u w T vl vg ps hb hu h1 hl

/-- The critical-point condition at a volume above the co-volume, for the three cubic families used. -/
lemma crit_E (P : (ℝ → ℝ) → ℝ → Prop) (h : CriticalSpecE P) (R a b u w T v : ℝ) (hb : 0 < b)
    (hu : -2 < u) (h1 : 0 < 1 + u + w) (hv : b < v) :
    P (cubicP R a b u w T) v ↔ IsCriticalIsotherm (cubicP R a b u w T) v :=
  crit_iff_E P h R a b u w T v hv (denom_pos b u w v hb hu h1 hv.le).ne'

lemma crit_F (P : (ℝ → ℝ) → ℝ → Prop) (h : CriticalSpecF P) (R a b u w T v : ℝ) (hb : 0 < b)
    (hu : -2 < u) (h1 : 0 < 1 + u + w) (hv : b < v) :
    P (cubicP R a b u w T) v ↔ IsCriticalIsotherm (cubicP R a b u w T) v :=
  crit_iff_F P h R a b u w T v hv (denom_pos b u w v hb hu h1 hv.le).ne'

/-! ## `isCritical_iff`, `exists_unique_critical`, `vdW_constants`, `rk_constants`, `pr_constants` -/

namespace Chemistry.CubicEOS

theorem isCritical_iff.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.isCritical_iff, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun T => forall_congr' fun v => forall_congr' fun _ =>
    forall_congr' fun hv => forall_congr' fun hD => ?_
  rw [crit_iff_E P hP R a b u w T v hv hD.ne']

theorem isCritical_iff.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.isCritical_iff, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun T => forall_congr' fun v => forall_congr' fun _ =>
    forall_congr' fun hv => forall_congr' fun hD => ?_
  rw [crit_iff_F P hP R a b u w T v hv hD.ne']

theorem exists_unique_critical.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.exists_unique_critical, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun hu => forall_congr' fun h1 => ?_
  exact existsUnique_congr fun p => and_congr_right fun _ => and_congr_right fun hv =>
    crit_E P hP R a b u w p.1 p.2 hb hu h1 hv

theorem exists_unique_critical.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.exists_unique_critical, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun hu => forall_congr' fun h1 => ?_
  exact existsUnique_congr fun p => and_congr_right fun _ => and_congr_right fun hv =>
    crit_F P hP R a b u w p.1 p.2 hb hu h1 hv

theorem vdW_constants.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.vdW_constants, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_E P hP R a b 0 0 T v hb (by norm_num) (by norm_num) hv]

theorem vdW_constants.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.vdW_constants, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_F P hP R a b 0 0 T v hb (by norm_num) (by norm_num) hv]

theorem rk_constants.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.rk_constants, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_E P hP R a b 1 0 T v hb (by norm_num) (by norm_num) hv]

theorem rk_constants.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.rk_constants, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_F P hP R a b 1 0 T v hb (by norm_num) (by norm_num) hv]

theorem pr_constants.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.pr_constants, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_E P hP R a b 2 (-1) T v hb (by norm_num) (by norm_num) hv]

theorem pr_constants.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.pr_constants, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_F P hP R a b 2 (-1) T v hb (by norm_num) (by norm_num) hv]

end Chemistry.CubicEOS

/-! ## The van der Waals coexistence headlines -/

namespace Chemistry.Coexistence

theorem vdW_coexistence_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

theorem vdW_coexistence_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

theorem vdW_coexistence_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun vl =>
    forall_congr' fun vg => forall_congr' fun ps => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

theorem vdW_coexistence_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun vl =>
    forall_congr' fun vg => forall_congr' fun ps => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

end Chemistry.Coexistence

/-! ## Redlich–Kwong, Peng–Robinson (1976, 1978) and Soave–Redlich–Kwong at reduced temperature 0.7

Each family has a `_unique` statement (hypotheses: a critical state above the co-volume and a coexistence state
with liquid volume above it) and an `_exists` statement (hypothesis: the critical state). -/

namespace Chemistry.RKAcentric

theorem rk_coexistence_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

theorem rk_coexistence_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

theorem rk_coexistence_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

theorem rk_coexistence_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

theorem rk_coexistence_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

theorem rk_coexistence_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

theorem rk_coexistence_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

theorem rk_coexistence_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

end Chemistry.RKAcentric

/-- The `_unique` statements of the PR, PR78 and SRK families share one shape:
`∀ R ac b Tc vc vl vg ps, 0 < ac → 0 < b → b < vc → crit → b < vl → coex → …`. -/
macro "unique_crit " lem:ident u:term:max w:term:max : tactic => `(tactic| (
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [$lem P hP R _ b $u $w Tc vc hb (by norm_num) (by norm_num) hvc]))

macro "unique_coex " lem:ident u:term:max w:term:max : tactic => `(tactic| (
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [$lem P hP R _ b $u $w _ vl vg ps hb (by norm_num) (by norm_num) hl]))

/-- The `_exists` statements: `∀ R ac b Tc vc, 0 < ac → 0 < b → b < vc → crit → ∃ vl vg ps, b < vl ∧ coex ∧ …`. -/
macro "exists_crit " lem:ident u:term:max w:term:max : tactic => `(tactic| (
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [$lem P hP R _ b $u $w Tc vc hb (by norm_num) (by norm_num) hvc]))

macro "exists_coex " lem:ident u:term:max w:term:max : tactic => `(tactic| (
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' ($lem P hP R _ b $u $w _ vl vg ps hb (by norm_num) (by norm_num) hl)))

namespace Chemistry.PRAcentric

theorem pr_omega1_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsCriticalIsotherm, CriticalSpecE := by
  unique_crit crit_E 2 (-1)
theorem pr_omega1_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsCriticalIsotherm, CriticalSpecF := by
  unique_crit crit_F 2 (-1)
theorem pr_omega1_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  unique_coex coex_iff_E 2 (-1)
theorem pr_omega1_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  unique_coex coex_iff_F 2 (-1)
theorem pr_omega1_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsCriticalIsotherm, CriticalSpecE := by
  exists_crit crit_E 2 (-1)
theorem pr_omega1_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsCriticalIsotherm, CriticalSpecF := by
  exists_crit crit_F 2 (-1)
theorem pr_omega1_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  exists_coex coex_iff_E 2 (-1)
theorem pr_omega1_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  exists_coex coex_iff_F 2 (-1)

end Chemistry.PRAcentric

namespace Chemistry.PR78Acentric

theorem pr78_omega1_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsCriticalIsotherm, CriticalSpecE := by
  unique_crit crit_E 2 (-1)
theorem pr78_omega1_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsCriticalIsotherm, CriticalSpecF := by
  unique_crit crit_F 2 (-1)
theorem pr78_omega1_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  unique_coex coex_iff_E 2 (-1)
theorem pr78_omega1_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  unique_coex coex_iff_F 2 (-1)
theorem pr78_omega1_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsCriticalIsotherm, CriticalSpecE := by
  exists_crit crit_E 2 (-1)
theorem pr78_omega1_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsCriticalIsotherm, CriticalSpecF := by
  exists_crit crit_F 2 (-1)
theorem pr78_omega1_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  exists_coex coex_iff_E 2 (-1)
theorem pr78_omega1_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  exists_coex coex_iff_F 2 (-1)

end Chemistry.PR78Acentric

namespace Chemistry.SRKAcentric

theorem srk_omega1_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsCriticalIsotherm, CriticalSpecE := by
  unique_crit crit_E 1 0
theorem srk_omega1_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsCriticalIsotherm, CriticalSpecF := by
  unique_crit crit_F 1 0
theorem srk_omega1_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  unique_coex coex_iff_E 1 0
theorem srk_omega1_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  unique_coex coex_iff_F 1 0
theorem srk_omega1_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsCriticalIsotherm, CriticalSpecE := by
  exists_crit crit_E 1 0
theorem srk_omega1_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsCriticalIsotherm, CriticalSpecF := by
  exists_crit crit_F 1 0
theorem srk_omega1_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  exists_coex coex_iff_E 1 0
theorem srk_omega1_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  exists_coex coex_iff_F 1 0

end Chemistry.SRKAcentric

/-! ## The simulator headlines (reader F): every final time is positive -/

namespace Sim.Duffing

theorem duffing_first_zero_sol.IsDuffingSolution_F :
    reading% Checked.Sim.Duffing.duffing_first_zero_sol, IsDuffingSolution, DuffingSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsDuffingSolution_F P hP]

theorem duffing_solution_exists.IsDuffingSolution_F :
    reading% Checked.Sim.Duffing.duffing_solution_exists, IsDuffingSolution, DuffingSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsDuffingSolution_F P hP]

end Sim.Duffing

namespace Sim.MichaelisMenten

theorem mm_half_conversion.IsMMSolution_F :
    reading% Checked.Sim.MichaelisMenten.mm_half_conversion, IsMMSolution, MMSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsMMSolution_F P hP]

theorem mm_solution_exists.IsMMSolution_F :
    reading% Checked.Sim.MichaelisMenten.mm_solution_exists, IsMMSolution, MMSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsMMSolution_F P hP]

end Sim.MichaelisMenten

namespace Sim.Robertson

theorem rob_state40.IsRobSolution_F :
    reading% Checked.Sim.Robertson.rob_state40, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

theorem rob_exists.IsRobSolution_F :
    reading% Checked.Sim.Robertson.rob_exists, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

end Sim.Robertson

namespace Sim.RobLong

theorem rob_state1e11.IsRobSolution_F :
    reading% Checked.Sim.RobLong.rob_state1e11, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

theorem rob_printed_y3_low.IsRobSolution_F :
    reading% Checked.Sim.RobLong.rob_printed_y3_low, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

theorem rob_exists_1e11.IsRobSolution_F :
    reading% Checked.Sim.RobLong.rob_exists_1e11, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

end Sim.RobLong

/-! ## Control: the obligation bites where a disagreement does reach a statement

A statement about the empty time interval `T = −1`, where reader F's specification and the program's predicate
differ, has a false reading obligation. (Not a headline; it shows that a proof of `reading%` is not available for
free.) -/

namespace Control

/-- The program's Duffing predicate holds at the final time `−1` (the interval `[0, −1]` is empty). -/
theorem duffing_at_negative_time : ∃ x : ℝ → ℝ, Checked.Sim.Duffing.IsDuffingSolution 0 0 0 0 (-1) x :=
  ⟨fun _ => 0, duffing_empty⟩

theorem duffing_at_negative_time_reached :
    ¬ (reading% Checked.Trust.Reading.Control.duffing_at_negative_time, IsDuffingSolution, DuffingSpecF) := by
  intro h
  let P : ℝ → ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → Prop := fun k β x₀ v₀ T x =>
    0 ≤ T ∧ ∃ x' x'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (x' t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x' (x'' t) (Set.Icc 0 T) t) ∧
      x 0 = x₀ ∧ x' 0 = v₀ ∧ ∀ t ∈ Set.Icc 0 T, x'' t = -(k * x t + β * x t ^ 3)
  obtain ⟨x, hx⟩ := (h P ⟨fun _ _ _ _ _ _ => Iff.rfl⟩).2 duffing_at_negative_time
  exact absurd hx.1 (by norm_num)

end Control

end Checked.Trust.Reading
