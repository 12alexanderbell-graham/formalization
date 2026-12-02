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
headline's statement is still proved. It is derived from a stronger lemma (`…_iff`): at the states each headline
talks about, the reader's predicate and the program's definition are equivalent, so the statement read either way is
the same statement up to that equivalence. So the disagreements do not make any listed headline false for these
readers:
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

/-! ## The readers' specifications are met by some predicate (so no reading below is vacuous) -/

namespace Nonempty

theorem SecondReadingSpecE.CriticalSpecE : spec_nonempty% CriticalSpecE := ⟨_, ⟨fun _ _ => Iff.rfl⟩⟩
theorem SecondReadingSpecF.CriticalSpecF : spec_nonempty% CriticalSpecF := ⟨_, ⟨fun _ _ => Iff.rfl⟩⟩
theorem SecondReadingSpecE.CoexistenceSpecE : spec_nonempty% CoexistenceSpecE :=
  ⟨_, ⟨fun _ _ _ _ => Iff.rfl⟩⟩
theorem SecondReadingSpecF.CoexistenceSpecF : spec_nonempty% CoexistenceSpecF :=
  ⟨_, ⟨fun _ _ _ _ => Iff.rfl⟩⟩
theorem SecondReadingSpecF.DuffingSpecF : spec_nonempty% DuffingSpecF :=
  ⟨_, ⟨fun _ _ _ _ _ _ => Iff.rfl⟩⟩
theorem SecondReadingSpecF.MMSpecF : spec_nonempty% MMSpecF :=
  ⟨_, ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩
theorem SecondReadingSpecF.RobSpecF : spec_nonempty% RobSpecF :=
  ⟨_, ⟨fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩

end Nonempty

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

lemma isCritical_iff.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.CubicEOS.isCritical_iff, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun T => forall_congr' fun v => forall_congr' fun _ =>
    forall_congr' fun hv => forall_congr' fun hD => ?_
  rw [crit_iff_E P hP R a b u w T v hv hD.ne']

lemma isCritical_iff.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.CubicEOS.isCritical_iff, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun T => forall_congr' fun v => forall_congr' fun _ =>
    forall_congr' fun hv => forall_congr' fun hD => ?_
  rw [crit_iff_F P hP R a b u w T v hv hD.ne']

lemma exists_unique_critical.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.CubicEOS.exists_unique_critical, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun hu => forall_congr' fun h1 => ?_
  exact existsUnique_congr fun p => and_congr_right fun _ => and_congr_right fun hv =>
    crit_E P hP R a b u w p.1 p.2 hb hu h1 hv

lemma exists_unique_critical.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.CubicEOS.exists_unique_critical, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun u =>
    forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun hu => forall_congr' fun h1 => ?_
  exact existsUnique_congr fun p => and_congr_right fun _ => and_congr_right fun hv =>
    crit_F P hP R a b u w p.1 p.2 hb hu h1 hv

lemma vdW_constants.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.CubicEOS.vdW_constants, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_E P hP R a b 0 0 T v hb (by norm_num) (by norm_num) hv]

lemma vdW_constants.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.CubicEOS.vdW_constants, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_F P hP R a b 0 0 T v hb (by norm_num) (by norm_num) hv]

lemma rk_constants.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.CubicEOS.rk_constants, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_E P hP R a b 1 0 T v hb (by norm_num) (by norm_num) hv]

lemma rk_constants.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.CubicEOS.rk_constants, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_F P hP R a b 1 0 T v hb (by norm_num) (by norm_num) hv]

lemma pr_constants.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.CubicEOS.pr_constants, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_E P hP R a b 2 (-1) T v hb (by norm_num) (by norm_num) hv]

lemma pr_constants.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.CubicEOS.pr_constants, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun T =>
    forall_congr' fun v => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hv => ?_
  rw [crit_F P hP R a b 2 (-1) T v hb (by norm_num) (by norm_num) hv]

end Chemistry.CubicEOS

/-! ## The van der Waals coexistence headlines -/

namespace Chemistry.Coexistence

lemma vdW_coexistence_exists.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.Coexistence.vdW_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

lemma vdW_coexistence_exists.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.Coexistence.vdW_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

lemma vdW_coexistence_unique.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.Coexistence.vdW_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun vl =>
    forall_congr' fun vg => forall_congr' fun ps => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

lemma vdW_coexistence_unique.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.Coexistence.vdW_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun a => forall_congr' fun b => forall_congr' fun vl =>
    forall_congr' fun vg => forall_congr' fun ps => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hb => forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R a b 0 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

end Chemistry.Coexistence

/-! ## Redlich–Kwong, Peng–Robinson (1976, 1978) and Soave–Redlich–Kwong at seven tenths of the critical temperature

Each family has a `_unique` statement (hypotheses: a critical state above the co-volume and a coexistence state
with liquid volume above it) and an `_exists` statement (hypothesis: the critical state). -/

namespace Chemistry.RKAcentric

lemma rk_coexistence_unique.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

lemma rk_coexistence_unique.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

lemma rk_coexistence_unique.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

lemma rk_coexistence_unique.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]

lemma rk_coexistence_exists.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

lemma rk_coexistence_exists.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]

lemma rk_coexistence_exists.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

lemma rk_coexistence_exists.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun A => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

end Chemistry.RKAcentric



namespace Chemistry.PRAcentric

lemma pr_omega1_unique.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr_omega1_unique.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr_omega1_unique.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl]
lemma pr_omega1_unique.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl]
lemma pr_omega1_exists.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr_omega1_exists.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr_omega1_exists.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl)
lemma pr_omega1_exists.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl)

end Chemistry.PRAcentric

namespace Chemistry.PR78Acentric

lemma pr78_omega1_unique.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr78_omega1_unique.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr78_omega1_unique.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl]
lemma pr78_omega1_unique.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl]
lemma pr78_omega1_exists.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr78_omega1_exists.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 2 (-1) Tc vc hb (by norm_num) (by norm_num) hvc]
lemma pr78_omega1_exists.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl)
lemma pr78_omega1_exists.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R _ b 2 (-1) _ vl vg ps hb (by norm_num) (by norm_num) hl)

end Chemistry.PR78Acentric

namespace Chemistry.SRKAcentric

lemma srk_omega1_unique.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]
lemma srk_omega1_unique.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]
lemma srk_omega1_unique.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [coex_iff_E P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]
lemma srk_omega1_unique.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun vl => forall_congr' fun vg => forall_congr' fun ps =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hl => ?_
  rw [coex_iff_F P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl]
lemma srk_omega1_exists.IsCriticalIsotherm_E_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsCriticalIsotherm, CriticalSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_E P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]
lemma srk_omega1_exists.IsCriticalIsotherm_F_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsCriticalIsotherm, CriticalSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun hvc => ?_
  rw [crit_F P hP R _ b 1 0 Tc vc hb (by norm_num) (by norm_num) hvc]
lemma srk_omega1_exists.IsMaxwellCoexistence_E_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_E P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)
lemma srk_omega1_exists.IsMaxwellCoexistence_F_iff :
    reading_iff% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF := by
  intro P hP
  refine forall_congr' fun R => forall_congr' fun ac => forall_congr' fun b => forall_congr' fun Tc =>
    forall_congr' fun vc => forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact exists_congr fun vl => exists_congr fun vg => exists_congr fun ps => and_congr_right fun hl =>
    and_congr_left' (coex_iff_F P hP R _ b 1 0 _ vl vg ps hb (by norm_num) (by norm_num) hl)

end Chemistry.SRKAcentric

/-! ## The simulator headlines (reader F): every final time is positive -/

namespace Sim.Duffing

lemma duffing_first_zero_sol.IsDuffingSolution_F_iff :
    reading_iff% Checked.Sim.Duffing.duffing_first_zero_sol, IsDuffingSolution, DuffingSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsDuffingSolution_F P hP]

lemma duffing_solution_exists.IsDuffingSolution_F_iff :
    reading_iff% Checked.Sim.Duffing.duffing_solution_exists, IsDuffingSolution, DuffingSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsDuffingSolution_F P hP]

end Sim.Duffing

namespace Sim.MichaelisMenten

lemma mm_half_conversion.IsMMSolution_F_iff :
    reading_iff% Checked.Sim.MichaelisMenten.mm_half_conversion, IsMMSolution, MMSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsMMSolution_F P hP]

lemma mm_solution_exists.IsMMSolution_F_iff :
    reading_iff% Checked.Sim.MichaelisMenten.mm_solution_exists, IsMMSolution, MMSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsMMSolution_F P hP]

end Sim.MichaelisMenten

namespace Sim.Robertson

lemma rob_state40.IsRobSolution_F_iff :
    reading_iff% Checked.Sim.Robertson.rob_state40, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

lemma rob_exists.IsRobSolution_F_iff :
    reading_iff% Checked.Sim.Robertson.rob_exists, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

end Sim.Robertson

namespace Sim.RobLong

lemma rob_state1e11.IsRobSolution_F_iff :
    reading_iff% Checked.Sim.RobLong.rob_state1e11, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

lemma rob_printed_y3_low.IsRobSolution_F_iff :
    reading_iff% Checked.Sim.RobLong.rob_printed_y3_low, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

lemma rob_exists_1e11.IsRobSolution_F_iff :
    reading_iff% Checked.Sim.RobLong.rob_exists_1e11, IsRobSolution, RobSpecF := by
  intro P hP
  simp (disch := norm_num) only [pins_IsRobSolution_F P hP]

end Sim.RobLong

/-! ## The readings (obligation `reading%`), each from its equivalence and the proved headline -/

theorem Chemistry.CubicEOS.isCritical_iff.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.isCritical_iff, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.CubicEOS.isCritical_iff.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.CubicEOS.isCritical_iff
theorem Chemistry.CubicEOS.isCritical_iff.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.isCritical_iff, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.CubicEOS.isCritical_iff.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.CubicEOS.isCritical_iff
theorem Chemistry.CubicEOS.exists_unique_critical.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.exists_unique_critical, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.CubicEOS.exists_unique_critical.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.CubicEOS.exists_unique_critical
theorem Chemistry.CubicEOS.exists_unique_critical.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.exists_unique_critical, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.CubicEOS.exists_unique_critical.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.CubicEOS.exists_unique_critical
theorem Chemistry.CubicEOS.vdW_constants.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.vdW_constants, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.CubicEOS.vdW_constants.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.CubicEOS.vdW_constants
theorem Chemistry.CubicEOS.vdW_constants.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.vdW_constants, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.CubicEOS.vdW_constants.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.CubicEOS.vdW_constants
theorem Chemistry.CubicEOS.rk_constants.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.rk_constants, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.CubicEOS.rk_constants.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.CubicEOS.rk_constants
theorem Chemistry.CubicEOS.rk_constants.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.rk_constants, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.CubicEOS.rk_constants.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.CubicEOS.rk_constants
theorem Chemistry.CubicEOS.pr_constants.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.CubicEOS.pr_constants, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.CubicEOS.pr_constants.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.CubicEOS.pr_constants
theorem Chemistry.CubicEOS.pr_constants.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.CubicEOS.pr_constants, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.CubicEOS.pr_constants.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.CubicEOS.pr_constants
theorem Chemistry.Coexistence.vdW_coexistence_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.Coexistence.vdW_coexistence_exists.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.Coexistence.vdW_coexistence_exists
theorem Chemistry.Coexistence.vdW_coexistence_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.Coexistence.vdW_coexistence_exists.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.Coexistence.vdW_coexistence_exists
theorem Chemistry.Coexistence.vdW_coexistence_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.Coexistence.vdW_coexistence_unique.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.Coexistence.vdW_coexistence_unique
theorem Chemistry.Coexistence.vdW_coexistence_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.Coexistence.vdW_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.Coexistence.vdW_coexistence_unique.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.Coexistence.vdW_coexistence_unique
theorem Chemistry.RKAcentric.rk_coexistence_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_unique.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_unique
theorem Chemistry.RKAcentric.rk_coexistence_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_unique.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_unique
theorem Chemistry.RKAcentric.rk_coexistence_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_unique.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_unique
theorem Chemistry.RKAcentric.rk_coexistence_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_unique, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_unique.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_unique
theorem Chemistry.RKAcentric.rk_coexistence_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_exists.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_exists
theorem Chemistry.RKAcentric.rk_coexistence_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_exists.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_exists
theorem Chemistry.RKAcentric.rk_coexistence_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_exists.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_exists
theorem Chemistry.RKAcentric.rk_coexistence_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.RKAcentric.rk_coexistence_exists, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.RKAcentric.rk_coexistence_exists.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.RKAcentric.rk_coexistence_exists
theorem Chemistry.PRAcentric.pr_omega1_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_unique.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_unique
theorem Chemistry.PRAcentric.pr_omega1_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_unique.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_unique
theorem Chemistry.PRAcentric.pr_omega1_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_unique.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_unique
theorem Chemistry.PRAcentric.pr_omega1_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_unique.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_unique
theorem Chemistry.PRAcentric.pr_omega1_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_exists.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_exists
theorem Chemistry.PRAcentric.pr_omega1_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_exists.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_exists
theorem Chemistry.PRAcentric.pr_omega1_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_exists.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_exists
theorem Chemistry.PRAcentric.pr_omega1_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PRAcentric.pr_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.PRAcentric.pr_omega1_exists.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.PRAcentric.pr_omega1_exists
theorem Chemistry.PR78Acentric.pr78_omega1_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_unique.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_unique
theorem Chemistry.PR78Acentric.pr78_omega1_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_unique.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_unique
theorem Chemistry.PR78Acentric.pr78_omega1_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_unique.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_unique
theorem Chemistry.PR78Acentric.pr78_omega1_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_unique.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_unique
theorem Chemistry.PR78Acentric.pr78_omega1_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_exists.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_exists
theorem Chemistry.PR78Acentric.pr78_omega1_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_exists.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_exists
theorem Chemistry.PR78Acentric.pr78_omega1_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_exists.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_exists
theorem Chemistry.PR78Acentric.pr78_omega1_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.PR78Acentric.pr78_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.PR78Acentric.pr78_omega1_exists.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.PR78Acentric.pr78_omega1_exists
theorem Chemistry.SRKAcentric.srk_omega1_unique.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_unique.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_unique
theorem Chemistry.SRKAcentric.srk_omega1_unique.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_unique.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_unique
theorem Chemistry.SRKAcentric.srk_omega1_unique.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_unique.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_unique
theorem Chemistry.SRKAcentric.srk_omega1_unique.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_unique, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_unique.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_unique
theorem Chemistry.SRKAcentric.srk_omega1_exists.IsCriticalIsotherm_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsCriticalIsotherm, CriticalSpecE :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_exists.IsCriticalIsotherm_E_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_exists
theorem Chemistry.SRKAcentric.srk_omega1_exists.IsCriticalIsotherm_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsCriticalIsotherm, CriticalSpecF :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_exists.IsCriticalIsotherm_F_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_exists
theorem Chemistry.SRKAcentric.srk_omega1_exists.IsMaxwellCoexistence_E :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecE :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_exists.IsMaxwellCoexistence_E_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_exists
theorem Chemistry.SRKAcentric.srk_omega1_exists.IsMaxwellCoexistence_F :
    reading% Checked.Chemistry.SRKAcentric.srk_omega1_exists, IsMaxwellCoexistence, CoexistenceSpecF :=
  fun P hP => (Chemistry.SRKAcentric.srk_omega1_exists.IsMaxwellCoexistence_F_iff P hP).2 Checked.Chemistry.SRKAcentric.srk_omega1_exists
theorem Sim.Duffing.duffing_first_zero_sol.IsDuffingSolution_F :
    reading% Checked.Sim.Duffing.duffing_first_zero_sol, IsDuffingSolution, DuffingSpecF :=
  fun P hP => (Sim.Duffing.duffing_first_zero_sol.IsDuffingSolution_F_iff P hP).2 Checked.Sim.Duffing.duffing_first_zero_sol
theorem Sim.Duffing.duffing_solution_exists.IsDuffingSolution_F :
    reading% Checked.Sim.Duffing.duffing_solution_exists, IsDuffingSolution, DuffingSpecF :=
  fun P hP => (Sim.Duffing.duffing_solution_exists.IsDuffingSolution_F_iff P hP).2 Checked.Sim.Duffing.duffing_solution_exists
theorem Sim.MichaelisMenten.mm_half_conversion.IsMMSolution_F :
    reading% Checked.Sim.MichaelisMenten.mm_half_conversion, IsMMSolution, MMSpecF :=
  fun P hP => (Sim.MichaelisMenten.mm_half_conversion.IsMMSolution_F_iff P hP).2 Checked.Sim.MichaelisMenten.mm_half_conversion
theorem Sim.MichaelisMenten.mm_solution_exists.IsMMSolution_F :
    reading% Checked.Sim.MichaelisMenten.mm_solution_exists, IsMMSolution, MMSpecF :=
  fun P hP => (Sim.MichaelisMenten.mm_solution_exists.IsMMSolution_F_iff P hP).2 Checked.Sim.MichaelisMenten.mm_solution_exists
theorem Sim.Robertson.rob_state40.IsRobSolution_F :
    reading% Checked.Sim.Robertson.rob_state40, IsRobSolution, RobSpecF :=
  fun P hP => (Sim.Robertson.rob_state40.IsRobSolution_F_iff P hP).2 Checked.Sim.Robertson.rob_state40
theorem Sim.Robertson.rob_exists.IsRobSolution_F :
    reading% Checked.Sim.Robertson.rob_exists, IsRobSolution, RobSpecF :=
  fun P hP => (Sim.Robertson.rob_exists.IsRobSolution_F_iff P hP).2 Checked.Sim.Robertson.rob_exists
theorem Sim.RobLong.rob_state1e11.IsRobSolution_F :
    reading% Checked.Sim.RobLong.rob_state1e11, IsRobSolution, RobSpecF :=
  fun P hP => (Sim.RobLong.rob_state1e11.IsRobSolution_F_iff P hP).2 Checked.Sim.RobLong.rob_state1e11
theorem Sim.RobLong.rob_printed_y3_low.IsRobSolution_F :
    reading% Checked.Sim.RobLong.rob_printed_y3_low, IsRobSolution, RobSpecF :=
  fun P hP => (Sim.RobLong.rob_printed_y3_low.IsRobSolution_F_iff P hP).2 Checked.Sim.RobLong.rob_printed_y3_low
theorem Sim.RobLong.rob_exists_1e11.IsRobSolution_F :
    reading% Checked.Sim.RobLong.rob_exists_1e11, IsRobSolution, RobSpecF :=
  fun P hP => (Sim.RobLong.rob_exists_1e11.IsRobSolution_F_iff P hP).2 Checked.Sim.RobLong.rob_exists_1e11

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
  obtain ⟨x, hx⟩ := h P ⟨fun _ _ _ _ _ _ => Iff.rfl⟩
  exact absurd hx.1 (by norm_num)

/-- A definition reached both directly and through another definition is refused by `reading%` (adversarial
review of this run: only the direct occurrences would be replaced). -/
def viaOther (n : ℕ) : Prop := Checked.Sim.Duffing.IsDuffingSolution 0 0 0 0 n (fun _ => 0)

theorem mixed_use : viaOther 1 ∨ Checked.Sim.Duffing.IsDuffingSolution 0 0 0 0 (-1) (fun _ => 0) :=
  Or.inr duffing_empty

/--
error: reading: `Checked.Sim.Duffing.IsDuffingSolution` is also reached through [Checked.Trust.Reading.Control.viaOther]; only occurrences written in the statement are replaced
-/
#guard_msgs in
example : reading% Checked.Trust.Reading.Control.mixed_use, IsDuffingSolution, DuffingSpecF := trivial

end Control

end Checked.Trust.Reading
