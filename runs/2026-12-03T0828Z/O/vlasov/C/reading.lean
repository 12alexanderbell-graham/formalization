import Mathlib

/-!
# Reader C, O142: global smoothness for relativistic Vlasov–Maxwell

Modelling: one species on `ℝ³_x × ℝ³_v`, with `V3 = Fin 3 → ℝ`. The physical
constants are all one, as printed in the normalization. Time-dependent unknowns
are `f : ℝ × V3 × V3 → ℝ` (with arguments `(t, x, v)`), and `E, B : ℝ × V3 → V3`
(with arguments `(t, x)`). Classical solutions are on a time set `I` (here
`Ico 0 T` or `Ici 0`). Derivatives are `fderivWithin` on the time-restricted domain,
so at `t = 0` they are one-sided. Integrals `∫ v, …` appear only under explicit
integrability conditions (no junk values).
-/

open scoped ContDiff ENNReal
open MeasureTheory Filter
open scoped Topology

namespace ReaderC

/-- Position and momentum space `ℝ³`. -/
abbrev V3 := Fin 3 → ℝ

/-- `|v|²`. -/
def normSq (v : V3) : ℝ := ∑ i, v i ^ 2

/-- `q(v) = √(1 + |v|²)`. -/
noncomputable def qf (v : V3) : ℝ := Real.sqrt (1 + normSq v)

/-- `u(v) = v / q(v)`. -/
noncomputable def uf (v : V3) : V3 := (qf v)⁻¹ • v

/-- The Lorentz-force vector `E + u(v) × B`, with Mathlib's `crossProduct`. -/
noncomputable def lorentzF (E B : V3) (v : V3) : V3 := E + crossProduct (uf v) B

/-- Domain of phase-space functions with times in `I`. -/
def DomP (I : Set ℝ) : Set (ℝ × V3 × V3) := {q | q.1 ∈ I}

/-- Domain of field functions with times in `I`. -/
def DomX (I : Set ℝ) : Set (ℝ × V3) := {q | q.1 ∈ I}

/-- Partial derivative of a field-type function in direction `w` at `(t, x)`,
within the time set `I` (one-sided at the endpoints of `I`). -/
noncomputable def pdX (I : Set ℝ) (g : ℝ × V3 → ℝ) (t : ℝ) (x : V3) (w : ℝ × V3) : ℝ :=
  fderivWithin ℝ g (DomX I) (t, x) w

/-- Partial derivative of a phase-space function in direction `w` at `(t, x, v)`. -/
noncomputable def pdP (I : Set ℝ) (g : ℝ × V3 × V3 → ℝ) (t : ℝ) (x v : V3)
    (w : ℝ × V3 × V3) : ℝ :=
  fderivWithin ℝ g (DomP I) (t, x, v) w

/-- `∂_{x_j} G_i` (spatial derivative of component `i` in direction `j`). -/
noncomputable def dF (I : Set ℝ) (G : ℝ × V3 → V3) (i j : Fin 3) (t : ℝ) (x : V3) : ℝ :=
  pdX I (fun q => G q i) t x (0, (Pi.single j (1 : ℝ) : V3))

/-- `∇_x × G` (curl in space). -/
noncomputable def curlF (I : Set ℝ) (G : ℝ × V3 → V3) (t : ℝ) (x : V3) : V3 :=
  ![dF I G 2 1 t x - dF I G 1 2 t x,
    dF I G 0 2 t x - dF I G 2 0 t x,
    dF I G 1 0 t x - dF I G 0 1 t x]

/-- `∇_x · G` (divergence in space). -/
noncomputable def divF (I : Set ℝ) (G : ℝ × V3 → V3) (t : ℝ) (x : V3) : ℝ :=
  ∑ j, dF I G j j t x

/-- Smooth admissible data, as printed in eq:data. -/
structure SmoothAdmissible (f0 : V3 → V3 → ℝ) (E0 B0 : V3 → V3) : Prop where
  f0_cd : ContDiff ℝ ∞ (fun q : V3 × V3 => f0 q.1 q.2)
  f0_cs : HasCompactSupport (fun q : V3 × V3 => f0 q.1 q.2)
  f0_nonneg : ∀ x v, 0 ≤ f0 x v
  E0_cd : ContDiff ℝ ∞ E0
  B0_cd : ContDiff ℝ ∞ B0
  E0_bdd : ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m E0 x‖ ≤ C
  B0_bdd : ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m B0 x‖ ≤ C
  E0_L2 : MemLp E0 2
  B0_L2 : MemLp B0 2
  div_E0 : ∀ x, ∑ j, fderiv ℝ E0 x (Pi.single j (1 : ℝ)) j = ∫ v, f0 x v
  div_B0 : ∀ x, ∑ j, fderiv ℝ B0 x (Pi.single j (1 : ℝ)) j = 0

/-- A classical solution of the relativistic Vlasov–Maxwell system (eq:rvm) on the
time set `I`, with data `(f0, E0, B0)` at `t = 0` (imposed if `0 ∈ I`). -/
structure IsClassical (I : Set ℝ) (f0 : V3 → V3 → ℝ) (E0 B0 : V3 → V3)
    (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3) : Prop where
  f_cd : ContDiffOn ℝ 1 f (DomP I)
  E_cd : ContDiffOn ℝ 1 E (DomX I)
  B_cd : ContDiffOn ℝ 1 B (DomX I)
  f_nonneg : ∀ q ∈ DomP I, 0 ≤ f q
  f_int : ∀ t ∈ I, ∀ x : V3,
    Integrable (fun v => f (t, x, v)) volume ∧
    ∀ i, Integrable (fun v => uf v i * f (t, x, v)) volume
  f_supp : ∀ T' ∈ I, ∃ K : Set (V3 × V3), IsCompact K ∧
    ∀ t ∈ I, t ≤ T' → ∀ x v, f (t, x, v) ≠ 0 → (x, v) ∈ K
  vlasov : ∀ t ∈ I, ∀ x v,
    pdP I f t x v (1, 0, 0)
      + ∑ i, uf v i * pdP I f t x v (0, (Pi.single i (1 : ℝ) : V3), 0)
      + ∑ i, lorentzF (E (t, x)) (B (t, x)) v i * pdP I f t x v (0, 0, (Pi.single i (1 : ℝ) : V3))
      = 0
  ampere : ∀ t ∈ I, ∀ x i,
    pdX I (fun q => E q i) t x (1, 0) - curlF I B t x i = -∫ v, uf v i * f (t, x, v)
  faraday : ∀ t ∈ I, ∀ x i,
    pdX I (fun q => B q i) t x (1, 0) + curlF I E t x i = 0
  gauss : ∀ t ∈ I, ∀ x, divF I E t x = ∫ v, f (t, x, v)
  divB : ∀ t ∈ I, ∀ x, divF I B t x = 0
  E_L2 : ∀ t ∈ I, MemLp (fun x => E (t, x)) 2
  B_L2 : ∀ t ∈ I, MemLp (fun x => B (t, x)) 2
  E_cont : ∀ t0 ∈ I, Tendsto (fun t => ∫ x, ‖E (t, x) - E (t0, x)‖ ^ 2)
    (nhdsWithin t0 I) (nhds 0)
  B_cont : ∀ t0 ∈ I, Tendsto (fun t => ∫ x, ‖B (t, x) - B (t0, x)‖ ^ 2)
    (nhdsWithin t0 I) (nhds 0)
  init : 0 ∈ I → (∀ x v, f (0, x, v) = f0 x v) ∧ (∀ x, E (0, x) = E0 x) ∧
    (∀ x, B (0, x) = B0 x)

/-- Theorem thm:global, existence and smoothness part, and the uniqueness part. -/
theorem reading_thm_global (f0 : V3 → V3 → ℝ) (E0 B0 : V3 → V3)
    (hd : SmoothAdmissible f0 E0 B0) :
    (∃ (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3),
      IsClassical (Set.Ici 0) f0 E0 B0 f E B ∧
      ∀ T : ℝ, 0 ≤ T →
        ContDiffOn ℝ ∞ f (DomP (Set.Icc 0 T)) ∧
        ContDiffOn ℝ ∞ E (DomX (Set.Icc 0 T)) ∧
        ContDiffOn ℝ ∞ B (DomX (Set.Icc 0 T)) ∧
        ∃ K : Set (V3 × V3), IsCompact K ∧
          ∀ t ∈ Set.Icc 0 T, ∀ x v, f (t, x, v) ≠ 0 → (x, v) ∈ K) ∧
    (∀ (T1 T2 : ℝ) (f1 f2 : ℝ × V3 × V3 → ℝ) (E1 E2 B1 B2 : ℝ × V3 → V3),
      IsClassical (Set.Ico 0 T1) f0 E0 B0 f1 E1 B1 →
      IsClassical (Set.Ico 0 T2) f0 E0 B0 f2 E2 B2 →
      ∀ t ∈ Set.Ico 0 T1 ∩ Set.Ico 0 T2,
        (∀ x v, f1 (t, x, v) = f2 (t, x, v)) ∧
        (∀ x, E1 (t, x) = E2 (t, x)) ∧ (∀ x, B1 (t, x) = B2 (t, x))) := by
  sorry

/-! ### Abstract sentences

"We prove global existence and uniqueness for arbitrary smooth admissible initial
data": the existence and uniqueness conjuncts above. "The solution remains smooth on
every finite time interval": the `ContDiffOn ℝ ∞` conjuncts above. Compact
phase-space support on finite intervals is the last conjunct. -/

end ReaderC

/-
Ambiguities and choices (Reader C, O142)

1. Constants: eq:rvm is printed with no physical constants (all equal to one),
   so none appear.

2. Smoothness `C^∞`: written `ContDiff ℝ ∞` / `ContDiffOn ℝ ∞` (with `∞` from
   `open scoped ContDiff`), not `ContDiff ℝ ⊤`, which in this Mathlib means analytic.

3. Data (eq:data): `f0 ∈ C_c^∞` is `ContDiff ℝ ∞` of the uncurried function plus
   `HasCompactSupport`. `E0, B0 ∈ C_b^∞ ∩ L²`: smooth, bounded derivatives of every
   order (`iteratedFDeriv` bounds, order `0` gives boundedness), and `MemLp _ 2`
   (the L² norm is the sup norm on `Fin 3 → ℝ`, an equivalent norm, so `MemLp`
   with the sup norm is the same class). `C_b^∞` in the source means "every spatial
   derivative is bounded", which matches `iteratedFDeriv`.
   `f0 ≥ 0` is `f0_nonneg`.

4. Divergence constraints: `∇·E0 = ρ_{f0}` is `div_E0` with `ρ_{f0}(x) = ∫ v, f0 x v`.
   The integral is over a compactly supported continuous function, so it is
   an honest Bochner integral. `∇·B0 = 0` is `div_B0`. The divergence is
   `Σ_j ∂_j E_j` using `fderiv` of the smooth field (differentiable by
   `E0_cd`).

5. Relativistic quantities: `q(v) = √(1+|v|²)` and `u(v) = v / q(v)` as printed.
   `|v|²` is the Euclidean norm squared, written as a sum of squares.

6. Vlasov equation (first line of eq:rvm): written pointwise with the
   time-direction and momentum-direction derivatives of `f` as `fderivWithin` in
   the directions `(1,0,0)`, `(0,e_i,0)` and `(0,0,e_i)`. The Lorentz force is
   `E + u × B`, with Mathlib's `crossProduct`.

7. Maxwell (remaining lines of eq:rvm): `∂_t E − ∇×B = −j_f`, `∂_t B + ∇×E = 0`,
   `∇·E = ρ_f`, `∇·B = 0`. Curl and divergence are built from the spatial
   partials `dF I G i j = ∂_j G_i` (for the curl: `(∇×G)_0 = ∂_1G_2 − ∂_2G_1`,
   and cyclic). The signs and cross structure are as printed.
   `ρ_f = ∫ f dv` and `j_f = ∫ u f dv`. Both integrals are guarded by the
   integrability clause `f_int`; without it the Bochner integral would silently
   be zero.

8. Classical solution on a time set `I` (`IsClassical`):
   - Regularity: `C^1` (`ContDiffOn ℝ 1`) on the time-restricted domain
     `DomP I` for `f`, and on `DomX I` for `E` and `B`. Derivatives are
     `fderivWithin` on that domain, so at a left endpoint `t = 0` (if `0 ∈ I`)
     they are one-sided (from within `I`), not two-sided.
   - `E, B ∈ C([0,T); L²_x)`: `MemLp _ 2` at each time, and continuity of
     `t ↦ ∫ ‖E(t,x) − E(t0,x)‖²` at each `t0 ∈ I` within `I`, which is the
     `L²` continuity (a non-integrable integrand would give 0, but `MemLp`
     rules this out).
   - Compact support on compact subintervals: `f_supp` says for every `T' ∈ I`
     there is a compact `K ⊆ ℝ³×ℝ³` containing the support of `f(t,·,·)` for all
     `t ∈ I` with `t ≤ T'`. For `I = [0,T)` this is "on every compact time subinterval".
   - Nonnegativity of `f` on `DomP I`.
   - Initial data: `f(0,·) = f0`, `E(0,·) = E0`, `B(0,·) = B0`, imposed when `0 ∈ I`.

9. Global solution: `I = Set.Ici 0`. Constraints (Gauss, div B) hold for all
   `t ∈ I` by `gauss` and `divB` in the same class.

10. Theorem thm:global, existence: `∃ f E B, IsClassical (Ici 0) … ∧ ∀ T ≥ 0 …`.
    The `∀ T ≥ 0` part says `f ∈ C^∞([0,T] × ℝ³ × ℝ³)` and `E, B ∈ C^∞([0,T] × ℝ³)`
    as `ContDiffOn ℝ ∞` on the closed-in-time domain, with compact phase-space
    support on `[0,T]`. The time-closed domain `Icc 0 T` makes the derivatives at
    `t = 0` one-sided.

11. Uniqueness: "unique" is formalised among classical solutions on any
    `[0, T1)` and `[0, T2)` (as `IsClassical (Ico 0 T)`), with equality on the
    common time interval for `f`, `E`, `B`. This is the class of solutions in
    the definition above; it is not claimed in some other class.

12. Smoothness on `[0,T]` does not claim a bound on how the momentum support
    grows with `T`, as the source says ("may grow with that interval").

13. The field assumptions allow nonzero total charge (no background charge), as
    the source states; `ρ_f` is not required to be zero.

14. Not read as a theorem: the remark that the result is not a weak solution,
    the discussion of earlier results, and the phrase "without size or symmetry
    restrictions" (which is what `∀ data` expresses).
-/
