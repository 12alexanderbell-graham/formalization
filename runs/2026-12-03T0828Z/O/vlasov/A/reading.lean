import Mathlib

/-!
# Blind reading A of O142: global classical solutions of relativistic Vlasov–Maxwell

Phase-space density `f : ℝ × ℝ³ × ℝ³ → ℝ` (time, position, momentum), fields
`E B : ℝ × ℝ³ → ℝ³`, all as functions of the joint variable. A classical solution on `[0, T)` is
`C¹` jointly in all variables on `[0, T) × ℝ³ (× ℝ³)`, with derivatives taken within that set
(so one-sided in time at `t = 0`). Smoothness is `ContDiffOn ℝ ∞` (not the analytic `⊤`).
Ambiguities and choices are listed in the comment block at the end of the file.
-/

open scoped ContDiff Topology ENNReal
open MeasureTheory Filter

namespace ReaderA
namespace Vlasov

/-- Vectors of `ℝ³` (algebraic model; the Euclidean length is written out explicitly). -/
abbrev V3 := Fin 3 → ℝ

/-- Euclidean dot product. -/
def dot (a b : V3) : ℝ := ∑ i, a i * b i

/-- `q(v) = √(1 + |v|²)`. -/
noncomputable def q (v : V3) : ℝ := Real.sqrt (1 + dot v v)

/-- `u(v) = v / q(v)` (here `q v ≥ 1`, so the inverse is genuine). -/
noncomputable def u (v : V3) : V3 := (q v)⁻¹ • v

/-- Cross product on `ℝ³`. -/
def cross (a b : V3) : V3 := crossProduct a b

/-- Basis vector `e_i` of `ℝ³`. -/
def eb (i : Fin 3) : V3 := Pi.single i 1

/-! ## Charge and current densities -/

/-- `ρ_f(t, x) = ∫ f(t, x, v) dv`. -/
noncomputable def rho (f : ℝ × V3 × V3 → ℝ) (t : ℝ) (x : V3) : ℝ := ∫ v, f (t, x, v)

/-- `j_f(t, x) = ∫ u(v) f(t, x, v) dv`. -/
noncomputable def cur (f : ℝ × V3 × V3 → ℝ) (t : ℝ) (x : V3) : V3 := ∫ v, f (t, x, v) • u v

/-! ## Derivatives within a time slab (one-sided at the initial time) -/

/-- `∂_t f` within `D`. -/
noncomputable def dtF (D : Set (ℝ × V3 × V3)) (f : ℝ × V3 × V3 → ℝ) (t : ℝ) (x v : V3) : ℝ :=
  fderivWithin ℝ f D (t, x, v) (1, 0, 0)

/-- `w · ∇_x f` within `D`. -/
noncomputable def dxF (D : Set (ℝ × V3 × V3)) (f : ℝ × V3 × V3 → ℝ) (t : ℝ) (x v w : V3) : ℝ :=
  fderivWithin ℝ f D (t, x, v) (0, w, 0)

/-- `w · ∇_v f` within `D`. -/
noncomputable def dvF (D : Set (ℝ × V3 × V3)) (f : ℝ × V3 × V3 → ℝ) (t : ℝ) (x v w : V3) : ℝ :=
  fderivWithin ℝ f D (t, x, v) (0, 0, w)

/-- `∂_t F` within `D` for a vector field `F(t, x)`. -/
noncomputable def dtV (D : Set (ℝ × V3)) (F : ℝ × V3 → V3) (t : ℝ) (x : V3) : V3 :=
  fderivWithin ℝ F D (t, x) (1, 0)

/-- `∂_{x_i} F` within `D`. -/
noncomputable def dxV (D : Set (ℝ × V3)) (F : ℝ × V3 → V3) (t : ℝ) (x : V3) (i : Fin 3) : V3 :=
  fderivWithin ℝ F D (t, x) (0, eb i)

/-- `∇_x · F` within `D`. -/
noncomputable def divV (D : Set (ℝ × V3)) (F : ℝ × V3 → V3) (t : ℝ) (x : V3) : ℝ :=
  ∑ i, dxV D F t x i i

/-- `∇_x × F` within `D`. -/
noncomputable def curlV (D : Set (ℝ × V3)) (F : ℝ × V3 → V3) (t : ℝ) (x : V3) : V3 :=
  ![dxV D F t x 1 2 - dxV D F t x 2 1,
    dxV D F t x 2 0 - dxV D F t x 0 2,
    dxV D F t x 0 1 - dxV D F t x 1 0]

/-- Phase-space slab `[0, T) × ℝ³ × ℝ³`. -/
def slabF (T : ℝ) : Set (ℝ × V3 × V3) := Set.Ico 0 T ×ˢ Set.univ

/-- Space-time slab `[0, T) × ℝ³`. -/
def slabV (T : ℝ) : Set (ℝ × V3) := Set.Ico 0 T ×ˢ Set.univ

/-! ## Data and solutions -/

/-- Smooth admissible datum, eq. data. -/
structure IsAdmissible (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3) : Prop where
  f0_smooth : ContDiff ℝ ∞ f0
  f0_compact : HasCompactSupport f0
  f0_nonneg : ∀ z, 0 ≤ f0 z
  E0_smooth : ContDiff ℝ ∞ E0
  B0_smooth : ContDiff ℝ ∞ B0
  E0_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k E0 x‖ ≤ C
  B0_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k B0 x‖ ≤ C
  E0_L2 : MemLp E0 2
  B0_L2 : MemLp B0 2
  gaussE : ∀ x, ∑ i, fderiv ℝ E0 x (eb i) i = ∫ v, f0 (x, v)
  gaussB : ∀ x, ∑ i, fderiv ℝ B0 x (eb i) i = 0

/-- Classical solution of eq. rvm on `[0, T)` with datum `(f0, E0, B0)`. -/
structure IsClassicalSolution (T : ℝ) (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3)
    (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3) : Prop where
  T_pos : 0 < T
  f_C1 : ContDiffOn ℝ 1 f (slabF T)
  E_C1 : ContDiffOn ℝ 1 E (slabV T)
  B_C1 : ContDiffOn ℝ 1 B (slabV T)
  init_f : ∀ x v, f (0, x, v) = f0 (x, v)
  init_E : ∀ x, E (0, x) = E0 x
  init_B : ∀ x, B (0, x) = B0 x
  vlasov : ∀ t ∈ Set.Ico 0 T, ∀ x v,
    dtF (slabF T) f t x v + dxF (slabF T) f t x v (u v) +
      dvF (slabF T) f t x v (E (t, x) + cross (u v) (B (t, x))) = 0
  ampere : ∀ t ∈ Set.Ico 0 T, ∀ x,
    dtV (slabV T) E t x - curlV (slabV T) B t x = -cur f t x
  faraday : ∀ t ∈ Set.Ico 0 T, ∀ x,
    dtV (slabV T) B t x + curlV (slabV T) E t x = 0
  gaussE : ∀ t ∈ Set.Ico 0 T, ∀ x, divV (slabV T) E t x = rho f t x
  gaussB : ∀ t ∈ Set.Ico 0 T, ∀ x, divV (slabV T) B t x = 0
  E_L2 : ∀ t ∈ Set.Ico 0 T, MemLp (fun x => E (t, x)) 2
  B_L2 : ∀ t ∈ Set.Ico 0 T, MemLp (fun x => B (t, x)) 2
  E_contL2 : ∀ t₀ ∈ Set.Ico 0 T,
    Tendsto (fun t => eLpNorm (fun x => E (t, x) - E (t₀, x)) 2 volume)
      (𝓝[Set.Ico 0 T] t₀) (𝓝 0)
  B_contL2 : ∀ t₀ ∈ Set.Ico 0 T,
    Tendsto (fun t => eLpNorm (fun x => B (t, x) - B (t₀, x)) 2 volume)
      (𝓝[Set.Ico 0 T] t₀) (𝓝 0)
  supp_compact : ∀ T' : ℝ, T' < T → ∃ K : Set (V3 × V3), IsCompact K ∧
    ∀ t ∈ Set.Icc 0 T', ∀ x v, f (t, x, v) ≠ 0 → (x, v) ∈ K

/-- Global classical solution: a classical solution on `[0, T)` for every `T > 0`. -/
def IsGlobalSolution (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3)
    (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3) : Prop :=
  ∀ T : ℝ, 0 < T → IsClassicalSolution T f0 E0 B0 f E B

/-- Two triples agree for all nonnegative times (values at negative times are irrelevant). -/
def AgreeForward (f : ℝ × V3 × V3 → ℝ) (E B : ℝ × V3 → V3)
    (f' : ℝ × V3 × V3 → ℝ) (E' B' : ℝ × V3 → V3) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (∀ x v, f (t, x, v) = f' (t, x, v)) ∧ ∀ x, E (t, x) = E' (t, x) ∧ B (t, x) = B' (t, x)

/-- Spatial divergence at a fixed time (full spatial derivative). -/
noncomputable def divx (F : ℝ × V3 → V3) (t : ℝ) (x : V3) : ℝ :=
  ∑ i, fderiv ℝ (fun y => F (t, y)) x (eb i) i

/-! ## Reading theorems -/

/-- Theorem thm:global. Existence of a global classical solution, uniqueness among global
classical solutions, `C^∞` on every `[0, T] × ℝ³ × ℝ³` resp. `[0, T] × ℝ³`, compact phase-space
support on every `[0, T]`, and both divergence constraints for all `t ≥ 0`. -/
theorem reading_thm_global (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3) (hd : IsAdmissible f0 E0 B0) :
    ∃ f : ℝ × V3 × V3 → ℝ, ∃ E B : ℝ × V3 → V3,
      IsGlobalSolution f0 E0 B0 f E B ∧
      (∀ f' : ℝ × V3 × V3 → ℝ, ∀ E' B' : ℝ × V3 → V3,
        IsGlobalSolution f0 E0 B0 f' E' B' → AgreeForward f E B f' E' B') ∧
      (∀ T : ℝ, 0 < T →
        ContDiffOn ℝ ∞ f (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContDiffOn ℝ ∞ E (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContDiffOn ℝ ∞ B (Set.Icc 0 T ×ˢ Set.univ) ∧
        ∃ K : Set (V3 × V3), IsCompact K ∧
          ∀ t ∈ Set.Icc 0 T, ∀ x v, f (t, x, v) ≠ 0 → (x, v) ∈ K) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, divx E t x = rho f t x ∧ divx B t x = 0) := sorry

/-- Abstract: global existence and uniqueness for arbitrary smooth admissible data, and the
solution remains smooth on every finite time interval. -/
theorem reading_abstract_vlasov :
    ∀ (f0 : V3 × V3 → ℝ) (E0 B0 : V3 → V3), IsAdmissible f0 E0 B0 →
      ∃ f : ℝ × V3 × V3 → ℝ, ∃ E B : ℝ × V3 → V3,
        IsGlobalSolution f0 E0 B0 f E B ∧
        (∀ f' : ℝ × V3 × V3 → ℝ, ∀ E' B' : ℝ × V3 → V3,
          IsGlobalSolution f0 E0 B0 f' E' B' → AgreeForward f E B f' E' B') ∧
        ∀ T : ℝ, 0 < T →
          ContDiffOn ℝ ∞ f (Set.Icc 0 T ×ˢ Set.univ) ∧
          ContDiffOn ℝ ∞ E (Set.Icc 0 T ×ˢ Set.univ) ∧
          ContDiffOn ℝ ∞ B (Set.Icc 0 T ×ˢ Set.univ) := sorry

end Vlasov
end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A).

Variables and constants. One species; all physical constants equal to one as printed
(`q(v) = √(1+|v|²)`, `u = v/q`, charge sign as in eq. rvm: `∂_t E - ∇×B = -j_f`,
`∇·E = ρ_f`, no background charge). `V3 = Fin 3 → ℝ`; the Euclidean length enters only through
`dot`. Norms used for boundedness and `L²` are Mathlib's sup norm on `Fin 3 → ℝ`, equivalent to
the Euclidean norm, so boundedness, `L²` membership and `L²` convergence are unchanged.
`q v ≥ 1 > 0`, so `(q v)⁻¹` is not a junk inverse.

Admissible data (eq. data). `f0 ∈ C_c^∞`: `ContDiff ℝ ∞` plus `HasCompactSupport`, `f0 ≥ 0`.
`C_b^∞`: smooth and every derivative of every order bounded; I include order zero (the field
itself bounded), the usual meaning of `C_b^∞` ("every spatial derivative is bounded" is read as
including the zeroth). `L²(ℝ³;ℝ³)`: `MemLp _ 2`. Constraints at `t = 0`: `∇·E0 = ρ_{f0}`,
`∇·B0 = 0` with `fderiv` of smooth fields (never junk) and the Bochner integral of a continuous
compactly supported function (integrable, never junk).

Classical solution on `[0, T)`. "A C¹ triple": `f` is `C¹` jointly in `(t, x, v)` and `E, B`
jointly in `(t, x)`, on the slab `[0, T) × ℝ³(×ℝ³)` (`ContDiffOn ℝ 1`). All derivatives in the
equations are `fderivWithin` the slab: at `t = 0` they are one-sided (right) derivatives, at
`t > 0` ordinary ones; the slab has unique derivatives (convex with nonempty interior, `T > 0`),
and `ContDiffOn ℝ 1` guarantees these are genuine derivatives, not junk. The equations hold
pointwise for `t ∈ [0, T)`. The initial data are attained at `t = 0` (implicit in "generates").
`E, B ∈ C([0, T); L²_x)`: each slice in `L²` and `t ↦ E(t)` continuous in `L²` norm, written as
`eLpNorm (E(t) - E(t₀)) → 0` within `[0, T)` (extended-real valued, no integrability side
conditions). "Support of f in (x, v) contained in a compact set on every compact time
subinterval": every compact subinterval of `[0, T)` lies in some `[0, T']` with `T' < T`, so
this is the `supp_compact` field. This also makes `ρ_f`, `j_f` integrals of continuous compactly
supported functions of `v` for each `(t, x)` with `t ∈ [0, T)`, so the Bochner integrals are
genuine. `f ≥ 0` is not required of a solution (the definition in the excerpt does not list
it); uniqueness is then asserted in this larger class, and nonnegativity is not claimed.
Values of `f, E, B` at negative times are unconstrained and ignored.

Global solution. A classical solution on `[0, T)` for every finite `T > 0`, i.e. on `[0, ∞)`.
Continuity into `L²` and compactness on compact subintervals are local in time, so this matches
"classical solution on `[0, ∞)`".

Uniqueness. Read literally ("a unique global classical solution"): any two global classical
solutions with the same datum agree for all `t ≥ 0`. (The stronger local uniqueness among
solutions on `[0, T)` is in Proposition prop:continuation, not in the theorem, and is not stated.)

Regularity. `f ∈ C^∞([0, T] × ℝ³ × ℝ³)`, `E, B ∈ C^∞([0, T] × ℝ³; ℝ³)` as
`ContDiffOn ℝ ∞` on the closed slab (derivatives within the closed slab, one-sided at both ends
in time), with `∞` the smooth level (`open scoped ContDiff`), not the analytic `⊤`. "For every
finite T" is read as every `T > 0`.

Compact phase-space support on `[0, T]`: one compact `K` containing `supp f(t, ·, ·)` for all
`t ∈ [0, T]`; `K` may depend on `T` (the text: the momentum bound may grow with the interval).

Constraints for all time: for all `t ≥ 0`, `∇·E(t) = ρ_f(t)` and `∇·B(t) = 0`, with the spatial
`fderiv` at fixed time (the solution is `C¹`, so this is genuine also at `t = 0`).

Abstract. Sentence one: existence and uniqueness (`reading_abstract_vlasov`). Sentence two
restates the data class (hypothesis `IsAdmissible`). Sentence three: smooth on every finite
interval (included). Sentence four ("resolves the large-data ... problem, without size or
symmetry restrictions") is a remark: the theorem quantifies over all admissible data, with no
size or symmetry hypothesis.
-/
