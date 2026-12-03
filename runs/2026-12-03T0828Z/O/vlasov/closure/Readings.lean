import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

/-!
Blind reading B of O142, global classical solutions of the relativistic Vlasov-Maxwell system.
Everything is written from the source text; all smoothness is `ContDiff ℝ ∞` / `ContDiffOn ℝ ∞`.
-/

open scoped ContDiff
open MeasureTheory Filter Topology Set

namespace ReaderB
namespace Vlasov

/-- Three-dimensional Euclidean space (used for `x`, `v`, `E`, `B`). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `q(v) = √(1+|v|²)`. -/
noncomputable def q (v : E3) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- `u(v) = v / q(v)` (`q ≥ 1`, so no division by zero). -/
noncomputable def u (v : E3) : E3 := (q v)⁻¹ • v

/-- Cross product on `E3`. -/
def cross (a b : E3) : E3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Partial derivative `∂_i F_k` at `x` (ordinary Fréchet derivative: used only where `F` is
differentiable, as part of the hypotheses). -/
noncomputable def part (F : E3 → E3) (x : E3) (i k : Fin 3) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single i 1) k

/-- `∇ × F`. -/
noncomputable def curl (F : E3 → E3) (x : E3) : E3 :=
  !₂[part F x 1 2 - part F x 2 1, part F x 2 0 - part F x 0 2, part F x 0 1 - part F x 1 0]

/-- `∇ · F`. -/
noncomputable def div (F : E3 → E3) (x : E3) : ℝ := ∑ i, part F x i i

/-- Charge density `ρ_f(x) = ∫ f(x,v) dv`; for the compactly supported continuous `f` of a
classical solution it is integrable, so the Bochner integral has no junk value. -/
noncomputable def rho (f : E3 → E3 → ℝ) (x : E3) : ℝ := ∫ v, f x v

/-- Current `j_f(x) = ∫ u(v) f(x,v) dv` (same remark). -/
noncomputable def jcur (f : E3 → E3 → ℝ) (x : E3) : E3 := ∫ v, f x v • u v

/-- A smooth admissible datum (eq:data). `C_b^∞`: every derivative (order `0` included)
is bounded; `L²` is `MemLp · 2`. -/
structure Datum (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3) : Prop where
  f_smooth : ContDiff ℝ ∞ (fun p : E3 × E3 => f₀ p.1 p.2)
  f_cpt : HasCompactSupport (fun p : E3 × E3 => f₀ p.1 p.2)
  f_nonneg : ∀ x v, 0 ≤ f₀ x v
  E_smooth : ContDiff ℝ ∞ E₀
  B_smooth : ContDiff ℝ ∞ B₀
  E_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k E₀ x‖ ≤ C
  B_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k B₀ x‖ ≤ C
  E_L2 : MemLp E₀ 2 volume
  B_L2 : MemLp B₀ 2 volume
  divE : ∀ x, div E₀ x = rho f₀ x
  divB : ∀ x, div B₀ x = 0

/-- A classical solution of (eq:rvm) with the datum `(f₀,E₀,B₀)` on the time set `I`
(`I = Ico 0 T` for `[0,T)`, `I = Ici 0` for a global solution): `C¹` jointly in
`(t,x,v)` (resp. `(t,x)`) on `I ×ˢ univ`, so at `t = 0` derivatives are one-sided
(`derivWithin ... I`); the equations hold at every point of `I`; `E, B ∈ C(I; L²_x)`;
the support of `f` in `(x,v)` is in a compact set on every compact time subinterval of `I`;
and the initial values are the datum at `t = 0`. -/
structure ClassicalSol (I : Set ℝ) (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3)
    (f : ℝ → E3 → E3 → ℝ) (E B : ℝ → E3 → E3) : Prop where
  f_C1 : ContDiffOn ℝ 1 (fun p : ℝ × E3 × E3 => f p.1 p.2.1 p.2.2) (I ×ˢ univ)
  E_C1 : ContDiffOn ℝ 1 (fun p : ℝ × E3 => E p.1 p.2) (I ×ˢ univ)
  B_C1 : ContDiffOn ℝ 1 (fun p : ℝ × E3 => B p.1 p.2) (I ×ˢ univ)
  vlasov : ∀ t ∈ I, ∀ x v,
    derivWithin (fun s => f s x v) I t
      + fderiv ℝ (fun y => f t y v) x (u v)
      + fderiv ℝ (fun w => f t x w) v (E t x + cross (u v) (B t x)) = 0
  ampere : ∀ t ∈ I, ∀ x,
    derivWithin (fun s => E s x) I t - curl (B t) x = -jcur (f t) x
  faraday : ∀ t ∈ I, ∀ x,
    derivWithin (fun s => B s x) I t + curl (E t) x = 0
  gaussE : ∀ t ∈ I, ∀ x, div (E t) x = rho (f t) x
  gaussB : ∀ t ∈ I, ∀ x, div (B t) x = 0
  E_L2 : ∀ t ∈ I, MemLp (E t) 2 volume
  B_L2 : ∀ t ∈ I, MemLp (B t) 2 volume
  E_cont : ∀ t₀ ∈ I, Tendsto (fun t => eLpNorm (E t - E t₀) 2 volume) (𝓝[I] t₀) (𝓝 0)
  B_cont : ∀ t₀ ∈ I, Tendsto (fun t => eLpNorm (B t - B t₀) 2 volume) (𝓝[I] t₀) (𝓝 0)
  supp_cpt : ∀ a b : ℝ, Icc a b ⊆ I → ∃ K : Set (E3 × E3), IsCompact K ∧
    ∀ t ∈ Icc a b, ∀ x v, f t x v ≠ 0 → (x, v) ∈ K
  init_f : ∀ x v, f 0 x v = f₀ x v
  init_E : ∀ x, E 0 x = E₀ x
  init_B : ∀ x, B 0 x = B₀ x

/-- A global classical solution: a classical solution on `[0, ∞)`. -/
abbrev GlobalSol (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3) (f : ℝ → E3 → E3 → ℝ)
    (E B : ℝ → E3 → E3) : Prop := ClassicalSol (Ici 0) f₀ E₀ B₀ f E B

/-- Theorem `thm:global`, existence, with smoothness on every `[0,T]`, compact support on
`[0,T]` and the constraints for all time. Smoothness is joint in `(t,x,v)` resp. `(t,x)`
on `[0,T] × ℝ³ (× ℝ³)`, one-sided in `t` at `0` and `T` (`ContDiffOn` on `Icc 0 T ×ˢ univ`). -/
theorem reading_thm_global_existence (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3)
    (hd : Datum f₀ E₀ B₀) :
    ∃ (f : ℝ → E3 → E3 → ℝ) (E B : ℝ → E3 → E3),
      GlobalSol f₀ E₀ B₀ f E B ∧
      (∀ T : ℝ, 0 < T →
        ContDiffOn ℝ ∞ (fun p : ℝ × E3 × E3 => f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × E3 => E p.1 p.2) (Icc 0 T ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × E3 => B p.1 p.2) (Icc 0 T ×ˢ univ) ∧
        ∃ K : Set (E3 × E3), IsCompact K ∧
          ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≠ 0 → (x, v) ∈ K) ∧
      (∀ t, 0 ≤ t → ∀ x, div (E t) x = rho (f t) x ∧ div (B t) x = 0) := sorry

/-- Theorem `thm:global`, uniqueness: two global classical solutions (in the class
`ClassicalSol`) with the same datum agree for all `t ≥ 0`. -/
theorem reading_thm_global_uniqueness (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3)
    (hd : Datum f₀ E₀ B₀)
    (f f' : ℝ → E3 → E3 → ℝ) (E B E' B' : ℝ → E3 → E3)
    (h : GlobalSol f₀ E₀ B₀ f E B) (h' : GlobalSol f₀ E₀ B₀ f' E' B') :
    ∀ t, 0 ≤ t → ∀ x, E t x = E' t x ∧ B t x = B' t x ∧ ∀ v, f t x v = f' t x v := sorry

/-- Abstract, first sentence: global existence and uniqueness for arbitrary smooth admissible
data (no size or symmetry restriction: the datum is arbitrary). -/
theorem reading_abstract_existence_uniqueness (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3)
    (hd : Datum f₀ E₀ B₀) :
    ∃ (f : ℝ → E3 → E3 → ℝ) (E B : ℝ → E3 → E3), GlobalSol f₀ E₀ B₀ f E B ∧
      ∀ (f' : ℝ → E3 → E3 → ℝ) (E' B' : ℝ → E3 → E3), GlobalSol f₀ E₀ B₀ f' E' B' →
        ∀ t, 0 ≤ t → ∀ x, E t x = E' t x ∧ B t x = B' t x ∧ ∀ v, f t x v = f' t x v := sorry

/-- Abstract, last sentences: the solution remains smooth on every finite time interval
(any global classical solution, in particular the unique one, is `C^∞` on each `[0,T]`). -/
theorem reading_abstract_smooth (f₀ : E3 → E3 → ℝ) (E₀ B₀ : E3 → E3)
    (hd : Datum f₀ E₀ B₀) (f : ℝ → E3 → E3 → ℝ) (E B : ℝ → E3 → E3)
    (h : GlobalSol f₀ E₀ B₀ f E B) (T : ℝ) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E3 × E3 => f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × E3 => E p.1 p.2) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × E3 => B p.1 p.2) (Icc 0 T ×ˢ univ) := sorry

end Vlasov
end ReaderB

/-
AMBIGUITIES AND CHOICES

1. Constants: the system is used exactly as printed (speed of light, charge, mass, and the
   coupling to the Maxwell equations all equal 1; no 4π). The sign: `∂_t E - ∇×B = -j_f`,
   `∇·E = ρ_f`, force `E + u × B`.
2. Variables: `f : ℝ → E3 → E3 → ℝ` is `f t x v`; `E B : ℝ → E3 → E3`. Time is real, only
   `t ∈ I` is meaningful; values elsewhere are ignored (hence uniqueness is stated for `t ≥ 0`).
3. "C¹ on [0,T)" and "C^∞ on [0,T]": joint regularity in all variables on the closed/half-open
   time set times the whole space, via `ContDiffOn` on `I ×ˢ univ`. In Mathlib `ContDiffOn` uses
   derivatives within the set, so at `t = 0` (and `T`) derivatives are ONE-SIDED in time; this is
   my reading of the source (the equations are required at `t = 0` too, and the datum is attained
   there). The text says only "C¹ triple solving pointwise" and "C^∞([0,T]×…)"; one-sidedness is
   the only meaning of those at an endpoint.
4. Equations use `derivWithin (·) I t` for `∂_t` (equals `deriv` for interior `t`) and `fderiv`
   in the space variables (open set). These are nonjunk because the C¹ hypotheses, in the same
   structure, give differentiability (partials of a jointly C¹ function on `I ×ˢ univ`,
   `I` with nonempty interior, are the within-derivatives). If `I` were `{0}` or empty this would
   degenerate; the cases used (`Ico 0 T`, `T>0`, and `Ici 0`) are fine.
5. `ρ_f`, `j_f` are Bochner integrals; `f(t,x,·)` is continuous with compact support (by the
   compact support condition and C¹), so integrable: no junk. `∫ v, f x v • u v` is a vector
   valued integral of an integrable function.
6. Classical solution: "support in a compact set on every compact time subinterval" is
   `supp_cpt` for every `[a,b] ⊆ I` (using a common compact `K` for `t ∈ [a,b]`, in `(x,v)`).
   `E,B ∈ C([0,T);L²_x)`: `E t ∈ L²` for each `t` and `t ↦ ‖E t - E t₀‖_{L²}` (ENNReal-valued
   `eLpNorm`, no junk) tends to 0 at every `t₀` within `I`.
7. `C_b^∞`: for all `k : ℕ` (including `k = 0`) `‖iteratedFDeriv ℝ k E₀ x‖ ≤ C`; "every spatial
   derivative is bounded". `L²` as `MemLp _ 2 volume`. Compact support of `f₀`: in the joint
   variable `(x,v)`. `f₀ ≥ 0` pointwise.
8. Smoothness is `ContDiff ℝ ∞` / `ContDiffOn ℝ ∞` with `open scoped ContDiff`; never `⊤`.
9. Uniqueness class: among classical solutions in the above sense (C¹, L²-continuous fields,
   locally-in-time compact phase-space support) with the same datum, on `t ≥ 0`. The text says
   "unique global classical solution", so this is the class.
10. "global": solution on `[0, ∞)`. Divergence constraints are within `ClassicalSol` (they
    are required of any classical solution there); `reading_thm_global_existence` restates them
    as the theorem's last sentence for the produced solution. The two non-formalizable
    abstract sentences ("resolves the large-data global classical regularity problem",
    "without size or symmetry restrictions") are covered by the universal quantification
    over arbitrary admissible data; no further content.
11. Cross product, curl, div are defined by explicit components; `part` uses `fderiv`, which is
    junk (0) only for non-differentiable fields: used only for C¹ fields (hypotheses).
12. `0 < T` in smoothness claims since a degenerate interval has no one-sided derivative meaning.
-/

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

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

end WrapC
