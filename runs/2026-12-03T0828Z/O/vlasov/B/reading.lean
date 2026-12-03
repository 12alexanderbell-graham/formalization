import Mathlib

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
