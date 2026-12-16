import Mathlib

/-!
# Blind reading A: differential independence on the complex exponential graph
(Theorem `diff` of the Schanuel preprint, family 382.)
-/

namespace ReaderSDiffA

open Complex

/-- The space of Kähler differentials `Ω¹_{ℂ/ℚ}`, a `ℂ`-module (Mathlib's `KaehlerDifferential ℚ ℂ`,
i.e. `I/I²` for `I` the kernel of multiplication `ℂ ⊗[ℚ] ℂ → ℂ`). -/
abbrev Omega1 : Type := Ω[ℂ⁄ℚ]

/-- The universal derivation `d : ℂ → Ω¹_{ℂ/ℚ}` (Mathlib's `KaehlerDifferential.D ℚ ℂ`). -/
noncomputable abbrev d : Derivation ℚ ℂ Omega1 := KaehlerDifferential.D ℚ ℂ

/-- The field differential `w(z) = dz - d(e^z)/e^z ∈ Ω¹_{ℂ/ℚ}`. Division by `e^z` (which is never `0`)
is scalar multiplication by `(e^z)⁻¹` in the `ℂ`-module `Ω¹_{ℂ/ℚ}`. -/
noncomputable def w (z : ℂ) : Omega1 :=
  d z - (Complex.exp z)⁻¹ • d (Complex.exp z)

/-- `rk_ℚ z` for a finite tuple `z = (z_0, …, z_{n-1})`: the dimension over `ℚ` of the `ℚ`-span of its
entries (a natural number; the span is finite dimensional). -/
noncomputable def rkQ {n : ℕ} (z : Fin n → ℂ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The dimension of the complex span of `w(z_0), …, w(z_{n-1})` inside `Ω¹_{ℂ/ℚ}`. -/
noncomputable def dimSpanW {n : ℕ} (z : Fin n → ℂ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j => w (z j))))

/-- "Additive" map `ℂ → ℂ`: `f (x + y) = f x + f y` (no continuity, no linearity assumed). -/
def IsAdditive (f : ℂ → ℂ) : Prop :=
  ∀ x y : ℂ, f (x + y) = f x + f y

/-- "Field derivation on `ℂ`" in the sense of the source: a map `ℂ → ℂ` that is additive and satisfies
the product rule. (No base field, no continuity; see the comments below.) -/
def IsFieldDerivation (δ : ℂ → ℂ) : Prop :=
  (∀ x y : ℂ, δ (x + y) = δ x + δ y) ∧ (∀ x y : ℂ, δ (x * y) = x * δ y + y * δ x)

/-- Theorem `diff`, first sentence: for any finite complex tuple `z`, the complex span of the `w(z_j)`
has dimension `rk_ℚ z`. -/
theorem reading_rank (n : ℕ) (z : Fin n → ℂ) : dimSpanW z = rkQ z := sorry

/-- Theorem `diff`, second sentence: for each additive `f : ℂ → ℂ` there is a field derivation `δ` on `ℂ`
with `δ z - δ(e^z)/e^z = f(z)` for every `z`. -/
theorem reading_realization (f : ℂ → ℂ) (hf : IsAdditive f) :
    ∃ δ : ℂ → ℂ, IsFieldDerivation δ ∧
      ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z := sorry

/-
## Choices, justifications, ambiguities

* Ω¹_{ℂ/ℚ} and d. Mathlib's `KaehlerDifferential ℚ ℂ` (`Ω[ℂ⁄ℚ]`) with its `ℂ`-module structure and the
  universal `ℚ`-derivation `KaehlerDifferential.D ℚ ℂ`. This is literally the object of the source
  ("the universal derivation into the space of Kähler differentials", subscript ℂ/ℚ). Base ℚ vs ℤ: since
  ℚ is the prime field of ℂ, Ω_{ℂ/ℤ} = Ω_{ℂ/ℚ} (every additive derivation on a ℚ-algebra is ℚ-linear),
  so nothing hinges on it. Not an easier object: it is the universal one, so `w(z)` vanishes only if
  every field derivation satisfies the exponential chain rule at `z`.

* w(z). `d z - (exp z)⁻¹ • d (exp z)`. `exp z ≠ 0` always, so `(exp z)⁻¹` is the genuine inverse and
  scalar multiplication in the ℂ-module Ω is the meaning of "d(e^z)/e^z". No junk-value issue.

* Finite tuple. Indexed by `Fin n → ℂ` for arbitrary `n : ℕ`. Any finite family indexed by a finite
  type ι is a reindexing of such a tuple (via `Fintype.equivFin`), and both sides depend only on the
  set of entries (spans of `Set.range`), so this is fully general. Repetitions and zero entries are
  allowed (as for a "tuple"); they change neither side.

* rk_ℚ z. `Module.finrank ℚ (span ℚ (range z))`, a natural number. The span is finitely generated, hence
  finite dimensional, so `finrank` is the true dimension (not the junk value 0). Uses Mathlib's
  ℚ-module structure on ℂ (from the ℚ-algebra structure of a char-0 field), the standard one.

* "dimension" of the complex span. `Module.finrank ℂ (span ℂ (range (w ∘ z)))`, again finitely
  generated so `finrank` is the honest dimension. Taken inside Ω¹_{ℂ/ℚ} as a ℂ-module, as the source says
  ("complex span").

  Could these make claim 1 easier? No: both sides are honest dimensions of honest finite-dimensional
  spaces; the inequality `≤` is the easy direction (w is ℚ-linear, as the source notes), and the content
  is `≥`, which is not weakened by any choice here.

* "Additive" f: `f (x + y) = f x + f y` for all x, y, no continuity, no ℚ-linearity or ℂ-linearity. (Equivalent to
  `f : ℂ →+ ℂ`, and automatically ℚ-linear.) This is the broadest reading, i.e. the claim is quantified
  over the largest class, so it is not made easier.

* "Field derivation on ℂ": the source says explicitly "need only be additive and satisfy the product
  rule", so `IsFieldDerivation δ` is exactly: additive and `δ(xy) = x δ y + y δ x`. No base ring is
  imposed. This is the same class as `Derivation ℤ ℂ ℂ` (additive ⇒ ℤ-linear) and as
  `Derivation ℚ ℂ ℂ` (additive + Leibniz ⇒ δ(1)=0 ⇒ δ kills ℚ ⇒ ℚ-linear), and also, as the source says,
  as the maps `φ ∘ d` with `φ : Ω¹_{ℂ/ℚ} →ₗ[ℂ] ℂ`. Since δ is existentially quantified, allowing a
  larger class would make claim 2 easier; it is not larger here: it is exactly the class described.
  Note δ is NOT required to be ℂ-linear (ℂ-linear derivations of ℂ over ℂ are zero) nor continuous.

* "δ(e^z)/e^z": ordinary division in ℂ, `exp z ≠ 0`, so no junk division.

* "Equivalently": the source asserts the two sentences are equivalent; I state each as its own theorem
  (as the brief asks) and do not formalize the equivalence. Its sketch ("choose a rational basis of ℂ")
  uses that claim 1 for all finite tuples gives ℂ-linear independence of w over a ℚ-basis, then
  extension of linear functionals (choice).

* Left open by the source: whether "rk_ℚ z" is the rank of the ℚ-span of the entries (my reading) or of
  the ℤ-module they generate (same number: rank of a f.g. subgroup of ℂ equals the ℚ-dimension of its
  ℚ-span). Also left open is whether the tuple has distinct entries; irrelevant, see above.

* Remark (not part of the claims): claim 2 forces δ to satisfy f(z) = δ z − δ(e^z)/e^z for *every*
  additive f, including those with f(2πi) ≠ 0 although e^{2πi} = 1; this is consistent since
  δ(1) = 0 only forces f(2πi) = δ(2πi) = 2i·δ(π).
-/

end ReaderSDiffA
