import Mathlib

/-! Reader B, target O85: a sharp threshold bound for monotone graph properties. -/

namespace ReaderB
namespace Threshold

open scoped Classical

/-- The edge set `E_n`: unordered pairs of distinct vertices of `[n]`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- A graph on `n` vertices, identified with an element of `{0,1}^{E_n}`. -/
abbrev Config (n : ℕ) : Type := Edge n → Bool

/-- A vertex permutation acts on edges. -/
def Edge.act {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨Sym2.map σ e.1, by rw [Sym2.isDiag_map σ.injective]; exact e.2⟩

/-- A vertex permutation acts on graphs: `σ x` has edge `σ e` iff `x` has edge `e`. -/
def Config.act {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  fun e => x (Edge.act σ⁻¹ e)

/-- A graph property: a family invariant under every permutation of `[n]`. -/
def IsGraphProperty {n : ℕ} (P : Set (Config n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Config n), x ∈ P ↔ Config.act σ x ∈ P

/-- Increasing: adding edges preserves membership. -/
def IsIncreasing {n : ℕ} (P : Set (Config n)) : Prop :=
  ∀ x y : Config n, (∀ e, x e = true → y e = true) → x ∈ P → y ∈ P

/-- Nontrivial: neither empty nor the whole space. -/
def IsNontrivial {n : ℕ} (P : Set (Config n)) : Prop :=
  P.Nonempty ∧ P ≠ Set.univ

/-- `μ_p(P)`: probability that the product measure with edge probability `p` lands in `P`. -/
noncomputable def mu {n : ℕ} (p : ℝ) (P : Set (Config n)) : ℝ :=
  ∑ x : Config n with x ∈ P, ∏ e : Edge n, (if x e = true then p else 1 - p)

/-- The set whose infimum is `p_a(P)`. -/
def thresholdSet {n : ℕ} (P : Set (Config n)) (a : ℝ) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ mu p P}

/-- `p_a(P) = inf {p ∈ [0,1] : μ_p(P) ≥ a}`. -/
noncomputable def pa {n : ℕ} (P : Set (Config n)) (a : ℝ) : ℝ :=
  sInf (thresholdSet P a)

/-- The infimum is of a nonempty set (so `pa` is not the junk value `0` of `sInf ∅`). -/
theorem readingThresholdSetNonempty (n : ℕ) (hn : 2 ≤ n) (P : Set (Config n))
    (hP : IsGraphProperty P) (hinc : IsIncreasing P) (hnt : IsNontrivial P)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (thresholdSet P a).Nonempty := sorry

/-- The set is bounded below (by `0`), so `sInf` is the genuine infimum. -/
theorem readingThresholdSetBddBelow (n : ℕ) (P : Set (Config n)) (a : ℝ) :
    BddBelow (thresholdSet P a) := sorry

/-- Theorem 1.1, with the constant `2^19`. -/
theorem readingThreshold (n : ℕ) (hn : 2 ≤ n) (P : Set (Config n))
    (hP : IsGraphProperty P) (hinc : IsIncreasing P) (hnt : IsNontrivial P)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    pa P (1 - ε) - pa P ε ≤ (2 : ℝ) ^ 19 / (Real.log n) ^ 2 * Real.log (1 / (2 * ε)) := sorry

end Threshold
end ReaderB

/- AMBIGUITIES AND CHOICES.
1. Graphs: `Edge n` is the subtype of non-diagonal `Sym2 (Fin n)` (this is `E_n`, size n choose 2);
   a graph is `Edge n → Bool` (indicator in `{0,1}^{E_n}`), vertices `Fin n` standing for `[n]`.
2. Permutation action: `σ` sends edge `{i,j}` to `{σ i, σ j}`; `(σ x)(e) = x(σ⁻¹ e)`. Invariance
   is required for all `σ` and both directions (an iff), equivalent to the one-directional text.
3. `μ_p`: a finite sum over graphs in `P` of the product of `p` (edge present) and `1 - p`
   (absent), so no `0^0` or power junk. Defined for all real `p`; the paper only uses `p ∈ [0,1]`.
4. `p_a` is `sInf` of `{p ∈ [0,1] | a ≤ μ_p P}`. Junk avoidance: for increasing nonempty `P`, the set
   contains `1` (all-edges graph is in `P`, `μ_1 = 1 ≥ a` for `a < 1`), so it is nonempty, and it is
   bounded below by `0`; both are recorded as sorry'd theorems, so `sInf` is the true infimum for the
   hypotheses of the main theorem. `a` ranges over `0 < a < 1` in the text; the two values used,
   `1 - ε` and `ε` with `0 < ε < 1/2`, lie in that range.
5. Nontrivial: not empty and not the whole space, as in the text.
6. `log` is `Real.log` (natural). Arguments: `(n : ℝ) ≥ 2 > 0` and `1/(2ε) > 1 > 0`; denominator
   `(log n)^2 > 0` as `n ≥ 2`. The `n ≥ 2` hypothesis is kept; `2^19` is a real power of a natural
   exponent (no `rpow`). Division is by a nonzero quantity, so no `x/0 = 0` issue.
7. `IsGraphProperty` is separate from increasing/nontrivial, as in the text; the theorem takes all three.
-/
