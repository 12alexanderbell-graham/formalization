# O62 referee input: reader C, Corollary 1.3 universes (run 2026-12-19T1827Z)

Shown to the referee: the source text (abstract, Theorem 1.2 and Corollary 1.3 of `runs/2026-11-27T1628Z/O/kadison/sources/abstract_and_introduction_lines1-32_95-134.tex`), reader C's reading (`runs/2026-11-27T1628Z/O/kadison/closure/Readings.lean`, namespace ReaderC and its comment block, verbatim), the universe signature Lean gives `reading_cor_1_3`, and the corrected form C'. Nothing else.

## Source text (verbatim)
```tex
\begin{abstract}
We prove that every bounded complex-linear unital algebra homomorphism from a unital
complex $C^*$-algebra into the bounded operators on an arbitrary Hilbert
space is similar to a $*$-homomorphism. This resolves Kadison's similarity
conjecture positively. We also obtain one universal hyperreflexivity constant
for all unital von Neumann algebras on arbitrary complex Hilbert spaces.
\end{abstract}
...
Our main estimate controls those amplifications of an inner derivation
by its norm at the scalar level.  For a represented unital
von Neumann algebra \(P\subset\mathcal B(K)\) and
\(Y\in\mathcal B(K)\), put
\[
  g_P(Y)=\sup_{a\in P,\,\|a\|\le1}\|Ya-aY\|,
\]
and write \(Y^{(h)}\) for the diagonal amplification of \(Y\) on
\(K^h\).

\begin{theorem}[Uniform commutator estimate]\label{thm:universal}
There is an absolute constant \(C<\infty\) such that, for every complex
Hilbert space \(K\), every unital von Neumann algebra
\(P\subset\mathcal B(K)\), every \(Y\in\mathcal B(K)\), every integer
\(h\ge1\), and every \(X\in M_h(P)\),
\begin{equation}\label{eq:universal}
  \|[Y^{(h)},X]\|\le C\,g_P(Y)\,\|X\|.
\end{equation}
Here \(M_h(P)\) acts naturally on \(K^h\), and \([T,U]=TU-UT\).
\end{theorem}

\begin{corollary}[Universal hyperreflexivity]\label{cor:hyperreflexivity}
Let \(H\) be any complex Hilbert space and let
\(M\subset\mathcal B(H)\) be a unital von Neumann algebra. For
\(T\in\mathcal B(H)\), set
\[
 \alpha_M(T)=\sup\{\|(1-e)Te\|:e\in M',\ e=e^*=e^2\}.
\]
Then, with the absolute constant \(C\) from Theorem~\ref{thm:universal},
\begin{equation}\label{eq:universal-hyperreflexivity}
 \dist(T,M)\le 2C\,\alpha_M(T)\qquad(T\in\mathcal B(H)).
\end{equation}
Thus every such \(M\) is hyperreflexive with constant at most \(2C\),
independently of the algebra, its representation, and the Hilbert space.
No optimality of this constant is asserted.
\end{corollary}
```

## Reader C (verbatim)
```lean
namespace ReaderC

universe u

/-- A unital von Neumann algebra P in B(K), by the bicommutant characterisation:
P is a unital *-subalgebra (`StarSubalgebra`) with 1 in P and P'' = P. -/
def IsUnitalVN {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : StarSubalgebra ℂ (K →L[ℂ] K)) : Prop :=
  (1 : K →L[ℂ] K) ∈ P ∧
    Set.centralizer (Set.centralizer (P : Set (K →L[ℂ] K))) = (P : Set (K →L[ℂ] K))

/-- Euclidean (ℓ²) norm on K^h, the Hilbert direct sum, written out by hand. -/
noncomputable def l2norm {K : Type u} [NormedAddCommGroup K] {h : ℕ} (x : Fin h → K) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

/-- Operator norm of a map T on K^h: supremum of ‖T x‖ over the ℓ² unit ball. -/
noncomputable def opNormH {K : Type u} [NormedAddCommGroup K] {h : ℕ}
    (T : (Fin h → K) → (Fin h → K)) : ℝ :=
  sSup ((fun x => l2norm (T x)) '' {x : Fin h → K | l2norm x ≤ 1})

/-- The action of X ∈ M_h(B(K)) on K^h: (X x)_i = ∑_j X_{ij} x_j. -/
def matAct {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {h : ℕ}
    (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) (x : Fin h → K) : Fin h → K :=
  fun i => ∑ j, X i j (x j)

/-- Diagonal amplification Y^(h) of Y ∈ B(K) on K^h: (Y^(h) x)_i = Y x_i. -/
def diagAmp {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {h : ℕ}
    (Y : K →L[ℂ] K) (x : Fin h → K) : Fin h → K :=
  fun i => Y (x i)

/-- g_P(Y) = sup over a ∈ P with ‖a‖ ≤ 1 of ‖Y a − a Y‖. -/
noncomputable def gP {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : StarSubalgebra ℂ (K →L[ℂ] K)) (Y : K →L[ℂ] K) : ℝ :=
  sSup ((fun a : K →L[ℂ] K => ‖Y * a - a * Y‖) '' {a : K →L[ℂ] K | a ∈ P ∧ ‖a‖ ≤ 1})

/-- The property "C is an absolute constant for Theorem 1.2": for every complex Hilbert space K,
every unital von Neumann algebra P in B(K), every Y in B(K), every h ≥ 1 and every X in M_h(P),
‖[Y^(h), X]‖ ≤ C g_P(Y) ‖X‖, where [Y^(h), X] x = Y^(h)(X x) − X(Y^(h) x). -/
def UniformCommutatorConst (C : ℝ) : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : StarSubalgebra ℂ (K →L[ℂ] K)), IsUnitalVN P →
    ∀ (Y : K →L[ℂ] K) (h : ℕ), 1 ≤ h →
    ∀ X : Matrix (Fin h) (Fin h) (K →L[ℂ] K), (∀ i j, X i j ∈ P) →
      opNormH (fun x => diagAmp Y (matAct X x) - matAct X (diagAmp Y x)) ≤
        C * gP P Y * opNormH (matAct X)

/-- Theorem 1.1 (similarity). -/
theorem reading_thm_1_1 :
    ∀ (A : Type u) [CStarAlgebra A] (H : Type u) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →ₐ[ℂ] (H →L[ℂ] H)),
      (∃ M : ℝ, ∀ a : A, ‖π a‖ ≤ M * ‖a‖) →
      ∃ S T : H →L[ℂ] H, S * T = 1 ∧ T * S = 1 ∧
        ∃ ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H),
          (∀ a : A, ρ a = S * π a * T) ∧ ∀ a : A, ρ (star a) = star (ρ a) :=
  sorry

/-- Theorem 1.2 (uniform commutator estimate): there is an absolute constant C < ∞. -/
theorem reading_thm_1_2 : ∃ C : ℝ, UniformCommutatorConst C :=
  sorry

/-- α_M(T) = sup { ‖(1 − e) T e‖ : e ∈ M', e = e* = e² }. -/
noncomputable def alphaM {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H) : ℝ :=
  sSup ((fun e : H →L[ℂ] H => ‖(1 - e) * T * e‖) ''
    {e : H →L[ℂ] H | e ∈ Set.centralizer (M : Set (H →L[ℂ] H)) ∧ star e = e ∧ e * e = e})

/-- Corollary 1.3 (universal hyperreflexivity), with C any constant as in Theorem 1.2. -/
theorem reading_cor_1_3 (C : ℝ) (hC : UniformCommutatorConst C) :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : StarSubalgebra ℂ (H →L[ℂ] H)), IsUnitalVN M → ∀ T : H →L[ℂ] H,
      Metric.infDist T (M : Set (H →L[ℂ] H)) ≤ 2 * C * alphaM M T :=
  sorry

end ReaderC

/-!
## Comment block: ambiguities and choices (reader C, O62)

1. Hilbert spaces: "complex Hilbert space" is a complete inner product space over ℂ
   (`InnerProductSpace ℂ`, `CompleteSpace`). Algebras are B(H) = `H →L[ℂ] H`, with Mathlib's
   operator norm and adjoint (`star`).

2. Theorem 1.1. "Bounded" for π: taken as ∃ M : ℝ with ‖π a‖ ≤ M‖a‖ for all a. "Complex-linear
   unital algebra homomorphism" is `A →ₐ[ℂ] B(H)` (AlgHom preserves 1 by definition). "Invertible
   with bounded inverse" is: ∃ S, T in B(H) with S T = 1 = T S (so T = S⁻¹ is bounded). ρ is a
   *-homomorphism, formalised as `A →⋆ₐ[ℂ] B(H)`; the "in particular" clause is restated as an
   explicit conjunct although it follows from the StarAlgHom structure. The domain A is a
   `CStarAlgebra` (unital, Mathlib's class), so the unit is included.

3. Universes: K, H, A are all in one universe `u`; the statements quantify over all types in
   that universe, which is the only way to write "every Hilbert space" in a single theorem.

4. Unital von Neumann algebra: the text does not define it. I used the bicommutant form: a unital
   *-subalgebra P (StarSubalgebra, so *-closed) with 1 ∈ P and P'' = P. Von Neumann's bicommutant
   theorem says this equals WOT-closedness, so this is a faithful encoding. Commutant M' is
   `Set.centralizer`, i.e. {c | ∀ m ∈ M, m c = c m}.

5. Amplifications. K^h is given the ℓ² (Hilbert direct sum) norm, written out by hand as
   sqrt(∑ ‖x_i‖²) on `Fin h → K` (not Mathlib's PiLp, to avoid version-dependent WithLp API).
   This is exactly the Hilbert norm on K^h. M_h(P) acts by matrix multiplication, (Xx)_i = ∑_j X_ij x_j,
   and Y^(h) is the diagonal (Y^(h) x)_i = Y x_i. Operator norms of maps on K^h are suprema over the
   ℓ²-unit ball (`opNormH`). The commutator is [Y^(h), X] = Y^(h)X − XY^(h) acting on K^h, and
   ‖X‖ in the estimate is the operator norm of X on K^h, as the text states ‖X‖ for X ∈ M_h(P).

6. Junk values. `sSup` in ℝ is 0 on the empty or unbounded-above set, so I check the sets are
   fine: in `gP` the set is nonempty (a = 0 ∈ P, value 0) and bounded (‖Ya − aY‖ ≤ 2‖Y‖);
   in `alphaM` the set is nonempty (e = 0 is in M' and is a projection) and bounded by 2‖T‖
   (projections have norm ≤ 1); in `opNormH` the set is nonempty (x = 0) and bounded because the
   maps in question are bounded linear maps (for matAct X, ‖Xx‖ ≤ (∑‖X_ij‖)‖x‖; the commutator is
   a difference of bounded maps). So no junk value is used for the claimed inequalities, although
   the definitions themselves are only faithful on these bounded sets.

7. The constant C. "There is an absolute constant C<∞" is `∃ C : ℝ`. I did not add C > 0, since the
   text does not state positivity; a negative C would make the inequality false whenever the right
   side is nonzero, so the claim itself already forces the sign. Theorem 1.2 quantifies the
   universe-level `∀ K` *inside* the ∃ C, which is the literal reading of "absolute constant".

8. Theorem 1.2's C is expressed through `UniformCommutatorConst C`, a `def` that is a verbatim
   transcription of the displayed estimate (the bound is ‖[Y^(h),X]‖ ≤ C g_P(Y)‖X‖).

9. Corollary 1.3. The hypothesis hC says C is a constant as in Theorem 1.2, matching "with the
   absolute constant C from Theorem 1.1" (the text's label is thm:universal). dist(T, M) is
   Mathlib's `Metric.infDist` (inf of ‖T − S‖ over S in M). The corollary's "hyperreflexive with
   constant at most 2C" is the same inequality with the constant 2C, so it is not stated separately.
   α_M is defined with sup over projections e in M' as the text does. No optimality is claimed.

10. Not formalised: the text's remark on the history and the proof strategy (omitted lines 33–94).
    No Mathlib notion was missing; everything above is defined here from the excerpt.
-/
```

## How Lean elaborates `reading_cor_1_3`

`UniformCommutatorConst` is declared under `universe u`, so it has a universe parameter. In `reading_cor_1_3` the hypothesis `hC : UniformCommutatorConst C` is written without a universe, and Lean gives it a fresh one. The elaborated theorem has two independent universe parameters (`runs/2026-12-17T0427Z/O/kadison/ClosureBC.lean` writes it `reading_cor_1_3.{u_1, u_2}`; the closure there is stated at `.{u, u}`): the hypothesis `hC` quantifies over Hilbert spaces in one universe, the conclusion over Hilbert spaces in the other (for example the estimate assumed only for spaces in `Type 0` and the conclusion claimed for spaces in `Type 1`).

## Corrected form C'

`ReaderC.reading_cor_1_3.{u, u}`: the same text with the hypothesis and the conclusion in one universe `u` (that is, `hC : UniformCommutatorConst.{u} C`), nothing else changed.
