import Mathlib

open MvPolynomial

namespace ReaderVPB

universe u v

/-! ### Circuits -/

/-- A list of polynomials over `R` in variables `σ` is an arithmetic circuit: each entry is a
variable, a constant, or the sum or product of two *earlier* entries (possibly the same one). -/
def IsCircuit {R : Type*} {σ : Type*} [CommSemiring R] (L : List (MvPolynomial σ R)) : Prop :=
  ∀ i : Fin L.length,
    (∃ x : σ, L[i] = X x) ∨ (∃ c : R, L[i] = C c) ∨
    (∃ j k : Fin L.length, j < i ∧ k < i ∧ L[i] = L[j] + L[k]) ∨
    (∃ j k : Fin L.length, j < i ∧ k < i ∧ L[i] = L[j] * L[k])

/-- `L` is a circuit for `f` (computes `f`): `f` is one of the entries. Size is `L.length`. -/
def CircuitFor {R : Type*} {σ : Type*} [CommSemiring R]
    (L : List (MvPolynomial σ R)) (f : MvPolynomial σ R) : Prop :=
  IsCircuit L ∧ f ∈ L

/-! ### PERM and HC -/

/-- `PERM_m = ∑_{σ ∈ S_m} ∏_i x_{i,σ(i)}`. -/
noncomputable def PERM (k : Type u) [Field k] (m : ℕ) : MvPolynomial (Fin m × Fin m) k :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, X (i, σ i)

open Classical in
/-- `HC_m`: sum over permutations with a single cycle through all `m` points. -/
noncomputable def HC (k : Type u) [Field k] (m : ℕ) : MvPolynomial (Fin m × Fin m) k :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun σ => σ.IsCycleOn (Set.univ : Set (Fin m))),
    ∏ i : Fin m, X (i, σ i)

/-- The size bound `m ^ (c * (log₂ m)^(1/3))`. -/
noncomputable def sizeBound (c : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (c * (Real.logb 2 (m : ℝ)) ^ ((1 : ℝ) / 3))

/-- Every circuit for `HC_m` (and for `PERM_m` if `p ≠ 2`) over `k` has more than the bound. -/
def LowerBound (k : Type u) [Field k] (p : ℕ) (c : ℝ) (m : ℕ) : Prop :=
  (∀ L : List (MvPolynomial (Fin m × Fin m) k), CircuitFor L (HC k m) →
      sizeBound c m < (L.length : ℝ)) ∧
  (p ≠ 2 → ∀ L : List (MvPolynomial (Fin m × Fin m) k), CircuitFor L (PERM k m) →
      sizeBound c m < (L.length : ℝ))

/-- Theorem 1.1 (for fields of two universes `u`, `v` with the same `c` and `m₀`). -/
theorem reading_thm_1_1.{u', v'} :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
      (∀ (k : Type u') [Field k], CharP k p → ∀ m : ℕ, m₀ ≤ m → LowerBound k p c m) ∧
      (∀ (k : Type v') [Field k], CharP k p → ∀ m : ℕ, m₀ ≤ m → LowerBound k p c m) := sorry

/-! ### VP, VNP, VP-bar -/

/-- "bounded by a polynomial in `n`". -/
def PolyBounded (q : ℕ → ℕ) : Prop := ∃ a d : ℕ, ∀ n, q n ≤ a * (n + 1) ^ d

/-- Number of variables occurring in `f`. -/
noncomputable def numVars {σ : Type*} {R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : ℕ :=
  f.vars.card

/-- Family in VP: number of variables, total degree and the least circuit size polynomially bounded. -/
def InVPGen {σ : Type*} (k : Type u) [Field k] (f : ℕ → MvPolynomial σ k) : Prop :=
  PolyBounded (fun n => numVars (f n)) ∧ PolyBounded (fun n => (f n).totalDegree) ∧
  ∃ a d : ℕ, ∀ n, ∃ L : List (MvPolynomial σ k), CircuitFor L (f n) ∧ L.length ≤ a * (n + 1) ^ d

def VP (k : Type u) [Field k] : Set (ℕ → MvPolynomial ℕ k) := {f | InVPGen k f}

/-- Substitute `e ∈ {0,1}^r` for the variables `inr j` (`j < r`; other `inr j` go to `0`),
keep `inl i ↦ X i`. -/
noncomputable def subst {k : Type u} [Field k] (r : ℕ) (e : Fin r → Bool) :
    ℕ ⊕ ℕ → MvPolynomial ℕ k :=
  Sum.elim X (fun j => if h : j < r then C (if e ⟨j, h⟩ then 1 else 0) else 0)

/-- VNP: `f_n = ∑_{e ∈ {0,1}^{r(n)}} g_n(x, e)`, `g ∈ VP`, `r` polynomially bounded. -/
def VNP (k : Type u) [Field k] : Set (ℕ → MvPolynomial ℕ k) :=
  {f | ∃ (r : ℕ → ℕ) (g : ℕ → MvPolynomial (ℕ ⊕ ℕ) k), PolyBounded r ∧ InVPGen k g ∧
      ∀ n, f n = ∑ e : Fin (r n) → Bool, bind₁ (subst (r n) e) (g n)}

/-- `P` over `k((ε))` approximates `f` over `k`: `P = f + ε g`, `g` with coefficients in `k[[ε]]`. -/
def Approximates {σ : Type*} (k : Type u) [Field k] (P : MvPolynomial σ (LaurentSeries k))
    (f : MvPolynomial σ k) : Prop :=
  ∃ g : MvPolynomial σ (LaurentSeries k),
    (∀ d, g.coeff d ∈ Set.range (HahnSeries.ofPowerSeries ℤ k)) ∧
    P = MvPolynomial.map (algebraMap k (LaurentSeries k)) f +
        C (HahnSeries.single (1 : ℤ) (1 : k)) * g

/-- `L` is a circuit over `k((ε))` approximating `f`. -/
def ApproxCircuitFor {σ : Type*} (k : Type u) [Field k] (L : List (MvPolynomial σ (LaurentSeries k)))
    (f : MvPolynomial σ k) : Prop :=
  IsCircuit L ∧ ∃ P ∈ L, Approximates k P f

/-- VP-bar: as VP, with approximating circuits. -/
def VPbar (k : Type u) [Field k] : Set (ℕ → MvPolynomial ℕ k) :=
  {f | PolyBounded (fun n => numVars (f n)) ∧ PolyBounded (fun n => (f n).totalDegree) ∧
    ∃ a d : ℕ, ∀ n, ∃ L : List (MvPolynomial ℕ (LaurentSeries k)),
      ApproxCircuitFor k L (f n) ∧ L.length ≤ a * (n + 1) ^ d}

/-- Approximate lower bound. -/
def ApproxLowerBound (k : Type u) [Field k] (p : ℕ) (c : ℝ) (m : ℕ) : Prop :=
  (∀ L : List (MvPolynomial (Fin m × Fin m) (LaurentSeries k)), ApproxCircuitFor k L (HC k m) →
      sizeBound c m < (L.length : ℝ)) ∧
  (p ≠ 2 → ∀ L : List (MvPolynomial (Fin m × Fin m) (LaurentSeries k)),
      ApproxCircuitFor k L (PERM k m) → sizeBound c m < (L.length : ℝ))

/-- Corollary 1.2. -/
theorem reading_cor_1_2.{w} : ∀ (k : Type w) [Field k], VP k ⊂ VNP k := sorry

/-- Theorem 1.4. -/
theorem reading_thm_1_4.{u', v'} :
    (∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
      (∀ (k : Type u') [Field k], CharP k p → ∀ m : ℕ, m₀ ≤ m → ApproxLowerBound k p c m) ∧
      (∀ (k : Type v') [Field k], CharP k p → ∀ m : ℕ, m₀ ≤ m → ApproxLowerBound k p c m)) ∧
    (∀ (k : Type u') [Field k], ¬ VNP k ⊆ VPbar k) := sorry

end ReaderVPB

/-
AMBIGUITIES AND CHOICES

* Circuit: list L of MvPolynomial σ R; entry i is X x, C c, or sum/product of entries j,k < i (j=k
  allowed). Size = L.length (variables and constants count). Not a smaller measure.
* "circuit for f": f ∈ L (paper: circuit computes each entry). Quantifying over all L with f ∈ L
  includes the "last entry" circuits, so the lower bound is the stronger one. For upper bounds
  (VP) the existence of such L is weaker than "last" by nothing: truncating L at f gives a last-entry
  circuit of no greater size, so no easier.
* Constants come from R = k itself (or k((ε)) for approximating circuits), not a larger ring.
* PERM_m: all of Perm (Fin m), variables x_(i,j) of type Fin m × Fin m. HC_m: permutations with
  IsCycleOn univ (one orbit through all m points; for m≥1 this has (m-1)! elements, m=1 gives id).
  Junk at m=0 irrelevant since m ≥ m₀ with m₀ existential.
* Field and characteristic: `CharP k p` with p = 0 or prime; p=0 is characteristic zero. Universe:
  Lean fields live in a universe; theorems are universe polymorphic, and 1.1 and 1.4 state the same
  c and m₀ simultaneously for fields in two independent universes u', v' (so c, m₀ are not
  universe-specific between those two). For three or more universes it is the same by repetition;
  not stated. m₀ depends only on p (chosen before the field), c before p. "m ≥ m₀" for all m.
* Bound: m^(c (log₂ m)^(1/3)) with Real.logb 2 and real rpow; `>` as strict `<` on reals.
  For m ≥ 2, log ≥ 1 > 0, normal values. At m=0,1: logb 2 0 = 0, logb 2 1 = 0, rpow gives 0^0=1,
  1^0=1; irrelevant, as m ≥ m₀ and m₀ existential (it may be chosen large but that is as in source).
  ℕ subtraction not used.
* Family: ℕ → MvPolynomial ℕ k; number of variables = card of `vars` (variables occurring),
  degree = totalDegree, size = least list length. "Polynomially bounded": ∃ a d, q n ≤ a (n+1)^d.
  VP requires all three (variables, degree, size); no degree bound would be larger class.
* VNP: g in VP over variables ℕ ⊕ ℕ (inl = x, inr = e). The sum over Fin (r n) → Bool; e_j (j < r n)
  replaced by constant 0/1; unused inr j go to 0. r is required polynomially bounded (the
  smaller, standard class; unbounded r would give a larger VNP, a weaker non-containment claim,
  so this choice does not weaken VNP ⊄ VP-bar). Source gives no r restriction; standard is chosen.
* VP-bar: same as VP, with the *family f_n* bounded in variables and degree, and the smallest
  circuit over k((ε)) = LaurentSeries k approximating f_n bounded in size. Approximates:
  exists g over k((ε)) with all coefficients in range of ofPowerSeries (k[[ε]]) and P = f + ε g,
  where ε = single 1 1, f mapped by algebraMap. Coefficientwise statement is thus implied.
* "Proper subset": `VP k ⊂ VNP k` (ssubset: ⊆ and ≠). VNP ⊄ VP-bar: ¬ (VNP ⊆ VPbar).
  Corollary 1.2 is for every field in every universe w (universe polymorphic).
  Theorem 1.4 "in particular" is stated for universe u'. HC_m ∈ VNP is not proved or used here.
* Local instances: `[Field k]` binder after `∀ (k : Type _)` is intended; no structure is bound by
  ∃ that affects later statements.
-/
