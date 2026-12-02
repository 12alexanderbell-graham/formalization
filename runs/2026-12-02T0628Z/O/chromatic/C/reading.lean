import Mathlib

/-!
Blind reading of the elementary positivity of chromatic quasisymmetric functions of natural
unit interval graphs (family chromatic), written from the excerpt of the paper alone. Vertices
are the elements of Fin n, with the paper's vertex i corresponding to the natural number i minus
one. The claims are stated as `sorry` theorems. See the comment block at the end for every
ambiguity and choice.
-/

open Classical

namespace ReaderC

variable {n : ℕ}

/-- The sequence h is a valid input: weakly increasing and with i at most h(i) for each vertex i.
The upper bound h(i) at most n is automatic, since h maps into Fin n. -/
def ValidH (h : Fin n → Fin n) : Prop :=
  Monotone h ∧ ∀ i, i ≤ h i

/-- The edge relation of the natural unit interval graph: the unordered pair {i, j} is an edge
exactly when, for the smaller vertex a and the larger vertex b, b is at most h(a). -/
def IsEdge (h : Fin n → Fin n) (i j : Fin n) : Prop :=
  (i < j ∧ j ≤ h i) ∨ (j < i ∧ i ≤ h j)

/-- A proper colouring: a map f from the vertices to the positive integers with distinct values
on adjacent vertices. -/
def IsProper (h : Fin n → Fin n) (f : Fin n → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ ∀ i j, IsEdge h i j → f i ≠ f j

/-- The ascent count asc_G(f): the number of edges {a, b} with a < b and f a < f b. Each edge is
counted once, through its smaller endpoint a. -/
noncomputable def asc (h : Fin n → Fin n) (f : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ IsEdge h p.1 p.2 ∧ f p.1 < f p.2)).card

/-- The exponent vector of the monomial product of x_{f(a)} over the vertices a: the finitely
supported function from the variable indices to the naturals counting how often each colour
occurs. -/
noncomputable def expo (f : Fin n → ℕ) : ℕ →₀ ℕ :=
  ∑ a, Finsupp.single (f a) 1

/-- The chromatic quasisymmetric function chi_G(X; q) as a formal power series in the countably
many variables x_0, x_1, ... (indexed by ℕ), with coefficients in ℕ[q] = Polynomial ℕ. The
coefficient of the monomial with exponent vector d is the sum over proper colourings f with
expo f = d, each weighted by q to the power asc_G(f). Such colourings take values in the support
of d, a finite set, so the sum is finite and well defined. Colour 0 is never used, since
proper colourings take positive values. -/
noncomputable def chi (h : Fin n → Fin n) : MvPowerSeries ℕ (Polynomial ℕ) :=
  fun d =>
    ∑ f ∈ Fintype.piFinset (fun _ : Fin n => d.support),
      if IsProper h f ∧ expo f = d then Polynomial.X ^ asc h f else 0

/-- The elementary symmetric function e_k in the countably many variables: the coefficient of
the exponent vector d is 1 when d is a 0-1 vector with total degree k, and 0 otherwise. -/
noncomputable def eK (k : ℕ) : MvPowerSeries ℕ (Polynomial ℕ) :=
  fun d => if (∀ i, d i ≤ 1) ∧ d.sum (fun _ m => m) = k then 1 else 0

/-- e_lambda for a multiset of parts: the product of e over the parts. For a partition lambda
this is the product of e_{lambda_i} over its parts. -/
noncomputable def eMS (μ : Multiset ℕ) : MvPowerSeries ℕ (Polynomial ℕ) :=
  (μ.map eK).prod

/-- D_G^0: the permutations sigma of [n] such that whenever sigma_i > sigma_{i+1}, the pair
{sigma_i, sigma_{i+1}} is an edge of G. Positions are the vertices of Fin n, and sigma_i is
sigma i. -/
noncomputable def DG0 (h : Fin n → Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter
    (fun σ => ∀ i j : Fin n, j.val = i.val + 1 → σ j < σ i → IsEdge h (σ i) (σ j))

/-- ginv_G(sigma): the number of position pairs i < j with sigma_i > sigma_j and the pair
{sigma_i, sigma_j} an edge of G. -/
noncomputable def ginv (h : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ IsEdge h (σ p.1) (σ p.2))).card

/-- Theorem 1.1. There is a deterministic terminating procedure theta that, given n, a natural
unit interval graph on [n] (encoded by its sequence h) and a sigma in D_G^0, returns a partition
theta_G(sigma) of n, such that chi_G(X; q) equals the sum over sigma in D_G^0 of
q to the ginv_G(sigma) times e of theta_G(sigma). The procedure is one total function of all its
inputs, uniform in n and G. -/
theorem reading_chromatic_thm_1_1 :
    ∃ θ : (n : ℕ) → (Fin n → Fin n) → Equiv.Perm (Fin n) → Nat.Partition n,
      ∀ (n : ℕ) (h : Fin n → Fin n), ValidH h →
        chi h = ∑ σ ∈ DG0 h, MvPowerSeries.C (Polynomial.X ^ ginv h σ) * eMS (θ n h σ).parts :=
  sorry

/-- The "in particular": every elementary coefficient of chi_G(X; q) lies in ℕ[q]. Formalized as:
for every valid h there is an expansion chi = sum over partitions l of C(c l) times e_l, with each
coefficient c l in Polynomial ℕ. -/
theorem reading_chromatic_in_particular :
    ∀ (n : ℕ) (h : Fin n → Fin n), ValidH h →
      ∃ c : Nat.Partition n → Polynomial ℕ,
        chi h = ∑ l : Nat.Partition n, MvPowerSeries.C (c l) * eMS l.parts :=
  sorry

/-- The path example (main:path-example): for the path 1 - 2 - 3, that is h = (2, 3, 3) in the
paper's one-based notation, which is ![1, 2, 2] in the zero-based notation used here,
chi_G(X; q) equals q e_{(2,1)} + (1 + q + q^2) e_{(3)}. -/
theorem reading_chromatic_path_example :
    chi (n := 3) (![1, 2, 2] : Fin 3 → Fin 3) =
      MvPowerSeries.C Polynomial.X * eMS ({2, 1} : Multiset ℕ) +
        MvPowerSeries.C (1 + Polynomial.X + Polynomial.X ^ 2) * eMS ({3} : Multiset ℕ) :=
  sorry

end ReaderC

/-
AMBIGUITIES AND CHOICES (chromatic)

1. Vertices. The paper uses vertices 1, ..., n. I use Fin n with vertex i of the paper being the
   element i minus one of Fin n. Order, the edge relation, and the sequence h are transported
   accordingly, so the graph is the same. The condition i at most h(i) at most n becomes i at most
   h(i) in Fin n, and weak monotonicity becomes Monotone h.

2. Natural unit interval graph. The edge set is {i, j} with i < j at most h(i). I encode this as
   the symmetric relation IsEdge, so a pair is an edge when the smaller vertex a has the larger
   vertex b at most h(a). The graph is determined by h, and h is determined by the graph (h(i)
   is the largest forward neighbour of i, or i itself), so passing h to the procedure is
   passing the graph.

3. Proper colourings. A map f from vertices to positive integers with distinct values on
   adjacent vertices. Colours are naturals, and the positivity clause enforces the paper's
   f : [n] -> N_{>0}. The colour set is ℕ, and colour 0 is excluded by positivity.

4. Variables. The paper's X = (x_1, x_2, ...) is indexed by ℕ, so x_0 exists but never occurs
   in chi, since colourings are positive. Countably many variables are handled by
   MvPowerSeries ℕ: a monomial is a finitely supported exponent vector, and power series allow
   infinitely many variables as long as each monomial has finite degree. The coefficient of each
   monomial is a finite sum: the colourings with a given exponent vector d take values in the
   finite support of d (junk-free, since the sum is over piFinset of the support).

5. Coefficients. ℕ[q] is Polynomial ℕ (the q-variable is Polynomial.X). The power series
   coefficients are in ℕ[q], as the paper requires ("coefficients in ℕ[q]" in the elementary
   basis). I chose ℕ, not ℤ, for the power series coefficient ring; this is the reading in which
   the statement is about ℕ[q] directly.

6. asc. Counted over ordered pairs (a, b) with a < b and {a, b} an edge, with f a < f b, so each
   edge is counted once. This matches the paper's count over unordered edges with a < b.

7. e_k and e_lambda. e_k is the power series whose coefficient at d is 1 when d is a 0-1 vector
   of total degree k, and 0 otherwise. This is the sum over k-element subsets of the product of
   those variables. e_0 is 1. e_lambda is the product of e over the parts; partitions are given
   by Nat.Partition n, and eMS takes a multiset of parts. The "∑" with an empty multiset is 1.

8. D_G^0 and ginv. The permutation sigma is an Equiv.Perm (Fin n), with sigma_i = sigma i. The
   descent condition is sigma_i > sigma_{i+1} with i and i+1 positions; in code, j = i + 1 as
   naturals. ginv counts pairs of positions i < j with sigma_i > sigma_j and {sigma_i, sigma_j} an
   edge (IsEdge is symmetric, so the order of the two values does not matter).

9. Theorem 1.1, "deterministic terminating procedure". A Lean function is total and deterministic
   by construction, so termination and determinism are built into the existential
   ∃ theta. The procedure's running time, and whether theta is computable in the sense of
   Turing machines, are not formalized. The paper says "its running time may be large", so no
   polynomial bound is claimed or formalized. theta is a function of n, the graph (through h) and
   sigma; the text's procedure takes (G, sigma), which determines h as noted in item 2. The
   identity is required only for valid h and for the sum over sigma in D_G^0; theta's values
   outside D_G^0 are unconstrained.

10. Partition output. theta returns Nat.Partition n, a partition of n by the Mathlib structure,
    so theta_G(sigma) has positive parts summing to n. This matches "a partition theta_G(sigma)
    of n".

11. Uniformity. The theorem quantifies over all n and all valid h inside the existential over theta,
    so one procedure works for all n and G, as the text says ("uniformly in n and G").

12. "In particular". The text says every elementary coefficient of chi lies in ℕ[q]. The
    elementary coefficients of a symmetric function in the basis e_lambda are determined (the e
    are a basis of the symmetric functions in the usual sense), but I did not formalize uniqueness
    or the symmetry of chi. I formalized the consequence as the existence of an expansion
    chi = sum over partitions of C(c_l) times e_l with c_l in Polynomial ℕ. Since the coefficient
    type is already Polynomial ℕ, this is the content of the claim as stated; the substance of the
    claim lies in the theorem's expansion.

13. Path example. h = (2, 3, 3) in one-based notation is ![1, 2, 2] in zero-based notation. The
    graph is the path 0 - 1 - 2 (i.e. 1 - 2 - 3). The expansion is chi = q e_{(2,1)} + (1 + q + q^2)
    e_{(3)}, with e_lambda given by eMS on the multisets {2, 1} and {3}. The theorem's
    main:path-example is stated as an equation in the power series, not as a claim about which
    permutation goes to which partition; the procedure's individual choice is not given by this
    equation (as the paper also says).

14. Symmetry. The excerpt says the function is symmetric (proved by Shareshian and Wachs), and
    the theorem's identity lies in the symmetric functions. I did not formalize the symmetric
    function ring; the power series is in the countably many variables without a symmetry clause.

15. Junk values. ℕ subtraction does not occur. Division does not occur. The Finset sums are over
    finite types (Fin n, Equiv.Perm (Fin n), piFinset of finite supports, Nat.Partition n), so
    cardinalities are the genuine finite counts. Polynomial.X ^ asc uses natural powers only.
-/
