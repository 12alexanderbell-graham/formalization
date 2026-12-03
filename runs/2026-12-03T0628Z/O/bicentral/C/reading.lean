import Mathlib

/-!
Blind reading C of O135, "Bounded recovery for modular spectral averages".
Source used: bicentral/sources/bicentral.tex only.

Setting: a von Neumann algebra M on a complex Hilbert space H, with a standard
form (H, xi) of a faithful normal state phi. Theorems: bounded recovery
(rec:bounded), spectral intertwining rigidity (thm:rigidity). Theorem 1.1 is
not written, see the comment block at the end.
-/

open Filter Topology MeasureTheory Set

namespace ReaderC

noncomputable section

section Setup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Commutant of a set of bounded operators. -/
def commutant (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∀ s ∈ S, T * s = s * T}

/-- A von Neumann algebra on H, as a set of bounded operators: a unital
*-subalgebra equal to its bicommutant (von Neumann's bicommutant theorem is
used as the definition). -/
structure IsVonNeumann (M : Set (H →L[ℂ] H)) : Prop where
  one_mem : (1 : H →L[ℂ] H) ∈ M
  add_mem : ∀ a b, a ∈ M → b ∈ M → a + b ∈ M
  mul_mem : ∀ a b, a ∈ M → b ∈ M → a * b ∈ M
  smul_mem : ∀ (c : ℂ) a, a ∈ M → c • a ∈ M
  star_mem : ∀ a, a ∈ M → star a ∈ M
  bicomm : M = commutant (commutant M)

/-- Bounded continuous scalar function on ℝ. -/
def IsBddCont (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- The function x ↦ e^{itx}, bounded continuous on ℝ for each real t. -/
def expCalc (t : ℝ) : ℝ → ℂ :=
  fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

/-- U_t = e^{itD}, computed from a bounded functional calculus F of D. -/
def Ufun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : (ℝ → ℂ) → (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  F (expCalc t)

/-- Standard form data (M, xi, D, J, Delta^{1/2}) for the faithful normal state
phi(a) = inner xi (a xi). The modular operator Delta is not an element of
Mathlib, so D = log Delta is represented only through its bounded functional
calculus Fcal, and Delta^{1/2} only through its graph Dsq. -/
structure StdForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : Set (H →L[ℂ] H)
  isVN : IsVonNeumann M
  ξ : H
  /-- xi is cyclic for M: the vectors a xi, a in M, are dense. -/
  cyclic : Dense ((fun a : H →L[ℂ] H => a ξ) '' M)
  /-- xi is separating for M: a xi = 0 with a in M forces a = 0. -/
  separating : ∀ a ∈ M, a ξ = 0 → a = 0
  /-- Bounded functional calculus f ↦ f(D) for bounded continuous f. -/
  Fcal : (ℝ → ℂ) → (H →L[ℂ] H)
  Fcal_one : Fcal (fun _ => 1) = 1
  Fcal_add : ∀ f g, IsBddCont f → IsBddCont g →
    Fcal (fun x => f x + g x) = Fcal f + Fcal g
  Fcal_mul : ∀ f g, IsBddCont f → IsBddCont g →
    Fcal (fun x => f x * g x) = Fcal f * Fcal g
  Fcal_star : ∀ f, IsBddCont f →
    Fcal (fun x => (starRingEnd ℂ) (f x)) = star (Fcal f)
  /-- Modular conjugation J, an antiunitary involution. -/
  J : H → H
  J_add : ∀ x y, J (x + y) = J x + J y
  J_smul : ∀ (c : ℂ) x, J (c • x) = (starRingEnd ℂ c) • J x
  J_inner : ∀ x y, inner ℂ (J x) (J y) = inner ℂ y x
  J_invol : ∀ x, J (J x) = x
  /-- Graph of Delta^{1/2}. Positivity and self-adjointness of this operator
  are NOT encoded (Mathlib has no unbounded operators). -/
  Dsq : Set (H × H)
  /-- Tomita relation: the closed operator S = J Delta^{1/2} is the closure of
  a xi ↦ a* xi on M xi, i.e. its graph is the closure of the set below. -/
  tomita : closure {p : H × H | ∃ a ∈ M, p = (a ξ, (star a) ξ)} =
    {p | ∃ y, (p.1, y) ∈ Dsq ∧ p.2 = J y}
  /-- Standard modular identity U_t (a xi) = sigma_t(a) xi, with
  sigma_t(a) = U_t a U_{-t}. -/
  modular : ∀ t : ℝ, ∀ a ∈ M,
    Ufun Fcal t (a ξ) = (Ufun Fcal t * a * Ufun Fcal (-t)) ξ

namespace StdForm

variable (S : StdForm H)

/-- U_t = e^{itD}. -/
def U (t : ℝ) : H →L[ℂ] H := Ufun S.Fcal t

/-- sigma_t(a) = U_t a U_{-t}. -/
def sigma (t : ℝ) (a : H →L[ℂ] H) : H →L[ℂ] H := S.U t * a * S.U (-t)

/-- The faithful normal state phi(a) = inner xi (a xi); this is the excerpt's
<a xi, xi> written in Mathlib's convention (Mathlib's inner is linear in the
second argument). -/
def phi (a : H →L[ℂ] H) : ℂ := inner ℂ S.ξ (a S.ξ)

/-- Fixed points of sigma in M, i.e. the centralizer M_phi. -/
def centralizer : Set (H →L[ℂ] H) :=
  {a | a ∈ S.M ∧ ∀ t : ℝ, S.sigma t a = a}

/-- The hypothesis M_phi = C1. -/
def ergodic : Prop :=
  S.centralizer = {a | ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)}

/-- Predual norm of a functional psi on M: sup of |psi a| over the unit ball of M.
Junk-free here because the functionals used are bounded on the unit ball. -/
def predNorm (psi : (H →L[ℂ] H) → ℂ) : ℝ :=
  sSup ((fun a => ‖psi a‖) '' {a | a ∈ S.M ∧ ‖a‖ ≤ 1})

/-- D-spectral support of h in the set I: f(D) h = 0 for every bounded
continuous f vanishing on I. -/
def SpecSuppIn (h : H) (I : Set ℝ) : Prop :=
  ∀ f : ℝ → ℂ, IsBddCont f → (∀ x ∈ I, f x = 0) → S.Fcal f h = 0

end StdForm

/-- Free ultrafilter on ℕ. -/
def IsFreeUltra (ω : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, ({n} : Set ℕ)ᶜ ∈ (ω : Filter ℕ)

/-- Uniform probability measure on [-k, k]; for k = 0 the Dirac mass at 0. -/
def unifMeas (k : ℕ) : Measure ℝ :=
  if k = 0 then Measure.dirac 0
  else ENNReal.ofReal (1 / (2 * (k : ℝ))) • volume.restrict (Icc (-(k : ℝ)) (k : ℝ))

/-- The mean m_t f = v: f is bounded continuous and the ultrafilter limit of
the integrals against unifMeas k is v. Relation form: no junk value for a
non-convergent limit, and no junk integral for a non-integrable f. -/
def HasMean (ω : Ultrafilter ℕ) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  (Continuous f ∧ ∃ C : ℝ, ∀ t, |f t| ≤ C) ∧
    Tendsto (fun k : ℕ => ∫ t, f t ∂(unifMeas k)) (ω : Filter ℕ) (𝓝 v)

/-- Bounded recovery (rec:bounded), every quantifier as printed. The mean is
the relation HasMean; limsup_n m_t ||T U_t h_n||^2 > 0 is written as: some
c > 0 exceeds the limit-values frequently. -/
theorem reader_bounded_recovery (S : StdForm H) (hM : S.ergodic)
    (ω : Ultrafilter ℕ) (hω : IsFreeUltra ω)
    (T : H →L[ℂ] H) (s : ℝ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (h : ℕ → H) (hunit : ∀ n, ‖h n‖ = 1)
    (hsupp : ∀ n, S.SpecSuppIn (h n) (Icc (s - δ n) (s + δ n)))
    (hlim : ∃ c : ℝ, 0 < c ∧
      ∃ᶠ n in atTop, ∃ v : ℝ, HasMean ω (fun t => ‖T (S.U t (h n))‖ ^ 2) v ∧ c < v) :
    ∃ nj : ℕ → ℕ, StrictMono nj ∧
      ∃ (v : ℕ → H →L[ℂ] H) (Cs η : ℝ), 0 < η ∧ ∀ j,
        v j ∈ S.M ∧ ‖v j‖ ≤ Cs ∧ η ≤ ‖T (v j S.ξ)‖ ∧
        S.SpecSuppIn (v j S.ξ) (Icc (s - 4 * δ (nj j)) (s + 4 * δ (nj j))) := sorry

/-- A continuous phi-preserving action b : R acting on M by *-automorphisms. -/
structure PhiPresAction (S : StdForm H) where
  act : ℝ → (H →L[ℂ] H) → (H →L[ℂ] H)
  maps : ∀ s a, a ∈ S.M → act s a ∈ S.M
  surj : ∀ s, ∀ a ∈ S.M, ∃ x ∈ S.M, act s x = a
  zero : ∀ a, act 0 a = a
  add : ∀ s t a, act (s + t) a = act s (act t a)
  map_one : ∀ s, act s 1 = 1
  map_mul : ∀ s a b, a ∈ S.M → b ∈ S.M → act s (a * b) = act s a * act s b
  map_add : ∀ s a b, a ∈ S.M → b ∈ S.M → act s (a + b) = act s a + act s b
  map_smul : ∀ s (c : ℂ) a, a ∈ S.M → act s (c • a) = c • act s a
  map_star : ∀ s a, a ∈ S.M → act s (star a) = star (act s a)
  phi_pres : ∀ s a, a ∈ S.M → S.phi (act s a) = S.phi a
  /-- Stand-in for u-continuity: for each a in M and vectors x, y, the map
  s ↦ <y, b_s(a) x> is continuous (weak operator continuity, not the
  sigma-weak continuity that the excerpt asks for). -/
  cont : ∀ a ∈ S.M, ∀ x y : H, Continuous fun s => inner ℂ y (act s a x)

/-- Spectral intertwining rigidity (thm:rigidity): b_s = id_M for every s.
The premise (eq:flow-property) is written with the predual norm of
phi w_n - e^s w_n phi, where (phi w)(a) = phi(w a) and (w phi)(a) = phi(a w). -/
theorem reader_rigidity (S : StdForm H) (hM : S.ergodic) (A : PhiPresAction S)
    (hflow : ∀ s : ℝ, ∀ w : ℕ → H →L[ℂ] H, (∀ n, w n ∈ S.M) → (∃ C : ℝ, ∀ n, ‖w n‖ ≤ C) →
      ∀ a ∈ S.M,
        Tendsto (fun n => S.predNorm
          (fun b => S.phi (w n * b) - ((Real.exp s : ℝ) : ℂ) * S.phi (b * w n)))
          atTop (𝓝 0) →
        ∀ x : H, Tendsto (fun n => ‖(w n * a - A.act s a * w n) x‖) atTop (𝓝 0)) :
    ∀ s : ℝ, ∀ a ∈ S.M, A.act s a = a := sorry

end Setup

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O135)

1. Standard form. H is an abstract complex Hilbert space. M is a set of
   bounded operators with IsVonNeumann: unital, closed under +, *, complex
   scalars, adjoint, and equal to its bicommutant (von Neumann's theorem used
   as the definition; this is the usual definition). Cyclic: the set
   {a xi : a in M} is dense. Separating: a xi = 0 with a in M gives a = 0.
   Faithful normal state: phi(a) = inner xi (a xi) is a vector state, so it is
   normal; it is faithful because for a in M, phi(a* a) = 0 gives a xi = 0,
   then a = 0 by separation. Faithfulness is therefore not a separate field.

2. Convention. The excerpt's <a xi, xi> is linear in the first variable. Mathlib's
   inner is linear in the second variable, so the excerpt's <a xi, xi> is
   written as inner xi (a xi). The modular identities are recorded with the
   same meaning; phi is a state with phi(1) = 1 (not checked as a field).

3. Modular operator. Mathlib has no unbounded operators and no Tomita-Takesaki
   theory. The data are:
   - Fcal : (R -> C) -> B(H), a bounded functional calculus of D, required to
     be additive, multiplicative and *-preserving on bounded continuous
     functions with Fcal 1 = 1. The norm bound ||f(D)|| <= sup |f| and the
     spectral measure of D are NOT encoded; only these algebraic axioms.
   - U_t = Fcal(x ↦ e^{itx}) (function Ufun), so U_t = e^{itD}.
   - Dsq : Set (H x H) stands for the graph of Delta^{1/2}. Its positivity and
     self-adjointness are NOT encoded.
   - J : H -> H is an antiunitary involution given as additive, conjugate
     homogeneous, inner-product-reversing, and involutive. Surjectivity
     follows from involutivity.
   - tomita: the graph of the closed operator S = J Delta^{1/2} equals the
     closure in H x H of {(a xi, a* xi) : a in M}, and it equals
     {(x, J y) : (x, y) in Dsq}. This is the excerpt's S(a xi) = a* xi with
     S = J Delta^{1/2}.
   - modular: U_t (a xi) = sigma_t(a) xi for a in M, as in
     (eq:modular-identities). The excerpt's other identity, e^{D/2} a xi = xi a,
     is not written (Delta^{1/2} is only a graph).
   Consequence: the characterization of D and J is weaker than in the paper.
   Anything that depends on D beyond these axioms is not captured.

4. sigma_t(a) = U_t a U_{-t}, as printed. M_phi is {a in M : sigma_t a = a for all t}.
   "M_phi = C1" is written as this set equal to {c • 1 : c in C}.

5. D-spectral support of h in I: f(D) h = 0 for each bounded continuous f
   with f = 0 on I. This is the usual definition, written with IsBddCont.

6. Mean. unifMeas k is the uniform probability on [-k, k] (Lebesgue on the
   interval scaled by 1/(2k)). For k = 0 the excerpt's interval is a point,
   so I use the Dirac mass at 0; the choice does not affect the ultrafilter
   limit. The limit is a relation (HasMean): HasMean omega f v says the
   integrals against unifMeas k tend to v along omega. This avoids limUnder
   junk. Integrability: f must be bounded and continuous, so the integral is
   not a junk integral. The mean of a bounded continuous f exists for a free
   ultrafilter, but the code does not prove it; it asserts a value v only
   through HasMean.
   Free ultrafilter: every singleton's complement lies in omega (IsFreeUltra).
   The excerpt says only "a free ultrafilter omega on N". The mean
   m_t f is the value v with HasMean omega f v.

7. limsup. limsup_n m_t ||T U_t h_n||^2 > 0 is written as: there is c > 0
   with, for infinitely many n (frequently), some mean value v with c < v. For a
   sequence of values in [0, infinity) this is equivalent to limsup > 0. The
   means exist for each n (bounded continuous integrand), so no information is
   lost. Frequently is the ∃ᶠ filter, not a subsequence existential.

8. Bounded recovery. The subsequence is nj : N -> N strictly monotone. The
   bound C_* is the real Cs (finite by construction). The constant eta > 0 is
   chosen before the quantifier over j, as printed. Each v j is in M.
   Band: [s - 4 delta_{n_j}, s + 4 delta_{n_j}] as printed.
   Unit vectors: ||h n|| = 1. delta_n > 0 and delta -> 0 are included.
   The excerpt's hypothesis "M_phi = C1" is the hypothesis hM (ergodic).

9. Rigidity. The continuous phi-preserving action b : R -> Aut(M) is encoded
   as PhiPresAction: b_s is a unital *-homomorphism of M, a group action
   (b_0 = id, b_{s+t} = b_s b_t), surjective on M, phi-preserving, and
   WOT-continuous in s for each a in M. The excerpt asks for u-continuity
   (continuity of Aut(M) in the u-topology). WOT-continuity is a stand-in,
   flagged here. The surjectivity field is a consequence of the group
   action structure and is included for clarity.
   The predual norm ||phi w - e^s w phi||_{M_*} is the sup over the unit ball
   of M of |(phi w - e^s w phi)(a)|, with (phi w)(a) = phi(w a) and
   (w phi)(a) = phi(a w). The sup is junk-free only because the functional is
   bounded on the unit ball (it is, since phi is a bounded functional).
   Each premise of (eq:flow-property) is included: uniform bound, a in M,
   predual norm -> 0 implies strong convergence of w_n a - b_s(a) w_n.
   The conclusion b_s = id_M is for every s, as printed.

10. Theorem 1.1 (type III_1 factor with separable predual, BC(M, phi) = C1)
    is NOT written. Reason: the excerpt uses the symbol BC and the phrase
    "type III_1 factor" but does not define the bicentralizer BC(M, phi) or
    the type III_1 condition (Connes' invariant S(M) = [0, infinity) or the
    lack of a Connes-type definition). Mathlib has no type III classification
    either. I cannot write it from the excerpt alone.

11. Not written: the abstract sentence (it describes the theorems above), the
    remark about the conditional expectation (HI2017), and the sentence about
    the announced absolute theorem. These are not claims in the excerpt's
    numbered statements.
-/
