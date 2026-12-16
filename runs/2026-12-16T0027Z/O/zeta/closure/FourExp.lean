import Mathlib
import Readings.ZetaA
import Readings.ZetaB
import Readings.ZetaC
import ComparatorChallenges.FourExponentials
import ComparatorChallenges.ComplexFourExponentials
import ComparatorChallenges.ComplexLogarithms

/-!
# Closure, assignment `FourExp` (family 382, run 2026-12-16T0027Z)

Readings `reading_four_exp`, `reading_strong_four_exp`, `reading_logs_indep`,
`reading_pi_log_primes` (A, B, C) and `reading_pi_log_primes_rat` (B) against OpenAI's frozen
* `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`
  (`ComparatorChallenges/FourExponentials.lean`),
* `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_logarithm`
  (`ComparatorChallenges/ComplexFourExponentials.lean`),
* `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms` and
  `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs`
  (`ComparatorChallenges/ComplexLogarithms.lean`).

The three challenges import together (no duplicate declarations), so this is one file.
Every direction is proved, with no hypotheses beyond the frozen/reading statements.

Fidelity summary (all differences are of form only):
* "Algebraic numbers" is `algebraicClosure ℚ ℂ` everywhere (readers and OpenAI alike).
* "Logarithm of an algebraic number": OpenAI `Complex.exp z ∈ ℚ̄`; A, B `IsAlgebraic ℚ (exp z)`;
  C `∃ a, IsAlgebraic ℚ a ∧ a ≠ 0 ∧ exp z = a`. All say "any branch"; the sets are equal
  (`logSet_A`, `logSet_B`, `logSet_C`).
* Algebraic independence over `ℚ` and over `ℚ̄` are equivalent for any family in `ℂ`
  (`indep_rat_iff_qbar`, from Mathlib's `AlgebraicIndependent.algebraicClosure`), so the
  "which field" question does not change meaning; B's real-valued `ℚ` version is also equivalent
  (`realFam_B_iff`).
* `algebraicIndependent_logarithms` is universe polymorphic (`ι : Type u`), readings use
  `ι : Type`; the readings still imply every universe instance (`logs_converse_*`), by passing
  to the range of the (injective) family.
-/

namespace TargetO.ZetaFourExp

open OAI.NumberTheory.Transcendence

universe u

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## General lemmas -/

/-- Algebraic independence over `ℚ` and over the algebraic numbers coincide in `ℂ`. -/
theorem indep_rat_iff_qbar {ι : Type*} (x : ι → ℂ) :
    AlgebraicIndependent ℚ x ↔ AlgebraicIndependent ℚ̄ x :=
  ⟨fun h => h.algebraicClosure, fun h => h.restrictScalars (algebraMap ℚ ℚ̄).injective⟩

/-- Logarithms of algebraic numbers, reader A's notion. -/
theorem logSet_A : {z : ℂ | ReaderZetaA.IsLogOfAlgebraic z} = {z : ℂ | Complex.exp z ∈ ℚ̄} := by
  ext z; exact mem_algebraicClosure_iff.symm

/-- Logarithms of algebraic numbers, reader B's notion. -/
theorem logSet_B : ReaderZetaB.logsAlg = {z : ℂ | Complex.exp z ∈ ℚ̄} := by
  ext z; exact mem_algebraicClosure_iff.symm

/-- Reader C's notion (with the explicit `a ≠ 0`, automatic for `exp`). -/
theorem isLogOfAlg_C_iff (z : ℂ) : ReaderZetaC.IsLogOfAlg z ↔ Complex.exp z ∈ ℚ̄ :=
  ⟨fun ⟨_, ha, _, he⟩ => he ▸ mem_algebraicClosure_iff.2 ha,
    fun h => ⟨_, mem_algebraicClosure_iff.1 h, Complex.exp_ne_zero z, rfl⟩⟩

theorem logSet_C : {z : ℂ | ReaderZetaC.IsLogOfAlg z} = {z : ℂ | Complex.exp z ∈ ℚ̄} := by
  ext z; exact isLogOfAlg_C_iff z

/-! ## Four exponentials -/

theorem four_exp_closes_A :
    type_of% @Exponential.four_exponentials_conjecture → type_of% @ReaderZetaA.reading_four_exp :=
  fun h x y hx hy => h x y hx hy

theorem four_exp_closes_B :
    type_of% @Exponential.four_exponentials_conjecture → type_of% @ReaderZetaB.reading_four_exp :=
  fun h x y hx hy => h x y hx hy

theorem four_exp_closes_C :
    type_of% @Exponential.four_exponentials_conjecture → type_of% @ReaderZetaC.reading_four_exp :=
  fun h x y hx hy => h x y hx hy

theorem four_exp_converse_A :
    type_of% @ReaderZetaA.reading_four_exp → type_of% @Exponential.four_exponentials_conjecture :=
  fun h x y hx hy => h x y hx hy

theorem four_exp_converse_B :
    type_of% @ReaderZetaB.reading_four_exp → type_of% @Exponential.four_exponentials_conjecture :=
  fun h x y hx hy => h x y hx hy

theorem four_exp_converse_C :
    type_of% @ReaderZetaC.reading_four_exp → type_of% @Exponential.four_exponentials_conjecture :=
  fun h x y hx hy => h x y hx hy

/-! ## Strong four exponentials -/

theorem strong_four_exp_closes_A :
    type_of% @Exponential.four_exponentials_logarithm →
      type_of% @ReaderZetaA.reading_strong_four_exp := by
  intro h x y hx hy
  rw [logSet_A]
  exact h x y hx hy

theorem strong_four_exp_closes_B :
    type_of% @Exponential.four_exponentials_logarithm →
      type_of% @ReaderZetaB.reading_strong_four_exp := by
  intro h x y hx hy
  rw [logSet_B]
  exact h x y hx hy

theorem strong_four_exp_closes_C :
    type_of% @Exponential.four_exponentials_logarithm →
      type_of% @ReaderZetaC.reading_strong_four_exp := by
  intro h x y hx hy
  rw [logSet_C]
  exact h x y hx hy

theorem strong_four_exp_converse_A :
    type_of% @ReaderZetaA.reading_strong_four_exp →
      type_of% @Exponential.four_exponentials_logarithm := by
  intro h x y hx hy
  have := h x y hx hy
  rw [logSet_A] at this
  exact this

theorem strong_four_exp_converse_B :
    type_of% @ReaderZetaB.reading_strong_four_exp →
      type_of% @Exponential.four_exponentials_logarithm := by
  intro h x y hx hy
  have := h x y hx hy
  rw [logSet_B] at this
  exact this

theorem strong_four_exp_converse_C :
    type_of% @ReaderZetaC.reading_strong_four_exp →
      type_of% @Exponential.four_exponentials_logarithm := by
  intro h x y hx hy
  have := h x y hx hy
  rw [logSet_C] at this
  exact this

/-! ## Logarithms of algebraic numbers -/

theorem logs_closes_A :
    type_of% @MixedTate.algebraicIndependent_logarithms.{0} →
      type_of% @ReaderZetaA.reading_logs_indep :=
  fun h ι ℓ hlog hind => h ι ℓ (fun i => mem_algebraicClosure_iff.2 (hlog i)) hind

theorem logs_closes_B :
    type_of% @MixedTate.algebraicIndependent_logarithms.{0} →
      type_of% @ReaderZetaB.reading_logs_indep :=
  fun h ι ℓ hlog hind => h ι ℓ (fun i => mem_algebraicClosure_iff.2 (hlog i)) hind

theorem logs_closes_C :
    type_of% @MixedTate.algebraicIndependent_logarithms.{0} →
      type_of% @ReaderZetaC.reading_logs_indep :=
  fun h ι ℓ hlog hind => h ι ℓ (fun i => (isLogOfAlg_C_iff _).1 (hlog i)) hind

/-! Converses: a family indexed by `ι : Type u` is replaced by its range `Set.range ℓ : Type`
(`ℓ` is injective, being `ℚ`-linearly independent). -/

theorem logs_converse_A :
    type_of% @ReaderZetaA.reading_logs_indep →
      type_of% @MixedTate.algebraicIndependent_logarithms.{u} := by
  intro h ι ℓ hexp hind
  have hinj : Function.Injective ℓ := hind.injective
  rw [← algebraicIndependent_subtype_range hinj]
  refine @h (Set.range ℓ) Subtype.val ?_ ((linearIndepOn_id_range_iff hinj).2 hind)
  rintro ⟨_, j, rfl⟩
  exact mem_algebraicClosure_iff.1 (hexp j)

theorem logs_converse_B :
    type_of% @ReaderZetaB.reading_logs_indep →
      type_of% @MixedTate.algebraicIndependent_logarithms.{u} := by
  intro h ι ℓ hexp hind
  have hinj : Function.Injective ℓ := hind.injective
  rw [← algebraicIndependent_subtype_range hinj]
  refine @h (Set.range ℓ) Subtype.val ?_ ((linearIndepOn_id_range_iff hinj).2 hind)
  rintro ⟨_, j, rfl⟩
  exact mem_algebraicClosure_iff.1 (hexp j)

theorem logs_converse_C :
    type_of% @ReaderZetaC.reading_logs_indep →
      type_of% @MixedTate.algebraicIndependent_logarithms.{u} := by
  intro h ι ℓ hexp hind
  have hinj : Function.Injective ℓ := hind.injective
  rw [← algebraicIndependent_subtype_range hinj]
  refine @h (Set.range ℓ) Subtype.val ?_ ((linearIndepOn_id_range_iff hinj).2 hind)
  rintro ⟨_, j, rfl⟩
  exact (isLogOfAlg_C_iff _).2 (hexp j)

/-! ## π and the logarithms of the primes -/

/-- OpenAI's family. -/
noncomputable def oaiFam : Option Nat.Primes → ℂ :=
  fun i => Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))

/-- Reindexing `Option {p // p.Prime} → Option Nat.Primes` (the identity: `Nat.Primes` is
`{p : ℕ // p.Prime}`). -/
def toPrimes : Option {p : ℕ // p.Prime} → Option Nat.Primes := fun o => o

def ofPrimes : Option Nat.Primes → Option {p : ℕ // p.Prime} := fun o => o

theorem oai_iff (f : Option {p : ℕ // p.Prime} → ℂ) (hf : oaiFam ∘ toPrimes = f) :
    AlgebraicIndependent ℚ̄ oaiFam ↔ AlgebraicIndependent ℚ̄ f := by
  constructor
  · intro h
    rw [← hf]
    exact h.comp toPrimes (fun a b hab => hab)
  · intro h
    have h2 := h.comp ofPrimes (fun a b hab => hab)
    have : f ∘ ofPrimes = oaiFam := by
      rw [← hf]; rfl
    rwa [this] at h2

theorem oaiFam_A : oaiFam ∘ toPrimes = ReaderZetaA.piLogPrimes := by
  funext o; cases o <;> rfl

theorem oaiFam_B : oaiFam ∘ toPrimes = ReaderZetaB.piLogPrimes := by
  funext o; cases o <;> rfl

theorem oaiFam_C : oaiFam ∘ toPrimes = ReaderZetaC.piLogPrimesFamily := by
  funext o; cases o <;> rfl

theorem frozen_iff_oaiFam :
    type_of% @MixedTate.algebraicIndependent_pi_primeLogs ↔ AlgebraicIndependent ℚ̄ oaiFam :=
  Iff.rfl

theorem pi_log_primes_closes_A :
    type_of% @MixedTate.algebraicIndependent_pi_primeLogs →
      type_of% @ReaderZetaA.reading_pi_log_primes := by
  intro h
  have hQ : AlgebraicIndependent ℚ̄ ReaderZetaA.piLogPrimes := (oai_iff _ oaiFam_A).1 h
  exact ⟨(indep_rat_iff_qbar _).2 hQ, hQ⟩

theorem pi_log_primes_closes_B :
    type_of% @MixedTate.algebraicIndependent_pi_primeLogs →
      type_of% @ReaderZetaB.reading_pi_log_primes :=
  fun h => (oai_iff _ oaiFam_B).1 h

theorem pi_log_primes_closes_C :
    type_of% @MixedTate.algebraicIndependent_pi_primeLogs →
      type_of% @ReaderZetaC.reading_pi_log_primes :=
  fun h => (oai_iff _ oaiFam_C).1 h

theorem pi_log_primes_converse_A :
    type_of% @ReaderZetaA.reading_pi_log_primes →
      type_of% @MixedTate.algebraicIndependent_pi_primeLogs :=
  fun h => (oai_iff _ oaiFam_A).2 h.2

/-- Reader A's `ℚ` conjunct alone already gives the frozen statement. -/
theorem pi_log_primes_converse_A_rat_only :
    AlgebraicIndependent ℚ ReaderZetaA.piLogPrimes →
      type_of% @MixedTate.algebraicIndependent_pi_primeLogs :=
  fun h => (oai_iff _ oaiFam_A).2 ((indep_rat_iff_qbar _).1 h)

theorem pi_log_primes_converse_B :
    type_of% @ReaderZetaB.reading_pi_log_primes →
      type_of% @MixedTate.algebraicIndependent_pi_primeLogs :=
  fun h => (oai_iff _ oaiFam_B).2 h

theorem pi_log_primes_converse_C :
    type_of% @ReaderZetaC.reading_pi_log_primes →
      type_of% @MixedTate.algebraicIndependent_pi_primeLogs :=
  fun h => (oai_iff _ oaiFam_C).2 h

/-! ### Reader B's real-valued `ℚ` version -/

/-- The real embedding as a `ℚ`-algebra map. -/
noncomputable def ofRealQ : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom

theorem ofRealQ_injective : Function.Injective ofRealQ := Complex.ofReal_injective

/-- Reader B's real family. -/
noncomputable def realFamB : Option {p : ℕ // p.Prime} → ℝ :=
  fun o => match o with | none => Real.pi | some p => Real.log p.1

theorem ofRealQ_comp_B : ofRealQ ∘ realFamB = ReaderZetaB.piLogPrimes := by
  funext o; cases o <;> rfl

theorem realFam_B_iff :
    type_of% @ReaderZetaB.reading_pi_log_primes_rat ↔
      AlgebraicIndependent ℚ ReaderZetaB.piLogPrimes := by
  change AlgebraicIndependent ℚ realFamB ↔ _
  rw [← ofRealQ_comp_B]
  exact ⟨fun h => h.map' ofRealQ_injective, fun h => AlgebraicIndependent.of_comp ofRealQ h⟩

theorem pi_log_primes_rat_closes_B :
    type_of% @MixedTate.algebraicIndependent_pi_primeLogs →
      type_of% @ReaderZetaB.reading_pi_log_primes_rat :=
  fun h => realFam_B_iff.2 ((indep_rat_iff_qbar _).2 (pi_log_primes_closes_B h))

theorem pi_log_primes_rat_converse_B :
    type_of% @ReaderZetaB.reading_pi_log_primes_rat →
      type_of% @MixedTate.algebraicIndependent_pi_primeLogs :=
  fun h => pi_log_primes_converse_B ((indep_rat_iff_qbar _).1 (realFam_B_iff.1 h))

end TargetO.ZetaFourExp

#print axioms TargetO.ZetaFourExp.indep_rat_iff_qbar
#print axioms TargetO.ZetaFourExp.four_exp_closes_A
#print axioms TargetO.ZetaFourExp.four_exp_closes_B
#print axioms TargetO.ZetaFourExp.four_exp_closes_C
#print axioms TargetO.ZetaFourExp.four_exp_converse_A
#print axioms TargetO.ZetaFourExp.four_exp_converse_B
#print axioms TargetO.ZetaFourExp.four_exp_converse_C
#print axioms TargetO.ZetaFourExp.strong_four_exp_closes_A
#print axioms TargetO.ZetaFourExp.strong_four_exp_closes_B
#print axioms TargetO.ZetaFourExp.strong_four_exp_closes_C
#print axioms TargetO.ZetaFourExp.strong_four_exp_converse_A
#print axioms TargetO.ZetaFourExp.strong_four_exp_converse_B
#print axioms TargetO.ZetaFourExp.strong_four_exp_converse_C
#print axioms TargetO.ZetaFourExp.logs_closes_A
#print axioms TargetO.ZetaFourExp.logs_closes_B
#print axioms TargetO.ZetaFourExp.logs_closes_C
#print axioms TargetO.ZetaFourExp.logs_converse_A
#print axioms TargetO.ZetaFourExp.logs_converse_B
#print axioms TargetO.ZetaFourExp.logs_converse_C
#print axioms TargetO.ZetaFourExp.pi_log_primes_closes_A
#print axioms TargetO.ZetaFourExp.pi_log_primes_closes_B
#print axioms TargetO.ZetaFourExp.pi_log_primes_closes_C
#print axioms TargetO.ZetaFourExp.pi_log_primes_converse_A
#print axioms TargetO.ZetaFourExp.pi_log_primes_converse_A_rat_only
#print axioms TargetO.ZetaFourExp.pi_log_primes_converse_B
#print axioms TargetO.ZetaFourExp.pi_log_primes_converse_C
#print axioms TargetO.ZetaFourExp.pi_log_primes_rat_closes_B
#print axioms TargetO.ZetaFourExp.pi_log_primes_rat_converse_B
