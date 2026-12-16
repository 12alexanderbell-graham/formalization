import Readings.Cov7A
import Readings.Cov7B
import Readings.Cov7C
import OAI.NumberTheory.GaussianMoat.LatticeComponents

/-!
# Round 7 closures, row O46: Theorem `thm:sieve` (finite sieve obstruction) against OpenAI's library statement

Frozen: `OAI.GaussianMoat.FiniteSieveEndpoint` (`lean/OAI/NumberTheory/GaussianMoat/LatticeComponents.lean:41`,
rev d8a83e95f), proved as `OAI.GaussianMoat.finiteSieveEndpoint_proved` (`Main.lean:99`). No comparator challenge
states it (the challenge `GaussianMoat` states only Theorem 1.1), so the replay line takes the library module as its
challenge, as O-variance did for O85.

The frozen statement fixes one factor per prime inside a `SplitSieve` (irreducible, norm `p`); every reader
quantifies over all factor choices. The bridge: two irreducible Gaussian integers of the same prime norm `p` are
associated to each other or to each other's conjugate (`assoc_or_assoc_star`), so the set avoiding the pair
`{π, π̄}` does not depend on the choice (`avoid_iff`), which is the sentence of the excerpt "Changing the chosen
associates does not change this set", now a Lean fact. Distances: `dist (z : ℂ) (w : ℂ) = √N(z − w)` (`dist_eq_sqrt`).
Both directions for A, B, C.
-/

namespace TargetO.Cov7Sieve

open OAI.GaussianMoat

/-! ## Gaussian-integer facts -/

theorem norm_eq_re_im (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem dist_eq_sqrt (z w : GaussianInt) :
    dist (z : ℂ) (w : ℂ) = Real.sqrt ((Zsqrtd.norm (z - w) : ℤ) : ℝ) := by
  rw [Complex.dist_eq, Complex.norm_def, ← GaussianInt.toComplex_sub, ← GaussianInt.intCast_real_norm]

theorem norm_sub_comm (z w : GaussianInt) : Zsqrtd.norm (z - w) = Zsqrtd.norm (w - z) := by
  rw [← neg_sub, Zsqrtd.norm_neg]

theorem irreducible_of_norm_prime {x : GaussianInt} {p : ℕ} (hp : p.Prime) (hx : Zsqrtd.norm x = p) :
    Irreducible x := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := (Zsqrtd.norm_eq_one_iff (x := x)).mpr hu
    rw [hx] at this
    simp at this
    exact hp.one_lt.ne' this
  · intro a b hab
    have h1 : (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hx]; simp
    rcases Nat.prime_mul_iff.mp (h1 ▸ hp) with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)

theorem star_star' (x : GaussianInt) : star (star x) = x := star_star x

theorem associated_star {x y : GaussianInt} (h : Associated x y) : Associated (star x) (star y) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨star (u : GaussianInt), star (↑u⁻¹ : GaussianInt), ?_, ?_⟩, ?_⟩
  · rw [← star_mul', Units.mul_inv, star_one]
  · rw [← star_mul', Units.inv_mul, star_one]
  · simp [star_mul']

/-- Two irreducible Gaussian integers of the same prime norm `p` are associated, or one is associated to the
conjugate of the other. -/
theorem assoc_or_assoc_star {f π : GaussianInt} {p : ℕ} (hp : p.Prime) (hf : Zsqrtd.norm f = p)
    (hπ : Zsqrtd.norm π = p) : Associated f π ∨ Associated f (star π) := by
  have hfi := irreducible_of_norm_prime hp hf
  have hπi := irreducible_of_norm_prime hp hπ
  have hsπ : Zsqrtd.norm (star π) = p := by rw [Zsqrtd.norm_conj, hπ]
  have hsπi := irreducible_of_norm_prime hp hsπ
  have hdvd : f ∣ π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, hπ, ← hf, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  rcases hfi.prime.dvd_or_dvd hdvd with h | h
  · exact Or.inl (hfi.associated_of_dvd hπi h)
  · exact Or.inr (hfi.associated_of_dvd hsπi h)

/-- The pair `{f, f̄}` and the pair `{π, π̄}` cut out the same set when both have the same prime norm. -/
theorem avoid_iff {f π : GaussianInt} {p : ℕ} (hp : p.Prime) (hf : Zsqrtd.norm f = p)
    (hπ : Zsqrtd.norm π = p) (z : GaussianInt) :
    (¬ f ∣ z ∧ ¬ star f ∣ z) ↔ (¬ π ∣ z ∧ ¬ star π ∣ z) := by
  rcases assoc_or_assoc_star hp hf hπ with h | h
  · have h' := associated_star h
    rw [h.dvd_iff_dvd_left, h'.dvd_iff_dvd_left]
  · have h' := associated_star h
    rw [star_star] at h'
    rw [h.dvd_iff_dvd_left, h'.dvd_iff_dvd_left]
    exact and_comm

/-- A factor of norm `p` exists for every prime `p ≡ 1 (mod 4)` (reader A's proved helper, restated here
so the closure does not depend on a reader's lemma). -/
theorem exists_factor (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) :
    ∃ π : GaussianInt, Irreducible π ∧ Zsqrtd.norm π = p := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hN : Zsqrtd.norm (⟨a, b⟩ : GaussianInt) = p := by
    rw [norm_eq_re_im]
    show (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p
    exact_mod_cast hab
  exact ⟨⟨a, b⟩, irreducible_of_norm_prime hp hN, hN⟩

/-- A `SplitSieve` on a finite set of primes `≡ 1 (mod 4)`, with chosen factors. -/
noncomputable def mkSieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) : SplitSieve := by
  classical
  exact
  { primes := P
    factor := fun p => if h : p.Prime ∧ p % 4 = 1 then (exists_factor p h.1 h.2).choose else 0
    prime_mem := fun p hp => (hP p hp).1
    mod_four := fun p hp => (hP p hp).2
    factor_irreducible := fun p hp => by
      simp only [hP p hp, and_self, ↓reduceDIte]
      exact (exists_factor p (hP p hp).1 (hP p hp).2).choose_spec.1
    factor_norm := fun p hp => by
      simp only [hP p hp, and_self, ↓reduceDIte]
      exact (exists_factor p (hP p hp).1 (hP p hp).2).choose_spec.2 }

/-- Core: under any admissible factor choice `π` on `s.primes`, the readers' sieve set is `s.avoiding`. -/
theorem mem_avoiding_iff (s : SplitSieve) (π : ℕ → GaussianInt)
    (hπ : ∀ p ∈ s.primes, Zsqrtd.norm (π p) = p) (z : GaussianInt) :
    z ∈ s.avoiding ↔ ∀ p ∈ s.primes, ¬ π p ∣ z ∧ ¬ star (π p) ∣ z := by
  refine forall₂_congr fun p hp => ?_
  exact avoid_iff (s.prime_mem p hp) (s.factor_norm p hp) (hπ p hp) z

/-! ## Reader A -/

theorem sieve_closes_A (h : FiniteSieveEndpoint) : type_of% @ReaderCov7A.reading_sieve := by
  intro D hD
  obtain ⟨s, hs⟩ := h D hD
  refine ⟨s.primes, fun p hp => ⟨s.prime_mem p hp, s.mod_four p hp⟩, fun π hπ => ?_⟩
  rintro ⟨f, hinj, hmem, hdist⟩
  have hnorm : ∀ p ∈ s.primes, Zsqrtd.norm (π p) = p := fun p hp => by
    rw [← ReaderCov7A.gaussNorm_eq_norm]; exact (hπ p hp).2.2
  refine hs f (fun t => (mem_avoiding_iff s π hnorm (f t)).mpr (hmem t)) hinj (fun t => ?_)
  have := hdist t
  rw [dist_eq_sqrt, norm_sub_comm]
  simpa [ReaderCov7A.gdist, ReaderCov7A.gaussNorm_eq_norm] using this

theorem sieve_A_closes (h : type_of% @ReaderCov7A.reading_sieve) : FiniteSieveEndpoint := by
  intro D hD
  obtain ⟨P, hP, hR⟩ := h D hD
  let s := mkSieve P hP
  refine ⟨s, fun z hz hinj hd => hR s.factor (fun p hp => ⟨s.factor_irreducible p hp, ?_, ?_⟩)
    ⟨z, hinj, fun t => ?_, fun t => ?_⟩⟩
  · have hn := s.factor_norm p hp
    refine ⟨star (s.factor p), ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, hn]; simp
  · rw [ReaderCov7A.gaussNorm_eq_norm]; exact s.factor_norm p hp
  · exact hz t
  · have := hd t
    rw [dist_eq_sqrt, norm_sub_comm] at this
    simpa [ReaderCov7A.gdist, ReaderCov7A.gaussNorm_eq_norm] using this

/-! ## Reader B -/

theorem sieve_closes_B (h : FiniteSieveEndpoint) : type_of% @ReaderCov7B.reading_sieve := by
  intro D hD
  obtain ⟨s, hs⟩ := h D hD
  refine ⟨s.primes, fun p hp => ⟨s.prime_mem p hp, s.mod_four p hp⟩, fun π hπ => ?_⟩
  rintro ⟨f, hinj, hmem, hdist⟩
  refine hs f (fun t => (mem_avoiding_iff s π (fun p hp => (hπ p hp).2) (f t)).mpr (hmem t)) hinj
    (fun t => ?_)
  rw [dist_eq_sqrt]; exact hdist t

theorem sieve_B_closes (h : type_of% @ReaderCov7B.reading_sieve) : FiniteSieveEndpoint := by
  intro D hD
  obtain ⟨P, hP, hR⟩ := h D hD
  let s := mkSieve P hP
  exact ⟨s, fun z hz hinj hd => hR s.factor
    (fun p hp => ⟨s.factor_irreducible p hp, s.factor_norm p hp⟩)
    ⟨z, hinj, hz, fun t => by unfold ReaderCov7B.gdist; rw [← dist_eq_sqrt]; exact hd t⟩⟩

/-! ## Reader C -/

theorem gnormC (z : GaussianInt) : ReaderCov7C.gnorm z = Zsqrtd.norm z := by
  rw [Zsqrtd.norm_def]; simp [ReaderCov7C.gnorm]

theorem sieve_closes_C (h : FiniteSieveEndpoint) : type_of% @ReaderCov7C.reading_sieve := by
  classical
  let S : ℝ → SplitSieve := fun D => if hD : 1 ≤ D then (h D hD).choose else mkSieve ∅ (by simp)
  refine ⟨fun D => (S D).primes, fun D hD => ⟨fun p hp => ⟨(S D).prime_mem p hp, (S D).mod_four p hp⟩, ?_⟩⟩
  intro π hπ
  rintro ⟨f, hinj, hf⟩
  have hs := (h D hD).choose_spec
  have hSD : S D = (h D hD).choose := by simp [S, hD]
  dsimp only at hπ hf
  rw [hSD] at hπ hf
  have hnorm : ∀ p ∈ (h D hD).choose.primes, Zsqrtd.norm (π p) = p := fun p hp => by
    rw [← gnormC]; exact (hπ p hp).2
  refine hs f (fun t => (mem_avoiding_iff _ π hnorm (f t)).mpr (hf t).1) hinj (fun t => ?_)
  have := (hf t).2
  rw [dist_eq_sqrt, norm_sub_comm]
  simpa [ReaderCov7C.gdist, gnormC] using this

theorem sieve_C_closes (h : type_of% @ReaderCov7C.reading_sieve) : FiniteSieveEndpoint := by
  obtain ⟨PD, hPD⟩ := h
  intro D hD
  obtain ⟨hP, hR⟩ := hPD D hD
  let s := mkSieve (PD D) (fun p hp => hP p hp)
  refine ⟨s, fun z hz hinj hd => hR s.factor
    (fun p hp => ⟨s.factor_irreducible p hp, by rw [gnormC]; exact s.factor_norm p hp⟩)
    ⟨z, hinj, fun t => ⟨hz t, ?_⟩⟩⟩
  have := hd t
  rw [dist_eq_sqrt, norm_sub_comm] at this
  simpa [ReaderCov7C.gdist, gnormC] using this

end TargetO.Cov7Sieve

#print axioms TargetO.Cov7Sieve.sieve_closes_A
#print axioms TargetO.Cov7Sieve.sieve_A_closes
#print axioms TargetO.Cov7Sieve.sieve_closes_B
#print axioms TargetO.Cov7Sieve.sieve_B_closes
#print axioms TargetO.Cov7Sieve.sieve_closes_C
#print axioms TargetO.Cov7Sieve.sieve_C_closes
