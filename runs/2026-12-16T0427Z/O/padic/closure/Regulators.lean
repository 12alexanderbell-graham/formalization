import Mathlib
import Readings.PadicA
import Readings.PadicB
import Readings.PadicC
import ComparatorChallenges.PadicLogarithms
import Closure.PadicLogBridge

/-!
# Closures for the regulator claims (family 382): Leopoldt

`frozen ⇒ reading` for `reading_leopoldt` of readers A, B, C (`leopoldt_closes_A/B/C`).
Bridges: `F →ₐ[ℚ] ℂ_p` vs `F →+* ℂ_p` rows (`rank_ringHom`); the readers' fundamental systems
lift a `ℤ`-basis mod torsion (`exists_basis`, `fund_A`, `fund_B`); full `ℂ_p`-rank gives
`ℚ_p`-independence (`qp_indep`; the converse descent is NOT used); reader C's one-embedding-per-place
map via `norm_comb_eq` (embeddings with equal induced norms give combinations of logs of equal
norm); reader A's universe-polymorphic `F` via transport to an isomorphic field in `Type`
(`linIndep_univ`). Gross–Kuz'min closures are in `RegulatorsWIP.lean` (sorry).
-/

set_option linter.unusedSectionVars false

namespace TargetO.PadicReg

open NumberField Topology Filter

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

section Basis

variable {F : Type} [Field F] [NumberField F]

/-- A family of units that spans modulo torsion and has no nontrivial relation modulo torsion
lifts a `ℤ`-basis of `𝓞_F^× / torsion`. -/
theorem exists_basis {ι : Type} [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (hspan : ∀ x : (𝓞 F)ˣ, ∃ n : ι → ℤ, ∃ ζ ∈ Units.torsion F, x = ζ * ∏ i, ε i ^ n i)
    (hind : ∀ n : ι → ℤ, ∏ i, ε i ^ n i ∈ Units.torsion F → n = 0) :
    ∃ B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)),
      ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i := by
  let v : ι → Additive ((𝓞 F)ˣ ⧸ Units.torsion F) :=
    fun i => Additive.ofMul (QuotientGroup.mk (ε i))
  have hsum : ∀ n : ι → ℤ, ∑ i, n i • v i =
      Additive.ofMul (QuotientGroup.mk (∏ i, ε i ^ n i) : (𝓞 F)ˣ ⧸ Units.torsion F) := by
    intro n
    rw [QuotientGroup.mk_prod, ofMul_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuotientGroup.mk_zpow, ofMul_zpow]
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [hsum, ofMul_eq_zero, QuotientGroup.eq_one_iff] at hg
    have := hind g hg
    simp [this]
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro x -
    induction x using Additive.rec with | _ x => ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, ζ, hζ, rfl⟩ := hspan u
    have : (QuotientGroup.mk (ζ * ∏ i, ε i ^ n i) : (𝓞 F)ˣ ⧸ Units.torsion F) =
        QuotientGroup.mk (∏ i, ε i ^ n i) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff ζ).mpr hζ]
      exact one_mul (M := (𝓞 F)ˣ ⧸ Units.torsion F) _
    rw [this, ← hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun i => (Module.Basis.mk_apply hli hsp i).symm⟩

end Basis

section Rank

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]

theorem units_rank_eq {F : Type*} [Field F] [NumberField F] : Units.rank F =
    InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- The frozen rank, with rows indexed by ring homomorphisms. -/
theorem rank_ringHom
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt)
    {ι : Type} [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (hB : ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) :
    (Matrix.of fun (σ : F →+* ℂ_[p]) i => PadicComplex.log (σ ((ε i : 𝓞 F) : F))).rank =
      Units.rank F := by
  have h0 := h F p ι ε B hB
  rw [← h0, ← Matrix.rank_submatrix _ (RingHom.equivRatAlgHom F ℂ_[p])
    (Equiv.refl ι)]
  rfl

/-- Full column rank over `ℂ_p` gives linear independence of the columns over `ℂ_p`. -/
theorem linIndep_cols {m ι : Type*} [Fintype m] [Fintype ι] (A : Matrix m ι ℂ_[p])
    (hA : A.rank = Fintype.card ι) :
    LinearIndependent ℂ_[p] (fun j σ => A σ j) := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← hA, Matrix.rank_eq_finrank_span_cols]
  rfl

theorem qp_indep {m ι : Type*} [Fintype m] [Fintype ι] (col : ι → m → ℂ_[p])
    (hcol : LinearIndependent ℂ_[p] col) (c : ι → ℚ_[p])
    (hc : ∀ σ, ∑ j, algebraMap ℚ_[p] ℂ_[p] (c j) * col j σ = 0) : c = 0 := by
  rw [Fintype.linearIndependent_iff] at hcol
  funext j
  have := hcol (fun j => algebraMap ℚ_[p] ℂ_[p] (c j)) (by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hc σ) j
  simpa using this

/-- The frozen Leopoldt statement gives `ℂ_p`-independence of the columns, rows indexed by
ring homomorphisms. -/
theorem linIndep_of_frozen
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt)
    {ι : Type} [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (hB : ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) :
    LinearIndependent ℂ_[p]
      (fun i (σ : F →+* ℂ_[p]) => PadicComplex.log (σ ((ε i : 𝓞 F) : F))) := by
  apply linIndep_cols p (Matrix.of fun (σ : F →+* ℂ_[p]) i =>
    PadicComplex.log (σ ((ε i : 𝓞 F) : F)))
  rw [rank_ringHom p h ε B hB, ← Module.finrank_eq_card_basis B, Units.finrank_modTorsion]

theorem torsion_map {F F' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']
    (U : (𝓞 F)ˣ ≃* (𝓞 F')ˣ) (x : (𝓞 F)ˣ) : U x ∈ Units.torsion F' ↔ x ∈ Units.torsion F := by
  simp only [Units.torsion, CommGroup.mem_torsion]
  exact Function.Injective.isOfFinOrder_iff (f := U.toMonoidHom) U.injective

/-- `ℂ_p`-independence of the columns for a number field in any universe, by transport to an
isomorphic number field in `Type`. -/
theorem linIndep_univ
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt)
    {F : Type*} [Field F] [NumberField F] {ι : Type} [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (hspan : ∀ x : (𝓞 F)ˣ, ∃ n : ι → ℤ, ∃ ζ ∈ Units.torsion F, x = ζ * ∏ i, ε i ^ n i)
    (hind : ∀ n : ι → ℤ, ∏ i, ε i ^ n i ∈ Units.torsion F → n = 0) :
    LinearIndependent ℂ_[p]
      (fun i (σ : F →+* ℂ_[p]) => PadicComplex.log (σ ((ε i : 𝓞 F) : F))) := by
  obtain ⟨F', _, _, ⟨e⟩⟩ : ∃ (F' : Type) (_ : Field F') (_ : NumberField F'),
      Nonempty (F ≃+* F') := by
    let f : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    exact ⟨f.fieldRange, inferInstance,
      NumberField.of_ringEquiv F _ (AlgHom.equivFieldRange f).toRingEquiv,
      ⟨(AlgHom.equivFieldRange f).toRingEquiv⟩⟩
  let U : (𝓞 F)ˣ ≃* (𝓞 F')ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv e).toMulEquiv
  let ε' : ι → (𝓞 F')ˣ := fun i => U (ε i)
  have hprod : ∀ n : ι → ℤ, ∏ i, ε' i ^ n i = U (∏ i, ε i ^ n i) := by
    intro n; simp [ε', map_prod, map_zpow]
  have hspan' : ∀ x : (𝓞 F')ˣ, ∃ n : ι → ℤ, ∃ ζ ∈ Units.torsion F', x = ζ * ∏ i, ε' i ^ n i := by
    intro x
    obtain ⟨n, ζ, hζ, hx⟩ := hspan (U.symm x)
    refine ⟨n, U ζ, (torsion_map U ζ).mpr hζ, ?_⟩
    rw [hprod, ← map_mul, ← hx, MulEquiv.apply_symm_apply]
  have hind' : ∀ n : ι → ℤ, ∏ i, ε' i ^ n i ∈ Units.torsion F' → n = 0 := by
    intro n hn
    rw [hprod, torsion_map] at hn
    exact hind n hn
  obtain ⟨B, hB⟩ := exists_basis ε' hspan' hind'
  have hli' := linIndep_of_frozen p h ε' B hB
  let φ : (F →+* ℂ_[p]) → (F' →+* ℂ_[p]) := fun σ => σ.comp e.symm.toRingHom
  have hφ : Function.Surjective φ := fun σ' => ⟨σ'.comp e.toRingHom, by
    ext x; simp [φ]⟩
  have := hli'.map' (LinearMap.funLeft ℂ_[p] ℂ_[p] φ)
    (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _ hφ))
  convert this using 1
  funext i σ
  simp [φ, ε', U, LinearMap.funLeft]

end Rank

/-! ## Embeddings inducing the same absolute value give columns of equal norm -/

section Transfer

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [NumberField F]

/-- The `F`-valued partial sums computing `log_p σ(a)` from a datum `(n, z)`. -/
noncomputable def approx (a : F) (n : ℕ) (z : ℤ) (N : ℕ) : F :=
  (n : F)⁻¹ * ∑ k ∈ Finset.range N,
    (-1) ^ k * (a ^ n * (p : F) ^ z - 1) ^ (k + 1) / ((k : F) + 1)

theorem tendsto_approx (σ : F →+* ℂ_[p]) {a : F} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) {z : ℤ}
    (h : ‖σ (a ^ n * (p : F) ^ z - 1)‖ < 1) :
    Tendsto (fun N => σ (approx p a n z N)) atTop (𝓝 (PadicComplex.log (σ a))) := by
  have hs := ((TargetO.PadicLog.isLog p).series h).tendsto_sum_nat
  have hσa : σ a ≠ 0 := (map_ne_zero σ).mpr ha
  have h1 : 1 + σ (a ^ n * (p : F) ^ z - 1) = σ a ^ n * (p : ℂ_[p]) ^ z := by
    simp [map_zpow₀]
  rw [h1, TargetO.PadicLog.log_balanced p hσa] at hs
  have hn' : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have := hs.const_mul ((n : ℂ_[p])⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul] at this
  refine this.congr fun N => ?_
  simp [approx, map_sum, map_div₀, map_zpow₀]

/-- Pairs of limits along a common `F`-valued sequence under two embeddings. -/
def Rep (σ τ : F →+* ℂ_[p]) (y z : ℂ_[p]) : Prop :=
  ∃ T : ℕ → F, Tendsto (fun N => σ (T N)) atTop (𝓝 y) ∧ Tendsto (fun N => τ (T N)) atTop (𝓝 z)

variable {p}

theorem Rep.add {σ τ : F →+* ℂ_[p]} {y z y' z' : ℂ_[p]} (h : Rep p σ τ y z) (h' : Rep p σ τ y' z') :
    Rep p σ τ (y + y') (z + z') := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨T', h1', h2'⟩ := h'
  exact ⟨T + T', by simpa using h1.add h1', by simpa using h2.add h2'⟩

theorem Rep.mul {σ τ : F →+* ℂ_[p]} {y z y' z' : ℂ_[p]} (h : Rep p σ τ y z) (h' : Rep p σ τ y' z') :
    Rep p σ τ (y * y') (z * z') := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨T', h1', h2'⟩ := h'
  exact ⟨T * T', by simpa using h1.mul h1', by simpa using h2.mul h2'⟩

theorem Rep.sum {σ τ : F →+* ℂ_[p]} {ι : Type*} (s : Finset ι) (y z : ι → ℂ_[p])
    (h : ∀ i, Rep p σ τ (y i) (z i)) : Rep p σ τ (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem Rep.norm_eq {σ τ : F →+* ℂ_[p]} (hστ : ∀ x, ‖σ x‖ = ‖τ x‖) {y z : ℂ_[p]}
    (h : Rep p σ τ y z) : ‖y‖ = ‖z‖ := by
  obtain ⟨T, h1, h2⟩ := h
  exact tendsto_nhds_unique h1.norm (by simpa [hστ] using h2.norm)

theorem rep_algebraMap (σ τ : F →+* ℂ_[p]) (c : ℚ_[p]) :
    Rep p σ τ (algebraMap ℚ_[p] ℂ_[p] c) (algebraMap ℚ_[p] ℂ_[p] c) := by
  have hr : ∀ N : ℕ, ∃ r : ℚ, ‖c - r‖ < 1 / ((N : ℝ) + 1) :=
    fun N => Padic.rat_dense p c (by positivity)
  choose r hr using hr
  have hq : Tendsto (fun N => ((r N : ℚ) : ℚ_[p])) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact (hr N).le
  have hc := ((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto c).comp hq
  have he : ∀ (ρ : F →+* ℂ_[p]) N, ρ ((r N : ℚ) : F) =
      algebraMap ℚ_[p] ℂ_[p] ((r N : ℚ) : ℚ_[p]) := by
    intro ρ N
    rw [map_ratCast, map_ratCast]
  refine ⟨fun N => ((r N : ℚ) : F), ?_, ?_⟩
  · simp only [he]; exact hc
  · simp only [he]; exact hc

theorem rep_log {σ τ : F →+* ℂ_[p]} (hστ : ∀ x, ‖σ x‖ = ‖τ x‖) {a : F} (ha : a ≠ 0) :
    Rep p σ τ (PadicComplex.log (σ a)) (PadicComplex.log (τ a)) := by
  obtain ⟨n, hn, z, hz⟩ := TargetO.PadicLog.exists_datum p ((map_ne_zero σ).mpr ha)
  have h1 : ‖σ (a ^ n * (p : F) ^ z - 1)‖ < 1 := by simpa [map_zpow₀] using hz
  have h2 : ‖τ (a ^ n * (p : F) ^ z - 1)‖ < 1 := by rwa [← hστ]
  exact ⟨approx p a n z, tendsto_approx p σ ha hn h1, tendsto_approx p τ ha hn h2⟩

/-- Embeddings inducing the same absolute value give linear combinations of logarithms of equal
norm. -/
theorem norm_comb_eq {σ τ : F →+* ℂ_[p]} (hστ : ∀ x, ‖σ x‖ = ‖τ x‖) {ι : Type*} [Fintype ι]
    (a : ι → F) (ha : ∀ i, a i ≠ 0) (c : ι → ℚ_[p]) :
    ‖∑ i, algebraMap ℚ_[p] ℂ_[p] (c i) * PadicComplex.log (σ (a i))‖ =
      ‖∑ i, algebraMap ℚ_[p] ℂ_[p] (c i) * PadicComplex.log (τ (a i))‖ :=
  (Rep.sum _ _ _ fun i => (rep_algebraMap σ τ (c i)).mul (rep_log hστ (ha i))).norm_eq hστ

end Transfer

/-! ## The closures -/

section Closures

theorem unit_ne_zero {F : Type*} [Field F] [NumberField F] (u : (𝓞 F)ˣ) :
    ((u : 𝓞 F) : F) ≠ 0 := by
  simp

/-- Reader C (one representative embedding per place). -/
theorem leopoldt_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt) :
    type_of% @ReaderPadicC.reading_leopoldt := by
  intro p _ F _ _ log hlog ε hε
  have hli := linIndep_of_frozen p h ε (Units.basisModTorsion F) hε
  intro c1 c2 hc
  have hlogeq : ∀ (σ : F →+* ℂ_[p]) j, log (σ ((ε j : 𝓞 F) : F)) =
      PadicComplex.log (σ ((ε j : 𝓞 F) : F)) := fun σ j =>
    TargetO.PadicLog.logC_eq p hlog ((map_ne_zero σ).mpr (unit_ne_zero (ε j)))
  have key : ∀ σ : F →+* ℂ_[p], ∑ j, algebraMap ℚ_[p] ℂ_[p] ((c1 - c2) j) *
      PadicComplex.log (σ ((ε j : 𝓞 F) : F)) = 0 := by
    intro σ
    have hv := congrFun hc (Quotient.mk _ σ)
    simp only [hlogeq] at hv
    have hrel : ∀ x, ‖ReaderPadicC.repr F p (Quotient.mk _ σ) x‖ = ‖σ x‖ :=
      Quotient.mk_out (s := ReaderPadicC.placeSetoid F p) σ
    have h0 : ∑ j, algebraMap ℚ_[p] ℂ_[p] ((c1 - c2) j) *
        PadicComplex.log (ReaderPadicC.repr F p (Quotient.mk _ σ) ((ε j : 𝓞 F) : F)) = 0 := by
      simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hv
    rw [← norm_eq_zero, ← norm_comb_eq hrel _ (fun j => unit_ne_zero (ε j)), norm_eq_zero]
    exact h0
  exact sub_eq_zero.mp (qp_indep p _ hli (c1 - c2) key)

theorem fund_B {F : Type} [Field F] [NumberField F] {r : ℕ} (ε : Fin r → (𝓞 F)ˣ)
    (hε : ReaderPadicB.IsFundamentalSystem F ε) :
    ∃ B : Module.Basis (Fin r) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)),
      ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i := by
  refine exists_basis ε (fun x => (hε x).exists) (fun n hn => ?_)
  obtain ⟨m, -, huniq⟩ := hε 1
  have e1 := huniq n ⟨(∏ i, ε i ^ n i)⁻¹, inv_mem hn, by simp⟩
  have e2 := huniq 0 ⟨1, one_mem _, by simp⟩
  rw [e1, e2]

/-- Reader B. -/
theorem leopoldt_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt) :
    type_of% @ReaderPadicB.reading_leopoldt := by
  intro p _ F _ _ ε hε
  obtain ⟨B, hB⟩ := fund_B ε hε
  have hli := linIndep_of_frozen p h ε B hB
  rw [TargetO.PadicLog.logB_eq_log]
  refine ⟨fun c hc => qp_indep p _ hli c hc, ?_⟩
  rw [rank_ringHom p h ε B hB, units_rank_eq]

theorem fund_A {F : Type*} [Field F] [NumberField F] (ε : Fin (Units.rank F) → (𝓞 F)ˣ)
    (hε : ReaderPadicA.IsFundamentalSystem F ε) :
    (∀ x : (𝓞 F)ˣ, ∃ n : Fin (Units.rank F) → ℤ, ∃ ζ ∈ Units.torsion F,
      x = ζ * ∏ i, ε i ^ n i) ∧
    (∀ n : Fin (Units.rank F) → ℤ, ∏ i, ε i ^ n i ∈ Units.torsion F → n = 0) := by
  refine ⟨fun x => ?_, fun n hn => ?_⟩
  · obtain ⟨⟨ζ, n⟩, hx, -⟩ := hε x
    exact ⟨n, ζ, ζ.2, hx⟩
  · obtain ⟨_, -, huniq⟩ := hε 1
    have e1 := huniq (⟨(∏ i, ε i ^ n i)⁻¹, inv_mem hn⟩, n) (by simp)
    have e2 := huniq (1, 0) (by simp)
    exact congrArg Prod.snd (e1.trans e2.symm)

/-- The three conjuncts of reader A from `ℂ_p`-independence of the columns. -/
theorem A_of_linIndep (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [NumberField F]
    (ε : Fin (Units.rank F) → (𝓞 F)ˣ)
    (hli : LinearIndependent ℂ_[p]
      (fun i (σ : F →+* ℂ_[p]) => PadicComplex.log (σ ((ε i : 𝓞 F) : F)))) :
    LinearIndependent ℚ_[p]
        (fun j (σ : F →+* ℂ_[p]) => ReaderPadicA.logp p (σ ((ε j : 𝓞 F) : F))) ∧
      Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range
        (fun j (σ : F →+* ℂ_[p]) => ReaderPadicA.logp p (σ ((ε j : 𝓞 F) : F))))) =
        InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 ∧
      (Matrix.of fun (σ : F →+* ℂ_[p]) (j : Fin (Units.rank F)) =>
        ReaderPadicA.logp p (σ ((ε j : 𝓞 F) : F))).rank =
        InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 := by
  rw [TargetO.PadicLog.logA_eq_log]
  have li1 : LinearIndependent ℚ_[p]
      (fun j (σ : F →+* ℂ_[p]) => PadicComplex.log (σ ((ε j : 𝓞 F) : F))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := qp_indep p _ hli g (fun σ => by
      have := congrFun hg σ
      simpa [Finset.sum_apply, Algebra.smul_def] using this)
    exact congrFun this
  refine ⟨li1, ?_, ?_⟩
  · rw [finrank_span_eq_card li1, Fintype.card_fin, units_rank_eq]
  · rw [Matrix.rank_eq_finrank_span_cols]
    rw [show (Matrix.of fun (σ : F →+* ℂ_[p]) (j : Fin (Units.rank F)) =>
        PadicComplex.log (σ ((ε j : 𝓞 F) : F))).col =
        (fun j (σ : F →+* ℂ_[p]) => PadicComplex.log (σ ((ε j : 𝓞 F) : F))) from rfl]
    rw [finrank_span_eq_card hli, Fintype.card_fin, units_rank_eq]

/-- Reader A (universe polymorphic in `F`, as the reading is). -/
theorem leopoldt_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt) :
    type_of% @ReaderPadicA.reading_leopoldt := by
  intro p _ F _ _ ε hε
  obtain ⟨hspan, hind⟩ := fund_A ε hε
  exact A_of_linIndep p ε (linIndep_univ p h ε hspan hind)

end Closures

end TargetO.PadicReg
