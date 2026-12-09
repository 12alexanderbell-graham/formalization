# O160 frozen ⇒ reader A, wave 3 (run 2026-12-09T1828Z)

Waves 1-2 closed frozen ⇒ reader C (`closure/BClosureC.lean`). This wave does the same for reader A (`runs/2026-12-09T1628Z/O/boltzmann/A/reading.lean`, namespace `ReaderBzA`), reusing every wave-1/2 module. Common rules of `BRIEF_WAVE1.md` apply unchanged (exact targets, no `sorry`/`axiom`/`native_decide`, standard axioms, `mkm.sh`, no git, no other files, `∂(…)` with parentheses). Read `BRIEF_WAVE2.md` "The reader objects" and "A general tool" too, and the wave-2 modules you reuse (their statements are the API).

## Reader A's objects
Reader A's positions are `ReaderBzA.E = EuclideanSpace ℝ (Fin 3)` (the periodic lift), with `μT = volume.restrict cube`, `μΩ = μT.prod volume`, `μST I = (volume.restrict I).prod μΩ`. With `Ft`, `hFm`, `hF0`, `hFe`, `g₀`, `hgm`, `hg0`, `hgR`, `hgf` as in wave 2:
- `FA := fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)` (the frozen `torusProjection`; periodic in x by construction, so `IsPeriodic` clauses hold everywhere);
- `F0A := fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v)`.
Write them as these lambdas (or local `abbrev`s equal by `rfl`).

## W8 `ATorus` (Short `ATorus`): transport for reader A's measures
```lean
def liftA (p : ReaderBzA.E × ReaderBzA.E) : Phase := (torusProjection p.1, p.2)
def lowerA (z : Phase) : ReaderBzA.E × ReaderBzA.E := (torusRepresentative z.1, z.2)
theorem measurePreserving_liftA : MeasurePreserving liftA ReaderBzA.μΩ (volume : Measure Phase)
theorem measurePreserving_lowerA : MeasurePreserving lowerA (volume : Measure Phase) ReaderBzA.μΩ
theorem liftA_lowerA (z : Phase) : liftA (lowerA z) = z
theorem lowerA_liftA_ae : ∀ᵐ p ∂(ReaderBzA.μΩ), lowerA (liftA p) = p
theorem measurePreserving_liftAST (I : Set ℝ) :
    MeasurePreserving (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => (q.1, liftA q.2))
      (ReaderBzA.μST I) ((volume.restrict I).prod (volume : Measure Phase))
theorem integral_liftA {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : Phase → E') :
    ∫ p, f (liftA p) ∂(ReaderBzA.μΩ) = ∫ z, f z
theorem lintegral_liftA (f : Phase → ℝ≥0∞) : ∫⁻ p, f (liftA p) ∂(ReaderBzA.μΩ) = ∫⁻ z, f z
theorem integrable_liftA_iff {E' : Type*} [NormedAddCommGroup E'] (f : Phase → E') :
    Integrable (fun p => f (liftA p)) ReaderBzA.μΩ ↔ Integrable f
theorem ae_eq_liftA_iff (f g : Phase → ℝ) :
    ((fun p => f (liftA p)) =ᵐ[ReaderBzA.μΩ] fun p => g (liftA p)) ↔ f =ᵐ[volume] g
theorem isPeriodic_lift {α : Type*} (h : Position → α) : ReaderBzA.IsPeriodic (fun x => h (torusProjection x))
-- the torus measure alone (for local mass, whose integrals are over μT)
theorem measurePreserving_projA :
    MeasurePreserving torusProjection ReaderBzA.μT (volume : Measure Position)
theorem integral_projA {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : Position → E') :
    ∫ x, f (torusProjection x) ∂(ReaderBzA.μT) = ∫ y, f y
```
Hints: `ClosureBz.Torus` (BTorus) has all of this for `Xs = Fin 3 → ℝ`; `torusProjection_eq`, `torusRepresentative_eq` there, and `PiLp.volume_preserving_ofLp`/`toLp` move between `E` and `Xs` (reader A's `cube` is `{x | ∀ i, x i ∈ Ico 0 1}`).

## W9 `AClauseA` (Short `AClauseA`): measurability, ClauseI, datum, distinctness, strong continuity
Targets (with `FA`, `F0A`): the first three conjuncts of `ReaderBzA.Admissible F0A FA` (joint measurability, nonnegativity for t ≥ 0, periodicity); `ReaderBzA.ClauseI F0A FA`; `ReaderBzA.AdmissibleDatum F0A` and `∃ R, ∀ x v, R < ‖v‖ → F0A x v = 0`; distinctness `∃ t, 0 ≤ t ∧ ¬ ((fun p => FA t p.1 p.2) =ᵐ[ReaderBzA.μΩ] fun p => GA t p.1 p.2)` from the frozen `∃ t ∈ Icc 0 T, ¬ F t =ᵐ G t` (second solution `G`, `Gt`, `GA`); `ReaderBzA.StronglyContL1On FA T` from `StrongEarly T F`. Hypotheses as needed from `hA`, `hFm`, `hF0`, `hFe`, `hgm`, `hg0`, `hgR`, `hgf`. Hints: copy the proofs of `ClosureBz.ClauseA` (BClauseA.lean) with BTorus replaced by W8's ATorus lemmas, or, if W8 is not compiled yet when you need it, transport through `Xs` yourself; ClauseI's moment bound is `∀ T, ∃ C < ⊤, ∀ t ∈ Icc 0 T, massEnergyEntropy (FA t) ≤ C` (in ℝ≥0∞, with `ofReal (g * (1 + …))`): `ofReal_moment`, `ENNReal.ofReal_mul`.

## W10 `AClauseIII` (Short `AClauseIII`): `ReaderBzA.ClauseIII F0A FA`
Local mass (S12): for an admissible `ψ(t,x)` build the frozen `MassTest` `ψ'.toFun t x̄ := χ t * ψ (t, torusRepresentative x̄)` (χ as `ClosureBz.Test.chi`; periodicity makes the lift `(t, y) ↦ χ t * ψ (t, y)`), apply the frozen `local_mass`, and rewrite with Fubini: `∫∫∫ F (∂_tψ + v·∇ψ) = ∫∫ (ρ ∂_tψ + j·∇ψ)` (`integral_prod`, `ContinuousLinearMap.integral_comp_comm`), plus the integrability of reader A's bulk and init (from the frozen `local_mass_integrable`, Fubini, and `integrable_of_datum`). Momentum (with its `Integrable`), energy and entropy: as `ClosureBz.ClauseB` (BClauseB.lean), with `HM` (an `∫⁻ ofReal`, nonnegative integrand: `relEnt_integrand_nonneg`), `D` (`dissIntegrand` = `extendedEntropyProduction` on the nonnegative quadrant; reader A's integration variable is `E × (E × (E × S2))` with `μT.prod …`, constant `1/4`), and `Mx`/`M` equal to `maxwellian`. Hypotheses as needed.

## W11 `ACollA` (Short `ACollA`): collision clauses
Targets: the first conjunct of `ReaderBzA.ClauseII F0A FA` (for every T: AE-measurability and finite `∫⁻` of `Qplus/ofReal (1+G)` and `Qminus/ofReal (1+G)` on `μST (Icc 0 T)`; note: every T, also negative) and `ReaderBzA.GainLossIntegrable FA T` from `StrongEarly T F` (and `hA`). Hints: `ClosureBz.CollA` (BCollA.lean): `gainK`, `lossK`, their measurability, `slices_Ft`, `lintegral_lt_top_of_slices`; `Qplus (FA t x) v = gainK Ft (t, (torusProjection x, v))`; `Qminus (FA t x) v = lossK …` through `ClosureBz.lintegral_abs_inner_sphere` (BSphere) as in BFiber's `lossQ_eq`; `ofReal (1 + G) = 1 + ofReal G` for G ≥ 0.

## W12 `ARenorm` (Short `ARenorm`): the renormalized equation
Target: `∀ β, ReaderBzA.AdmissibleBeta β → ∀ φ, ReaderBzA.AdmissibleTest φ → ReaderBzA.RenormalizedEq F0A FA β φ` (three parts: `Integrable bulk`, `Integrable init`, and the equation). Hints: as `ClosureBz.Renorm.renorm_clause` (BRenorm.lean; reuse its lemmas, e.g. `Qreal_lift`-style identification, `renorm_ae_eq`, measurability lemmas) with reader A's test `φ : ℝ × (E × E) → ℝ` turned into a frozen `KineticTest` `ψ.toFun t x̄ v := χ t * φ (t, (torusRepresentative x̄, v))` (periodicity: the lift is `(t,y,v) ↦ χ t * φ (t,(y,v))`; then `dt φ p + vgradx φ p = ψ.transportDerivative t (torusProjection x, v)` for t ≥ 0 and x in reader A's cube, where `torusRepresentative (torusProjection x) = x`) and `ClosureBz.Test.renorm_of` for β. `Integrable bulk` comes from the frozen `renormalized_integrable hA b ψ` transported (the integrands agree a.e.); `Integrable init` from `|β z| ≤ C z` for z ≥ 0 (mean value with `|β'| ≤ C`), `φ` bounded (continuous with compact support in v at t = 0 — show boundedness from the support clause and continuity), and `integrable_of_datum`.
