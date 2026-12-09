# O160 reader A ⇒ frozen′, wave 4 (run 2026-12-09T1828Z)

Frozen ⇒ A and frozen ⇒ C are closed (`closure/BClosureA.lean`, `BClosureC.lean`). The referee (`runs/2026-12-09T1628Z/O/boltzmann/REFEREE.md` section 3) found A ⇒ frozen closable for every clause except distinctness: A gives `∃ t ≥ 0`, the frozen statement needs `t ∈ [0,T]`. So this wave proves **A ⇒ frozen′**, where frozen′ is the frozen statement with its last clause replaced by `∃ t, 0 ≤ t ∧ ¬ (F t =ᵐ[volume] G t)`. Together with frozen ⇒ A, this pins the frozen statement as reader A plus "the difference occurs inside the early interval".

The common rules of `BRIEF_WAVE1.md` apply unchanged. Every wave-1 to wave-3 module is available; read their statements, since they are the API. In particular, `Closure.ATorus` gives `liftA`, `lowerA`, `measurePreserving_liftA`, `integral_liftA`, `repr_proj`, `torusProjection_add_lat`, `measurePreserving_reprA`, `measurableEmbedding_reprA`. `Closure.ARenorm` gives `Qplus_toReal`, `Qminus_toReal`, `beta_linear`, `psiA`. `Closure.AClauseIII` gives `fiber_split`, `HM_lift`, `D_lift`. `Closure.AClauseA` gives `massEnergyEntropy_eq`.

## The descended objects
Hypotheses (take only those you use):
- `F₀ : ReaderBzA.E → ReaderBzA.E → ℝ`, `FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ`
- `hD : ReaderBzA.AdmissibleDatum F₀`
- `hR : ∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ x v = 0`
- `hAd : ReaderBzA.Admissible F₀ FA`

Frozen objects:
- `Fd := fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2`
- `f0d := fun (z : Phase) => F₀ (torusRepresentative z.1) z.2`

Write them as these lambdas, or as `abbrev`s equal to them by `rfl`. By periodicity, `Fd t (torusProjection x, v) = FA t x v` for every x and every t ≥ 0, and `f0d (torusProjection x, v) = F₀ x v` for every x. Prove these first.

## W13a `DBasic` (Short `DBasic`)
`f0d` satisfies `FiniteEntropyDatum f0d ∧ BoundedVelocitySupport f0d`. Also prove these `AdmissibleGlobal` fields for `Fd` with datum `f0d`, each copied verbatim from the frozen file as one theorem: `datum`, `spacetime_measurable`, `finite_each_time`, `initial`, `weak_continuity`, `uniform_moment`.
Hints: `massEnergyEntropy` is an `∫⁻` of `ofReal (g (1 + |v|² + |log g|))`. A finite bound gives integrability of `entropyMoment` (via `integrable_liftA_iff`, `lintegral_liftA`, `ofReal_integral_eq_lintegral_ofReal`). The joint measurability of `FA` gives `Measurable` of `Fd` (through the measurable `torusRepresentative`).

## W13b `DCons` (Short `DCons`)
These `AdmissibleGlobal` fields, verbatim: `momentum_conservation`, `energy_inequality`, `entropy_inequality`. Also:
```lean
theorem distinct' (h : ∃ t : ℝ, 0 ≤ t ∧ ¬ ((fun p : ReaderBzA.E × ReaderBzA.E => FA t p.1 p.2) =ᵐ[ReaderBzA.μΩ] fun p => GA t p.1 p.2)) :
    ∃ t : ℝ, 0 ≤ t ∧ ¬ (Fd t =ᵐ[volume] Gd t)
theorem strong_cont (T : ℝ) (hT : 0 < T) (hS : ReaderBzA.StronglyContL1On FA T) : ∀ t ∈ Icc 0 T,
    Tendsto (fun s => eLpNorm (fun z => Fd s z - Fd t z) 1 volume) (𝓝[Icc 0 T] t) (𝓝 0)
```
Hints:
- Energy: A states `∫⁻ ofReal (|v|² F t) ≤ ∫⁻ ofReal (|v|² F₀)`. Both sides are finite by the moment bounds, so the real energies compare.
- Entropy: `HM_lift`. `HM (F t)` equals `ofReal (relativeEntropy (Fd t))` because the integrand is nonnegative and integrable (`relEnt_integrand_nonneg`, `integrable_relEnt_of_datum`; finite-entropy datum from the ClauseI bound). Use `D_lift` for the dissipation.
- Strong continuity: `eLpNorm_one_eq_of_aesm` with measurable slices, then `lintegral_liftA`.

## W14 `DColl` (Short `DColl`)
These `AdmissibleGlobal` fields for `Fd`, verbatim: `collision_fibers`, `gain_integrable`, `loss_integrable`. Also, from `ReaderBzA.GainLossIntegrable FA T` with `0 < T`, the `StrongEarly` fields `gain_integrable` and `loss_integrable` for `Fd`.
Hints:
- A's ClauseII gives finite `∫⁻ Q^±/ofReal(1+G)` on `μST (Icc 0 T)`. Hence `Q^± < ∞` a.e., and the fibers, which are measurable and nonnegative, are integrable (`integrable_of_lintegral…`).
- `gain (Fd t) x̄ v = (Qplus (fun w => Fd t (x̄, w)) v).toReal` everywhere (`Qplus_toReal`).
- `Integrable` of a nonnegative measurable function follows from a finite `∫⁻ ofReal`.
- Transport with `measurePreserving_liftAST`, and use `CollA.restrict_boundedTimes` for `volume.restrict (boundedTimes T)`.

## W15 `DRenorm` (Short `DRenorm`)
S9b, then the fields `renormalized_integrable` and `renormalized_equation` for `Fd`, `f0d`.
```lean
theorem extend_renorm (b : Renormalization) :
    ∃ β : ℝ → ℝ, ReaderBzA.AdmissibleBeta β ∧ (∀ z, 0 ≤ z → β z = b.toFun z) ∧
      ∀ z, 0 ≤ z → deriv β z = derivWithin b.toFun (Ici 0) z
theorem test_of_kinetic (ψ : KineticTest) :
    ReaderBzA.AdmissibleTest (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) => ψ.toFun p.1 (torusProjection p.2.1) p.2.2)
```
For `extend_renorm`, take `β z := b z` for z ≥ 0 and `β z := b'(0⁺) · z` for z < 0. It is C¹ on ℝ: the derivatives match at 0, and `ContDiffOn ℝ 1 b (Ici 0)` gives a continuous one-sided derivative. If a direct proof is long, extend the derivative instead: let `g := derivWithin b (Ici 0)` on `[0,∞)` and `g 0` on `(-∞,0)`. This g is continuous on ℝ. Set `β z := ∫ 0..z, g`, then use FTC (`integral_hasDerivAt_right`), and check `β = b` on `[0,∞)` by FTC on the interval.
For `test_of_kinetic`, `KineticTest.regular` is smoothness of `(t, y, v) ↦ ψ.toFun t (torusProjection y) v`. Periodicity holds because `torusProjection (x + lat k) = torusProjection x`. For the support, take T := R + 1 and R := R + 1.
Then apply A's `RenormalizedEq` to `β`, `φ`. Reader A's bulk at `(t, x, v)` with t ≥ 0 and x in the cube equals the frozen `renormalizedIntegrand Fd b ψ (t, (torusProjection x, v))`, by `Qplus_toReal`, `Qminus_toReal`, the transport-derivative identity (inverse of `psiA_transport`), and `M_eq`. Transport the integrals and integrability with `measurePreserving_liftAST`.

## W16 `DMass` (Short `DMass`)
The fields `local_mass_integrable` and `local_mass` for `Fd`, `f0d`.
Hints:
- A frozen `MassTest φ` gives A's `AdmissibleTestTX (fun p => φ.toFun p.1 (torusProjection p.2))`: smooth by `regular`, periodic, with compact time support.
- A's `LocalMass` gives the `(ρ, j)` identity. Undo the Fubini split (AClauseIII's `fiber_split`, `bulkA_ae_eq` in reverse) to reach `∫∫ F (∂_t φ + v·∇φ)`.
- Integrability: `|F (∂_tφ + v·∇φ)| ≤ C F (1 + |v|)` with compact time support, and `F (1 + |v|)` is integrable on `[0, R] × Ω` by the ClauseI moment bound and joint measurability (`(1 + |v|) ≤ 2 (1 + |v|²)`).
- `MassTest.transportDerivative φ t (torusProjection x, v) = fderiv ψ (t, x) (1, v)` for x in the cube.
