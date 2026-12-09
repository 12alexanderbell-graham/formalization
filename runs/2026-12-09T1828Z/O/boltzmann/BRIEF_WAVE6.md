# O160 reader B2 ⇒ frozen′, wave 6 (run 2026-12-09T1828Z)

This wave does for reader B2 what wave 4 did for reader A (`BRIEF_WAVE4.md`; read it). `FrozenPrime` is defined in `closure/BClosureA2.lean`. The common rules of `BRIEF_WAVE1.md` apply unchanged. Always pass mkm.sh an ABSOLUTE path. Every module from waves 1-5 is available, and their statements are the API. The wave-4 modules `DBasic`, `DCons`, `DColl`, `DRenorm` and `DMass` are your templates. The B2 helpers in `B2Head`, `B2III`, `B2Coll` and `B2Renorm` (`Ωμ_eq`, `M_eq`, `Φ_eq`, `σ_eq`, `Qplus_eq`, `Qminus_eq`, `transport_eq`, `isTest_of`, `Qreal_lift`, `dInt_lift`, `massTest`) identify B2's objects with reader C's and the frozen ones.

## The descended objects
Hypotheses, take only those you use:
- `F₀ : ReaderBzB2.Ph → ℝ` and `FB : ℝ → ReaderBzB2.Ph → ℝ`;
- `hD : ReaderBzB2.DatumOK F₀`;
- `hAd : ReaderBzB2.Admissible F₀ FB`.

Frozen objects, using `ClosureBz.Torus.repX`:
- `Fd := fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)`;
- `f0d := fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)`.

Write them as these lambdas, or as `abbrev`s equal to them by `rfl`. By periodicity (`PerX`, iterated over integer shifts of both signs as in `BTest.shift_int`), `Fd t (liftP p) = FB t p` for every p and t ≥ 0, and `f0d (liftP p) = F₀ p`.

Differences from reader A:
- B2's renormalizations (`BetaOK`) are exactly the frozen `Renormalization` class, so no extension is needed.
- B2's weak forms integrate over `Ioi 0`, which has the same restricted measure as `Ici 0`.
- `Dint FB t` is a joint `∫⁻` over `Ioc 0 t`. The frozen entropy inequality needs `∫⁻ s in Icc 0 t, entropyDissipation (Fd s) ≤ Dint FB t`. Get it by Tonelli: `Fd` is jointly measurable, and `Ioc` and `Icc` differ by a null set.
- B2's tests are on `Sp × Vel`. A frozen `KineticTest ψ` gives `fun t x v => ψ.toFun t (piX x) v`, which is smooth because `KineticTest.regular` composed with `toLp` is smooth. A frozen `MassTest` gives `fun t x => φ.toFun t (piX x)`.

## W21a `DB2Basic` (Short `DB2Basic`)
Prove `FiniteEntropyDatum f0d ∧ BoundedVelocitySupport f0d`. Then prove each of the following `AdmissibleGlobal` fields for `Fd` with datum `f0d`, one theorem each, copied verbatim from the frozen file: `datum`, `spacetime_measurable`, `finite_each_time`, `initial`, `weak_continuity`, `uniform_moment`. Template: DBasic.

## W21b `DB2Cons` (Short `DB2Cons`)
The fields `momentum_conservation`, `energy_inequality` and `entropy_inequality`, plus `distinct'` and `strong_cont` exactly as in DCons, with B2's `Ωμ`, `StrongL1On`, and distinctness `∃ t, 0 ≤ t ∧ ¬ (F₁ t =ᵐ[Ωμ] F₂ t)`. Template: DCons.

## W22 `DB2Coll` (Short `DB2Coll`)
The fields `collision_fibers`, `gain_integrable` and `loss_integrable`. Also, from `ReaderBzB2.GainLossInt FB T`, the `StrongEarly` fields `gain_integrable` and `loss_integrable` for `Fd`. Template: DColl. B2's `gainW` multiplies by `ofReal (1/(1+G))`; see `B2Coll.weight_eq`.

## W23 `DB2Renorm` (Short `DB2Renorm`)
The fields `renormalized_integrable` and `renormalized_equation` for `Fd` and `f0d`. Template: DRenorm, without the β extension.

## W24 `DB2Mass` (Short `DB2Mass`)
The fields `local_mass_integrable` and `local_mass` for `Fd` and `f0d`. Template: DMass. B2's ρ and j are `∫ v, F` and the components `fun i => ∫ v i * F`; see `B2III.j_eq`. Its integrals are over `(volume.restrict (Ioi 0)).prod (volume.restrict cube)`.
