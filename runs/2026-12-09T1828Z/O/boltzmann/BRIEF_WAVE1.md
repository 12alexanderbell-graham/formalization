# O160 frozen ⇒ reader C, wave 1 (run 2026-12-09T1828Z)

Plan: `runs/2026-12-09T1628Z/O/boltzmann/REFEREE.md` section 3. Already built by run 1628Z: S3 (`Closure.BColl`), S4 (`Closure.BSphere`), S6 (`Closure.BRep`). This wave builds four independent modules of general lemmas. The assembly (frozen ⇒ C) is wave 2.

## Common rules (every worker)
- Frozen statement: `ComparatorChallenges.BoltzmannNonuniqueness` (namespace `OAI.BoltzmannNonuniqueness`), OpenAI's pin (Lean 4.34.1, Mathlib d13f23b). Reader C: `Readings.BoltzmannC` (namespace `ReaderBzC`). Never edit either, or any existing module.
- Your module: `runs/2026-12-09T1828Z/O/boltzmann/closure/<Name>.lean`, module name `Closure.<Name>`, first lines `import Mathlib`, `import ComparatorChallenges.BoltzmannNonuniqueness`, `import Readings.BoltzmannC` (plus any `Closure.*` you need), inside `namespace ClosureBz.<Short>` (Short given below), so names never clash with `ClosureBz` of BColl/BRep/BSphere.
- Compile: `<scratchpad>/mkm.sh Closure.<Name> <path to your file>` (at most two compiles run at once; each takes 30 s to a few minutes). It prints errors, the exit code and a count of non-standard axioms.
- Done means: the exact target statements below (you may add hypotheses ONLY where marked "may"), proved with no `sorry`, no `axiom`, no `native_decide`; `#print axioms` at the end for every target theorem, all standard (`propext`, `Classical.choice`, `Quot.sound`); exit 0. Helper lemmas are free.
- If a target is false as stated, prove the counterexample and say so. Do not weaken a target silently.
- Report: the final file path, the compile line, and any target you could not prove with the exact blocking goal.

## W1 `BTorus` (Short `Torus`): S1 and S2, torus transport
```lean
def piX (x : ReaderBzC.Xs) : Position := fun i => (x i : AddCircle (1 : ℝ))
def repX (x : Position) : ReaderBzC.Xs := fun i => ((AddCircle.equivIco (1 : ℝ) 0) (x i) : ℝ)
def liftP (p : ReaderBzC.Xs × ReaderBzC.Vel) : Phase := (piX p.1, p.2)
def lowerP (z : Phase) : ReaderBzC.Xs × ReaderBzC.Vel := (repX z.1, z.2)
theorem measurable_piX : Measurable piX
theorem measurable_repX : Measurable repX
theorem piX_repX (x : Position) : piX (repX x) = x
theorem repX_mem_cube (x : Position) : repX x ∈ ReaderBzC.cube
theorem repX_piX {x : ReaderBzC.Xs} (hx : x ∈ ReaderBzC.cube) : repX (piX x) = x
theorem repX_piX_sub (x : ReaderBzC.Xs) (i : Fin 3) : ∃ n : ℤ, repX (piX x) i = x i + n
theorem torusRepresentative_eq (x : Position) : torusRepresentative x = WithLp.toLp 2 (repX x)
theorem torusProjection_eq (y : Velocity) : torusProjection y = piX (WithLp.ofLp y)
theorem measurePreserving_liftP : MeasurePreserving liftP ReaderBzC.μΩ (volume : Measure Phase)
theorem measurePreserving_lowerP : MeasurePreserving lowerP (volume : Measure Phase) ReaderBzC.μΩ
theorem liftP_lowerP (z : Phase) : liftP (lowerP z) = z
theorem lowerP_liftP_ae : ∀ᵐ p ∂ReaderBzC.μΩ, lowerP (liftP p) = p
-- space-time versions
theorem measurePreserving_liftST :
    MeasurePreserving (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, liftP q.2))
      ((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) (volume.restrict nonnegativeTimes)
theorem measurePreserving_liftST_Icc (T : ℝ) :
    MeasurePreserving (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, liftP q.2))
      ((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) (volume.restrict (boundedTimes T))
-- consequences used everywhere (E any normed space; no integrability hypotheses)
theorem integral_liftP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Phase → E) :
    ∫ p, f (liftP p) ∂ReaderBzC.μΩ = ∫ z, f z
theorem lintegral_liftP (f : Phase → ℝ≥0∞) : ∫⁻ p, f (liftP p) ∂ReaderBzC.μΩ = ∫⁻ z, f z
theorem integrable_liftP_iff {E : Type*} [NormedAddCommGroup E] (f : Phase → E) :
    Integrable (fun p => f (liftP p)) ReaderBzC.μΩ ↔ Integrable f
theorem ae_eq_liftP_iff (f g : Phase → ℝ) :
    ((fun p => f (liftP p)) =ᵐ[ReaderBzC.μΩ] fun p => g (liftP p)) ↔ f =ᵐ[volume] g
```
Hints: `volume` on `AddCircle 1` is the Haar probability measure, `AddCircle.measurePreserving_mk` (on an `Ioc` interval; `Ico` differs by a null set) or `AddCircle.measurableEquivIco`; `measurePreserving_pi`, `Measure.restrict_pi_pi`, `Measure.pi`, `MeasurePreserving.prod`, `Measure.prod_restrict`, `MeasurePreserving.integral_comp'` / `integral_map`. The integral consequences follow from measure preservation plus `liftP ∘ lowerP = id` (so liftP is a.e. invertible): prove them for arbitrary (non-measurable) `f` through `lowerP`'s measure preservation where needed.

## W2 `BPieces` (Short `Pieces`): S7, S8, S13, S14, phase-space identities
```lean
theorem Mx_eq (v : Velocity) : ReaderBzC.Mx v = maxwellian v
theorem dlog_eq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ReaderBzC.dlog A B = extendedEntropyProduction A B
theorem eLpNorm_one_eq (f : Phase → ℝ) : eLpNorm f 1 volume = ∫⁻ z, ENNReal.ofReal |f z|
theorem relEnt_integrand_nonneg {a : ℝ} (ha : 0 ≤ a) (v : Velocity) :
    0 ≤ a * Real.log (a / maxwellian v) - a + maxwellian v
-- for a finite-entropy density
variable {f : Density} (hf : FiniteEntropyDatum f)
theorem integrable_of_datum : Integrable f
theorem integrable_energy_of_datum : Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f z)
theorem integrable_momentum_of_datum : Integrable (fun z : Phase => f z • z.2)
theorem integrable_relEnt_of_datum :
    Integrable (fun z : Phase => f z * Real.log (f z / maxwellian z.2) - f z + maxwellian z.2)
theorem ofReal_energy : ENNReal.ofReal (energy f) =
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (‖z.2‖ ^ 2)
theorem ofReal_moment : ENNReal.ofReal (∫ z, entropyMoment f z) =
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|)
theorem lintegral_moment_lt_top :
    ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|) < ⊤
-- S7: a measurable, everywhere nonnegative, compactly-in-velocity supported version of the datum
theorem datum_rep (hb : BoundedVelocitySupport f) :
    ∃ g : Density, Measurable g ∧ (∀ z, 0 ≤ g z) ∧ (∃ R : ℝ, ∀ z : Phase, R < ‖z.2‖ → g z = 0) ∧
      g =ᵐ[volume] f
```
Hints: the Maxwellian is integrable on `Velocity` (Gaussian; `integrable_exp_neg_mul_sq`-type lemmas, or `GaussianReal`), `volume` on `Position` is a probability measure; `|log (a/M)| ≤ |log a| + |log M|` and `|log M v| ≤ c + ‖v‖²/2`; `ofReal_integral_eq_lintegral_ofReal`; for `datum_rep` take `AEStronglyMeasurable.mk`, its positive part, times the indicator of `‖v‖ ≤ R`, and `Measurable` from `StronglyMeasurable.measurable`.

## W3 `BTest` (Short `Test`): S9a and S10, renormalizations and test functions
```lean
-- S9a: reader C's β class gives a frozen Renormalization with the same function
theorem renorm_of (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (h0 : β 0 = 0)
    (hC : ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → |deriv β z| ≤ C / (1 + z)) :
    ∃ b : Renormalization, b.toFun = β ∧ ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv β z
-- S10: reader C's test gives a frozen KineticTest that agrees with it for t ≥ -1 (time cutoff
-- χ(t) = Real.smoothTransition (t + 2)), with the same transport derivative for t ≥ 0
theorem test_of (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ) (hφ : ReaderBzC.IsTest φ) :
    ∃ ψ : KineticTest,
      (∀ t, -1 ≤ t → ∀ (x : ReaderBzC.Xs) v, ψ.toFun t (fun i => (x i : AddCircle (1 : ℝ))) v = φ t x v) ∧
      (∀ t, 0 ≤ t → ∀ x ∈ ReaderBzC.cube, ∀ v,
        ψ.transportDerivative t ((fun i => (x i : AddCircle (1 : ℝ))), v) = ReaderBzC.Dt φ t x v)
```
Hints: `ψ.toFun t x̄ v := Real.smoothTransition (t + 2) * φ t (repX x̄) v` with `repX` as in W1 (define it locally: `fun i => ((AddCircle.equivIco (1:ℝ) 0) (x̄ i) : ℝ)`); periodicity of φ (clause 2 of `IsTest`, iterated over integer shifts, both signs) gives `φ t (repX (π y)) v = φ t y v` for every `y`, so the lifted function in `KineticTest.regular` is `(t,y,v) ↦ χ t * φ t (ofLp y) v`, smooth. `Real.smoothTransition` is 1 on `[1, ∞)` and 0 on `(-∞, 0]` (`Real.smoothTransition.one_of_one_le`, `zero_of_nonpos`, `contDiff`), so χ = 1 on a neighbourhood of every t ≥ -1 + ε. `torusRepresentative (π x) = toLp x` for x in the cube. The transport derivative is the Fréchet derivative applied to `(1, v, 0)`: chain rule, and `fderiv` of `y ↦ φ t y v` applied to `ofLp v` equals `∑ i, v i * fderiv … (Pi.single i 1)` by linearity. `ContDiff ℝ 1 β` gives `HasDerivAt` everywhere, and then `derivWithin (Ici 0) = deriv` by `HasDerivAt.hasDerivWithinAt` and `uniqueDiffOn_Ici`.

## W4 `BFiber` (Short `Fiber`): S5, gain and loss fibers
Notation: for `f : Density` let `fl : ReaderBzC.Xs × ReaderBzC.Vel → ℝ := fun p => f ((fun i => (p.1 i : AddCircle (1 : ℝ))), p.2)` (state the lemmas with this lambda written out, or with a local `def lift`).
```lean
theorem gainQ_eq (f : Density) (hf : ∀ z, 0 ≤ f z) (x : ReaderBzC.Xs) (v : Velocity) :
    ReaderBzC.gainQ fl (x, v) =
      ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
        f (πx, scatterLeft v q.1 q.2) * f (πx, scatterRight v q.1 q.2))
        ∂((volume : Measure Velocity).prod sphereArea)          -- πx := fun i => (x i : AddCircle 1)
theorem ofReal_gain (f : Density) (hf : ∀ z, 0 ≤ f z) (xb : Position) (v : Velocity)
    (hi : Integrable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 *
        f (xb, scatterLeft v q.1 q.2) * f (xb, scatterRight v q.1 q.2))
      ((volume : Measure Velocity).prod sphereArea)) :
    ENNReal.ofReal (gain f xb v) = ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 *
        f (xb, scatterLeft v q.1 q.2) * f (xb, scatterRight v q.1 q.2))
        ∂((volume : Measure Velocity).prod sphereArea)
theorem lossQ_eq (f : Density) (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (x : ReaderBzC.Xs) (v : Velocity) :
    ReaderBzC.lossQ fl (x, v) =
      ∫⁻ q : Velocity × Sphere, ENNReal.ofReal (collisionKernel v q.1 q.2 * f (πx, v) * f (πx, q.1))
        ∂((volume : Measure Velocity).prod sphereArea)
theorem ofReal_loss (f : Density) (hf : ∀ z, 0 ≤ f z) (xb : Position) (v : Velocity)
    (hi : Integrable (fun q : Velocity × Sphere => collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1))
      ((volume : Measure Velocity).prod sphereArea)) :
    ENNReal.ofReal (loss f xb v) = ∫⁻ q : Velocity × Sphere,
      ENNReal.ofReal (collisionKernel v q.1 q.2 * f (xb, v) * f (xb, q.1))
        ∂((volume : Measure Velocity).prod sphereArea)
-- the gain/loss fibers of a nonnegative density are always ≥ 0, so the reader's ℝ≥0∞ values are the frozen
-- ones whenever the fiber is integrable; and the reader's real collision operator equals the frozen one there:
theorem Qreal_eq (f : Density) (hf : ∀ z, 0 ≤ f z) (hm : Measurable f) (x : ReaderBzC.Xs) (v : Velocity)
    (hg : Integrable (gain fiber at (πx, v))) (hl : Integrable (loss fiber at (πx, v))) :
    ReaderBzC.Qreal fl (x, v) = collision f πx v
```
Hints: `sphereArea` and `ReaderBzC.μS` are both `(volume : Measure Velocity).toSphere`, `Sphere` and `ReaderBzC.Sph` are both `Metric.sphere (0 : Velocity) 1`, and `collisionKernel v w ω = |ReaderBzC.aC v w ω|`, `scatterLeft = vPrime`, `scatterRight = vStar` (check by `rfl`/`simp`). `ENNReal.ofReal_mul` for nonnegative factors. For the loss: Tonelli (`lintegral_prod` with `Measurable` of the integrand; f is Borel) and `ClosureBz.lintegral_abs_inner_sphere` from `Closure.BSphere` (`∫⁻ ω, ofReal |⟪u, ω⟫| ∂σ = ofReal (2π‖u‖)`) with `u = v - w`. `ofReal_integral_eq_lintegral_ofReal` for the Bochner ↔ lintegral step (integrand ≥ 0 everywhere).
