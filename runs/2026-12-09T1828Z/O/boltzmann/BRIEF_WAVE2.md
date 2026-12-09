# O160 frozen ⇒ reader C, wave 2 (run 2026-12-09T1828Z)

Wave 1 is done and compiled (`closure/BTorus.lean`, `BPieces.lean`, `BTest.lean`, `BFiber.lean`; read their statements before you start). The common rules of `BRIEF_WAVE1.md` apply unchanged: one module per worker, the exact targets, no `sorry`/`axiom`/`native_decide`, `#print axioms` standard, compile with `mkm.sh`, no git, no other files. Write `∂(ReaderBzC.μΩ)` with parentheses.

## The reader objects
From a frozen solution `AdmissibleGlobal f₀ F`, the closure uses
- a **good representative** `Ft : Evolution` with `hFm : Measurable (Function.uncurry Ft)`, `hF0 : ∀ t z, 0 ≤ Ft t z` and `hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t` (W5 builds it; W6-W7 take these three as hypotheses);
- reader C's solution `Fl := fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)`;
- a datum `g₀ : Density` with `hgm : Measurable g₀`, `hg0 : ∀ z, 0 ≤ g₀ z`, `hgR : ∃ R, ∀ z : Phase, R < ‖z.2‖ → g₀ z = 0` and `hgf : g₀ =ᵐ[volume] f₀` (from `ClosureBz.Pieces.datum_rep`); reader C's datum is `F0l := fun p => g₀ (ClosureBz.Torus.liftP p)`.

Write `Fl` and `F0l` as these lambdas in your statements (or as local `abbrev`s that unfold to them by `rfl`), so the modules fit together in wave 3. For x in the cube, `Fl t (x, v) = Ft t (piX x, v)`; reader C evaluates `F` only at points `(x, ·)` with the same x, and its integrals are over `μΩ`, which lives on `cube × Vel`.

## A general tool (prove it locally where you need it; it is about 20 lines)
```lean
theorem ae_eq_of_ae_slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {f g : α × β → ℝ} (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) : f =ᵐ[μ.prod ν] g
```
(measurable modifications `hf.mk`, `Measure.ae_ae_of_ae_prod`, and `Measure.ae_prod_iff_ae_ae` on the measurable set `{hf.mk ≠ hg.mk}`.) Use it to move a frozen space-time clause about `F` to `Ft`: the frozen clause's integrability gives AE-measurability of the `F` side, `Ft` is measurable, and for every `t ≥ 0` the slices agree a.e. (`hFe`, and `ClosureBz.gain_ae_eq`, `loss_ae_eq`, `gain_fiber_ae_eq`, `loss_fiber_ae_eq`, `entropyDissipation_congr_ae` of `Closure.BColl` for the collision terms). For a statement "for a.e. p the fiber is integrable", use that the set where `Ft`'s fiber has finite `∫⁻` is measurable (`Measurable.lintegral_prod_right'`), and that a frozen `∀ᵐ` on a product has a.e. null slices (`Measure.ae_ae_of_ae_prod`).

## W5 `BGood` (Short `Good`)
```lean
theorem good_rep {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F) :
    ∃ Ft : Evolution, Measurable (Function.uncurry Ft) ∧ (∀ t z, 0 ≤ Ft t z) ∧
      ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t
theorem ae_eq_of_ae_slices ... (as above)
```
Hint: `Closure.BRep` (`ClosureBz.exists_measurable_rep_nonneg`) needs a finite-dimensional normed space with an add-Haar measure, so it cannot run on `Phase` (a torus). Run it on `E := ReaderBzC.Xs × ReaderBzC.Vel` with `volume` (Haar instance as in the example at the end of BRep.lean) for `H t p := (cube ×ˢ univ).indicator (fun p => F t (liftP p)) p`: integrable for t ≥ 0 (its integral is over `μΩ`, which is `volume` restricted to `cube ×ˢ univ`), weakly continuous (for bounded measurable ψ on E, `∫ H t ψ = ∫_Phase F t (ψ ∘ lowerP)`, and `ψ ∘ lowerP` is bounded measurable, so the frozen `weak_continuity` applies), a.e. nonnegative. Then `Ft t z := G t (lowerP z)`: measurable, nonnegative, and `Ft t =ᵐ F t` because `lowerP` is measure preserving onto `μΩ ≤ volume` and `liftP ∘ lowerP = id`.

## W6a `BClauseA` (Short `ClauseA`): the plain clauses of `IsAdmissible` and of `reading_main`
Hypotheses `hA`, `hFm`, `hF0`, `hFe` (and the datum hypotheses where needed). Targets: reader C's `IsAdmissible` conjuncts 1-6 (joint measurability, nonnegativity, integrable slices, weak continuity, initial condition `Fl 0 =ᵐ[μΩ] F0l`, the moment bound), each copied verbatim from `Readings/BoltzmannC.lean` with `F := Fl`, `F0 := F0l`, one theorem each; and:
```lean
-- the datum clauses of reading_main
theorem datum_clauses : Measurable F0l ∧ (∀ p, 0 ≤ F0l p) ∧ (∃ R : ℝ, ∀ p : ReaderBzC.Xs × ReaderBzC.Vel, R < ‖p.2‖ → F0l p = 0) ∧
    (∫⁻ p, ENNReal.ofReal (F0l p) * ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (F0l p)|) ∂(ReaderBzC.μΩ) < ⊤)
  -- needs hA.datum (finite entropy of f₀) and hgf
-- distinctness: for a second frozen solution G with its own Gt (same three hypotheses)
theorem distinct (T : ℝ) (h : ∃ t ∈ Icc 0 T, ¬ (F t =ᵐ[volume] G t)) :
    ∃ t : ℝ, 0 ≤ t ∧ ¬ (Fl t =ᵐ[ReaderBzC.μΩ] Gl t)
-- strong continuity on the early interval
theorem strong (T : ℝ) (hS : StrongEarly T F) : ∀ s ∈ Icc 0 T,
    Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |Fl t p - Fl s p| ∂(ReaderBzC.μΩ)) (𝓝[Icc 0 T] s) (𝓝 0)
```
Hints: `integral_liftP`, `lintegral_liftP`, `integrable_liftP_iff`, `ae_eq_liftP_iff` (BTorus); `ClosureBz.Pieces.eLpNorm_one_eq_of_aesm` (the brief's `eLpNorm_one_eq` was false for non-measurable functions), `integrable_of_datum`, `ofReal_moment`, `lintegral_moment_lt_top`. Beware: `(fun s => eLpNorm (F s - F t) …)` is about `F`; transfer to `Ft` by `eLpNorm_congr_ae` for s, t ≥ 0 (every s in `Icc 0 T` is ≥ 0, and `𝓝[Icc 0 T] s` only sees such s).

## W6b `BClauseB` (Short `ClauseB`): local mass, momentum, energy, entropy
Targets: reader C's `IsAdmissible` conjuncts (iii): local mass, total momentum, energy inequality and entropy inequality, verbatim with `F := Fl`, `F0 := F0l`. Hypotheses `hA`, `hFm`, `hF0`, `hFe`, `hgm`, `hg0`, `hgf` as needed.
Hints: local mass: reader C's tests independent of v are zero (`BRef1.readerC_mass_test_zero` in `runs/2026-12-09T1628Z/O/boltzmann/closure/BRef1.lean`: copy its 8-line proof, do not import BRef1), so `Dt φ = 0` and `φ 0 = 0` and both integrals vanish. Momentum and energy: `integral_liftP`, `ofReal_energy`, `integrable_*_of_datum` and the frozen clauses. Entropy: `ReaderBzC.Hent (Fl t) = relativeEntropy (F t)` (`Mx_eq`, `integral_liftP`, `integral_congr_ae` with `hFe`), and `ReaderBzC.Dissip (Fl s) = entropyDissipation (F s)` for s ≥ 0: lift along `liftP × id` (reassociate `(Xs × Vel) × (Vel × Sph)` to `Position × (Velocity × (Velocity × Sphere))`; measure preserving, `lintegral` along it), `dlog_eq` with `hF0`, then `ClosureBz.entropyDissipation_congr_ae` (BColl). `ENNReal.ofReal` of the frozen `relativeEntropy`s is what the frozen inequality bounds.

## W7a `BCollA` (Short `CollA`): the collision integrability clauses
Targets: reader C's `IsAdmissible` conjunct (ii) on `Q^±/(1+G)` (the `∀ T, 0 ≤ T → (∫⁻ … gainQ … < ⊤) ∧ (∫⁻ … lossQ … < ⊤)` conjunct, verbatim with `F := Fl`), and
```lean
theorem early (T : ℝ) (hS : StrongEarly T F) :
    (∫⁻ q, ReaderBzC.gainQ (Fl q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) ∧
    (∫⁻ q, ReaderBzC.lossQ (Fl q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤)
```
Hints: `measurePreserving_liftST_Icc` (BTorus) moves the `∫⁻` to `volume.restrict (boundedTimes T)`; `gainQ_eq`, `lossQ_eq`, `ofReal_gain`, `ofReal_loss` (BFiber) turn the reader's `ℝ≥0∞` values into `ofReal` of the frozen `gain`/`loss` of `Ft` wherever the fiber is integrable, which holds a.e. (frozen `collision_fibers`, moved to `Ft` as in "A general tool"); `ENNReal.ofReal_div_of_pos`, `Mx_eq` (`Gof (Fl t) p = relativeDensity Ft t (liftP p)`); then `Integrable.lintegral_lt_top` from the frozen `gain_integrable`/`loss_integrable` (resp. `StrongEarly.gain_integrable`/`loss_integrable`) moved to `Ft` by `ae_eq_of_ae_slices`.

## W7b `BRenorm` (Short `Renorm`): the renormalized weak formulation
Target: reader C's renormalized-weak-formulation conjunct of `IsAdmissible` (the `∀ β … ∀ φ, IsTest φ → (∫ s, … ∂((volume.restrict (Ici 0)).prod μΩ)) + (∫ p, … ∂μΩ) = 0` conjunct), verbatim with `F := Fl`, `F0 := F0l`; hypotheses `hA`, `hFm`, `hF0`, `hFe`, `hgf` (and `hgm`, `hg0` if needed).
Hints: `ClosureBz.Test.renorm_of` gives the frozen `b` with `b.toFun = β`, `derivWithin = deriv` on `[0,∞)`; `ClosureBz.Test.test_of` gives `ψ : KineticTest` equal to φ for t ≥ -1 and with `ψ.transportDerivative t (piX x, v) = Dt φ t x v` for t ≥ 0, x ∈ cube. Apply the frozen `renormalized_equation hA b ψ`. Identify the integrands a.e. on `(volume.restrict (Ici 0)).prod μΩ`, pulled back along `measurePreserving_liftST`: `Gof (Fl t) p = relativeDensity Ft t (liftP p)` (`Mx_eq`); `Qreal (Fl t) (x,v) = collision (Ft t) (piX x) v` where both fibers are integrable (`ClosureBz.Fiber.Qreal_eq`; a.e. in (t,x,v) with t ≥ 0 from the frozen `collision_fibers` for T = n, n ∈ ℕ, moved to `Ft`); `relativeDensity`, `collision` of `Ft` equal those of `F` a.e. jointly (`ae_eq_of_ae_slices`, with AE-measurability of the frozen integrand from `renormalized_integrable`). Initial term: `ψ.toFun 0 (piX x) v = φ 0 x v`, `integral_liftP`, `hgf`.
