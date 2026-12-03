import Readings.diskmax
import ComparatorChallenges.SignedFiniteBand
import ComparatorChallenges.DiskMaximal

/-!
# Closure of family `diskmax` (O146, scope document 085)

Against `ComparatorChallenges/DiskMaximal.lean` (`OAI.CenteredDiskEndpoint.main_endpoint`) and
`ComparatorChallenges/SignedFiniteBand.lean`
(`OAI.SignedDisk.CenteredDiskEndpoint.main_signed_finite_band`). The two challenges declare their
names in different namespaces, so one closure file imports both.

## Compilation note (finding about the readings file)
`Readings.lean` does NOT elaborate under OpenAI's `autoImplicit false`: reader C writes `univ`
(lines 501–527) without `open Set`. Under Lean's default `autoImplicit true` it elaborates with
`univ` an auto-bound implicit `{univ : Set Plane}`, so `ReaderC.reading_cor_bv_input`,
`reading_cor_bv_perimeter`, `reading_cor_bv_superlevel_finite` are quantified over an ARBITRARY set
`univ` (not the plane). At `univ = ∅` reader C's total variation is `0` (`readerC_tvOn_empty`),
so `reading_cor_bv_input` then claims `Mf ∈ L²` for every integrable `f`, which is false
(`f ∈ L¹ \ L²`, `Mf ≥ |f|` a.e. by Lebesgue differentiation; not formalised here). These three
readings have no frozen statement anyway. The readings module was therefore compiled with
`LEANOPTS=""`; this closure itself elaborates with `-DautoImplicit=false`.

## Bridges (all proved below)
* `WG`/`WD`: the weak-gradient identity; both frozen `HasWeakGradient`s are `WG` (`dm_wg`,
  `sb_wg`, `Iff.rfl`); reader A's `IsWeakGradient` is local integrability ∧ `WG`; reader B's
  `IsWeakGrad`/`IsWeakDeriv` and reader C's `IsWeakDeriv` are `WD` componentwise (`wdB`, `wdC`,
  `wg_vec`, with `vec g = toLp (g 0, g 1)`).
* `wg_ae_eq` / `wd_unique`: weak gradients (locally integrable) are unique a.e. (Mathlib's
  `ae_eq_of_integral_contDiff_smul_eq`). This bridges every reading that quantifies over ALL
  weak gradients against the frozen `∃ G` and the frozen bound for the given `g`.
* `maxA`, `maxB`, `maxC`: the readers' maximal functions equal the frozen `maximal`
  (`ofReal (1/(πr²)) * ∫⁻ = ∫⁻ / ofReal (πr²)`; subtype `iSup`; `‖·‖ₑ = ofReal |·|`);
  `maxRealA`: `maxFnReal = maximalReal`.
* `bandA`, `bandB`, `bandC`: the readers' envelopes (`⨆ t : Icc a b`, or `sSup` of the image)
  equal the frozen `signedBand`; `pow_two_iff`: `b / a = 2^n ↔ b = 2^n * a` for `a > 0`.
* `lint_compact_lt_top`, `ae_ofReal`: frozen a.e.-finiteness + local integrability of
  `maximalReal` give `∫⁻_K Mf < ∞` on compacts and `Mf = ofReal (maximalReal f)` a.e.
* `gradient_apply`, `norm_eq_sqrt`, `gradNormB`, `smoothB`, `gradNormC*`: Euclidean norms of
  component fields and of the classical gradient; `integrable_gradient` for `C_c^∞` functions.
* `lint_bound`: frozen Bochner bound → readers' `lintegral` bound for a.e.-equal fields.

## Links (reader theorem → frozen theorem / status)
* `ReaderA.reading_diskmax_thm_main` → `main_endpoint` + `maxA` + `wg_ae_eq` (both the `Gf`
  and the `GM` side) + `lint_bound`: CLOSED.
* `ReaderA.reading_diskmax_envelope_regular` → no frozen statement; PROVED DIRECTLY
  (`env_bdd`, `env_supp`, `env_lip`): CLOSED.
* `ReaderA.reading_diskmax_prop_finite_band` → `main_signed_finite_band` + `bandA` +
  `pow_two_iff` + `wg_ae_eq` + `integrable_gradient`: CLOSED.
* `ReaderA.reading_diskmax_cor_bv_input` → OPEN (c): no frozen statement (BV input, perimeter
  form); DISCLOSED by scope document 085 ("a BV extension is outside these statements").
  Missing: strict (area-)approximation of BV by `W^{1,1}`, lower semicontinuity of total
  variation, weak (1,1) of `M`, coarea formula for BV.
* `ReaderA.reading_diskmax_abstract` → `main_endpoint` + `wg_ae_eq` (the `Gf` side): CLOSED.
* `ReaderB.readingMain` → `main_endpoint` (applied once for `g₀` and once for each quantified
  `g`) + `maxB` + `lint_compact_lt_top` + `wg_ae_eq`: CLOSED.
* `ReaderB.readingAbstract` → same proposition as `readingMain`: CLOSED.
* `ReaderB.readingNotGloballyIntegrable` → no frozen statement, not mentioned by scope document
  085 (UNDISCLOSED remark). Proved modulo the named fact `NormInvSqDiverges`
  (`closure_B_readingNotGloballyIntegrable_of`, with a bump function and
  `Mf(x) ≥ c (‖x‖+2)⁻²`): OPEN (c) only through `NormInvSqDiverges`.
* `ReaderB.readingBandLipschitz` → no frozen statement; PROVED DIRECTLY: CLOSED.
* `ReaderB.readingFiniteBand` → `main_signed_finite_band` + `bandB` + `wg_ae_eq` + `smoothB`:
  CLOSED.
* `ReaderB.readingBVInput` → OPEN (c): no frozen statement; DISCLOSED (BV outside).
* `ReaderC.reading_thm_main` → `main_endpoint` + `maxC` + `lint_compact_lt_top`: CLOSED.
* `ReaderC.reading_prop_finite_band` → `main_signed_finite_band` + `bandC` + `pow_two_iff`:
  CLOSED.
* `ReaderC.reading_cor_bv_input`, `reading_cor_bv_perimeter`, `reading_cor_bv_superlevel_finite`
  → OPEN (c): no frozen statement; DISCLOSED (BV outside); as elaborated they are quantified
  over an arbitrary set `univ` (see the compilation note).
* `ReaderC.reading_abstract_endpoint` → `closure_C_reading_thm_main` (weaker): CLOSED.

## Audit of the frozen statements (proved in section `Audit`)
* `maximal` is an `ℝ≥0∞` `iSup` (no junk); `maximalReal = toReal ∘ maximal` is only used together
  with the asserted a.e. finiteness; `maximal` depends only on the a.e. class of `f`
  (`audit_maximal_congr_ae`), so the statement is representative-independent on the input side.
* `HasWeakGradient` uses Bochner integrals; they are genuine whenever `u`, `G` are locally
  integrable (`audit_integrands`), and every occurrence in both frozen statements carries that
  (hypothesis `Integrable f`, `Integrable g`; conclusions `LocallyIntegrable (maximalReal f)` /
  `LocallyIntegrable (signedBand …)`, `Integrable G`, `InW11Loc`). A junk `0` could only enter for
  a non-locally-integrable `u` or `G`, which never occurs.
* `Integrable f`, `Integrable g`, `HasWeakGradient f g` is exactly `W^{1,1}(ℝ²)`; the bound's
  right side is independent of the representative `g` (`audit_gradientNorm_indep`).
* `signedBand` is the `sSup` of a nonempty set bounded above for every `C_c^∞` `f`, `a > 0`,
  `m : ℕ`: it is the least upper bound (`audit_signedBand_isLUB`); `b = 2^m a`, `m : ℕ`, is
  exactly "`b / a` a power of two, including one" (`audit_band_exponent`).
* Non-vacuity: at `f = 0` every conjunct of the frozen endpoint conclusion holds with `G = 0`
  (`audit_endpoint_zero`) and `signedBand 0 = 0` (`audit_signedBand_zero`); the frozen endpoint
  hypothesis holds for every `C_c^∞` function with `g = gradient f` (`audit_smooth_hypothesis`,
  integration by parts).
* Finding: none of the frozen statements is weaker than the paper's claim as the readers read it
  (every endpoint and finite-band reading closes); the frozen statements omit only the BV
  corollary (disclosed), the Lipschitz/compact-support sentence for `S_{a,b}` (proved here
  directly) and the non-integrability remark (undisclosed, a remark).
-/

namespace DiskmaxClosure

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

/-- The plane (every file's `Plane`, `R2`, `E2` is this `abbrev`). -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-! ## Weak gradients: one predicate, uniqueness a.e. -/

/-- The weak-gradient identity, the body of both frozen `HasWeakGradient`s. -/
def WG (u : P2 → ℝ) (G : P2 → P2) : Prop :=
  ∀ φ : P2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin 2,
    (∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) = -∫ x, G x i * φ x

/-- One weak partial derivative. -/
def WD (u : P2 → ℝ) (i : Fin 2) (k : P2 → ℝ) : Prop :=
  ∀ φ : P2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) = -∫ x, k x * φ x

theorem dm_wg (u : P2 → ℝ) (G : P2 → P2) :
    OAI.CenteredDiskEndpoint.HasWeakGradient u G ↔ WG u G := Iff.rfl

theorem sb_wg (u : P2 → ℝ) (G : P2 → P2) :
    OAI.SignedDisk.CenteredDiskEndpoint.HasWeakGradient u G ↔ WG u G := Iff.rfl

/-- The vector field with components `g 0`, `g 1`. -/
noncomputable def vec (g : Fin 2 → P2 → ℝ) (x : P2) : P2 := WithLp.toLp 2 (fun i => g i x)

theorem vec_apply (g : Fin 2 → P2 → ℝ) (x : P2) (i : Fin 2) : vec g x i = g i x := rfl

theorem wg_iff (u : P2 → ℝ) (G : P2 → P2) : WG u G ↔ ∀ i, WD u i (fun x => G x i) :=
  ⟨fun h i φ a b => h φ a b i, fun h φ a b i => h i φ a b⟩

theorem wg_vec (u : P2 → ℝ) (g : Fin 2 → P2 → ℝ) : WG u (vec g) ↔ ∀ i, WD u i (g i) :=
  wg_iff u (vec g)

theorem integrable_vec {g : Fin 2 → P2 → ℝ} (h : ∀ i, Integrable (g i)) : Integrable (vec g) :=
  integrable_piLp_iff.2 h

theorem integrable_comp {G : P2 → P2} (h : Integrable G) (i : Fin 2) :
    Integrable (fun x => G x i) :=
  integrable_piLp_iff.1 h i

theorem locInt_comp {G : P2 → P2} (h : LocallyIntegrable G) (i : Fin 2) :
    LocallyIntegrable (fun x => G x i) :=
  locallyIntegrable_iff.2 fun k hk => integrable_piLp_iff.1 (locallyIntegrable_iff.1 h k hk) i

theorem locInt_vec {g : Fin 2 → P2 → ℝ} (h : ∀ i, LocallyIntegrable (g i)) :
    LocallyIntegrable (vec g) :=
  locallyIntegrable_iff.2 fun k hk =>
    integrable_piLp_iff.2 fun i => locallyIntegrable_iff.1 (h i) k hk

/-- Fundamental lemma of the calculus of variations (Mathlib's
`ae_eq_of_integral_contDiff_smul_eq`), in the product form used by the weak identities. -/
theorem weak_unique {h₁ h₂ : P2 → ℝ} (h₁i : LocallyIntegrable h₁) (h₂i : LocallyIntegrable h₂)
    (H : ∀ φ : P2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, h₁ x * φ x = ∫ x, h₂ x * φ x) : h₁ =ᵐ[volume] h₂ :=
  ae_eq_of_integral_contDiff_smul_eq h₁i h₂i fun φ hφ hφc => by
    have e₁ : (fun x => φ x • h₁ x) = fun x => h₁ x * φ x := funext fun x => by
      rw [smul_eq_mul, mul_comm]
    have e₂ : (fun x => φ x • h₂ x) = fun x => h₂ x * φ x := funext fun x => by
      rw [smul_eq_mul, mul_comm]
    rw [e₁, e₂]; exact H φ hφ hφc

/-- Weak partial derivatives are unique a.e. (no integrability of `u` is needed). -/
theorem wd_unique {u : P2 → ℝ} {i : Fin 2} {k₁ k₂ : P2 → ℝ} (hk₁ : LocallyIntegrable k₁)
    (hk₂ : LocallyIntegrable k₂) (H₁ : WD u i k₁) (H₂ : WD u i k₂) : k₁ =ᵐ[volume] k₂ :=
  weak_unique hk₁ hk₂ fun φ hφ hφc => neg_inj.1 ((H₁ φ hφ hφc).symm.trans (H₂ φ hφ hφc))

/-- Weak gradients are unique a.e. -/
theorem wg_ae_eq {u : P2 → ℝ} {G₁ G₂ : P2 → P2} (h₁ : LocallyIntegrable G₁)
    (h₂ : LocallyIntegrable G₂) (H₁ : WG u G₁) (H₂ : WG u G₂) : G₁ =ᵐ[volume] G₂ := by
  have : ∀ i, (fun x => G₁ x i) =ᵐ[volume] fun x => G₂ x i := fun i =>
    wd_unique (locInt_comp h₁ i) (locInt_comp h₂ i) ((wg_iff u G₁).1 H₁ i) ((wg_iff u G₂).1 H₂ i)
  filter_upwards [ae_all_iff.2 this] with x hx
  exact PiLp.ext hx

/-! ## Norms -/

theorem norm_eq_sqrt (v : P2) : ‖v‖ = Real.sqrt (∑ i, v i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem gradient_apply (g : P2 → ℝ) (x : P2) (i : Fin 2) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := P2)
    (x := EuclideanSpace.single i 1) (y := fderiv ℝ g x)
  rw [← h, real_inner_comm, EuclideanSpace.inner_single_left]
  simp [gradient]

theorem integrable_gradient {g : P2 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable (gradient g) := by
  have hc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have e : gradient g = (InnerProductSpace.toDual ℝ P2).symm ∘ fderiv ℝ g := rfl
  rw [e]
  exact ((InnerProductSpace.toDual ℝ P2).symm.continuous.comp hc).integrable_of_hasCompactSupport
    ((hgc.fderiv (𝕜 := ℝ)).comp_left (map_zero _))

theorem lint_eq {G : P2 → P2} (hG : Integrable G) :
    ∫⁻ x, ‖G x‖ₑ = ENNReal.ofReal (∫ x, ‖G x‖) :=
  (ofReal_integral_norm_eq_lintegral_enorm hG).symm

/-- The comparison step shared by all closures: a bound between Bochner integrals of norms of
integrable fields transfers to `lintegral`s of a.e.-equal fields. -/
theorem lint_bound {C : ℝ} (hC0 : 0 ≤ C) {G g G' g' : P2 → P2} (hG : Integrable G)
    (hg : Integrable g) (hb : ∫ x, ‖G x‖ ≤ C * ∫ x, ‖g x‖) (e₁ : G' =ᵐ[volume] G)
    (e₂ : g' =ᵐ[volume] g) :
    ∫⁻ x, ‖G' x‖ₑ ≤ (C.toNNReal : ℝ≥0∞) * ∫⁻ x, ‖g' x‖ₑ := by
  have h₁ : ∫⁻ x, ‖G' x‖ₑ = ∫⁻ x, ‖G x‖ₑ :=
    lintegral_congr_ae (by filter_upwards [e₁] with x hx; rw [hx])
  have h₂ : ∫⁻ x, ‖g' x‖ₑ = ∫⁻ x, ‖g x‖ₑ :=
    lintegral_congr_ae (by filter_upwards [e₂] with x hx; rw [hx])
  rw [h₁, h₂, lint_eq hG, lint_eq hg]
  change _ ≤ ENNReal.ofReal C * _
  rw [← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hb

/-! ## Bridges: maximal functions, bands, gradient norms -/

theorem avg_eq (r : ℝ) (hr : 0 < r) (L : ℝ≥0∞) :
    ENNReal.ofReal (1 / (Real.pi * r ^ 2)) * L = L / ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [ENNReal.div_eq_inv_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]

theorem maxA (f : P2 → ℝ) : ReaderA.maxFn f = OAI.CenteredDiskEndpoint.maximal f := by
  funext x
  exact iSup_congr fun r => iSup_congr fun hr => avg_eq r hr _

theorem maxB (f : P2 → ℝ) : ReaderB.maxFn f = OAI.CenteredDiskEndpoint.maximal f := by
  funext x
  simp only [ReaderB.maxFn, OAI.CenteredDiskEndpoint.maximal,
    OAI.CenteredDiskEndpoint.absoluteDiskAverage, iSup_subtype']
  refine iSup_congr fun r => ?_
  rw [avg_eq r.1 r.2]
  simp only [Real.enorm_eq_ofReal_abs]

theorem maxC (f : P2 → ℝ) : ReaderC.Mf f = OAI.CenteredDiskEndpoint.maximal f := by
  funext x
  exact iSup_congr fun r => iSup_congr fun _ => (ENNReal.div_eq_inv_mul).symm

theorem maxRealA (f : P2 → ℝ) :
    ReaderA.maxFnReal f = OAI.CenteredDiskEndpoint.maximalReal f := by
  funext x; simp only [ReaderA.maxFnReal, OAI.CenteredDiskEndpoint.maximalReal, maxA]

/-- `∫⁻_K Mf < ∞` on compacts, from the frozen a.e. finiteness and local integrability. -/
theorem lint_compact_lt_top {f : P2 → ℝ}
    (hfin : ∀ᵐ x ∂volume, OAI.CenteredDiskEndpoint.maximal f x ≠ ⊤)
    (hloc : LocallyIntegrable (OAI.CenteredDiskEndpoint.maximalReal f)) {K : Set P2}
    (hK : IsCompact K) : ∫⁻ x in K, OAI.CenteredDiskEndpoint.maximal f x < ⊤ := by
  have h1 : ∫⁻ x in K, OAI.CenteredDiskEndpoint.maximal f x
      = ∫⁻ x in K, ‖OAI.CenteredDiskEndpoint.maximalReal f x‖ₑ :=
    lintegral_congr_ae (ae_restrict_of_ae (by
      filter_upwards [hfin] with x hx
      rw [OAI.CenteredDiskEndpoint.maximalReal, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hx]))
  rw [h1]; exact (hloc.integrableOn_isCompact hK).2

theorem ae_ofReal {f : P2 → ℝ}
    (hfin : ∀ᵐ x ∂volume, OAI.CenteredDiskEndpoint.maximal f x ≠ ⊤) :
    ∀ᵐ x ∂volume, OAI.CenteredDiskEndpoint.maximal f x
      = ENNReal.ofReal (OAI.CenteredDiskEndpoint.maximalReal f x) := by
  filter_upwards [hfin] with x hx
  exact (ENNReal.ofReal_toReal hx).symm

theorem bandA (a b : ℝ) (g : P2 → ℝ) :
    ReaderA.envelope a b g = OAI.SignedDisk.CenteredDiskEndpoint.signedBand g a b := by
  funext x
  simp only [ReaderA.envelope, ReaderA.avg, OAI.SignedDisk.CenteredDiskEndpoint.signedBand,
    OAI.SignedDisk.CenteredDiskEndpoint.diskAverage, one_div_mul_eq_div, Set.image_eq_range]
  rfl

theorem bandB (a b : ℝ) (g : P2 → ℝ) :
    ReaderB.bandSup a b g = OAI.SignedDisk.CenteredDiskEndpoint.signedBand g a b := by
  funext x
  simp only [ReaderB.bandSup, ReaderB.avg, OAI.SignedDisk.CenteredDiskEndpoint.signedBand,
    OAI.SignedDisk.CenteredDiskEndpoint.diskAverage, one_div_mul_eq_div, Set.image_eq_range]
  rfl

theorem bandC (a b : ℝ) (g : P2 → ℝ) :
    ReaderC.band g a b = OAI.SignedDisk.CenteredDiskEndpoint.signedBand g a b := by
  funext x
  simp only [ReaderC.band, ReaderC.avg, OAI.SignedDisk.CenteredDiskEndpoint.signedBand,
    OAI.SignedDisk.CenteredDiskEndpoint.diskAverage, inv_mul_eq_div]

theorem gradNormB (g : Fin 2 → P2 → ℝ) : ReaderB.gradNorm g = fun x => ‖vec g x‖ₑ := by
  funext x; rw [← ofReal_norm, norm_eq_sqrt]; rfl

theorem smoothB (g : P2 → ℝ) : ReaderB.smoothGradNorm g = fun x => ‖gradient g x‖ₑ := by
  funext x; rw [← ofReal_norm, norm_eq_sqrt]; simp only [gradient_apply]; rfl

theorem gradNormC (g : Fin 2 → P2 → ℝ) : ReaderC.gradNorm g = fun x => ‖vec g x‖ := by
  funext x; rw [norm_eq_sqrt]; rfl

theorem gradNormC_comp (G : P2 → P2) : ReaderC.gradNorm (fun i x => G x i) = fun x => ‖G x‖ := by
  funext x; rw [norm_eq_sqrt]; rfl

theorem gradNormC_pdiff (g : P2 → ℝ) :
    ReaderC.gradNorm (fun i => ReaderC.pdiff g i) = fun x => ‖gradient g x‖ := by
  funext x; rw [norm_eq_sqrt]; simp only [gradient_apply]; rfl

theorem wdB (u : P2 → ℝ) (i : Fin 2) (k : P2 → ℝ) : ReaderB.IsWeakDeriv u i k ↔ WD u i k :=
  ⟨fun h φ a b => h φ ⟨a, b⟩, fun h φ hφ => h φ hφ.1 hφ.2⟩

theorem wdC (u : P2 → ℝ) (i : Fin 2) (k : P2 → ℝ) : ReaderC.IsWeakDeriv u k i ↔ WD u i k :=
  Iff.rfl

theorem pow_two_iff {a b : ℝ} (ha : 0 < a) :
    (∃ n : ℕ, b / a = 2 ^ n) ↔ ∃ m : ℕ, b = (2 : ℝ) ^ m * a :=
  ⟨fun ⟨n, hn⟩ => ⟨n, (div_eq_iff ha.ne').1 hn⟩,
    fun ⟨m, hm⟩ => ⟨m, (div_eq_iff ha.ne').2 hm⟩⟩

/-! ## Closures, reader A -/

section Closures

theorem closure_A_reading_diskmax_thm_main : type_of% @ReaderA.reading_diskmax_thm_main := by
  obtain ⟨C, hC0, hC⟩ := OAI.CenteredDiskEndpoint.main_endpoint
  refine ⟨C.toNNReal, fun f hf => ?_⟩
  obtain ⟨hfi, g, ⟨-, -, hgw⟩, hgi⟩ := hf
  obtain ⟨hfin, hloc, -, G, hGi, hGw, hb⟩ := hC f g hfi hgi hgw
  rw [maxRealA, maxA]
  refine ⟨⟨by filter_upwards [hfin] with x hx; exact lt_top_iff_ne_top.2 hx, hloc⟩, ⟨hloc, G, hloc, hGi.locallyIntegrable, hGw⟩, ?_, ?_⟩
  · intro Gf GM hGf hGM
    exact lint_bound hC0 hGi hgi hb (wg_ae_eq hGM.2.1 hGi.locallyIntegrable hGM.2.2 hGw)
      (wg_ae_eq hGf.2.1 hgi.locallyIntegrable hGf.2.2 hgw)
  · exact ⟨G, ⟨hloc, hGi.locallyIntegrable, hGw⟩, hGi⟩

theorem closure_A_reading_diskmax_abstract : type_of% @ReaderA.reading_diskmax_abstract := by
  obtain ⟨C, hC0, hC⟩ := OAI.CenteredDiskEndpoint.main_endpoint
  refine ⟨C.toNNReal, fun f hf => ?_⟩
  obtain ⟨hfi, g, ⟨-, -, hgw⟩, hgi⟩ := hf
  obtain ⟨hfin, hloc, -, G, hGi, hGw, hb⟩ := hC f g hfi hgi hgw
  rw [maxRealA, maxA]
  refine ⟨by filter_upwards [hfin] with x hx; exact lt_top_iff_ne_top.2 hx,
    ⟨hloc, G, hloc, hGi.locallyIntegrable, hGw⟩, G, ⟨hloc, hGi.locallyIntegrable, hGw⟩, hGi,
    fun Gf hGf => ?_⟩
  exact lint_bound hC0 hGi hgi hb Filter.EventuallyEq.rfl
    (wg_ae_eq hGf.2.1 hgi.locallyIntegrable hGf.2.2 hgw)

theorem closure_A_reading_diskmax_prop_finite_band :
    type_of% @ReaderA.reading_diskmax_prop_finite_band := by
  obtain ⟨C, hC0, hC⟩ := OAI.SignedDisk.CenteredDiskEndpoint.main_signed_finite_band
  refine ⟨C.toNNReal, fun g hg hgc a b ha _ hn G hG => ?_⟩
  obtain ⟨m, rfl⟩ := (pow_two_iff ha).1 hn
  obtain ⟨-, G₀, hG₀i, hG₀w, hb⟩ := hC g hg hgc a ha m
  rw [bandA] at hG
  exact lint_bound hC0 hG₀i (integrable_gradient hg hgc) hb
    (wg_ae_eq hG.2.1 hG₀i.locallyIntegrable hG.2.2 hG₀w) Filter.EventuallyEq.rfl

/-! ## Closures, reader B -/

theorem closure_B_readingMain : type_of% @ReaderB.readingMain := by
  obtain ⟨C, hC0, hC⟩ := OAI.CenteredDiskEndpoint.main_endpoint
  refine ⟨C.toNNReal, fun f hf => ?_⟩
  obtain ⟨hfi, g₀, hg₀i, hg₀w⟩ := hf
  obtain ⟨hfin, hloc, -, G, hGi, hGw, -⟩ :=
    hC f (vec g₀) hfi (integrable_vec hg₀i) ((wg_vec _ _).2 fun i => (wdB _ _ _).1 (hg₀w i))
  have hGw' : ReaderB.IsWeakGrad (OAI.CenteredDiskEndpoint.maximalReal f) fun i x => G x i :=
    fun i => (wdB _ _ _).2 ((wg_iff _ _).1 hGw i)
  rw [maxB]
  refine ⟨fun K hK => lint_compact_lt_top hfin hloc hK, OAI.CenteredDiskEndpoint.maximalReal f,
    ae_ofReal hfin, ⟨hloc, fun i x => G x i, fun i => (integrable_comp hGi i).locallyIntegrable,
    hGw'⟩, ⟨fun i x => G x i, fun i => integrable_comp hGi i, hGw'⟩, ?_⟩
  intro h hh hhw g hgi hgw
  obtain ⟨-, -, -, G', hG'i, hG'w, hb⟩ :=
    hC f (vec g) hfi (integrable_vec hgi) ((wg_vec _ _).2 fun i => (wdB _ _ _).1 (hgw i))
  rw [gradNormB, gradNormB]
  exact lint_bound hC0 hG'i (integrable_vec hgi) hb
    (wg_ae_eq (locInt_vec hh) hG'i.locallyIntegrable
      ((wg_vec _ _).2 fun i => (wdB _ _ _).1 (hhw i)) hG'w) Filter.EventuallyEq.rfl

theorem closure_B_readingAbstract : type_of% @ReaderB.readingAbstract :=
  closure_B_readingMain

theorem closure_B_readingFiniteBand : type_of% @ReaderB.readingFiniteBand := by
  obtain ⟨C, hC0, hC⟩ := OAI.SignedDisk.CenteredDiskEndpoint.main_signed_finite_band
  refine ⟨C.toNNReal, fun g hg a b ha _ hn => ?_⟩
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨-, G₀, hG₀i, hG₀w, hb⟩ := hC g hg.1 hg.2 a ha m
  rw [bandB]
  refine ⟨⟨fun i x => G₀ x i, fun i => (integrable_comp hG₀i i).locallyIntegrable,
    fun i => (wdB _ _ _).2 ((wg_iff _ _).1 hG₀w i)⟩, fun h hh hhw => ?_⟩
  rw [gradNormB, smoothB]
  exact lint_bound hC0 hG₀i (integrable_gradient hg.1 hg.2) hb
    (wg_ae_eq (locInt_vec hh) hG₀i.locallyIntegrable
      ((wg_vec _ _).2 fun i => (wdB _ _ _).1 (hhw i)) hG₀w) Filter.EventuallyEq.rfl

/-! ## Closures, reader C -/

theorem closure_C_reading_thm_main : type_of% @ReaderC.reading_thm_main := by
  obtain ⟨C, -, hC⟩ := OAI.CenteredDiskEndpoint.main_endpoint
  refine ⟨C, fun f hf g hg => ?_⟩
  obtain ⟨hfin, hloc, -, G, hGi, hGw, hb⟩ :=
    hC f (vec g) hf (integrable_vec fun i => (hg i).1) ((wg_vec _ _).2 fun i => (hg i).2)
  rw [maxC]
  refine ⟨fun R => ?_, OAI.CenteredDiskEndpoint.maximalReal f, ae_ofReal hfin, hloc,
    fun i x => G x i, fun i => ⟨(integrable_comp hGi i).locallyIntegrable, (wg_iff _ _).1 hGw i⟩,
    fun i => ⟨integrable_comp hGi i, (wg_iff _ _).1 hGw i⟩, ?_, ?_⟩
  · exact ne_of_lt (lt_of_le_of_lt (lintegral_mono_set Metric.ball_subset_closedBall)
      (lint_compact_lt_top hfin hloc (isCompact_closedBall 0 R)))
  · rw [gradNormC_comp]; exact hGi.norm
  · rw [gradNormC_comp, gradNormC]; exact hb

theorem closure_C_reading_abstract_endpoint : type_of% @ReaderC.reading_abstract_endpoint := by
  obtain ⟨C, hC⟩ := closure_C_reading_thm_main
  refine ⟨C, fun f hf g hg => ?_⟩
  obtain ⟨-, h, hae, -, k, -, hk, -, hb⟩ := hC f hf g hg
  exact ⟨h, hae, k, hk, hb⟩

theorem closure_C_reading_prop_finite_band : type_of% @ReaderC.reading_prop_finite_band := by
  obtain ⟨C, -, hC⟩ := OAI.SignedDisk.CenteredDiskEndpoint.main_signed_finite_band
  refine ⟨C, fun g hg hgc a b ha _ hn => ?_⟩
  obtain ⟨m, rfl⟩ := (pow_two_iff ha).1 hn
  obtain ⟨-, G, hGi, hGw, hb⟩ := hC g hg hgc a ha m
  rw [bandC]
  refine ⟨fun i x => G x i,
    fun i => ⟨(integrable_comp hGi i).locallyIntegrable, (wg_iff _ _).1 hGw i⟩, ?_, ?_⟩
  · rw [gradNormC_comp]; exact hGi.norm
  · rw [gradNormC_comp, gradNormC_pdiff]; exact hb

/-! ## The envelope sentence before `prop:finite-band` (no frozen statement): proved directly -/

theorem ball_integral_translate (g : P2 → ℝ) (x : P2) (t : ℝ) :
    ∫ y in Metric.ball x t, g y = ∫ y in Metric.ball (0 : P2) t, g (x + y) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  rw [← integral_add_left_eq_self (μ := volume) ((Metric.ball x t).indicator g) x]
  congr 1; funext y
  have e₁ : x + y ∈ Metric.ball x t ↔ ‖y‖ < t := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have e₂ : y ∈ Metric.ball (0 : P2) t ↔ ‖y‖ < t := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
  by_cases hy : ‖y‖ < t
  · rw [Set.indicator_of_mem (e₁.2 hy), Set.indicator_of_mem (e₂.2 hy)]
  · rw [Set.indicator_of_notMem (mt e₁.1 hy), Set.indicator_of_notMem (mt e₂.1 hy)]

/-- `|A_t g(x)| ≤ ‖g‖₁ / (π a²)` for `t ≥ a > 0`. -/
theorem avg_le_bound {g : P2 → ℝ} (hgi : Integrable g) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t)
    (x : P2) : ReaderA.avg t g x ≤ (∫ y, |g y|) / (Real.pi * a ^ 2) := by
  have ht0 : 0 < t := ha.trans_le ht
  have hM : 0 ≤ ∫ y, |g y| := integral_nonneg fun _ => abs_nonneg _
  have h1 : (∫ y in Metric.ball x t, g y) ≤ ∫ y, |g y| := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral hgi.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  calc ReaderA.avg t g x = (∫ y in Metric.ball x t, g y) / (Real.pi * t ^ 2) :=
        one_div_mul_eq_div _ _
    _ ≤ (∫ y, |g y|) / (Real.pi * t ^ 2) := by gcongr
    _ ≤ (∫ y, |g y|) / (Real.pi * a ^ 2) := by gcongr

theorem env_bdd {g : P2 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {a b : ℝ}
    (ha : 0 < a) (x : P2) : BddAbove (Set.range fun t : Set.Icc a b => ReaderA.avg t g x) := by
  refine ⟨(∫ y, |g y|) / (Real.pi * a ^ 2), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact avg_le_bound (hg.continuous.integrable_of_hasCompactSupport hgc) ha t.2.1 x

/-- The averages `A_t g`, `t ∈ [a, b]`, are uniformly Lipschitz. -/
theorem avg_lip {g : P2 → ℝ} {L : ℝ≥0} (hL : LipschitzWith L g) {a b t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Icc a b) (x y : P2) :
    ReaderA.avg t g x ≤ ReaderA.avg t g y +
      (1 / (Real.pi * a ^ 2) * (volume (Metric.ball (0 : P2) b)).toReal * L) * dist x y := by
  have ht0 : 0 < t := ha.trans_le ht.1
  have hgi : ∀ z : P2, IntegrableOn (fun w => g (z + w)) (Metric.ball (0 : P2) t) := fun z =>
    ((hL.continuous.comp (continuous_const.add continuous_id)).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : P2) t)).mono_set Metric.ball_subset_closedBall
  have hvol : (volume (Metric.ball (0 : P2) t)).toReal ≤ (volume (Metric.ball (0 : P2) b)).toReal :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball ht.2))
  have h1 : (∫ w in Metric.ball (0 : P2) t, (g (x + w) - g (y + w)))
      ≤ (L * dist x y) * (volume (Metric.ball (0 : P2) t)).toReal := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun w _ => ?_
    rw [← dist_eq_norm]
    calc dist (g (x + w)) (g (y + w)) ≤ L * dist (x + w) (y + w) := hL.dist_le_mul _ _
      _ = L * dist x y := by rw [dist_add_right]
  have key : ReaderA.avg t g x - ReaderA.avg t g y
      ≤ (1 / (Real.pi * a ^ 2) * (volume (Metric.ball (0 : P2) b)).toReal * L) * dist x y := by
    simp only [ReaderA.avg]
    rw [ball_integral_translate g x, ball_integral_translate g y, ← mul_sub,
      ← integral_sub (hgi x) (hgi y)]
    have hinv : 1 / (Real.pi * t ^ 2) ≤ 1 / (Real.pi * a ^ 2) := by
      gcongr; exact ht.1
    have hLd : 0 ≤ (L : ℝ) * dist x y := by positivity
    calc 1 / (Real.pi * t ^ 2) * ∫ w in Metric.ball (0 : P2) t, (g (x + w) - g (y + w))
        ≤ 1 / (Real.pi * t ^ 2) * ((L * dist x y) * (volume (Metric.ball (0 : P2) t)).toReal) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / (Real.pi * a ^ 2) * ((L * dist x y) * (volume (Metric.ball (0 : P2) b)).toReal) :=
          mul_le_mul hinv (mul_le_mul_of_nonneg_left hvol hLd) (by positivity) (by positivity)
      _ = _ := by ring
  linarith

theorem env_lip {g : P2 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : ∃ K : ℝ≥0, LipschitzWith K (ReaderA.envelope a b g) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  refine ⟨_, LipschitzWith.of_le_add_mul'
    (1 / (Real.pi * a ^ 2) * (volume (Metric.ball (0 : P2) b)).toReal * L) fun x y => ?_⟩
  unfold ReaderA.envelope
  refine ciSup_le fun t => (avg_lip hL ha t.2 x y).trans ?_
  linarith [le_ciSup (env_bdd hg hgc ha y) t]

theorem env_supp {g : P2 → ℝ} (hgc : HasCompactSupport g) {a b : ℝ} (hab : a ≤ b) :
    HasCompactSupport (ReaderA.envelope a b g) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : P2)).1 hgc.isCompact.isBounded
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : P2) (R + b)) fun x hx => ?_
  have h0 : ∀ t : Set.Icc a b, ReaderA.avg t g x = 0 := fun t => by
    simp only [ReaderA.avg]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_, mul_zero]
    apply image_eq_zero_of_notMem_tsupport
    intro hyt
    have h1 : dist y 0 ≤ R := Metric.mem_closedBall.1 (hR hyt)
    have h2 : dist y x < t := Metric.mem_ball.1 hy
    have h3 : ¬ dist x 0 ≤ R + b := fun h => hx (Metric.mem_closedBall.2 h)
    have h4 : dist x 0 ≤ dist x y + dist y 0 := dist_triangle _ _ _
    rw [dist_comm] at h2
    linarith [t.2.2]
  simp only [ReaderA.envelope, h0, ciSup_const]

theorem closure_A_reading_diskmax_envelope_regular :
    type_of% @ReaderA.reading_diskmax_envelope_regular :=
  fun g hg hgc a b ha hab => ⟨env_bdd hg hgc ha, env_supp hgc hab, env_lip hg hgc ha hab⟩

theorem bandB_eq_A (a b : ℝ) (g : P2 → ℝ) : ReaderB.bandSup a b g = ReaderA.envelope a b g := by
  rw [bandA, bandB]

theorem closure_B_readingBandLipschitz : type_of% @ReaderB.readingBandLipschitz :=
  fun _ hg _ _ ha hab => by
    rw [bandB_eq_A]; exact ⟨env_supp hg.2 hab, env_lip hg.1 hg.2 ha hab⟩

/-! ## Reader B's remark (no frozen statement), proved modulo one named fact -/

/-- Missing fact (named): `x ↦ (‖x‖ + 2)⁻²` is not integrable on the plane (it decays like
`|x|⁻²`, the borderline exponent in dimension 2; Mathlib has only the convergent direction
`integrable_one_add_norm` for exponents `> 2`). -/
def NormInvSqDiverges : Prop :=
  ∫⁻ x : P2, ENNReal.ofReal (1 / (‖x‖ + 2) ^ 2) = ⊤

/-- The bump function equal to `1` on the unit disk and supported in the disk of radius `2`. -/
noncomputable def bump : ContDiffBump (0 : P2) := ⟨1, 2, one_pos, one_lt_two⟩

theorem closure_B_readingNotGloballyIntegrable_of (H : NormInvSqDiverges) :
    type_of% @ReaderB.readingNotGloballyIntegrable := by
  set b := bump
  have hb1 : ∀ y ∈ Metric.ball (0 : P2) 1, b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  refine ⟨b, ⟨b.contDiff (n := ⊤), b.hasCompactSupport⟩, fun x => b.nonneg, fun h => ?_, ?_⟩
  · have h0 := congrFun h 0
    rw [hb1 0 (Metric.mem_ball_self one_pos)] at h0
    exact one_ne_zero h0
  · have hlow : ∀ x : P2, ENNReal.ofReal (1 / Real.pi) * volume (Metric.ball (0 : P2) 1) *
        ENNReal.ofReal (1 / (‖x‖ + 2) ^ 2) ≤ ReaderB.maxFn b x := by
      intro x
      have hr : 0 < ‖x‖ + 2 := by positivity
      unfold ReaderB.maxFn
      refine le_iSup_of_le (⟨‖x‖ + 2, hr⟩ : {r : ℝ // 0 < r}) ?_
      have hsub : Metric.ball (0 : P2) 1 ⊆ Metric.ball x (‖x‖ + 2) := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        have h1 : dist y x ≤ dist y 0 + dist 0 x := dist_triangle _ _ _
        rw [dist_zero_left] at h1
        linarith
      have hI : volume (Metric.ball (0 : P2) 1) ≤ ∫⁻ y in Metric.ball x (‖x‖ + 2), ‖b y‖ₑ := by
        calc volume (Metric.ball (0 : P2) 1) = ∫⁻ _ in Metric.ball (0 : P2) 1, (1 : ℝ≥0∞) :=
              (setLIntegral_one _).symm
          _ ≤ ∫⁻ y in Metric.ball (0 : P2) 1, ‖b y‖ₑ :=
              setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => by
                rw [hb1 y hy]; simp
          _ ≤ _ := lintegral_mono_set hsub
      calc ENNReal.ofReal (1 / Real.pi) * volume (Metric.ball (0 : P2) 1) *
            ENNReal.ofReal (1 / (‖x‖ + 2) ^ 2)
          = ENNReal.ofReal (1 / (Real.pi * (‖x‖ + 2) ^ 2)) * volume (Metric.ball (0 : P2) 1) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), one_div_mul_one_div]
        _ ≤ _ := by gcongr
    have hle := lintegral_mono (μ := volume) hlow
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne),
      H, ENNReal.mul_top (mul_ne_zero (by simp [Real.pi_pos])
        (Metric.measure_ball_pos volume (0 : P2) one_pos).ne')] at hle
    exact top_le_iff.1 hle

end Closures

/-! ## Audit of the frozen statements -/

section Audit

/-- `maximal f` depends only on the a.e. class of `f` (pointwise, at every `x`). -/
theorem audit_maximal_congr_ae {f f' : P2 → ℝ} (h : f =ᵐ[volume] f') :
    OAI.CenteredDiskEndpoint.maximal f = OAI.CenteredDiskEndpoint.maximal f' := by
  funext x
  refine iSup_congr fun r => iSup_congr fun _ => ?_
  simp only [OAI.CenteredDiskEndpoint.absoluteDiskAverage]
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [h] with y hy; rw [hy]))

/-- The right-hand side `gradientNorm g` of the frozen endpoint bound does not depend on the
choice of the (locally integrable) weak gradient `g`. -/
theorem audit_gradientNorm_indep {f : P2 → ℝ} {g g' : P2 → P2} (hg : LocallyIntegrable g)
    (hg' : LocallyIntegrable g') (h : OAI.CenteredDiskEndpoint.HasWeakGradient f g)
    (h' : OAI.CenteredDiskEndpoint.HasWeakGradient f g') :
    OAI.CenteredDiskEndpoint.gradientNorm g = OAI.CenteredDiskEndpoint.gradientNorm g' :=
  integral_congr_ae (by filter_upwards [wg_ae_eq hg hg' h h'] with x hx; rw [hx])

/-- The Bochner integrals in `HasWeakGradient` are genuine (integrable integrands) as soon as
`u` and `G` are locally integrable, which every use in both frozen statements guarantees
(`Integrable f`, `Integrable g` in the hypothesis; `LocallyIntegrable (maximalReal f)`,
`LocallyIntegrable (signedBand …)`, `Integrable G` in the conclusions). -/
theorem audit_integrands {u : P2 → ℝ} {G : P2 → P2} (hu : LocallyIntegrable u)
    (hG : LocallyIntegrable G) {φ : P2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i : Fin 2) :
    Integrable (fun x => u x * OAI.CenteredDiskEndpoint.testPartial φ i x) ∧
      Integrable (fun x => G x i * φ x) := by
  have hc : Continuous (OAI.CenteredDiskEndpoint.testPartial φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (OAI.CenteredDiskEndpoint.testPartial φ i) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : P2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
  exact ⟨hu.integrable_smul_right_of_hasCompactSupport hc hs,
    (locInt_comp hG i).integrable_smul_right_of_hasCompactSupport hφ.continuous hφc⟩

/-- The frozen `signedBand` is the `sSup` of a nonempty set bounded above (no junk) for every
smooth compactly supported `f`, `a > 0`, `m : ℕ`: it is the least upper bound of the averages. -/
theorem audit_signedBand_isLUB {f : P2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) (m : ℕ) (x : P2) :
    IsLUB ((fun r => OAI.SignedDisk.CenteredDiskEndpoint.diskAverage f x r) ''
        Set.Icc a ((2 : ℝ) ^ m * a))
      (OAI.SignedDisk.CenteredDiskEndpoint.signedBand f a ((2 : ℝ) ^ m * a) x) := by
  have hab : a ≤ (2 : ℝ) ^ m * a :=
    le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  refine isLUB_csSup ⟨_, a, ⟨le_rfl, hab⟩, rfl⟩ ⟨(∫ y, |f y|) / (Real.pi * a ^ 2), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (one_div_mul_eq_div _ _).symm.trans_le
    (avg_le_bound (hf.continuous.integrable_of_hasCompactSupport hfc) ha hr.1 x)

theorem audit_maximal_zero : OAI.CenteredDiskEndpoint.maximal 0 = 0 := by
  funext x
  simp [OAI.CenteredDiskEndpoint.maximal, OAI.CenteredDiskEndpoint.absoluteDiskAverage]

theorem audit_maximalReal_zero : OAI.CenteredDiskEndpoint.maximalReal 0 = 0 := by
  funext x; simp [OAI.CenteredDiskEndpoint.maximalReal, audit_maximal_zero]

theorem audit_wg_zero : WG 0 0 := fun φ _ _ i => by simp

/-- Non-vacuity of the frozen endpoint conclusion: at `f = 0` (with `g = 0`) every conjunct of
the frozen conclusion holds, with `G = 0`, for any `C ≥ 0`. -/
theorem audit_endpoint_zero (C : ℝ) (hC : 0 ≤ C) :
    (∀ᵐ x ∂volume, OAI.CenteredDiskEndpoint.maximal 0 x ≠ ⊤) ∧
      LocallyIntegrable (OAI.CenteredDiskEndpoint.maximalReal 0) ∧
      OAI.CenteredDiskEndpoint.InW11Loc (OAI.CenteredDiskEndpoint.maximalReal 0) ∧
      ∃ G : P2 → P2, Integrable G ∧
        OAI.CenteredDiskEndpoint.HasWeakGradient (OAI.CenteredDiskEndpoint.maximalReal 0) G ∧
        OAI.CenteredDiskEndpoint.gradientNorm G ≤ C * OAI.CenteredDiskEndpoint.gradientNorm 0 := by
  rw [audit_maximalReal_zero, audit_maximal_zero]
  refine ⟨Filter.Eventually.of_forall fun _ => ENNReal.zero_ne_top,
    locallyIntegrable_zero, ⟨locallyIntegrable_zero, 0, locallyIntegrable_zero, audit_wg_zero⟩,
    0, integrable_zero _ _ _, audit_wg_zero, ?_⟩
  simp [OAI.CenteredDiskEndpoint.gradientNorm]

/-- Non-vacuity of the frozen hypothesis beyond `f = 0`: every `C_c^∞` function `f` satisfies
`Integrable f`, `Integrable (gradient f)` and `HasWeakGradient f (gradient f)` (integration by
parts), so the frozen endpoint theorem applies to all of `C_c^∞(ℝ²)`. -/
theorem audit_smooth_hypothesis {f : P2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable f ∧ Integrable (gradient f) ∧
      OAI.CenteredDiskEndpoint.HasWeakGradient f (gradient f) := by
  refine ⟨hf.continuous.integrable_of_hasCompactSupport hfc, integrable_gradient hf hfc,
    fun φ hφ hφc i => ?_⟩
  have hdf : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  simp only [gradient_apply]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdf.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hf.continuous.mul hdφ).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hφ.differentiable (by simp)) x)

/-- Non-vacuity of the frozen finite-band conclusion at `f = 0`. -/
theorem audit_signedBand_zero (a b : ℝ) (hab : a ≤ b) :
    OAI.SignedDisk.CenteredDiskEndpoint.signedBand 0 a b = 0 := by
  funext x
  have h0 : (fun r => OAI.SignedDisk.CenteredDiskEndpoint.diskAverage 0 x r) = fun _ => 0 := by
    funext r; simp [OAI.SignedDisk.CenteredDiskEndpoint.diskAverage]
  simp only [OAI.SignedDisk.CenteredDiskEndpoint.signedBand, h0,
    (Set.nonempty_Icc.2 hab).image_const, csSup_singleton, Pi.zero_apply]

/-- `b = 2^m a` (`m : ℕ`) is exactly "`b / a` a power of two, including one" (`pow_two_iff`). -/
theorem audit_band_exponent {a b : ℝ} (ha : 0 < a) :
    (∃ n : ℕ, b / a = 2 ^ n) ↔ ∃ m : ℕ, b = (2 : ℝ) ^ m * a := pow_two_iff ha

end Audit

/-! ## Degenerate elaboration of reader C's BV readings (`univ` auto-bound) -/

/-- Reader C's `tvOn` on the empty set is `0` for every `f`: the BV readings of reader C, which
elaborate (under `autoImplicit true`) with `univ` an arbitrary implicit set, are thereby also
asserted at `univ = ∅`, where their total-variation hypotheses are void. -/
theorem readerC_tvOn_empty (f : P2 → ℝ) : ReaderC.tvOn ∅ f = 0 := by
  refine le_antisymm (iSup_le fun φ => iSup_le fun hφ => iSup_le fun _ => ?_) bot_le
  have h0 : ∀ i, φ i = 0 := fun i => by
    funext x
    by_contra hx
    have := (hφ i).2.2 (subset_tsupport _ hx)
    simp at this
  simp [h0, ReaderC.pdiff]

end DiskmaxClosure

#print axioms DiskmaxClosure.closure_A_reading_diskmax_thm_main
#print axioms DiskmaxClosure.closure_A_reading_diskmax_envelope_regular
#print axioms DiskmaxClosure.closure_A_reading_diskmax_prop_finite_band
#print axioms DiskmaxClosure.closure_A_reading_diskmax_abstract
#print axioms DiskmaxClosure.closure_B_readingMain
#print axioms DiskmaxClosure.closure_B_readingAbstract
#print axioms DiskmaxClosure.closure_B_readingNotGloballyIntegrable_of
#print axioms DiskmaxClosure.closure_B_readingBandLipschitz
#print axioms DiskmaxClosure.closure_B_readingFiniteBand
#print axioms DiskmaxClosure.closure_C_reading_thm_main
#print axioms DiskmaxClosure.closure_C_reading_prop_finite_band
#print axioms DiskmaxClosure.closure_C_reading_abstract_endpoint
#print axioms DiskmaxClosure.audit_maximal_congr_ae
#print axioms DiskmaxClosure.audit_gradientNorm_indep
#print axioms DiskmaxClosure.audit_integrands
#print axioms DiskmaxClosure.audit_signedBand_isLUB
#print axioms DiskmaxClosure.audit_endpoint_zero
#print axioms DiskmaxClosure.audit_smooth_hypothesis
#print axioms DiskmaxClosure.audit_signedBand_zero
#print axioms DiskmaxClosure.audit_band_exponent
#print axioms DiskmaxClosure.readerC_tvOn_empty
#print axioms DiskmaxClosure.wg_ae_eq
