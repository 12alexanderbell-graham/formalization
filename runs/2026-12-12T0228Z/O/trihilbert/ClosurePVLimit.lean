import Readings.trihilbert
import ComparatorChallenges.TriangularHilbert
import Closure.TriHilbert
import Closure.TriHilbertPVDense

/-! # Target O, family O90: almost-everywhere existence of the joint principal value (run 2026-12-12T0228Z)

Steps (a), (c) of the plan in `runs/2026-12-12T0228Z/adjudication/O90.md` (Note 1), from the frozen
`main_estimate` (taken as a hypothesis `MainEstimate`). For `F, G ∈ L³` and almost every `z`, the truncations
`T F G e z = ReaderA.Btrunc e.1 e.2 F G z` are Cauchy along `L = 𝓝[>] 0 ×ˢ atTop`, hence convergent
(`ae_tendsto`).

Proof (Banach principle). Take `C¹` compactly supported `F_k, G_k` with `‖F − F_k‖₃, ‖G − G_k‖₃ ≤ 1/(k+1)`
(Mathlib's `MemLp.exist_eLpNorm_sub_le`). At a point where `(F,G)`, `(F−F_k,G)`, `(F,G−G_k)`, `(F−F_k,G−G_k)`
are frozen good points (a.e., by `main_estimate`), bilinearity gives
`T(F,G) − T(F_k,G_k) = T(F−F_k,G) + T(F,G−G_k) − T(F−F_k,G−G_k)` for every `0 < ε < R` (`T_lin`), each term
bounded by the corresponding frozen maximal function. `T(F_k,G_k)` converges at every point
(`Closure.TriHilbertPVDense.pv_dense`). So the set where the oscillation exceeds `δ` lies, for every `k`, in a null set
union three sets `{maximal ≥ δ/12}`, whose measures are at most `(C‖·‖₃‖·‖₃)^{3/2} / (δ/12)^{3/2} → 0`
(Chebyshev, `cheb`). -/

open OAI.TriangularHilbert MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TargetO.TriHilbertPVLimit

/-- The joint filter `ε ↓ 0, R ↑ ∞` on pairs `(ε, R)`. -/
abbrev L : Filter (ℝ × ℝ) := 𝓝[>] (0 : ℝ) ×ˢ atTop

/-- Reader A's hard truncation, indexed by the pair `e = (ε, R)`. -/
noncomputable def T (F G : Plane → ℂ) (e : ℝ × ℝ) (z : Plane) : ℂ := ReaderA.Btrunc e.1 e.2 F G z

theorem eventually_good : ∀ᶠ e : ℝ × ℝ in L, 0 < e.1 ∧ e.1 < e.2 := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one))
  have h2 : ∀ᶠ R : ℝ in atTop, 1 < R := eventually_gt_atTop 1
  filter_upwards [h1.prod_mk h2] with e he
  exact ⟨he.1.1, he.1.2.trans he.2⟩

theorem enorm_T_le {F G : Plane → ℂ} {e : ℝ × ℝ} (he : 0 < e.1 ∧ e.1 < e.2) (z : Plane) :
    ‖T F G e z‖ₑ ≤ TargetO.TriHilbert.S F G z := by
  unfold TargetO.TriHilbert.S
  refine le_iSup_of_le (⟨e.1, e.2, he.1, he.2⟩ : Endpoints) ?_
  rw [ofReal_norm_eq_enorm]
  exact le_rfl

/-- Bilinearity of the truncation at a point where the four integrands are integrable. -/
theorem T_lin {F G F' G' : Plane → ℂ} {e : ℝ × ℝ} {z : Plane}
    (hd : IntegrableOn (integrand F G z) (annulus e.1 e.2))
    (ha : IntegrableOn (integrand (F - F') G z) (annulus e.1 e.2))
    (hb : IntegrableOn (integrand F (G - G') z) (annulus e.1 e.2))
    (hc : IntegrableOn (integrand (F - F') (G - G') z) (annulus e.1 e.2)) :
    T F G e z - T F' G' e z = T (F - F') G e z + T F (G - G') e z - T (F - F') (G - G') e z := by
  have h' : T F' G' e z = T F G e z - T (F - F') G e z - T F (G - G') e z + T (F - F') (G - G') e z := by
    calc T F' G' e z = ∫ t in annulus e.1 e.2, (integrand F G z t - integrand (F - F') G z t -
          integrand F (G - G') z t + integrand (F - F') (G - G') z t) := by
          show ∫ t in annulus e.1 e.2, integrand F' G' z t = _
          congr 1
          funext t
          simp only [integrand, Pi.sub_apply]
          ring
      _ = _ := by
          rw [integral_add ?_ hc, integral_sub ?_ hb, integral_sub hd ha]
          all_goals first | rfl | exact hd.sub ha | exact (hd.sub ha).sub hb
  rw [h']
  ring

/-- Chebyshev for a function whose `L^{3/2}` quasi-norm (written out) is at most `X`. -/
theorem cheb {f : Plane → ℝ≥0∞} (hf : AEMeasurable f volume) {X : ℝ≥0∞}
    (hX : (∫⁻ z, f z ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ X) {δ : ℝ≥0∞} (hδ0 : δ ≠ 0) (hδt : δ ≠ ⊤) :
    volume {z | δ ≤ f z} ≤ X ^ ((3 : ℝ) / 2) / δ ^ ((3 : ℝ) / 2) := by
  have hI : ∫⁻ z, f z ^ ((3 : ℝ) / 2) ≤ X ^ ((3 : ℝ) / 2) := by
    have := ENNReal.rpow_le_rpow hX (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, ENNReal.rpow_one] at this
  have h0 : δ ^ ((3 : ℝ) / 2) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hδ0) hδt).ne'
  have ht : δ ^ ((3 : ℝ) / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hδt
  calc volume {z | δ ≤ f z} ≤ volume {z | δ ^ ((3 : ℝ) / 2) ≤ f z ^ ((3 : ℝ) / 2)} :=
        measure_mono fun z (hz : δ ≤ f z) => ENNReal.rpow_le_rpow hz (by norm_num)
    _ ≤ (∫⁻ z, f z ^ ((3 : ℝ) / 2)) / δ ^ ((3 : ℝ) / 2) :=
        meas_ge_le_lintegral_div (hf.pow_const _) h0 ht
    _ ≤ X ^ ((3 : ℝ) / 2) / δ ^ ((3 : ℝ) / 2) := ENNReal.div_le_div_right hI _

theorem tend_aux {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) {c d : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ 0) :
    Tendsto (fun k => (c * u k) ^ ((3 : ℝ) / 2) / d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => c * u k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hu (Or.inr hc)
  have h2 : Tendsto (fun k => (c * u k) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := (3 : ℝ) / 2)).tendsto 0).comp h1
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
  simpa using ENNReal.Tendsto.div_const h2 (Or.inr hd)

theorem tend_ofReal : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rwa [ENNReal.ofReal_zero] at this

theorem small {x : ℂ} {m : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (h1 : ‖x‖ₑ ≤ m) (h2 : m < ENNReal.ofReal r) :
    ‖x‖ < r := by
  rw [← ofReal_norm_eq_enorm] at h1
  exact (ENNReal.ofReal_lt_ofReal_iff hr).1 (h1.trans_lt h2)

/-- At a point good for the four pairs, where the three error maximal functions are below `δ/12`, every
truncation of `(F,G)` is within `δ/4` of that of `(F',G')`. -/
theorem decomp {F G F' G' : Plane → ℂ} {z : Plane} {δ : ℝ} (hδ : 0 < δ)
    (g0 : GoodPoint F G z) (g1 : GoodPoint (F - F') G z) (g2 : GoodPoint F (G - G') z)
    (g3 : GoodPoint (F - F') (G - G') z)
    (m1 : maximal (F - F') G z < ENNReal.ofReal (δ / 12))
    (m2 : maximal F (G - G') z < ENNReal.ofReal (δ / 12))
    (m3 : maximal (F - F') (G - G') z < ENNReal.ofReal (δ / 12))
    {e : ℝ × ℝ} (he : 0 < e.1 ∧ e.1 < e.2) :
    ‖T F G e z - T F' G' e z‖ < δ / 4 := by
  rw [T_lin (TargetO.TriHilbert.good_int g0 he.1 he.2) (TargetO.TriHilbert.good_int g1 he.1 he.2)
    (TargetO.TriHilbert.good_int g2 he.1 he.2) (TargetO.TriHilbert.good_int g3 he.1 he.2)]
  have hr : 0 < δ / 12 := by positivity
  have k1 := small hr (enorm_T_le he z) (by rw [← TargetO.TriHilbert.maximal_eq g1]; exact m1)
  have k2 := small hr (enorm_T_le he z) (by rw [← TargetO.TriHilbert.maximal_eq g2]; exact m2)
  have k3 := small hr (enorm_T_le he z) (by rw [← TargetO.TriHilbert.maximal_eq g3]; exact m3)
  calc ‖T (F - F') G e z + T F (G - G') e z - T (F - F') (G - G') e z‖
      ≤ ‖T (F - F') G e z‖ + ‖T F (G - G') e z‖ + ‖T (F - F') (G - G') e z‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < δ / 12 + δ / 12 + δ / 12 := by gcongr
    _ = δ / 4 := by ring

/-- `C¹` compactly supported approximants in `L³`. -/
theorem approx {F : Plane → ℂ} (hF : MemLp F 3 volume) (k : ℕ) :
    ∃ F' : Plane → ℂ, ContDiff ℝ 1 F' ∧ HasCompactSupport F' ∧
      eLpNorm (F - F') 3 volume ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  obtain ⟨F', h1, h2, h3⟩ := hF.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨F', h2.of_le (by exact_mod_cast le_top), h1, h3⟩

/-- **Step (c)**: for `F, G ∈ L³` and `δ > 0`, almost every point has oscillation `< δ` along `L`. -/
theorem ae_cauchy (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ z, ∀ᶠ p in L ×ˢ L, dist (T F G p.1 z) (T F G p.2 z) < δ := by
  obtain ⟨C, hC⟩ := hM
  choose Fk hFd hFc hFn using approx hF
  choose Gk hGd hGc hGn using approx hG
  have mF : ∀ k, MemLp (Fk k) 3 volume := fun k => (hFd k).continuous.memLp_of_hasCompactSupport (hFc k)
  have mG : ∀ k, MemLp (Gk k) 3 volume := fun k => (hGd k).continuous.memLp_of_hasCompactSupport (hGc k)
  have mF' : ∀ k, MemLp (F - Fk k) 3 volume := fun k => hF.sub (mF k)
  have mG' : ∀ k, MemLp (G - Gk k) 3 volume := fun k => hG.sub (mG k)
  set c : ℝ≥0∞ := ENNReal.ofReal (δ / 12)
  have hc0 : c ≠ 0 := by
    have : 0 < δ / 12 := by positivity
    exact (ENNReal.ofReal_pos.2 this).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set d : ℝ≥0∞ := c ^ ((3 : ℝ) / 2)
  have hd0 : d ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
  set Bad := {z | ¬ ∀ᶠ p in L ×ˢ L, dist (T F G p.1 z) (T F G p.2 z) < δ}
  set N := fun k : ℕ => {z | ¬ (GoodPoint F G z ∧ GoodPoint (F - Fk k) G z ∧ GoodPoint F (G - Gk k) z ∧
    GoodPoint (F - Fk k) (G - Gk k) z)}
  have hN : ∀ k, volume (N k) = 0 := by
    intro k
    apply ae_iff.1
    filter_upwards [(hC F G hF hG).1, (hC _ _ (mF' k) hG).1, (hC _ _ hF (mG' k)).1,
      (hC _ _ (mF' k) (mG' k)).1] with z h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  have hsub : ∀ k, Bad ⊆ N k ∪ {z | c ≤ maximal (F - Fk k) G z} ∪ {z | c ≤ maximal F (G - Gk k) z} ∪
      {z | c ≤ maximal (F - Fk k) (G - Gk k) z} := by
    intro k z hz
    by_contra hcon
    simp only [mem_union, not_or, mem_setOf_eq, not_le, N, not_not] at hcon
    obtain ⟨⟨⟨⟨g0, g1, g2, g3⟩, m1⟩, m2⟩, m3⟩ := hcon
    apply hz
    obtain ⟨l, hl⟩ := TargetO.TriHilbertPVDense.pv_dense (Fk k) (Gk k) (hFd k) (hFc k) (hGd k) (hGc k) z
    have hcau : ∀ᶠ p in L ×ˢ L, dist (T (Fk k) (Gk k) p.1 z) (T (Fk k) (Gk k) p.2 z) < δ / 2 :=
      (cauchy_map_iff.1 hl.cauchy_map).2 (Metric.dist_mem_uniformity (half_pos hδ))
    filter_upwards [hcau, eventually_good.prod_mk eventually_good] with p hp hg
    have h1 := decomp hδ g0 g1 g2 g3 m1 m2 m3 hg.1
    have h2 := decomp hδ g0 g1 g2 g3 m1 m2 m3 hg.2
    calc dist (T F G p.1 z) (T F G p.2 z)
        ≤ dist (T F G p.1 z) (T (Fk k) (Gk k) p.1 z) +
            dist (T (Fk k) (Gk k) p.1 z) (T (Fk k) (Gk k) p.2 z) +
            dist (T (Fk k) (Gk k) p.2 z) (T F G p.2 z) := dist_triangle4 _ _ _ _
      _ < δ / 4 + δ / 2 + δ / 4 := by
          have e1 : dist (T F G p.1 z) (T (Fk k) (Gk k) p.1 z) < δ / 4 := by rw [dist_eq_norm]; exact h1
          have e2 : dist (T (Fk k) (Gk k) p.2 z) (T F G p.2 z) < δ / 4 := by
            rw [dist_comm, dist_eq_norm]; exact h2
          linarith
      _ = δ := by ring
  -- the three measures
  have cb : ∀ (H K : Plane → ℂ), MemLp H 3 volume → MemLp K 3 volume →
      volume {z | c ≤ maximal H K z} ≤
        ((C : ℝ≥0∞) * (eLpNorm H 3 volume * eLpNorm K 3 volume)) ^ ((3 : ℝ) / 2) / d := by
    intro H K hH hK
    exact cheb (hC H K hH hK).2.1 ((hC H K hH hK).2.2.trans_eq (mul_assoc _ _ _)) hc0 hct
  have tF : Tendsto (fun k => eLpNorm (F - Fk k) 3 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend_ofReal (fun _ => bot_le) hFn
  have tG : Tendsto (fun k => eLpNorm (G - Gk k) 3 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend_ofReal (fun _ => bot_le) hGn
  have u1 : Tendsto (fun k => eLpNorm (F - Fk k) 3 volume * eLpNorm G 3 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const tF (Or.inr hG.eLpNorm_lt_top.ne)
  have u2 : Tendsto (fun k => eLpNorm F 3 volume * eLpNorm (G - Gk k) 3 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul tG (Or.inr hF.eLpNorm_lt_top.ne)
  have u3 : Tendsto (fun k => eLpNorm (F - Fk k) 3 volume * eLpNorm (G - Gk k) 3 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul tF (Or.inr ENNReal.zero_ne_top) tG (Or.inr ENNReal.zero_ne_top)
  have hlim := ((tend_aux u1 (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top hd0).add (tend_aux u2 (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top hd0)).add
    (tend_aux u3 (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top hd0)
  simp only [add_zero] at hlim
  have hle : ∀ k, volume Bad ≤
      ((C : ℝ≥0∞) * (eLpNorm (F - Fk k) 3 volume * eLpNorm G 3 volume)) ^ ((3 : ℝ) / 2) / d +
      ((C : ℝ≥0∞) * (eLpNorm F 3 volume * eLpNorm (G - Gk k) 3 volume)) ^ ((3 : ℝ) / 2) / d +
      ((C : ℝ≥0∞) * (eLpNorm (F - Fk k) 3 volume * eLpNorm (G - Gk k) 3 volume)) ^ ((3 : ℝ) / 2) / d := by
    intro k
    refine (measure_mono (hsub k)).trans ?_
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (le_of_eq (hN k)) le_rfl)) le_rfl)) le_rfl) |>.trans ?_
    rw [zero_add]
    gcongr
    · exact cb _ _ (mF' k) hG
    · exact cb _ _ hF (mG' k)
    · exact cb _ _ (mF' k) (mG' k)
  have h0 : volume Bad = 0 := le_antisymm (ge_of_tendsto' hlim hle) bot_le
  exact ae_iff.2 (by simpa [Bad] using h0)

/-- **Joint limit almost everywhere** for `F, G ∈ L³`. -/
theorem ae_tendsto (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∀ᵐ z, ∃ x : ℂ, Tendsto (fun e => T F G e z) L (𝓝 x) := by
  have h : ∀ᵐ z, ∀ n : ℕ, ∀ᶠ p in L ×ˢ L, dist (T F G p.1 z) (T F G p.2 z) < 1 / ((n : ℝ) + 1) :=
    ae_all_iff.2 fun n => ae_cauchy hM hF hG (by positivity)
  filter_upwards [h] with z hz
  refine cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨inferInstance, fun s hs => ?_⟩)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine Filter.mem_map.2 ?_
  filter_upwards [hz n] with p hp
  exact hs (hp.trans hn)

end TargetO.TriHilbertPVLimit

#print axioms TargetO.TriHilbertPVLimit.ae_tendsto
