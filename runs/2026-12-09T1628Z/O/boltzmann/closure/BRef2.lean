import Readings.BoltzmannB

/-! Referee check: reader B's `reading_main` is provable with the zero datum, because its
distinctness `¬ (F₁ t =ᵐ[volume] F₂ t)` is a.e. in the torus variable only (equality of whole
velocity profiles), so two solutions that agree a.e. on phase space count as distinct. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BRef2
open ReaderBzB

instance : IsFiniteMeasure σ := by unfold σ; infer_instance
instance : SFinite σ := inferInstance
instance : SFinite (volume : Measure Vel) := inferInstance
instance sf2 : SFinite ((volume : Measure Vel).prod σ) := Measure.prod.instSFinite
instance sf3 : SFinite ((volume : Measure Vel).prod ((volume : Measure Vel).prod σ)) :=
  Measure.prod.instSFinite

open Classical in
/-- The zero density, switched to `1` on the null set `{v = 0}` at the times in `S`. -/
noncomputable def Fz (S : Set ℝ) : Dens := fun t _ v => if t ∈ S ∧ v = 0 then 1 else 0

lemma ae_vel_ne (u : Vel) : ∀ᵐ v : Vel, v ≠ u := by
  simp [ae_iff, measure_singleton]

lemma ae_phase_ne : ∀ᵐ p : Tor × Vel, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_vel_ne 0)

lemma Fz_eq_zero_of_ne (S : Set ℝ) (t : ℝ) (x : Tor) {v : Vel} (hv : v ≠ 0) : Fz S t x v = 0 := by
  simp [Fz, hv]

lemma Fz_nonneg (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : 0 ≤ Fz S t x v := by
  unfold Fz; split_ifs <;> norm_num

lemma vp_add_wp (v w : Vel) (n : Sph) : vp v w n + wp v w n = v + w := by
  simp only [vp, wp]; abel

lemma prod_zero_of_sum_ne (S : Set ℝ) (t : ℝ) (x : Tor) {a b : Vel} (h : a + b ≠ 0) :
    Fz S t x a * Fz S t x b = 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; simp [ha] at h
    simp [Fz_eq_zero_of_ne S t x hb]
  · simp [Fz_eq_zero_of_ne S t x ha]

lemma gain_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : gain (Fz S t x) v = 0 := by
  unfold gain
  have h1 : ∀ᵐ q : Vel × Sph ∂((volume : Measure Vel).prod σ), q.1 ≠ -v :=
    Measure.quasiMeasurePreserving_fst.ae (ae_vel_ne (-v))
  rw [← lintegral_zero (μ := (volume : Measure Vel).prod σ)]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with q hq
  have hs : vp v q.1 q.2 + wp v q.1 q.2 ≠ 0 := by
    rw [vp_add_wp]; intro h; apply hq; rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  have := prod_zero_of_sum_ne S t x hs
  rw [← ENNReal.ofReal_mul (Fz_nonneg _ _ _ _), this]
  simp

lemma nu_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : nu (Fz S t x) v = 0 := by
  unfold nu
  have : (∫⁻ w : Vel, ENNReal.ofReal (‖v - w‖ * Fz S t x w)) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure Vel))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_vel_ne 0] with w hw
    simp [Fz_eq_zero_of_ne S t x hw]
  rw [this, mul_zero]

lemma Qp_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : Qp (Fz S) t x v = 0 := gain_Fz S t x v

lemma Qm_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : Qm (Fz S) t x v = 0 := by
  simp [Qm, nu_Fz]

lemma Qr_Fz (S : Set ℝ) (t : ℝ) (x : Tor) (v : Vel) : Qr (Fz S) t x v = 0 := by
  simp [Qr, Qp_Fz, Qm_Fz]

lemma Dis_Fz (S : Set ℝ) (t : ℝ) : Dis (Fz S t) = 0 := by
  unfold Dis
  have h2 : ∀ᵐ r : Vel × (Vel × Sph) ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod σ)),
      r.2.1 ≠ -r.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun v =>
      Measure.quasiMeasurePreserving_fst.ae (ae_vel_ne (-v)))
    exact (measurableSet_eq_fun measurable_snd.fst measurable_fst.neg).compl
  have h3 : ∀ᵐ z : Tor × (Vel × (Vel × Sph)) ∂((volume : Measure Tor).prod
      ((volume : Measure Vel).prod ((volume : Measure Vel).prod σ))), z.2.2.1 ≠ -z.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae h2
  have : (∫⁻ z : Tor × Vel × Vel × Sph,
      ENNReal.ofReal |aa z.2.1 z.2.2.1 z.2.2.2| *
        dd (Fz S t z.1 (vp z.2.1 z.2.2.1 z.2.2.2) * Fz S t z.1 (wp z.2.1 z.2.2.1 z.2.2.2))
           (Fz S t z.1 z.2.1 * Fz S t z.1 z.2.2.1)
      ∂((volume : Measure Tor).prod ((volume : Measure Vel).prod
        ((volume : Measure Vel).prod σ)))) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure Tor).prod ((volume : Measure Vel).prod
        ((volume : Measure Vel).prod σ)))]
    refine lintegral_congr_ae ?_
    filter_upwards [h3] with z hz
    have hs : z.2.1 + z.2.2.1 ≠ 0 := by
      intro h; apply hz; rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have hs' : vp z.2.1 z.2.2.1 z.2.2.2 + wp z.2.1 z.2.2.1 z.2.2.2 ≠ 0 := by
      rw [vp_add_wp]; exact hs
    rw [prod_zero_of_sum_ne S t z.1 hs, prod_zero_of_sum_ne S t z.1 hs']
    simp [dd]
  rw [this, mul_zero]

lemma uncurry_ae_zero (S : Set ℝ) (t : ℝ) :
    (fun p : Tor × Vel => Fz S t p.1 p.2) =ᵐ[volume] fun _ => 0 := by
  filter_upwards [ae_phase_ne] with p hp
  exact Fz_eq_zero_of_ne S t p.1 hp

lemma measurable_Fz (S : Set ℝ) (hS : MeasurableSet S) :
    Measurable (fun q : ℝ × Tor × Vel => Fz S q.1 q.2.1 q.2.2) := by
  unfold Fz
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_fst hS).inter (measurableSet_eq_fun measurable_snd.snd measurable_const)

/-- Every `Fz S` with `0 ∉ S` is admissible for the zero datum in reader B's sense. -/
theorem admissible_Fz (S : Set ℝ) (hS : MeasurableSet S) (h0 : (0 : ℝ) ∉ S) :
    Admissible (fun _ _ => 0) (Fz S) := by
  have hint : ∀ t (g : Tor × Vel → ℝ), (∫ p : Tor × Vel, Fz S t p.1 p.2 * g p) = 0 := by
    intro t g
    rw [← integral_zero (Tor × Vel) ℝ]
    refine integral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  refine ⟨fun t x v => Fz_nonneg S t x v, measurable_Fz S hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- integrable slices
    intro t _
    exact (integrable_zero _ _ _).congr (uncurry_ae_zero S t).symm
  · -- weak continuity
    intro g _ _
    have : (fun t => ∫ p : Tor × Vel, Fz S t p.1 p.2 * g p) = fun _ => 0 := funext fun t => hint t g
    rw [this]; exact continuousOn_const
  · -- initial datum (curried a.e.)
    refine ae_of_all _ fun x => ?_
    funext v; simp [Fz, h0]
  · -- uniform bound
    intro T
    refine ⟨0, fun t _ => ?_⟩
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, ← lintegral_zero (μ := (volume : Measure (Tor × Vel)))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  · -- (ii) integrability of Q^± / (1 + G)
    intro T
    simp [Qp_Fz, Qm_Fz]
  · -- renormalized equation
    intro β hβ φ _
    have hβ0 : β 0 = 0 := hβ.2.1
    have hin : ∀ t, (∫ p : Tor × Vel,
        (M p.2 * β (Gf (Fz S) t p.1 p.2) *
            (deriv (fun s => φ s p.1 p.2) t +
              deriv (fun ε : ℝ => φ t (shift p.1 p.2 ε) p.2) 0) +
          derivWithin β (Ici 0) (Gf (Fz S) t p.1 p.2) * Qr (Fz S) t p.1 p.2 * φ t p.1 p.2)) = 0 := by
      intro t
      rw [← integral_zero (Tor × Vel) ℝ]
      refine integral_congr_ae ?_
      filter_upwards [ae_phase_ne] with p hp
      simp [Gf, Fz_eq_zero_of_ne S t p.1 hp, Qr_Fz, hβ0]
    simp only [hin, integral_zero, zero_div, hβ0, mul_zero, zero_mul, add_zero]
  · -- local mass
    intro ψ _
    have hρ : ∀ t x, (∫ v : Vel, Fz S t x v) = 0 := by
      intro t x
      rw [← integral_zero Vel ℝ]
      refine integral_congr_ae ?_
      filter_upwards [ae_vel_ne 0] with v hv
      simp [Fz_eq_zero_of_ne S t x hv]
    have hj : ∀ t x, (∫ v : Vel, Fz S t x v • v) = 0 := by
      intro t x
      rw [← integral_zero Vel Vel]
      refine integral_congr_ae ?_
      filter_upwards [ae_vel_ne 0] with v hv
      simp [Fz_eq_zero_of_ne S t x hv]
    have hpt : ∀ t x, ((∫ v : Vel, Fz S t x v) * deriv (fun s => ψ s x) t +
        deriv (fun ε : ℝ => ψ t (x + proj (ε • (∫ v : Vel, Fz S t x v • v).ofLp))) 0) = 0 := by
      intro t x
      rw [hρ, hj]
      have : (fun ε : ℝ => ψ t (x + proj (ε • (0 : Vel).ofLp))) = fun _ => ψ t x := by
        funext ε
        have : proj (ε • (0 : Vel).ofLp) = 0 := by
          funext i; simp [proj]
        rw [this, add_zero]
      rw [this, deriv_const]; simp
    simp [hpt]
  · -- momentum
    intro t _
    rw [show (∫ p : Tor × Vel, (fun _ _ => (0 : ℝ)) p.1 p.2 • p.2) = 0 by simp]
    rw [← integral_zero (Tor × Vel) Vel]
    refine integral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  · -- energy
    intro t _
    refine lintegral_mono_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]
  · -- entropy
    intro t _
    simp only [Dis_Fz, lintegral_zero, add_zero]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne S t p.1 hp]

lemma strongCont_Fz (S : Set ℝ) (T : ℝ) : StrongCont (Fz S) T := by
  intro t _
  have : (fun s => ∫⁻ p : Tor × Vel, ENNReal.ofReal |Fz S s p.1 p.2 - Fz S t p.1 p.2|) =
      fun _ => 0 := by
    funext s
    rw [← lintegral_zero (μ := (volume : Measure (Tor × Vel)))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_phase_ne] with p hp
    simp [Fz_eq_zero_of_ne _ _ p.1 hp]
  rw [this]; exact tendsto_const_nhds

lemma gainLossInt_Fz (S : Set ℝ) (T : ℝ) : GainLossInt (Fz S) T := by
  simp [GainLossInt, Qp_Fz, Qm_Fz]

theorem readerB_main_proved :
    ∃ F₀ : Tor → Vel → ℝ,
      Measurable (fun p : Tor × Vel => F₀ p.1 p.2) ∧ (∀ x v, 0 ≤ F₀ x v) ∧
      (∃ R : ℝ, ∀ x v, R < ‖v‖ → F₀ x v = 0) ∧
      (∫⁻ p : Tor × Vel,
        ENNReal.ofReal (F₀ p.1 p.2 * (1 + ‖p.2‖ ^ 2 + |Real.log (F₀ p.1 p.2)|))) < ⊤ ∧
      ∃ F₁ F₂ : Dens, Admissible F₀ F₁ ∧ Admissible F₀ F₂ ∧
        (∃ t, 0 ≤ t ∧ ¬ (F₁ t =ᵐ[volume] F₂ t)) ∧
        ∃ T₀ : ℝ, 0 < T₀ ∧ StrongCont F₁ T₀ ∧ StrongCont F₂ T₀ ∧
          GainLossInt F₁ T₀ ∧ GainLossInt F₂ T₀ := by
  refine ⟨fun _ _ => 0, measurable_const, fun _ _ => le_rfl, ⟨0, fun _ _ _ => rfl⟩, by simp,
    Fz ∅, Fz (Ioi 0), admissible_Fz ∅ MeasurableSet.empty (by simp),
    admissible_Fz (Ioi 0) measurableSet_Ioi (by simp), ⟨1, zero_le_one, ?_⟩, 1, one_pos,
    strongCont_Fz _ _, strongCont_Fz _ _, gainLossInt_Fz _ _, gainLossInt_Fz _ _⟩
  intro h
  obtain ⟨x, hx⟩ := h.exists
  have := congrFun hx 0
  simp [Fz] at this

/-- The proved statement is reader B's `reading_main` statement. -/
example : type_of% @ReaderBzB.reading_main := readerB_main_proved

#print axioms readerB_main_proved

/-- Reader B's claim, exactly as typed in the reading, is a theorem (vacuous reading; run 2026-12-09T1628Z). -/
theorem readerB_main_exact : type_of% @ReaderBzB.reading_main := readerB_main_proved

end BRef2

#print axioms BRef2.readerB_main_exact
