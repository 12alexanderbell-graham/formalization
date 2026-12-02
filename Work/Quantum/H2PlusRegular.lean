import Checked.Quantum.RadialCert
import Work.Quantum.H2PlusBlindBClosed
/-!
# H₂⁺: the certified witness is twice continuously differentiable up to the ends (run 2026-12-02T2028Z)

Reader B of the H₂⁺ statement (run 2026-12-02T1028Z, `Work/Quantum/H2PlusBlindBClosed.lean`) asks C² regularity of
both factors up to the ends of their ranges (`ContDiffOn ℝ 2` on [1, ∞) and on [−1, 1]); the frozen statement asks
continuity on the closed ranges and derivatives on the open ones. Run 1028Z proved `BlindB → Freeze` and
`FreezeRegular → BlindB` and left one link open: that the freeze's witness is C² at the regular singular ends.

Proved here, about the witness the certificate constructs (not about every solution of the frozen statement):
* `series_contDiffOn`: a power series whose coefficients obey a geometric bound |cₙ| ≤ C qⁿ is Cᵐ on (−r, r) for
  r q < 1, every m (induction with `PSeries.hasDerivAt_series` and `PSeries.bound_deriv`);
* `flux_contDiffOn`: on an open set where the flux weight w does not vanish, a solution of (w L′)′ = V with V
  continuous is C² (L′ = (w L′)/w);
* `radial_C2`: every radial solution regular through ξ = 1 with L(1) = 1 is C² on [1, ∞): near ξ = 1 it is the
  Frobenius power series (`RegularUnique.regular_eq`), past ξ = 1 the equation gives it;
* `angular_C2`: the even angular solution M(η) = Mₛ(1 − |η|) is C² on [−1, 1]: near η = ±1 it is the Frobenius
  power series in 1 ∓ η, inside the equation gives it;
* `freezeRegular`: reader B's strengthened form of the frozen statement (`FreezeRegular`) holds, by the assembly of
  `H2PlusConditional.freeze_of_certificate` with the two regularity facts added, from the same certificate facts
  as `RadialCert.h2plus_freeze`;
* `blindB`: reader B's statement holds (`freezeRegular_to_blindB`).
So both blind readings of the H₂⁺ statement are proved with the certified energy window; the reading disagreement
on regularity at the ends no longer bears on what is proved. Still not proved here: that every solution of the
frozen statement (continuous at the ends) is C² there; it is not needed for either reading to hold.
-/

namespace Work.Quantum.H2PlusRegular
open Set Filter Topology
open Checked.Quantum

/-- A power series with a geometric coefficient bound is `C^m` on `(−r, r)` when `r q < 1`. -/
theorem series_contDiffOn (m : ℕ) : ∀ {c : ℕ → ℝ} {C q r : ℝ}, (∀ n, |c n| ≤ C * q ^ n) → 0 ≤ q → 0 < r →
    r * q < 1 → ContDiffOn ℝ m (fun y => ∑' n, c n * y ^ n) (Ioo (-r) r) := by
  induction m with
  | zero =>
    intro c C q r hc hq hr hrq
    simp only [CharP.cast_eq_zero, contDiffOn_zero]
    exact fun x hx => (PSeries.hasDerivAt_series hc hq hr hrq hx).continuousAt.continuousWithinAt
  | succ m ih =>
    intro c C q r hc hq hr hrq
    obtain ⟨C', q', hq', hrq', hc'⟩ := PSeries.bound_deriv hc hq hr hrq
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx => (PSeries.hasDerivAt_series hc hq hr hrq hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine (ih (c := fun n => ((n : ℝ) + 1) * c (n + 1)) hc' hq' hr hrq').congr (fun x hx => ?_)
    exact (PSeries.hasDerivAt_series hc hq hr hrq hx).deriv

/-- On an open set where the flux weight `w` does not vanish, a solution of `(w L′)′ = V` with `V` continuous
is C². -/
theorem flux_contDiffOn {s : Set ℝ} (hs : IsOpen s) {L L' w w' V : ℝ → ℝ}
    (hL : ∀ x ∈ s, HasDerivAt L (L' x) x) (hP : ∀ x ∈ s, HasDerivAt (fun y => w y * L' y) (V x) x)
    (hw : ∀ x ∈ s, HasDerivAt w (w' x) x) (hw0 : ∀ x ∈ s, w x ≠ 0)
    (hw'c : ContinuousOn w' s) (hVc : ContinuousOn V s) : ContDiffOn ℝ 2 L s := by
  have hL'd : ∀ x ∈ s, HasDerivAt L' ((V x * w x - (w x * L' x) * w' x) / (w x) ^ 2) x := by
    intro x hx
    have h := (hP x hx).div (hw x hx) (hw0 x hx)
    have heq : (fun y => w y * L' y / w y) =ᶠ[𝓝 x] L' := by
      filter_upwards [(hw x hx).continuousAt.eventually_ne (hw0 x hx)] with y hy
      field_simp
    exact h.congr_of_eventuallyEq heq.symm
  have hwc : ContinuousOn w s := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hPc : ContinuousOn (fun y => w y * L' y) s := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have h1 : ContDiffOn ℝ 1 L' s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (hL'd x hx).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (f := fun x => (V x * w x - (w x * L' x) * w' x) / (w x) ^ 2) ?_
      (fun x hx => (hL'd x hx).deriv)
    exact ((hVc.mul hwc).sub (hPc.mul hw'c)).div (hwc.pow 2) (fun x hx => pow_ne_zero 2 (hw0 x hx))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun x hx => (hL x hx).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
  exact h1.congr (fun x hx => (hL x hx).deriv)

/-- The radial Frobenius solution, as a function of ξ, is C² on (−1/4, 9/4). -/
theorem RL_contDiffOn {k A : ℝ} (hk : k ∈ Icc (0 : ℝ) 3) (hA : A ∈ Icc (0 : ℝ) 3) :
    ContDiffOn ℝ 2 (fun x => RadialStart.RL k A (x - 1)) (Ioo (-(1 / 4 : ℝ)) (9 / 4)) := by
  have h : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞)
      (fun y => ∑' n, FrobParam.fc 1 (4 - k + A) (4 - 2 * k) (-k) n * y ^ n) (Ioo (-(5 / 4 : ℝ)) (5 / 4)) :=
    series_contDiffOn 2 (FrobParam.fc_geom (RadialStart.small_of hk hA)) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h.comp ((contDiff_id (𝕜 := ℝ)).sub (contDiff_const (c := (1 : ℝ)))).contDiffOn
    (s := Ioo (-(1 / 4 : ℝ)) (9 / 4))
    (fun x (hx : x ∈ Ioo (-(1 / 4 : ℝ)) (9 / 4)) =>
      ⟨by simp only [id]; linarith [hx.1], by simp only [id]; linarith [hx.2]⟩)
  exact_mod_cast h2

/-- Every radial solution regular through ξ = 1 with L(1) = 1 is C² on [1, ∞). -/
theorem radial_C2 {k A : ℝ} (hk : k ∈ Icc (0 : ℝ) 3) (hA : A ∈ Icc (0 : ℝ) 3) {L L' : ℝ → ℝ} (h1 : L 1 = 1)
    (hs : RegularUnique.Sol k A L L') : ContDiffOn ℝ 2 L (Ici 1) := by
  obtain ⟨heq, -⟩ := RegularUnique.regular_eq hk hA h1 hs
  have hLc : ContinuousOn L (Ioi 1) := fun x hx =>
    (hs x (by linarith [mem_Ioi.mp hx])).1.continuousAt.continuousWithinAt
  have hopen : ContDiffOn ℝ 2 L (Ioi 1) := by
    refine flux_contDiffOn isOpen_Ioi (L' := L') (w := fun y => y ^ 2 - 1) (w' := fun y => 2 * y)
      (V := fun x => -((4 * x - k * x ^ 2 + A) * L x))
      (fun x hx => (hs x (by linarith [mem_Ioi.mp hx])).1) (fun x hx => (hs x (by linarith [mem_Ioi.mp hx])).2)
      (fun x _ => ?_) (fun x hx => ?_) (by fun_prop) ?_
    · have := (hasDerivAt_pow 2 x).sub_const 1
      convert this using 1
      norm_num
    · have : (1 : ℝ) < x := hx
      nlinarith
    · exact ((((continuousOn_const.mul continuousOn_id).sub
        (continuousOn_const.mul (continuousOn_id.pow 2))).add continuousOn_const).mul hLc).neg
  refine contDiffOn_of_locally_contDiffOn (fun x hx => ?_)
  rcases (mem_Ici.mp hx).lt_or_eq with h | h
  · exact ⟨Ioi 1, isOpen_Ioi, h, hopen.mono inter_subset_right⟩
  · subst h
    refine ⟨Ioo 0 2, isOpen_Ioo, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine ((RL_contDiffOn hk hA).mono ?_).congr ?_
    · intro y hy
      exact ⟨by linarith [mem_Ici.mp hy.1], by linarith [hy.2.2]⟩
    · intro y hy
      exact heq y ⟨hy.1, hy.2.2.le⟩

/-- The angular Frobenius solution is C² in s on (−5/4, 5/4). -/
theorem M_contDiffOn {k A : ℝ} (hb : AngularAssembly.Box k A) :
    ContDiffOn ℝ 2 (AngularAssembly.M k A) (Ioo (-(5 / 4 : ℝ)) (5 / 4)) := by
  have h : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞)
      (fun y => ∑' n, AngularAssembly.ab k A n * y ^ n) (Ioo (-(5 / 4 : ℝ)) (5 / 4)) :=
    series_contDiffOn 2 (AngularAssembly.ab_geom hb) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

/-- The even angular solution `Mη k A` is C² on [−1, 1]. -/
theorem angular_C2 {k A : ℝ} (hb : AngularAssembly.Box k A) (hg : AngularAssembly.g k A = 0) :
    ContDiffOn ℝ 2 (H2PlusConditional.Mη k A) (Icc (-1) 1) := by
  obtain ⟨cM, dM, fM⟩ := H2PlusConditional.angular_eta hb hg
  have hM := M_contDiffOn hb
  have hopen : ContDiffOn ℝ 2 (H2PlusConditional.Mη k A) (Ioo (-1) 1) := by
    refine flux_contDiffOn isOpen_Ioo (L' := H2PlusConditional.M'η k A) (w := fun y => 1 - y ^ 2)
      (w' := fun y => -(2 * y)) (V := fun η => (-k * η ^ 2 + A) * H2PlusConditional.Mη k A η)
      dM fM (fun x _ => ?_) (fun x hx => ?_) (by fun_prop) ?_
    · have := ((hasDerivAt_pow 2 x).const_sub 1)
      convert this using 1
      norm_num
    · have h1 := hx.1
      have h2 := hx.2
      nlinarith
    · exact (((continuousOn_const.mul (continuousOn_id.pow 2)).add continuousOn_const).mul
        (cM.mono Ioo_subset_Icc_self))
  refine contDiffOn_of_locally_contDiffOn (fun x hx => ?_)
  rcases (hx.1).lt_or_eq with h | h
  · rcases (hx.2).lt_or_eq with h' | h'
    · exact ⟨Ioo (-1) 1, isOpen_Ioo, ⟨h, h'⟩, hopen.mono inter_subset_right⟩
    · -- η = 1: Mη y = M (1 − y) for y > 0
      subst h'
      refine ⟨Ioi 0, isOpen_Ioi, by norm_num, ?_⟩
      have hc := hM.comp ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn (s := Ioo (-(1 / 4 : ℝ)) (9 / 4))
        (fun y hy => ⟨by simp only [id]; linarith [hy.2], by simp only [id]; linarith [hy.1]⟩)
      refine (hc.mono ?_).congr ?_
      · intro y hy
        exact ⟨by linarith [mem_Ioi.mp hy.2], by linarith [hy.1.2]⟩
      · intro y hy
        simp only [H2PlusConditional.Mη, Function.comp, id, abs_of_pos (mem_Ioi.mp hy.2)]
  · -- η = −1: Mη y = M (1 + y) for y < 0
    subst h
    refine ⟨Iio 0, isOpen_Iio, by norm_num, ?_⟩
    have hc := hM.comp ((contDiff_const (c := (1 : ℝ))).add contDiff_id).contDiffOn (s := Ioo (-(9 / 4 : ℝ)) (1 / 4))
      (fun y hy => ⟨by simp only [id]; linarith [hy.1], by simp only [id]; linarith [hy.2]⟩)
    refine (hc.mono ?_).congr ?_
    · intro y hy
      exact ⟨by linarith [hy.1.1], by linarith [mem_Iio.mp hy.2]⟩
    · intro y hy
      simp only [H2PlusConditional.Mη, Function.comp, id, abs_of_neg (mem_Iio.mp hy.2)]
      ring_nf

section Assembly
open Checked.Quantum.H2PlusConditional
open Checked.Quantum.AngularAssembly (M Box g angular_root)

/-- `H2PlusConditional.freeze_of_certificate` with C² regularity up to the ends in its conclusion: reader B's
strengthened form `FreezeRegular` of the frozen statement from the same certificate facts. The proof is that
assembly (copied) with `radial_C2` and `angular_C2` in place of the two continuity conjuncts. -/
theorem freezeRegular_of_certificate {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hM : ∀ k ∈ Icc k₁ k₂, ∀ A ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, 0 < M k A s)
    (hlo : ∀ k ∈ Icc k₁ k₂, g k a < 0) (hhi : ∀ k ∈ Icc k₁ k₂, 0 < g k b)
    (hunder : ∀ A ∈ Icc a b, UnderAll k₁ A) (hover : ∀ A ∈ Icc a b, OverAll k₂ A) :
    Work.Quantum.H2PlusBlindBClosed.FreezeRegular := by
  have hk₁ : (0 : ℝ) ≤ k₁ := by unfold k₁; norm_num
  have hk₂ : k₂ ≤ (3 : ℝ) := by unfold k₂; norm_num
  have hk12 : k₁ ≤ k₂ := by unfold k₁ k₂; norm_num
  have hk11 : (11 / 5 : ℝ) ≤ k₁ := by unfold k₁; norm_num
  obtain ⟨R, hRc, hR⟩ := angular_root hk₁ hk₂ ha hab hb
    (fun k hk A hA s hs => hM k hk A hA s (Ioo_subset_Icc_self hs)) hlo hhi
  have hR3 : ∀ k ∈ Icc k₁ k₂, R k ∈ Icc (0 : ℝ) 3 := fun k hk =>
    ⟨ha.trans (hR k hk).1.1.le, ((hR k hk).1.2.le).trans hb⟩
  obtain ⟨L, L', hLd, hLc, hLj⟩ := Checked.Quantum.RadialGlobal.radial_global hk₁ hk₂ hRc hR3
  have S : H2Events.Setup k₁ k₂ (1 / 10) R L L' :=
    { le := hk12
      bnd := fun k hk => ⟨abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩,
        abs_le.mpr ⟨by linarith [(hR3 k hk).1], (hR3 k hk).2⟩⟩
      one := fun k hk => (hLd k hk).1
      dL := fun k hk x hx => ((hLd k hk).2 x hx).1
      dP := fun k hk x hx => ((hLd k hk).2 x hx).2
      cL := fun x hx => (hLc x hx).1
      cL' := fun x hx => (hLc x hx).2
      joint := hLj
      pos_κ := by norm_num
      neg := fun k hk x hx => neg_tail (hk11.trans hk.1) (hR3 k hk).2 hx }
  have hk₁I : k₁ ∈ Icc k₁ k₂ := ⟨le_rfl, hk12⟩
  have hk₂I : k₂ ∈ Icc k₁ k₂ := ⟨hk12, le_rfl⟩
  have hU : H2Events.Under L k₁ :=
    hunder (R k₁) (Ioo_subset_Icc_self (hR k₁ hk₁I).1) (L k₁) (L' k₁) (hLd k₁ hk₁I).1 (hLd k₁ hk₁I).2
  have hO : H2Events.Over L L' k₂ :=
    hover (R k₂) (Ioo_subset_Icc_self (hR k₂ hk₂I).1) (L k₂) (L' k₂) (hLd k₂ hk₂I).1 (hLd k₂ hk₂I).2
  obtain ⟨ks, hks, hpos, -, htend, hint⟩ := H2Events.shoot S hU hO
  have hbox : Box ks (R ks) := ⟨abs_le.mpr ⟨by linarith [hks.1, hk11], by linarith [hks.2, hk₂]⟩,
    abs_le.mpr ⟨by linarith [hks.2, hk₂, (hR3 ks hks).1], by linarith [hks.1, hk11, (hR3 ks hks).2]⟩⟩
  obtain ⟨-, dM, fM⟩ := angular_eta hbox (hR ks hks).2.1
  have hRab : R ks ∈ Icc a b := Ioo_subset_Icc_self (hR ks hks).1
  have hks3 : ks ∈ Icc (0 : ℝ) 3 := ⟨hk₁.trans hks.1, hks.2.trans hk₂⟩
  -- the two regularity facts
  have hL2 : ContDiffOn ℝ 2 (L ks) (Ici 1) :=
    radial_C2 hks3 (hR3 ks hks) (hLd ks hks).1 (hLd ks hks).2
  have hM2 : ContDiffOn ℝ 2 (Mη ks (R ks)) (Icc (-1) 1) := angular_C2 hbox (hR ks hks).2.1
  refine ⟨(1 - ks) / 2, ⟨?_, ?_⟩, R ks, L ks, L' ks, Mη ks (R ks), M'η ks (R ks), hL2, ?_, ?_, ?_, htend, hint,
    hM2, dM, ?_, ?_⟩
  · have := hks.2; unfold k₂ at this; norm_num at this ⊢; linarith
  · have := hks.1; unfold k₁ at this; norm_num at this ⊢; linarith
  · exact fun x hx => S.dL ks hks x (by linarith [mem_Ioi.mp hx])
  · intro x hx
    have := S.dP ks hks x (by linarith [mem_Ioi.mp hx])
    convert this using 2
    ring
  · exact fun x hx => hpos x hx
  · intro η hη
    have := fM η hη
    convert this using 2
    ring
  · intro η hη
    simp only [Mη]
    exact hM ks hks (R ks) hRab _ ⟨by linarith [abs_le.mpr ⟨hη.1, hη.2⟩], by linarith [abs_nonneg η]⟩

end Assembly

section Certified
open Checked.Quantum.RadialCert Checked.Quantum.AngularCert

/-- **Reader B's strengthened form of the H₂⁺ statement holds**: the certified witness (energy in the frozen window)
is C² up to both ends. Same certificate facts as `RadialCert.h2plus_freeze`. -/
theorem freezeRegular : Work.Quantum.H2PlusBlindBClosed.FreezeRegular := by
  have hk₁ : H2PlusConditional.k₁ ∈ Icc (0 : ℝ) 3 := by rw [hk1]; exact k1Q_mem
  have hk₂ : H2PlusConditional.k₂ ∈ Icc (0 : ℝ) 3 := by rw [hk2]; exact k2Q_mem
  exact freezeRegular_of_certificate (a := (aQ : ℝ)) (b := (bQ : ℝ)) aQ_mem.1
    (by unfold aQ bQ; norm_num) bQ_mem.2 M_pos g_lo g_hi
    (fun A hA => RadialCompare.underAll_mono hk₁ aQ_mem hA.1 underAll_a)
    (fun A hA => RadialCompare.overAll_mono hk₂ bQ_mem hA.2 overAll_b)

/-- **Reader B's statement of the H₂⁺ claim holds** (run 2026-12-02T1028Z's blind reading, verbatim in
`H2PlusBlindBClosed.BlindB`). -/
theorem blindB : Work.Quantum.H2PlusBlindBClosed.BlindB :=
  Work.Quantum.H2PlusBlindBClosed.freezeRegular_to_blindB freezeRegular

end Certified

end Work.Quantum.H2PlusRegular
