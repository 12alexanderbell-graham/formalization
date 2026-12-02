import Checked.FalknerSkan.LimitCore
import Checked.FSNeg.NLimit
import Checked.FSNeg.NSlowInv

/-! Falkner–Skan adverse pressure gradient with a free scaled coefficient, the overshooting branch that returns to the
edge value from above (run 2026-12-02T1828Z): invariance of the upper slow region (velocity above one and below five
quarters, shear negative and above minus half the excess of the velocity, stream function above one half) for every
coefficient at least ten, and the limit: a solution whose velocity stays above one with negative shear and nonnegative
stream function tends to the edge value (the mirror of `Checked.FSNeg.NLimit.neg_limit`). Module `RUpInv`. -/

namespace Checked.FSRev.RUpInv
open Set Filter Topology Checked.FalknerSkan.LimitCore Checked.FSNeg.NLimit

/-- The upper slow region is invariant for every coefficient at least ten. -/
theorem up_inv {K : ℝ} (hK : 10 ≤ K) {f p q : ℝ → ℝ}
    (hf : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η)
    (hp : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η)
    (hq : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(K * f η * q η) + 1 - p η ^ 2) (Ici 0) η)
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (h1 : 1 < p η₀) (h2 : p η₀ < 5 / 4) (h3 : q η₀ < 0)
    (h4 : -(p η₀ - 1) / 2 < q η₀) (h5 : 1 / 2 < f η₀) :
    ∀ η ∈ Ici η₀, 1 < p η ∧ p η < 5 / 4 ∧ q η < 0 ∧ -(p η - 1) / 2 < q η ∧ 1 / 2 < f η := by
  -- consequences of "no bad point on [η₀, τ)" on [η₀, τ]
  have conseq : ∀ τ, η₀ ≤ τ →
      (∀ s ∈ Ico η₀ τ, 1 < p s ∧ q s < 0 ∧ -(p s - 1) / 2 < q s ∧ 1 / 2 < f s) →
      (∀ s ∈ Icc η₀ τ, p s ≤ p η₀ ∧ 1 / 2 < f s ∧ 1 ≤ p s ∧ q s ≤ 0 ∧ -(p s - 1) / 2 ≤ q s) := by
    intro τ hτ good
    have hpa : AntitoneOn p (Icc η₀ τ) := anti hp hη₀ (fun x hx => (good x ⟨hx.1.le, hx.2⟩).2.1.le)
    have hfm : MonotoneOn f (Icc η₀ τ) := mono hf hη₀ (fun x hx => by
      have := (good x ⟨hx.1.le, hx.2⟩).1; linarith)
    intro s hs
    have hps : p s ≤ p η₀ := hpa ⟨le_rfl, hτ⟩ hs hs.1
    have hfs : 1 / 2 < f s := lt_of_lt_of_le h5 (hfm ⟨le_rfl, hτ⟩ hs hs.1)
    rcases eq_or_lt_of_le hs.2 with he | hlt
    · rcases eq_or_lt_of_le hs.1 with h0 | hgt
      · subst h0; exact ⟨hps, hfs, h1.le, h3.le, h4.le⟩
      · subst he
        have hpos : 0 < s := lt_of_le_of_lt hη₀ hgt
        have hpA := at_of hp hpos
        have hqc : ContinuousAt q s := (at_of hq hpos).continuousAt
        have hWc : ContinuousAt (fun x => q x + (p x - 1) / 2) s :=
          hqc.add ((hpA.continuousAt.sub continuousAt_const).div_const 2)
        have hW := Checked.FSNeg.NSlowInv.ge_of_left (c := 0) hgt hWc
          (fun x hx => by have := (good x ⟨hx.1.le, hx.2⟩).2.2.1; linarith)
        refine ⟨hps, hfs, Checked.FSNeg.NSlowInv.ge_of_left hgt hpA.continuousAt
            (fun x hx => (good x ⟨hx.1.le, hx.2⟩).1.le),
          Checked.FSNeg.NSlowInv.le_of_left hgt hqc (fun x hx => (good x ⟨hx.1.le, hx.2⟩).2.1.le),
          by linarith⟩
    · have g := good s ⟨hs.1, hlt⟩
      exact ⟨hps, hfs, g.1.le, g.2.1.le, g.2.2.1.le⟩
  have main : ∀ T, η₀ ≤ T → ∀ s ∈ Icc η₀ T,
      1 < p s ∧ q s < 0 ∧ -(p s - 1) / 2 < q s ∧ 1 / 2 < f s := by
    intro T hT
    by_contra hcon
    push Not at hcon
    set S : Set ℝ := Icc η₀ T ∩
      {s | p s ≤ 1 ∨ 0 ≤ q s ∨ q s + (p s - 1) / 2 ≤ 0 ∨ f s ≤ 1 / 2} with hSdef
    have hpc := cont_of hp (b := T) hη₀
    have hqc := cont_of hq (b := T) hη₀
    have hfc := cont_of hf (b := T) hη₀
    have hSc : IsClosed S := by
      have e1 : IsClosed (Icc η₀ T ∩ p ⁻¹' Iic 1) :=
        hpc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have e2 : IsClosed (Icc η₀ T ∩ q ⁻¹' Ici 0) :=
        hqc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have e3 : IsClosed (Icc η₀ T ∩ (fun s => q s + (p s - 1) / 2) ⁻¹' Iic 0) :=
        (hqc.add ((hpc.sub continuousOn_const).div_const 2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      have e4 : IsClosed (Icc η₀ T ∩ f ⁻¹' Iic (1 / 2)) :=
        hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have : S = (Icc η₀ T ∩ p ⁻¹' Iic 1) ∪ (Icc η₀ T ∩ q ⁻¹' Ici 0) ∪
          (Icc η₀ T ∩ (fun s => q s + (p s - 1) / 2) ⁻¹' Iic 0) ∪
          (Icc η₀ T ∩ f ⁻¹' Iic (1 / 2)) := by
        ext s
        simp only [hSdef, mem_inter_iff, mem_ofPred_eq, mem_union, mem_preimage, mem_Ici, mem_Iic]
        tauto
      rw [this]
      exact ((e1.union e2).union e3).union e4
    obtain ⟨s₀, hs₀, hbad⟩ := hcon
    have hne : S.Nonempty := by
      refine ⟨s₀, hs₀, ?_⟩
      simp only [mem_ofPred_eq]
      by_contra hn
      push Not at hn
      obtain ⟨a1, a2, a3, a4⟩ := hn
      exact absurd (hbad a1 a2 (by linarith)) (not_le.2 a4)
    have hbdd : BddBelow S := ⟨η₀, fun s hs => hs.1.1⟩
    set τ := sInf S with hτ
    have hτS : τ ∈ S := hSc.csInf_mem hne hbdd
    have hτ0 : η₀ ≤ τ := hτS.1.1
    have hτT : τ ≤ T := hτS.1.2
    have hτne : τ ≠ η₀ := by
      intro he
      have := hτS.2
      rw [he] at this
      rcases this with h | h | h | h <;> linarith
    have hτlt : η₀ < τ := lt_of_le_of_ne hτ0 (Ne.symm hτne)
    have hτpos : 0 < τ := lt_of_le_of_lt hη₀ hτlt
    have good : ∀ s ∈ Ico η₀ τ, 1 < p s ∧ q s < 0 ∧ -(p s - 1) / 2 < q s ∧ 1 / 2 < f s := by
      intro s hs
      have hsS : s ∉ S := notMem_of_lt_csInf hs.2 hbdd
      have hsI : s ∈ Icc η₀ T := ⟨hs.1, hs.2.le.trans hτT⟩
      have : ¬ (p s ≤ 1 ∨ 0 ≤ q s ∨ q s + (p s - 1) / 2 ≤ 0 ∨ f s ≤ 1 / 2) :=
        fun h => hsS ⟨hsI, h⟩
      push Not at this
      exact ⟨this.1, this.2.1, by linarith [this.2.2.1], this.2.2.2⟩
    have C := conseq τ hτ0 good
    obtain ⟨Cp5, Cf, Cp1, Cq0, Cw⟩ := C τ ⟨hτ0, le_rfl⟩
    have hqA : HasDerivAt q (-(K * f τ * q τ) + 1 - p τ ^ 2) τ := at_of hq hτpos
    have hpA : HasDerivAt p (q τ) τ := at_of hp hτpos
    -- (p − 1) e^{η/2} is nondecreasing on [η₀, τ]
    have hG : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (p s - 1) * Real.exp (s / 2))
        (Real.exp (η / 2) * (q η + (p η - 1) / 2)) (Ici 0) η := by
      intro η hη
      have he : HasDerivWithinAt (fun s => Real.exp (s / 2)) (Real.exp (η / 2) * (1 / 2)) (Ici 0) η :=
        (((hasDerivAt_id η).div_const 2).exp.congr_deriv (by simp)).hasDerivWithinAt
      have := ((hp η hη).sub_const 1).mul he
      exact this.congr_deriv (by ring)
    have hGm := mono hG hη₀ (b := τ) (fun x hx => by
      have c := C x ⟨hx.1.le, hx.2.le⟩
      exact mul_nonneg (Real.exp_pos _).le (by linarith [c.2.2.2.2]))
    have hpτ1 : 1 < p τ := by
      have := hGm ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
      simp only at this
      have hA : 0 < (p η₀ - 1) * Real.exp (η₀ / 2) := mul_pos (by linarith) (Real.exp_pos _)
      have hB := lt_of_lt_of_le hA this
      have := pos_of_mul_pos_left hB (Real.exp_pos _).le
      linarith
    -- q < 0 at τ
    have hqτ : q τ < 0 := by
      rcases lt_or_eq_of_le Cq0 with h | h
      · exact h
      · exfalso
        have hd : 0 < -(-(K * f τ * q τ) + 1 - p τ ^ 2) := by rw [h]; nlinarith
        exact Checked.FSNeg.NSlowInv.no_touch_from_above (g := fun s => -q s) hτlt hqA.neg hd
          (by show -q τ = 0; rw [h]; simp) (fun s hs => by have := (good s ⟨hs.1.le, hs.2⟩).2.1; linarith)
    -- q + (p − 1)/2 > 0 at τ
    have hwτ : -(p τ - 1) / 2 < q τ := by
      rcases lt_or_eq_of_le Cw with h | h
      · exact h
      · exfalso
        have hWA : HasDerivAt (fun s => q s + (p s - 1) / 2)
            ((-(K * f τ * q τ) + 1 - p τ ^ 2) + (q τ - 0) / 2) τ :=
          hqA.add ((hpA.sub (hasDerivAt_const τ (1 : ℝ))).div_const 2)
        have hd : 0 < (-(K * f τ * q τ) + 1 - p τ ^ 2) + (q τ - 0) / 2 := by
          rw [← h]
          have e : (-(K * f τ * (-(p τ - 1) / 2)) + 1 - p τ ^ 2) + (-(p τ - 1) / 2 - 0) / 2 =
              (p τ - 1) * (K * f τ / 2 - (1 + p τ) - 1 / 4) := by ring
          rw [e]
          have hKf : 5 < K * f τ := by nlinarith
          have : 0 < K * f τ / 2 - (1 + p τ) - 1 / 4 := by linarith
          exact mul_pos (by linarith) this
        exact Checked.FSNeg.NSlowInv.no_touch_from_above (g := fun s => q s + (p s - 1) / 2) hτlt hWA hd
          (show q τ + (p τ - 1) / 2 = 0 by linarith)
          (fun s hs => by have := (good s ⟨hs.1.le, hs.2⟩).2.2.1; show 0 < q s + (p s - 1) / 2; linarith)
    have hτbad := hτS.2
    rcases hτbad with h | h | h | h
    · linarith
    · linarith
    · linarith
    · linarith
  intro η hη
  have hη' : η₀ ≤ η := hη
  obtain ⟨a1, a2, a3, a4⟩ := main η hη' η ⟨hη', le_rfl⟩
  have c := conseq η hη' (fun s hs => main η hη' s ⟨hs.1, hs.2.le⟩) η ⟨hη', le_rfl⟩
  exact ⟨a1, lt_of_le_of_lt c.1 h2, a2, a3, a4⟩

/-- Mirror of `Checked.FSNeg.NLimit.exceeds`: q < 0, p > 1 and f ≥ 0 on [a, ∞) force p below every U > 1 somewhere. -/
theorem falls {K : ℝ} (hK : 0 < K) {f p q : ℝ → ℝ}
    (hf : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η)
    (hp : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η)
    (hq : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(K * f η * q η) + 1 - p η ^ 2) (Ici 0) η)
    {a : ℝ} (ha : 0 ≤ a) (hqneg : ∀ η ∈ Ici a, q η < 0) (hp1 : ∀ η ∈ Ici a, 1 < p η)
    (hf0 : ∀ η ∈ Ici a, 0 ≤ f η) {U : ℝ} (hU : 1 < U) : ∃ η ∈ Ici a, p η < U := by
  by_contra hcon
  push Not at hcon
  have hpanti : ∀ x y, a ≤ x → x ≤ y → p y ≤ p x := fun x y hx hxy =>
    anti hp ha (b := y) (fun z hz => (hqneg z hz.1.le).le) ⟨hx, hxy⟩ ⟨hx.trans hxy, le_rfl⟩ hxy
  set c := U ^ 2 - 1 with hc
  have hc0 : 0 < c := by nlinarith
  have hsq : ∀ η, a ≤ η → 1 - p η ^ 2 ≤ -c := by
    intro η hη
    have h2 := hcon η hη
    nlinarith
  set M := p a with hM
  have hM1 : 1 < M := hp1 a self_mem_Ici
  set B := |f a| + 1 with hB
  have hB1 : 1 ≤ B := by simp [hB]
  have hfB : ∀ η, a ≤ η → f η ≤ B + M * η := by
    intro η hη
    have hG : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => M * s - f s) (M * 1 - p x) (Ici 0) x :=
      fun x hx => (((hasDerivWithinAt_id x _).const_mul M).sub (hf x hx))
    have := mono hG ha (b := η) (fun z hz => by
      have := hpanti a z le_rfl hz.1.le; linarith) ⟨le_rfl, hη⟩ ⟨hη, le_rfl⟩ hη
    simp only at this
    have := le_abs_self (f a)
    have hMa : 0 ≤ M * a := mul_nonneg (by linarith) ha
    linarith
  -- φ = q + κ (B + M η)⁻¹
  set κ := c / (2 * K) with hκ
  have hκ0 : 0 < κ := by positivity
  set φ : ℝ → ℝ := fun s => q s + κ * (B + M * s)⁻¹ with hφ
  set φ' : ℝ → ℝ := fun s => (-(K * f s * q s) + 1 - p s ^ 2) + κ * (-M / (B + M * s) ^ 2)
    with hφ'
  have hφd : ∀ x, a < x → HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx
    have hne : B + M * x ≠ 0 := by nlinarith
    have h1 := (((hasDerivAt_id x).const_mul M).const_add B).inv hne
    simp only [id] at h1
    refine ((at_of hq hx0).add (h1.const_mul κ)).congr_deriv ?_
    simp only [hφ']
    ring
  have hφc : ∀ b T, a ≤ b → ContinuousOn φ (Icc b T) := by
    intro b T hb
    have h1 := cont_of hq (a := b) (b := T) (ha.trans hb)
    have h2 : ContinuousOn (fun s : ℝ => (B + M * s)⁻¹) (Icc b T) :=
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀ (fun x hx => by
        have : (0:ℝ) ≤ x := (ha.trans hb).trans hx.1
        have : 0 ≤ M * x := mul_nonneg (by linarith) this
        simp only [Pi.add_apply, Pi.mul_apply, id_eq, ne_eq]; intro h; linarith)
    exact h1.add (continuousOn_const.mul h2)
  have hkey : ∀ x, a < x → 0 ≤ φ x → φ' x ≤ -(c / 2) := by
    intro x hx hφx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx
    have hBx : 0 < B + M * x := by nlinarith
    have hqx := hqneg x hx.le
    have hfx := hfB x hx.le
    have hf0x := hf0 x hx.le
    have hsx := hsq x hx.le
    simp only [hφ] at hφx
    -- K (B + M x) (−q) ≤ c / 2
    have hq_le : K * (B + M * x) * (-q x) ≤ c / 2 := by
      have : -q x ≤ κ * (B + M * x)⁻¹ := by linarith
      calc K * (B + M * x) * (-q x) ≤ K * (B + M * x) * (κ * (B + M * x)⁻¹) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = c / 2 := by rw [hκ]; field_simp
    have hKfq : K * f x * (-q x) ≤ K * (B + M * x) * (-q x) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfx hK.le) (show 0 ≤ -q x by linarith)
      linarith
    have hsec : κ * (-M / (B + M * x) ^ 2) ≤ 0 := by
      have : 0 ≤ κ * (M / (B + M * x) ^ 2) := by
        have : 0 < M := by linarith
        positivity
      have e : κ * (-M / (B + M * x) ^ 2) = -(κ * (M / (B + M * x) ^ 2)) := by ring
      rw [e]; linarith
    simp only [hφ']
    nlinarith
  -- Step A: φ becomes negative somewhere after a
  have stepA : ∃ η₁, a < η₁ ∧ φ η₁ < 0 := by
    by_contra hA
    push Not at hA
    set x := a + 1 + 2 * (|φ (a + 1)| + 1) / c with hxdef
    have ha1 : a < a + 1 := by linarith
    have hx1 : a + 1 ≤ x := by
      have : 0 ≤ 2 * (|φ (a + 1)| + 1) / c := by positivity
      linarith
    have hm := monoOn_of (g := fun s => -φ s - c / 2 * s) (g' := fun s => -φ' s - c / 2)
      (a := a + 1) (b := x)
      (((hφc (a + 1) x ha1.le).neg).sub (continuousOn_const.mul continuousOn_id))
      (fun z hz => ((hφd z (by linarith [hz.1])).neg.sub ((hasDerivAt_id z).const_mul (c / 2))).congr_deriv
        (by simp))
      (fun z hz => by
        have := hkey z (by linarith [hz.1]) (hA z (by linarith [hz.1]))
        linarith)
      ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    simp only at hm
    have hφx := hA x (by linarith)
    have e : c / 2 * (x - (a + 1)) = |φ (a + 1)| + 1 := by
      rw [hxdef]; field_simp; ring
    have := le_abs_self (φ (a + 1))
    nlinarith
  obtain ⟨η₁, hη₁a, hη₁⟩ := stepA
  -- Step B: φ < 0 on [η₁, ∞)
  have stepB : ∀ x, η₁ ≤ x → 0 < -φ x :=
    stay_pos (g := fun s => -φ s) (g' := fun s => -φ' s) (fun x hx => (hφd x (hη₁a.trans hx)).neg)
      (fun T => (hφc η₁ T hη₁a.le).neg) (show 0 < -φ η₁ by linarith)
      (fun x hx h0 => by
        have h0' : -φ x = 0 := h0
        have := hkey x (hη₁a.trans hx) (by linarith)
        show 0 < -φ' x
        linarith)
  -- Step C: p + (κ / M) log(B + M η) is nonincreasing on [η₁, ∞)
  have hM0 : 0 < M := by linarith
  set X := Real.log (B + M * η₁) + (p η₁ + 1) * M / κ with hX
  set x := max (η₁ + 1) (Real.exp X / M) with hxdef
  have hx1 : η₁ ≤ x := le_trans (by linarith) (le_max_left _ _)
  have hm := monoOn_of (g := fun s => -(p s + κ / M * Real.log (B + M * s))) (g' := fun s => -φ s)
    (a := η₁) (b := x)
    ((cont_of hp (a := η₁) (b := x) (ha.trans hη₁a.le)).add (continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).log (fun z hz => by
        have : (0:ℝ) ≤ z := ha.trans (hη₁a.le.trans hz.1)
        have : 0 ≤ M * z := mul_nonneg hM0.le this
        simp only [Pi.add_apply, Pi.mul_apply, id_eq, ne_eq]; intro h; linarith)))).neg
    (fun z hz => by
      have hz0 : 0 < z := lt_of_le_of_lt (ha.trans hη₁a.le) hz.1
      have hne : B + M * z ≠ 0 := by nlinarith
      have h1 := (((hasDerivAt_id z).const_mul M).const_add B).log hne
      simp only [id] at h1
      refine (((at_of hp hz0).add (h1.const_mul (κ / M))).neg).congr_deriv ?_
      simp only [hφ]
      field_simp)
    (fun z hz => (stepB z hz.1.le).le)
    ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
  simp only at hm
  have hpx : U ≤ p x := hcon x (hη₁a.le.trans hx1)
  have hlog1 : X ≤ Real.log (B + M * x) := by
    have hxpos : 0 < Real.exp X := Real.exp_pos X
    have : Real.exp X ≤ B + M * x := by
      have h1 := le_max_right (η₁ + 1) (Real.exp X / M)
      have h2 : M * (Real.exp X / M) = Real.exp X := by field_simp
      have h3 : M * (Real.exp X / M) ≤ M * x := mul_le_mul_of_nonneg_left h1 hM0.le
      linarith
    calc X = Real.log (Real.exp X) := (Real.log_exp X).symm
      _ ≤ Real.log (B + M * x) := Real.log_le_log hxpos this
  have hκM : 0 < κ / M := by positivity
  have : κ / M * X ≤ κ / M * Real.log (B + M * x) := mul_le_mul_of_nonneg_left hlog1 hκM.le
  have e : κ / M * X = κ / M * Real.log (B + M * η₁) + (p η₁ + 1) := by
    rw [hX]; field_simp
  have hp1x := hp1 x (hη₁a.le.trans hx1)
  linarith

/-- Mirror of `Checked.FSNeg.NLimit.neg_limit`: q < 0, p > 1 and f ≥ 0 on [a, ∞) force p → 1. -/
theorem pos_limit {K : ℝ} (hK : 0 < K) {f p q : ℝ → ℝ}
    (hf : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η)
    (hp : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η)
    (hq : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(K * f η * q η) + 1 - p η ^ 2) (Ici 0) η)
    {a : ℝ} (ha : 0 ≤ a) (hqneg : ∀ η ∈ Ici a, q η < 0) (hp1 : ∀ η ∈ Ici a, 1 < p η)
    (hf0 : ∀ η ∈ Ici a, 0 ≤ f η) : Tendsto p atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · rw [eventually_atTop]
    exact ⟨a, fun η hη => hl.trans (hp1 η hη)⟩
  · obtain ⟨η₁, hη₁, hu1⟩ := falls hK hf hp hq ha hqneg hp1 hf0 hu
    rw [eventually_atTop]
    refine ⟨η₁, fun η hη => lt_of_le_of_lt ?_ hu1⟩
    have hη₁' : a ≤ η₁ := hη₁
    exact anti hp ha (b := η) (fun z hz => (hqneg z hz.1.le).le) ⟨hη₁', hη⟩
      ⟨hη₁'.trans hη, le_rfl⟩ hη

end Checked.FSRev.RUpInv
