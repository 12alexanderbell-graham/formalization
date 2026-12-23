import Mathlib

/-!
# Isometric embedding of finite subsets of `L_p` into `ℓ_p^N` (K. Ball's theorem), Mathlib only

Run 2026-12-23T1027Z (auditor under 48.4), for target O row O70 (`SubpolynomialLp`, scope document 094).

Readers A and C of O70 assert that `d_p(n,1)` (the least `d` such that every `n`-point subset of every
`L_p` space embeds isometrically, up to one scale factor, into `ℓ_p^d`) EXISTS for every `n ≥ 2`; OpenAI's frozen
statement gives an admissible `d` at `D = 1` for `n ≥ 9` only. Existence for every `n` is the classical fact behind
the definition (K. Ball, "Isometric embedding in ℓ_p-spaces", 1990: `n(n-1)/2` coordinates suffice). This module
proves it with `n * n + 1` coordinates for every `p > 1`, every measure space, every `n ≥ 2`:

`BallLp.ball_isometric : ∃ y : Fin n → Fin (n * n + 1) → ℝ, ∀ i j, ∑ k, |y i k - y j k| ^ p = ‖x i - x j‖ ^ p`.

Proof (in plain words). Write `v(a)_{ij} = |a_i - a_j|^p` for `a ∈ ℝⁿ` and `K = range v ⊆ E = ℝ^{n×n}`; `K` is a
cone (`t • v(a) = v(t^{1/p} a)`). For `x_1, …, x_n ∈ L_p(μ)` with representatives `f_i`, the vector
`V = (‖x_i - x_j‖^p)_{ij}` is the Bochner integral of `ω ↦ v(f(ω)) ∈ K`. A functional `φ` separating `V` from the
closed convex set `closure (convexHull K)` (Hahn–Banach) is `≤ 0` on the cone `K`, so `φ V = ∫ φ(v(f ω)) ≤ 0`,
a contradiction: `V ∈ closure (convexHull K)`. By Carathéodory every point of `convexHull K` is a nonnegative
combination of at most `dim E + 1 = n * n + 1` vectors `v(a_k)`, which can be normalised to `a_k ∈ S1`
(`∑ v(a_k) = 1`, `|a_k i| ≤ 1`, a compact set); the set `P` of such combinations is closed (on `{ℓ < L}` it is the
image of a compact set, `ℓ` = sum of the entries), so `V ∈ P`: `V = ∑_k c_k v(a_k)`, `c_k ≥ 0`, and
`y_i(k) = c_k^{1/p} a_k(i)` embeds isometrically.
-/

open MeasureTheory Set

namespace BallLp

variable {n : ℕ}

/-- The vector of `p`-th powers of distances of a configuration `a : Fin n → ℝ`. -/
noncomputable def vp (p : ℝ) (a : Fin n → ℝ) : Fin n × Fin n → ℝ := fun ij => |a ij.1 - a ij.2| ^ p

/-- Sum of the entries. -/
def ell (W : Fin n × Fin n → ℝ) : ℝ := ∑ ij, W ij

lemma continuous_ell : Continuous (ell : (Fin n × Fin n → ℝ) → ℝ) :=
  continuous_finset_sum _ fun ij _ => continuous_apply ij

lemma ell_sum_smul {m : ℕ} (c : Fin m → ℝ) (w : Fin m → Fin n × Fin n → ℝ) :
    ell (∑ k, c k • w k) = ∑ k, c k * ell (w k) := by
  simp only [ell, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma vp_nonneg (p : ℝ) (a : Fin n → ℝ) (ij : Fin n × Fin n) : 0 ≤ vp p a ij :=
  Real.rpow_nonneg (abs_nonneg _) _

lemma ell_vp_nonneg (p : ℝ) (a : Fin n → ℝ) : 0 ≤ ell (vp p a) :=
  Finset.sum_nonneg fun ij _ => vp_nonneg p a ij

lemma continuous_vp {p : ℝ} (hp : 0 ≤ p) : Continuous (vp (n := n) p) := by
  apply continuous_pi
  intro ij
  exact ((continuous_apply ij.1).sub (continuous_apply ij.2)).abs.rpow_const (fun _ => Or.inr hp)

lemma vp_smul {p : ℝ} (s : ℝ) (hs : 0 ≤ s) (a : Fin n → ℝ) :
    vp p (fun i => s * a i) = s ^ p • vp p a := by
  funext ij
  simp only [vp, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg hs, Real.mul_rpow hs (abs_nonneg _)]

lemma vp_sub_const (p : ℝ) (a : Fin n → ℝ) (c : ℝ) : vp p (fun i => a i - c) = vp p a := by
  funext ij
  simp only [vp]
  congr 2
  ring

/-- `t • v(a)` is again in the range of `v` (the range is a cone). -/
lemma smul_vp_mem {p : ℝ} (hp : 0 < p) (t : ℝ) (ht : 0 ≤ t) (a : Fin n → ℝ) :
    t • vp p a ∈ range (vp (n := n) p) := by
  refine ⟨fun i => t ^ (1 / p) * a i, ?_⟩
  rw [vp_smul _ (Real.rpow_nonneg ht _), ← Real.rpow_mul ht, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

lemma vp_zero {p : ℝ} (hp : 0 < p) : vp p (fun _ : Fin n => (0 : ℝ)) = 0 := by
  funext ij
  simp [vp, Real.zero_rpow hp.ne']

/-- The normalised configurations: entries summing to one, coordinates in `[-1, 1]`. -/
def S1 (p : ℝ) : Set (Fin n → ℝ) := {a | ell (vp p a) = 1 ∧ ∀ i, |a i| ≤ 1}

lemma isCompact_S1 {p : ℝ} (hp : 0 ≤ p) : IsCompact (S1 (n := n) p) := by
  have hcube : IsCompact (univ.pi fun _ : Fin n => Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  refine hcube.of_isClosed_subset ?_ ?_
  · apply IsClosed.inter
    · exact isClosed_eq (continuous_ell.comp (continuous_vp hp)) continuous_const
    · have : {a : Fin n → ℝ | ∀ i, |a i| ≤ 1} = ⋂ i, {a | |a i| ≤ 1} := by ext a; simp
      show IsClosed {a : Fin n → ℝ | ∀ i, |a i| ≤ 1}
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  · intro a ha i _
    exact abs_le.mp (ha.2 i)

/-- A configuration with `ℓ(v(a)) > 0` is a positive multiple of a normalised one. -/
lemma normalise {p : ℝ} (hp : 0 < p) (i0 : Fin n) (a : Fin n → ℝ) (hL : 0 < ell (vp p a)) :
    ∃ b ∈ S1 p, vp p a = ell (vp p a) • vp p b := by
  set L := ell (vp p a) with hLdef
  set s := L ^ (-(1 / p)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL.le _
  have hsp : s ^ p = L⁻¹ := by
    rw [hs, ← Real.rpow_mul hL.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  set b : Fin n → ℝ := fun i => s * (a i - a i0)
  have hvb : vp p b = L⁻¹ • vp p a := by
    rw [show b = fun i => s * ((fun j => a j - a i0) i) from rfl, vp_smul _ hs0, vp_sub_const, hsp]
  have hellb : ell (vp p b) = 1 := by
    rw [hvb]
    simp only [ell, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hL.ne'
  refine ⟨b, ⟨hellb, fun i => ?_⟩, ?_⟩
  · have hb0 : b i0 = 0 := by simp [b]
    have hle : vp p b (i, i0) ≤ ell (vp p b) :=
      Finset.single_le_sum (f := vp p b) (fun ij _ => vp_nonneg p b ij) (Finset.mem_univ (i, i0))
    rw [hellb] at hle
    simp only [vp, hb0, sub_zero] at hle
    by_contra h
    push_neg at h
    have := Real.one_lt_rpow h hp
    linarith
  · rw [hvb, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

/-- Every `v(a)` is a nonnegative multiple of `v(b)` for some normalised `b`. -/
lemma rep {p : ℝ} (hp : 0 < p) (i0 : Fin n) (b0 : Fin n → ℝ) (hb0 : b0 ∈ S1 p) (a : Fin n → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ b ∈ S1 p, vp p a = L • vp p b := by
  rcases (ell_vp_nonneg p a).lt_or_eq with hL | hL
  · obtain ⟨b, hb, h⟩ := normalise hp i0 a hL
    exact ⟨_, hL.le, b, hb, h⟩
  · refine ⟨0, le_rfl, b0, hb0, ?_⟩
    rw [zero_smul]
    funext ij
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ij _ => vp_nonneg p a ij)).mp hL.symm
    exact h0 ij (Finset.mem_univ _)

lemma S1_nonempty {p : ℝ} (hp : 0 < p) (hn : 2 ≤ n) : (S1 (n := n) p).Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let a : Fin n → ℝ := fun i => if i = i1 then 1 else 0
  have hpos : 0 < ell (vp p a) := by
    have hle : vp p a (i1, i0) ≤ ell (vp p a) :=
      Finset.single_le_sum (f := vp p a) (fun ij _ => vp_nonneg p a ij) (Finset.mem_univ (i1, i0))
    have h10 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have : vp p a (i1, i0) = 1 := by simp [vp, a, h10]
    linarith
  obtain ⟨b, hb, -⟩ := normalise hp i0 a hpos
  exact ⟨b, hb⟩

/-- Nonnegative combinations of `m` normalised vectors `v(a_k)`. -/
def P (p : ℝ) (m : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {W | ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧ ∃ a : Fin m → Fin n → ℝ, (∀ k, a k ∈ S1 p) ∧
    W = ∑ k, c k • vp p (a k)}

lemma isClosed_P {p : ℝ} (hp : 0 ≤ p) (m : ℕ) : IsClosed (P (n := n) p m) := by
  rw [← closure_subset_iff_isClosed]
  intro V hV
  set L := ell V + 1
  let Ψ : (Fin m → ℝ) × (Fin m → Fin n → ℝ) → (Fin n × Fin n → ℝ) := fun q => ∑ k, q.1 k • vp p (q.2 k)
  have hΨ : Continuous Ψ := by
    refine continuous_finset_sum _ fun k _ => ?_
    exact ((continuous_apply k).comp continuous_fst).smul
      ((continuous_vp hp).comp ((continuous_apply k).comp continuous_snd))
  let T := (univ.pi fun _ : Fin m => Icc (0 : ℝ) L) ×ˢ (univ.pi fun _ : Fin m => S1 (n := n) p)
  have hT : IsCompact T :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_S1 hp)
  have hU : IsOpen {W : Fin n × Fin n → ℝ | ell W < L} := isOpen_lt continuous_ell continuous_const
  have h1 : V ∈ closure ({W | ell W < L} ∩ P p m) :=
    hU.inter_closure ⟨show ell V < L by simp [L], hV⟩
  have h2 : {W | ell W < L} ∩ P p m ⊆ Ψ '' T := by
    rintro W ⟨hWL, c, hc, a, ha, rfl⟩
    refine ⟨(c, a), ⟨fun k _ => ⟨hc k, ?_⟩, fun k _ => ha k⟩, rfl⟩
    have hell : ell (∑ k, c k • vp p (a k)) = ∑ k, c k := by
      rw [ell_sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [(ha k).1, mul_one]
    have : c k ≤ ∑ k, c k := Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ k)
    simp only [mem_setOf_eq, hell] at hWL
    linarith
  obtain ⟨q, hq, hqV⟩ := closure_minimal h2 (hT.image hΨ).isClosed h1
  exact ⟨q.1, fun k => (hq.1 k (mem_univ _)).1, q.2, fun k => hq.2 k (mem_univ _), hqV.symm⟩

/-- Carathéodory: the convex hull of the cone `range v` lies in `P p (n * n + 1)`. -/
lemma hull_subset {p : ℝ} (hp : 0 < p) (hn : 2 ≤ n) :
    convexHull ℝ (range (vp (n := n) p)) ⊆ P p (n * n + 1) := by
  intro x hx
  obtain ⟨ι, _, z, w, hz, hai, hw, -, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ n * n + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h2
    omega
  obtain ⟨b0, hb0⟩ := S1_nonempty hp hn
  have i0 : Fin n := ⟨0, by omega⟩
  have hrep : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∃ b ∈ S1 p, z i = L • vp p b := fun i => by
    obtain ⟨a, ha⟩ := hz ⟨i, rfl⟩
    obtain ⟨L, hL, b, hb, h⟩ := rep hp i0 b0 hb0 a
    exact ⟨L, hL, b, hb, ha ▸ h⟩
  choose L hL b hb hzb using hrep
  let σ : ι ⊕ Fin (n * n + 1 - Fintype.card ι) ≃ Fin (n * n + 1) :=
    (Equiv.sumCongr (Fintype.equivFin ι) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let c' : ι ⊕ Fin (n * n + 1 - Fintype.card ι) → ℝ := Sum.elim (fun i => w i * L i) (fun _ => 0)
  let a' : ι ⊕ Fin (n * n + 1 - Fintype.card ι) → Fin n → ℝ := Sum.elim b (fun _ => b0)
  refine ⟨fun k => c' (σ.symm k), fun k => ?_, fun k => a' (σ.symm k), fun k => ?_, ?_⟩
  · show 0 ≤ c' (σ.symm k)
    generalize σ.symm k = s
    rcases s with i | j
    · exact mul_nonneg (hw i).le (hL i)
    · exact le_rfl
  · show a' (σ.symm k) ∈ S1 p
    generalize σ.symm k = s
    rcases s with i | j
    · exact hb i
    · exact hb0
  · rw [← hsum, ← Equiv.sum_comp σ]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, c', a', Sum.elim_inl, Sum.elim_inr,
      zero_smul, Finset.sum_const_zero, add_zero, hzb, smul_smul]

lemma rpow_scale {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) (s t : ℝ) :
    |c ^ (1 / p) * s - c ^ (1 / p) * t| ^ p = c * |s - t| ^ p := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc _),
    Real.mul_rpow (Real.rpow_nonneg hc _) (abs_nonneg _), ← Real.rpow_mul hc, one_div,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- The `p`-th power of the `L_p` distance as an integral of the representatives. -/
lemma norm_rpow_eq_integral {p : ℝ} (hp : 1 < p) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x y : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖x - y‖ ^ p = ∫ ω, |(x : Ω → ℝ) ω - (y : Ω → ℝ) ω| ^ p ∂μ := by
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hI : 0 ≤ ∫ ω, ‖((x - y : Lp ℝ (ENNReal.ofReal p) μ) : Ω → ℝ) ω‖ ^ p ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top (Lp.memLp _), hpt,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI (by linarith)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub x y] with ω hω
  rw [hω, Pi.sub_apply, Real.norm_eq_abs]

/-- **Ball's theorem** (with `n * n + 1` coordinates): every `n` points of `L_p(μ)`, `p > 1`, `n ≥ 2`, are the
image of an isometric embedding into `ℓ_p^{n * n + 1}`, written with the `p`-th powers of the distances. -/
theorem ball_isometric {p : ℝ} (hp : 1 < p) (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) :
    ∃ y : Fin n → Fin (n * n + 1) → ℝ, ∀ i j, ∑ k, |y i k - y j k| ^ p = ‖x i - x j‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpne : ENNReal.ofReal p ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  set f : Fin n → Ω → ℝ := fun i => (x i : Ω → ℝ)
  set g : Ω → Fin n × Fin n → ℝ := fun ω => vp p (fun i => f i ω)
  have hgi : ∀ ij : Fin n × Fin n, Integrable (fun ω => g ω ij) μ := by
    rintro ⟨i, j⟩
    have h := (Lp.memLp (x i - x j)).integrable_norm_rpow hpne ENNReal.ofReal_ne_top
    rw [hpt] at h
    refine h.congr ?_
    filter_upwards [Lp.coeFn_sub (x i) (x j)] with ω hω
    simp only [g, vp, f, hω, Pi.sub_apply, Real.norm_eq_abs]
  have hg : Integrable g μ := Integrable.of_eval hgi
  set V := ∫ ω, g ω ∂μ
  have hV : ∀ i j, V (i, j) = ‖x i - x j‖ ^ p := fun i j => by
    show (∫ ω, g ω ∂μ) (i, j) = _
    rw [eval_integral hgi, norm_rpow_eq_integral hp]
    rfl
  set K := range (vp (n := n) p)
  -- `V` lies in the closure of the convex hull of the cone `K` (Hahn–Banach).
  have hVcl : V ∈ closure (convexHull ℝ K) := by
    by_contra hnot
    obtain ⟨φ, u, hφs, huV⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ K).closure isClosed_closure hnot
    have hu : 0 < u := by
      have h0 : (0 : Fin n × Fin n → ℝ) ∈ closure (convexHull ℝ K) :=
        subset_closure (subset_convexHull ℝ K ⟨fun _ => 0, vp_zero hp0⟩)
      simpa using hφs 0 h0
    have hφK : ∀ a : Fin n → ℝ, φ (vp p a) ≤ 0 := by
      intro a
      by_contra hpos
      push_neg at hpos
      have hmem : (u / φ (vp p a)) • vp p a ∈ closure (convexHull ℝ K) :=
        subset_closure (subset_convexHull ℝ K (smul_vp_mem hp0 _ (div_nonneg hu.le hpos.le) a))
      have := hφs _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
      exact lt_irrefl _ this
    have hφV : φ V ≤ 0 := by
      rw [show φ V = ∫ ω, φ (g ω) ∂μ from (φ.integral_comp_comm hg).symm]
      exact integral_nonpos fun ω => hφK _
    linarith
  have hVP : V ∈ P p (n * n + 1) := closure_minimal (hull_subset hp0 hn) (isClosed_P hp0.le _) hVcl
  obtain ⟨c, hc, a, -, hVeq⟩ := hVP
  refine ⟨fun i k => c k ^ (1 / p) * a k i, fun i j => ?_⟩
  rw [← hV i j, hVeq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vp]
  exact Finset.sum_congr rfl fun k _ => rpow_scale hp0 (hc k) _ _

end BallLp

#print axioms BallLp.ball_isometric
