import Closure.LiebThirring
import Closure.LiebThirringSobolev

/-!
# O133, reader C: complete negative eigensystems exist (run 2026-12-03T2228Z)

Proves the two named bridges of `LTClosure` (run 2026-12-03T0428Z) that carried four of reader C's
seven readings: `CSystemAt γ W` (a complete `ReaderC.NegEigSystem` whose trace reaches the frozen
`negativeMoment`) for every admissible `W`, in particular the equality potential, and
`CLowestSystem γ` (a complete system with a lowest eigenvalue below any given one).

No spectral theorem is used; the frozen sharp bound itself does the work.
1. For admissible `W` the frozen moment is finite (frozen inequality, finite potential mass).
2. Every finite orthonormal family of eigenfunctions with negative eigenvalues is counted by the
   frozen moment (`famC_le`), so at each `μ < 0` the orthonormal eigenfamilies have bounded size;
   `dim μ` is the largest size, `E μ` a family of that size.
3. A maximal family is complete (`parseval`): for an eigenfunction `u` at `μ`, the remainder
   `u - Σ ⟨u, e_i⟩ e_i` is an eigenfunction at `μ` orthogonal to the family; if it had nonzero norm,
   normalised it would extend the family. So `‖u‖² = Σ |⟨e_i, u⟩|²`.
4. Eigenfunctions at different eigenvalues are orthogonal (the form is Hermitian), so the families
   `E μ`, `μ < 0`, assemble into a complete `NegEigSystem` indexed by `Σ μ, Fin (dim μ)`
   (`theSystem`), whose trace is at least every finite family's sum, hence at least the frozen
   supremum (`csystem`).
5. Below any eigenvalue `-k²` there are finitely many eigenvalues (each adds at least `k^{2γ}` to an
   orthonormal family), so a lowest one exists (`clowest`).

Linear combinations need the integrals of the form to be honest (no Bochner junk): that is the
Sobolev embedding of run 2026-12-03T0428Z (`LTClosureSobolev.audit_form_integrable_uncond`).
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LTSystem

open LTClosure

abbrev CH := ReaderC.H1

/-! ## 1. Linear structure on reader C's `H1` -/

/-- Finite linear combination `Σ c_i e_i`. -/
noncomputable def lc {n : ℕ} (c : Fin n → ℂ) (e : Fin n → CH) : CH where
  val := fun x => ∑ i, c i * (e i).val x
  der := fun x => ∑ i, c i * (e i).der x
  memL2 := memLp_finsetSum _ fun i _ => ((e i).memL2.const_mul (c i))
  memL2der := memLp_finsetSum _ fun i _ => ((e i).memL2der.const_mul (c i))
  weak := fun φ hφ hs => by
    have h1 : ∀ i, Integrable (fun x => (e i).val x * deriv φ x) volume := fun i =>
      (weak_integrands_integrable (toF (e i)) φ hφ hs).1
    have h2 : ∀ i, Integrable (fun x => (e i).der x * φ x) volume := fun i =>
      (weak_integrands_integrable (toF (e i)) φ hφ hs).2
    have e1 : (fun x => (∑ i, c i * (e i).val x) * deriv φ x) =
        fun x => ∑ i, c i * ((e i).val x * deriv φ x) := by
      funext x; rw [Finset.sum_mul]; congr 1; funext i; ring
    have e2 : (fun x => (∑ i, c i * (e i).der x) * φ x) =
        fun x => ∑ i, c i * ((e i).der x * φ x) := by
      funext x; rw [Finset.sum_mul]; congr 1; funext i; ring
    rw [e1, e2, integral_finsetSum _ fun i _ => (h1 i).const_mul (c i),
      integral_finsetSum _ fun i _ => (h2 i).const_mul (c i), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, (e i).weak φ hφ hs]; ring

/-! ## 2. The form and the pairing -/

lemma ip_integrable (u φ : CH) :
    Integrable (fun x => u.val x * conj (φ.val x)) volume :=
  u.memL2.integrable_mul (q := 2) φ.memL2.star

lemma der_integrable (u φ : CH) :
    Integrable (fun x => u.der x * conj (φ.der x)) volume :=
  u.memL2der.integrable_mul (q := 2) φ.memL2der.star

lemma W_integrable {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) (u φ : CH) :
    Integrable (fun x => (W x : ℂ) * u.val x * conj (φ.val x)) volume := by
  refine (LTClosureSobolev.audit_form_integrable_uncond hγ hW (toF φ) (toF u)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [toF, Complex.star_def]; ring

lemma ip_lc {n : ℕ} (c : Fin n → ℂ) (e : Fin n → CH) (φ : CH) :
    ReaderC.ip (lc c e) φ = ∑ i, c i * ReaderC.ip (e i) φ := by
  unfold ReaderC.ip lc
  dsimp only
  have : (fun x => (∑ i, c i * (e i).val x) * conj (φ.val x)) =
      fun x => ∑ i, c i * ((e i).val x * conj (φ.val x)) := by
    funext x; rw [Finset.sum_mul]; congr 1; funext i; ring
  rw [this, integral_finsetSum _ fun i _ => (ip_integrable (e i) φ).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma bForm_lc {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) {n : ℕ} (c : Fin n → ℂ) (e : Fin n → CH)
    (φ : CH) : ReaderC.bForm W (lc c e) φ = ∑ i, c i * ReaderC.bForm W (e i) φ := by
  unfold ReaderC.bForm lc
  dsimp only
  have a1 : (fun x => (∑ i, c i * (e i).der x) * conj (φ.der x)) =
      fun x => ∑ i, c i * ((e i).der x * conj (φ.der x)) := by
    funext x; rw [Finset.sum_mul]; congr 1; funext i; ring
  have a2 : (fun x => (W x : ℂ) * (∑ i, c i * (e i).val x) * conj (φ.val x)) =
      fun x => ∑ i, c i * ((W x : ℂ) * (e i).val x * conj (φ.val x)) := by
    funext x; rw [Finset.mul_sum, Finset.sum_mul]; congr 1; funext i; ring
  rw [a1, a2, integral_finsetSum _ fun i _ => (der_integrable (e i) φ).const_mul (c i),
    integral_finsetSum _ fun i _ => (W_integrable hγ hW (e i) φ).const_mul (c i),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul]; ring


lemma ip_conj (u φ : CH) : conj (ReaderC.ip u φ) = ReaderC.ip φ u := by
  rw [ip_eq, ip_eq, P_conj]

lemma bForm_conj (W : ℝ → ℝ) (u φ : CH) :
    conj (ReaderC.bForm W u φ) = ReaderC.bForm W φ u := by
  rw [bForm_eq, bForm_eq, S_conj]

/-- `⟨u, u⟩ = ∫ ‖u‖²` (real, nonnegative). -/
lemma ip_self (u : CH) : ReaderC.ip u u = ((∫ x, ‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  unfold ReaderC.ip
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sq_integrable (u : CH) : Integrable (fun x => ‖u.val x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm u.memL2.aestronglyMeasurable).1 u.memL2

lemma lintegral_eq (u : CH) :
    ∫⁻ x, ENNReal.ofReal (‖u.val x‖ ^ 2) = ENNReal.ofReal (ReaderC.ip u u).re := by
  rw [ip_self, Complex.ofReal_re,
    ofReal_integral_eq_lintegral_ofReal (sq_integrable u)
      (Filter.Eventually.of_forall fun x => by positivity)]

/-! ## 3. Eigenfunctions -/

/-- Reader C's eigenfunction condition at the eigenvalue `μ`. -/
def IsEig (W : ℝ → ℝ) (μ : ℝ) (u : CH) : Prop :=
  ∀ φ : CH, ReaderC.bForm W u φ = (μ : ℂ) * ReaderC.ip u φ

/-- Orthonormal finite family, reader C's pairing. -/
def ON {n : ℕ} (e : Fin n → CH) : Prop :=
  ∀ i j, ReaderC.ip (e i) (e j) = if i = j then 1 else 0

lemma eig_orth {W : ℝ → ℝ} {μ ν : ℝ} {u v : CH} (hu : IsEig W μ u) (hv : IsEig W ν v)
    (hne : μ ≠ ν) : ReaderC.ip u v = 0 := by
  have h1 := hu v
  have h2 := congrArg conj (hv u)
  rw [bForm_conj, map_mul, Complex.conj_ofReal, ip_conj] at h2
  have : ((μ : ℂ) - ν) * ReaderC.ip u v = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hne
  · exact h

lemma eig_lc {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) {μ : ℝ} {n : ℕ} (c : Fin n → ℂ) (e : Fin n → CH)
    (he : ∀ i, IsEig W μ (e i)) : IsEig W μ (lc c e) := by
  intro φ
  rw [bForm_lc hγ hW, ip_lc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he i φ]; ring

lemma ip_lc_on {n : ℕ} (c : Fin n → ℂ) {e : Fin n → CH} (he : ON e) (j : Fin n) :
    ReaderC.ip (lc c e) (e j) = c j := by
  have he' : ∀ i j, ReaderC.ip (e i) (e j) = if i = j then 1 else 0 := he
  rw [ip_lc]
  simp [he']

/-- A reader-C eigenfunction is a frozen one (`eigC_to_F`), and back. -/
lemma eigF_to_C {W : ℝ → ℝ} {k : ℝ} {u : OAI.SharpLiebThirring.H1}
    (h : OAI.SharpLiebThirring.IsNegativeEigenfunction W k u) : IsEig W (-(k ^ 2)) (ofF u) := by
  intro φ
  rw [bForm_eq, ip_eq]
  have := h.2 (toF φ)
  simpa [toF, ofF] using this


/-! ## 4. The frozen moment counts every finite orthonormal eigenfamily, and is finite -/

lemma famC_le (γ : ℝ) (hγ : 0 ≤ γ) {W : ℝ → ℝ} {n : ℕ} (e : Fin n → CH) (m : Fin n → ℝ)
    (hon : ON e) (hneg : ∀ i, m i < 0) (heig : ∀ i, IsEig W (m i) (e i)) :
    ∑ i, ENNReal.ofReal (|m i| ^ γ) ≤ OAI.SharpLiebThirring.negativeMoment γ W := by
  refine le_iSup_of_le n (le_iSup_of_le (fun j => toF (e j))
    (le_iSup_of_le (fun j => Real.sqrt (-m j)) (le_iSup_of_le ?_ (le_iSup_of_le
      (fun j => eigC_to_F (hneg j) (heig j)) (le_of_eq ?_)))))
  · intro a b
    rw [← ip_eq, hon]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith [hneg j]), abs_of_neg (hneg j)]

lemma moment_ne_top {γ : ℝ} (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) :
    OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤ := by
  refine (lt_of_le_of_lt ((OAI.SharpLiebThirring.sharp_lieb_thirring γ h1 h2).1 W hW) ?_).ne
  rw [(mass_eq_ofReal (by linarith) hW.1 hW.2).1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma nat_le_floor {n : ℕ} {a : ℝ} (ha : 0 < a) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : (n : ℝ≥0∞) * ENNReal.ofReal a ≤ M) : n ≤ ⌊M.toReal / a⌋₊ := by
  have := ENNReal.toReal_mono hM h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha.le] at this
  exact Nat.le_floor ((le_div_iff₀ ha).2 this)

/-! ## 5. Maximal orthonormal eigenfamilies -/

/-- There is an orthonormal family of `n` eigenfunctions at `μ`. -/
def Pfam (W : ℝ → ℝ) (μ : ℝ) (n : ℕ) : Prop :=
  ∃ e : Fin n → CH, ON e ∧ ∀ i, IsEig W μ (e i)

lemma pfam_zero (W : ℝ → ℝ) (μ : ℝ) : Pfam W μ 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma pfam_le_floor {γ : ℝ} (hγ : 0 ≤ γ) {W : ℝ → ℝ} {μ : ℝ} (hμ : μ < 0) {n : ℕ}
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) (h : Pfam W μ n) :
    n ≤ ⌊(OAI.SharpLiebThirring.negativeMoment γ W).toReal / |μ| ^ γ⌋₊ := by
  obtain ⟨e, hon, he⟩ := h
  have hb := famC_le γ hγ e (fun _ => μ) hon (fun _ => hμ) he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  exact nat_le_floor (Real.rpow_pos_of_pos (abs_pos.2 hμ.ne) γ) hfin hb

open Classical in
/-- The largest size of an orthonormal eigenfamily at `μ` (bounded by the frozen moment). -/
@[irreducible] noncomputable def dim (γ : ℝ) (W : ℝ → ℝ) (μ : ℝ) : ℕ :=
  Nat.findGreatest (Pfam W μ) ⌊(OAI.SharpLiebThirring.negativeMoment γ W).toReal / |μ| ^ γ⌋₊

lemma dim_spec (γ : ℝ) (W : ℝ → ℝ) (μ : ℝ) : Pfam W μ (dim γ W μ) := by
  classical
  unfold dim
  exact Nat.findGreatest_spec (Nat.zero_le _) (pfam_zero W μ)

lemma le_dim {γ : ℝ} (hγ : 0 ≤ γ) {W : ℝ → ℝ} {μ : ℝ} (hμ : μ < 0) {n : ℕ}
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) (h : Pfam W μ n) : n ≤ dim γ W μ := by
  classical
  unfold dim
  exact Nat.le_findGreatest (pfam_le_floor hγ hμ hfin h) h

/-- A maximal orthonormal eigenfamily at `μ`. -/
noncomputable def E (γ : ℝ) (W : ℝ → ℝ) (μ : ℝ) : Fin (dim γ W μ) → CH :=
  (dim_spec γ W μ).choose

lemma E_on (γ : ℝ) (W : ℝ → ℝ) (μ : ℝ) : ON (E γ W μ) := (dim_spec γ W μ).choose_spec.1

lemma E_eig (γ : ℝ) (W : ℝ → ℝ) (μ : ℝ) (i : Fin (dim γ W μ)) : IsEig W μ (E γ W μ i) :=
  (dim_spec γ W μ).choose_spec.2 i


/-! ## 6. A maximal family is complete (Parseval) -/

lemma ip_lc_right {n : ℕ} (c : Fin n → ℂ) (e : Fin n → CH) (φ : CH) :
    ReaderC.ip φ (lc c e) = ∑ i, conj (c i) * ReaderC.ip φ (e i) := by
  rw [← ip_conj, ip_lc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ip_conj]

lemma ip_val_congr {u u' φ : CH} (h : u.val =ᵐ[volume] u'.val) :
    ReaderC.ip u φ = ReaderC.ip u' φ :=
  integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

lemma ip_val_congr' {u φ φ' : CH} (h : φ.val =ᵐ[volume] φ'.val) :
    ReaderC.ip u φ = ReaderC.ip u φ' :=
  integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

lemma maximal_complete {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) {μ : ℝ} {n : ℕ} (e : Fin n → CH) (hon : ON e)
    (he : ∀ i, IsEig W μ (e i)) (hmax : ¬ Pfam W μ (n + 1)) (u : CH) (hu : IsEig W μ u) :
    ∫⁻ x, ENNReal.ofReal (‖u.val x‖ ^ 2) = ∑ i, ENNReal.ofReal (‖ReaderC.ip (e i) u‖ ^ 2) := by
  set c : Fin n → ℂ := fun i => ReaderC.ip u (e i) with hc
  set w : CH := lc (Fin.cons 1 (fun i => -c i)) (Fin.cons u e) with hw
  have hweig : IsEig W μ w := by
    refine eig_lc hγ hW _ _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hu
    · simpa using he j
  have hwe : ∀ j, ReaderC.ip w (e j) = 0 := by
    intro j
    have hon' : ∀ i j, ReaderC.ip (e i) (e j) = if i = j then 1 else 0 := hon
    rw [hw, ip_lc, Fin.sum_univ_succ]
    simp [hon', hc]
  -- the remainder has zero norm, else it extends the family
  have hs : ∫ x, ‖w.val x‖ ^ 2 = 0 := by
    by_contra hs0
    have hspos : 0 < ∫ x, ‖w.val x‖ ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun x => by positivity) (Ne.symm hs0)
    set a : ℂ := (((Real.sqrt (∫ x, ‖w.val x‖ ^ 2))⁻¹ : ℝ) : ℂ) with ha
    set w' : CH := lc (fun _ : Fin 1 => a) (fun _ => w) with hw'
    have hw'eig : IsEig W μ w' := eig_lc hγ hW _ _ fun _ => hweig
    have hw'e : ∀ j, ReaderC.ip w' (e j) = 0 := by
      intro j; rw [hw', ip_lc]; simp [hwe j]
    have hw'w' : ReaderC.ip w' w' = 1 := by
      rw [hw', ip_lc, ip_lc_right]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [ip_self, ha, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← sq, inv_pow, Real.sq_sqrt hspos.le, inv_mul_cancel₀ hspos.ne', Complex.ofReal_one]
    apply hmax
    refine ⟨Fin.cons w' e, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hw'w']
      · simp [hw'e j', (Fin.succ_ne_zero j').symm]
      · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, if_false]
        rw [← ip_conj, hw'e i', map_zero]
      · simpa [Fin.succ_inj] using hon i' j'
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hw'eig
      · simpa using he j
  -- so `u = Σ c_i e_i` almost everywhere
  have hw0 : ∀ᵐ x ∂volume, w.val x = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) (sq_integrable w)).1 hs
    filter_upwards [this] with x hx
    simpa using hx
  have hu_ae : u.val =ᵐ[volume] (lc c e).val := by
    filter_upwards [hw0] with x hx
    have : w.val x = u.val x - (lc c e).val x := by
      simp only [hw, lc, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
        Finset.sum_neg_distrib]
      ring
    rw [this] at hx
    exact sub_eq_zero.1 hx
  have hip : ReaderC.ip u u = ∑ i, c i * conj (c i) := by
    rw [ip_val_congr hu_ae, ip_val_congr' hu_ae, ip_lc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ip_conj, ip_lc_on c hon]
  rw [lintegral_eq, hip, Complex.re_sum, ← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← ip_conj, Complex.norm_conj]


/-! ## 7. The complete system -/

/-- Index set: a negative eigenvalue and a position in its maximal family. -/
abbrev Idx (γ : ℝ) (W : ℝ → ℝ) : Type := Σ a : {μ : ℝ // μ < 0}, Fin (dim γ W a.1)

lemma dim_max {γ : ℝ} (hγ : 0 ≤ γ) {W : ℝ → ℝ} {μ : ℝ} (hμ : μ < 0)
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) : ¬ Pfam W μ (dim γ W μ + 1) :=
  fun h => by have := le_dim hγ hμ hfin h; omega

/-- The maximal families `E μ`, `μ < 0`, assembled: a complete `NegEigSystem` in reader C's sense. -/
noncomputable def theSystem {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W)
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) : ReaderC.NegEigSystem W (Idx γ W) where
  eval p := p.1.1
  efun p := E γ W p.1.1 p.2
  neg p := p.1.2
  eig p := E_eig γ W p.1.1 p.2
  orth p q := by
    obtain ⟨⟨μ, hμ⟩, i⟩ := p
    obtain ⟨⟨ν, hν⟩, j⟩ := q
    by_cases h : μ = ν
    · subst h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact E_on γ W μ i j
    · rw [if_neg (by simp [h])]
      exact eig_orth (E_eig γ W μ i) (E_eig γ W ν j) h
  complete μ u hμ hu := by
    classical
    rw [ENNReal.tsum_sigma']
    have hstep : ∀ a : {μ : ℝ // μ < 0},
        (∑' b : Fin (dim γ W a.1), if a.1 = μ then
          ENNReal.ofReal (‖ReaderC.ip (E γ W a.1 b) u‖ ^ 2) else 0) =
        if a = ⟨μ, hμ⟩ then ∑ b : Fin (dim γ W μ), ENNReal.ofReal (‖ReaderC.ip (E γ W μ b) u‖ ^ 2)
          else 0 := by
      intro a
      by_cases ha : a = ⟨μ, hμ⟩
      · subst ha; simp [tsum_fintype]
      · have : a.1 ≠ μ := fun h => ha (Subtype.ext h)
        simp [ha, this]
    rw [tsum_congr hstep, tsum_ite_eq]
    exact maximal_complete hγ hW (E γ W μ) (E_on γ W μ) (E_eig γ W μ)
      (dim_max (by linarith) hμ hfin) u hu

/-- The trace of the system reaches the frozen supremum. -/
lemma system_ge {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W)
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) :
    OAI.SharpLiebThirring.negativeMoment γ W ≤
      ∑' p, ENNReal.ofReal (|(theSystem hγ hW hfin).eval p| ^ γ) := by
  classical
  have hγ0 : 0 ≤ γ := by linarith
  refine iSup_le fun N => iSup_le fun f => iSup_le fun k => iSup_le fun hon => iSup_le fun heig => ?_
  have kpos : ∀ i, 0 < k i := fun i => (heig i).1
  have mneg : ∀ i, -(k i ^ 2) < 0 := fun i => by nlinarith [kpos i]
  let g : Fin N → {μ : ℝ // μ < 0} := fun i => ⟨-(k i ^ 2), mneg i⟩
  let F : {μ : ℝ // μ < 0} → ℝ≥0∞ := fun a => ENNReal.ofReal (|a.1| ^ γ)
  have hsum : ∑ i, ENNReal.ofReal (k i) ^ (2 * γ) = ∑ i, F (g i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, g]
    rw [termEq (kpos i).le hγ0, abs_neg, abs_of_nonneg (sq_nonneg _)]
  rw [hsum, Finset.sum_comp]
  -- each fibre is an orthonormal eigenfamily at its eigenvalue
  have hfib : ∀ b ∈ Finset.univ.image g,
      (Finset.univ.filter fun i => g i = b).card ≤ dim γ W b.1 := by
    intro b _
    set s := Finset.univ.filter fun i => g i = b with hs
    refine le_dim hγ0 b.2 hfin ⟨fun j => ofF (f (s.equivFin.symm j)), ?_, ?_⟩
    · intro a a'
      rw [ip_eq]
      change OAI.SharpLiebThirring.l2Pairing (f (s.equivFin.symm a')) (f (s.equivFin.symm a)) = _
      rw [hon]
      by_cases h : a = a'
      · subst h; simp
      · have : (s.equivFin.symm a' : Fin N) ≠ s.equivFin.symm a := fun h' =>
          h (s.equivFin.symm.injective (Subtype.ext h')).symm
        simp [h, this]
    · intro j
      have hj := (Finset.mem_filter.1 (s.equivFin.symm j).2).2
      have hb : -(k (s.equivFin.symm j) ^ 2) = b.1 := by rw [← hj]
      rw [← hb]
      exact eigF_to_C (heig _)
  calc ∑ b ∈ Finset.univ.image g, (Finset.univ.filter fun i => g i = b).card • F b
      ≤ ∑ b ∈ Finset.univ.image g, dim γ W b.1 • F b :=
        Finset.sum_le_sum fun b hb => nsmul_le_nsmul_left zero_le (hfib b hb)
    _ = ∑ p ∈ (Finset.univ.image g).sigma (fun a => (Finset.univ : Finset (Fin (dim γ W a.1)))),
          F p.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp
    _ ≤ ∑' p : Idx γ W, F p.1 := ENNReal.sum_le_tsum _
    _ = ∑' p, ENNReal.ofReal (|(theSystem hγ hW hfin).eval p| ^ γ) := tsum_congr fun p => rfl

/-! ## 8. A lowest eigenvalue -/

lemma finite_below {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) {κ : ℝ} (hκ : κ < 0) :
    {a : {μ : ℝ // μ < 0} | a.1 ≤ κ ∧ 0 < dim γ W a.1}.Finite := by
  classical
  have hγ0 : 0 ≤ γ := by linarith
  have hc : 0 < |κ| ^ γ := Real.rpow_pos_of_pos (abs_pos.2 hκ.ne) γ
  by_contra hinf
  obtain ⟨T, hTS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (⌊(OAI.SharpLiebThirring.negativeMoment γ W).toReal / |κ| ^ γ⌋₊ + 1)
  have hmem : ∀ a ∈ T, a.1 ≤ κ ∧ 0 < dim γ W a.1 := fun a ha => hTS ha
  let el : Fin T.card → {μ : ℝ // μ < 0} := fun j => (T.equivFin.symm j : _)
  let fam : Fin T.card → CH := fun j => E γ W (el j).1 ⟨0, (hmem _ (T.equivFin.symm j).2).2⟩
  have hon : ON fam := by
    intro i j
    by_cases h : i = j
    · subst h; simp only [fam, if_true]; rw [E_on]; simp
    · have hne : (el i).1 ≠ (el j).1 := fun h' => h (T.equivFin.symm.injective
        (Subtype.ext (Subtype.ext h')))
      rw [if_neg h]
      exact eig_orth (E_eig _ _ _ _) (E_eig _ _ _ _) hne
  have hb := famC_le γ hγ0 fam (fun j => (el j).1) hon (fun j => (el j).2)
    (fun j => E_eig _ _ _ _)
  have hlow : ∀ j ∈ Finset.univ, ENNReal.ofReal (|κ| ^ γ) ≤ ENNReal.ofReal (|(el j).1| ^ γ) := by
    intro j _
    have h1 := (hmem _ (T.equivFin.symm j).2).1
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (abs_nonneg _) _ hγ0
    rw [abs_of_neg hκ, abs_of_neg (el j).2]; linarith
  have := (Finset.card_nsmul_le_sum _ _ _ hlow).trans hb
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have := nat_le_floor hc hfin this
  omega

lemma system_lowest {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W)
    (hfin : OAI.SharpLiebThirring.negativeMoment γ W ≠ ⊤) (u : OAI.SharpLiebThirring.H1) (k : ℝ)
    (hn : OAI.SharpLiebThirring.l2Pairing u u = 1)
    (he : OAI.SharpLiebThirring.IsNegativeEigenfunction W k u) :
    ∃ i : Idx γ W, (∀ j, (theSystem hγ hW hfin).eval i ≤ (theSystem hγ hW hfin).eval j) ∧
      (theSystem hγ hW hfin).eval i ≤ -(k ^ 2) := by
  classical
  have hγ0 : 0 ≤ γ := by linarith
  have hκ : -(k ^ 2) < 0 := by nlinarith [he.1]
  have hdim : 1 ≤ dim γ W (-(k ^ 2)) := by
    refine le_dim hγ0 hκ hfin ⟨fun _ => ofF u, ?_, fun _ => eigF_to_C he⟩
    intro i j
    rw [Subsingleton.elim i j, if_pos rfl, ip_eq]
    exact hn
  have hfS := finite_below hγ hfin hκ
  obtain ⟨a₀, ha₀, hmin⟩ := hfS.toFinset.exists_min_image (fun a => a.1)
    ⟨⟨-(k ^ 2), hκ⟩, by simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact ⟨le_rfl, hdim⟩⟩
  rw [Set.Finite.mem_toFinset] at ha₀
  refine ⟨⟨a₀, ⟨0, ha₀.2⟩⟩, fun j => ?_, ha₀.1⟩
  obtain ⟨b, t⟩ := j
  change a₀.1 ≤ b.1
  by_cases hb : b.1 ≤ -(k ^ 2)
  · exact hmin b (by rw [Set.Finite.mem_toFinset]; exact ⟨hb, t.pos⟩)
  · linarith [ha₀.1]

/-! ## 9. The two named bridges, proved -/

theorem csystemAt {γ : ℝ} (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) {W : ℝ → ℝ}
    (hW : OAI.SharpLiebThirring.Admissible γ W) : CSystemAt γ W :=
  ⟨_, theSystem h1.le hW (moment_ne_top h1 h2 hW), system_ge h1.le hW (moment_ne_top h1 h2 hW)⟩

theorem clowestSystem {γ : ℝ} (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) : CLowestSystem γ :=
  fun W hW u k hn he =>
    ⟨_, theSystem h1.le hW (moment_ne_top h1 h2 hW),
      system_lowest h1.le hW (moment_ne_top h1 h2 hW) u k hn he⟩

theorem csystemAt_equality (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) :
    CSystemAt γ (OAI.SharpLiebThirring.equalityPotential γ) :=
  csystemAt h1 h2 (OAI.SharpLiebThirring.sharp_lieb_thirring γ h1 h2).2.2.2.1

/-! ## 10. Reader C's four open readings, unconditional -/

theorem closure_C_constant_optimal_uncond : type_of% @ReaderC.reading_constant_optimal :=
  closure_C_constant_optimal_of csystemAt_equality

theorem closure_C_constant_equals_one_bound_uncond :
    type_of% @ReaderC.reading_constant_equals_one_bound :=
  closure_C_constant_equals_one_bound_of fun γ h1 h2 => clowestSystem h1 h2

theorem closure_C_abstract_uncond : type_of% @ReaderC.reading_abstract_optimal_is_one_bound :=
  closure_C_abstract_of csystemAt_equality fun γ h1 h2 => clowestSystem h1 h2

theorem closure_C_equality_attained_uncond : type_of% @ReaderC.reading_equality_attained :=
  closure_C_equality_attained_of csystemAt_equality

end LTSystem

#print axioms LTSystem.csystemAt
#print axioms LTSystem.clowestSystem
#print axioms LTSystem.closure_C_constant_optimal_uncond
#print axioms LTSystem.closure_C_constant_equals_one_bound_uncond
#print axioms LTSystem.closure_C_abstract_uncond
#print axioms LTSystem.closure_C_equality_attained_uncond
