import Mathlib
import Readings.CurveB

/-!
# Reader B's projective subspace reading at every universe (run 2026-12-16T1827Z, row O175)

The frozen `projective_subspace` quantifies over `K : Type` only; reader B's
`reading_subspace_projective` over `K : Type*`. Run 1627Z left the universe transport `reading_univ`
as `sorry`, noting that transporting B's reading itself meets `InfinitePlace.embedding`: the embedding
Mathlib chooses for a place of `ι(K)` may be the conjugate of the one for `K`, so the transported
matrix would be `conj (A v)` and the route would need `F` closed under complex conjugation.

This module avoids that: `ReadingSigma K` is reader B's statement with the embedding at each infinite
place an arbitrary `σ v : K →+* ℂ` with `‖σ v x‖ = v x` (the frozen statement's own form). Then
* `reading_of_sigma`: `ReadingSigma K` gives reader B's reading for `K` (`σ v := v.embedding`);
* `sigma_univ`: `ReadingSigma` for every `K : Type` gives it for every `K : Type u`, by transport along
  `e : K ≃+* ι(K)` (`ι(K)` a subfield of `ℚ̄ : Type`): infinite places by `comap`, finite places through
  the height-one spectra (`hsEquiv`, valuations preserved), `finrank`, heights and subspaces along `e`.
`hsMap`, `hsEquiv`, `card_quot`, `intValuation_hsMap`, `valuation_hsMap` are copied from
`Closure.HAArtinUniv` / `Closure.HAHeckeUniv` (runs 0827Z, 1027Z): those modules import another challenge.
-/

namespace TargetO.CurveProjBUniv

open ReaderCurveB NumberField IsDedekindDomain HeightOneSpectrum

universe u

/-- Reader B's projective subspace statement for `K`, with the embedding at each infinite place
any `σ v` of absolute value `v` (reader B fixes `σ v = v.embedding`). -/
def ReadingSigma (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (σ : InfinitePlace K → K →+* ℂ) (_hσ : ∀ v x, ‖σ v x‖ = v x)
    (A : InfinitePlace K → Fin n → Fin n → ℂ)
    (_hAF : ∀ v i j, A v i j ∈ F)
    (_hAreal : ∀ v : InfinitePlace K, v.IsReal → ∀ i j, (A v i j).im = 0)
    (_hAli : ∀ v, LinearIndependent ℂ (A v))
    (Sf : Finset (FinitePlace K))
    (B : FinitePlace K → Fin n → Fin n → Qbar)
    (_hBli : ∀ w ∈ Sf, LinearIndependent Qbar (B w))
    (ι : K →+* Qbar)
    (abv : FinitePlace K → AbsoluteValue Qbar ℝ)
    (_habv : ∀ w ∈ Sf, ∀ a : K, abv w (ι a) = (w a) ^ (1 / (Module.finrank ℚ K : ℝ)))
    (ε : ℝ) (_hε : 0 < ε),
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ t ∈ T, t ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        (∏ v : InfinitePlace K, ∏ i,
            (‖∑ j, A v i j * σ v (x j)‖ ^ ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ))) /
              ((⨆ j, v (x j)) ^ ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ)))) *
          (∏ w ∈ Sf, ∏ i,
            abv w (∑ j, B w i j * ι (x j)) /
              ((⨆ j, w (x j)) ^ (1 / (Module.finrank ℚ K : ℝ)))) <
            absHeight K x ^ (-((n : ℝ) + ε)) →
        ∃ t ∈ T, x ∈ t

theorem reading_of_sigma (h : ∀ (K : Type u) [Field K] [NumberField K], ReadingSigma K) :
    type_of% @ReaderCurveB.reading_subspace_projective.{u} := by
  intro K _ _ n hn A hAF hAreal hAli Sf B hBli ι abv habv ε hε
  exact h K n hn (fun v => v.embedding) (fun v x => v.norm_embedding_eq x) A hAF hAreal hAli Sf B
    hBli ι abv habv ε hε

/-! ## Primes along ring isomorphisms (copied from runs 0827Z / 1027Z) -/

section hs

variable {R : Type*} {R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R']
  [IsDedekindDomain R']

/-- The image of a nonzero prime under a ring isomorphism. -/
def hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) : HeightOneSpectrum R' where
  asIdeal := P.asIdeal.comap f.symm
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    apply P.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have : f x ∈ P.asIdeal.comap f.symm := by
      rw [Ideal.mem_comap, RingEquiv.symm_apply_apply]; exact hx
    rw [h, Ideal.mem_bot] at this
    rw [Ideal.mem_bot]
    simpa using congrArg f.symm this

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
lemma mem_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) (x : R') :
    x ∈ (hsMap f P).asIdeal ↔ f.symm x ∈ P.asIdeal := Iff.rfl

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
lemma hsMap_symm_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) :
    hsMap f.symm (hsMap f P) = P := by
  apply HeightOneSpectrum.ext
  ext x
  rw [mem_hsMap, mem_hsMap, RingEquiv.symm_symm, RingEquiv.symm_apply_apply]

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
lemma hsMap_hsMap_symm (f : R ≃+* R') (P : HeightOneSpectrum R') :
    hsMap f (hsMap f.symm P) = P := by
  apply HeightOneSpectrum.ext
  ext x
  rw [mem_hsMap, mem_hsMap, RingEquiv.symm_symm, RingEquiv.apply_symm_apply]

/-- Nonzero primes correspond along a ring isomorphism. -/
def hsEquiv (f : R ≃+* R') : HeightOneSpectrum R ≃ HeightOneSpectrum R' where
  toFun := hsMap f
  invFun := hsMap f.symm
  left_inv := hsMap_symm_hsMap f
  right_inv := hsMap_hsMap_symm f

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
lemma card_quot (f : R ≃+* R') (I : Ideal R) :
    Nat.card (R' ⧸ I.comap f.symm) = Nat.card (R ⧸ I) :=
  (Nat.card_congr (Ideal.quotientEquiv I _ f (Ideal.comap_symm f)).toEquiv).symm

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
theorem mem_pow_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) (n : ℕ) (r : R) :
    f r ∈ (hsMap f P).asIdeal ^ n ↔ r ∈ P.asIdeal ^ n := by
  have : (hsMap f P).asIdeal = P.asIdeal.map f := Ideal.comap_symm f
  rw [this, ← Ideal.map_pow, ← Ideal.comap_symm, Ideal.mem_comap, RingEquiv.symm_apply_apply]

theorem exp_eq_of_le_iff {a b : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : a ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) : a = b := by
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at h ⊢
  rw [← WithZero.exp_log ha, ← WithZero.exp_zero, WithZero.exp_le_exp] at ha1
  have h1 := h (-WithZero.log a).toNat
  have h2 := h ((-WithZero.log a).toNat + 1)
  simp only [WithZero.exp_le_exp] at h1 h2
  congr 1
  push_cast at h2
  omega

theorem intValuation_hsMap (f : R ≃+* R') (P : HeightOneSpectrum R) (r : R) :
    (hsMap f P).intValuation (f r) = P.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hfr : f r ≠ 0 := fun h0 => hr (f.injective (by rw [h0, map_zero]))
  refine (exp_eq_of_le_iff (P.intValuation_ne_zero r hr) ((hsMap f P).intValuation_ne_zero _ hfr)
    (P.intValuation_le_one r) fun n => ?_).symm
  rw [intValuation_le_pow_iff_mem, intValuation_le_pow_iff_mem, mem_pow_hsMap]

end hs

section transport

variable {K : Type*} {K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']

theorem valuation_hsMap (e : K ≃+* K') (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (hsMap (RingOfIntegers.mapRingEquiv e) v).valuation K' (e x) = v.valuation K x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hc : ∀ c : 𝓞 K, e (algebraMap (𝓞 K) K c) =
      algebraMap (𝓞 K') K' (RingOfIntegers.mapRingEquiv e c) := fun c => rfl
  rw [map_div₀, hc, hc, map_div₀, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
    valuation_of_algebraMap, valuation_of_algebraMap, intValuation_hsMap, intValuation_hsMap]

theorem absNorm_hsMap (e : K ≃+* K') (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (hsMap (RingOfIntegers.mapRingEquiv e) v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact card_quot _ _

theorem toNNReal_congr {a b : NNReal} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b)
    (z : WithZero (Multiplicative ℤ)) : WithZeroMulInt.toNNReal ha z = WithZeroMulInt.toNNReal hb z := by
  subst hab; rfl

/-- Infinite places along `e`. -/
def infEquiv (e : K ≃+* K') : InfinitePlace K ≃ InfinitePlace K' where
  toFun w := w.comap (e.symm : K' →+* K)
  invFun w := w.comap (e : K →+* K')
  left_inv w := InfinitePlace.ext _ _ fun x => by simp
  right_inv w := InfinitePlace.ext _ _ fun x => by simp

omit [NumberField K] [NumberField K'] in
@[simp] theorem infEquiv_apply_e (e : K ≃+* K') (w : InfinitePlace K) (x : K) :
    infEquiv e w (e x) = w x := by
  simp [infEquiv]

omit [NumberField K] [NumberField K'] in
@[simp] theorem infEquiv_symm_apply (e : K ≃+* K') (w : InfinitePlace K') (x : K) :
    (infEquiv e).symm w x = w (e x) := rfl

omit [NumberField K] [NumberField K'] in
@[simp] theorem mult_infEquiv (e : K ≃+* K') (w : InfinitePlace K) :
    (infEquiv e w).mult = w.mult := by
  have : (infEquiv e w).IsReal ↔ w.IsReal := InfinitePlace.isReal_comap_iff (f := e.symm)
  unfold InfinitePlace.mult
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

omit [NumberField K] [NumberField K'] in
theorem isReal_infEquiv_symm (e : K ≃+* K') (w : InfinitePlace K') :
    ((infEquiv e).symm w).IsReal ↔ w.IsReal := InfinitePlace.isReal_comap_iff (f := e)

/-- Finite places along `e`. -/
noncomputable def finEquiv (e : K ≃+* K') : FinitePlace K ≃ FinitePlace K' :=
  FinitePlace.equivHeightOneSpectrum.trans
    ((hsEquiv (RingOfIntegers.mapRingEquiv e)).trans FinitePlace.equivHeightOneSpectrum.symm)

theorem hs_apply_e (e : K ≃+* K') (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FinitePlace.equivHeightOneSpectrum.symm (hsMap (RingOfIntegers.mapRingEquiv e) v) (e x) =
      FinitePlace.equivHeightOneSpectrum.symm v x := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding, FinitePlace.norm_embedding, adicAbv_def, adicAbv_def,
    valuation_hsMap]
  congr 1
  exact toNNReal_congr _ _ (by rw [absNorm_hsMap]) _

@[simp] theorem finEquiv_apply_e (e : K ≃+* K') (w : FinitePlace K) (x : K) :
    finEquiv e w (e x) = w x := by
  have := hs_apply_e e (FinitePlace.equivHeightOneSpectrum w) x
  rw [Equiv.symm_apply_apply] at this
  exact this

theorem finrank_eq_of_equiv (e : K ≃+* K') : Module.finrank ℚ K = Module.finrank ℚ K' :=
  (AlgEquiv.ofRingEquiv (f := e) (fun q => map_ratCast e q)).toLinearEquiv.finrank_eq

/-- Pull back a subspace along `e`. -/
def comapE (e : K ≃+* K') {n : ℕ} (t' : Submodule K' (Fin n → K')) :
    Submodule K (Fin n → K) where
  carrier := {x | (fun j => e (x j)) ∈ t'}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply, map_add] at ha hb ⊢
    exact t'.add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, map_zero]
    exact t'.zero_mem
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul] at hx ⊢
    exact t'.smul_mem (e c) hx

theorem relHeight_e (e : K ≃+* K') {n : ℕ} (x : Fin n → K) :
    relHeight K' (fun j => e (x j)) = relHeight K x := by
  unfold relHeight
  congr 1
  · exact (Fintype.prod_equiv (infEquiv e) _ _ fun v => by simp).symm
  · rw [← finprod_comp_equiv (finEquiv e)]
    simp

theorem absHeight_e (e : K ≃+* K') {n : ℕ} (x : Fin n → K) :
    absHeight K' (fun j => e (x j)) = absHeight K x := by
  unfold absHeight
  rw [relHeight_e, finrank_eq_of_equiv e]

theorem sigma_of_equiv (e : K ≃+* K') (h : ReadingSigma K') : ReadingSigma K := by
  classical
  intro n hn σ hσ A hAF hAreal hAli Sf B hBli ι abv habv ε hε
  have hd := finrank_eq_of_equiv e
  obtain ⟨T', hT'top, hT'⟩ := h n hn
    (fun v' => (σ ((infEquiv e).symm v')).comp (e.symm : K' →+* K))
    (fun v' x' => by simp [hσ])
    (fun v' => A ((infEquiv e).symm v')) (fun v' => hAF _)
    (fun v' hv' => hAreal _ ((isReal_infEquiv_symm e v').2 hv'))
    (fun v' => hAli _)
    (Sf.map (finEquiv e).toEmbedding)
    (fun w' => B ((finEquiv e).symm w'))
    (fun w' hw' => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hw'
      simpa using hBli w hw)
    (ι.comp (e.symm : K' →+* K))
    (fun w' => abv ((finEquiv e).symm w'))
    (fun w' hw' a' => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hw'
      have := habv w hw (e.symm a')
      simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, RingHom.coe_comp,
        RingHom.coe_coe, Function.comp_apply] at this ⊢
      rw [this, ← hd]
      congr 2
      rw [← finEquiv_apply_e e w (e.symm a'), RingEquiv.apply_symm_apply])
    ε hε
  refine ⟨T'.image (comapE e), ?_, ?_⟩
  · intro t ht htop
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
    apply hT'top t' ht'
    rw [eq_top_iff]
    intro x' _
    have h1 : (fun j => e.symm (x' j)) ∈ comapE e t' := by rw [htop]; trivial
    have h2 : (fun j => e (e.symm (x' j))) ∈ t' := h1
    simpa using h2
  · intro x hx hlt
    have hx' : (fun j => e (x j)) ≠ 0 := by
      intro h0
      apply hx
      funext j
      have := congrFun h0 j
      simpa using this
    obtain ⟨t', ht', hmem⟩ := hT' _ hx' (by
      rw [absHeight_e, ← hd]
      convert hlt using 2
      · exact (Fintype.prod_equiv (infEquiv e) _ _ fun v => by simp).symm
      · rw [Finset.prod_map]
        simp)
    exact ⟨comapE e t', Finset.mem_image_of_mem _ ht', hmem⟩

end transport

theorem sigma_univ (h : ∀ (K : Type) [Field K] [NumberField K], ReadingSigma K)
    (K : Type u) [Field K] [NumberField K] : ReadingSigma K := by
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e : K ≃+* ι.fieldRange := ι.equivFieldRange.toRingEquiv
  let _ : NumberField ι.fieldRange := NumberField.of_ringEquiv _ _ e
  exact sigma_of_equiv e (h _)

end TargetO.CurveProjBUniv

#print axioms TargetO.CurveProjBUniv.reading_of_sigma
#print axioms TargetO.CurveProjBUniv.sigma_univ
