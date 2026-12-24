import Readings.FFBSDA
import Closure.FFBSDTateUnique
import OAI.NumberTheory.Transcendence.Modularity.EC.Tate

/-!
# `Hom(ℚ_ℓ/ℤ_ℓ, M)` is OpenAI's `TateModule M ℓ`, `ℤ_ℓ`-linearly (O176, reader A's rank route, piece (a2))

Run 2026-12-24T2227Z, piece (a2) of `RANK_A_ROUTE.md`. Reader A defines `T_ℓ A = Hom(ℚ_ℓ/ℤ_ℓ, A(K^sep))` (its `QZ ℓ`,
a quotient of `ℤ_ℓ`-modules), a `ℤ_ℓ`-module by precomposition; OpenAI's `TateModule M ℓ` is the group of sequences
`x` with `x 0 = 0`, `ℓ • x (n+1) = x n`, with `(z • x).ev n = (toZModPow n z).val • x.ev n`. For ANY abelian group `M`:

* `gen_spans`: every element of `ℚ_ℓ/ℤ_ℓ` is `m • [ℓ^{-n}]`; `zsmul_gen_dvd`: `k • [ℓ^{-N}] = 0` forces `ℓ^N ∣ k`;
  `smul_gen`: `z • [ℓ^{-n}] = (toZModPow n z).val • [ℓ^{-n}]`;
* **`equiv`**: `(ℚ_ℓ/ℤ_ℓ →+ M) ≃+ TateModule M ℓ`, `f ↦ (n ↦ f [ℓ^{-n}])`;
* **`equiv_smul`**: it carries precomposition with `z •` to OpenAI's `z •`;
* `readerA_smul`: reader A's `ℤ_ℓ`-action on its `Tate ℓ A` IS precomposition (by `rfl`), so `equiv` is `ℤ_ℓ`-linear
  for reader A's module structure (`tateEquivA`).

General (any `M`); no scheme object is involved.
-/

open OAI.NumberTheory.Transcendence.Modularity

noncomputable section

namespace FFBSDTateQZ

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The quotient map `ℚ_ℓ → ℚ_ℓ/ℤ_ℓ` (reader A's `QZ ℓ`). -/
abbrev π : ℚ_[ℓ] →ₗ[ℤ_[ℓ]] ReaderFFBSDA.QZ ℓ := Submodule.mkQ _

/-- `[ℓ^{-n}] ∈ ℚ_ℓ/ℤ_ℓ`. -/
def gen (n : ℕ) : ReaderFFBSDA.QZ ℓ := π ℓ ((ℓ : ℚ_[ℓ]) ^ n)⁻¹

theorem ell_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero

theorem π_int (u : ℤ_[ℓ]) : π ℓ (u : ℚ_[ℓ]) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range.mpr ⟨u, rfl⟩)

theorem π_intmul (k : ℤ) (b : ℚ_[ℓ]) : π ℓ ((k : ℚ_[ℓ]) * b) = k • π ℓ b := by
  rw [← zsmul_eq_mul, map_zsmul]

theorem gen_zero : gen ℓ 0 = 0 := by
  have h := π_int ℓ 1
  rw [PadicInt.coe_one] at h
  rw [gen, pow_zero, inv_one, h]

theorem pow_smul_gen (n j : ℕ) : ((ℓ : ℤ) ^ j) • gen ℓ (n + j) = gen ℓ n := by
  rw [gen, gen, ← map_zsmul, zsmul_eq_mul]
  congr 1
  have h := ell_ne ℓ
  push_cast
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm ((ℓ : ℚ_[ℓ]) ^ j), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h),
    mul_one]

/-- `z = (toZModPow n z).val + w * ℓ^n` in `ℤ_ℓ`. -/
theorem exists_decomp (n : ℕ) (z : ℤ_[ℓ]) :
    ∃ w : ℤ_[ℓ], z = ((PadicInt.toZModPow n z).val : ℤ_[ℓ]) + w * (ℓ : ℤ_[ℓ]) ^ n := by
  have hker : z - ((PadicInt.toZModPow n z).val : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hker
  exact ⟨w, by rw [hw]; ring⟩

/-- `z • [ℓ^{-n}] = (toZModPow n z).val • [ℓ^{-n}]`. -/
theorem smul_gen (z : ℤ_[ℓ]) (n : ℕ) :
    z • gen ℓ n = (((PadicInt.toZModPow n z).val : ℕ) : ℤ) • gen ℓ n := by
  obtain ⟨w, hw⟩ := exists_decomp ℓ n z
  have hpow : ((ℓ : ℚ_[ℓ]) ^ n) ≠ 0 := pow_ne_zero _ (ell_ne ℓ)
  have hc : (z : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ n)⁻¹ =
      ((((PadicInt.toZModPow n z).val : ℕ) : ℤ) : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ n)⁻¹ + (w : ℚ_[ℓ]) := by
    have h := congrArg (fun y : ℤ_[ℓ] => (y : ℚ_[ℓ])) hw
    simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at h
    rw [h, Int.cast_natCast, add_mul, mul_assoc, mul_inv_cancel₀ hpow, mul_one]
  rw [gen, ← map_smul, Algebra.smul_def, PadicInt.algebraMap_apply, hc, map_add, π_int, add_zero, π_intmul]

/-- Every element of `ℚ_ℓ/ℤ_ℓ` is `m • [ℓ^{-n}]`. -/
theorem gen_spans (q : ReaderFFBSDA.QZ ℓ) : ∃ (n : ℕ) (m : ℤ), q = m • gen ℓ n := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨j, u, hu⟩ := FFBSDTateUnique.exists_pow_mul (ℓ := ℓ) a
  have hpow : ((ℓ : ℚ_[ℓ]) ^ j) ≠ 0 := pow_ne_zero _ (ell_ne ℓ)
  have ha : a = (u : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ := by
    rw [← hu, mul_comm, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  refine ⟨j, (((PadicInt.toZModPow j u).val : ℕ) : ℤ), ?_⟩
  have h1 : u • gen ℓ j = π ℓ a := by
    rw [gen, ← map_smul, Algebra.smul_def, PadicInt.algebraMap_apply, ← ha]
  rw [← smul_gen, h1]

/-- `k • [ℓ^{-N}] = 0` forces `ℓ^N ∣ k`. -/
theorem zsmul_gen_dvd (k : ℤ) (N : ℕ) (h : k • gen ℓ N = 0) : ∃ t : ℤ, k = (ℓ : ℤ) ^ N * t := by
  rw [gen, ← π_intmul] at h
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  have hpow : ((ℓ : ℚ_[ℓ]) ^ N) ≠ 0 := pow_ne_zero _ (ell_ne ℓ)
  have hu' : ((k : ℤ_[ℓ]) : ℚ_[ℓ]) = ((u * (ℓ : ℤ_[ℓ]) ^ N : ℤ_[ℓ]) : ℚ_[ℓ]) := by
    have h2 : (u : ℚ_[ℓ]) = (k : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ N)⁻¹ := hu
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, h2, mul_assoc, inv_mul_cancel₀ hpow,
      mul_one, PadicInt.coe_intCast]
  have hk : (k : ℤ_[ℓ]) = u * (ℓ : ℤ_[ℓ]) ^ N := PadicInt.ext hu'
  have hmem : (k : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) N) := by
    rw [PadicInt.ker_toZModPow, hk]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rw [RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [ht]; push_cast; ring⟩

variable {ℓ} {M : Type*} [AddCommGroup M]

/-- Multiplication by `z` on `ℚ_ℓ/ℤ_ℓ`, as an additive map. -/
def smulHom (z : ℤ_[ℓ]) : ReaderFFBSDA.QZ ℓ →+ ReaderFFBSDA.QZ ℓ := AddMonoidHom.mk' (z • ·) (smul_add z)

theorem smulHom_apply (z : ℤ_[ℓ]) (q : ReaderFFBSDA.QZ ℓ) : smulHom z q = z • q := rfl

/-- `f ↦ (n ↦ f [ℓ^{-n}])`. -/
def toTate (f : ReaderFFBSDA.QZ ℓ →+ M) : TateModule M ℓ where
  ev n := f (gen ℓ n)
  ev_zero := by rw [gen_zero, map_zero]
  step n := by
    have h := pow_smul_gen ℓ n 1
    rw [pow_one] at h
    rw [← h, map_zsmul, natCast_zsmul]

theorem toTate_ev (f : ReaderFFBSDA.QZ ℓ →+ M) (n : ℕ) : (toTate f).ev n = f (gen ℓ n) := rfl

/-- Moving a level up: `m • x_n = (m ℓ^j) • x_{n+j}`. -/
theorem lev (x : TateModule M ℓ) (m : ℤ) (n j : ℕ) : m • x.ev n = (m * (ℓ : ℤ) ^ j) • x.ev (n + j) := by
  rw [← smul_smul, ← Nat.cast_pow, natCast_zsmul, x.step_iter]

theorem same_level (x : TateModule M ℓ) (a b : ℤ) (N : ℕ) (h : a • gen ℓ N = b • gen ℓ N) :
    a • x.ev N = b • x.ev N := by
  have h0 : (a - b) • gen ℓ N = 0 := by rw [sub_smul, h, sub_self]
  obtain ⟨t, ht⟩ := zsmul_gen_dvd ℓ (a - b) N h0
  have hx : ((ℓ : ℤ) ^ N) • x.ev N = 0 := by
    have := x.step_iter 0 N
    rw [zero_add, x.ev_zero] at this
    rw [← Nat.cast_pow, natCast_zsmul, this]
  have hab : (a - b) • x.ev N = 0 := by rw [ht, mul_comm, ← smul_smul, hx, smul_zero]
  rwa [sub_smul, sub_eq_zero] at hab

theorem val_eq (x : TateModule M ℓ) (m m' : ℤ) (n n' : ℕ) (h : m • gen ℓ n = m' • gen ℓ n') :
    m • x.ev n = m' • x.ev n' := by
  have e1 : m • gen ℓ n = (m * (ℓ : ℤ) ^ n') • gen ℓ (n + n') := by rw [← smul_smul, pow_smul_gen]
  have e2 : m' • gen ℓ n' = (m' * (ℓ : ℤ) ^ n) • gen ℓ (n + n') := by
    rw [← smul_smul, add_comm n n', pow_smul_gen]
  rw [lev x m n n', lev x m' n' n, add_comm n' n]
  exact same_level x _ _ _ (e1.symm.trans (h.trans e2))

/-- The value of `ofTate x` at `q = m • [ℓ^{-n}]` (any representation). -/
def ofTateFun (x : TateModule M ℓ) (q : ReaderFFBSDA.QZ ℓ) : M :=
  (gen_spans ℓ q).choose_spec.choose • x.ev (gen_spans ℓ q).choose

theorem ofTateFun_eq (x : TateModule M ℓ) (q : ReaderFFBSDA.QZ ℓ) (n : ℕ) (m : ℤ) (h : q = m • gen ℓ n) :
    ofTateFun x q = m • x.ev n :=
  val_eq x _ _ _ _ ((gen_spans ℓ q).choose_spec.choose_spec.symm.trans h)

/-- A compatible sequence as a homomorphism `ℚ_ℓ/ℤ_ℓ → M`. -/
def ofTate (x : TateModule M ℓ) : ReaderFFBSDA.QZ ℓ →+ M :=
  AddMonoidHom.mk' (ofTateFun x) fun q q' => by
    obtain ⟨n, m, hq⟩ := gen_spans ℓ q
    obtain ⟨n', m', hq'⟩ := gen_spans ℓ q'
    have hs : q + q' = (m * (ℓ : ℤ) ^ n' + m' * (ℓ : ℤ) ^ n) • gen ℓ (n + n') := by
      rw [add_zsmul, ← smul_smul, ← smul_smul, pow_smul_gen, add_comm n n', pow_smul_gen, hq, hq']
    rw [ofTateFun_eq x _ _ _ hs, ofTateFun_eq x _ _ _ hq, ofTateFun_eq x _ _ _ hq', add_zsmul, ← lev,
      add_comm n n', ← lev]

theorem ofTate_gen (x : TateModule M ℓ) (n : ℕ) : ofTate x (gen ℓ n) = x.ev n := by
  have h := ofTateFun_eq x (gen ℓ n) n 1 (one_zsmul _).symm
  rw [one_zsmul] at h
  exact h

/-- **`Hom(ℚ_ℓ/ℤ_ℓ, M) ≅ TateModule M ℓ`**, for any abelian group `M`. -/
def equiv : (ReaderFFBSDA.QZ ℓ →+ M) ≃+ TateModule M ℓ where
  toFun := toTate
  invFun := ofTate
  left_inv f := by
    ext q
    obtain ⟨n, m, rfl⟩ := gen_spans ℓ q
    rw [map_zsmul, map_zsmul, ofTate_gen, toTate_ev]
  right_inv x := TateModule.ext fun n => by rw [toTate_ev, ofTate_gen]
  map_add' f g := TateModule.ext fun n => by rw [TateModule.add_ev, toTate_ev, toTate_ev, toTate_ev]; rfl

theorem equiv_ev (f : ReaderFFBSDA.QZ ℓ →+ M) (n : ℕ) : (equiv f).ev n = f (gen ℓ n) := rfl

/-- **`ℤ_ℓ`-linearity**: precomposition with `z •` on `ℚ_ℓ/ℤ_ℓ` is OpenAI's `z •` on `TateModule`. -/
theorem equiv_smul (z : ℤ_[ℓ]) (f : ReaderFFBSDA.QZ ℓ →+ M) :
    equiv (f.comp (smulHom z)) = z • equiv f :=
  TateModule.ext fun n => by
    rw [TateModule.smul_ev, equiv_ev, equiv_ev, AddMonoidHom.comp_apply, smulHom_apply,
      smul_gen, map_zsmul, natCast_zsmul]

section ReaderA

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

variable {K : Type*} [Field K] (A : ReaderFFBSDA.AbelianVariety K)

/-- Reader A's `ℤ_ℓ`-action on `Tate ℓ A` is precomposition with `z •`. -/
theorem readerA_smul (z : ℤ_[ℓ]) (t : ReaderFFBSDA.Tate ℓ A) :
    z • t = (show ReaderFFBSDA.QZ ℓ →+ ReaderFFBSDA.MKs A from t).comp
      (smulHom z) := rfl

/-- **Reader A's `T_ℓ A` is OpenAI's `TateModule (A(K^sep)) ℓ`, `ℤ_ℓ`-linearly.** -/
def tateEquivA : ReaderFFBSDA.Tate ℓ A ≃ₗ[ℤ_[ℓ]] TateModule (ReaderFFBSDA.MKs A) ℓ :=
  { (equiv : (ReaderFFBSDA.QZ ℓ →+ ReaderFFBSDA.MKs A) ≃+ _) with
    map_smul' := fun z t => equiv_smul z t }

theorem tateEquivA_ev (t : ReaderFFBSDA.Tate ℓ A) (n : ℕ) :
    (tateEquivA A t).ev n = (show ReaderFFBSDA.QZ ℓ →+ ReaderFFBSDA.MKs A from t) (gen ℓ n) := rfl

end ReaderA

end FFBSDTateQZ
