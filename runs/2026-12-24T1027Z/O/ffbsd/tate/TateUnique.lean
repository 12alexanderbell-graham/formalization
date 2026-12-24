import Readings.FFBSDB

/-!
# A `ℚ_ℓ`-space spanned by an injective lattice image of a group is unique (general tool, Mathlib only)

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route piece (e) of `../../../../2026-12-24T0827Z/O/ffbsd/ROUTE.md`.

Reader B pins `V_ℓ A(L)` (`ReaderFFBSDB.TateData`) as ANY finite-dimensional `ℚ_ℓ`-space `V` with an injective
ADDITIVE map `incl : T_ℓ → V` whose image spans `V` and is the `ℤ_ℓ`-span of a finite set. Here: two such data are
isomorphic by a unique-on-generators `ℚ_ℓ`-linear map, so reader B's `∀ T` claims reduce to one `T`.

* `compat` (automatic `ℤ_ℓ`-linearity): if `i m' = c • i m` (`c : ℤ_ℓ`) then `i' m' = c • i' m`; by `ℓ`-adic
  approximation of `c` (`PadicInt.appr`) and Krull's intersection theorem on the finitely generated lattice of `i'`;
* `ext`: the `ℚ_ℓ`-linear map `V → V'` with `ext (i m) = i' m`;
* **`tateEquiv`**: `V ≃ₗ[ℚ_ℓ] V'` with `tateEquiv (i m) = i' m`;
* **`FFBSDTateData.equiv`**: for reader B's `T T' : TateData A ℓ L G act`, `T.V ≃ₗ[ℚ_ℓ] T'.V` carrying `incl` to `incl`
  and `ρ g` to `ρ g` for every `g`; **`FFBSDTateData.localPoly_eq`**: reader B's local factor
  `TateData.localPoly` is the same for every `TateData` (so reader B's `∀ T` reduces to one `T`).
-/

open Submodule
open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

noncomputable section

namespace FFBSDTateUnique

variable {ℓ : ℕ} [Fact ℓ.Prime] {M V V' : Type*} [AddCommGroup M]
  [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup V'] [Module ℚ_[ℓ] V']

/-- Reader B's lattice condition, as two facts: the image is stable under `ℤ_ℓ` (`stable`) and has no nonzero
element divisible by every `ℓ^k` inside it (`krull`). -/
structure Lattice (ℓ : ℕ) [Fact ℓ.Prime] {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℚ_[ℓ] V]
    (i : M →+ V) : Prop where
  stable : ∀ (c : ℤ_[ℓ]) (m : M), ∃ m', i m' = (c : ℚ_[ℓ]) • i m
  krull : ∀ x : V, (∀ k : ℕ, ∃ m, x = (ℓ : ℚ_[ℓ]) ^ k • i m) → x = 0

/-- Reader B's form of the lattice condition gives `Lattice`. -/
theorem lattice_of (i : M →+ V)
    (h : ∃ s : Finset V,
      letI : Module ℤ_[ℓ] V := Module.compHom V (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
      (Set.range i) = (Submodule.span ℤ_[ℓ] (s : Set V) : Set V)) : Lattice ℓ i := by
  letI : Module ℤ_[ℓ] V := Module.compHom V (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
  obtain ⟨s, hs⟩ := h
  set N : Submodule ℤ_[ℓ] V := Submodule.span ℤ_[ℓ] (s : Set V)
  have memN : ∀ x : V, x ∈ N ↔ ∃ m, i m = x := fun x => by
    rw [← SetLike.mem_coe, ← hs]; rfl
  refine ⟨fun c m => ?_, fun x hx => ?_⟩
  · have : c • i m ∈ N := N.smul_mem c ((memN _).mpr ⟨m, rfl⟩)
    exact (memN _).mp this
  · have hxN : x ∈ N := by
      obtain ⟨m, hm⟩ := hx 0
      exact (memN _).mpr ⟨m, by rw [hm, pow_zero, one_smul]⟩
    haveI : Module.Finite ℤ_[ℓ] N := Module.Finite.iff_fg.mpr (Submodule.fg_span (s.finite_toSet))
    have hne : Ideal.span {(ℓ : ℤ_[ℓ])} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, PadicInt.not_isUnit_iff, PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
    have key := (Ideal.span {(ℓ : ℤ_[ℓ])}).iInf_pow_smul_eq_bot_of_isLocalRing (M := N) hne
    have hmem : (⟨x, hxN⟩ : N) ∈ (⨅ k : ℕ, Ideal.span {(ℓ : ℤ_[ℓ])} ^ k • ⊤ : Submodule ℤ_[ℓ] N) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨m, hm⟩ := hx k
      have hy : i m ∈ N := (memN _).mpr ⟨m, rfl⟩
      have e : (⟨x, hxN⟩ : N) = ((ℓ : ℤ_[ℓ]) ^ k) • (⟨i m, hy⟩ : N) := by
        apply Subtype.ext
        change x = ((((ℓ : ℤ_[ℓ]) ^ k : ℤ_[ℓ]) : ℚ_[ℓ])) • i m
        rw [hm]; push_cast; rfl
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k) Submodule.mem_top
    rw [key, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem

variable {i : M →+ V} {i' : M →+ V'}

lemma nsmul_eq {W : Type*} [AddCommGroup W] [Module ℚ_[ℓ] W] (x : W) (n : ℕ) : (n : ℚ_[ℓ]) • x = n • x :=
  Nat.cast_smul_eq_nsmul ℚ_[ℓ] n x

lemma ell_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero

/-- **Automatic `ℤ_ℓ`-linearity.** -/
theorem compat (hi : Function.Injective i) (L : Lattice ℓ i) (L' : Lattice ℓ i') (c : ℤ_[ℓ]) {m m' : M}
    (h : i m' = (c : ℚ_[ℓ]) • i m) : i' m' = (c : ℚ_[ℓ]) • i' m := by
  rw [← sub_eq_zero]
  apply L'.krull
  intro k
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k c)
  obtain ⟨mk, hmk⟩ := L.stable d m
  obtain ⟨nk, hnk⟩ := L'.stable d m
  have hc : (c : ℚ_[ℓ]) = (PadicInt.appr c k : ℚ_[ℓ]) + (ℓ : ℚ_[ℓ]) ^ k * d := by
    have := congrArg (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) hd
    push_cast at this
    linear_combination -this
  have hm' : m' = PadicInt.appr c k • m + ℓ ^ k • mk := by
    apply hi
    rw [h, map_add, map_nsmul, map_nsmul, ← nsmul_eq (ℓ := ℓ), ← nsmul_eq (ℓ := ℓ), Nat.cast_pow, hmk, hc,
      add_smul, mul_smul]
  refine ⟨mk - nk, ?_⟩
  have e1 : i' m' = ((PadicInt.appr c k : ℕ) : ℚ_[ℓ]) • i' m + (ℓ : ℚ_[ℓ]) ^ k • i' mk := by
    rw [hm', map_add, map_nsmul, map_nsmul, ← nsmul_eq (ℓ := ℓ), ← nsmul_eq (ℓ := ℓ), Nat.cast_pow]
  have e2 : (c : ℚ_[ℓ]) • i' m = ((PadicInt.appr c k : ℕ) : ℚ_[ℓ]) • i' m + (ℓ : ℚ_[ℓ]) ^ k • i' nk := by
    rw [hc, add_smul, mul_smul, hnk]
  rw [e1, e2, map_sub, smul_sub]
  abel

/-- `ℓ^j c ∈ ℤ_ℓ` for some `j`. -/
lemma exists_pow_mul (c : ℚ_[ℓ]) : ∃ (j : ℕ) (u : ℤ_[ℓ]), (ℓ : ℚ_[ℓ]) ^ j * c = u := by
  have h1 : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖c‖ h1
  have hle : ‖(ℓ : ℚ_[ℓ]) ^ j * c‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hp : (0 : ℝ) < (ℓ : ℝ) ^ j := pow_pos (by linarith) j
    rw [inv_mul_le_iff₀ hp, _root_.mul_one]
    exact hj.le
  exact ⟨j, ⟨_, hle⟩, rfl⟩

lemma pow_add_rel {k j : ℕ} {m n : M} {v w : V} (hm : (ℓ : ℚ_[ℓ]) ^ k • v = i m)
    (hn : (ℓ : ℚ_[ℓ]) ^ j • w = i n) : (ℓ : ℚ_[ℓ]) ^ (k + j) • (v + w) = i (ℓ ^ j • m + ℓ ^ k • n) := by
  rw [map_add, map_nsmul, map_nsmul, ← nsmul_eq (ℓ := ℓ), ← nsmul_eq (ℓ := ℓ), Nat.cast_pow, Nat.cast_pow, ← hm,
    ← hn, smul_smul, smul_smul, smul_add, ← pow_add, ← pow_add, add_comm j k]

/-- Every vector is `ℓ^{-k}` times an image. -/
theorem exists_pow (L : Lattice ℓ i) (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (v : V) :
    ∃ (k : ℕ) (m : M), (ℓ : ℚ_[ℓ]) ^ k • v = i m := by
  have hv : v ∈ span ℚ_[ℓ] (Set.range i) := hs ▸ mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact ⟨0, m, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, m, hm⟩ := hx
    obtain ⟨j, n, hn⟩ := hy
    exact ⟨k + j, _, pow_add_rel hm hn⟩
  | smul c x _ hx =>
    obtain ⟨k, m, hm⟩ := hx
    obtain ⟨j, u, hu⟩ := exists_pow_mul (ℓ := ℓ) c
    obtain ⟨m', hm'⟩ := L.stable u m
    refine ⟨j + k, m', ?_⟩
    rw [hm', ← hm, smul_smul, smul_smul, ← hu, pow_add]
    congr 1
    ring

variable (i')

/-- The extension: `v ↦ ℓ^{-k} i' m` for any `ℓ^k v = i m`. -/
def extFun (L : Lattice ℓ i) (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (v : V) : V' :=
  ((ℓ : ℚ_[ℓ]) ^ (exists_pow L hs v).choose)⁻¹ • i' (exists_pow L hs v).choose_spec.choose

variable {i'}

theorem extFun_spec (hi : Function.Injective i) (L : Lattice ℓ i) (hs : span ℚ_[ℓ] (Set.range i) = ⊤)
    {v : V} {k : ℕ} {m : M} (h : (ℓ : ℚ_[ℓ]) ^ k • v = i m) :
    extFun i' L hs v = ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • i' m := by
  have h0 := (exists_pow L hs v).choose_spec.choose_spec
  set k0 := (exists_pow L hs v).choose
  set m0 := (exists_pow L hs v).choose_spec.choose
  have hl := ell_ne (ℓ := ℓ)
  have e : (ℓ : ℚ_[ℓ]) ^ k • i' m0 = (ℓ : ℚ_[ℓ]) ^ k0 • i' m := by
    have hmm : ℓ ^ k • m0 = ℓ ^ k0 • m := hi (by
      rw [map_nsmul, map_nsmul, ← nsmul_eq (ℓ := ℓ), ← nsmul_eq (ℓ := ℓ), Nat.cast_pow, Nat.cast_pow, ← h0, ← h,
        smul_smul, smul_smul, mul_comm])
    have := congrArg i' hmm
    rwa [map_nsmul, map_nsmul, ← nsmul_eq (ℓ := ℓ), ← nsmul_eq (ℓ := ℓ), Nat.cast_pow, Nat.cast_pow] at this
  show ((ℓ : ℚ_[ℓ]) ^ k0)⁻¹ • i' m0 = _
  rw [inv_smul_eq_iff₀ (pow_ne_zero _ hl), smul_smul, mul_comm ((ℓ : ℚ_[ℓ]) ^ k0), ← smul_smul, ← e, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hl), one_smul]

theorem extFun_apply (hi : Function.Injective i) (L : Lattice ℓ i) (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (m : M) :
    extFun i' L hs (i m) = i' m := by
  rw [extFun_spec hi L hs (k := 0) (m := m) (by simp), pow_zero, inv_one, one_smul]

theorem extFun_zsmul (hi : Function.Injective i) (L : Lattice ℓ i) (L' : Lattice ℓ i')
    (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (u : ℤ_[ℓ]) (v : V) :
    extFun i' L hs ((u : ℚ_[ℓ]) • v) = (u : ℚ_[ℓ]) • extFun i' L hs v := by
  obtain ⟨k, m, hm⟩ := exists_pow L hs v
  obtain ⟨m', hm'⟩ := L.stable u m
  have h : (ℓ : ℚ_[ℓ]) ^ k • ((u : ℚ_[ℓ]) • v) = i m' := by rw [hm', ← hm, smul_comm]
  rw [extFun_spec hi L hs h, extFun_spec hi L hs hm, compat hi L L' u hm', smul_comm]

/-- **The `ℚ_ℓ`-linear extension** `V → V'` with `i m ↦ i' m`. -/
def ext (hi : Function.Injective i) (L : Lattice ℓ i) (L' : Lattice ℓ i')
    (hs : span ℚ_[ℓ] (Set.range i) = ⊤) : V →ₗ[ℚ_[ℓ]] V' where
  toFun := extFun i' L hs
  map_add' v w := by
    obtain ⟨k, m, hm⟩ := exists_pow L hs v
    obtain ⟨j, n, hn⟩ := exists_pow L hs w
    have hl := ell_ne (ℓ := ℓ)
    rw [extFun_spec hi L hs (pow_add_rel hm hn), extFun_spec hi L hs hm, extFun_spec hi L hs hn, map_add,
      map_nsmul, map_nsmul, ← nsmul_eq (ℓ := ℓ), ← nsmul_eq (ℓ := ℓ), Nat.cast_pow, Nat.cast_pow, smul_add,
      smul_smul, smul_smul]
    congr 2
    · rw [pow_add]; field_simp
    · rw [pow_add]; field_simp
  map_smul' c v := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[ℓ]) c
    have hb0 : (b : ℚ_[ℓ]) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    change extFun i' L hs (((a : ℚ_[ℓ]) / (b : ℚ_[ℓ])) • v) = ((a : ℚ_[ℓ]) / (b : ℚ_[ℓ])) • extFun i' L hs v
    have key : (b : ℚ_[ℓ]) • extFun i' L hs (((a : ℚ_[ℓ]) / b) • v) = (a : ℚ_[ℓ]) • extFun i' L hs v := by
      rw [← extFun_zsmul hi L L' hs, ← extFun_zsmul hi L L' hs, smul_smul, mul_div_cancel₀ _ hb0]
    have := congrArg (fun z => (b : ℚ_[ℓ])⁻¹ • z) key
    simp only [inv_smul_smul₀ hb0] at this
    rw [this, smul_smul, div_eq_inv_mul]

theorem ext_apply (hi : Function.Injective i) (L : Lattice ℓ i) (L' : Lattice ℓ i')
    (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (m : M) : ext hi L L' hs (i m) = i' m :=
  extFun_apply hi L hs m

/-- **Uniqueness of the pinned `V_ℓ`**: `V ≃ₗ[ℚ_ℓ] V'` with `i m ↦ i' m`. -/
def tateEquiv (hi : Function.Injective i) (hi' : Function.Injective i') (L : Lattice ℓ i) (L' : Lattice ℓ i')
    (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (hs' : span ℚ_[ℓ] (Set.range i') = ⊤) : V ≃ₗ[ℚ_[ℓ]] V' :=
  LinearEquiv.ofLinearMap (ext hi L L' hs) (ext hi' L' L hs')
    (LinearMap.ext_on_range hs' fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
      rw [ext_apply, ext_apply])
    (LinearMap.ext_on_range hs fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
      rw [ext_apply, ext_apply])

theorem tateEquiv_apply (hi : Function.Injective i) (hi' : Function.Injective i') (L : Lattice ℓ i)
    (L' : Lattice ℓ i') (hs : span ℚ_[ℓ] (Set.range i) = ⊤) (hs' : span ℚ_[ℓ] (Set.range i') = ⊤) (m : M) :
    tateEquiv hi hi' L L' hs hs' (i m) = i' m :=
  ext_apply hi L L' hs m

end FFBSDTateUnique

namespace FFBSDTateData

open FFBSDTateUnique ReaderFFBSDB

variable {K : Type} [Field K] {A : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]
  {L : Type} [Field L] [Algebra K L] {G : Type} [Group G] {act : G →* (L ≃ₐ[K] L)}

/-- **Reader B's pinned `V_ℓ` is unique**: any two `TateData` are isomorphic, carrying `incl` to `incl` and `ρ g` to
`ρ g` for every `g`. -/
def equiv (T T' : TateData A ℓ L G act) : T.V ≃ₗ[ℚ_[ℓ]] T'.V :=
  tateEquiv T.injective T'.injective (lattice_of _ T.lattice) (lattice_of _ T'.lattice) T.spans T'.spans

theorem equiv_incl (T T' : TateData A ℓ L G act) (t : TateGroup A ℓ L) : equiv T T' (T.incl t) = T'.incl t :=
  tateEquiv_apply _ _ _ _ _ _ t

theorem equiv_rho (T T' : TateData A ℓ L G act) (g : G) (w : T.V) :
    equiv T T' (T.ρ g w) = T'.ρ g (equiv T T' w) := by
  have h : ((equiv T T').toLinearMap ∘ₗ (T.ρ g).toLinearMap) =
      ((T'.ρ g).toLinearMap ∘ₗ (equiv T T').toLinearMap) := by
    refine LinearMap.ext_on_range T.spans fun t => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [← T.equivariant, equiv_incl, equiv_incl, T'.equivariant]
  exact congrArg (fun f : T.V →ₗ[ℚ_[ℓ]] T'.V => f w) h

/-- `e⁻¹` intertwines `ρ'` and `ρ`. -/
theorem rho_symm (T T' : TateData A ℓ L G act) (g : G) (v' : T'.V) :
    T.ρ g ((equiv T T').symm v') = (equiv T T').symm (T'.ρ g v') := by
  rw [LinearEquiv.eq_symm_apply, equiv_rho, LinearEquiv.apply_symm_apply]

theorem rhoInv_symm (T T' : TateData A ℓ L G act) (g : G) (v' : T'.V) :
    (T.ρ g).symm ((equiv T T').symm v') = (equiv T T').symm ((T'.ρ g).symm v') := by
  rw [LinearEquiv.eq_symm_apply, LinearEquiv.eq_symm_apply, ← equiv_rho, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The induced isomorphism of the `H¹ = Hom(V_ℓ, ℚ_ℓ)`. -/
def dualEquiv (T T' : TateData A ℓ L G act) : T.H1 ≃ₗ[ℚ_[ℓ]] T'.H1 := (equiv T T').symm.dualMap

theorem dualEquiv_apply (T T' : TateData A ℓ L G act) (χ : T.H1) (v' : T'.V) :
    dualEquiv T T' χ v' = χ ((equiv T T').symm v') := rfl

theorem dualEquiv_contra (T T' : TateData A ℓ L G act) (g : G) (χ : T.H1) :
    dualEquiv T T' (T.contra g χ) = T'.contra g (dualEquiv T T' χ) := by
  refine LinearMap.ext fun v' => ?_
  change χ ((T.ρ g).symm ((equiv T T').symm v')) = χ ((equiv T T').symm ((T'.ρ g).symm v'))
  rw [rhoInv_symm]

theorem fixed_iff (T T' : TateData A ℓ L G act) (g : G) (χ : T.H1) :
    (T.ρ g).toLinearMap.dualMap χ = χ ↔ (T'.ρ g).toLinearMap.dualMap (dualEquiv T T' χ) = dualEquiv T T' χ := by
  constructor
  · intro h
    refine LinearMap.ext fun v' => ?_
    have := congrArg (fun f : T.H1 => f ((equiv T T').symm v')) h
    simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe] at this
    change χ ((equiv T T').symm (T'.ρ g v')) = χ ((equiv T T').symm v')
    rw [← rho_symm, this]
  · intro h
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun f : T'.H1 => f (equiv T T' v)) h
    simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe, dualEquiv_apply] at this
    rw [← rho_symm, LinearEquiv.symm_apply_apply] at this
    simpa only [LinearMap.dualMap_apply, LinearEquiv.coe_coe] using this

theorem mem_inv_iff (T T' : TateData A ℓ L G act) (P : G → Prop) (χ : T.H1) :
    χ ∈ T.inv P ↔ dualEquiv T T' χ ∈ T'.inv P := by
  simp only [TateData.inv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  exact forall_congr' fun g => forall_congr' fun _ => fixed_iff T T' g χ

/-- A linear isomorphism intertwining two endomorphisms preserves the characteristic polynomial. -/
theorem charpoly_eq_of_intertwine {W W' : Type*} [AddCommGroup W] [Module ℚ_[ℓ] W] [Module.Finite ℚ_[ℓ] W]
    [AddCommGroup W'] [Module ℚ_[ℓ] W'] [Module.Finite ℚ_[ℓ] W'] (e : W ≃ₗ[ℚ_[ℓ]] W') (f : Module.End ℚ_[ℓ] W)
    (f' : Module.End ℚ_[ℓ] W') (h : ∀ w, e (f w) = f' (e w)) : f.charpoly = f'.charpoly := by
  have : e.conj f = f' := LinearMap.ext fun w' => by
    rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
  rw [← this, LinearEquiv.charpoly_conj]

/-- **Reader B's local factor does not depend on the chosen `TateData`.** -/
theorem localPoly_eq (T T' : TateData A ℓ L G act) (P : G → Prop) (F : G) :
    T.localPoly P F = T'.localPoly P F := by
  have stab : (∀ w ∈ T.inv P, T.contra F w ∈ T.inv P) ↔ (∀ w ∈ T'.inv P, T'.contra F w ∈ T'.inv P) := by
    constructor
    · intro h w hw
      obtain ⟨χ, rfl⟩ := (dualEquiv T T').surjective w
      rw [← dualEquiv_contra, ← mem_inv_iff]
      exact h χ ((mem_inv_iff T T' P χ).mpr hw)
    · intro h χ hχ
      rw [mem_inv_iff T T', dualEquiv_contra]
      exact h _ ((mem_inv_iff T T' P χ).mp hχ)
  unfold TateData.localPoly
  by_cases h : ∀ w ∈ T.inv P, T.contra F w ∈ T.inv P
  · rw [dif_pos h, dif_pos (stab.mp h)]
    congr 1
    have hmap : (T.inv P).map (dualEquiv T T').toLinearMap = T'.inv P := by
      ext w
      constructor
      · rintro ⟨χ, hχ, rfl⟩
        exact (mem_inv_iff T T' P χ).mp hχ
      · intro hw
        obtain ⟨χ, rfl⟩ := (dualEquiv T T').surjective w
        exact ⟨χ, (mem_inv_iff T T' P χ).mpr hw, rfl⟩
    refine charpoly_eq_of_intertwine ((dualEquiv T T').ofSubmodules _ _ hmap) _ _ fun w => ?_
    apply Subtype.ext
    simp only [LinearEquiv.ofSubmodules_apply, LinearMap.restrict_apply]
    exact dualEquiv_contra T T' F w.1
  · rw [dif_neg h, dif_neg (fun h' => h (stab.mpr h'))]

end FFBSDTateData
