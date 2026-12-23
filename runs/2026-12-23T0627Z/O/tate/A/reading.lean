import Mathlib

/-!
# Blind reading A: the Tate conjecture for divisors on surfaces over finite fields

Written from the brief only (Mathlib's general notions; see the comment block at the end).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct Abelian

noncomputable section

namespace ReaderTateA

universe u

/-! ## Smooth projective surfaces -/

section Surface

variable (k : Type u) [Field k]

/-- `Spec k`. -/
abbrev SpecK : Scheme.{u} := Spec (CommRingCat.of k)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous coordinate ring `k[x₀, …, x_N]`, graded by total degree. -/
abbrev projGrading (N : ℕ) : ℕ → Submodule k (MvPolynomial (Fin (N + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k

/-- Projective space `ℙᴺ_k = Proj k[x₀, …, x_N]`. -/
abbrev ProjSpace (N : ℕ) : Scheme.{u} := Proj (projGrading k N)

/-- The structure morphism `ℙᴺ_k ⟶ Spec k` (via the degree-zero part `k → (k[x])₀`). -/
def ProjSpace.toSpecK (N : ℕ) : ProjSpace k N ⟶ SpecK k :=
  Proj.toSpecZero (projGrading k N) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (projGrading k N 0)))

variable {k} in
/-- `f : X ⟶ Spec k` is a smooth projective surface over `k`: smooth of relative dimension 2,
proper, admitting a closed immersion into some `ℙᴺ_k` over `k`, and nonempty. -/
structure IsSmoothProjectiveSurface {X : Scheme.{u}} (f : X ⟶ SpecK k) : Prop where
  smooth : SmoothOfRelativeDimension 2 f
  proper : IsProper f
  projective : ∃ (N : ℕ) (i : X ⟶ ProjSpace k N), IsClosedImmersion i ∧ i ≫ ProjSpace.toSpecK k N = f
  nonempty : Nonempty X

end Surface

/-! ## The big étale site of `Spec k`, abelian sheaves, cohomology -/

section Site

variable (k : Type u) [Field k]

/-- The underlying category of the big étale site of `Spec k`: schemes over `k`. -/
abbrev Site : Type (u + 1) := Over (SpecK k)

/-- The étale topology on schemes over `k`. -/
abbrev J : GrothendieckTopology (Site k) := Scheme.etaleTopology.over (SpecK k)

/-- Abelian sheaves on the big étale site of `Spec k`. -/
abbrev Ab := Sheaf (J k) AddCommGrpCat.{u + 1}

/-- `Ext` groups in the abelian category of étale sheaves (via the derived category). -/
instance hasExtAb : HasExt.{u + 2} (Ab k) := HasExt.standard (Ab k)

/-- `U ↦ ℤ[h_U]`, the free abelian sheaf on the sheaf of sets represented by `U`. -/
def zFun : Site k ⥤ Ab k :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj
      (uliftFunctor.{u + 1, u} ⋙ AddCommGrpCat.free.{u + 1}) ⋙
    presheafToSheaf (J k) AddCommGrpCat.{u + 1}

/-- Étale cohomology `Hⁿ(U_et, F) = Extⁿ(ℤ[h_U], F)`. -/
abbrev HH (F : Ab k) (n : ℕ) (U : Site k) := Ext ((zFun k).obj U) F n

variable {k}

/-- Pullback in cohomology along `g : V ⟶ U`. -/
def pull {U V : Site k} (g : V ⟶ U) (F : Ab k) (n : ℕ) : HH k F n U →+ HH k F n V :=
  (Ext.mk₀ ((zFun k).map g)).precomp F (zero_add n)

/-- Pushforward in cohomology along a morphism of sheaves `φ : F ⟶ G`. -/
def push {F G : Ab k} (φ : F ⟶ G) (n : ℕ) (U : Site k) : HH k F n U →+ HH k G n U :=
  (Ext.mk₀ φ).postcomp _ (add_zero n)

lemma pull_comp {U V W : Site k} (g : V ⟶ U) (h : W ⟶ V) (F : Ab k) (n : ℕ) (x : HH k F n U) :
    pull h F n (pull g F n x) = pull (h ≫ g) F n x := by
  simp only [pull, Ext.precomp, Ext.bilinearComp_apply_apply, Functor.map_comp]
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

lemma pull_push {U V : Site k} (g : V ⟶ U) {F G : Ab k} (φ : F ⟶ G) (n : ℕ) (x : HH k F n U) :
    push φ n V (pull g F n x) = pull g G n (push φ n U x) := by
  simp only [pull, push, Ext.precomp, Ext.postcomp, Ext.bilinearComp_apply_apply,
    AddMonoidHom.flip_apply]
  rw [Ext.comp_assoc_of_third_deg_zero]

end Site

/-! ## `𝔾_m`, `μ_{ℓⁿ}`, the Kummer sequence -/

section Kummer

variable (k : Type u) [Field k]

/-- The presheaf of units `U ↦ Γ(U, 𝒪_U)ˣ` (written additively) on schemes over `k`. -/
def GmPre : (Site k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (Over.forget (SpecK k)).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    CommGrpCat.toAddCommGrp ⋙ AddCommGrpCat.uliftFunctor.{u + 1}

/-- The étale sheaf `𝔾_m` (the sheafification of `GmPre`, which is already a sheaf). -/
def Gm : Ab k := (presheafToSheaf (J k) AddCommGrpCat.{u + 1}).obj (GmPre k)

variable (ℓ : ℕ)

/-- `x ↦ x^{ℓⁿ}` on `𝔾_m` (additively: multiplication by `ℓⁿ`). -/
def kum (n : ℕ) : Gm k ⟶ Gm k := (ℓ ^ n) • 𝟙 (Gm k)

/-- `μ_{ℓⁿ} = ker (x ↦ x^{ℓⁿ} : 𝔾_m → 𝔾_m)`. -/
abbrev mu (n : ℕ) : Ab k := kernel (kum k ℓ n)

lemma kum_succ (n : ℕ) : (ℓ • 𝟙 (Gm k)) ≫ kum k ℓ n = kum k ℓ (n + 1) := by
  simp only [kum, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, smul_smul,
    pow_succ, mul_comm]

/-- The transition map `μ_{ℓⁿ⁺¹} → μ_{ℓⁿ}`, `x ↦ x^ℓ`. -/
def muMap (n : ℕ) : mu k ℓ (n + 1) ⟶ mu k ℓ n :=
  kernel.lift (kum k ℓ n) (kernel.ι (kum k ℓ (n + 1)) ≫ (ℓ • 𝟙 (Gm k))) (by
    rw [Category.assoc, kum_succ, kernel.condition])

/-- The Kummer sequence `0 → μ_{ℓⁿ} → 𝔾_m → 𝔾_m → 0` (as a short complex). -/
def kummerSC (n : ℕ) : ShortComplex (Ab k) :=
  ShortComplex.mk (kernel.ι (kum k ℓ n)) (kum k ℓ n) (kernel.condition _)

/-- Exactness of the Kummer sequence on the right: `x ↦ x^{ℓⁿ}` is an epimorphism of étale
sheaves (true for `ℓ` invertible on `Spec k`; taken as a hypothesis, see the comment block). -/
def KummerEpi : Prop := ∀ n : ℕ, Epi (kum k ℓ n)

variable {k ℓ}

lemma kummerSC_shortExact (hK : KummerEpi k ℓ) (n : ℕ) : (kummerSC k ℓ n).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (kum k ℓ n))
  mono_f := by dsimp [kummerSC]; infer_instance
  epi_g := hK n

variable (k ℓ)

/-- The morphism of Kummer sequences `(ℓ-th power, ℓ-th power, id)` from level `n+1` to `n`. -/
def kummerHom (n : ℕ) : kummerSC k ℓ (n + 1) ⟶ kummerSC k ℓ n where
  τ₁ := muMap k ℓ n
  τ₂ := ℓ • 𝟙 (Gm k)
  τ₃ := 𝟙 (Gm k)
  comm₁₂ := by simp [kummerSC, muMap]
  comm₂₃ := by simp only [kummerSC, Category.comp_id]; exact kum_succ k ℓ n

lemma mu_nsmul_id (n : ℕ) : (ℓ ^ n) • 𝟙 (mu k ℓ n) = 0 := by
  rw [← cancel_mono (kernel.ι (kum k ℓ n)), zero_comp, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id (kernel.ι (kum k ℓ n)), ← Preadditive.comp_nsmul]
  exact kernel.condition _

end Kummer

/-! ## The base change `X_K` and the Galois action -/

section Galois

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ SpecK k)
variable (K : Type u) [Field K] [Algebra k K]

/-- `Spec K ⟶ Spec k`. -/
def specMap : Spec (CommRingCat.of K) ⟶ SpecK k :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

/-- `X` as an object of the site. -/
abbrev Xo : Site k := Over.mk f

/-- `X_K = X ×_{Spec k} Spec K` as an object of the site. -/
abbrev XKo : Site k := Over.mk (pullback.fst f (specMap K) ≫ f)

/-- The projection `X_K ⟶ X`. -/
def proj : XKo f K ⟶ Xo f := Over.homMk (pullback.fst f (specMap K)) rfl

variable {K}

/-- `Spec σ : Spec K ⟶ Spec K` for `σ ∈ Aut_k(K)`. -/
def specAut (σ : K ≃ₐ[k] K) : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (σ : K →+* K))

lemma specAut_comp (σ : K ≃ₐ[k] K) : specAut σ ≫ specMap K = specMap (k := k) K := by
  rw [specAut, specMap, ← Spec.map_comp]
  congr 1
  ext x
  simp

/-- `id_X × Spec σ : X_K ⟶ X_K` (the Galois action through the second factor), over `k`. -/
def galAut (σ : K ≃ₐ[k] K) : XKo f K ⟶ XKo f K :=
  Over.homMk (pullback.map f (specMap K) f (specMap K) (𝟙 X) (specAut σ) (𝟙 _)
    (by simp) (by simp [specAut_comp]))
    (by simp only [Over.mk_hom, pullback.map, pullback.lift_fst_assoc, Category.comp_id])

lemma galAut_proj (σ : K ≃ₐ[k] K) : galAut f σ ≫ proj f K = proj f K := by
  ext
  simp only [galAut, proj, Over.comp_left, Over.homMk_left, pullback.map, pullback.lift_fst,
    Category.comp_id]

end Galois

/-! ## The ℓ-adic cohomology `H²(X_K, ℤ_ℓ(1))` with its Galois action -/

section Adic

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ SpecK k)
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable (K : Type u) [Field K] [Algebra k K]

instance neZero_pow (n : ℕ) : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩

/-- Level `n`: `H²(X_K, μ_{ℓⁿ})`. -/
abbrev Lvl (n : ℕ) : Type (u + 2) := HH k (mu k ℓ n) 2 (XKo f K)

instance (n : ℕ) : AddCommGroup (Lvl f ℓ K n) :=
  inferInstanceAs (AddCommGroup (HH k (mu k ℓ n) 2 (XKo f K)))

omit hℓ in
lemma Lvl_kill (n : ℕ) (x : Lvl f ℓ K n) : (ℓ ^ n) • x = 0 := by
  have key : ∀ m : ℕ, (x : HH k (mu k ℓ n) 2 (XKo f K)).comp
      (Ext.mk₀ (m • 𝟙 (mu k ℓ n))) (add_zero 2) = m • x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id, succ_nsmul]
  rw [← key, mu_nsmul_id, Ext.mk₀_zero]
  exact Ext.comp_zero _ _ _ _ _

omit hℓ in
lemma Lvl_mod (n c : ℕ) (x : Lvl f ℓ K n) : (c % ℓ ^ n) • x = c • x := by
  conv_rhs => rw [← Nat.mod_add_div c (ℓ ^ n)]
  rw [add_nsmul, mul_nsmul', Lvl_kill, add_zero]

/-- `ℤ_ℓ` acts on `H²(X_K, μ_{ℓⁿ})` through `ℤ_ℓ → ℤ/ℓⁿ`. -/
instance (n : ℕ) : SMul ℤ_[ℓ] (Lvl f ℓ K n) :=
  ⟨fun a x => (PadicInt.toZModPow n a).val • x⟩

lemma Lvl_smul_def (n : ℕ) (a : ℤ_[ℓ]) (x : Lvl f ℓ K n) :
    a • x = (PadicInt.toZModPow n a).val • x := rfl

instance (n : ℕ) : Module ℤ_[ℓ] (Lvl f ℓ K n) where
  one_smul x := by
    rw [Lvl_smul_def, map_one, ZMod.val_one_eq_one_mod, Lvl_mod, one_nsmul]
  mul_smul a b x := by
    simp only [Lvl_smul_def, map_mul, ZMod.val_mul, Lvl_mod, mul_nsmul']
  smul_zero a := by simp [Lvl_smul_def]
  smul_add a x y := by simp [Lvl_smul_def]
  add_smul a b x := by
    simp only [Lvl_smul_def, map_add, ZMod.val_add, Lvl_mod, add_nsmul]
  zero_smul x := by simp [Lvl_smul_def]

/-- The transition map `H²(X_K, μ_{ℓⁿ⁺¹}) → H²(X_K, μ_{ℓⁿ})` induced by `μ_{ℓⁿ⁺¹} → μ_{ℓⁿ}`. -/
def tr (n : ℕ) : Lvl f ℓ K (n + 1) →+ Lvl f ℓ K n := push (muMap k ℓ n) 2 (XKo f K)

lemma val_toZModPow_succ (n : ℕ) (a : ℤ_[ℓ]) :
    (PadicInt.toZModPow (n + 1) a).val % ℓ ^ n = (PadicInt.toZModPow n a).val := by
  rw [← PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n), RingHom.comp_apply,
    ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

lemma tr_smul (n : ℕ) (a : ℤ_[ℓ]) (x : Lvl f ℓ K (n + 1)) :
    tr f ℓ K n (a • x) = a • tr f ℓ K n x := by
  rw [Lvl_smul_def, Lvl_smul_def, map_nsmul, ← Lvl_mod, val_toZModPow_succ]

/-- `H²(X_K, ℤ_ℓ(1)) = lim_n H²(X_K, μ_{ℓⁿ})`, as compatible sequences. -/
def H2Zl : Submodule ℤ_[ℓ] (∀ n, Lvl f ℓ K n) where
  carrier := {x | ∀ n, tr f ℓ K n (x (n + 1)) = x n}
  add_mem' {x y} hx hy n := by simp [map_add, hx n, hy n]
  zero_mem' n := by simp
  smul_mem' a x hx n := by simp [tr_smul, hx n]

lemma mem_H2Zl (x : ∀ n, Lvl f ℓ K n) :
    x ∈ H2Zl f ℓ K ↔ ∀ n, tr f ℓ K n (x (n + 1)) = x n := Iff.rfl

variable {K}

/-- The action of `σ` on `H²(X_K, μ_{ℓⁿ})`. -/
def galLvl (σ : K ≃ₐ[k] K) (n : ℕ) : Lvl f ℓ K n →+ Lvl f ℓ K n :=
  pull (galAut f σ) (mu k ℓ n) 2

omit hℓ in
lemma galLvl_tr (σ : K ≃ₐ[k] K) (n : ℕ) (x : Lvl f ℓ K (n + 1)) :
    tr f ℓ K n (galLvl f ℓ σ (n + 1) x) = galLvl f ℓ σ n (tr f ℓ K n x) :=
  pull_push _ _ _ x

/-- The action of `σ ∈ Gal(K/k)` on `H²(X_K, ℤ_ℓ(1))`. -/
def galZl (σ : K ≃ₐ[k] K) : H2Zl f ℓ K →ₗ[ℤ_[ℓ]] H2Zl f ℓ K where
  toFun x := ⟨fun n => galLvl f ℓ σ n (x.1 n), fun n => by rw [galLvl_tr, x.2 n]⟩
  map_add' x y := by ext n; simp
  map_smul' a x := by
    ext n
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, Lvl_smul_def, map_nsmul]

/-- The Galois invariants `H²(X_K, ℤ_ℓ(1))^{Gal(K/k)}`. -/
def invZl : Submodule ℤ_[ℓ] (H2Zl f ℓ K) where
  carrier := {x | ∀ σ : K ≃ₐ[k] K, galZl f ℓ σ x = x}
  add_mem' hx hy σ := by simp [map_add, hx σ, hy σ]
  zero_mem' σ := by simp
  smul_mem' a x hx σ := by simp [map_smul, hx σ]

lemma mem_invZl (x : H2Zl f ℓ K) : x ∈ invZl f ℓ (K := K) ↔ ∀ σ : K ≃ₐ[k] K, galZl f ℓ σ x = x :=
  Iff.rfl

variable (K)

/-- `H²(X_K, ℚ_ℓ(1)) = ℚ_ℓ ⊗_{ℤ_ℓ} H²(X_K, ℤ_ℓ(1))`. -/
abbrev H2Ql := ℚ_[ℓ] ⊗[ℤ_[ℓ]] H2Zl f ℓ K

variable {K}

/-- The Galois invariants `H²(X_K, ℚ_ℓ(1))^{Gal(K/k)}` (for the action `id ⊗ σ`). -/
def invQl : Submodule ℚ_[ℓ] (H2Ql f ℓ K) where
  carrier := {y | ∀ σ : K ≃ₐ[k] K, (galZl f ℓ σ).baseChange ℚ_[ℓ] y = y}
  add_mem' hx hy σ := by simp [map_add, hx σ, hy σ]
  zero_mem' σ := by simp
  smul_mem' a x hx σ := by simp [map_smul, hx σ]

lemma mem_invQl (y : H2Ql f ℓ K) :
    y ∈ invQl f ℓ (K := K) ↔ ∀ σ : K ≃ₐ[k] K, (galZl f ℓ σ).baseChange ℚ_[ℓ] y = y := Iff.rfl

end Adic

/-! ## Pic and the cycle class map -/

section Cycle

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ SpecK k)
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (K : Type u) [Field K] [Algebra k K]

/-- `Pic(X) = H¹(X_et, 𝔾_m)`. -/
abbrev Pic := HH k (Gm k) 1 (Xo f)

variable {ℓ} (hK : KummerEpi k ℓ)

/-- The Kummer boundary `c₁ : Pic(X) = H¹(X_et, 𝔾_m) → H²(X_et, μ_{ℓⁿ})`. -/
def kummerBoundary (n : ℕ) : Pic f →+ HH k (mu k ℓ n) 2 (Xo f) :=
  (kummerSC_shortExact hK n).extClass.postcomp _ (rfl : 1 + 1 = 2)

/-- `c₁` followed by pullback along `X_K ⟶ X`: `Pic(X) → H²(X_K, μ_{ℓⁿ})`. -/
def cycleLvl (n : ℕ) : Pic f →+ Lvl f ℓ K n :=
  (pull (proj f K) (mu k ℓ n) 2).comp (kummerBoundary f hK n)

omit [Fact ℓ.Prime] in
lemma kummerBoundary_apply (n : ℕ) (L : Pic f) :
    kummerBoundary f hK n L = L.comp (kummerSC_shortExact hK n).extClass (rfl : 1 + 1 = 2) := rfl

omit [Fact ℓ.Prime] in
lemma comp_aux {Z A B C : Ab k} (L : Ext Z A 1) (e : Ext A B 1) (g : B ⟶ C) (e' : Ext A C 1)
    (h : e.comp (Ext.mk₀ g) (add_zero 1) = (Ext.mk₀ (𝟙 A)).comp e' (zero_add 1)) :
    (L.comp e (rfl : 1 + 1 = 2)).comp (Ext.mk₀ g) (add_zero 2) = L.comp e' (rfl : 1 + 1 = 2) := by
  rw [Ext.comp_assoc_of_third_deg_zero, h, Ext.mk₀_id_comp]

omit [Fact ℓ.Prime] in
lemma tr_cycleLvl (n : ℕ) (L : Pic f) :
    tr f ℓ K n (cycleLvl f K hK (n + 1) L) = cycleLvl f K hK n L := by
  simp only [tr, cycleLvl, AddMonoidHom.comp_apply]
  rw [pull_push]
  congr 1
  exact comp_aux L _ (muMap k ℓ n) _
    ((kummerSC_shortExact hK (n + 1)).extClass_naturality (kummerSC_shortExact hK n)
      (kummerHom k ℓ n))

/-- The cycle class map `Pic(X) → H²(X_K, ℤ_ℓ(1))` (limit over `n`). -/
def cycleZl : Pic f →+ H2Zl f ℓ K where
  toFun L := ⟨fun n => cycleLvl f K hK n L, (mem_H2Zl f ℓ K _).2 fun n => tr_cycleLvl f K hK n L⟩
  map_zero' := by ext n; simp
  map_add' L M := by ext n; simp

lemma cycleZl_inv (L : Pic f) : cycleZl f K hK L ∈ invZl f ℓ (K := K) := by
  refine (mem_invZl f ℓ _).2 fun σ => ?_
  apply Subtype.ext
  funext n
  exact (pull_comp _ _ _ _ _).trans (by rw [galAut_proj]; rfl)

/-- `Pic(X) → H²(X_K, ℤ_ℓ(1))^{Gal}`. -/
def cycleInvZl : Pic f →+ invZl f ℓ (K := K) where
  toFun L := ⟨cycleZl f K hK L, cycleZl_inv f K hK L⟩
  map_zero' := by ext1; simp
  map_add' L M := by ext1; simp

/-- The integral cycle class map `Pic(X) ⊗_ℤ ℤ_ℓ → H²(X_K, ℤ_ℓ(1))^{Gal}` (ℤ_ℓ-linear extension). -/
def cycleClassZl : ℤ_[ℓ] ⊗[ℤ] Pic f →ₗ[ℤ_[ℓ]] invZl f ℓ (K := K) :=
  LinearMap.liftBaseChange ℤ_[ℓ]
    { toFun := cycleInvZl f K hK
      map_add' := map_add _
      map_smul' := fun c L => by
        rw [RingHom.id_apply, map_zsmul] }

lemma cycleZl_invQ (L : Pic f) :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] cycleZl f K hK L ∈ invQl f ℓ (K := K) := by
  refine (mem_invQl f ℓ _).2 fun σ => ?_
  rw [LinearMap.baseChange_tmul]
  congr 1
  exact (mem_invZl f ℓ _).1 (cycleZl_inv f K hK L) σ

/-- `Pic(X) → H²(X_K, ℚ_ℓ(1))^{Gal}`, `L ↦ 1 ⊗ c(L)`. -/
def cycleInvQl : Pic f →+ invQl f ℓ (K := K) where
  toFun L := ⟨(1 : ℚ_[ℓ]) ⊗ₜ cycleZl f K hK L, cycleZl_invQ f K hK L⟩
  map_zero' := by ext1; simp
  map_add' L M := by ext1; simp [TensorProduct.tmul_add]

/-- The rational cycle class map `Pic(X) ⊗_ℤ ℚ_ℓ → H²(X_K, ℚ_ℓ(1))^{Gal}` (ℚ_ℓ-linear extension
of `L ↦ 1 ⊗ c(L)`). -/
def cycleClassQl : ℚ_[ℓ] ⊗[ℤ] Pic f →ₗ[ℚ_[ℓ]] invQl f ℓ (K := K) :=
  LinearMap.liftBaseChange ℚ_[ℓ]
    { toFun := cycleInvQl f K hK
      map_add' := map_add _
      map_smul' := fun c L => by
        rw [RingHom.id_apply, map_zsmul] }

end Cycle

/-! ## The claims -/

/-- **Tate conjecture for divisors on surfaces over finite fields, rational form.** -/
theorem reading_tate_rational (k : Type u) [Field k] [Finite k]
    (X : Scheme.{u}) (f : X ⟶ SpecK k) (hX : IsSmoothProjectiveSurface f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar k)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (hK : KummerEpi k ℓ) :
    Function.Surjective (cycleClassQl f K hK) := sorry

/-- **Tate conjecture for divisors on surfaces over finite fields, integral form.** -/
theorem reading_tate_integral (k : Type u) [Field k] [Finite k]
    (X : Scheme.{u}) (f : X ⟶ SpecK k) (hX : IsSmoothProjectiveSurface f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar k)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (hK : KummerEpi k ℓ) :
    Function.Surjective (cycleClassZl f K hK) := sorry

end ReaderTateA

end

/-!
## Choices and justifications (reader A)

**Surface.** `IsSmoothProjectiveSurface f` for `f : X ⟶ Spec k` (`X : Scheme.{u}`, `k : Type u`):
`SmoothOfRelativeDimension 2 f` (Mathlib: locally standard smooth of relative dimension 2, so
`X` is smooth over `k` and every component has dimension 2 — this is how "dimension 2" is
expressed), `IsProper f`, *projective*: there are `N` and a closed immersion
`i : X ⟶ ℙᴺ_k` with `i ≫ (ℙᴺ_k → Spec k) = f`, where `ℙᴺ_k = Proj k[x₀,…,x_N]` (Mathlib's `Proj`
of `MvPolynomial (Fin (N+1)) k` graded by total degree, structure map
`Proj.toSpecZero` followed by `Spec` of `k → (k[x])₀`) — Hartshorne's definition over a field;
and `Nonempty X`. Properness is implied by the closed immersion but kept explicit. I do not
require geometric connectedness/integrality: the conjecture for all smooth projective surfaces
is the general (and standard) form; it is equivalent to the geometrically connected case (a
component of `X` is geometrically connected over a finite extension `k'` and the statements
over `k` and `k'` correspond), so nothing is gained or lost; I keep the more general,
literal reading.

**Site, sheaves, cohomology.** All étale cohomology is computed on the *big étale site of
`Spec k`*: the category `Over (Spec k)` with `Scheme.etaleTopology.over (Spec k)`, sheaves with
values in `AddCommGrpCat.{u+1}` (one universe up, so that sheafification exists on this large
site; Mathlib finds `HasSheafify` and the abelian structure). For an abelian sheaf `F` and
`U` over `k`, `Hⁿ(U_et, F) := Extⁿ(ℤ[h_U]^sh, F)` (`HH`), with `ℤ[h_U]^sh` the sheafified free
abelian presheaf on the representable `h_U` (`zFun`) and `Ext` the Yoneda/derived-category Ext
of Mathlib (`HasExt.standard`). This is the standard identity `Hⁿ(U, F) = Extⁿ(j_!ℤ, F)`, and
cohomology on the big étale site of an object agrees with small-site étale cohomology
(`(Sch/k)_Et/U = (Sch/U)_Et`, and big and small étale cohomology agree). Working on one site
over `k` makes `Hⁿ(–, F)` contravariantly functorial in `U` (`pull`), which gives both the
pullback along `X_K → X` and the Galois action, and covariantly functorial in `F` (`push`).
- `𝔾_m` (`Gm`): sheafification of `U ↦ Γ(U, 𝒪_U)ˣ` (written additively; `GmPre` is
  `Scheme.Γ` composed with units), which is already an étale sheaf, so sheafifying changes
  nothing up to isomorphism.
- `x ↦ x^{ℓⁿ}` is `(ℓ^n) • 𝟙 𝔾_m` (`kum`), and `μ_{ℓⁿ} := kernel (kum n)` in the abelian
  category of sheaves (`mu`) — literally "the kernel of ℓⁿ on 𝔾_m".
- `Pic(X) := H¹(X_et, 𝔾_m)` (brief's second description; Hilbert 90).
- Transition `μ_{ℓⁿ⁺¹} → μ_{ℓⁿ}`, `x ↦ x^ℓ`: `kernel.lift` of `ι ≫ ℓ • 𝟙` (`muMap`).
- `H²(X_K, ℤ_ℓ(1)) := lim_n H²(X_K, μ_{ℓⁿ})`, realised as the `ℤ_ℓ`-submodule `H2Zl` of
  `∏ₙ H²(X_K, μ_{ℓⁿ})` of compatible sequences. `ℤ_ℓ` acts on level `n` through
  `PadicInt.toZModPow n : ℤ_ℓ → ℤ/ℓⁿ` (each level is killed by `ℓⁿ`, proved: `Lvl_kill`), and
  the transition maps are `ℤ_ℓ`-linear (`tr_smul`). The twist `(1)` is built in: the
  coefficients are `μ_{ℓⁿ}`, not `ℤ/ℓⁿ`.
- `H²(X_K, ℚ_ℓ(1)) := ℚ_ℓ ⊗_{ℤ_ℓ} H²(X_K, ℤ_ℓ(1))` (`H2Ql`).

**Galois action and invariants.** `K` is any field with `[Algebra k K] [IsAlgClosure k K]`
(universally quantified), `X_K := pullback f (Spec K → Spec k)` viewed over `k` (`XKo`),
`Gal(K/k) := K ≃ₐ[k] K`. For `σ`, `galAut σ := pullback.map … (𝟙 X) (Spec σ) (𝟙)` is the
automorphism `id_X × Spec σ` of `X_K` over `k` (action through the second factor); it acts on
`H²(X_K, μ_{ℓⁿ})` by `pull`, commutes with the transition maps (`galLvl_tr`), hence acts
`ℤ_ℓ`-linearly on the limit (`galZl`) and by `id ⊗ σ` on the `ℚ_ℓ` version. Invariants
(`invZl`, `invQl`) are the elements fixed by every `σ`. (`Spec σ` is contravariant in `σ`, i.e.
this is the action of `σ⁻¹` up to convention, which does not change the invariants.)

**Cycle class map.** `kummerBoundary n : H¹(X, 𝔾_m) → H²(X, μ_{ℓⁿ})` is Yoneda product with
the extension class (`ShortExact.extClass`) of the Kummer sequence `0 → μ_{ℓⁿ} → 𝔾_m → 𝔾_m → 0`
(= the connecting homomorphism of the long exact sequence), followed by `pull` along
`X_K → X` (`cycleLvl`). Compatibility with the transition maps (`tr_cycleLvl`) is *proved* from
Mathlib's `extClass_naturality` applied to the morphism of Kummer sequences `(x ↦ x^ℓ,
x ↦ x^ℓ, id)`, giving `Pic(X) → H²(X_K, ℤ_ℓ(1))` (`cycleZl`); its image is *proved* to be Galois
invariant (`cycleZl_inv`, from `galAut σ ≫ proj = proj`). The maps of the claims are the
`ℤ_ℓ`- resp. `ℚ_ℓ`-linear extensions (`LinearMap.liftBaseChange`) to `ℤ_ℓ ⊗_ℤ Pic(X)` resp.
`ℚ_ℓ ⊗_ℤ Pic(X)` (the scalar ring written on the left; canonically `≅ Pic(X) ⊗_ℤ ℤ_ℓ`), with
codomain the invariant submodule; the rational one extends `L ↦ 1 ⊗ c(L)`. The claims are
`Function.Surjective` of these maps — literally the brief's statements.

**The one non-definitional input: `KummerEpi k ℓ`.** To *form* the extension class one needs
the Kummer sequence to be short exact. Exactness at `μ` and in the middle hold by construction
(kernel); right exactness, i.e. that `x ↦ x^{ℓⁿ}` is an epimorphism of étale sheaves on schemes
over `k`, is the standard fact (étale-locally `R → R[T]/(T^{ℓⁿ} - u)` is étale and faithfully
flat since `ℓ ∈ k^×`), but I did not formalise its proof; it is a hypothesis `hK` of both
theorems. It concerns only `k` and `ℓ` (not `X`), is true for every `k` with `ℓ ≠ char k`, and
is a `Prop`, so it pins nothing and adds no data: with it the theorems are equivalent to the
intended ones. (If it were false the claim would be vacuous for that `(k, ℓ)`; it is not.)

**Junk values / non-triviality.**
- Cohomology is genuine Ext in the abelian category of étale sheaves (no `0`/`PUnit`
  placeholder); `H²(X_K, μ_{ℓⁿ})` is non-zero for any nonempty projective surface (it
  contains the class of a hyperplane section, of non-zero degree mod `ℓⁿ` up to a power of
  `ℓ`), and the limit `H²(X_K, ℤ_ℓ(1))` has positive rank, so the targets are not
  subsingletons.
- The invariant subgroups are defined by `galZl σ x = x` for the genuine action
  `id_X × Spec σ`; they are not the whole group by construction (the Frobenius acts
  non-trivially on `H²` in general, e.g. on transcendental classes of a K3 or on the
  `Pic(X_K)`-part not defined over `k`).
- The cycle class map is built from the Kummer extension class, not zero; on a hyperplane
  class it is non-zero (non-torsion in the limit).
- The class of surfaces is non-empty (e.g. `ℙ²_k`), nonempty `X` is required, and
  `ℓ ≠ ringChar k` excludes `ℓ = char k`; `ℓ` is prime (`Fact ℓ.Prime`, needed for `ℤ_[ℓ]`).
- Quantifiers: every universe level `u`, every finite field `k : Type u`, every
  `X : Scheme.{u}` with structure map `f` satisfying `IsSmoothProjectiveSurface`, every prime
  `ℓ ≠ char k`, every algebraic closure `K : Type u` of `k`.
So neither claim is trivially true: both are statements of the Tate conjecture for divisors
(rational, resp. integral form) about non-degenerate objects.
-/
