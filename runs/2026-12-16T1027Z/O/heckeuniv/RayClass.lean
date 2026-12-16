import Mathlib
import ComparatorChallenges.HeckeArtin
import Readings.HAA
import Closure.HAHecke
import Closure.HAHeckeUniv

/-!
# Reader A's ray class characters give idèle class characters (`RayClassBridge`)

Run 2026-12-16T1027Z, row O174. Target: `TargetO.HAHecke.A.RayClassBridge χ` (Closure/HAHecke.lean)
for every `χ : ReaderHAA.FiniteOrderHeckeCharacter K`, `K : Type` (and `RayClassBridgeU` for
`K : Type u`).

Construction: `χ̃` on finitely supported divisors (value `χ(v)` at primes `v` coprime to `𝔪`, value
`1` at the bad primes); the idèle divisor `ideleDiv` (`v(a_v) = exp (-(div a) v)`); the subgroup
`rayS χ` of idèles with `v(a_v - 1) ≤ exp (-N𝔪)` at the bad primes (`N𝔪 ≥ ord_v 𝔪`) and positive
at `χ`'s real places; `ψ(a) := χ̃(div(γ a))` for any `γ ∈ Kˣ` with `γ a ∈ rayS χ`.

Status: sorry-free (standard axioms).
* `rayClassBridge` (fields in `Type`) and `rayClassBridgeU` (every universe, via reader B's
  form `psiB` and `TargetO.HAHeckeUniv.smallModel_all`); closures `hecke_closes_A` (frozen ⇒
  `ReaderHAA.reading_hecke.{0}`) and `hecke_closes_A_univ` (frozen ⇒ `reading_hecke.{u}`).
* Step 1: `chiTilde` (hom, finite order), `chiTilde_idealDiv`; `exists_ideleDiv`.
* Ray subgroups `rayS`, `rayU`, `rayU_open`.
* Step 2: `chiTilde_ray` from `ray_quotient` (`exists_denominator`: CRT
  `IsDedekindDomain.exists_forall_sub_mem_ideal` + factor counts; `mem_modulus_of_val`) and
  `trivial_on_ray`.
* Step 3: `ray_approx` = `exists_finite_approx` (density of `K` in each `K_v`,
  `HeightOneSpectrum.denseRange_algebraMap`, glued by CRT in `exists_simul_approx`) +
  `exists_sign_approx` (`InfiniteAdeleRing.denseRange_algebraMap`), combined as
  `γ = (1 + N𝔪^k t) β`.
* Step 4: `ψ` well defined, hom, principal, finite order, continuous (trivial on open `rayU`),
  unramified with value `χ(v)` on uniformizers at good `v`.
-/

namespace TargetO.HARayClass

open NumberField IsDedekindDomain
open OAI.NumberTheory.ExtendedRiemannHypothesis
open ReaderHAA
open scoped Classical

noncomputable section

universe u

/-- Idèles (any universe). -/
abbrev IdelesU (K : Type u) [Field K] [NumberField K] := (AdeleRing (𝓞 K) K)ˣ

/-- Finite primes (any universe). -/
abbrev FPrime (K : Type u) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type u} [Field K] [NumberField K]

/-- Primes not coprime to the modulus (any universe). -/
noncomputable def badS (χ : FiniteOrderHeckeCharacter K) : Finset (FPrime K) :=
  (TargetO.HAHecke.A.finite_badU χ).toFinset

theorem mem_badS (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) :
    v ∈ badS χ ↔ v.asIdeal ⊔ χ.modulus ≠ ⊤ := by
  rw [badS, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

/-! ## Components of idèles -/

/-- The finite component of an idèle at `v`. -/
noncomputable def fc (a : IdelesU K) (v : FPrime K) : v.adicCompletion K :=
  (a : AdeleRing (𝓞 K) K).2 v

/-- The real component of an idèle at a real place. -/
noncomputable def rc (a : IdelesU K) (w : {w : InfinitePlace K // w.IsReal}) : ℝ :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 ((a : AdeleRing (𝓞 K) K).1 w.1)

/-- Principal idèles. -/
noncomputable def princ : Kˣ →* IdelesU K :=
  Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom

/-! ## Step 1: `χ` on divisors -/

/-- Good primes: coprime to the modulus. -/
def Good (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) : Prop :=
  v.asIdeal ⊔ χ.modulus = ⊤

/-- `χ(v)` as a unit at good primes, `1` at bad primes. -/
noncomputable def chiU (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) : ℂˣ :=
  if h : Good χ v then Units.mk0 (χ.toFun v.asIdeal) (fun h0 => ((χ.eq_zero_iff _ v.ne_bot).1 h0) h)
  else 1

theorem chiU_good (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) (h : Good χ v) :
    (chiU χ v : ℂ) = χ.toFun v.asIdeal := by
  simp [chiU, h]

theorem chiU_bad (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) (h : ¬ Good χ v) :
    chiU χ v = 1 := by
  simp [chiU, h]

/-- `χ̃` on divisors. -/
noncomputable def chiTilde (χ : FiniteOrderHeckeCharacter K) (n : FPrime K →₀ ℤ) : ℂˣ :=
  n.prod fun v k => chiU χ v ^ k

theorem chiTilde_add (χ : FiniteOrderHeckeCharacter K) (m n : FPrime K →₀ ℤ) :
    chiTilde χ (m + n) = chiTilde χ m * chiTilde χ n :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem chiTilde_zero (χ : FiniteOrderHeckeCharacter K) : chiTilde χ 0 = 1 :=
  Finsupp.prod_zero_index

theorem chiTilde_single (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) (k : ℤ) :
    chiTilde χ (Finsupp.single v k) = chiU χ v ^ k :=
  Finsupp.prod_single_index (zpow_zero _)

theorem chiTilde_of_bad (χ : FiniteOrderHeckeCharacter K) (n : FPrime K →₀ ℤ)
    (hn : ∀ v, Good χ v → n v = 0) : chiTilde χ n = 1 := by
  unfold chiTilde Finsupp.prod
  refine Finset.prod_eq_one fun v _ => ?_
  show chiU χ v ^ n v = 1
  by_cases hv : Good χ v
  · rw [hn v hv, zpow_zero]
  · rw [chiU_bad χ v hv, one_zpow]

theorem chiU_pow (χ : FiniteOrderHeckeCharacter K) (N : ℕ)
    (hN : ∀ a : Ideal (𝓞 K), a ≠ ⊥ → a ⊔ χ.modulus = ⊤ → χ.toFun a ^ N = 1)
    (v : FPrime K) : chiU χ v ^ N = 1 := by
  by_cases hv : Good χ v
  · ext; push_cast; rw [chiU_good χ v hv]; exact hN _ v.ne_bot hv
  · rw [chiU_bad χ v hv, one_pow]

theorem chiTilde_pow (χ : FiniteOrderHeckeCharacter K) (N : ℕ)
    (hN : ∀ a : Ideal (𝓞 K), a ≠ ⊥ → a ⊔ χ.modulus = ⊤ → χ.toFun a ^ N = 1)
    (n : FPrime K →₀ ℤ) : chiTilde χ n ^ N = 1 := by
  unfold chiTilde Finsupp.prod
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, chiU_pow χ N hN v, one_zpow]

/-! ## The idèle divisor -/

theorem fc_one (v : FPrime K) : fc (1 : IdelesU K) v = 1 := rfl

theorem fc_mul (a b : IdelesU K) (v : FPrime K) : fc (a * b) v = fc a v * fc b v := rfl

theorem fc_inv_mul (a : IdelesU K) (v : FPrime K) : fc a⁻¹ v * fc a v = 1 := by
  rw [← fc_mul, inv_mul_cancel, fc_one]

theorem fc_inv (a : IdelesU K) (v : FPrime K) : fc a⁻¹ v = (fc a v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (fc_inv_mul a v)

theorem fc_ne_zero (a : IdelesU K) (v : FPrime K) : fc a v ≠ 0 := fun h => by
  have := fc_inv_mul a v
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem val_fc_ne_zero (a : IdelesU K) (v : FPrime K) : Valued.v (fc a v) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (fc_ne_zero a v)

theorem rc_one (w : {w : InfinitePlace K // w.IsReal}) : rc (1 : IdelesU K) w = 1 := by
  show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 1 = 1
  exact map_one _

theorem rc_mul (a b : IdelesU K) (w : {w : InfinitePlace K // w.IsReal}) :
    rc (a * b) w = rc a w * rc b w := by
  show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
    (((a : AdeleRing (𝓞 K) K).1 w.1) * ((b : AdeleRing (𝓞 K) K).1 w.1)) = _
  exact map_mul _ _ _

theorem rc_inv (a : IdelesU K) (w : {w : InfinitePlace K // w.IsReal}) :
    rc a⁻¹ w = (rc a w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rc_mul, inv_mul_cancel, rc_one])

/-- The divisor of an idèle at the finite primes: `v(a_v) = exp (-(div a) v)`. -/
theorem exists_ideleDiv : ∃ d : IdelesU K →* Multiplicative (FPrime K →₀ ℤ),
    ∀ a v, Valued.v (fc a v) = WithZero.exp (-(Multiplicative.toAdd (d a) v)) := by
  let f : IdelesU K → FPrime K → ℤ := fun a v => -WithZero.log (Valued.v (fc a v))
  have hf : ∀ a, (Function.support (f a)).Finite := by
    intro a
    refine ((FiniteAdeleRing.finite_valued_one_lt (a : AdeleRing (𝓞 K) K).2).union
      (FiniteAdeleRing.finite_valued_one_lt ((a⁻¹ : IdelesU K) : AdeleRing (𝓞 K) K).2)).subset ?_
    intro v hv
    have hv' : WithZero.log (Valued.v (fc a v)) ≠ 0 := fun h => hv (by simp [f, h])
    have e1 : Valued.v (fc a v) = WithZero.exp (WithZero.log (Valued.v (fc a v))) :=
      (WithZero.exp_log (val_fc_ne_zero a v)).symm
    have e2 : Valued.v (fc a⁻¹ v) = WithZero.exp (-WithZero.log (Valued.v (fc a v))) := by
      rw [fc_inv, Valuation.map_inv, WithZero.exp_neg, ← e1]
    rcases lt_or_gt_of_ne hv' with h | h
    · right
      show 1 < Valued.v (fc a⁻¹ v)
      rw [e2, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    · left
      show 1 < Valued.v (fc a v)
      rw [e1, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact h
  refine ⟨MonoidHom.mk' (fun a => Multiplicative.ofAdd (Finsupp.ofSupportFinite (f a) (hf a)))
    ?_, ?_⟩
  · intro a b
    rw [← ofAdd_add]
    congr 1
    ext v
    rw [Finsupp.add_apply, Finsupp.ofSupportFinite_coe, Finsupp.ofSupportFinite_coe,
      Finsupp.ofSupportFinite_coe]
    show -WithZero.log (Valued.v (fc (a * b) v)) =
      -WithZero.log (Valued.v (fc a v)) + -WithZero.log (Valued.v (fc b v))
    rw [fc_mul, map_mul, WithZero.log_mul (val_fc_ne_zero a v) (val_fc_ne_zero b v), neg_add]
  · intro a v
    rw [MonoidHom.mk'_apply, toAdd_ofAdd, Finsupp.ofSupportFinite_coe]
    show _ = WithZero.exp (- -WithZero.log (Valued.v (fc a v)))
    rw [neg_neg]
    exact (WithZero.exp_log (val_fc_ne_zero a v)).symm

/-- The idèle divisor. -/
noncomputable def ideleDiv (K : Type u) [Field K] [NumberField K] :
    IdelesU K →* Multiplicative (FPrime K →₀ ℤ) :=
  Classical.choose (exists_ideleDiv (K := K))

theorem ideleDiv_spec (a : IdelesU K) (v : FPrime K) :
    Valued.v (fc a v) = WithZero.exp (-(Multiplicative.toAdd (ideleDiv K a) v)) :=
  Classical.choose_spec (exists_ideleDiv (K := K)) a v

theorem ideleDiv_eq (a : IdelesU K) (v : FPrime K) (k : ℤ)
    (h : Valued.v (fc a v) = WithZero.exp (-k)) : Multiplicative.toAdd (ideleDiv K a) v = k := by
  rw [ideleDiv_spec] at h
  exact neg_inj.1 (WithZero.exp_injective h)

/-- The finite components of `IdeleGroup.ofAdicCompletion (𝓞 K) K v x`. -/
theorem fc_ofAdic (v w : FPrime K) (x : (v.adicCompletion K)ˣ) :
    fc (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) w = Pi.mulSingle (M := fun w => w.adicCompletion K) v x.val w := by
  rfl

theorem ideleDiv_ofAdic (v : FPrime K) (x : (v.adicCompletion K)ˣ) (k : ℤ)
    (hx : Valued.v x.val = WithZero.exp (-k)) :
    Multiplicative.toAdd (ideleDiv K (IdeleGroup.ofAdicCompletion (𝓞 K) K v x)) = Finsupp.single v k := by
  ext w
  apply ideleDiv_eq
  rw [fc_ofAdic]
  by_cases hw : w = v
  · subst hw; simp [hx]
  · rw [Pi.mulSingle_eq_of_ne hw]
    simp [Ne.symm hw]

/-! ## The ray subgroup -/

/-- Congruent to `1` at the bad primes (exponent `N𝔪 ≥ ord_v 𝔪`), positive at `χ`'s real places. -/
def RayCond (χ : FiniteOrderHeckeCharacter K) (a : IdelesU K) : Prop :=
  (∀ v : FPrime K, ¬ Good χ v →
      Valued.v (fc a v - 1) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ))) ∧
    ∀ w ∈ χ.realPlaces, 0 < rc a w

theorem val_mul_sub_one {L : Type*} [Field L] (w : Valuation L (WithZero (Multiplicative ℤ))) {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1)
    {x y : L} (hx : w (x - 1) ≤ c) (hy : w (y - 1) ≤ c) : w (x * y - 1) ≤ c := by
  have hx1 : w x ≤ 1 := by
    have : w x = w ((x - 1) + 1) := by rw [sub_add_cancel]
    rw [this]; exact Valuation.map_add_le w (hx.trans hc) (by rw [map_one])
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_le w ?_ hx
  rw [map_mul]
  calc w x * w (y - 1) ≤ 1 * c := mul_le_mul' hx1 hy
    _ = c := one_mul c

theorem val_inv_sub_one {L : Type*} [Field L] (w : Valuation L (WithZero (Multiplicative ℤ))) {c : WithZero (Multiplicative ℤ)} (hc : c < 1)
    {x : L} (hx : w (x - 1) ≤ c) : w (x⁻¹ - 1) ≤ c := by
  have hx1 : w x = 1 := by
    have : w x = w ((x - 1) + 1) := by rw [sub_add_cancel]
    rw [this, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hx.trans_lt hc), map_one]
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have e : -(x - 1) * x⁻¹ = x⁻¹ - 1 := by
    rw [neg_mul, sub_mul, mul_inv_cancel₀ hx0, one_mul, neg_sub]
  rw [← e, map_mul, Valuation.map_neg, Valuation.map_inv, hx1, inv_one, mul_one]
  exact hx

theorem bound_lt_one (χ : FiniteOrderHeckeCharacter K) :
    WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) < 1 := by
  have hn : 0 < Ideal.absNorm χ.modulus :=
    Nat.pos_of_ne_zero (fun h => χ.modulus_ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  have : (0 : ℤ) < (Ideal.absNorm χ.modulus : ℤ) := by exact_mod_cast hn
  linarith

theorem rayCond_one (χ : FiniteOrderHeckeCharacter K) : RayCond χ 1 := by
  refine ⟨fun v _ => ?_, fun w _ => ?_⟩
  · rw [fc_one, sub_self, map_zero]; exact zero_le'
  · rw [rc_one]; exact one_pos

theorem rayCond_mul (χ : FiniteOrderHeckeCharacter K) (a b : IdelesU K) :
    RayCond χ a → RayCond χ b → RayCond χ (a * b) := by
  rintro ⟨ha, ha'⟩ ⟨hb, hb'⟩
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · rw [fc_mul]; exact val_mul_sub_one Valued.v (bound_lt_one χ).le (ha v hv) (hb v hv)
  · rw [rc_mul]; exact mul_pos (ha' w hw) (hb' w hw)

theorem rayCond_inv (χ : FiniteOrderHeckeCharacter K) (a : IdelesU K) :
    RayCond χ a → RayCond χ a⁻¹ := by
  rintro ⟨ha, ha'⟩
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · rw [fc_inv]; exact val_inv_sub_one Valued.v (bound_lt_one χ) (ha v hv)
  · rw [rc_inv]; exact inv_pos.2 (ha' w hw)

/-- The ray subgroup at the bad primes and `χ`'s real places. -/
def rayS (χ : FiniteOrderHeckeCharacter K) : Subgroup (IdelesU K) where
  carrier := {a | RayCond χ a}
  one_mem' := rayCond_one χ
  mul_mem' := fun ha hb => rayCond_mul χ _ _ ha hb
  inv_mem' := fun ha => rayCond_inv χ _ ha

/-- Idèles that are units at every good prime. -/
def goodUnits (χ : FiniteOrderHeckeCharacter K) : Subgroup (IdelesU K) :=
  Subgroup.comap (ideleDiv K)
    { carrier := {n | ∀ v, Good χ v → Multiplicative.toAdd n v = 0}
      one_mem' := fun v _ => rfl
      mul_mem' := fun {m n} hm hn v hv => by
        change (Multiplicative.toAdd m + Multiplicative.toAdd n) v = 0
        rw [Finsupp.add_apply, hm v hv, hn v hv, add_zero]
      inv_mem' := fun {n} hn v hv => by
        change (-(Multiplicative.toAdd n)) v = 0
        rw [Finsupp.neg_apply, hn v hv, neg_zero] }

/-- The open subgroup `U_𝔪`. -/
def rayU (χ : FiniteOrderHeckeCharacter K) : Subgroup (IdelesU K) := rayS χ ⊓ goodUnits χ

theorem isOpen_val_le_one (v : FPrime K) :
    IsOpen {x : v.adicCompletion K | Valued.v x ≤ 1} :=
  Valued.isOpen_valuationSubring (v.adicCompletion K)

theorem isOpen_val_sub_one_le (v : FPrime K) (n : ℕ) :
    IsOpen {x : v.adicCompletion K | Valued.v (x - 1) ≤ WithZero.exp (-(n : ℤ))} := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  set ϖ : v.adicCompletion K := (π : v.adicCompletion K) ^ n
  have hϖ : Valued.v ϖ = WithZero.exp (-(n : ℤ)) := by
    rw [map_pow, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ, ← WithZero.exp_nsmul]
    congr 1; simp
  have hc : (0 : WithZero (Multiplicative ℤ)) < Valued.v ϖ := by
    rw [hϖ]; exact lt_of_le_of_ne zero_le' (Ne.symm WithZero.exp_ne_zero)
  have e : {x : v.adicCompletion K | Valued.v (x - 1) ≤ WithZero.exp (-(n : ℤ))} =
      (fun x => (x - 1) * ϖ⁻¹) ⁻¹' {x : v.adicCompletion K | Valued.v x ≤ 1} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    rw [map_mul, Valuation.map_inv, mul_inv_le_iff₀ hc, one_mul, hϖ]
  rw [e]
  exact (isOpen_val_le_one v).preimage ((continuous_id.sub continuous_const).mul continuous_const)

/-- The explicit open neighbourhood of `1` inside `U_𝔪`, in the adèle ring. -/
def nbhdSet (χ : FiniteOrderHeckeCharacter K) : Set (AdeleRing (𝓞 K) K) :=
  {x | (∀ v, Good χ v → Valued.v (x.2 v) ≤ 1) ∧
    (∀ v ∈ badS χ,
      Valued.v (x.2 v - 1) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ))) ∧
    ∀ w ∈ χ.realPlaces, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (x.1 w.1)}

def nbhdSet' (χ : FiniteOrderHeckeCharacter K) : Set (AdeleRing (𝓞 K) K) :=
  {x | ∀ v, Good χ v → Valued.v (x.2 v) ≤ 1}

theorem isOpen_fin_good (χ : FiniteOrderHeckeCharacter K) :
    IsOpen {f : FiniteAdeleRing (𝓞 K) K | ∀ v, Good χ v → f v ∈ v.adicCompletionIntegers K} :=
  RestrictedProduct.isOpen_forall_imp_mem (fun v => isOpen_val_le_one v)

theorem isOpen_nbhdSet' (χ : FiniteOrderHeckeCharacter K) : IsOpen (nbhdSet' χ) :=
  (isOpen_fin_good χ).preimage continuous_snd

theorem continuous_fin_eval (v : FPrime K) :
    Continuous (fun f : FiniteAdeleRing (𝓞 K) K => f v) :=
  RestrictedProduct.continuous_eval (R := fun v : FPrime K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (𝓕 := Filter.cofinite) v

theorem isOpen_nbhdSet (χ : FiniteOrderHeckeCharacter K) : IsOpen (nbhdSet χ) := by
  have hA : IsOpen (⋂ v ∈ (badS χ : Set (FPrime K)),
      {x : AdeleRing (𝓞 K) K |
        Valued.v (x.2 v - 1) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ))}) :=
    (badS χ).finite_toSet.isOpen_biInter fun v _ =>
      (isOpen_val_sub_one_le v _).preimage ((continuous_fin_eval v).comp continuous_snd)
  have hB : IsOpen (⋂ w ∈ χ.realPlaces, {x : AdeleRing (𝓞 K) K |
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (x.1 w.1)}) :=
    (Set.toFinite χ.realPlaces).isOpen_biInter fun w _ =>
      isOpen_lt continuous_const
        ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).continuous.comp
          ((continuous_apply w.1).comp continuous_fst))
  have e : nbhdSet χ = nbhdSet' χ ∩ ((⋂ v ∈ (badS χ : Set (FPrime K)),
      {x : AdeleRing (𝓞 K) K |
        Valued.v (x.2 v - 1) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ))}) ∩
      (⋂ w ∈ χ.realPlaces, {x : AdeleRing (𝓞 K) K |
        0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (x.1 w.1)})) := by
    ext x
    simp only [nbhdSet, nbhdSet', Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
      Finset.mem_coe]
  rw [e]
  exact (isOpen_nbhdSet' χ).inter (hA.inter hB)

theorem subset_rayU (χ : FiniteOrderHeckeCharacter K) :
    {a : IdelesU K | (a : AdeleRing (𝓞 K) K) ∈ nbhdSet χ ∧
      ((a⁻¹ : IdelesU K) : AdeleRing (𝓞 K) K) ∈ nbhdSet' χ} ⊆ (rayU χ : Set (IdelesU K)) := by
  rintro a ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨⟨fun v hv => h2 v ((mem_badS χ v).2 hv), fun w hw => h3 w hw⟩, ?_⟩
  intro v hv
  apply ideleDiv_eq
  rw [neg_zero, WithZero.exp_zero]
  have ha : Valued.v (fc a v) ≤ 1 := h1 v hv
  have hb : Valued.v (fc a⁻¹ v) ≤ 1 := h4 v hv
  rw [fc_inv, Valuation.map_inv,
    inv_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm (val_fc_ne_zero a v)))] at hb
  exact le_antisymm ha hb

/-- `U_𝔪` is open in the idèles. -/
theorem rayU_open (χ : FiniteOrderHeckeCharacter K) : IsOpen (rayU χ : Set (IdelesU K)) := by
  have hO : IsOpen {a : IdelesU K | (a : AdeleRing (𝓞 K) K) ∈ nbhdSet χ ∧
      ((a⁻¹ : IdelesU K) : AdeleRing (𝓞 K) K) ∈ nbhdSet' χ} :=
    ((isOpen_nbhdSet χ).preimage Units.continuous_val).inter
      ((isOpen_nbhdSet' χ).preimage Units.continuous_coe_inv)
  have h1 : (1 : IdelesU K) ∈ {a : IdelesU K | (a : AdeleRing (𝓞 K) K) ∈ nbhdSet χ ∧
      ((a⁻¹ : IdelesU K) : AdeleRing (𝓞 K) K) ∈ nbhdSet' χ} := by
    refine ⟨⟨fun v _ => ?_, fun v _ => ?_, fun w _ => ?_⟩, fun v _ => ?_⟩
    · show Valued.v (fc 1 v) ≤ 1
      rw [fc_one, map_one]
    · show Valued.v (fc 1 v - 1) ≤ _
      rw [fc_one, sub_self, map_zero]; exact zero_le'
    · show 0 < rc 1 w
      rw [rc_one]; exact one_pos
    · show Valued.v (fc 1⁻¹ v) ≤ 1
      rw [inv_one, fc_one, map_one]
  exact Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (hO.mem_nhds h1) (subset_rayU χ))

/-! ## Steps 2 and 3 -/

/-! ### Step 2a: `χ̃` of the divisor of an integral ideal coprime to `𝔪` is `χ` of it -/

/-- The divisor of an ideal (multiplicities of its prime factors; `0` for `⊥`). -/
def idealDiv (I : Ideal (𝓞 K)) : FPrime K →₀ ℤ :=
  if hI : I = ⊥ then 0 else
  Finsupp.ofSupportFinite
    (fun v : FPrime K => ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ))
    ((Ideal.finite_factors hI).subset fun v hv => by
      simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero] at hv
      exact (Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hv)

theorem idealDiv_apply (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (v : FPrime K) :
    idealDiv I v = ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ) := by
  rw [idealDiv, dif_neg hI, Finsupp.ofSupportFinite_coe]

theorem idealDiv_mul (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealDiv (I * J) = idealDiv I + idealDiv J := by
  ext v
  rw [Finsupp.add_apply, idealDiv_apply _ (mul_ne_zero hI hJ), idealDiv_apply _ hI,
    idealDiv_apply _ hJ, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.2 hI) (Associates.mk_ne_zero.2 hJ)
      v.associates_irreducible]
  push_cast; rfl

theorem idealDiv_top : idealDiv (⊤ : Ideal (𝓞 K)) = 0 := by
  ext v
  rw [idealDiv_apply _ top_ne_bot, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_eq_zero]
  by_contra h
  have := (Associates.count_ne_zero_iff_dvd top_ne_bot v.irreducible).1 h
  exact v.isPrime.ne_top (eq_top_iff.2 (Ideal.dvd_iff_le.1 this))

theorem idealDiv_prime (w : FPrime K) : idealDiv w.asIdeal = Finsupp.single w 1 := by
  ext v
  rw [idealDiv_apply _ w.ne_bot, Finsupp.single_apply]
  by_cases h : w = v
  · subst h; rw [if_pos rfl, Associates.count_self w.associates_irreducible]; rfl
  · rw [if_neg h, Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible]
    · rfl
    · intro e
      apply h
      have := associated_iff_eq.1 (Associates.mk_eq_mk_iff_associated.1 e)
      exact (HeightOneSpectrum.ext this).symm

theorem chiTilde_idealDiv (χ : FiniteOrderHeckeCharacter K) (I : Ideal (𝓞 K)) :
    I ≠ ⊥ → I ⊔ χ.modulus = ⊤ → (chiTilde χ (idealDiv I) : ℂ) = χ.toFun I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd Ideal.zero_eq_bot h
  | h₂ x hx =>
    intro _ _
    rw [Ideal.isUnit_iff.1 hx, idealDiv_top, chiTilde_zero, Units.val_one, χ.map_top]
  | h₃ a p ha hp ih =>
    intro _ hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    let w : FPrime K := ⟨p, Ideal.isPrime_of_prime hp, hp0⟩
    have hpc : p ⊔ χ.modulus = ⊤ := eq_top_iff.2 (hcop ▸ sup_le_sup_right Ideal.mul_le_left _)
    have hac : a ⊔ χ.modulus = ⊤ := eq_top_iff.2 (hcop ▸ sup_le_sup_right Ideal.mul_le_right _)
    have hw : Good χ w := hpc
    rw [idealDiv_mul p a hp0 ha, chiTilde_add, Units.val_mul, ih ha hac, χ.map_mul p a hp0 ha]
    have : idealDiv p = Finsupp.single w 1 := idealDiv_prime w
    rw [this, chiTilde_single, zpow_one, chiU_good χ w hw]

/-- The finite components of a principal idèle. -/
theorem fc_princ (γ : Kˣ) (v : FPrime K) :
    fc (princ γ) v = ((γ : K) : v.adicCompletion K) := rfl

theorem ideleDiv_princ_int (α : 𝓞 K) (hα : α ≠ 0) :
    Multiplicative.toAdd (ideleDiv K (princ (Units.mk0 (α : K)
      (by exact_mod_cast hα)))) = idealDiv (Ideal.span {α}) := by
  have hs : Ideal.span {α} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  ext v
  apply ideleDiv_eq
  rw [fc_princ, Units.val_mk0, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    idealDiv_apply _ hs]
  rw [show (α : K) = algebraMap (𝓞 K) K α from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ hα]

theorem chiTilde_princ_int (χ : FiniteOrderHeckeCharacter K) (α : 𝓞 K) (hα : α ≠ 0)
    (hc : Ideal.span {α} ⊔ χ.modulus = ⊤) :
    (chiTilde χ (Multiplicative.toAdd (ideleDiv K (princ (Units.mk0 (α : K)
      (by exact_mod_cast hα))))) : ℂ) = χ.toFun (Ideal.span {α}) := by
  rw [ideleDiv_princ_int α hα]
  exact chiTilde_idealDiv χ _ (by rwa [ne_eq, Ideal.span_singleton_eq_bot]) hc

/-! ### Step 2b: writing a ray element as a quotient of integral ray elements (CRT) -/

theorem coe_sub_one (v : FPrime K) (x : K) :
    ((x - 1 : K) : v.adicCompletion K) = (x : v.adicCompletion K) - 1 := by
  rw [eq_sub_iff_add_eq, ← HeightOneSpectrum.adicCompletion.coe_one,
    ← HeightOneSpectrum.adicCompletion.coe_add, sub_add_cancel]

theorem rc_princ (γ : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    rc (princ γ) w = InfinitePlace.embedding_of_isReal w.2 (γ : K) :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2 _

/-- Step 2b(i) as a hypothesis (proved below as `exists_denominator`). -/
def DenominatorHyp (χ : FiniteOrderHeckeCharacter K) : Prop :=
  ∀ γ : K, (∀ v : FPrime K, ¬ Good χ v → v.valuation K γ ≤ 1) →
    ∃ b₀ a₀ : 𝓞 K, b₀ ≠ 0 ∧ b₀ - 1 ∈ χ.modulus ∧ (a₀ : K) = γ * b₀

theorem count_le_absNorm (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) :
    ((Associates.mk v.asIdeal).count (Associates.mk χ.modulus).factors : ℤ) ≤
      (Ideal.absNorm χ.modulus : ℤ) := by
  set c := (Associates.mk v.asIdeal).count (Associates.mk χ.modulus).factors
  have h1 : (Associates.mk v.asIdeal) ^ c ≤ Associates.mk χ.modulus :=
    (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 χ.modulus_ne_bot)
      v.associates_irreducible).2 le_rfl
  rw [← Associates.mk_pow, Associates.mk_le_mk_iff_dvd] at h1
  have h2 : Ideal.absNorm (v.asIdeal ^ c) ∣ Ideal.absNorm χ.modulus := map_dvd Ideal.absNorm h1
  rw [map_pow] at h2
  have hN : 0 < Ideal.absNorm χ.modulus :=
    Nat.pos_of_ne_zero (fun h => χ.modulus_ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have h3 : Ideal.absNorm v.asIdeal ^ c ≤ Ideal.absNorm χ.modulus := Nat.le_of_dvd hN h2
  have h4 : 2 ≤ Ideal.absNorm v.asIdeal := by
    have a1 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have a2 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
    omega
  have h5 : c < 2 ^ c := c.lt_two_pow_self
  have h6 : 2 ^ c ≤ Ideal.absNorm v.asIdeal ^ c := Nat.pow_le_pow_left h4 c
  exact_mod_cast (h5.trans_le (h6.trans h3)).le

/-- Step 2b(ii): an integer with valuation `≤ exp (-N𝔪)` at every prime dividing `𝔪` lies in
`𝔪` (as `N𝔪 ≥ ord_v 𝔪`). -/
theorem mem_modulus_of_val (χ : FiniteOrderHeckeCharacter K) (x : 𝓞 K)
    (hx : ∀ v : FPrime K, ¬ Good χ v →
      v.valuation K (x : K) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ))) :
    x ∈ χ.modulus := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact χ.modulus.zero_mem
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors χ.modulus_ne_bot hs,
    Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors χ.modulus
  · have hpp : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hp0 : p ≠ ⊥ := hpp.ne_zero
    have hpI : p.IsPrime := Ideal.isPrime_of_prime hpp
    let v : FPrime K := ⟨p, hpI, hp0⟩
    have hbad : ¬ Good χ v := by
      intro h
      have hdvd : p ∣ χ.modulus := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
      apply v.isPrime.ne_top
      rw [← h]
      exact (sup_eq_left.2 (Ideal.le_of_dvd hdvd)).symm
    rw [← Ideal.count_associates_factors_eq χ.modulus_ne_bot hpI hp0,
      ← Ideal.count_associates_factors_eq hs hpI hp0]
    have hval := hx v hbad
    rw [show (x : K) = algebraMap (𝓞 K) K x from rfl, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg _ hx0, WithZero.exp_le_exp, neg_le_neg_iff] at hval
    have := count_le_absNorm χ v
    exact_mod_cast this.trans hval
  · rw [Multiset.count_eq_zero_of_notMem hp]; exact Nat.zero_le _

theorem mem_of_count_le (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (x : 𝓞 K) (hx0 : x ≠ 0)
    (h : ∀ v : FPrime K, (Associates.mk v.asIdeal).count (Associates.mk I).factors ≤
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors) : x ∈ I := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hs,
    Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hpp : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hp0 : p ≠ ⊥ := hpp.ne_zero
    have hpI : p.IsPrime := Ideal.isPrime_of_prime hpp
    rw [← Ideal.count_associates_factors_eq hI hpI hp0,
      ← Ideal.count_associates_factors_eq hs hpI hp0]
    exact h ⟨p, hpI, hp0⟩
  · rw [Multiset.count_eq_zero_of_notMem hp]; exact Nat.zero_le _

theorem val_eq_count (v : FPrime K) (x : 𝓞 K) (hx : x ≠ 0) :
    v.valuation K (x : K) = WithZero.exp
      (-((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors : ℤ)) := by
  rw [show (x : K) = algebraMap (𝓞 K) K x from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ hx]

/-- Step 2b(i), CRT on the denominator ideal: an element of `K` integral at the bad primes has a
denominator `b₀ ∈ 𝓞 K` with `b₀ ≡ 1 mod 𝔪`. -/
theorem exists_denominator (χ : FiniteOrderHeckeCharacter K) (γ : K)
    (hγ : ∀ v : FPrime K, ¬ Good χ v → v.valuation K γ ≤ 1) :
    ∃ b₀ a₀ : 𝓞 K, b₀ ≠ 0 ∧ b₀ - 1 ∈ χ.modulus ∧ (a₀ : K) = γ * b₀ := by
  obtain ⟨n, d, hd, hγ'⟩ := IsFractionRing.div_surjective (A := 𝓞 K) γ
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hγnd : γ = (n : K) / (d : K) := hγ'.symm
  by_cases htop : χ.modulus = ⊤
  · refine ⟨d, n, hd0, by rw [htop]; trivial, ?_⟩
    rw [hγnd, div_mul_cancel₀ _ hdK]
  have hds : Ideal.span {d} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hS : χ.modulus * Ideal.span {d} ≠ ⊥ := mul_ne_zero χ.modulus_ne_bot hds
  let s : Finset (FPrime K) := (Ideal.finite_factors hS).toFinset
  have hmem : ∀ v : FPrime K, v ∈ s ↔ v.asIdeal ∣ χ.modulus * Ideal.span {d} := fun v => by
    simp [s]
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s)
    (fun v : FPrime K => v.asIdeal)
    (fun v => if Good χ v then (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {d})).factors
      else Ideal.absNorm χ.modulus)
    (fun v _ => v.prime) (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h))
    (fun v => if Good χ v.1 then 0 else 1)
  have hbad_mem : ∀ v : FPrime K, ¬ Good χ v → v ∈ s := by
    intro v hv
    rw [hmem]
    have h1 : v.asIdeal ⊔ χ.modulus = v.asIdeal := (v.isMaximal.eq_of_le hv le_sup_left).symm
    exact dvd_mul_of_dvd_left (Ideal.dvd_iff_le.2 (h1 ▸ le_sup_right)) _
  have hy1 : y - 1 ∈ χ.modulus := by
    apply mem_modulus_of_val
    intro v hv
    have := hy v (hbad_mem v hv)
    simp only [if_neg hv] at this
    rw [show ((y - 1 : 𝓞 K) : K) = algebraMap (𝓞 K) K (y - 1) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v _ _).2 this
  have hy0 : y ≠ 0 := by
    intro h
    apply htop
    rw [Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = -(y - 1) := by rw [h]; ring
    rw [this]; exact χ.modulus.neg_mem hy1
  have hyn : y * n ∈ Ideal.span {d} := by
    by_cases hn : n = 0
    · rw [hn, mul_zero]; exact Ideal.zero_mem _
    apply mem_of_count_le _ hds _ (mul_ne_zero hy0 hn)
    intro v
    rw [← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
      Associates.count_mul (Associates.mk_ne_zero.2
          (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hy0))
        (Associates.mk_ne_zero.2
          (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hn))
        v.associates_irreducible]
    by_cases hv : Good χ v
    · by_cases hvs : v ∈ s
      · have := hy v hvs
        simp only [if_pos hv, sub_zero] at this
        have h2 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v _ _).2 this
        rw [HeightOneSpectrum.intValuation_if_neg _ hy0, WithZero.exp_le_exp, neg_le_neg_iff,
          Nat.cast_le] at h2
        omega
      · have : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {d})).factors = 0 := by
          by_contra hc
          apply hvs
          rw [hmem]
          exact dvd_mul_of_dvd_right
            ((Associates.count_ne_zero_iff_dvd hds v.irreducible).1 hc) _
        omega
    · have h3 := hγ v hv
      rw [hγnd, map_div₀, val_eq_count v n hn, val_eq_count v d hd0,
        div_le_one₀ (by exact lt_of_le_of_ne zero_le' (Ne.symm WithZero.exp_ne_zero)),
        WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at h3
      omega
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hyn
  refine ⟨y, c, hy0, hy1, ?_⟩
  have hcK : (c : K) * (d : K) = (y : K) * (n : K) := by exact_mod_cast hc
  rw [hγnd]
  field_simp
  linear_combination hcK

/-- Step 2b: an element of `Kˣ` congruent to `1` at the bad primes and positive at `χ`'s real
places is `a / b` with `a, b ∈ 𝓞 K`, `a ≡ b ≡ 1 mod 𝔪`, both positive at `χ`'s real places. -/
theorem ray_quotient (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (γ : Kˣ) (hγ : princ γ ∈ rayS χ) :
    ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ (a : K) = (γ : K) * b ∧ a - 1 ∈ χ.modulus ∧
      b - 1 ∈ χ.modulus ∧
      (∀ v ∈ χ.realPlaces, 0 < InfinitePlace.embedding_of_isReal v.2 (a : K)) ∧
      (∀ v ∈ χ.realPlaces, 0 < InfinitePlace.embedding_of_isReal v.2 (b : K)) := by
  have hγ' : RayCond χ (princ γ) := hγ
  obtain ⟨hfin, hreal⟩ := hγ'
  have hv1 : ∀ v : FPrime K, ¬ Good χ v →
      v.valuation K ((γ : K) - 1) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) := by
    intro v hv
    have := hfin v hv
    rwa [fc_princ, ← coe_sub_one, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
  have hvγ : ∀ v : FPrime K, ¬ Good χ v → v.valuation K (γ : K) ≤ 1 := by
    intro v hv
    have : (γ : K) = ((γ : K) - 1) + 1 := by ring
    rw [this]
    exact Valuation.map_add_le _ ((hv1 v hv).trans (bound_lt_one χ).le) (by rw [map_one])
  obtain ⟨b₀, a₀, hb0, hb1, hab⟩ := hD (γ : K) hvγ
  have hγ0 : (γ : K) ≠ 0 := γ.ne_zero
  have hb0K : (b₀ : K) ≠ 0 := by exact_mod_cast hb0
  have ha0 : a₀ ≠ 0 := by
    intro h
    have : (γ : K) * b₀ ≠ 0 := mul_ne_zero hγ0 hb0K
    rw [← hab, h] at this
    exact this (by simp)
  refine ⟨b₀ * a₀, b₀ * b₀, mul_ne_zero hb0 ha0, mul_ne_zero hb0 hb0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((b₀ * a₀ : 𝓞 K) : K) = (b₀ : K) * (a₀ : K) from rfl,
      show ((b₀ * b₀ : 𝓞 K) : K) = (b₀ : K) * (b₀ : K) from rfl, hab]; ring
  · have e : b₀ * a₀ - 1 = b₀ * (a₀ - b₀) + (b₀ - 1) * (b₀ + 1) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ hb1)
    apply mem_modulus_of_val
    intro v hv
    have e2 : ((a₀ - b₀ : 𝓞 K) : K) = (b₀ : K) * ((γ : K) - 1) := by
      rw [show ((a₀ - b₀ : 𝓞 K) : K) = (a₀ : K) - (b₀ : K) from rfl, hab]; ring
    rw [e2, map_mul]
    calc v.valuation K (b₀ : K) * v.valuation K ((γ : K) - 1)
        ≤ 1 * WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) :=
          mul_le_mul' (v.valuation_le_one b₀) (hv1 v hv)
      _ = _ := one_mul _
  · have e : b₀ * b₀ - 1 = (b₀ - 1) * (b₀ + 1) := by ring
    rw [e]; exact Ideal.mul_mem_right _ _ hb1
  · intro w hw
    have hγpos : 0 < InfinitePlace.embedding_of_isReal w.2 (γ : K) := by
      rw [← rc_princ]; exact hreal w hw
    have hbne : InfinitePlace.embedding_of_isReal w.2 (b₀ : K) ≠ 0 := (map_ne_zero _).2 hb0K
    have key : InfinitePlace.embedding_of_isReal w.2 ((b₀ * a₀ : 𝓞 K) : K) =
        InfinitePlace.embedding_of_isReal w.2 (γ : K) *
          (InfinitePlace.embedding_of_isReal w.2 (b₀ : K) *
            InfinitePlace.embedding_of_isReal w.2 (b₀ : K)) := by
      rw [show ((b₀ * a₀ : 𝓞 K) : K) = (b₀ : K) * (a₀ : K) from rfl, hab]
      simp only [map_mul]; ring
    rw [key]; exact mul_pos hγpos (mul_self_pos.2 hbne)
  · intro w _
    have hbne : InfinitePlace.embedding_of_isReal w.2 (b₀ : K) ≠ 0 := (map_ne_zero _).2 hb0K
    push_cast; rw [map_mul]; exact mul_self_pos.2 hbne

theorem sup_eq_top_of_sub_one_mem (χ : FiniteOrderHeckeCharacter K) (a : 𝓞 K)
    (h : a - 1 ∈ χ.modulus) : Ideal.span {a} ⊔ χ.modulus = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have : (1 : 𝓞 K) = a - (a - 1) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    (Ideal.mem_sup_right h)

/-- Step 2: `χ̃` is trivial on the divisors of the principal idèles in the ray. -/
theorem chiTilde_ray (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (γ : Kˣ) (hγ : princ γ ∈ rayS χ) :
    chiTilde χ (Multiplicative.toAdd (ideleDiv K (princ γ))) = 1 := by
  obtain ⟨a, b, ha, hb, hab, ha1, hb1, hapos, hbpos⟩ := ray_quotient χ hD γ hγ
  have hA := chiTilde_princ_int χ a ha (sup_eq_top_of_sub_one_mem χ a ha1)
  have hB := chiTilde_princ_int χ b hb (sup_eq_top_of_sub_one_mem χ b hb1)
  rw [χ.trivial_on_ray a ha ha1 hapos] at hA
  rw [χ.trivial_on_ray b hb hb1 hbpos] at hB
  have e : Units.mk0 (a : K) (by exact_mod_cast ha) = γ * Units.mk0 (b : K) (by exact_mod_cast hb) :=
    Units.ext (by rw [Units.val_mk0, Units.val_mul, Units.val_mk0, hab])
  rw [e, map_mul, map_mul, toAdd_mul, chiTilde_add] at hA
  have hB' : chiTilde χ (Multiplicative.toAdd (ideleDiv K
      (princ (Units.mk0 (b : K) (by exact_mod_cast hb))))) = 1 := Units.ext hB
  rw [hB', mul_one] at hA
  exact Units.ext hA

/-- Step 3 as a hypothesis (proved below as `ray_approx`). -/
def ApproxHyp (χ : FiniteOrderHeckeCharacter K) : Prop :=
  ∀ a : IdelesU K, ∃ γ : Kˣ, princ γ * a ∈ rayS χ

/-- Approximation theorem for finitely many finite places of `K` (CRT after clearing
denominators): `K` is dense in `∏_{v ∈ S} K_v`, stated with the global valuations. -/
theorem exists_simul_approx (S : Finset (FPrime K)) (y : FPrime K → K) (n : FPrime K → ℤ) :
    ∃ β : K, ∀ v ∈ S, v.valuation K (β - y v) ≤ WithZero.exp (n v) := by
  choose p q hq hpq using fun v => IsFractionRing.div_surjective (A := 𝓞 K) (y v)
  have hq0 : ∀ v, q v ≠ 0 := fun v => nonZeroDivisors.ne_zero (hq v)
  have hqK : ∀ v, algebraMap (𝓞 K) K (q v) ≠ 0 := fun v =>
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hq0 v)
  let D : 𝓞 K := ∏ w ∈ S, q w
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hq0 w
  have hDK : algebraMap (𝓞 K) K D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hD0
  let r : FPrime K → 𝓞 K := fun v => p v * ∏ w ∈ S.erase v, q w
  have hr : ∀ v ∈ S, algebraMap (𝓞 K) K (r v) = algebraMap (𝓞 K) K D * y v := by
    intro v hv
    rw [← hpq v, show D = q v * ∏ w ∈ S.erase v, q w from (Finset.mul_prod_erase S q hv).symm]
    simp only [r, map_mul]
    field_simp [hqK v]
    try ring
  let cnt : FPrime K → ℤ := fun v =>
    ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {D})).factors : ℤ)
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun v : FPrime K => v.asIdeal) (fun v => (cnt v - n v).toNat) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => r v.1)
  refine ⟨algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K D, fun v hv => ?_⟩
  have hz' : z - r v ∈ v.asIdeal ^ (cnt v - n v).toNat := hz v hv
  have h1 : v.valuation K (algebraMap (𝓞 K) K (z - r v)) ≤
      WithZero.exp (-(((cnt v - n v).toNat : ℕ) : ℤ)) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v _ _).2 hz'
  have e : algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K D - y v =
      algebraMap (𝓞 K) K (z - r v) / algebraMap (𝓞 K) K D := by
    rw [map_sub, hr v hv, sub_div, mul_div_cancel_left₀ _ hDK]
  have hvD : v.valuation K (algebraMap (𝓞 K) K D) = WithZero.exp (-cnt v) := val_eq_count v D hD0
  rw [e, map_div₀, hvD, div_eq_mul_inv, ← WithZero.exp_neg, neg_neg]
  calc v.valuation K (algebraMap (𝓞 K) K (z - r v)) * WithZero.exp (cnt v)
      ≤ WithZero.exp (-(((cnt v - n v).toNat : ℕ) : ℤ)) * WithZero.exp (cnt v) :=
        mul_le_mul_of_nonneg_right h1 zero_le'
    _ = WithZero.exp (-(((cnt v - n v).toNat : ℕ) : ℤ) + cnt v) := (WithZero.exp_add _ _).symm
    _ ≤ WithZero.exp (n v) := by
        rw [WithZero.exp_le_exp]
        have := Int.self_le_toNat (cnt v - n v)
        omega

theorem coe_sub' (v : FPrime K) (x y : K) :
    ((x - y : K) : v.adicCompletion K) = (x : v.adicCompletion K) - (y : v.adicCompletion K) := by
  rw [eq_sub_iff_add_eq, ← HeightOneSpectrum.adicCompletion.coe_add, sub_add_cancel]

/-- `K` is dense in each `K_v`. -/
theorem exists_local_approx (v : FPrime K) (x : v.adicCompletion K) (hx : x ≠ 0) (n : ℕ) :
    ∃ y : K, Valued.v ((y : v.adicCompletion K) * x - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  have hO : IsOpen {z : v.adicCompletion K | Valued.v (z * x - 1) ≤ WithZero.exp (-(n : ℤ))} :=
    (isOpen_val_sub_one_le v n).preimage (continuous_id.mul continuous_const)
  have hne : ({z : v.adicCompletion K |
      Valued.v (z * x - 1) ≤ WithZero.exp (-(n : ℤ))}).Nonempty := by
    refine ⟨x⁻¹, ?_⟩
    show Valued.v (x⁻¹ * x - 1) ≤ _
    rw [inv_mul_cancel₀ hx, sub_self, map_zero]; exact zero_le'
  obtain ⟨y, hy⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) (v := v)).exists_mem_open
    hO hne
  exact ⟨y, hy⟩

/-- Step 3(i), finite places: some `β ∈ Kˣ` makes `β a` congruent to `1` at the bad primes. -/
theorem exists_finite_approx (χ : FiniteOrderHeckeCharacter K) (a : IdelesU K) :
    ∃ β : Kˣ, ∀ v : FPrime K, ¬ Good χ v →
      Valued.v (fc (princ β * a) v - 1) ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) := by
  have hloc : ∀ v : FPrime K, ∃ y : K, Valued.v ((y : v.adicCompletion K) * fc a v - 1) ≤
      WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) :=
    fun v => exists_local_approx v (fc a v) (fc_ne_zero a v) _
  choose y hy using hloc
  obtain ⟨β, hβ⟩ := exists_simul_approx (badS χ) y
    (fun v => -(Ideal.absNorm χ.modulus : ℤ) - WithZero.log (Valued.v (fc a v)))
  have key : ∀ v : FPrime K, ¬ Good χ v → Valued.v ((β : v.adicCompletion K) * fc a v - 1) ≤
      WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) := by
    intro v hv
    have h1 := hβ v ((mem_badS χ v).2 hv)
    obtain ⟨L, hL⟩ : ∃ L : ℤ, Valued.v (fc a v) = WithZero.exp L :=
      ⟨_, (WithZero.exp_log (val_fc_ne_zero a v)).symm⟩
    simp only [hL, WithZero.log_exp] at h1
    have e : (β : v.adicCompletion K) * fc a v - 1 =
        ((β - y v : K) : v.adicCompletion K) * fc a v + ((y v : v.adicCompletion K) * fc a v - 1) := by
      rw [coe_sub']; ring
    rw [e]
    refine Valuation.map_add_le _ ?_ (hy v)
    rw [map_mul, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hL]
    calc v.valuation K (β - y v) * WithZero.exp L
        ≤ WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ) - L) * WithZero.exp L :=
          mul_le_mul_of_nonneg_right h1 zero_le'
      _ = WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) := by
          rw [← WithZero.exp_add]; congr 1; ring
  by_cases hβ0 : β = 0
  · by_cases hS : ∃ v : FPrime K, ¬ Good χ v
    · obtain ⟨v, hv⟩ := hS
      exfalso
      have := key v hv
      rw [hβ0, HeightOneSpectrum.adicCompletion.coe_zero, zero_mul, zero_sub, Valuation.map_neg,
        map_one] at this
      exact not_le.2 (bound_lt_one χ) this
    · simp only [not_exists, not_not] at hS
      exact ⟨1, fun v hv => absurd (hS v) hv⟩
  · refine ⟨Units.mk0 β hβ0, fun v hv => ?_⟩
    rw [fc_mul, fc_princ, Units.val_mk0]
    exact key v hv

/-- Step 3(ii), real places (weak approximation): prescribed sign conditions. -/
theorem exists_sign_approx (χ : FiniteOrderHeckeCharacter K)
    (s : {w : InfinitePlace K // w.IsReal} → ℝ) :
    ∃ t : K, ∀ w ∈ χ.realPlaces, (0 < s w → 0 < InfinitePlace.embedding_of_isReal w.2 t) ∧
      (¬ 0 < s w → InfinitePlace.embedding_of_isReal w.2 t < -1) := by
  let T : {w : InfinitePlace K // w.IsReal} → Set ℝ :=
    fun w => if 0 < s w then Set.Ioi 0 else Set.Iio (-1)
  have hT : ∀ w, IsOpen (T w) := fun w => by
    dsimp only [T]; split_ifs
    · exact isOpen_Ioi
    · exact isOpen_Iio
  let r : {w : InfinitePlace K // w.IsReal} → ℝ := fun w => if 0 < s w then 1 else -2
  have hr : ∀ w, r w ∈ T w := fun w => by
    dsimp only [T, r]; split_ifs
    · exact Set.mem_Ioi.2 one_pos
    · exact Set.mem_Iio.2 (by norm_num)
  let U : Set (InfiniteAdeleRing K) := ⋂ w ∈ χ.realPlaces,
    {x | InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (x w.1) ∈ T w}
  have hU : IsOpen U := (Set.toFinite χ.realPlaces).isOpen_biInter fun w _ =>
    (hT w).preimage ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).continuous.comp
      (continuous_apply w.1))
  have hne : U.Nonempty := by
    refine ⟨fun w => if h : w.IsReal then
      (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm (r ⟨w, h⟩) else 0,
      Set.mem_iInter₂.2 fun w _ => ?_⟩
    show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (if h : w.1.IsReal then
      (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm (r ⟨w.1, h⟩) else 0) ∈ T w
    rw [dif_pos w.2, ← InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      RingEquiv.apply_symm_apply]
    exact hr w
  obtain ⟨t, ht⟩ := (NumberField.InfiniteAdeleRing.denseRange_algebraMap (K := K)).exists_mem_open
    hU hne
  refine ⟨t, fun w hw => ?_⟩
  have h1 := Set.mem_iInter₂.1 ht w hw
  have h2 : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
      ((algebraMap K (InfiniteAdeleRing K) t) w.1) = InfinitePlace.embedding_of_isReal w.2 t :=
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2 _
  simp only [Set.mem_setOf_eq, h2] at h1
  dsimp only [T] at h1
  constructor
  · intro hs; rw [if_pos hs] at h1; exact h1
  · intro hs; rw [if_neg hs] at h1; exact h1

theorem rc_ne_zero (a : IdelesU K) (w : {w : InfinitePlace K // w.IsReal}) : rc a w ≠ 0 := by
  intro h
  have := rc_mul a⁻¹ a w
  rw [inv_mul_cancel, rc_one, h, mul_zero] at this
  exact one_ne_zero this

theorem modulus_le_of_bad (χ : FiniteOrderHeckeCharacter K) (v : FPrime K)
    (hv : ¬ Good χ v) : χ.modulus ≤ v.asIdeal := by
  have h1 : v.asIdeal ⊔ χ.modulus = v.asIdeal := (v.isMaximal.eq_of_le hv le_sup_left).symm
  exact h1 ▸ le_sup_right

theorem val_m_le (χ : FiniteOrderHeckeCharacter K) (v : FPrime K) (hv : ¬ Good χ v) :
    v.valuation K (((Ideal.absNorm χ.modulus : ℕ) : 𝓞 K) : K) ≤ WithZero.exp (-1 : ℤ) := by
  have hmem : ((Ideal.absNorm χ.modulus : ℕ) : 𝓞 K) ∈ v.asIdeal ^ 1 := by
    rw [pow_one]; exact modulus_le_of_bad χ v hv (Ideal.absNorm_mem _)
  rw [show (((Ideal.absNorm χ.modulus : ℕ) : 𝓞 K) : K) =
      algebraMap (𝓞 K) K ((Ideal.absNorm χ.modulus : ℕ) : 𝓞 K) from rfl,
    HeightOneSpectrum.valuation_of_algebraMap]
  simpa using (HeightOneSpectrum.intValuation_le_pow_iff_mem v _ 1).2 hmem

/-- Step 3: approximation (weak approximation at `χ`'s real places and the bad primes). -/
theorem ray_approx (χ : FiniteOrderHeckeCharacter K) (a : IdelesU K) :
    ∃ γ : Kˣ, princ γ * a ∈ rayS χ := by
  obtain ⟨β, hβ⟩ := exists_finite_approx χ a
  obtain ⟨t, ht⟩ := exists_sign_approx χ (fun w => rc (princ β * a) w)
  let N := Ideal.absNorm χ.modulus
  let mK : K := (((N : ℕ) : 𝓞 K) : K)
  let k : ℕ := ∑ v ∈ badS χ, ((N : ℤ) + WithZero.log (v.valuation K t)).toNat
  let u : K := 1 + mK ^ k * t
  have hfin : ∀ v : FPrime K, ¬ Good χ v →
      v.valuation K (u - 1) ≤ WithZero.exp (-(N : ℤ)) := by
    intro v hv
    have hk : ((N : ℤ) + WithZero.log (v.valuation K t)).toNat ≤ k :=
      Finset.single_le_sum (f := fun v : FPrime K =>
        ((N : ℤ) + WithZero.log (v.valuation K t)).toNat) (fun _ _ => Nat.zero_le _)
        ((mem_badS χ v).2 hv)
    rw [show u - 1 = mK ^ k * t by simp only [u]; ring, map_mul, map_pow]
    by_cases ht0 : v.valuation K t = 0
    · rw [ht0, mul_zero]; exact zero_le'
    obtain ⟨L, hL⟩ : ∃ L : ℤ, v.valuation K t = WithZero.exp L :=
      ⟨_, (WithZero.exp_log ht0).symm⟩
    rw [hL, WithZero.log_exp] at hk
    rw [hL]
    calc v.valuation K mK ^ k * WithZero.exp L ≤ WithZero.exp (-1 : ℤ) ^ k * WithZero.exp L :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le' (val_m_le χ v hv) k) zero_le'
      _ = WithZero.exp (-(k : ℤ) + L) := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp
      _ ≤ WithZero.exp (-(N : ℤ)) := by
          rw [WithZero.exp_le_exp]
          have h1 := Int.self_le_toNat ((N : ℤ) + L)
          have h2 : (((N : ℤ) + L).toNat : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
          omega
  have hsign : ∀ w ∈ χ.realPlaces,
      0 < InfinitePlace.embedding_of_isReal w.2 u * rc (princ β * a) w := by
    intro w hw
    have hN : (1 : ℝ) ≤ (N : ℝ) := by
      have : 0 < N := Nat.pos_of_ne_zero (fun h => χ.modulus_ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
      exact_mod_cast this
    have hmK : InfinitePlace.embedding_of_isReal w.2 mK = (N : ℝ) := by
      have : mK = ((N : ℕ) : K) := by simp [mK]
      rw [this, map_natCast]
    have hM : (1 : ℝ) ≤ (N : ℝ) ^ k := one_le_pow₀ hN
    have hu : InfinitePlace.embedding_of_isReal w.2 u =
        1 + (N : ℝ) ^ k * InfinitePlace.embedding_of_isReal w.2 t := by
      simp only [u, map_add, map_one, map_mul, map_pow, hmK]
    rw [hu]
    by_cases hs : 0 < rc (princ β * a) w
    · have := (ht w hw).1 hs
      exact mul_pos (by nlinarith) hs
    · have := (ht w hw).2 hs
      have hs' : rc (princ β * a) w < 0 :=
        lt_of_le_of_ne (not_lt.1 hs) (rc_ne_zero _ w)
      exact mul_pos_of_neg_of_neg (by nlinarith) hs'
  by_cases hu0 : u = 0
  · refine ⟨β, show RayCond χ _ from ⟨fun v hv => hβ v hv, fun w hw => ?_⟩⟩
    exfalso
    have := hsign w hw
    rw [hu0, map_zero, zero_mul] at this
    exact lt_irrefl _ this
  · refine ⟨Units.mk0 u hu0 * β, show RayCond χ _ from ⟨fun v hv => ?_, fun w hw => ?_⟩⟩
    · rw [map_mul, mul_assoc, fc_mul, fc_princ, Units.val_mk0]
      have huv : Valued.v ((u : v.adicCompletion K) - 1) ≤
          WithZero.exp (-(Ideal.absNorm χ.modulus : ℤ)) := by
        rw [← coe_sub_one, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact hfin v hv
      exact val_mul_sub_one Valued.v (bound_lt_one χ).le huv (hβ v hv)
    · rw [map_mul, mul_assoc, rc_mul, rc_princ, Units.val_mk0]
      exact hsign w hw

/-! ## Step 4: the idèle class character -/

/-- `ψ(a) = χ̃(div(γ a))` with `γ a ∈ rayS χ`. -/
noncomputable def psiFun (χ : FiniteOrderHeckeCharacter K) (_hD : DenominatorHyp χ) (hA : ApproxHyp χ) (a : IdelesU K) : ℂˣ :=
  chiTilde χ (Multiplicative.toAdd (ideleDiv K (princ (Classical.choose (hA a)) * a)))

theorem psiFun_eq (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) (a : IdelesU K) (γ : Kˣ)
    (hγ : princ γ * a ∈ rayS χ) :
    psiFun χ hD hA a = chiTilde χ (Multiplicative.toAdd (ideleDiv K (princ γ * a))) := by
  set β := Classical.choose (hA a)
  have hβ : princ β * a ∈ rayS χ := Classical.choose_spec (hA a)
  have hq : princ (β * γ⁻¹) ∈ rayS χ := by
    have := (rayS χ).mul_mem hβ ((rayS χ).inv_mem hγ)
    have e : princ β * a * (princ γ * a)⁻¹ = princ (β * γ⁻¹) := by
      rw [map_mul, map_inv]; group
    rwa [e] at this
  have e2 : princ β * a = princ (β * γ⁻¹) * (princ γ * a) := by
    rw [map_mul, map_inv]; group
  show chiTilde χ (Multiplicative.toAdd (ideleDiv K (princ β * a))) = _
  rw [e2, map_mul, toAdd_mul, chiTilde_add, chiTilde_ray χ hD _ hq, one_mul]

theorem psiFun_mul (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) (a b : IdelesU K) :
    psiFun χ hD hA (a * b) = psiFun χ hD hA a * psiFun χ hD hA b := by
  obtain ⟨γ, hγ⟩ := hA a
  obtain ⟨δ, hδ⟩ := hA b
  have e : princ (γ * δ) * (a * b) = (princ γ * a) * (princ δ * b) := by
    rw [map_mul, mul_mul_mul_comm]
  have h := (rayS χ).mul_mem hγ hδ
  rw [← e] at h
  rw [psiFun_eq χ hD hA _ _ h, psiFun_eq χ hD hA _ _ hγ, psiFun_eq χ hD hA _ _ hδ, e, map_mul, toAdd_mul,
    chiTilde_add]

theorem psiFun_of_mem (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) (a : IdelesU K) (ha : a ∈ rayS χ) :
    psiFun χ hD hA a = chiTilde χ (Multiplicative.toAdd (ideleDiv K a)) := by
  rw [psiFun_eq χ hD hA a 1 (by rwa [map_one, one_mul]), map_one, one_mul]

theorem psiFun_one (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) : psiFun χ hD hA 1 = 1 := by
  rw [psiFun_of_mem χ hD hA 1 (rayS χ).one_mem, map_one, toAdd_one, chiTilde_zero]

/-- `ψ` as a homomorphism to `ℂˣ`. -/
noncomputable def psiHom (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) : IdelesU K →* ℂˣ where
  toFun := psiFun χ hD hA
  map_one' := psiFun_one χ hD hA
  map_mul' := psiFun_mul χ hD hA

theorem psiHom_rayU (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) (u : IdelesU K) (hu : u ∈ rayU χ) :
    psiHom χ hD hA u = 1 := by
  show psiFun χ hD hA u = 1
  rw [psiFun_of_mem χ hD hA u hu.1]
  exact chiTilde_of_bad χ _ hu.2

theorem psiHom_princ (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) (x : Kˣ) : psiHom χ hD hA (princ x) = 1 := by
  show psiFun χ hD hA (princ x) = 1
  have h : princ x⁻¹ * princ x = 1 := by rw [map_inv, inv_mul_cancel]
  rw [psiFun_eq χ hD hA _ x⁻¹ (by rw [h]; exact (rayS χ).one_mem), h, map_one, toAdd_one,
    chiTilde_zero]

/-- A homomorphism trivial on an open subgroup is continuous. -/
theorem continuous_of_trivial_on_open {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {M : Type*} [Monoid M] [TopologicalSpace M] (f : G →* M) (U : Subgroup G)
    (hU : IsOpen (U : Set G)) (hf : ∀ u ∈ U, f u = 1) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hO : IsOpen {y : G | x⁻¹ * y ∈ U} :=
    hU.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ {y : G | x⁻¹ * y ∈ U} := by
    simp only [Set.mem_setOf_eq, inv_mul_cancel]; exact U.one_mem
  refine (continuousAt_const (y := f x)).congr ?_
  filter_upwards [hO.mem_nhds hx] with y hy
  have e : f y = f x := by
    conv_lhs => rw [← mul_inv_cancel_left x y]
    rw [map_mul, hf _ hy, mul_one]
  first | exact e | exact e.symm

theorem ofAdic_mem_rayS (χ : FiniteOrderHeckeCharacter K) (v : FPrime K)
    (hv : Good χ v) (x : (v.adicCompletion K)ˣ) : IdeleGroup.ofAdicCompletion (𝓞 K) K v x ∈ rayS χ := by
  refine ⟨fun w hw => ?_, fun w _ => ?_⟩
  · have hwv : w ≠ v := fun h => hw (h ▸ hv)
    rw [fc_ofAdic, Pi.mulSingle_eq_of_ne hwv, sub_self, map_zero]; exact zero_le'
  · have : rc (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) w = 1 := by
      show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 1 = 1
      exact map_one _
    rw [this]; exact one_pos

section TypeZero

variable {K : Type} [Field K] [NumberField K]

/-- The idèle class character. -/
noncomputable def psi (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) : HeckeCharacter K where
  character :=
    { toMonoidHom := (Units.coeHom ℂ).comp (psiHom χ hD hA)
      continuous_toFun := Units.continuous_val.comp
        (continuous_of_trivial_on_open (psiHom χ hD hA) (rayU χ) (rayU_open χ) (psiHom_rayU χ hD hA)) }
  principal x := by
    show ((psiHom χ hD hA (princ x) : ℂˣ) : ℂ) = 1
    rw [psiHom_princ, Units.val_one]
  finite_order := by
    obtain ⟨N, hN, hχN⟩ := χ.finite_order
    refine ⟨N, hN, fun a => ?_⟩
    show ((psiHom χ hD hA a : ℂˣ) : ℂ) ^ N = 1
    obtain ⟨γ, hγ⟩ := hA a
    rw [← Units.val_pow_eq_pow_val]
    show ((psiFun χ hD hA a ^ N : ℂˣ) : ℂ) = 1
    rw [psiFun_eq χ hD hA a γ hγ, chiTilde_pow χ N hχN, Units.val_one]

theorem rayClassBridge_of (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) :
    TargetO.HAHecke.A.RayClassBridge χ := by
  refine ⟨psi χ hD hA, fun v hv => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [TargetO.HAHecke.ideleSingle_eq]
    show ((psiFun χ hD hA (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) : ℂˣ) : ℂ) = 1
    rw [psiFun_of_mem χ hD hA _ (ofAdic_mem_rayS χ v hv x),
      ideleDiv_ofAdic v x 0 (by rw [hx, neg_zero, WithZero.exp_zero]), Finsupp.single_zero,
      chiTilde_zero, Units.val_one]
  · rw [TargetO.HAHecke.ideleSingle_eq]
    show ((psiFun χ hD hA (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) : ℂˣ) : ℂ) = χ.toFun v.asIdeal
    rw [psiFun_of_mem χ hD hA _ (ofAdic_mem_rayS χ v hv x), ideleDiv_ofAdic v x 1 hx,
      chiTilde_single, zpow_one, chiU_good χ v hv]

/-- The ray-class-to-idèle-class dictionary (fields in `Type`). -/
theorem rayClassBridge (χ : FiniteOrderHeckeCharacter K) : TargetO.HAHecke.A.RayClassBridge χ :=
  rayClassBridge_of χ (fun γ hγ => exists_denominator χ γ hγ) (fun a => ray_approx χ a)

end TypeZero

section AnyUniverse

/-- `ψ` as reader B's finite-order idèle class character (any universe). -/
def psiB (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ) :
    ReaderHAB.FinOrdHecke K where
  toChar :=
    { toMonoidHom := psiHom χ hD hA
      continuous_toFun := continuous_of_trivial_on_open (psiHom χ hD hA) (rayU χ) (rayU_open χ)
        (psiHom_rayU χ hD hA) }
  trivial_on_principal x := psiHom_princ χ hD hA x
  finite_order := by
    obtain ⟨N, hN, hχN⟩ := χ.finite_order
    refine ⟨N, hN, fun a => ?_⟩
    show psiFun χ hD hA a ^ N = 1
    obtain ⟨γ, hγ⟩ := hA a
    rw [psiFun_eq χ hD hA a γ hγ, chiTilde_pow χ N hχN]

theorem psiB_unram (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ)
    (v : FPrime K) (hv : Good χ v) : (psiB χ hD hA).Unramified v := by
  intro x hx
  show psiFun χ hD hA (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) = 1
  rw [psiFun_of_mem χ hD hA _ (ofAdic_mem_rayS χ v hv x),
    ideleDiv_ofAdic v x 0 (by rw [hx, neg_zero, WithZero.exp_zero]), Finsupp.single_zero,
    chiTilde_zero]

theorem psiB_value (χ : FiniteOrderHeckeCharacter K) (hD : DenominatorHyp χ) (hA : ApproxHyp χ)
    (v : FPrime K) (hv : Good χ v) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v x.val = WithZero.exp (-1 : ℤ)) :
    (((psiB χ hD hA).toChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) : ℂˣ) : ℂ) =
      χ.toFun v.asIdeal := by
  show ((psiFun χ hD hA (IdeleGroup.ofAdicCompletion (𝓞 K) K v x) : ℂˣ) : ℂ) = _
  rw [psiFun_of_mem χ hD hA _ (ofAdic_mem_rayS χ v hv x), ideleDiv_ofAdic v x 1 hx,
    chiTilde_single, zpow_one, chiU_good χ v hv]

theorem uniformizer_valU (v : FPrime K) :
    Valued.v (ReaderHAB.uniformizer v : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  have h : ∃ u : (v.adicCompletion K)ˣ,
      Valued.v (u : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
    have hv : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
    have h0 : (π : v.adicCompletion K) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
    exact ⟨Units.mk0 _ h0, hv⟩
  unfold ReaderHAB.uniformizer
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The dictionary in every universe, in the transported form `RayClassBridgeU` of Hecke.lean. -/
theorem rayClassBridgeU (χ : FiniteOrderHeckeCharacter K) :
    TargetO.HAHecke.A.RayClassBridgeU χ := by
  have hD : DenominatorHyp χ := fun γ hγ => exists_denominator χ γ hγ
  have hA : ApproxHyp χ := fun a => ray_approx χ a
  obtain ⟨K', i1, i2, ψ, σ, h⟩ := TargetO.HAHeckeUniv.smallModel_all (psiB χ hD hA)
  refine ⟨K', i1, i2, ψ, σ, fun v => ⟨(h v).1, fun hv =>
    ⟨(h v).2.1.2 (psiB_unram χ hD hA v hv), fun x hx => ?_⟩⟩⟩
  rw [(h v).2.2 (psiB_unram χ hD hA v hv) x hx]
  exact psiB_value χ hD hA v hv _ (uniformizer_valU v)

end AnyUniverse

/-- frozen ⇒ reader A's Hecke claim (fields in `Type`). -/
theorem hecke_closes_A
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAA.reading_hecke.{0} :=
  TargetO.HAHecke.A.hecke_closes_A_of_bridge (fun _ _ _ χ => rayClassBridge χ) h

/-- frozen ⇒ reader A's Hecke claim in every universe. -/
theorem hecke_closes_A_univ
    (h : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction) :
    type_of% @ReaderHAA.reading_hecke.{u} :=
  TargetO.HAHecke.A.hecke_closes_A_of_bridgeU (fun _ _ _ χ => rayClassBridgeU χ) h

end

end TargetO.HARayClass

#print axioms TargetO.HARayClass.rayClassBridge
#print axioms TargetO.HARayClass.rayClassBridgeU
#print axioms TargetO.HARayClass.hecke_closes_A
#print axioms TargetO.HARayClass.hecke_closes_A_univ
#print axioms TargetO.HARayClass.ray_approx
#print axioms TargetO.HARayClass.rayClassBridge_of
#print axioms TargetO.HARayClass.chiTilde_idealDiv
#print axioms TargetO.HARayClass.mem_modulus_of_val
#print axioms TargetO.HARayClass.rayU_open
#print axioms TargetO.HARayClass.exists_ideleDiv
#print axioms TargetO.HARayClass.exists_denominator
