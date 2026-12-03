import Closure.AR

/-!
# `EightBridge` (family `ar`, O106 reader A), run 2026-12-03T0828Z

Proves the closure's named bridge `TargetO.AR.EightBridge`: if `R / rad R ≃ F⁸` (a surjective
`F`-algebra map `φ : R → F⁸` whose kernel is the Jacobson radical), then `R` has exactly eight
isomorphism classes of simple left modules. The eight simples are `F` with `r` acting by the
`i`-th coordinate of `φ r`; every simple `T` is killed by the radical, so some lift `e_l` of the
`l`-th idempotent acts nonzero on `T`, and `c ↦ c • e_l t` is a nonzero map from the `l`-th simple
to `T` (Schur). Reader A's four Theorem 1.1 readings are then closed with no named hypothesis.
-/

namespace TargetO.AR.Eight

variable {F R : Type} [Field F] [Ring R] [Algebra F R]

/-- The `i`-th simple module: `F` with `r` acting by `φ r i`. -/
def SimpleOf (_φ : R →ₐ[F] (Fin 8 → F)) (_i : Fin 8) : Type := F

variable (φ : R →ₐ[F] (Fin 8 → F)) (i : Fin 8)

instance : AddCommGroup (SimpleOf φ i) := inferInstanceAs (AddCommGroup F)
instance : Nontrivial (SimpleOf φ i) := inferInstanceAs (Nontrivial F)

noncomputable instance : Module R (SimpleOf φ i) :=
  Module.compHom F ((Pi.evalRingHom (fun _ : Fin 8 => F) i).comp φ.toRingHom)

theorem smul_def (r : R) (x : SimpleOf φ i) :
    (r • x : SimpleOf φ i) = ((φ r i * (show F from x) : F) : SimpleOf φ i) := rfl

/-- The Jacobson radical annihilates a simple module. -/
theorem jacobson_smul_eq_zero {T : Type} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    {x : R} (hx : x ∈ Ring.jacobson R) (t : T) : x • t = 0 := by
  have h1 : x • t ∈ Ring.jacobson R • (⊤ : Submodule R T) := Submodule.smul_mem_smul hx trivial
  have h2 := Ring.jacobson_smul_top_le (R := R) (M := T) h1
  have hco : IsCoatom (⊥ : Submodule R T) := by
    refine ⟨bot_ne_top, fun b hb => ?_⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top b with h | h
    · exact absurd h hb.ne'
    · exact h
  have h3 : Module.jacobson R T = ⊥ := le_bot_iff.1 (sInf_le hco)
  rw [h3] at h2
  simpa using h2

theorem simple (hs : Function.Surjective φ) : IsSimpleModule R (SimpleOf φ i) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstance, fun x hx z => ?_⟩
  obtain ⟨r, hr⟩ := hs (fun _ => (show F from z) * (show F from x)⁻¹)
  refine ⟨r, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_def, hr]
  change (show F from z) * (show F from x)⁻¹ * (show F from x) = (show F from z)
  rw [inv_mul_cancel_right₀ (show (show F from x) ≠ 0 from hx)]

theorem distinct (hs : Function.Surjective φ) (j : Fin 8)
    (e : SimpleOf φ i ≃ₗ[R] SimpleOf φ j) : i = j := by
  by_contra hij
  obtain ⟨r, hr⟩ := hs (Pi.single i 1)
  let o : SimpleOf φ i := (1 : F)
  have h1 : r • o = o := by
    rw [smul_def, hr]; change (Pi.single i (1 : F) : Fin 8 → F) i * 1 = (1 : F); simp
  have h2 : ∀ y : SimpleOf φ j, r • y = 0 := fun y => by
    rw [smul_def, hr]; change (Pi.single i (1 : F) : Fin 8 → F) j * (show F from y) = (0 : F)
    simp [Ne.symm hij]
    exact zero_mul _
  have h3 : e o = 0 := by rw [← h1, map_smul, h2]
  have h4 : o = 0 := e.injective (by rw [h3]; exact (map_zero e).symm)
  exact one_ne_zero (show (1 : F) = 0 from h4)

theorem every (hs : Function.Surjective φ) (hk : ∀ x, φ x = 0 ↔ x ∈ Ring.jacobson R)
    (T : Type) [AddCommGroup T] [Module R T] [IsSimpleModule R T] :
    ∃ l, Nonempty (T ≃ₗ[R] SimpleOf φ l) := by
  classical
  have e : ∀ l : Fin 8, ∃ r : R, φ r = Pi.single l 1 := fun l => hs _
  choose E hE using e
  have hT : Nontrivial T := IsSimpleModule.nontrivial R T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  have hsum : (∑ l, E l) • t = t := by
    have hmem : (∑ l, E l) - 1 ∈ Ring.jacobson R := by
      rw [← hk, map_sub, map_sum]
      simp only [hE, map_one]
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have := jacobson_smul_eq_zero hmem t
    rwa [sub_smul, one_smul, sub_eq_zero] at this
  obtain ⟨l, -, hl⟩ : ∃ l ∈ (Finset.univ : Finset (Fin 8)), E l • t ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rw [← Finset.sum_smul, hsum]; exact ht
  set w := E l • t with hw
  have kill : ∀ y : R, φ y l = 0 → y • w = 0 := by
    intro y hy
    have hmem : y * E l ∈ Ring.jacobson R := by
      rw [← hk, map_mul, hE]
      ext m; by_cases h : m = l
      · subst h; simp [hy]
      · simp [h]
    rw [hw, ← mul_smul]; exact jacobson_smul_eq_zero hmem t
  clear_value w
  let f : SimpleOf φ l →ₗ[R] T :=
    { toFun := fun c => algebraMap F R (show F from c) • w
      map_add' := fun a b => by
        change algebraMap F R ((show F from a) + (show F from b)) • w = _
        rw [map_add, add_smul]
      map_smul' := fun r c => by
        rw [RingHom.id_apply, smul_def]
        change algebraMap F R (φ r l * (show F from c)) • w = r • algebraMap F R (show F from c) • w
        rw [smul_smul, ← sub_eq_zero, ← sub_smul]
        apply kill
        have hc : φ (algebraMap F R (show F from c)) l = (show F from c) := by
          rw [AlgHom.commutes]; rfl
        simp only [map_sub, map_mul, AlgHom.commutes, Pi.sub_apply, Pi.mul_apply,
          Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hc]
        exact sub_self _ }
  have hf : f ≠ 0 := by
    intro h
    have : f (1 : F) = 0 := by rw [h]; rfl
    change algebraMap F R 1 • w = 0 at this
    rw [map_one, one_smul] at this
    exact hl this
  have := simple φ l hs
  exact ⟨l, ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm⟩⟩

end TargetO.AR.Eight

namespace TargetO.AR

theorem eightBridge : EightBridge := by
  intro F R _ _ _ ⟨φ, hs, hk⟩
  exact ⟨Eight.SimpleOf φ, fun _ => inferInstance, fun _ => inferInstance,
    fun i => Eight.simple φ i hs, fun i j ⟨e⟩ => Eight.distinct φ i hs j e,
    fun T _ _ hT => Eight.every φ hs hk T⟩

theorem closure_A_thm11 (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_thm11 := closure_A_thm11_of_eight hF eightBridge

theorem closure_A_thm11_persistence (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_thm11_persistence :=
  closure_A_thm11_persistence_of_eight hF eightBridge

theorem closure_A_thm11_full (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_thm11_full := closure_A_thm11_full_of_eight hF eightBridge

theorem closure_A_generator (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_generator := closure_A_generator_of_eight hF eightBridge

end TargetO.AR

#print axioms TargetO.AR.eightBridge
#print axioms TargetO.AR.closure_A_thm11
#print axioms TargetO.AR.closure_A_thm11_persistence
#print axioms TargetO.AR.closure_A_thm11_full
#print axioms TargetO.AR.closure_A_generator
