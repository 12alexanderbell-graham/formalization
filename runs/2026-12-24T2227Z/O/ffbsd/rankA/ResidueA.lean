import Closure.FFBSDShaGen

/-!
# Reader A's residue conditions on `K_v^sep` are reader B's on `L_x`, over ANY reader-B curve (O176, piece (a6))

Run 2026-12-24T2227Z, piece (a6) of `RANK_A_ROUTE.md`, in the setting of `FFBSDShaGen` (a reader-B curve `D`, reader-A
places `w x`, ring isomorphisms `c x : (w x).Kv ≃+* D.Kv x`), assuming `c x` preserves valuation `≤ 1` (`hv`; for the
model curve this is `complK`'s property, to be shown separately). Along `kvsE` and `galvE`:

* **`int_iff`**: reader A's `IsIntegralKvs` (root of a monic polynomial with coefficients of valuation `≤ 1`) is reader
  B's `InB` (integral over `adicCompletionIntegers`);
* `max_iff`: reader A's `IsMaxKvs` is reader B's `InMax`;
* **`inertia_iff`**: reader A's `IsInertiaLoc` is reader B's `IsInertia`;
* **`frob_iff`**: reader A's `IsGeomFrobLoc` is reader B's `IsGeomFrob`, when `#k(w x) = q_x` (`hq`).

Every computation is over the general `D`, `w`, `c` (PROMPT kernel note: no concrete scheme is unfolded).
-/

namespace FFBSDResidueA

open Polynomial

universe u

variable {K : Type u} [Field K] (D : ReaderFFBSDB.CurveData.{u})
  (w : D.Place → ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hv : ∀ x (z : (w x).Kv), Valued.v (c x z) ≤ 1 ↔ Valued.v z ≤ 1)

/-- Evaluating along the `D.Kv x`-algebra structure of reader A's `K_v^sep`: mapping coefficients by `c x` first. -/
theorem aeval_map (x : D.Place) (y : (w x).Kvs) (P : Polynomial (w x).Kv) :
    letI := FFBSDTransA.algKs (c x).symm
    FFBSDShaGen.kvsE D w c x (aeval y P) =
      eval₂ (algebraMap (D.Kv x) (ReaderFFBSDB.Lx D x)) (FFBSDShaGen.kvsE D w c x y) (P.map (c x).toRingHom) := by
  letI := FFBSDTransA.algKs (c x).symm
  rw [eval₂_map, aeval_def]
  have h := Polynomial.hom_eval₂ P (algebraMap (w x).Kv (w x).Kvs)
    (FFBSDShaGen.kvsE D w c x).toRingEquiv.toRingHom y
  have hc : ((FFBSDShaGen.kvsE D w c x).toRingEquiv.toRingHom).comp (algebraMap (w x).Kv (w x).Kvs) =
      (algebraMap (D.Kv x) (ReaderFFBSDB.Lx D x)).comp (c x).toRingHom :=
    RingHom.ext fun z => FFBSDShaGen.kvsE_alg D w c x z
  rw [hc] at h
  exact h

/-- Membership in reader B's `adicCompletionIntegers` is valuation `≤ 1`. -/
theorem mem_int_iff (x : D.Place) (z : D.Kv x) :
    z ∈ Set.range ((D.hv x).adicCompletionIntegers D.K).toSubring.subtype ↔ Valued.v z ≤ 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.2
  · intro h
    exact ⟨⟨z, h⟩, rfl⟩

include hv in
/-- **Reader A's integrality on `K_v^sep` is reader B's `InB` on `L_x`.** -/
theorem int_iff (x : D.Place) (y : (w x).Kvs) :
    (w x).IsIntegralKvs y ↔ ReaderFFBSDB.InB D x (FFBSDShaGen.kvsE D w c x y) := by
  letI := FFBSDTransA.algKs (c x).symm
  constructor
  · rintro ⟨P, hm, hc, h0⟩
    have hl : P.map (c x).toRingHom ∈ lifts ((D.hv x).adicCompletionIntegers D.K).toSubring.subtype := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, mem_int_iff, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hv]
      exact hc n
    obtain ⟨p, hp, -, hpm⟩ := lifts_and_degree_eq_and_monic hl (hm.map _)
    refine ⟨p, hpm, ?_⟩
    rw [ReaderFFBSDB.intHom, ← eval₂_map, hp, ← aeval_map, h0, map_zero]
  · rintro ⟨p, hpm, h0⟩
    refine ⟨(p.map ((D.hv x).adicCompletionIntegers D.K).toSubring.subtype).map (c x).symm.toRingHom,
      (hpm.map _).map _, fun n => ?_, ?_⟩
    · rw [coeff_map, coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← hv, RingEquiv.apply_symm_apply]
      exact (p.coeff n).2
    · apply (FFBSDShaGen.kvsE D w c x).injective
      rw [aeval_map, map_zero, Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingEquiv.comp_symm, Polynomial.map_id, eval₂_map]
      exact h0

include hv in
/-- Reader A's maximal ideal of `K_v^sep`'s valuation ring is reader B's. -/
theorem max_iff (x : D.Place) (y : (w x).Kvs) :
    (w x).IsMaxKvs y ↔ ReaderFFBSDB.InMax D x (FFBSDShaGen.kvsE D w c x y) := by
  letI := FFBSDTransA.algKs (c x).symm
  unfold ReaderFFBSDA.Place.IsMaxKvs ReaderFFBSDB.InMax
  rw [int_iff D w c hv, int_iff D w c hv, map_inv₀, map_eq_zero_iff _ (FFBSDShaGen.kvsE D w c x).injective]

include hv in
/-- **Reader A's local inertia is reader B's** (along `galvE`). -/
theorem inertia_iff (x : D.Place) (τ : (w x).Galv) :
    ReaderFFBSDA.IsInertiaLoc (w x) τ ↔ ReaderFFBSDB.IsInertia D x (FFBSDShaGen.galvE D w c x τ) := by
  letI := FFBSDTransA.algKs (c x).symm
  unfold ReaderFFBSDA.IsInertiaLoc ReaderFFBSDB.IsInertia
  constructor
  · intro h z hz
    obtain ⟨y, rfl⟩ := (FFBSDShaGen.kvsE D w c x).surjective z
    rw [FFBSDShaGen.galvE_apply, ← map_sub, ← max_iff D w c hv]
    exact h y ((int_iff D w c hv x y).mpr hz)
  · intro h y hy
    rw [max_iff D w c hv, map_sub, ← FFBSDShaGen.galvE_apply]
    exact h _ ((int_iff D w c hv x y).mp hy)

include hv in
/-- **Reader A's local geometric Frobenius is reader B's** (along `galvE`), when the residue cardinalities agree. -/
theorem frob_iff (x : D.Place) (hq : (w x).card = D.qv x) (τ : (w x).Galv) :
    ReaderFFBSDA.IsGeomFrobLoc (w x) τ ↔ ReaderFFBSDB.IsGeomFrob D x (FFBSDShaGen.galvE D w c x τ) := by
  letI := FFBSDTransA.algKs (c x).symm
  unfold ReaderFFBSDA.IsGeomFrobLoc ReaderFFBSDB.IsGeomFrob
  rw [← hq]
  constructor
  · intro h z hz
    obtain ⟨y, rfl⟩ := (FFBSDShaGen.kvsE D w c x).surjective z
    rw [FFBSDShaGen.galvE_apply, ← map_pow, ← map_sub, ← max_iff D w c hv]
    exact h y ((int_iff D w c hv x y).mpr hz)
  · intro h y hy
    rw [max_iff D w c hv, map_sub, map_pow, ← FFBSDShaGen.galvE_apply]
    exact h _ ((int_iff D w c hv x y).mp hy)

end FFBSDResidueA
