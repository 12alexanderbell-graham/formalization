import Closure.SAVUnivFin

/-!
# ShaAV reader A at every universe from its universe-0 closure (row O176)

Run 2026-12-25T0827Z, piece (s7) of `runs/2026-12-25T0827Z/O/shaav/UNIVERSE_ROUTE.md`. For a number field `k : Type u`,
`e := Shrink.ringEquiv k : Shrink k ≃+* k`, the lowered abelian variety `lowerS e A`, and reader A's embeddings
`jinf`, `jfin` moved to `Shrink k` (`jinfLow`, `jfinLow`: `jLow` at every place, `Equiv.piCongrLeft` over the place
equivalences `infEquiv e`, `finEquiv e`), `h1Low` maps `Ш(A/k)` injectively into `Ш(lowerS e A / Shrink k)`
(`mem_sha_lower`, `h1Low_injective`). **`reading_univ_of_claim0`**: reader A's claim at universe `0` implies it at every
universe. No OpenAI module is imported here; `SAVUnivA.lean` applies it to run 2026-12-23T0627Z's
`ShaAVMainA.readerA_claim0`.
-/

universe w v u

open NumberField IsDedekindDomain

namespace SAVUniv

section Places

variable {k₀ : Type v} {k : Type (max v w)} [Field k₀] [Field k] [NumberField k₀] [NumberField k] (e : k₀ ≃+* k)

/-- **Finite places along `e`.** -/
noncomputable def finEquiv : HeightOneSpectrum (𝓞 k) ≃ HeightOneSpectrum (𝓞 k₀) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e).symm

theorem hK (r : 𝓞 k₀) : e (algebraMap (𝓞 k₀) k₀ r) = algebraMap (𝓞 k) k (RingOfIntegers.mapRingEquiv e r) := rfl

/-- Completions at corresponding finite places. -/
noncomputable def fEk (v : HeightOneSpectrum (𝓞 k)) : (finEquiv.{w, v} e v).adicCompletion k₀ ≃+* v.adicCompletion k :=
  fE (RingOfIntegers.mapRingEquiv e) e v (hK.{w, v} e)

theorem fEk_alg (v : HeightOneSpectrum (𝓞 k)) (a : k₀) :
    fEk.{w, v} e v (algebraMap k₀ ((finEquiv.{w, v} e v).adicCompletion k₀) a) = algebraMap k (v.adicCompletion k) (e a) :=
  fE_alg (RingOfIntegers.mapRingEquiv e) e (hK.{w, v} e) v a

variable (jinf : ∀ v : InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure v.Completion)
  (jfin : ∀ v : HeightOneSpectrum (𝓞 k), AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k))

/-- Reader A's embeddings at the infinite places, moved to `k₀`. -/
noncomputable def jinfLow : ∀ v₀ : InfinitePlace k₀, AlgebraicClosure k₀ →ₐ[k₀] AlgebraicClosure v₀.Completion :=
  Equiv.piCongrLeft (fun v₀ : InfinitePlace k₀ => AlgebraicClosure k₀ →ₐ[k₀] AlgebraicClosure v₀.Completion)
    (infEquiv.{w, v} e) (fun v => jLow.{w, v} e (cE.{w, v} e v) (cE_alg.{w, v} e v) (jinf v))

/-- Reader A's embeddings at the finite places, moved to `k₀`. -/
noncomputable def jfinLow :
    ∀ v₀ : HeightOneSpectrum (𝓞 k₀), AlgebraicClosure k₀ →ₐ[k₀] AlgebraicClosure (v₀.adicCompletion k₀) :=
  Equiv.piCongrLeft
    (fun v₀ : HeightOneSpectrum (𝓞 k₀) => AlgebraicClosure k₀ →ₐ[k₀] AlgebraicClosure (v₀.adicCompletion k₀))
    (finEquiv.{w, v} e) (fun v => jLow.{w, v} e (fEk.{w, v} e v) (fEk_alg.{w, v} e v) (jfin v))

theorem jinfLow_apply (v : InfinitePlace k) :
    jinfLow.{w, v} e jinf (infEquiv.{w, v} e v) = jLow.{w, v} e (cE.{w, v} e v) (cE_alg.{w, v} e v) (jinf v) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

theorem jfinLow_apply (v : HeightOneSpectrum (𝓞 k)) :
    jfinLow.{w, v} e jfin (finEquiv.{w, v} e v) = jLow.{w, v} e (fEk.{w, v} e v) (fEk_alg.{w, v} e v) (jfin v) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

variable (A : ReaderShaAVA.AbelianVariety k)

theorem hk (a : k₀) : e (algebraMap k₀ k₀ a) = algebraMap k k (e a) := rfl

/-- **`h1Low` maps reader A's `Ш` into that of the lowered variety.** -/
theorem mem_sha_lower (c : ReaderShaAVA.H1 k A) (hc : c ∈ ReaderShaAVA.Sha A jinf jfin) :
    h1Low.{w, v} e A e (hk.{w, v} e) c ∈
      ReaderShaAVA.Sha (lowerS.{w, v} e A) (jinfLow.{w, v} e jinf) (jfinLow.{w, v} e jfin) := by
  refine ⟨fun v₀ => ?_, fun v₀ => ?_⟩
  · obtain ⟨v, rfl⟩ := (infEquiv.{w, v} e).surjective v₀
    have h1 := h1Low_res.{w, v} e A (cE.{w, v} e v) (cE_alg.{w, v} e v) (hk.{w, v} e) (jinf v) c
    rw [hc.1 v, h1Low_zero] at h1
    exact (congrArg (fun j => ReaderShaAVA.H1.res j (h1Low.{w, v} e A e (hk.{w, v} e) c))
      (jinfLow_apply.{w, v} e jinf v)).trans h1
  · obtain ⟨v, rfl⟩ := (finEquiv.{w, v} e).surjective v₀
    have h1 := h1Low_res.{w, v} e A (fEk.{w, v} e v) (fEk_alg.{w, v} e v) (hk.{w, v} e) (jfin v) c
    rw [hc.2 v, h1Low_zero] at h1
    exact (congrArg (fun j => ReaderShaAVA.H1.res j (h1Low.{w, v} e A e (hk.{w, v} e) c))
      (jfinLow_apply.{w, v} e jfin v)).trans h1

/-- **Reader A's `Ш` is finite once that of the lowered variety is.** -/
theorem sha_finite_of_lower
    (h : (ReaderShaAVA.Sha (lowerS.{w, v} e A) (jinfLow.{w, v} e jinf) (jfinLow.{w, v} e jfin)).Finite) :
    (ReaderShaAVA.Sha A jinf jfin).Finite :=
  Set.Finite.of_finite_image (h.subset (Set.image_subset_iff.mpr fun c hc => mem_sha_lower.{w, v} e jinf jfin A c hc))
    (h1Low_injective.{w, v} e A e (hk.{w, v} e)).injOn

end Places

attribute [local instance] small_numberField

/-- **Reader A's ShaAV claim at universe `0` implies it at every universe.** -/
theorem reading_univ_of_claim0 (h0 : type_of% @ReaderShaAVA.reading_shaav_finite.{0}) :
    type_of% @ReaderShaAVA.reading_shaav_finite.{u} := by
  intro k _ _ A jinf jfin
  exact sha_finite_of_lower.{u, 0} (Shrink.ringEquiv.{0} k) jinf jfin A
    (h0 (Shrink.{0} k) (lowerS.{u, 0} (Shrink.ringEquiv.{0} k) A) _ _)

end SAVUniv

#print axioms SAVUniv.reading_univ_of_claim0
