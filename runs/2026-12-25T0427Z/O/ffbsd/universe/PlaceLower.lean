import Closure.FFUnivGalLower

/-!
# Reader A's places across universes (row O176)

Run 2026-12-25T0427Z, third piece of (v4) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`: for `e : K₀ ≃+* K`,
**`placeEquivU e : Place K ≃ Place K₀`** (`v ↦ v ∘ e`), with `placeEquivU_apply`; and
**`continuous_galEquivU_symm`** (Krull topologies). The completions along it are the next
piece (`UniformSpace.Completion.mapRingEquiv` with the continuity of `WithVal` along `e`).
-/

universe w v

open scoped Topology

namespace FFUniv

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K)

/-- **Reader A's places of `K` are those of `K₀`, along `e`.** -/
def placeEquivU : ReaderFFBSDA.Place K ≃ ReaderFFBSDA.Place K₀ where
  toFun v := ⟨v.1.comap e.toRingHom, fun γ => by
    obtain ⟨y, hy⟩ := v.2 γ
    exact ⟨e.symm y, by simp [hy]⟩⟩
  invFun v := ⟨v.1.comap e.symm.toRingHom, fun γ => by
    obtain ⟨y, hy⟩ := v.2 γ
    exact ⟨e y, by simp [hy]⟩⟩
  left_inv v := Subtype.ext (Valuation.ext fun x => by simp)
  right_inv v := Subtype.ext (Valuation.ext fun x => by simp)

theorem placeEquivU_apply (v : ReaderFFBSDA.Place K) (x : K₀) : (placeEquivU e v).1 x = v.1 (e x) := rfl

/-- **`galEquivU⁻¹` is continuous for the Krull topologies** (run 1827Z's `FFBSDShaGen.continuous_galEquiv_symm`,
across universes). -/
theorem continuous_galEquivU_symm : Continuous (galEquivU.{w, v} e).symm := by
  refine continuous_of_continuousAt_one (galEquivU.{w, v} e).symm ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hfin, hsub⟩ := (krullTopology_mem_nhds_one_iff K (ReaderFFBSDA.Ks K) s).mp hs
  haveI := hfin
  let b := Module.finBasis K E
  let U : Set (ReaderFFBSDA.GalK K₀) :=
    ⋂ i, (MulAction.stabilizer (ReaderFFBSDA.GalK K₀) ((ksEquivU.{w, v} e).symm (b i : ReaderFFBSDA.Ks K)) : Set _)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  have h1 : (1 : ReaderFFBSDA.GalK K₀) ∈ U :=
    Set.mem_iInter.mpr fun i => (MulAction.stabilizer _ _).one_mem
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hU.mem_nhds h1) ?_)
  intro g hg
  apply hsub
  have hb : ∀ i, (galEquivU.{w, v} e).symm g (b i : ReaderFFBSDA.Ks K) = (b i : ReaderFFBSDA.Ks K) := by
    intro i
    have hi := Set.mem_iInter.mp hg i
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hi
    have h2 := galEquivU_apply.{w, v} e ((galEquivU.{w, v} e).symm g) ((ksEquivU.{w, v} e).symm (b i))
    rw [MulEquiv.apply_symm_apply, hi, RingEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hlin : ((galEquivU.{w, v} e).symm g).toAlgHom.toLinearMap.comp E.val.toLinearMap =
      E.val.toLinearMap :=
    b.ext fun i => hb i
  refine (mem_fixingSubgroup_iff _).mpr fun y hy => ?_
  rw [AlgEquiv.smul_def]
  exact LinearMap.congr_fun hlin ⟨y, hy⟩

end FFUniv
