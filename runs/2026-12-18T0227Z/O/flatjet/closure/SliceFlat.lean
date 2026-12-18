import Mathlib
import Closure.FlatJet.SymmIter

/-! # Iterated slice derivatives of a flat function vanish (run 2026-12-18T0227Z, general tool)

Bridge for O83 flat-jet reader B (`runs/2026-12-18T0027Z/O/flatjet/B/reading.lean`), who writes `∂^α` as iterated
one-variable `deriv` of slices (`pdX f p = deriv (t ↦ f (t, p.2)) p.1`, `pdY` likewise, `pdAlpha (a, b) =
pdX^[a] ∘ pdY^[b]`). If `h` is `C^∞` on an open `s ∋ 0` and every Fréchet iterated derivative of `h` vanishes at
`0`, then every such iterated slice derivative vanishes at `0` (`slice_jets_zero`).

Proof: on `s`, a slice derivative of a `C^∞` function is a directional Fréchet derivative (`sliceX_eq`), slice
derivatives only see the function on `s` (`sliceX_congr`), and a directional derivative of a function flat at `0`
is flat at `0` (`flat_dir`). Also: flatness at a point moves along a continuous linear equivalence
(`flat_comp_equiv`), for the change between `ℝ × ℝ` and OpenAI's `Fin 2 → ℝ`. -/

namespace TargetO.FlatJet

open scoped ContDiff Topology
open Fin

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative of a `C^∞` function flat at `x` is flat at `x`. General tool. -/
theorem flat_dir {g : E → F} {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s) (hg : ContDiffOn ℝ ∞ g s)
    (hflat : ∀ n, iteratedFDeriv ℝ n g x = 0) (v : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun p => fderiv ℝ g p v) x = 0 := by
  have hDg : ContDiffOn ℝ ∞ (fderiv ℝ g) s := hg.fderiv_of_isOpen hs (by simp)
  ext u
  rw [iteratedFDeriv_apply_eval (hDg.contDiffAt (hs.mem_nhds hx))]
  have := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := g) (x := x) (snoc u v)
  rw [init_snoc, snoc_last, hflat] at this
  simpa using this.symm

/-- Flatness at a point moves along a continuous linear equivalence. General tool. -/
theorem flat_comp_equiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) {g : E → F}
    {y : G} (hflat : ∀ n, iteratedFDeriv ℝ n g (L y) = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (g ∘ L) y = 0 := by
  have := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (L y)) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hflat] at this
  rw [this]
  ext; simp

end General

section Slices

/-- Slice derivative in the first coordinate, as reader B writes it. -/
noncomputable def sliceX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => deriv (fun t => f (t, p.2)) p.1

/-- Slice derivative in the second coordinate, as reader B writes it. -/
noncomputable def sliceY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => deriv (fun t => f (p.1, t)) p.2

theorem sliceX_eq {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    sliceX g p = fderiv ℝ g p (1, 0) := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hg' : HasFDerivAt g (fderiv ℝ g p) (p.1, p.2) := by simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt p.1 hl).deriv

theorem sliceY_eq {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    sliceY g p = fderiv ℝ g p (0, 1) := by
  have hl : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hg' : HasFDerivAt g (fderiv ℝ g p) (p.1, p.2) := by simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt p.2 hl).deriv

theorem sliceX_congr {g g' : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s) (h : Set.EqOn g g' s) :
    Set.EqOn (sliceX g) (sliceX g') s := by
  intro p hp
  have hc : Continuous fun t : ℝ => (t, p.2) := continuous_id.prodMk continuous_const
  have hev : (fun t => g (t, p.2)) =ᶠ[𝓝 p.1] fun t => g' (t, p.2) := by
    have : (fun t : ℝ => (t, p.2)) ⁻¹' s ∈ 𝓝 p.1 := hc.continuousAt.preimage_mem_nhds (by simpa using hs.mem_nhds hp)
    filter_upwards [this] with t ht using h ht
  exact hev.deriv_eq

theorem sliceY_congr {g g' : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s) (h : Set.EqOn g g' s) :
    Set.EqOn (sliceY g) (sliceY g') s := by
  intro p hp
  have hc : Continuous fun t : ℝ => (p.1, t) := continuous_const.prodMk continuous_id
  have hev : (fun t => g (p.1, t)) =ᶠ[𝓝 p.2] fun t => g' (p.1, t) := by
    have : (fun t : ℝ => (p.1, t)) ⁻¹' s ∈ 𝓝 p.2 := hc.continuousAt.preimage_mem_nhds (by simpa using hs.mem_nhds hp)
    filter_upwards [this] with t ht using h ht
  exact hev.deriv_eq

/-- An operator that is a directional derivative on `s` for `C^∞` functions and only sees functions on `s`,
iterated on a function that agrees on `s` with a `C^∞` function flat at `0`, gives such a function again. -/
theorem iterate_good {T : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s) (h0 : (0 : ℝ × ℝ) ∈ s)
    (v : ℝ × ℝ)
    (hT : ∀ g, ContDiffOn ℝ ∞ g s → Set.EqOn (T g) (fun p => fderiv ℝ g p v) s)
    (hloc : ∀ g g', Set.EqOn g g' s → Set.EqOn (T g) (T g') s) :
    ∀ (k : ℕ) (f : ℝ × ℝ → ℝ), (∃ g, ContDiffOn ℝ ∞ g s ∧ (∀ n, iteratedFDeriv ℝ n g 0 = 0) ∧ Set.EqOn f g s) →
      ∃ g, ContDiffOn ℝ ∞ g s ∧ (∀ n, iteratedFDeriv ℝ n g 0 = 0) ∧ Set.EqOn (T^[k] f) g s := by
  intro k
  induction k with
  | zero => intro f hf; simpa using hf
  | succ k ih =>
    intro f hf
    obtain ⟨g, hg, hgflat, hfg⟩ := ih f hf
    refine ⟨fun p => fderiv ℝ g p v, ?_, flat_dir hs h0 hg hgflat v, ?_⟩
    · exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn (hg.fderiv_of_isOpen hs (by simp))
    · intro p hp
      rw [Function.iterate_succ_apply']
      exact (hloc _ _ hfg hp).trans (hT g hg hp)

/-- Every iterated slice derivative `sliceX^[a] (sliceY^[b] h)` of a function that is `C^∞` on an open `s ∋ 0`
and flat at `0` vanishes at `0`. General tool. -/
theorem slice_jets_zero {h : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s) (h0 : (0 : ℝ × ℝ) ∈ s)
    (hh : ContDiffOn ℝ ∞ h s) (hflat : ∀ n, iteratedFDeriv ℝ n h 0 = 0) (a b : ℕ) :
    sliceX^[a] (sliceY^[b] h) 0 = 0 := by
  have hX : ∀ g, ContDiffOn ℝ ∞ g s → Set.EqOn (sliceX g) (fun p => fderiv ℝ g p (1, 0)) s :=
    fun g hg p hp => sliceX_eq ((hg.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp))
  have hY : ∀ g, ContDiffOn ℝ ∞ g s → Set.EqOn (sliceY g) (fun p => fderiv ℝ g p (0, 1)) s :=
    fun g hg p hp => sliceY_eq ((hg.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp))
  have hYb := iterate_good hs h0 (0, 1) hY (fun _ _ => sliceY_congr hs) b h ⟨h, hh, hflat, Set.eqOn_refl _ _⟩
  obtain ⟨g, -, hgflat, hfg⟩ := iterate_good hs h0 (1, 0) hX (fun _ _ => sliceX_congr hs) a _ hYb
  rw [hfg h0]
  have := congrArg (fun M => M (fun _ => (0 : ℝ × ℝ))) (hgflat 0)
  simpa using this

end Slices

end TargetO.FlatJet

#print axioms TargetO.FlatJet.flat_dir
#print axioms TargetO.FlatJet.flat_comp_equiv
#print axioms TargetO.FlatJet.slice_jets_zero
