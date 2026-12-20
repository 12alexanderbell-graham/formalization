import OAI.NumberTheory.ShaCohomology
import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# Mathlib's continuous H¹ is the crossed-homomorphism H¹, and the comparator Sha is the textbook Sha

Audit module of run 2026-12-20T0827Z (48.4 auditor), for row O176 (OpenAI rev 25d68c071: `ShaAV`, `ShaFiniteness`).

Both frozen Sha statements are `Finite` of `ContinuousCohomology.tateShafarevich f A 1` (meet over two place
families) inside Mathlib's `continuousCohomology 1 A`, which Mathlib defines as homology of an inductive
coinduced resolution and never relates to crossed homomorphisms (its own TODO). The referees and run 0627Z
TRUSTED that this is Galois H¹. OpenAI's library (`OAI.NumberTheory.ShaCohomology`) proves only one direction
(a class gives a crossed homomorphism, zero iff principal, injectivity), which is all its proof needs; if Mathlib's
H¹ were SMALLER than the crossed-homomorphism H¹, the frozen statements would be weaker than Sha finiteness and
OpenAI's proof would still go through. This module proves the missing direction for every topological group and
every `TopRep ℤ G` (`exists_class`: every continuous crossed homomorphism is, up to a principal one, the cocycle
of a class), the restriction maps on cocycles (`iCycles_cocyclesMap`, `map_eq_zero_iff`), and an equivalence
between the comparator's Sha and the textbook one: continuous crossed homomorphisms locally principal at every
place, modulo principal ones (`nfShaEquiv`). Nothing here is assumed: standard axioms only.
-/

open CategoryTheory ContinuousCohomology TopRep ContRepresentation

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

namespace ShaH1

variable {k G : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep k G}

def crossedCochain (c : C(G, X)) : C(G, C(G, X)) :=
  ContinuousMap.curry ⟨fun p => c p.2 - c p.1, by fun_prop⟩

omit [IsTopologicalGroup G] in
@[simp] lemma crossedCochain_apply (c : C(G, X)) (g h : G) : crossedCochain c g h = c h - c g := rfl

lemma crossedCochain_mem (c : C(G, X)) (hc : ∀ g h, c (g * h) = c g + X.ρ g (c h)) :
    crossedCochain c ∈ ((resolution' X).X 1).ρ.invariants := by
  rw [ContRepresentation.mem_invariants]
  intro g
  ext x y
  have h1 := hc g (g⁻¹ * y)
  have h2 := hc g (g⁻¹ * x)
  simp only [mul_inv_cancel_left] at h1 h2
  change X.ρ g (c (g⁻¹ * y) - c (g⁻¹ * x)) = c y - c x
  rw [map_sub, h1, h2]; abel

noncomputable def cyc1Iso : ContinuousCohomology.cocycles X 1 ≅ TopModuleCat.ker ((homogeneousCochains X).d 1 2) :=
  Limits.KernelFork.mapIsoOfIsLimit ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer _) (Iso.refl _)

lemma cyc1Iso_hom_comp : (cyc1Iso (X := X)).hom ≫ TopModuleCat.kerι _ = (homogeneousCochains X).iCycles 1 := by
  simp only [cyc1Iso, Limits.KernelFork.mapIsoOfIsLimit_hom]
  exact (Limits.KernelFork.mapOfIsLimit_ι _ _ _).trans (by simp)

def crossedElt (c : C(G, X)) (hc : ∀ g h, c (g * h) = c g + X.ρ g (c h)) : (homogeneousCochains X).X 1 :=
  ⟨crossedCochain c, crossedCochain_mem c hc⟩

lemma crossedElt_ker (c : C(G, X)) (hc : ∀ g h, c (g * h) = c g + X.ρ g (c h)) :
    crossedElt c hc ∈ ((homogeneousCochains X).d 1 2).hom.ker := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, ContinuousLinearMap.coe_coe, homogeneousCochains.d_apply]
  ext x y w
  simp [d_succ, hom_sub, ContIntertwiningMap.sub_apply, d_zero, crossedElt]

noncomputable def crossedCocycle (c : C(G, X)) (hc : ∀ g h, c (g * h) = c g + X.ρ g (c h)) :
    ContinuousCohomology.cocycles X 1 :=
  (cyc1Iso (X := X)).inv.hom ⟨crossedElt c hc, crossedElt_ker c hc⟩

lemma iCycles_crossedCocycle (c : C(G, X)) (hc : ∀ g h, c (g * h) = c g + X.ρ g (c h)) :
    ((homogeneousCochains X).iCycles 1).hom (crossedCocycle c hc) = crossedElt c hc := by
  have key : ∀ w, (cyc1Iso (X := X)).hom.hom ((cyc1Iso (X := X)).inv.hom w) = w := fun w => by
    rw [← ContinuousLinearMap.comp_apply, ← TopModuleCat.hom_comp, Iso.inv_hom_id]; rfl
  rw [← cyc1Iso_hom_comp, crossedCocycle, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, key]
  rfl

section nat
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

lemma iCycles_cocyclesMap (φ : H →ₜ* G) (z : ContinuousCohomology.cocycles X 1) (h h' : H) :
    (((homogeneousCochains (res (φ : H →* G) X)).iCycles 1).hom
        (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 h h' =
      (((homogeneousCochains X).iCycles 1).hom z).1 (φ h) (φ h') := by
  have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1).hom z)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at this
  rw [this]
  rfl
end nat

open OAI.NumberTheory.ShaCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep ℤ G}

/-- A crossed homomorphism `G → X`: `c (g h) = c g + g • c h`. -/
def IsCrossed (c : C(G, X)) : Prop := ∀ g h, c (g * h) = c g + X.ρ g (c h)

/-- Two maps differ by a principal crossed homomorphism `g ↦ g • P - P`. -/
def Cohom (c d : C(G, X)) : Prop := ∃ P : X, ∀ g, c g - d g = X.ρ g P - P

omit [IsTopologicalGroup G] in
lemma cohom_refl (c : C(G, X)) : Cohom c c := ⟨0, fun g => by simp⟩
omit [IsTopologicalGroup G] in
lemma cohom_symm {c d : C(G, X)} : Cohom c d → Cohom d c := fun ⟨P, h⟩ =>
  ⟨-P, fun g => by have := h g; rw [map_neg]; rw [← neg_sub, this]; abel⟩
omit [IsTopologicalGroup G] in
lemma cohom_trans {c d e : C(G, X)} : Cohom c d → Cohom d e → Cohom c e := fun ⟨P, h⟩ ⟨Q, h'⟩ =>
  ⟨P + Q, fun g => by
    have := h g; have := h' g
    rw [map_add, show c g - e g = (c g - d g) + (d g - e g) by abel]; simp only [*]; abel⟩

lemma eval_sub (z w : ContinuousCohomology.cocycles X 1) (g : G) : eval (z - w) g = eval z g - eval w g := by
  simp [eval, cochain, map_sub]

lemma eval_crossedCocycle (c : C(G, X)) (hc : IsCrossed c) : eval (crossedCocycle c hc) = c := by
  ext h
  have h1 : c 1 = 0 := by
    have := hc 1 1
    simp only [mul_one, map_one] at this
    simpa using this
  simp only [eval, cochain]
  erw [iCycles_crossedCocycle c hc]
  change c h - c 1 = c h
  rw [h1, sub_zero]

/-- Every continuous crossed homomorphism is, up to a principal one, the cocycle of a class in Mathlib's
`continuousCohomology 1`: the comparator's H¹ is all of the crossed-homomorphism H¹ (with OpenAI's
`crossed` and `zero_iff`/`eq_of_sub`, the two are in bijection). -/
theorem exists_class (c : C(G, X)) (hc : IsCrossed c) :
    ∃ x : ↑(continuousCohomology 1 X).toModuleCat, Cohom (eval (rep x)) c := by
  set z := crossedCocycle c hc
  set x : ↑(continuousCohomology 1 X).toModuleCat := (ContinuousCohomology.π X 1).hom z
  refine ⟨x, ?_⟩
  have h0 : (ContinuousCohomology.π X 1).hom (rep x - z) = 0 := by rw [map_sub, pi_rep, sub_self]
  obtain ⟨P, hP⟩ := (zero_iff (rep x - z)).1 h0
  refine ⟨P, fun g => ?_⟩
  rw [← hP g, eval_sub, eval_crossedCocycle]

section loc
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

lemma map_eq_zero_of (φ : H →ₜ* G) (x : ↑(continuousCohomology 1 X).toModuleCat) (P : X)
    (hP : ∀ g, eval (rep x) (φ g) = X.ρ (φ g) P - P) :
    (ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) X)) 1).hom x = 0 := by
  rw [← pi_rep x]
  have := congr($(ContinuousCohomology.π_map φ (𝟙 (TopRep.res (φ : H →* G) X)) 1).hom (rep x))
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at this
  rw [this, zero_iff]
  refine ⟨P, fun g => ?_⟩
  have e := iCycles_cocyclesMap φ (rep x) 1 g
  simp only [map_one] at e
  simp only [eval, cochain]
  rw [e]
  exact hP g

/-- Local triviality in the comparator's sense is local triviality of the crossed homomorphism. -/
theorem map_eq_zero_iff (φ : H →ₜ* G) (x : ↑(continuousCohomology 1 X).toModuleCat) :
    (ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) X)) 1).hom x = 0 ↔
      ∃ P : X, ∀ g, eval (rep x) (φ g) = X.ρ (φ g) P - P :=
  ⟨local_zero x φ, fun ⟨P, hP⟩ => map_eq_zero_of φ x P hP⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma locTriv_of_cohom (φ : H →* G) {c d : C(G, X)} (h : Cohom c d)
    (hd : ∃ P : X, ∀ g, d (φ g) = X.ρ (φ g) P - P) : ∃ P : X, ∀ g, c (φ g) = X.ρ (φ g) P - P := by
  obtain ⟨Q, hQ⟩ := h; obtain ⟨P, hP⟩ := hd
  refine ⟨P + Q, fun g => ?_⟩
  have := hQ (φ g)
  rw [map_add, show c (φ g) = (c (φ g) - d (φ g)) + d (φ g) by abel, this, hP g]; abel
end loc

/-- The crossed-homomorphism model of a subgroup cut out by a predicate `L` on cocycles. -/
def crossedSetoid (L : C(G, X) → Prop) : Setoid {c : C(G, X) // IsCrossed c ∧ L c} where
  r a b := Cohom a.1 b.1
  iseqv := ⟨fun a => cohom_refl a.1, cohom_symm, cohom_trans⟩

/-- An abstract Sha: a subgroup `S` of Mathlib's H¹ whose members are exactly the classes whose cocycle
satisfies `L`, with `L` invariant under principal changes, is in bijection with `L`-crossed homs modulo
principal ones. -/
noncomputable def equivCrossed (S : AddSubgroup ↑(continuousCohomology 1 X).toModuleCat)
    (L : C(G, X) → Prop) (hS : ∀ x, x ∈ S ↔ L (eval (rep x)))
    (hL : ∀ c d, Cohom c d → L d → L c) :
    S ≃ Quotient (crossedSetoid L) :=
  Equiv.ofBijective
    (fun x => Quotient.mk _ ⟨eval (rep x.1), fun g h => crossed (rep x.1) g h, (hS x.1).1 x.2⟩)
    ⟨fun x y hxy => by
        obtain ⟨P, hP⟩ := Quotient.exact hxy
        exact Subtype.ext (eq_of_sub P hP),
     fun q => by
        induction q using Quotient.inductionOn with
        | h a =>
          obtain ⟨x, hx⟩ := exists_class a.1 a.2.1
          exact ⟨⟨x, (hS x).2 (hL _ _ hx a.2.2)⟩, Quotient.sound hx⟩⟩



section general
variable {K : Type} [Field K] {V : Type} (F : V → Type) [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
  (A : TopRep ℤ (Field.absoluteGaloisGroup K))

/-- Local triviality of `c` along the family `F`: its restriction to the image of `G_{F v} → G_K` is principal. -/
def LocTrivAt (c : C(Field.absoluteGaloisGroup K, A)) : Prop :=
  ∀ v, ∃ P : A, ∀ g, c (Field.absoluteGaloisGroup.map (algebraMap K (F v)) g) =
    A.ρ (Field.absoluteGaloisGroup.map (algebraMap K (F v)) g) P - P

theorem mem_tateShafarevich_iff (x : ↑(continuousCohomology 1 A).toModuleCat) :
    x ∈ ContinuousCohomology.tateShafarevich F A 1 ↔ LocTrivAt F A (eval (rep x)) := by
  simp only [ContinuousCohomology.tateShafarevich, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, LocTrivAt,
    LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe, map_eq_zero_iff]

omit [∀ v, Field (F v)] [∀ v, Algebra K (F v)] in
lemma locTrivAt_of_cohom [∀ v, Field (F v)] [∀ v, Algebra K (F v)] {c d : C(Field.absoluteGaloisGroup K, A)}
    (h : Cohom c d) (hd : LocTrivAt F A d) : LocTrivAt F A c :=
  fun v => locTriv_of_cohom _ h (hd v)

variable {V' : Type} (F' : V' → Type) [∀ v, Field (F' v)] [∀ v, Algebra K (F' v)]

/-- The textbook Sha for two place families: continuous crossed homomorphisms `G_K → A` that are locally
principal along both families, modulo principal crossed homomorphisms. -/
def CrossedSha2 : Type :=
  Quotient (crossedSetoid (X := A) (fun c => LocTrivAt F A c ∧ LocTrivAt F' A c))

noncomputable def shaEquiv2 :
    ↥(ContinuousCohomology.tateShafarevich F A 1 ⊓ ContinuousCohomology.tateShafarevich F' A 1) ≃
      CrossedSha2 F A F' :=
  equivCrossed _ _ (fun x => by rw [AddSubgroup.mem_inf, mem_tateShafarevich_iff, mem_tateShafarevich_iff])
    (fun _ _ h hd => ⟨locTrivAt_of_cohom F A h hd.1, locTrivAt_of_cohom F' A h hd.2⟩)
end general

section numberField
open NumberField IsDedekindDomain
variable (K : Type) [Field K] [NumberField K] (A : TopRep ℤ (Field.absoluteGaloisGroup K))

/-- The textbook Tate–Shafarevich group of a discrete Galois module `A` of a number field: continuous crossed
homomorphisms `G_K → A` whose restriction to the decomposition group of every place (every infinite place, every
height-one prime of `𝓞 K`) is principal, modulo principal crossed homomorphisms. -/
abbrev NFCrossedSha : Type :=
  CrossedSha2 (fun v : InfinitePlace K => v.Completion) A
    (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)

/-- The comparator's Sha (the meet used by both `ShaAV` and `ShaFiniteness`) is the textbook Sha. -/
noncomputable def nfShaEquiv :
    ↥(ContinuousCohomology.tateShafarevich (fun v : InfinitePlace K => v.Completion) A 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) A 1) ≃
      NFCrossedSha K A :=
  shaEquiv2 _ A _
end numberField

end ShaH1

#print axioms ShaH1.exists_class
#print axioms ShaH1.map_eq_zero_iff
#print axioms ShaH1.nfShaEquiv
