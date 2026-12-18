import Mathlib
import Closure.REWords

/-! # General tool (run 2026-12-18T1627Z): a finitely generated subgroup of a finitely presented group is
recursively presented

`rp_of_embeds_fp`: if `π : FreeGroup (Fin n) →* G` is onto and `G` embeds in a finitely presented group, then the
kernel of `π` is the normal closure of an r.e. set of words (the words whose substitution into the big group's
generators lies in its r.e. word problem, `TargetO.REWords.re_mem_normalClosure`). `rp_iso_of_embeds_fp`: the same
as `G ≃* ⟨Fin n | r.e. words⟩`. `fg_surj`: a finitely generated group is a quotient of `FreeGroup (Fin n)`.
-/

set_option linter.unusedSectionVars false

namespace TargetO.FInftyRP

open TargetO.REWords

/-- Substitution of words for generators. -/
def subst {n m : ℕ} (v : Fin n → List (Fin m × Bool)) (w : List (Fin n × Bool)) : List (Fin m × Bool) :=
  w.flatMap fun x => bif x.2 then v x.1 else FreeGroup.invRev (v x.1)

theorem primrec_subst {n m : ℕ} (v : Fin n → List (Fin m × Bool)) : Primrec (subst v) := by
  have hv : Primrec v := Primrec.dom_finite v
  have hx : Primrec fun q : List (Fin n × Bool) × (Fin n × Bool) =>
      bif q.2.2 then v q.2.1 else FreeGroup.invRev (v q.2.1) :=
    Primrec.cond (Primrec.snd.comp Primrec.snd) (hv.comp (Primrec.fst.comp Primrec.snd))
      (primrec_invRev.comp (hv.comp (Primrec.fst.comp Primrec.snd)))
  exact Primrec.list_flatMap Primrec.id hx.to₂

theorem mk_subst {n m : ℕ} {K : Type} [Group K] (ψ : FreeGroup (Fin m) →* K) (g : Fin n → K)
    (v : Fin n → List (Fin m × Bool)) (hv : ∀ j, ψ (FreeGroup.mk (v j)) = g j) (w : List (Fin n × Bool)) :
    ψ (FreeGroup.mk (subst v w)) = FreeGroup.lift g (FreeGroup.mk w) := by
  induction w with
  | nil => simp [subst, ← FreeGroup.one_eq_mk]
  | cons x w ih =>
    have h1 : subst v (x :: w) = (bif x.2 then v x.1 else FreeGroup.invRev (v x.1)) ++ subst v w := by
      simp [subst]
    have h2 : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]; rfl
    rw [h1, ← FreeGroup.mul_mk, map_mul, ih, h2, map_mul]
    congr 1
    rcases x with ⟨j, b⟩
    cases b
    · simp [← FreeGroup.inv_mk, hv]
    · simp [hv]

/-- general tool: a group that is a quotient of `FreeGroup (Fin n)` and embeds in a finitely presented group has
an r.e. set of relators on those `n` generators. -/
theorem rp_of_embeds_fp {G H : Type} [Group G] [Group H] [hH : Group.IsFinitelyPresented H] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (φ : G →* H) (hφ : Function.Injective φ) :
    ∃ S : Set (List (Fin n × Bool)), REPred (fun w => w ∈ S) ∧
      π.ker = Subgroup.normalClosure (FreeGroup.mk '' S) := by
  obtain ⟨m, ψ, hψ, T, hT, hTk⟩ := hH.out
  -- the relators as a list of words
  let tl : List (List (Fin m × Bool)) := hT.toFinset.toList.map FreeGroup.toWord
  have hTl : {x | ∃ t ∈ tl, x = FreeGroup.mk t} = T := by
    ext x
    simp only [Set.mem_setOf_eq, tl, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [FreeGroup.mk_toWord]
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, FreeGroup.mk_toWord.symm⟩
  -- words for the images of the generators
  let g : Fin n → H := fun j => φ (π (FreeGroup.of j))
  let v : Fin n → List (Fin m × Bool) := fun j => (Classical.choose (hψ (g j))).toWord
  have hv : ∀ j, ψ (FreeGroup.mk (v j)) = g j := fun j => by
    simp only [v, FreeGroup.mk_toWord]; exact Classical.choose_spec (hψ (g j))
  have hlift : ∀ w, FreeGroup.lift g w = φ (π w) := fun w => by
    have : FreeGroup.lift g = φ.comp π := FreeGroup.ext_hom _ _ fun j => by simp [g]
    rw [this]; rfl
  let S : Set (List (Fin n × Bool)) :=
    {w | FreeGroup.mk (subst v w) ∈ Subgroup.normalClosure {x | ∃ t ∈ tl, x = FreeGroup.mk t}}
  have hS : ∀ w, w ∈ S ↔ π (FreeGroup.mk w) = 1 := fun w => by
    simp only [S, Set.mem_setOf_eq, hTl, hTk, MonoidHom.mem_ker, mk_subst ψ g v hv, hlift]
    exact ⟨fun h => hφ (by rw [h, map_one]), fun h => by rw [h, map_one]⟩
  refine ⟨S, ?_, ?_⟩
  · exact (re_mem_normalClosure tl).comp (primrec_subst v).to_comp
  · have hset : FreeGroup.mk '' S = (π.ker : Set (FreeGroup (Fin n))) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hS w).1 hw
      · intro hx
        exact ⟨x.toWord, (hS _).2 (by rw [FreeGroup.mk_toWord]; exact hx), FreeGroup.mk_toWord⟩
    rw [hset, Subgroup.normalClosure_eq_self]

/-- The same, as an isomorphism with a presented group (for a surjective `π`). -/
theorem rp_iso_of_embeds_fp {G H : Type} [Group G] [Group H] [Group.IsFinitelyPresented H] {n : ℕ}
    (π : FreeGroup (Fin n) →* G) (hπ : Function.Surjective π) (φ : G →* H) (hφ : Function.Injective φ) :
    ∃ S : Set (List (Fin n × Bool)), REPred (fun w => w ∈ S) ∧
      Nonempty (G ≃* PresentedGroup (FreeGroup.mk '' S)) := by
  obtain ⟨S, hS, hk⟩ := rp_of_embeds_fp π φ hφ
  exact ⟨S, hS, ⟨(QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)⟩⟩

/-- A finitely generated group is a quotient of a free group on `Fin n`. -/
theorem fg_surj (G : Type) [Group G] [hG : Group.FG G] :
    ∃ (n : ℕ) (π : FreeGroup (Fin n) →* G), Function.Surjective π := by
  obtain ⟨α, hα, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hG
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨n, φ.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom,
    hφ.comp (FreeGroup.freeGroupCongr e).symm.surjective⟩

end TargetO.FInftyRP

#print axioms TargetO.FInftyRP.rp_of_embeds_fp
#print axioms TargetO.FInftyRP.rp_iso_of_embeds_fp
