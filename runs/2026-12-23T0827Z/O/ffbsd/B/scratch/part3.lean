
section Galois
variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- Action of `g ∈ Aut(L/K)` on `A(L)`: `P ↦ P ∘ Spec g`. -/
noncomputable def galAct {L : Type u} [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    AP A L →+ AP A L :=
  ptMap A g.toAlgHom

/-- A continuous (= locally constant, `A(L)` discrete) 1-cocycle of `Aut(L/K)` in `A(L)`. -/
def IsCocycle {L : Type u} [Field L] [Algebra K L] (f : (L ≃ₐ[K] L) → AP A L) : Prop :=
  IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + galAct A g (f h)

/-- `lim_n A(L)[ℓⁿ]` along multiplication by `ℓ`, as a subgroup of sequences. -/
def TateGroup (ℓ : ℕ) (L : Type u) [Field L] [Algebra K L] : AddSubgroup (ℕ → AP A L) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ • x (n + 1) = x n}
  zero_mem' := ⟨rfl, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨hx0, hx⟩ ⟨hy0, hy⟩
    refine ⟨by simp [hx0, hy0], fun n => ?_⟩
    simp [smul_add, hx n, hy n]
  neg_mem' := by
    rintro x ⟨hx0, hx⟩
    refine ⟨by simp [hx0], fun n => ?_⟩
    simp [hx n]

variable {A}

noncomputable def TateGroup.act {ℓ : ℕ} {L : Type u} [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    TateGroup A ℓ L →+ TateGroup A ℓ L :=
  AddMonoidHom.mk' (fun x => ⟨fun n => galAct A g (x.1 n), by
      refine ⟨?_, fun n => ?_⟩
      · simp [x.2.1]
      · rw [← map_nsmul, x.2.2 n]⟩)
    (fun x y => by ext n; simp)

variable (A)

/-- The pinned `V_ℓ A(L)` with its `G`-action. -/
structure TateData (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L]
    (G : Type u) [Group G] (act : G →* (L ≃ₐ[K] L)) where
  V : Type u
  [acg : AddCommGroup V]
  [mod : Module ℚ_[ℓ] V]
  [fin : Module.Finite ℚ_[ℓ] V]
  incl : TateGroup A ℓ L →+ V
  injective : Function.Injective incl
  spans : Submodule.span ℚ_[ℓ] (Set.range incl) = ⊤
  lattice : ∃ s : Finset V,
    letI : Module ℤ_[ℓ] V := Module.compHom V (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
    (Set.range incl) = (Submodule.span ℤ_[ℓ] (s : Set V) : Set V)
  ρ : G →* (V ≃ₗ[ℚ_[ℓ]] V)
  equivariant : ∀ (g : G) (x : TateGroup A ℓ L), incl (TateGroup.act g..) = ρ g (incl x)

end Galois
