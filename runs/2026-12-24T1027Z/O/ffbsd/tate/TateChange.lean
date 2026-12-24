import Closure.FFBSDTateExists

/-!
# Changing the separably closed field: reader B's `V_ℓ A(K_v^sep)` is `V_ℓ A(Ω)`, Galois-equivariantly

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route piece (b) of `../../../../2026-12-24T0827Z/O/ffbsd/ROUTE.md`
(first half). For OpenAI's abelian variety `G` over `K`, `ℓ` invertible in `K`, and a `K`-algebra map `i : L →ₐ[K] E`
between separably closed fields (reader B's `Lx = K_v^{sep}` into `AlgebraicClosure v.K` by `FFBSDGalLink.iota`):

* **`tate_bijective`**: `Tate.map ℓ (G.map i)` is bijective (OpenAI's `FFPoly.bij_torMap` at every level `ℓⁿ`: torsion
  prime to the characteristic does not grow from a separably closed field to a bigger one);
* **`tate_intertwine`**: if `σ ∘ i = i ∘ g` then `Tate.map (G.map σ) ∘ Tate.map (G.map i) = Tate.map (G.map i) ∘
  Tate.map (G.map g)`;
* **`changeEquiv`**: `V_ℓ G(L) ≃ₗ[ℚ_ℓ] V_ℓ G(E)`, with `changeEquiv_rho`: it carries the `ρ g` of reader B's
  `FFBSDTateExists.tateData` to OpenAI's `Tate.map (G.map σ)` for every compatible pair `(g, σ)`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.NumberTheory.Transcendence.Modularity

noncomputable section

namespace FFBSDTateChange

open FFBSDPtEquiv FFBSDTateExists

variable {K : Type} [Field K] (G : AGp (Sp K)) (ℓ : ℕ) [Fact ℓ.Prime]
  {L E : Type} [Field L] [Field E] [Algebra K L] [Algebra K E]

/-- `G.map` along a `K`-algebra map. -/
abbrev gm (i : L →ₐ[K] E) : G.pt (sL (K := K) L) →+ G.pt (sL (K := K) E) := G.map i.toRingHom (sL_map i)

lemma gm_comp {L' : Type} [Field L'] [Algebra K L'] (i : L →ₐ[K] E) (j : E →ₐ[K] L') (x : G.pt (sL (K := K) L)) :
    gm G j (gm G i x) = gm G (j.comp i) x := by
  rw [AGp.map_map]
  rfl

lemma gm_congr {i j : L →ₐ[K] E} (e : i = j) (x : G.pt (sL (K := K) L)) : gm G i x = gm G j x := by
  subst e; rfl

theorem tate_bijective [IsSepClosed L] [IsSepClosed E] (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) (i : L →ₐ[K] E) :
    Function.Bijective (Tate.map ℓ (gm G i)) :=
  Tate.map_bijective_of_tor ℓ fun n =>
    FFPoly.bij_torMap a.toGood i.toRingHom (sL_map i) (by rw [Nat.cast_pow]; exact pow_ne_zero n hℓ)

theorem tate_intertwine (i : L →ₐ[K] E) (g : L ≃ₐ[K] L) (σ : E ≃ₐ[K] E) (h : ∀ y, σ (i y) = i (g y))
    (v : Tate.V (G.pt (sL (K := K) L)) ℓ) :
    Tate.map ℓ (gm G σ.toAlgHom) (Tate.map ℓ (gm G i) v) = Tate.map ℓ (gm G i) (Tate.map ℓ (gm G g.toAlgHom) v) := by
  refine Tate.map_comm ℓ (fun x => ?_) v
  rw [gm_comp, gm_comp]
  exact gm_congr G (AlgHom.ext fun y => h y : σ.toAlgHom.comp i = i.comp g.toAlgHom) x

/-- **`V_ℓ G(L) ≅ V_ℓ G(E)`** along `i`. -/
def changeEquiv [IsSepClosed L] [IsSepClosed E] (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) (i : L →ₐ[K] E) :
    Tate.V (G.pt (sL (K := K) L)) ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (G.pt (sL (K := K) E)) ℓ :=
  LinearEquiv.ofBijective (Tate.map ℓ (gm G i)) (tate_bijective G ℓ a hℓ i)

theorem changeEquiv_apply [IsSepClosed L] [IsSepClosed E] (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) (i : L →ₐ[K] E)
    (v : Tate.V (G.pt (sL (K := K) L)) ℓ) : changeEquiv G ℓ a hℓ i v = Tate.map ℓ (gm G i) v := rfl

/-- **Reader B's `ρ g` on `tateData` is OpenAI's `Tate.map (G.map σ)` across `changeEquiv`.** -/
theorem changeEquiv_rho [IsSepClosed L] [IsSepClosed E] (AB : ReaderFFBSDB.AbelianVariety K) (he : G.over = AB.X)
    (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp) (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) {Γ : Type} [Group Γ]
    (act : Γ →* (L ≃ₐ[K] L)) (i : L →ₐ[K] E) (r : Γ) (σ : E ≃ₐ[K] E) (h : ∀ y, σ (i y) = i (act r y))
    (v : Tate.V (G.pt (sL (K := K) L)) ℓ) :
    changeEquiv G ℓ a hℓ i ((tateData G AB he hg ℓ L a hℓ act).ρ r v) =
      Tate.map ℓ (gm G σ.toAlgHom) (changeEquiv G ℓ a hℓ i v) := by
  rw [tateData_rho, changeEquiv_apply, changeEquiv_apply]
  exact (tate_intertwine G ℓ i (act r) σ h v).symm

end FFBSDTateChange
