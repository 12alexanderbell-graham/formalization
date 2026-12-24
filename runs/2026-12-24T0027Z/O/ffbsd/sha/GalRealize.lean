import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Field

/-!
# Discrete Galois modules are sheaves on OpenAI's étale site of `Spec k`, any characteristic

Run 2026-12-24T0027Z, O176 FunctionFieldBSD, Ш link, piece (P1) of `../ROUTE.md`.

OpenAI's library proves essential surjectivity of the stalk functor at the geometric point `pt k Ω`
(`MumfordTate.H.AJ.Edge.realize`: every discrete continuous `Gal(Ω/k)`-module is the stalk of an abelian
sheaf on `EtSite (Sp k)`, equivariantly) only for `[CharZero k]`, because its charts `Edge.chart k L` need
finite extensions that are separable for free. Its function-field library (`FunctionFieldBSD.EtaleCohomology.Field`,
namespace `Edge.Gen`) re-proves the site lemmas for finite SEPARABLE charts in any characteristic, but not
`realize`. The Ш link (Galois cocycles of a function field, characteristic `p`) needs `realize` there.

The one new mathematical point: in characteristic `p`, an open subgroup of `Gal(Ω/k)` contains the fixing
subgroup of a finite SEPARABLE subextension. Given a finite `E ≤ Ω` with `fix E ⊆ T`, take
`F = E ⊓ separableClosure k Ω`: for `x ∈ E`, `x ^ q ^ n ∈ F` for some `n` (Ω is purely inseparable over the
separable closure; `q` the exponential characteristic), so an automorphism fixing `F` fixes `x ^ q ^ n`, hence
`x` (Frobenius is injective). The rest is OpenAI's own proof of `exists_tuple` and `realize`, with the separable
charts (`Edge.Gen.chart`, `mark`, `transitive`, `local_eq`).
-/

open CategoryTheory AlgebraicGeometry Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDGal

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]

omit [IsAlgClosed Ω] in
/-- In any characteristic, an automorphism of `Ω/k` fixing `E ⊓ separableClosure k Ω` fixes `E`. -/
lemma fixes_of_sep (E : IntermediateField k Ω) (σ : Gal(Ω/k))
    (h : σ ∈ (E ⊓ separableClosure k Ω).fixingSubgroup) : σ ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at h ⊢
  intro x hx
  set q := ringExpChar Ω
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure k Ω) q x
  have hmem : x ^ q ^ n ∈ E ⊓ separableClosure k Ω := by
    refine ⟨pow_mem hx _, ?_⟩
    rw [← hy]; exact y.2
  have hfix := h _ hmem
  rw [map_pow] at hfix
  have := iterateFrobenius_inj Ω q n
  apply this
  simpa [iterateFrobenius_def] using hfix

/-- Characteristic-free `krull_chart`: a neighbourhood of `1` in `Gal(Ω/k)` contains the stabiliser of a
point of a finite separable chart. -/
lemma krull_chart_sep {T : Set Gal(Ω/k)} (h : T ∈ 𝓝 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (_ : Algebra.IsSeparable k L)
      (u : (Edge.site k).ptOver (Edge.Gen.chart k L) (Edge.pt k Ω)),
      ∀ σ, (Edge.gen σ).on u = u → σ ∈ T := by
  obtain ⟨E, hE, hET⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  let F : IntermediateField k Ω := E ⊓ separableClosure k Ω
  have hFE : F ≤ E := inf_le_left
  have : FiniteDimensional k F :=
    Module.Finite.of_injective (IntermediateField.inclusion hFE).toLinearMap
      (IntermediateField.inclusion_injective hFE)
  have : Algebra.IsSeparable k F := (le_separableClosure_iff k Ω F).mp inf_le_right
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, Edge.Gen.mark F.val,
    fun σ e => hET (fixes_of_sep E σ ((F.mem_fixingSubgroup_iff σ).mpr fun x hx => ?_))⟩
  rw [Edge.Gen.gen_mark] at e
  exact DFunLike.congr_fun (Edge.Gen.mark_injective e) (⟨x, hx⟩ : F)

universe v
variable {D : Type v} [AddCommGroup D] (act : Gal(Ω/k) →* AddMonoid.End D)

/-- OpenAI's `Edge.exists_tuple`, with separable charts. -/
lemma exists_tuple_sep (h : ∀ x, IsLocallyConstant (fun σ => act σ x))
    (p : (Edge.site k).pt) (x : D) :
    ∃ (U : (Edge.site k).Obj) (u : (Edge.site k).ptOver U p)
      (s : (Edge.site k).Fam (fun _ => D) U),
      Edge.Tuple (fun σ => act σ) (fun _ => .refl _) s ∧ s p u = x := by
  obtain ⟨T, o, m, hT⟩ := (IsLocallyConstant.iff_exists_open _).mp (h x) 1
  obtain ⟨F, _, _, _, _, u, hfix⟩ := krull_chart_sep (Ω := Ω) (o.mem_nhds m)
  have heq (σ τ : Gal(Ω/k)) (e : (Edge.gen σ).on u = (Edge.gen τ).on u) :
      act σ x = act τ x := by
    have hm := hT _ (hfix (τ⁻¹ * σ) (by
      rw [Edge.gen_mul, Site.Gen.comp_on, e, ← Site.Gen.comp_on, ← Edge.gen_mul,
        inv_mul_cancel, Edge.gen_one, Site.Gen.id_on]))
    rw [← mul_inv_cancel_left τ σ, map_mul]
    change act τ (act _ _) = _
    rw [hm, map_one]
    rfl
  let U := Edge.Gen.chart k F
  have ex (q) (v : (Edge.site k).ptOver U q) :
      ∃ σ : Gal(Ω/k), (Edge.path Ω q).on ((Edge.gen σ).on u) = v := by
    obtain ⟨w, rfl⟩ := Edge.path_surj (Ω := Ω) v
    obtain ⟨σ, rfl⟩ := Edge.Gen.transitive u w
    exact ⟨σ, rfl⟩
  let s := fun q v => act (ex q v).choose x
  have along (q σ) : s q ((Edge.path Ω q).on ((Edge.gen σ).on u)) = act σ x :=
    heq _ _ ((Edge.all_iso (Edge.path Ω q) U).injective (ex q _).choose_spec)
  have self (σ) : s (Edge.pt k Ω) ((Edge.gen σ).on u) = act σ x := by
    have := along (Edge.pt k Ω) σ
    rw [Edge.path_self, Site.Gen.id_on] at this
    exact this
  refine ⟨U, (Edge.path Ω p).on ((Edge.gen 1).on u), s, ⟨?_, ?_⟩,
    (along p 1).trans (by rw [map_one]; rfl)⟩
  · intro σ v
    obtain ⟨τ, rfl⟩ := Edge.Gen.transitive u v
    rw [← Site.Gen.comp_on, ← Edge.gen_mul, self, self, map_mul]
    rfl
  · intro q v
    obtain ⟨σ, rfl⟩ := Edge.Gen.transitive u v
    rw [along, self]
    rfl

/-- The sheaf structure on the constant family `D` whose good sections are the equivariant tuples. -/
def sheets (h : ∀ x, IsLocallyConstant (fun σ => act σ x)) :
    Sheets (S := Edge.site k) (fun _ => D) where
  Good := Edge.Tuple (Ω := Ω) (fun σ => act σ) (fun _ => .refl _)
  res i _ hs := hs.res i
  locality := Edge.Tuple.locality
  exists_good := exists_tuple_sep act h _
  local_eq := Edge.Gen.local_eq

lemma sheets_additive (h : ∀ x, IsLocallyConstant (fun σ => act σ x)) :
    (sheets act h).Additive := by
  refine ⟨fun _ => ⟨fun _ _ => (map_zero _).symm, fun _ _ => rfl⟩,
    fun _ _ _ hs ht => ⟨?_, ?_⟩, fun _ _ hs => ⟨?_, ?_⟩⟩
  · exact fun σ _ => by rw [Edge.Tuple.moves hs, Edge.Tuple.moves ht, map_add]
  · exact fun _ _ => by rw [Edge.Tuple.along hs, Edge.Tuple.along ht]; rfl
  · exact fun σ _ => by rw [Edge.Tuple.moves hs, map_neg]
  · exact fun _ _ => by rw [Edge.Tuple.along hs]; rfl

/-- The abelian sheaf realizing a discrete continuous `Gal(Ω/k)`-module, any characteristic. -/
def realizeSh (h : ∀ x, IsLocallyConstant (fun σ => act σ x)) : AbSh.{1, v} (Edge.site k) :=
  ⟨fun _ => .of D, sheets act h, sheets_additive act h⟩

/-- Its stalk at `pt k Ω` is `D` (definitionally) and the Galois action there is `act`. -/
theorem realizeSh_act (h : ∀ x, IsLocallyConstant (fun σ => act σ x)) (σ : Gal(Ω/k)) (x : D) :
    (Edge.gen σ).act (realizeSh act h).sheets x = act σ x := by
  change (Edge.gen σ).act (sheets act h) x = act σ x
  obtain ⟨U, u, s, hs, e⟩ := (sheets act h).exists_good (p := Edge.pt k Ω) x
  subst x
  exact ((Edge.gen σ).act_good hs u).trans (Edge.Tuple.moves hs σ u)

/-- Essential surjectivity of the stalk at `pt k Ω`, any characteristic (OpenAI's `Edge.realize` without
`[CharZero k]`). -/
theorem realize_sep (h : ∀ x, IsLocallyConstant (fun σ => act σ x)) :
    ∃ (M : AbSh.{1, v} (Edge.site k)) (e : M.stalk (Edge.pt k Ω) ≃+ D),
      ∀ σ x, e ((Edge.gen σ).act M.sheets x) = act σ (e x) :=
  ⟨realizeSh act h, .refl _, realizeSh_act act h⟩

end FFBSDGal

#print axioms FFBSDGal.fixes_of_sep
#print axioms FFBSDGal.krull_chart_sep
#print axioms FFBSDGal.realize_sep
