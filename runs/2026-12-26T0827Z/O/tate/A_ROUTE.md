# O176 TateDivisorsSurface, blind reader A: route to a closure from OpenAI's frozen theorems (run 2026-12-26T0827Z)

Unchecked prose: a plan, sized against Mathlib at the pin (d13f23b7) with `mathlib_concept.py`. Nothing here is compiled.

## Why reader A is next

The verdict needs two independent blind readings closed (PROMPT instruction 11, item 2). Reader B is closed at every
universe (`UnivTateBClaims`, this run). Reader C is a reader defect (FALSE AS STATED, refuted in Lean,
`runs/2026-12-23T0827Z/O/tate/referee/CRefute.lean`). Reader A (`runs/2026-12-23T0627Z/O/tate/A/reading.lean`) is
FAITHFUL WITH GAPS (referee), the one gap the hypothesis `KummerEpi k ℓ` (a `Prop` about `k` and `ℓ` only).

## Strategy: reader A from reader B, not from OpenAI directly

Reader B's claims are proved (from OpenAI's frozen theorems). Reader A's objects differ from reader B's only in the
site: A computes `Hⁿ(U, F) := Extⁿ(ℤ[h_U]^sh, F)` on the BIG étale site `Over (Spec k)` with values
`AddCommGrpCat.{u+1}`; B uses `Sheaf.H` on the small étale site of each scheme. So close A by transport: build
`Φ : Pic_A X ≃+ Pic_B X`, `Ψ : H2Zl_A ≃ₗ[ℤ_ℓ] Tl_B`, `β = id` with `Ψ ∘ cl_A = cl_B ∘ Φ` and `Ψ ∘ gal_A σ = gal_B σ ∘ Ψ`,
then apply the general transport (`TateClaimTransportPi`, or a variant for A's form: surjective onto the invariant
submodule, which follows from B's `range = invariants`). Reader B's surface hypotheses imply A's
(`IsSmoothProjectiveSurface`: smooth of relative dimension 2, proper, closed immersion into `ℙᴺ_k`, nonempty) or the
reverse must be checked first: **piece (a0)**, compare `ReaderTateA.IsSmoothProjectiveSurface f` with reader B's
hypotheses (B's `IsProjectiveOver f` and relative dimension 2; `TateBProj`, `TateBDim` already relate B's to OpenAI's).

## Pieces

| | piece | Mathlib at the pin | status |
|---|---|---|---|
| a0 | A's surface hypotheses give B's (or OpenAI's) | `TateBProj.projective_of`, `TateBDim.krullDim_le` (ours) | open, likely short |
| a1 | slice: sheaves on `(Over (Spec k))/U` vs `Over U` with `etaleTopology.over` | `Over.iteratedSliceEquiv`, `Sites/Over.lean` (`Over.forget` continuous, cocontinuous, locally cover dense) | open |
| a2 | `Ext(ℤ[h_U]^sh, F) ≅ Ext(ℤ, F∣_U)` on the slice | `Adjunction.extEquiv` (exact `F ⊣ G` between abelian categories, `Ext/MapAdjunction.lean`): needs `j_! ⊣ j^*` both exact and `j_!(ℤ) ≅ ℤ[h_U]^sh` | open, the main piece |
| a3 | big site `Over U` vs small site `U.Etale`: `Ext_big(ℤ, F) ≅ Ext_small(ℤ, u^*F)` | `Adjunction.extEquiv` again for `u^s ⊣ u^*`; `Functor.sheafPullback` preserves finite limits when `RepresentablyFlat` (`Sites/Pullback.lean:120`); inclusion of the small site preserves fibre products of étale maps | open |
| a4 | values: `AddCommGrpCat.{u+1}` (A) vs B's universes | ours: `UnivSubUlift.extEquivUl` (sheaf `Ext` independent of the value universe), `UnivEtaleSheaf.extEquivLift` | tool exists |
| a5 | `𝔾_m`, `μ_{ℓⁿ}`, the Kummer sequence and its class under a3∘a2 | `Ext.mapExactFunctor_extClass` (`Ext/Map.lean:230`); ours: `UnivGmLift` (sheafified presheaves along restriction to a dense subsite) | open, method known |
| a6 | naturality in `U` (A's `pull` vs B's `pullH`) and the Galois action (A's `galAut` vs B's `conj`) | ours: `UnivPullHLift`, `UnivTateBIsoH` patterns | open, method known |
| a7 | the transport and A's claim form (surjective onto invariants) | ours: `TateClaimTransportPi`, `UnivTateBTransport.bc_comm` | tool exists |
| a8 | `KummerEpi k ℓ` | A assumes it; B proves the small-site analogue (`epi_nsmul`); not needed for the closure (a hypothesis of A's claim) | none |

## First step for the next run on reader A

(a0), then (a2) over VARIABLE sites (a general lemma: for a site `(C, J)` and `U : C`, `Ext(ℤ[h_U]^sh, F) ≅
Ext(ℤ, F∣_{J.over U})`), stated and proved without reader A's objects, then instantiated (run 0627Z's and this run's
notes: general lemmas over variables, one theorem per concrete object).
