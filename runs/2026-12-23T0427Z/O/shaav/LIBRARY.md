# ShaAV: OpenAI's own statement next to the comparator (run 2026-12-23T0427Z)

Printed at the pin on the O-shaav build (ext-build-O-shaav of replay 51209908929, OpenAI 25d68c071), module
`OAI.NumberTheory.ShaAV.Finiteness`, after the three blind readings were committed (68fd78ae). Verbatim `#print` output,
abridged to the definitions on the claim's path.

    def SAV.Theorem1_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (A : SAV.AbVar k), Finite ↥(A.Sha k)
    SAV.main : SAV.Theorem1_2          -- standard axioms (run 2026-12-20T0627Z, shaav_main.txt)
    def SAV.AbVar.Sha (A : SAV.AbVar k) (K) [Field K] [NumberField K] [Algebra k K] : AddSubgroup (A.H1 K) := (A.localization K).ker
    def SAV.AbVar.localization : A.H1 K →+ (v : SAV.Place K) → A.H1 v.Completion := AddMonoidHom.pi fun v => A.res (v.lift k)
    inductive SAV.Place K | infinite : NumberField.InfinitePlace K → SAV.Place K
                          | finite : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → SAV.Place K
    def SAV.Place.Completion : infinite v ↦ v.Completion, finite v ↦ v.adicCompletion K
    def SAV.Place.lift v k : SAV.Lift k K v.Completion := SAV.Lift.of (IsScalarTower.toAlgHom k K v.Completion)
    structure SAV.Lift k K L : base : K →ₐ[k] L, top : AlgebraicClosure K →ₐ[k] AlgebraicClosure L, comm (top ∘ algebraMap = algebraMap ∘ base)
    def SAV.Lift.of f := { base := f, top := ⋯.choose, comm := ⋯ };  SAV.Lift.res f : SAV.GK L →* SAV.GK K := MonoidHom.mk' (fun σ => ⋯.choose) ⋯
    @[reducible] def SAV.AbVar.H1 A K := ↥(A.Z K) ⧸ (A.d K).range
    def SAV.AbVar.Z A K := {z : SAV.GK K → A.Point (AlgebraicClosure K) | IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ + A.act σ (z τ)}
    def SAV.AbVar.d A K := P ↦ ⟨fun σ => A.act σ P - P, ⋯⟩
    def SAV.AbVar.resZ A f := z ↦ ⟨fun σ => A.map f.top (z (f.res σ)), ⋯⟩
    def SAV.AbVar.act A σ := A.map (SAV.galHom k σ);   SAV.galHom k σ := AlgHom.restrictScalars k ↑σ
    @[reducible] def SAV.GK K := Gal(AlgebraicClosure K/K)
    instance SAV.AbVar.instAddCommGroupPoint := Additive.addCommGroup of Hom.commGroup (Over (Spec k), cartesian monoidal, A.group, braided, ⋯)

So the library's Ш has the TEXTBOOK local condition (cocycle restricted along `f.res`, values pushed to `A(k̄_v)` by `A.map f.top`),
at every infinite and every finite place; the frozen comparator `SAV.AbVar.tateShafarevich` (run 2026-12-20T0427Z,
`frozen_shaav_print.txt`) is the decomposition-group form with values in `A(k̄)`, and OpenAI derives it from `SAV.main`
(`shaav_proof_term.txt`: an injection of the comparator group into `A.Sha k`).

Probe (reader B, same build): `def toSAV (A : ReaderShaAVB.AbelianVariety k) : SAV.AbVar k := ⟨A.A⟩` elaborates;
`SAV.AbVar.Point (toSAV k A) R = Additive (ReaderShaAVB.Pts A R) := rfl` and
`SAV.spec k (AlgebraicClosure k) = ReaderShaAVB.basePt k (AlgebraicClosure k) := rfl` hold.
