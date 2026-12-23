import Closure.ShaDecA

/-!
# O176 ShaFiniteness: the named bridge `LocalInj` reduced to three statements about points (run 2026-12-23T0227Z)

Piece (T4) of `runs/2026-12-23T0027Z/README.md`, in reader A's terms (`Closure.ShaDecA`; `ι = emb K : ℚ̄ → K̄`,
`Gal(K̄/K)` acting on `E(K̄)` by `galAct`). `LocalInj K` (a global cocycle whose restriction is a coboundary in
`E(K̄)` is one in `E(ℚ̄)` on the decomposition group) follows, Mathlib only, from:

* `OrbitTors K` (pure algebra, true for every field): a point `P ∈ E(K̄)` all of whose differences `σP - P` are
  algebraic (in `ι E(ℚ̄)`) has a multiple `n • P`, `n ≥ 1`, in `E(K) + ι E(ℚ̄)` (`E(K)` = the `G_K`-fixed points);
* `DivMod K` (the local content: density of algebraic points and openness of `n • E(K)`): every `Q ∈ E(K)` is
  `n • Q' + ι m` with `Q' ∈ E(K)`, for every `n ≥ 1`;
* `DivAlg K` (pure algebra): a point `R ∈ E(K̄)` with a multiple `n • R`, `n ≥ 1`, in `ι E(ℚ̄)` is itself in
  `ι E(ℚ̄)` (`ι ℚ̄` is algebraically closed in `K̄`).

`localInj_of` is the reduction. So the one judgment link left behind each ShaFiniteness reading
(`Closure.ShaTransA`) is now three named statements, two of them algebraic and field-independent.
-/

namespace ReaderShaA
open WeierstrassCurve
open scoped Classical
noncomputable section

variable (K : Type) [Field K] [Algebra ℚ K]

/-- `ι_* : E(ℚ̄) → E(K̄)`. -/
abbrev ιP (W : WeierstrassCurve ℚ) : Pts W (AlgebraicClosure ℚ) →+ Pts W (AlgebraicClosure K) :=
  Affine.Point.map (W' := W.toAffine) (emb K)

/-- `P` is `G_K`-fixed (a point of `E(K)`). -/
def Fixed (W : WeierstrassCurve ℚ) (P : Pts W (AlgebraicClosure K)) : Prop :=
  ∀ σ : Field.absoluteGaloisGroup K, galAct W K σ P = P

/-- **(R1)** torsion of the cokernel. -/
def OrbitTors : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∀ P : Pts W (AlgebraicClosure K),
    (∀ σ, ∃ m, galAct W K σ P - P = ιP K W m) →
      ∃ n : ℕ, 0 < n ∧ ∃ Q, Fixed K W Q ∧ ∃ m, n • P = Q + ιP K W m

/-- **(R2)** local divisibility modulo algebraic points. -/
def DivMod : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∀ n : ℕ, 0 < n → ∀ Q : Pts W (AlgebraicClosure K), Fixed K W Q →
    ∃ Q', Fixed K W Q' ∧ ∃ m, Q = n • Q' + ιP K W m

/-- **(R3)** division points of algebraic points are algebraic. -/
def DivAlg : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∀ n : ℕ, 0 < n → ∀ R : Pts W (AlgebraicClosure K),
    (∃ m, n • R = ιP K W m) → ∃ m, R = ιP K W m

lemma ιP_injective (W : WeierstrassCurve ℚ) : Function.Injective (ιP K W) :=
  Affine.Point.map_injective (emb K)

/-- **The reduction**: `(R1) ∧ (R2) ∧ (R3) → LocalInj K`. -/
theorem localInj_of (h1 : OrbitTors K) (h2 : DivMod K) (h3 : DivAlg K) : LocalInj K := by
  intro W hW f _ hcob
  obtain ⟨P, hP⟩ := hcob
  have hdiff : ∀ σ, ∃ m, galAct W K σ P - P = ιP K W m := fun σ => ⟨f (res K σ), (hP σ).symm⟩
  obtain ⟨n, hn, Q, hQ, m, hm⟩ := h1 W hW P hdiff
  obtain ⟨Q', hQ', m', hm'⟩ := h2 W hW n hn Q hQ
  have hdiv : n • (P - Q') = ιP K W (m' + m) := by
    rw [smul_sub, hm, hm', map_add]; abel
  obtain ⟨m'', hm''⟩ := h3 W hW n hn (P - Q') ⟨_, hdiv⟩
  refine ⟨m'', fun σ => ιP_injective K W ?_⟩
  have hPe : P = Q' + ιP K W m'' := by rw [← hm'']; abel
  show Affine.Point.map (emb K) (f (res K σ)) = ιP K W (galAct W ℚ (res K σ) m'' - m'')
  have h0 : Affine.Point.map (emb K) (f (res K σ)) = galAct W K σ P - P := hP σ
  rw [h0, map_sub, map_emb_galAct, hPe, map_add, hQ' σ]
  abel

/-! ## (R1) proved: the cokernel is torsion, for every field -/

lemma galAct_mulK (W : WeierstrassCurve ℚ) (σ τ : Field.absoluteGaloisGroup K) (P : Pts W (AlgebraicClosure K)) :
    galAct W K (σ * τ) P = galAct W K σ (galAct W K τ P) := by
  simp only [galAct]
  rw [Affine.Point.map_map]
  congr 1

lemma galAct_oneK (W : WeierstrassCurve ℚ) (P : Pts W (AlgebraicClosure K)) :
    galAct W K 1 P = P := by
  simp only [galAct]
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rfl

/-- The `G_K`-orbit of a point of `E(K̄)` is finite (its coordinates are roots of their minimal polynomials). -/
lemma orbit_finite (W : WeierstrassCurve ℚ) (P : Pts W (AlgebraicClosure K)) :
    (Set.range fun σ : Field.absoluteGaloisGroup K => galAct W K σ P).Finite := by
  rcases P with _ | ⟨x, y, h⟩
  · refine (Set.finite_singleton 0).subset ?_
    rintro _ ⟨σ, rfl⟩
    rfl
  · let F : AlgebraicClosure K × AlgebraicClosure K → Pts W (AlgebraicClosure K) := fun ab =>
      if hab : (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular ab.1 ab.2 then
        Affine.Point.some ab.1 ab.2 hab else 0
    have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    refine (((minpoly K x).rootSet_finite (AlgebraicClosure K)).prod
      ((minpoly K y).rootSet_finite (AlgebraicClosure K))).image F |>.subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨(galEquiv σ x, galEquiv σ y), ⟨?_, ?_⟩, ?_⟩
    · rw [Polynomial.mem_rootSet]
      exact ⟨minpoly.ne_zero hx, by rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]⟩
    · rw [Polynomial.mem_rootSet]
      exact ⟨minpoly.ne_zero hy, by rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]⟩
    · have hns := (W.toAffine.baseChange_nonsingular
        (RingHom.toRatAlgHom (galEquiv σ).toRingEquiv.toRingHom).injective x y).mpr h
      simp only [F, galAct, Affine.Point.map_some]
      rw [dif_pos (show (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular (galEquiv σ x) (galEquiv σ y)
        from hns)]
      rfl

/-- **(R1) holds over every field.** -/
theorem orbitTors : OrbitTors K := by
  intro W _ P hdiff
  set O := Set.range fun σ : Field.absoluteGaloisGroup K => galAct W K σ P
  have hO := orbit_finite K W P
  set s := hO.toFinset
  have hmem : ∀ X, X ∈ s ↔ ∃ σ, galAct W K σ P = X := fun X => by simp [s]
  have hPs : P ∈ s := (hmem P).2 ⟨1, galAct_oneK K W P⟩
  have hg : ∀ X ∈ s, ∃ m, X - P = ιP K W m := fun X hX => by
    obtain ⟨σ, rfl⟩ := (hmem X).1 hX
    exact hdiff σ
  choose! g hgX using hg
  refine ⟨s.card, Finset.card_pos.2 ⟨P, hPs⟩, ∑ X ∈ s, X, fun σ => ?_, -(∑ X ∈ s, g X), ?_⟩
  · rw [map_sum]
    refine Finset.sum_nbij' (galAct W K σ) (galAct W K σ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨τ, rfl⟩ := (hmem X).1 hX
      exact (hmem _).2 ⟨σ * τ, galAct_mulK K W σ τ P⟩
    · intro X hX
      obtain ⟨τ, rfl⟩ := (hmem X).1 hX
      exact (hmem _).2 ⟨σ⁻¹ * τ, galAct_mulK K W σ⁻¹ τ P⟩
    · intro X _
      rw [← galAct_mulK, inv_mul_cancel, galAct_oneK]
    · intro X _
      rw [← galAct_mulK, mul_inv_cancel, galAct_oneK]
    · intro X _
      rfl
  · have hsum : ∑ X ∈ s, X = s.card • P + ∑ X ∈ s, ιP K W (g X) := by
      rw [← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [← hgX X hX]; abel
    rw [hsum, map_neg, map_sum]; abel

/-- So `LocalInj K` needs only (R2) and (R3). -/
theorem localInj_of' (h2 : DivMod K) (h3 : DivAlg K) : LocalInj K :=
  localInj_of K (orbitTors K) h2 h3

end
end ReaderShaA

#print axioms ReaderShaA.localInj_of
#print axioms ReaderShaA.orbitTors
#print axioms ReaderShaA.localInj_of'
