import Mathlib
import Readings.ShaA

/-!
# O176 ShaFiniteness, reader A: frozen-shape local condition versus the textbook one (run 2026-12-23T0027Z)

Same piece as `Closure.ShaDecB`, for reader A (`runs/2026-12-23T0027Z/O/sha/A/reading.lean`, Opus): reader A's
`Sha W = ker (locResAll W)` uses the textbook local groups `H¹(G_K, E(K̄))`, `K = ℝ, ℚ_[p]`. `ShaDec W` is the set of
classes whose cocycle, restricted to the decomposition group `res K (G_K)`, is a coboundary of a point of `E(ℚ̄)`
(the frozen statement's local condition, in reader A's terms). Proved, Mathlib only: `ShaDec ⊆ Sha`; with the named
bridge `LocalInj K` (OPEN; injectivity of `H¹(G_K, E(ℚ̄)) → H¹(G_K, E(K̄))`) at ℝ and every `ℚ_[p]`, `ShaDec = Sha`.
-/

namespace ReaderShaA
open WeierstrassCurve
open scoped Classical
noncomputable section

variable (W : WeierstrassCurve ℚ) (K : Type) [Field K] [Algebra ℚ K]

/-- The frozen statement's local condition at `K`, on a function `G_ℚ → E(ℚ̄)`. -/
def DecTriv (f : Field.absoluteGaloisGroup ℚ → Pts W (AlgebraicClosure ℚ)) : Prop :=
  ∃ m : Pts W (AlgebraicClosure ℚ), ∀ σ : Field.absoluteGaloisGroup K,
    f (res K σ) = galAct W ℚ (res K σ) m - m

lemma resHom_mem_coboundaries_of_decTriv (f : Field.absoluteGaloisGroup ℚ → Pts W (AlgebraicClosure ℚ))
    (h : DecTriv W K f) : resHom W K f ∈ coboundaries _ _ (galAct W K) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨Affine.Point.map (emb K) m, fun σ => ?_⟩
  show Affine.Point.map (emb K) (f (res K σ)) = _
  rw [hm, map_sub, map_emb_galAct]

/-- **Named bridge (OPEN)**: a global cocycle whose restriction is a coboundary in `E(K̄)` is already one in `E(ℚ̄)` on
the decomposition group. -/
def LocalInj : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∀ f ∈ cocycles _ _ (galAct W ℚ),
    resHom W K f ∈ coboundaries _ _ (galAct W K) → DecTriv W K f

lemma locRes_mk_eq_zero_iff (f : cocycles _ _ (galAct W ℚ)) :
    locRes W K (QuotientAddGroup.mk f) = 0 ↔ resHom W K f.1 ∈ coboundaries _ _ (galAct W K) := by
  rw [locRes, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  rfl

/-- Ш with the frozen statement's local condition, in reader A's terms. -/
def ShaDec : Set (H1Gal W ℚ) :=
  {x | ∃ f : cocycles _ _ (galAct W ℚ), x = QuotientAddGroup.mk f ∧ DecTriv W ℝ f.1 ∧
    ∀ p : Nat.Primes, DecTriv W ℚ_[p] f.1}

lemma shaDec_subset : ShaDec W ⊆ (Sha W : Set (H1Gal W ℚ)) := by
  rintro x ⟨f, rfl, hR, hp⟩
  show locResAll W _ = 0
  simp only [locResAll, AddMonoidHom.prod_apply, AddMonoidHom.pi_apply, Prod.mk_eq_zero]
  refine ⟨(locRes_mk_eq_zero_iff W ℝ f).2 (resHom_mem_coboundaries_of_decTriv W ℝ _ hR), ?_⟩
  funext p
  exact (locRes_mk_eq_zero_iff W ℚ_[p] f).2 (resHom_mem_coboundaries_of_decTriv W ℚ_[p] _ (hp p))

lemma sha_subset (hW : W.IsElliptic) (hR : LocalInj ℝ) (hp : ∀ p : Nat.Primes, LocalInj ℚ_[p]) :
    (Sha W : Set (H1Gal W ℚ)) ⊆ ShaDec W := by
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    have hx' : locResAll W (QuotientAddGroup.mk f) = 0 := hx
    simp only [locResAll, AddMonoidHom.prod_apply, AddMonoidHom.pi_apply, Prod.mk_eq_zero] at hx'
    refine ⟨f, rfl, hR W hW f.1 f.2 ((locRes_mk_eq_zero_iff W ℝ f).1 hx'.1), fun p => ?_⟩
    exact hp p W hW f.1 f.2 ((locRes_mk_eq_zero_iff W ℚ_[p] f).1 (congrFun hx'.2 p))

/-- Reader A's claim from finiteness of the frozen-shape group and the bridge. -/
theorem sha_finite_of_shaDec (hR : LocalInj ℝ) (hp : ∀ p : Nat.Primes, LocalInj ℚ_[p])
    (hD : ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → (ShaDec E).Finite) :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → Finite (Sha E) := fun E hE =>
  ((hD E hE).subset (sha_subset E hE hR hp)).to_subtype

/-- The free direction: the reading gives finiteness of `ShaDec`. -/
theorem shaDec_finite_of_sha (h : ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → Finite (Sha E)) :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → (ShaDec E).Finite := fun E hE =>
  haveI := h E hE
  (Set.toFinite (Sha E : Set (H1Gal E ℚ))).subset (shaDec_subset E)

end
end ReaderShaA

#print axioms ReaderShaA.sha_finite_of_shaDec
#print axioms ReaderShaA.shaDec_finite_of_sha
