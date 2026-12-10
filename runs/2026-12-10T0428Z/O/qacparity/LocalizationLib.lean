import Readings.qacparity
import OAI.InformationTheory.QuantumCircuit.Localization

/-!
# Closure, family `qacparity` (O149), run 2026-12-10T0428Z: the three `thm:localization` readings

Imports OpenAI's library module `OAI.InformationTheory.QuantumCircuit.Localization` (not the comparator
challenge, which restates library names) and uses its theorem
`OAI.QAC.localization : OAI.QAC.LocalizationStatement`:
`∀ d s t, 0 ≤ s → s < t → ∃ N₀, ∀ N ≥ N₀, ∀ U, IsCircuit d U → ∀ M D : Count N,
  ‖M.high (N^t) * U * D.zero * star U * M.zero‖ ≤ exp (-(N^s))` (L2 operator norm).
This is not a comparator (frozen) statement: scope document 274 describes it as a supporting estimate
included in the formalization. The closures below are therefore "closed against a library theorem",
which the frozen-statement replay does not certify by itself.

## Bridges (all proved here, no extra hypotheses)
* `bitE : Bool ≃ Fin 2` (copied from `Closure.QACParity`), `basisL N : (Fin N → Bool) ≃ QAC.Word N`.
* `Ψ e`: `Matrix.reindexAlgEquiv` upgraded to a `StarAlgEquiv` (`conjTranspose_reindex`). Since both
  sides are C⋆-algebras under `Matrix.Norms.L2Operator`, `StarAlgEquiv.norm_map` gives
  `‖Ψ e A‖ = ‖A‖` (`norm_Ψ`): the relabelling preserves the L2 operator norm and commutes with `ᴴ`.
* `Ψ_tens`: a tensor product of one-qubit matrices goes to `QAC.tensorMatrix` of the relabelled
  factors (`uE`); `uE` of `|v⟩⟨v|` is `QAC.rankOne` of the relabelled vector.
* `cnt`: the readers' count / product-projection data (support, vectors, normalisation) give a
  library `QAC.Count`; `zero_eq`, `pattern_eq`, `high_eq`: the readers' combinatorial projections
  `[M = 0]`, `[M ≥ r]` map to `Count.zero`, `Count.high` (same expansion over `T ⊆ S`).
* Reflection gates `I - 2A` (any support, empty allowed, so readers B and C's empty-support gates
  `-I` are covered; reader A's nonempty ones a fortiori) map to the library reflection layers
  (`refl_bridge`).
* Circuits: the readers build `(L_d R_d) ⋯ (L_1 R_1) L_0` by left multiplication `L * R * U'`; the
  library's `IsCircuit` builds `V * R * L` by right multiplication. `isCircuit_left`:
  `IsCircuit d V → IsCircuit (d+1) (L * R * V)` (induction on `d`), so the readers' class at depth
  `d` lies in the library class at depth `d` (same depth, same constants).
* Reader C's norm `‖toEuclideanCLM M‖` is the L2 operator norm by `Matrix.cstar_norm_def` (rfl).

Quantifier order matches in all three readings: `∃ N₀` after `d, s, t`, before `N, U, M, D`.
No reading is stronger than the library statement.
-/

namespace QACParityClosure

open OAI

noncomputable section

open scoped Matrix.Norms.L2Operator

/-! ## Bits and basis relabelling (copied from `Closure.QACParity`) -/

/-- `Bool ≃ Fin 2`, `true ↦ 1`. -/
def bitE : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- A one-qubit matrix transported to `Fin 2`. -/
def uE (u : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.reindex bitE bitE u

lemma uE_apply (u : Matrix Bool Bool ℂ) (a b : Bool) : uE u (bitE a) (bitE b) = u a b := by
  simp [uE]

lemma uE_alg (u : Matrix Bool Bool ℂ) : uE u = Matrix.reindexAlgEquiv ℂ ℂ bitE u := by
  rw [uE, Matrix.reindexAlgEquiv_apply]

lemma uE_mem (u : Matrix Bool Bool ℂ) (hu : u ∈ Matrix.unitaryGroup Bool ℂ) :
    uE u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
  have h1 : star (uE u) = Matrix.reindexAlgEquiv ℂ ℂ bitE (star u) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, uE,
      Matrix.conjTranspose_reindex, Matrix.reindexAlgEquiv_apply]
  rw [h1, uE_alg, ← map_mul, hu, map_one]

lemma uE_one : uE 1 = 1 := by rw [uE_alg, map_one]

lemma uE_sub (u w : Matrix Bool Bool ℂ) : uE (u - w) = uE u - uE w := by
  rw [uE_alg, uE_alg, uE_alg, map_sub]

/-- The rank-one matrix `|v⟩⟨v|` (all three readers' definitions unfold to this). -/
def rk (v : Bool → ℂ) : Matrix Bool Bool ℂ := Matrix.of fun a b => v a * star (v b)

lemma uE_rk (v : Bool → ℂ) : uE (rk v) = QAC.rankOne (fun b => v (bitE.symm b)) := by
  ext a b
  simp [uE, rk, QAC.rankOne]

variable {N : ℕ}

/-- Relabelling of computational basis states. -/
def basisL (N : ℕ) : (Fin N → Bool) ≃ QAC.Word N where
  toFun y i := bitE (y i)
  invFun w i := bitE.symm (w i)
  left_inv y := by funext i; simp
  right_inv w := by funext i; simp

/-! ## The relabelling as a star algebra isomorphism; it preserves the L2 operator norm -/

/-- `Matrix.reindexAlgEquiv` as a star algebra equivalence. -/
def Ψ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) :
    Matrix α α ℂ ≃⋆ₐ[ℂ] Matrix β β ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) (fun A => by
    rw [Matrix.reindexAlgEquiv_apply, Matrix.reindexAlgEquiv_apply, Matrix.star_eq_conjTranspose,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex])

lemma Ψ_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (A : Matrix α α ℂ) (i j : α) : Ψ e A (e i) (e j) = A i j := by
  show Matrix.reindexAlgEquiv ℂ ℂ e A (e i) (e j) = A i j
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The relabelling preserves the L2 operator norm (star algebra isomorphism of C⋆-algebras). -/
lemma norm_Ψ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (A : Matrix α α ℂ) : ‖Ψ e A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (Ψ e) A

/-- Tensor product of one-qubit matrices over the qubits `Fin N` (readers A, B, C all unfold to it). -/
def tens (m : Fin N → Matrix Bool Bool ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun x y => ∏ q, m q (x q) (y q)

lemma Ψ_tens (m : Fin N → Matrix Bool Bool ℂ) :
    Ψ (basisL N) (tens m) = QAC.tensorMatrix (fun q => uE (m q)) := by
  ext i j
  obtain ⟨y, rfl⟩ := (basisL N).surjective i
  obtain ⟨z, rfl⟩ := (basisL N).surjective j
  rw [Ψ_apply]
  simp only [tens, QAC.tensorMatrix, Matrix.of_apply]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  exact (uE_apply (m q) (y q) (z q)).symm

/-! ## Counts and their projections -/

/-- A reader's count data as a library `Count`. -/
def cnt (S : Finset (Fin N)) (v : Fin N → Bool → ℂ)
    (h : ∀ i ∈ S, ∑ b, Complex.normSq (v i b) = 1) : QAC.Count N where
  support := S
  vector i b := v i (bitE.symm b)
  normalized i hi := by
    rw [← h i hi]
    exact Equiv.sum_comp bitE.symm (fun b => Complex.normSq (v i b))

lemma zero_eq (S : Finset (Fin N)) (v : Fin N → Bool → ℂ)
    (h : ∀ i ∈ S, ∑ b, Complex.normSq (v i b) = 1) :
    Ψ (basisL N) (tens fun q => if q ∈ S then rk (v q) else 1) = (cnt S v h).zero := by
  rw [Ψ_tens, QAC.Count.zero]
  congr 1
  funext q
  simp only [cnt]
  by_cases hq : q ∈ S <;> simp [hq, uE_rk, uE_one]

lemma pattern_eq (S : Finset (Fin N)) (v : Fin N → Bool → ℂ)
    (h : ∀ i ∈ S, ∑ b, Complex.normSq (v i b) = 1) (T : Finset (Fin N)) :
    Ψ (basisL N) (tens fun q => if q ∈ S then (if q ∈ T then 1 - rk (v q) else rk (v q)) else 1)
      = (cnt S v h).pattern T := by
  rw [Ψ_tens, QAC.Count.pattern]
  congr 1
  funext q
  simp only [cnt]
  by_cases hq : q ∈ S <;> by_cases hqT : q ∈ T <;> simp [hq, hqT, uE_sub, uE_rk, uE_one]

lemma high_eq (S : Finset (Fin N)) (v : Fin N → Bool → ℂ)
    (h : ∀ i ∈ S, ∑ b, Complex.normSq (v i b) = 1) (r : ℝ)
    (f : Finset (Fin N) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hf : ∀ T ⊆ S, f T =
      tens fun q => if q ∈ S then (if q ∈ T then 1 - rk (v q) else rk (v q)) else 1) :
    Ψ (basisL N) (∑ T ∈ S.powerset.filter (fun T => r ≤ (T.card : ℝ)), f T) =
      (cnt S v h).high r := by
  rw [map_sum, QAC.Count.high, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  split_ifs
  · rw [hf T (Finset.mem_powerset.mp hT), pattern_eq]
  · rfl

/-- The readers' sector form (`T`, then `S \ T`, then identity) is the library's pattern form on `T ⊆ S`. -/
lemma sector_form (S T : Finset (Fin N)) (v : Fin N → Bool → ℂ) (hT : T ⊆ S) :
    (tens fun q => if q ∈ T then 1 - rk (v q) else if q ∈ S then rk (v q) else 1) =
      tens fun q => if q ∈ S then (if q ∈ T then 1 - rk (v q) else rk (v q)) else 1 := by
  congr 1
  funext q
  by_cases hq : q ∈ T
  · simp [hq, hT hq]
  · simp [hq]

/-! ## Reflection layers and circuits -/

lemma refl_bridge {ι : Type} (l : List ι) (op : ι → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (toC : ι → QAC.Count N)
    (hop : ∀ g, Ψ (basisL N) (op g) = 1 - (2 : ℂ) • (toC g).zero)
    (hd : l.Pairwise fun g h => Disjoint (toC g).support (toC h).support) :
    ∃ R : QAC.ReflectionLayer N, QAC.reflectionMatrix R = Ψ (basisL N) (l.map op).prod := by
  refine ⟨⟨l.map toC, List.pairwise_map.mpr hd⟩, ?_⟩
  rw [QAC.reflectionMatrix, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left (fun g _ => ?_)
  simp only [Function.comp_apply, hop]

lemma local_bridge (u : Fin N → Matrix Bool Bool ℂ) (hu : ∀ q, u q ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ L : QAC.LocalLayer N, QAC.localMatrix L = Ψ (basisL N) (tens u) := by
  refine ⟨fun q => ⟨uE (u q), uE_mem (u q) (hu q)⟩, ?_⟩
  rw [Ψ_tens]
  rfl

/-- Left extension of the library normal form: `IsCircuit d V → IsCircuit (d+1) (L R V)`. -/
lemma isCircuit_left : ∀ (d : ℕ) (V : QAC.Operator N), QAC.IsCircuit d V →
    ∀ (L : QAC.LocalLayer N) (R : QAC.ReflectionLayer N),
      QAC.IsCircuit (d + 1) (QAC.localMatrix L * QAC.reflectionMatrix R * V)
  | 0, V, hV, L, R => by
    obtain ⟨L0, rfl⟩ := hV
    exact ⟨QAC.localMatrix L, R, L0, ⟨L, rfl⟩, rfl⟩
  | d + 1, V, hV, L, R => by
    obtain ⟨V', R', L', hV', rfl⟩ := hV
    refine ⟨QAC.localMatrix L * QAC.reflectionMatrix R * V', R', L',
      isCircuit_left d V' hV' L R, ?_⟩
    simp only [mul_assoc]

/-- A reader-side circuit step `L * R * U'` with `L`, `R` bridged. -/
lemma isCircuit_step {d : ℕ} {U' L R : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hU' : QAC.IsCircuit d (Ψ (basisL N) U'))
    (hL : ∃ L' : QAC.LocalLayer N, QAC.localMatrix L' = Ψ (basisL N) L)
    (hR : ∃ R' : QAC.ReflectionLayer N, QAC.reflectionMatrix R' = Ψ (basisL N) R) :
    QAC.IsCircuit (d + 1) (Ψ (basisL N) (L * R * U')) := by
  obtain ⟨L', hL'⟩ := hL
  obtain ⟨R', hR'⟩ := hR
  rw [map_mul, map_mul, ← hL', ← hR']
  exact isCircuit_left d _ hU' L' R'

lemma isCircuit_zero {U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hL : ∃ L' : QAC.LocalLayer N, QAC.localMatrix L' = Ψ (basisL N) U) :
    QAC.IsCircuit 0 (Ψ (basisL N) U) := by
  obtain ⟨L', hL'⟩ := hL
  exact ⟨L', hL'.symm⟩

/-! ## The transfer of `QAC.localization` -/

lemma main_bound (d : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      QAC.IsCircuit d (Ψ (basisL N) U) → ∀ M D : QAC.Count N,
      ∀ X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
        Ψ (basisL N) X = M.high ((N : ℝ) ^ t) * Ψ (basisL N) U * D.zero *
          star (Ψ (basisL N) U) * M.zero →
        ‖X‖ ≤ Real.exp (-((N : ℝ) ^ s)) := by
  obtain ⟨N₀, h⟩ := QAC.localization d s t hs hst
  refine ⟨N₀, fun N hN U hU M D X hX => ?_⟩
  rw [← norm_Ψ (basisL N) X, hX]
  exact h N hN _ hU M D

lemma conj_eq (U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (P Q R : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Ψ (basisL N) (P * U * Q * U.conjTranspose * R) =
      Ψ (basisL N) P * Ψ (basisL N) U * Ψ (basisL N) Q * star (Ψ (basisL N) U) * Ψ (basisL N) R := by
  rw [map_mul, map_mul, map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star]

/-! ## Reader B -/

lemma B_tens (m : Fin N → Matrix Bool Bool ℂ) : ReaderB.tensorOp m = tens m := rfl

lemma B_ketbra (v : Bool → ℂ) : ReaderB.ketbra v = rk v := rfl

lemma B_zero (M : ReaderB.RefData N) :
    Ψ (basisL N) M.zeroProj = (cnt M.S M.v M.unit).zero := by
  have hf : M.S.powerset.filter (fun T => T.card = 0) = {∅} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
  rw [← zero_eq]
  unfold ReaderB.RefData.zeroProj ReaderB.RefData.specProj
  rw [Finset.filter_congr_decidable, hf, Finset.sum_singleton]
  congr 1

lemma B_high (M : ReaderB.RefData N) (r : ℝ) :
    Ψ (basisL N) (M.geProj r) = (cnt M.S M.v M.unit).high r := by
  unfold ReaderB.RefData.geProj ReaderB.RefData.specProj
  rw [Finset.filter_congr_decidable]
  refine high_eq M.S M.v M.unit r _ (fun T hT => ?_)
  rw [B_tens, ← sector_form _ _ _ hT]
  congr 1

lemma B_refl (A : ReaderB.RefData N) :
    Ψ (basisL N) A.refl = 1 - (2 : ℂ) • (cnt A.S A.v A.unit).zero := by
  rw [ReaderB.RefData.refl, map_sub, map_smul, map_one, ← zero_eq]
  rfl

lemma B_circuit {d : ℕ} {U : ReaderB.Op N} (hU : ReaderB.InUd N d U) :
    QAC.IsCircuit d (Ψ (basisL N) U) := by
  induction hU with
  | zero u hu => exact isCircuit_zero (local_bridge u hu)
  | succ h u hu R hR ih =>
    exact isCircuit_step ih (local_bridge u hu)
      (refl_bridge R ReaderB.RefData.refl (fun A => cnt A.S A.v A.unit) B_refl hR)

theorem closure_B_readingLocalization_lib : type_of% @ReaderB.readingLocalization := by
  intro d s t hs hst
  obtain ⟨N₀, h⟩ := main_bound d s t hs hst
  refine ⟨N₀, fun N hN U hU M D => ?_⟩
  refine h N hN U (B_circuit hU) (cnt M.S M.v M.unit) (cnt D.S D.v D.unit) _ ?_
  rw [conj_eq U, B_high, B_zero, B_zero]

/-! ## Reader A -/

section ReaderA

open ReaderA.Localization

lemma A_tens (m : Fin N → Matrix Bool Bool ℂ) : ReaderA.prodOp m = tens m := rfl

lemma A_rk (v : Bool → ℂ) : ReaderA.Localization.rankOne v = rk v := rfl

/-- Reader A's count as a library count. -/
def A_cnt (M : ReaderA.Localization.Count N) : QAC.Count N := cnt M.S M.v M.unit

lemma A_zero (M : ReaderA.Localization.Count N) : Ψ (basisL N) M.zeroProj = (A_cnt M).zero := by
  refine (congrArg (Ψ (basisL N)) ?_).trans (zero_eq M.S M.v M.unit)
  unfold ReaderA.Localization.Count.zeroProj ReaderA.Localization.Count.sector
  rw [A_tens]
  congr 1

lemma A_high (M : ReaderA.Localization.Count N) (r : ℝ) :
    Ψ (basisL N) (M.geProj r) = (A_cnt M).high r := by
  unfold ReaderA.Localization.Count.geProj
  refine high_eq M.S M.v M.unit r _ (fun T hT => ?_)
  rw [← sector_form _ _ _ hT]
  rfl

lemma A_reflop (g : ReflGate N) :
    Ψ (basisL N) g.op = 1 - (2 : ℂ) • (cnt g.G g.w g.unit).zero := by
  rw [ReflGate.op, map_sub, map_smul, map_one]
  exact congrArg (fun X => 1 - (2 : ℂ) • X) (zero_eq g.G g.w g.unit)

lemma A_local {L : ReaderA.Op (Fin N)} (hL : IsLocalLayer L) :
    ∃ L' : QAC.LocalLayer N, QAC.localMatrix L' = Ψ (basisL N) L := by
  obtain ⟨u, hu, rfl⟩ := hL
  exact local_bridge u hu

lemma A_refl {R : ReaderA.Op (Fin N)} (hR : IsReflLayer R) :
    ∃ R' : QAC.ReflectionLayer N, QAC.reflectionMatrix R' = Ψ (basisL N) R := by
  obtain ⟨gs, hd, rfl⟩ := hR
  exact refl_bridge gs ReflGate.op (fun g => cnt g.G g.w g.unit) A_reflop hd

lemma A_normalForm (L R : ℕ → ReaderA.Op (Fin N)) (hL : ∀ j, IsLocalLayer (L j))
    (hR : ∀ j, IsReflLayer (R j)) : ∀ j, QAC.IsCircuit j (Ψ (basisL N) (normalForm L R j))
  | 0 => isCircuit_zero (A_local (hL 0))
  | j + 1 => isCircuit_step (A_normalForm L R hL hR j) (A_local (hL (j + 1))) (A_refl (hR (j + 1)))

lemma A_circuit {d : ℕ} {U : ReaderA.Op (Fin N)} (hU : U ∈ classU d N) :
    QAC.IsCircuit d (Ψ (basisL N) U) := by
  obtain ⟨L, R, hL, hR, rfl⟩ := hU
  exact A_normalForm L R hL hR d

theorem closure_A_reading_localization_lib :
    type_of% @ReaderA.Localization.reading_localization := by
  intro d s t hs hst
  obtain ⟨N₀, h⟩ := main_bound d s t hs hst
  refine ⟨N₀, fun N hN U hU M D => ?_⟩
  refine h N hN U (A_circuit hU) (A_cnt M) (A_cnt D) _ ?_
  rw [conj_eq U, A_high, A_zero, A_zero]

end ReaderA

/-! ## Reader C -/

section ReaderC

open ReaderC.QACParity ReaderC.QACParity.Localization

lemma C_prodMat (m : Fin N → Matrix Bool Bool ℂ) : prodMat m = tens m := rfl

lemma C_rk (v : Bool → ℂ) : ReaderC.QACParity.rankOne v = rk v := rfl

lemma C_tensorOn (S : Finset (Fin N)) (f : Fin N → Matrix Bool Bool ℂ) :
    tensorOn S f = tens (fun k => if k ∈ S then f k else 1) := by
  ext x y
  simp only [tensorOn, tens, Matrix.of_apply]
  have h1 : ∀ k, (if k ∈ S then f k else 1) (x k) (y k) =
      if k ∈ S then f k (x k) (y k) else (if x k = y k then 1 else 0) := by
    intro k
    split_ifs <;> simp_all [Matrix.one_apply]
  simp only [h1]
  rw [Finset.prod_ite, Finset.prod_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]
  congr 1
  congr 1
  apply propext
  simp

/-- Reader C's count as a library count. -/
def C_cnt (M : ReaderC.QACParity.Localization.Count N) : QAC.Count N := cnt M.S M.v M.unit

lemma C_zero (M : ReaderC.QACParity.Localization.Count N) :
    Ψ (basisL N) (countEq0 M) = (C_cnt M).zero := by
  rw [C_cnt, ← zero_eq, countEq0, C_tensorOn]
  rfl

lemma C_high (M : ReaderC.QACParity.Localization.Count N) (r : ℝ) :
    Ψ (basisL N) (countGE M r) = (C_cnt M).high r := by
  unfold countGE
  refine high_eq M.S M.v M.unit r _ (fun T _ => ?_)
  rw [C_tensorOn]
  rfl

lemma C_reflop (g : Refl N) :
    Ψ (basisL N) g.op = 1 - (2 : ℂ) • (cnt g.S g.v g.unit).zero := by
  rw [Refl.op, map_sub, map_smul, map_one, ← zero_eq, C_tensorOn]
  rfl

lemma C_local {L : ReaderC.QACParity.Op N} (hL : IsProdUnitary L) :
    ∃ L' : QAC.LocalLayer N, QAC.localMatrix L' = Ψ (basisL N) L := by
  obtain ⟨u, hu, rfl⟩ := hL
  exact local_bridge u (fun k => Matrix.mem_unitaryGroup_iff'.mpr (hu k))

lemma C_circuit : ∀ (d : ℕ) (U : ReaderC.QACParity.Op N), U ∈ NF N d →
    QAC.IsCircuit d (Ψ (basisL N) U)
  | 0, U, hU => isCircuit_zero (C_local hU)
  | d + 1, U, hU => by
    obtain ⟨A, hA, L, hL, R, hR, rfl⟩ := hU
    exact isCircuit_step (C_circuit d A hA) (C_local hL)
      (refl_bridge R Refl.op (fun g => cnt g.S g.v g.unit) C_reflop hR)

theorem closure_C_thm_localization_lib :
    type_of% @ReaderC.QACParity.Localization.thm_localization := by
  intro d s t hs hst
  obtain ⟨N₀, h⟩ := main_bound d s t hs hst
  refine ⟨N₀, fun N hN U hU M D => ?_⟩
  show ‖_‖ ≤ _
  refine h N hN U (C_circuit d U hU) (C_cnt M) (C_cnt D) _ ?_
  rw [conj_eq U, C_high, C_zero, C_zero]

end ReaderC

end

end QACParityClosure

#print axioms QACParityClosure.closure_A_reading_localization_lib
#print axioms QACParityClosure.closure_B_readingLocalization_lib
#print axioms QACParityClosure.closure_C_thm_localization_lib
