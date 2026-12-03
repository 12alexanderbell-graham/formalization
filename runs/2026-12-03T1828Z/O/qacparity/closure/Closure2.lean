import Readings.qacparity
import ComparatorChallenges.RegularParity

/-!
# Closure, family `qacparity` (O149), run 2026-12-03T1828Z — module 2 of 2 (`RegularParity`)

Same bridge as `Closure.lean` (duplicated: `RegularParity` and `QACParity` declare the same names and
cannot be imported together). Closures from `OAI.QAC.parity_lower_bound_polynomial_size`:
* readings that restate the frozen theorem's own content (trajectories paper, `ε = 1/6`):
  `ReaderA.Trajectories.reading_trajectories_parity_twoThirds` → `closure_A_reading_trajectories_parity_twoThirds`;
  `ReaderB.P2.readingParityTwoThirds` → `closure_B_P2_readingParityTwoThirds`;
  `ReaderC.QACParity.Trajectories.thm_parity_sixth` → `closure_C_thm_parity_sixth`;
* localization-paper `2/3` readings, via depth `d + 1`, `k = ⌈c⌉₊`, `C = 1`
  (`n + a ≤ n^c ≤ (n+1)^⌈c⌉₊`, `loc_size`):
  `ReaderA.Localization.reading_localization_parity_twoThirds`, `ReaderB.P1.readingParityTwoThirds`,
  `ReaderC.QACParity.Localization.thm_parity_two_thirds`.
The general-`ε` readings need `QACParity` (closed in `Closure.lean`); the localization readings have
no frozen statement.
-/

namespace QACParityClosure

open OAI

noncomputable section

/-! ## Bridge: bits, basis relabelling, gates, layers, circuits, Born probabilities -/

/-- `Bool ≃ Fin 2`, `true ↦ 1`. -/
def bitE : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

lemma bitE_xor (p q : Bool) : bitE (xor p q) = bitE p + bitE q := by
  cases p <;> cases q <;> decide

lemma bitE_not (p : Bool) : bitE (!p) = 1 - bitE p := by cases p <;> decide

lemma bitE_eq_one (p : Bool) : bitE p = 1 ↔ p = true := by cases p <;> decide

lemma bitE_decide_odd (k : ℕ) : bitE (decide (Odd k)) = k • (1 : Fin 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [succ_nsmul, ← ih]
    by_cases h : Odd k
    · have h' : ¬ Odd (k + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr h
      rw [decide_eq_false h', decide_eq_true h]; decide
    · have h' : Odd (k + 1) := Nat.odd_add_one.mpr h
      rw [decide_eq_true h', decide_eq_false h]; decide

/-- Parity as "odd number of ones" agrees with the frozen `∑ i, x i` in `Fin 2`. -/
lemma parity_odd {n : ℕ} (x : Fin n → Bool) :
    bitE (decide (Odd (Finset.univ.filter fun i => x i = true).card)) =
      QAC.parity (fun i => bitE (x i)) := by
  rw [bitE_decide_odd]
  have h : ∀ i, bitE (x i) = if x i = true then 1 else 0 := by intro i; cases x i <;> rfl
  simp only [QAC.parity, h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]

/-- Parity as a fold of `xor` agrees with the frozen parity. -/
lemma parity_fold : ∀ {n : ℕ} (x : Fin n → Bool),
    bitE ((List.ofFn x).foldr xor false) = QAC.parity (fun i => bitE (x i))
  | 0, x => by simp [QAC.parity]; rfl
  | n + 1, x => by
    rw [List.ofFn_succ, List.foldr_cons, bitE_xor, QAC.parity, Fin.sum_univ_succ,
      parity_fold (fun i => x i.succ)]
    rfl

variable {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-- Relabelling of computational basis states along a qubit bijection `σ` and `bitE`. -/
def basisE (σ : Q ≃ Fin N) : (Q → Bool) ≃ QAC.Word N := Equiv.arrowCongr σ bitE

lemma basisE_apply (σ : Q ≃ Fin N) (y : Q → Bool) (i : Fin N) :
    basisE σ y i = bitE (y (σ.symm i)) := rfl

/-- The induced algebra isomorphism on operators. -/
def Φ (σ : Q ≃ Fin N) : Matrix (Q → Bool) (Q → Bool) ℂ ≃ₐ[ℂ] QAC.Operator N :=
  Matrix.reindexAlgEquiv ℂ ℂ (basisE σ)

lemma Φ_apply_basisE (σ : Q ≃ Fin N) (M : Matrix (Q → Bool) (Q → Bool) ℂ) (y z : Q → Bool) :
    Φ σ M (basisE σ y) (basisE σ z) = M y z := by
  rw [Φ, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma eq_Φ {σ : Q ≃ Fin N} {M : Matrix (Q → Bool) (Q → Bool) ℂ} {W : QAC.Operator N}
    (h : ∀ y z, W (basisE σ y) (basisE σ z) = M y z) : W = Φ σ M := by
  ext i j
  obtain ⟨y, rfl⟩ := (basisE σ).surjective i
  obtain ⟨z, rfl⟩ := (basisE σ).surjective j
  rw [h, Φ_apply_basisE]

/-- Generic one-qubit operator: `u` on qubit `q`, identity elsewhere. -/
def oneOp (q : Q) (u : Matrix Bool Bool ℂ) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  Matrix.of fun y z => ∏ k, (if k = q then u else 1) (y k) (z k)

/-- A one-qubit matrix transported to `Fin 2`. -/
def uE (u : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.reindex bitE bitE u

lemma uE_apply (u : Matrix Bool Bool ℂ) (a b : Bool) : uE u (bitE a) (bitE b) = u a b := by
  simp [uE]

lemma uE_mem (u : Matrix Bool Bool ℂ) (hu : u ∈ Matrix.unitaryGroup Bool ℂ) :
    uE u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
  have h1 : star (uE u) = Matrix.reindexAlgEquiv ℂ ℂ bitE (star u) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, uE,
      Matrix.conjTranspose_reindex, Matrix.reindexAlgEquiv_apply]
  have h2 : uE u = Matrix.reindexAlgEquiv ℂ ℂ bitE u := by
    rw [uE, Matrix.reindexAlgEquiv_apply]
  rw [h1, h2, ← map_mul, hu, map_one]

lemma gate_one (σ : Q ≃ Fin N) (q : Q) (u : Matrix Bool Bool ℂ)
    (hu : u ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ g : QAC.Gate N, g.matrix = Φ σ (oneOp q u) ∧ g.support = ({q} : Finset Q).map σ.toEmbedding := by
  refine ⟨QAC.Gate.local (σ q) ⟨uE u, uE_mem u hu⟩, ?_, by simp [QAC.Gate.support]⟩
  apply eq_Φ
  intro y z
  simp only [QAC.Gate.matrix, QAC.tensorMatrix, oneOp, Matrix.of_apply, basisE_apply]
  symm
  refine Fintype.prod_equiv σ _ _ ?_
  intro k
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs
  · exact (uE_apply u _ _).symm
  · simp only [Matrix.one_apply, bitE.injective.eq_iff]

/-- Generic Toffoli map and matrix (frozen orientation: entry `(x, y)` is `1` iff `x = T y`). -/
def toffT (c : Finset Q) (t : Q) (y : Q → Bool) : Q → Bool :=
  if ∀ i ∈ c, y i = true then Function.update y t (!y t) else y

def toffOp (c : Finset Q) (t : Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  Matrix.of fun x y => if x = toffT c t y then (1 : ℂ) else 0

lemma toffT_invol {c : Finset Q} {t : Q} (h : t ∉ c) (y : Q → Bool) :
    toffT c t (toffT c t y) = y := by
  by_cases hy : ∀ i ∈ c, y i = true
  · have hy' : ∀ i ∈ c, Function.update y t (!y t) i = true := by
      intro i hi
      have hit : i ≠ t := fun e => h (e ▸ hi)
      simp only [Function.update_apply, if_neg hit]
      exact hy i hi
    simp only [toffT, if_pos hy, if_pos hy']
    funext i
    by_cases hit : i = t
    · subst hit; simp
    · simp [Function.update_apply, hit]
  · simp only [toffT, if_neg hy]

lemma basisE_toffT (σ : Q ≃ Fin N) (c : Finset Q) (t : Q) (y : Q → Bool) :
    basisE σ (toffT c t y) = QAC.Gate.toffoliWord (c.map σ.toEmbedding) (σ t) (basisE σ y) := by
  have hc : (∀ i ∈ c.map σ.toEmbedding, basisE σ y i = 1) ↔ ∀ i ∈ c, y i = true := by
    simp only [Finset.forall_mem_map, Equiv.coe_toEmbedding, basisE_apply,
      Equiv.symm_apply_apply, bitE_eq_one]
  unfold toffT QAC.Gate.toffoliWord
  by_cases h : ∀ i ∈ c, y i = true
  · rw [if_pos h, if_pos (hc.mpr h)]
    funext i
    simp only [basisE_apply, Function.update_apply, Equiv.symm_apply_eq]
    split_ifs with hi
    · subst hi; simp [bitE_not]
    · rfl
  · rw [if_neg h, if_neg (fun h' => h (hc.mp h'))]

lemma gate_toff (σ : Q ≃ Fin N) (c : Finset Q) (t : Q) (ht : t ∉ c) :
    ∃ g : QAC.Gate N, g.matrix = Φ σ (toffOp c t) ∧
      g.support = (insert t c).map σ.toEmbedding := by
  refine ⟨QAC.Gate.toffoli (c.map σ.toEmbedding) (σ t) (by simpa using ht), ?_,
    by simp [QAC.Gate.support, Finset.map_insert]⟩
  apply eq_Φ
  intro x y
  simp only [QAC.Gate.matrix, toffOp, Matrix.of_apply, ← basisE_toffT,
    (basisE σ).injective.eq_iff]

section Circuits

variable {G : Type} (σ : Q ≃ Fin N) (op : G → Matrix (Q → Bool) (Q → Bool) ℂ)
  (supp : G → Finset Q) (valid : G → Prop)
  (hg : ∀ g, valid g → ∃ g' : QAC.Gate N, g'.matrix = Φ σ (op g) ∧
    g'.support = (supp g).map σ.toEmbedding)
include hg

lemma gates_bridge : ∀ l : List G, (∀ g ∈ l, valid g) →
    ∃ gs : List (QAC.Gate N), gs.map QAC.Gate.matrix = l.map (fun g => Φ σ (op g)) ∧
      gs.map QAC.Gate.support = l.map (fun g => (supp g).map σ.toEmbedding)
  | [], _ => ⟨[], rfl, rfl⟩
  | g :: l, hv => by
    obtain ⟨g', h1, h2⟩ := hg g (hv g (by simp))
    obtain ⟨gs, h3, h4⟩ := gates_bridge l (fun x hx => hv x (by simp [hx]))
    exact ⟨g' :: gs, by simp [h1, h3], by simp [h2, h4]⟩

lemma layer_bridge (l : List G) (hv : ∀ g ∈ l, valid g)
    (hp : l.Pairwise fun g h => Disjoint (supp g) (supp h)) :
    ∃ L : QAC.PhysicalLayer N, QAC.physicalLayerMatrix L = Φ σ (l.map op).prod := by
  obtain ⟨gs, h1, h2⟩ := gates_bridge σ op supp valid hg l hv
  have hpw : gs.Pairwise fun A B => Disjoint A.support B.support := by
    have : (gs.map QAC.Gate.support).Pairwise Disjoint := by
      rw [h2, List.pairwise_map]
      exact hp.imp (fun h => (Finset.disjoint_map _).mpr h)
    exact List.pairwise_map.mp this
  refine ⟨⟨gs, hpw⟩, ?_⟩
  simp only [QAC.physicalLayerMatrix, h1]
  rw [map_list_prod, List.map_map]
  rfl

lemma circuit_bridge : ∀ ls : List (List G),
    (∀ l ∈ ls, (∀ g ∈ l, valid g) ∧ l.Pairwise fun g h => Disjoint (supp g) (supp h)) →
    ∃ Ls : List (QAC.PhysicalLayer N), Ls.length = ls.length ∧
      QAC.physicalCircuitMatrix Ls = Φ σ ((ls.map fun l => (l.map op).prod).reverse.prod)
  | [], _ => ⟨[], rfl, by simp [QAC.physicalCircuitMatrix]⟩
  | l :: ls, hv => by
    obtain ⟨L, hL⟩ := layer_bridge σ op supp valid hg l (hv l (by simp)).1 (hv l (by simp)).2
    obtain ⟨Ls, hlen, hLs⟩ := circuit_bridge ls (fun l' hl' => hv l' (by simp [hl']))
    refine ⟨L :: Ls, by simp [hlen], ?_⟩
    unfold QAC.physicalCircuitMatrix at hLs ⊢
    rw [List.map_cons, List.reverse_cons, List.prod_append, hLs, List.map_cons,
      List.reverse_cons, List.prod_append, map_mul, List.prod_singleton, List.prod_singleton, hL]

end Circuits

lemma mulVec_basis {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) (z₀ z : α) :
    (U.mulVec fun w => if w = z₀ then (1 : ℂ) else 0) z = U z z₀ := by
  simp [Matrix.mulVec, dotProduct]

lemma prob_bridge (σ : Q ≃ Fin N) (U : Matrix (Q → Bool) (Q → Bool) ℂ) (out : Q) (z₀ : Q → Bool)
    (p : Bool) {n : ℕ} (x' : QAC.Word n) (hz : basisE σ z₀ = QAC.inputWord x')
    (hp : bitE p = QAC.parity x') :
    QAC.successProbability (Φ σ U) (σ out) x' =
      ∑ z : Q → Bool, if z out = p then Complex.normSq (U z z₀) else 0 := by
  unfold QAC.successProbability
  rw [← hz, ← hp]
  symm
  refine Fintype.sum_equiv (basisE σ) _ _ ?_
  intro z
  rw [Φ_apply_basisE, basisE_apply, Equiv.symm_apply_apply]
  simp only [bitE.injective.eq_iff]

/-- The generic transfer: a frozen failure on every translated circuit gives a failing input for
the reader's circuit, with the reader's Born sum. -/
lemma core (σ : Q ≃ Fin N) {n d : ℕ} {G : Type} (op : G → Matrix (Q → Bool) (Q → Bool) ℂ)
    (supp : G → Finset Q) (valid : G → Prop)
    (hg : ∀ g, valid g → ∃ g' : QAC.Gate N, g'.matrix = Φ σ (op g) ∧
      g'.support = (supp g).map σ.toEmbedding)
    (layers : List (List G)) (hlen : layers.length ≤ d)
    (hv : ∀ l ∈ layers, (∀ g ∈ l, valid g) ∧ l.Pairwise fun g h => Disjoint (supp g) (supp h))
    (out : Q) (z₀ : (Fin n → Bool) → Q → Bool)
    (hz : ∀ x, basisE σ (z₀ x) = QAC.inputWord (fun i => bitE (x i)))
    (par : (Fin n → Bool) → Bool) (hpar : ∀ x, bitE (par x) = QAC.parity (fun i => bitE (x i)))
    (B : ℝ)
    (hfrozen : ∀ Ls : List (QAC.PhysicalLayer N), Ls.length ≤ d → ∀ o : Fin N,
      ¬ ∀ x' : QAC.Word n, B ≤ QAC.successProbability (QAC.physicalCircuitMatrix Ls) o x') :
    ∃ x : Fin n → Bool, (∑ z : Q → Bool, if z out = par x then
      Complex.normSq (((layers.map fun l : List G => (l.map op).prod).reverse.prod) z (z₀ x))
        else 0) < B := by
  obtain ⟨Ls, hLs, hmat⟩ := circuit_bridge σ op supp valid hg layers hv
  have h := hfrozen Ls (by rw [hLs]; exact hlen) (σ out)
  obtain ⟨x', hx'⟩ := not_forall.mp h
  have hx' := lt_of_not_ge hx'
  refine ⟨fun i => bitE.symm (x' i), ?_⟩
  have hx : (fun i => bitE (bitE.symm (x' i))) = x' := by funext i; simp
  rw [← prob_bridge σ _ out _ _ x' (by rw [hz, hx]) (by rw [hpar, hx]), ← hmat]
  exact hx'

/-! ### Reader-specific pieces -/

lemma start_sum {n a : ℕ} (x : Fin n → Bool) :
    basisE (σ := (finSumFinEquiv : Fin n ⊕ Fin a ≃ Fin (n + a))) (Sum.elim x fun _ => false) =
      QAC.inputWord (fun i => bitE (x i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [basisE_apply, QAC.inputWord]
  · simp [basisE_apply, QAC.inputWord]
    rfl

lemma start_append {n a : ℕ} (x : Fin n → Bool) :
    basisE (Equiv.refl (Fin (n + a))) (Fin.append x fun _ : Fin a => false) =
      QAC.inputWord (fun i => bitE (x i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [basisE_apply, QAC.inputWord]
  · simp [basisE_apply, QAC.inputWord]
    rfl

/-- Size bridge for the `C (n+1)^k` readings: `n + a ≤ C (n+1)^k ≤ n^(k+1)` once `n ≥ C 2^k`. -/
lemma traj_size {n a k C : ℕ} (hn : max 1 (C * 2 ^ k) ≤ n) (h : n + a ≤ C * (n + 1) ^ k) :
    ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) + 1) := by
  have h1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2 : C * 2 ^ k ≤ n := le_trans (le_max_right _ _) hn
  have h3 : (n + 1) ^ k ≤ 2 ^ k * n ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
  have h4 : n + a ≤ n ^ (k + 1) := by
    calc n + a ≤ C * (n + 1) ^ k := h
      _ ≤ C * (2 ^ k * n ^ k) := Nat.mul_le_mul_left C h3
      _ = (C * 2 ^ k) * n ^ k := by ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
      _ = n ^ (k + 1) := by ring
  have e : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_natCast]
  exact_mod_cast h4

end

end QACParityClosure

namespace QACParityClosure

open OAI

noncomputable section

/-! ## Reader-model bridges (shared by both closure modules) -/

section ReaderModels

variable {Q : Type} [Fintype Q] [DecidableEq Q] {N : ℕ}

/-! ### Reader A -/

lemma A_flip (c : Finset Q) (t : Q) (y : Q → Bool) : ReaderA.toffoliFlip c t y = toffT c t y := by
  unfold ReaderA.toffoliFlip toffT
  by_cases h : ∀ i ∈ c, y i = true
  · rw [if_pos h, decide_eq_true h, Bool.xor_true]
  · rw [if_neg h, decide_eq_false h, Bool.xor_false, Function.update_eq_self]

lemma A_toff (c : Finset Q) (t : Q) : ReaderA.toffoliOp c t = toffOp c t := by
  ext x y
  simp only [ReaderA.toffoliOp, toffOp, Matrix.of_apply, A_flip]

lemma A_prob (U : Matrix (Q → Bool) (Q → Bool) ℂ) (z₀ : Q → Bool) (out : Q) (b : Bool) :
    ReaderA.outputProb U z₀ out b =
      ∑ z : Q → Bool, if z out = b then Complex.normSq (U z z₀) else 0 := by
  unfold ReaderA.outputProb ReaderA.basisVec
  rw [Finset.sum_filter]
  simp only [mulVec_basis]

lemma A_loc_hg (σ : Q ≃ Fin N) : ∀ g : ReaderA.Localization.Gate Q, g.Valid →
    ∃ g' : QAC.Gate N, g'.matrix = Φ σ g.op ∧ g'.support = g.support.map σ.toEmbedding
  | .oneQubit q u, hv => gate_one σ q u hv
  | .toffoli c t, hv => by
    obtain ⟨g', h1, h2⟩ := gate_toff σ c t hv
    refine ⟨g', ?_, h2⟩
    rw [h1]
    exact congrArg (Φ σ) (A_toff c t).symm

lemma A_traj_hg (σ : Q ≃ Fin N) : ∀ g : ReaderA.Trajectories.Gate Q, g.Valid →
    ∃ g' : QAC.Gate N, g'.matrix = Φ σ g.op ∧ g'.support = g.support.map σ.toEmbedding
  | .oneQubit q u, hv => gate_one σ q u hv
  | .toffoli c t, hv => by
    obtain ⟨g', h1, h2⟩ := gate_toff σ c t hv.2
    refine ⟨g', ?_, h2⟩
    rw [h1]
    exact congrArg (Φ σ) (A_toff c t).symm

end ReaderModels

/-! ### Readers B and C (qubits `Fin (n + a)`, identity relabelling) -/

lemma B_embed1 {M : ℕ} (q : Fin M) (U : Matrix Bool Bool ℂ) : ReaderB.embed1 q U = oneOp q U := by
  ext y z
  simp only [ReaderB.embed1, oneOp, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ q → y j = z j
  · rw [if_pos h, Fintype.prod_eq_mul_prod_compl q, if_pos rfl, Finset.prod_eq_one, mul_one]
    intro k hk
    have hk' : k ≠ q := by simpa using hk
    rw [if_neg hk', h k hk', Matrix.one_apply_eq]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨hj1, hj2⟩ := not_imp.mp hj
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [if_neg hj1, Matrix.one_apply_ne hj2]

lemma B_toff {M : ℕ} (C : Finset (Fin M)) (q : Fin M) : ReaderB.toffoliMat C q = toffOp C q := by
  ext y z
  simp only [ReaderB.toffoliMat, toffOp, toffT, Matrix.of_apply]
  congr

lemma B1_hg {M N : ℕ} (σ : Fin M ≃ Fin N) : ∀ g : ReaderB.P1.Gate M, True →
    ∃ g' : QAC.Gate N, g'.matrix = Φ σ g.mat ∧ g'.support = g.supp.map σ.toEmbedding
  | .oneQubit q U hU, _ => by
    obtain ⟨g', h1, h2⟩ := gate_one σ q U hU
    exact ⟨g', h1.trans (congrArg (Φ σ) (B_embed1 q U).symm), h2⟩
  | .toffoli C q hq, _ => by
    obtain ⟨g', h1, h2⟩ := gate_toff σ C q hq
    exact ⟨g', h1.trans (congrArg (Φ σ) (B_toff C q).symm), h2⟩

lemma B2_hg {M N : ℕ} (σ : Fin M ≃ Fin N) : ∀ g : ReaderB.P2.Gate M, True →
    ∃ g' : QAC.Gate N, g'.matrix = Φ σ g.mat ∧ g'.support = g.supp.map σ.toEmbedding
  | .oneQubit q U hU, _ => by
    obtain ⟨g', h1, h2⟩ := gate_one σ q U hU
    exact ⟨g', h1.trans (congrArg (Φ σ) (B_embed1 q U).symm), h2⟩
  | .toffoli C _ q hq, _ => by
    obtain ⟨g', h1, h2⟩ := gate_toff σ C q hq
    exact ⟨g', h1.trans (congrArg (Φ σ) (B_toff C q).symm), h2⟩

lemma B_prob {n a : ℕ} (U : ReaderB.Op (n + a)) (o : Fin (n + a)) (x : Fin n → Bool) :
    ReaderB.succProb U o x = ∑ y : Fin (n + a) → Bool,
      if y o = ReaderB.parity x then Complex.normSq (U y (ReaderB.startIdx x)) else 0 := by
  unfold ReaderB.succProb
  rw [Finset.sum_filter]

lemma B_circ {M : ℕ} {G : Type} (mat : G → ReaderB.Op M) (ls : List (List G)) :
    ReaderB.circMat mat ls = (ls.map fun l : List G => (l.map mat).prod).reverse.prod := by
  unfold ReaderB.circMat ReaderB.layerMat
  rw [List.map_reverse]

lemma C_map {M : ℕ} (C : Finset (Fin M)) (a : Fin M) (x : Fin M → Bool) :
    ReaderC.QACParity.toffoliMap C a x = toffT C a x := by
  unfold ReaderC.QACParity.toffoliMap toffT
  congr

lemma C_toff {M : ℕ} (C : Finset (Fin M)) (a : Fin M) (ha : a ∉ C) :
    ReaderC.QACParity.toffoliOp C a = toffOp C a := by
  ext x y
  simp only [ReaderC.QACParity.toffoliOp, toffOp, Matrix.of_apply]
  have e : y = ReaderC.QACParity.toffoliMap C a x ↔ x = toffT C a y := by
    rw [C_map]
    constructor
    · rintro rfl; exact (toffT_invol ha x).symm
    · rintro rfl; exact (toffT_invol ha y).symm
  by_cases hxy : x = toffT C a y
  · rw [if_pos hxy, if_pos (e.mpr hxy)]
  · rw [if_neg hxy, if_neg (fun h => hxy (e.mp h))]

lemma C1_hg {M N : ℕ} (σ : Fin M ≃ Fin N) :
    ∀ g : ReaderC.QACParity.Localization.Gate M, True →
    ∃ g' : QAC.Gate N, g'.matrix = Φ σ g.op ∧ g'.support = g.support.map σ.toEmbedding
  | .one k u hu, _ => gate_one σ k u (Matrix.mem_unitaryGroup_iff'.mpr hu)
  | .toff C a ha, _ => by
    obtain ⟨g', h1, h2⟩ := gate_toff σ C a ha
    exact ⟨g', h1.trans (congrArg (Φ σ) (C_toff C a ha).symm), h2⟩

lemma C2_hg {M N : ℕ} (σ : Fin M ≃ Fin N) :
    ∀ g : ReaderC.QACParity.Trajectories.Gate M, True →
    ∃ g' : QAC.Gate N, g'.matrix = Φ σ g.op ∧ g'.support = g.support.map σ.toEmbedding
  | .one k u hu, _ => gate_one σ k u (Matrix.mem_unitaryGroup_iff'.mpr hu)
  | .toff C a _ ha, _ => by
    obtain ⟨g', h1, h2⟩ := gate_toff σ C a ha
    exact ⟨g', h1.trans (congrArg (Φ σ) (C_toff C a ha).symm), h2⟩

lemma C_start {n a : ℕ} (x : Fin n → Bool) :
    ReaderC.QACParity.startVec n a x =
      fun y => if y = Fin.append x (fun _ : Fin a => false) then 1 else 0 := by
  funext y
  unfold ReaderC.QACParity.startVec
  by_cases h : y = Fin.append x (fun _ : Fin a => false)
  · subst h
    rw [if_pos rfl, if_pos]
    exact ⟨fun k => by simp, fun k => by simp⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [h1]
    · simp [h2]

lemma C_prob {n a : ℕ} (U : ReaderC.QACParity.Op (n + a)) (o : Fin (n + a)) (x : Fin n → Bool) :
    ReaderC.QACParity.successOf U o x = ∑ y : Fin (n + a) → Bool,
      if y o = ReaderC.QACParity.parity x then
        Complex.normSq (U y (Fin.append x fun _ : Fin a => false)) else 0 := by
  unfold ReaderC.QACParity.successOf ReaderC.QACParity.outProb
  rw [C_start]
  simp only [mulVec_basis]

end

end QACParityClosure

namespace QACParityClosure

open OAI

/-! ## Closures from `OAI.QAC.parity_lower_bound_polynomial_size` (challenge `RegularParity`) -/

lemma not_all_of_exists {α : Type} {f : α → ℝ} {B : ℝ} (h : ∃ x, f x < B) : ¬ ∀ x, B ≤ f x :=
  fun hall => h.elim fun x hx => absurd (hall x) (not_le.mpr hx)

/-- Size bridge for the `n^c` readings: `n + a ≤ n^c ≤ 1 · (n+1)^⌈c⌉₊` for `n ≥ 1`. -/
lemma loc_size {n a : ℕ} {c : ℝ} (hn : 1 ≤ n) (h : ((n + a : ℕ) : ℝ) ≤ (n : ℝ) ^ c) :
    n + a ≤ 1 * (n + 1) ^ ⌈c⌉₊ := by
  have h1 : (n : ℝ) ^ c ≤ (n : ℝ) ^ (⌈c⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil c)
  rw [Real.rpow_natCast] at h1
  have h2 : (n : ℝ) ^ ⌈c⌉₊ ≤ ((n : ℝ) + 1) ^ ⌈c⌉₊ := by gcongr; linarith
  have h3 : ((n + a : ℕ) : ℝ) ≤ (((n + 1) ^ ⌈c⌉₊ : ℕ) : ℝ) := by
    push_cast at h ⊢; linarith
  rw [one_mul]
  exact_mod_cast h3

lemma ceil_pos_of_one_le {c : ℝ} (hc : 1 ≤ c) : 0 < ⌈c⌉₊ := Nat.ceil_pos.mpr (by linarith)

/-! ### Trajectory readings (the frozen statement's own content) -/

theorem closure_A_reading_trajectories_parity_twoThirds :
    type_of% @ReaderA.Trajectories.reading_trajectories_parity_twoThirds := by
  intro d k C hd hk hC
  obtain ⟨n₀, hn₀⟩ := QAC.parity_lower_bound_polynomial_size d k C hd hk hC
  refine ⟨n₀, fun n hn a hsize layers hval out => ?_⟩
  obtain ⟨x, hx⟩ := core (finSumFinEquiv : Fin n ⊕ Fin a ≃ Fin (n + a))
    ReaderA.Trajectories.Gate.op ReaderA.Trajectories.Gate.support ReaderA.Trajectories.Gate.Valid
    (A_traj_hg _) layers hval.1 hval.2 out ReaderA.inputState (fun x => start_sum x)
    ReaderA.parity (fun x => parity_fold x) (2 / 3)
    (fun Ls hLs o => not_all_of_exists (hn₀ n hn (n + a) (Nat.le_add_right n a) hsize Ls hLs o))
  exact ⟨x, by rw [ReaderA.Trajectories.successProb, A_prob]; exact hx⟩

theorem closure_B_P2_readingParityTwoThirds : type_of% @ReaderB.P2.readingParityTwoThirds := by
  intro d k C hd hk hC
  obtain ⟨n₀, hn₀⟩ := QAC.parity_lower_bound_polynomial_size d k C hd hk hC
  refine ⟨n₀, fun n hn a hsize ls hlen hok o => ?_⟩
  obtain ⟨x, hx⟩ := core (Equiv.refl (Fin (n + a))) ReaderB.P2.Gate.mat ReaderB.P2.Gate.supp
    (fun _ => True) (B2_hg _) ls hlen (fun l hl => ⟨fun _ _ => trivial, hok l hl⟩) o
    ReaderB.startIdx (fun x => start_append x) ReaderB.parity (fun x => parity_odd x) (2 / 3)
    (fun Ls hLs o' => not_all_of_exists (hn₀ n hn (n + a) (Nat.le_add_right n a) hsize Ls hLs o'))
  exact ⟨x, by rw [B_prob, B_circ]; exact hx⟩

theorem closure_C_thm_parity_sixth :
    type_of% @ReaderC.QACParity.Trajectories.thm_parity_sixth := by
  intro d k C hd hk hC
  obtain ⟨n₀, hn₀⟩ := QAC.parity_lower_bound_polynomial_size d k C hd hk hC
  refine ⟨n₀, fun n hn a circ hval hlen hsize o => ?_⟩
  obtain ⟨x, hx⟩ := core (Equiv.refl (Fin (n + a))) ReaderC.QACParity.Trajectories.Gate.op
    ReaderC.QACParity.Trajectories.Gate.support (fun _ => True) (C2_hg _) circ hlen
    (fun l hl => ⟨fun _ _ => trivial, List.pairwise_map.mp (hval l hl)⟩) o
    (fun x => Fin.append x fun _ : Fin a => false) (fun x => start_append x)
    ReaderC.QACParity.parity (fun x => parity_odd x) (2 / 3)
    (fun Ls hLs o' => not_all_of_exists (hn₀ n hn (n + a) (Nat.le_add_right n a) hsize Ls hLs o'))
  exact ⟨x, by rw [C_prob]; exact hx⟩

/-! ### Localization two-thirds readings, also from `RegularParity` (depth `d + 1`, `k = ⌈c⌉₊`,
`C = 1`) -/

theorem closure_A_reading_localization_parity_twoThirds :
    type_of% @ReaderA.Localization.reading_localization_parity_twoThirds := by
  intro d c hc
  obtain ⟨n₀, hn₀⟩ := QAC.parity_lower_bound_polynomial_size (d + 1) ⌈c⌉₊ 1 (Nat.succ_pos d)
    (ceil_pos_of_one_le hc) Nat.one_pos
  refine ⟨max n₀ 1, fun n hn a hsize layers hval out => ?_⟩
  obtain ⟨x, hx⟩ := core (finSumFinEquiv : Fin n ⊕ Fin a ≃ Fin (n + a))
    ReaderA.Localization.Gate.op ReaderA.Localization.Gate.support ReaderA.Localization.Gate.Valid
    (A_loc_hg _) layers (Nat.le_succ_of_le hval.1) hval.2 out ReaderA.inputState
    (fun x => start_sum x) ReaderA.parity (fun x => parity_fold x) (2 / 3)
    (fun Ls hLs o => not_all_of_exists (hn₀ n (le_trans (le_max_left _ _) hn) (n + a)
      (Nat.le_add_right n a) (loc_size (le_trans (le_max_right _ _) hn) hsize) Ls hLs o))
  exact ⟨x, by rw [ReaderA.Localization.successProb, A_prob]; exact hx⟩

theorem closure_B_readingParityTwoThirds : type_of% @ReaderB.P1.readingParityTwoThirds := by
  intro d c hc
  obtain ⟨n₀, hn₀⟩ := QAC.parity_lower_bound_polynomial_size (d + 1) ⌈c⌉₊ 1 (Nat.succ_pos d)
    (ceil_pos_of_one_le hc) Nat.one_pos
  refine ⟨max n₀ 1, fun n hn a hsize ls hlen hok o => ?_⟩
  obtain ⟨x, hx⟩ := core (Equiv.refl (Fin (n + a))) ReaderB.P1.Gate.mat ReaderB.P1.Gate.supp
    (fun _ => True) (B1_hg _) ls (Nat.le_succ_of_le hlen)
    (fun l hl => ⟨fun _ _ => trivial, hok l hl⟩) o
    ReaderB.startIdx (fun x => start_append x) ReaderB.parity (fun x => parity_odd x) (2 / 3)
    (fun Ls hLs o' => not_all_of_exists (hn₀ n (le_trans (le_max_left _ _) hn) (n + a)
      (Nat.le_add_right n a) (loc_size (le_trans (le_max_right _ _) hn) hsize) Ls hLs o'))
  exact ⟨x, by rw [B_prob, B_circ]; exact hx⟩

theorem closure_C_thm_parity_two_thirds :
    type_of% @ReaderC.QACParity.Localization.thm_parity_two_thirds := by
  intro d c hc
  obtain ⟨n₀, hn₀⟩ := QAC.parity_lower_bound_polynomial_size (d + 1) ⌈c⌉₊ 1 (Nat.succ_pos d)
    (ceil_pos_of_one_le hc) Nat.one_pos
  refine ⟨max n₀ 1, fun n hn a circ hval hlen hsize o => ?_⟩
  obtain ⟨x, hx⟩ := core (Equiv.refl (Fin (n + a))) ReaderC.QACParity.Localization.Gate.op
    ReaderC.QACParity.Localization.Gate.support (fun _ => True) (C1_hg _) circ
    (Nat.le_succ_of_le hlen)
    (fun l hl => ⟨fun _ _ => trivial, List.pairwise_map.mp (hval l hl)⟩) o
    (fun x => Fin.append x fun _ : Fin a => false) (fun x => start_append x)
    ReaderC.QACParity.parity (fun x => parity_odd x) (2 / 3)
    (fun Ls hLs o' => not_all_of_exists (hn₀ n (le_trans (le_max_left _ _) hn) (n + a)
      (Nat.le_add_right n a) (loc_size (le_trans (le_max_right _ _) hn) hsize) Ls hLs o'))
  exact ⟨x, by rw [C_prob]; exact hx⟩

end QACParityClosure

#print axioms QACParityClosure.closure_A_reading_trajectories_parity_twoThirds
#print axioms QACParityClosure.closure_B_P2_readingParityTwoThirds
#print axioms QACParityClosure.closure_C_thm_parity_sixth
#print axioms QACParityClosure.closure_A_reading_localization_parity_twoThirds
#print axioms QACParityClosure.closure_B_readingParityTwoThirds
#print axioms QACParityClosure.closure_C_thm_parity_two_thirds
