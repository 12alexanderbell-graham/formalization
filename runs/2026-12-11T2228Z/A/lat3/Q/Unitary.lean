import QA.Iface

/-! # Reader A's given circuit and its frozen image: the same unitary (writer W4, run 2026-12-11T2228Z)

`unitaryOf D` (reader A: the gates of `D` in order, measurements skipped) is the frozen `circuitOperator` of the gates
of `toFrozen D`, bit `i` of an index being qubit `i`; and a well-formed `D` (input qubits used only as controls)
never changes its input qubits. Statements fixed by the orchestrator; do not change them. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

/-! ## Helpers (writer W4, prefix `w4u_`) -/

/-- Basis strings of `n` qubits as bit vectors, bit `i` = qubit `i`. -/
def w4uE (n : ℕ) : (Fin n → Bool) ≃ BitVec n where
  toFun := BitVec.ofFnLE
  invFun v i := v[i]
  left_inv x := by funext i; simp
  right_inv v := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp

lemma w4u_setBits_eq {m a : ℕ} (x : Fin m → Bool) {qs : Fin a → ℕ} (hinj : Function.Injective qs)
    (z : Fin a → Bool) (j : Fin m) (l : Fin a) (h : qs l = j.val) : setBits x qs z j = z l := by
  have hex : ∃ i, qs i = j.val := ⟨l, h⟩
  unfold setBits
  rw [dif_pos hex]
  exact congrArg z (hinj (hex.choose_spec.trans h.symm))

lemma w4u_setBits_ne {m a : ℕ} (x : Fin m → Bool) (qs : Fin a → ℕ) (z : Fin a → Bool) (j : Fin m)
    (h : ∀ l, qs l ≠ j.val) : setBits x qs z j = x j := by
  unfold setBits
  rw [dif_neg]
  rintro ⟨l, hl⟩
  exact h l hl

lemma w4u_getBit {m : ℕ} (x : Fin m → Bool) (q : ℕ) (hq : q < m) : getBit x q = x ⟨q, hq⟩ := by
  unfold getBit
  rw [dif_pos hq]

/-- Reader A's `applyMat` on distinct qubits is the frozen `onQubits`, read through `ofFnLE`. -/
lemma w4u_applyMat {n k a : ℕ} (A : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (U : Matrix (BitVec k) (BitVec k) ℂ) (e : k = a)
    (hU : ∀ u v : BitVec k, U u v = A (GatesA.bits (u.cast e)) (GatesA.bits (v.cast e)))
    (qs : Fin a → ℕ) (hq : ∀ i, qs i < n) (hinj : Function.Injective qs) (ψ : QState n)
    (x : Fin n → Bool) :
    applyMat A qs ψ x =
      ∑ y, Crypto.onQubits U (fun i => (⟨qs (Fin.cast e i), hq _⟩ : Fin n)) (BitVec.ofFnLE x)
        (BitVec.ofFnLE y) * ψ y := by
  subst e
  have hv : (∀ i, qs i < n) ∧ Function.Injective qs := ⟨hq, hinj⟩
  unfold applyMat
  rw [if_pos hv]
  simp only [Crypto.onQubits, Matrix.of_apply, ite_mul, zero_mul, Fin.cast_eq_self]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun z => setBits x qs z) (fun y l => getBit y (qs l))
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    simp only [Fin.getElem_fin, BitVec.getElem_ofFnLE]
    rw [w4u_setBits_ne]
    intro l hl
    exact hp l (Fin.ext hl)
  · intro _ _
    exact Finset.mem_univ _
  · intro z _
    funext l
    rw [w4u_getBit _ _ (hq l), w4u_setBits_eq x hinj z _ l rfl]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    funext p
    by_cases hex : ∃ l, qs l = p.val
    · obtain ⟨l, hl⟩ := hex
      rw [w4u_setBits_eq x hinj _ p l hl, w4u_getBit _ _ (hq l)]
      congr 1
      exact Fin.ext hl
    · simp only [not_exists] at hex
      rw [w4u_setBits_ne _ _ _ _ hex]
      have := hy p (fun l hl => hex l (congrArg Fin.val hl))
      simpa [Fin.getElem_fin, BitVec.getElem_ofFnLE] using this
  · intro z _
    congr 1
    rw [hU]
    simp only [BitVec.cast_eq]
    congr 1
    · funext l
      simp [GatesA.bits, Crypto.pick, w4u_getBit _ _ (hq l)]
    · funext l
      simp [GatesA.bits, Crypto.pick]
      rw [w4u_setBits_eq x hinj z ⟨qs l, hq l⟩ l rfl]

/-- Reader A's matrix of the gate numbered `gg` is the frozen one. -/
lemma w4u_hU (gg : G) (g' : Gate) (hg : GatesA.idx.symm gg = g')
    (e : GatesA.readerAGates.arity gg = g'.arity) (u v : BitVec (GatesA.readerAGates.arity gg)) :
    GatesA.readerAGates.mat gg u v = gateMat g' (GatesA.bits (u.cast e)) (GatesA.bits (v.cast e)) := by
  obtain ⟨g'', rfl⟩ := GatesA.idx.surjective gg
  rw [Equiv.symm_apply_apply] at hg
  subst hg
  have := GatesA.mat_eq g'' (u.cast e) (v.cast e)
  simp only [BitVec.cast_cast, BitVec.cast_eq] at this
  exact this

lemma w4u_gatesOnly (n : ℕ) (ops : List Op) (ψ : QState n) :
    gatesOnly n ops ψ =
      (circuitOperator ((ops.filterMap (toStep n)).filterMap Sum.getLeft?)).submatrix (w4uE n) (w4uE n) *ᵥ ψ := by
  induction ops generalizing ψ with
  | nil =>
    simp only [gatesOnly, List.filterMap_nil, circuitOperator, Matrix.submatrix_one_equiv,
      Matrix.one_mulVec]
  | cons op ops ih =>
    cases op with
    | gate g qs =>
      by_cases hv : (∀ i, qs i < n) ∧ Function.Injective qs
      · rw [List.filterMap_cons_some (by exact dif_pos hv),
          List.filterMap_cons_some (f := Sum.getLeft?) rfl]
        simp only [circuitOperator]
        rw [← Matrix.submatrix_mul_equiv _ _ _ (w4uE n) _, ← Matrix.mulVec_mulVec, gatesOnly, ih]
        congr 1
        funext x
        rw [w4u_applyMat (gateMat g) _ (GatesA.arity_eq g)
          (w4u_hU (GatesA.idx g) g (Equiv.symm_apply_apply _ _) (GatesA.arity_eq g)) qs hv.1 hv.2]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        rfl
      · have hs : toStep n (.gate g qs) = none := dif_neg hv
        rw [List.filterMap_cons_none hs, gatesOnly, ih]
        unfold applyMat
        rw [if_neg hv]
    | measure q =>
      rw [gatesOnly, ih]
      by_cases hq : q < n
      · rw [List.filterMap_cons_some (show toStep n (.measure q) = some (.inr ⟨q, hq⟩) from dif_pos hq),
          List.filterMap_cons_none (f := Sum.getLeft?) rfl]
      · rw [List.filterMap_cons_none (show toStep n (.measure q) = none from dif_neg hq)]
    | call inv off =>
      rw [gatesOnly, ih, List.filterMap_cons_none (f := toStep n) rfl]

lemma w4u_gatesOnly_apply (n m : ℕ) (e : n = m) (ops : List Op) (ψ : QState n) (x : Fin n → Bool) :
    gatesOnly n ops ψ x =
      ∑ y, circuitOperator ((ops.filterMap (toStep m)).filterMap Sum.getLeft?) (toBV e x) (toBV e y) * ψ y := by
  subst e
  rw [w4u_gatesOnly]
  rfl

theorem unitary_eq (D : Circuit) (hreg : D.nIn + D.nOut ≤ D.nQubits) (x y : Fin D.nQubits → Bool) :
    unitaryOf D x y = circuitOperator (toFrozen D).gates (toBV (toFrozen_width D hreg) x) (toBV (toFrozen_width D hreg) y) := by
  show gatesOnly D.nQubits D.ops (basisState y) x = _
  rw [w4u_gatesOnly_apply D.nQubits _ (toFrozen_width D hreg)]
  simp only [basisState, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rfl

/-- Gates that use the first `nIn` qubits only as controls keep a state supported on strings with fixed input bits. -/
lemma w4u_gatesOnly_support (n nIn : ℕ) (ops : List Op) (hops : ∀ op ∈ ops, ∀ q < nIn, controlOnly op q)
    (y0 : Fin n → Bool) (ψ : QState n) (hψ : ∀ x, ψ x ≠ 0 → ∀ i : Fin n, i.val < nIn → x i = y0 i) :
    ∀ x, gatesOnly n ops ψ x ≠ 0 → ∀ i : Fin n, i.val < nIn → x i = y0 i := by
  induction ops generalizing ψ with
  | nil => exact hψ
  | cons op ops ih =>
    have hops' : ∀ op ∈ ops, ∀ q < nIn, controlOnly op q :=
      fun op' hop q hq => hops op' (List.mem_cons_of_mem _ hop) q hq
    cases op with
    | gate g qs =>
      apply ih hops'
      intro x hx i hi
      by_cases hv : (∀ i, qs i < n) ∧ Function.Injective qs
      · unfold applyMat at hx
        rw [if_pos hv] at hx
        obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        have hA := left_ne_zero_of_mul hz
        have hB := right_ne_zero_of_mul hz
        rw [← hψ _ hB i hi]
        by_cases hex : ∃ l, qs l = i.val
        · obtain ⟨l, hl⟩ := hex
          rw [w4u_setBits_eq x hv.2 z i l hl]
          have hc : controlOnly (Op.gate g qs) i.val := hops _ (by simp) i.val hi
          have := hc l hl _ _ hA
          rw [← this, hl, w4u_getBit _ _ i.isLt]
        · simp only [not_exists] at hex
          rw [w4u_setBits_ne _ _ _ _ hex]
      · unfold applyMat at hx
        rw [if_neg hv] at hx
        exact hψ x hx i hi
    | measure q => exact ih hops' ψ hψ
    | call inv off => exact ih hops' ψ hψ

theorem unitary_input (D : Circuit) (hD : WellFormed D) (x y : Fin D.nQubits → Bool)
    (hxy : unitaryOf D x y ≠ 0) (i : Fin D.nQubits) (hi : i.val < D.nIn) : x i = y i := by
  refine w4u_gatesOnly_support D.nQubits D.nIn D.ops hD.inputControl y (basisState y) ?_ x hxy i hi
  intro x' hx' j _
  unfold basisState at hx'
  by_cases h : x' = y
  · rw [h]
  · rw [if_neg h] at hx'
    exact absurd rfl hx'

end QA

end

#print axioms QA.unitary_eq
#print axioms QA.unitary_input
