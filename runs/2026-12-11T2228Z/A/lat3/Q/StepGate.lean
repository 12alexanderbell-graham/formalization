import QA.Iface

/-! # Template gate step (writer W4, run 2026-12-11T2228Z). Statement fixed by the orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

/-! ## Helpers (writer W4, prefix `w4g_`; copies of those of `Unitary.lean`, which this file does not import) -/

/-- Basis strings of `n` qubits as bit vectors, bit `i` = qubit `i`. -/
def w4gE (n : ℕ) : (Fin n → Bool) ≃ BitVec n where
  toFun := BitVec.ofFnLE
  invFun v i := v[i]
  left_inv x := by funext i; simp
  right_inv v := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp

lemma w4g_setBits_eq {m a : ℕ} (x : Fin m → Bool) {qs : Fin a → ℕ} (hinj : Function.Injective qs)
    (z : Fin a → Bool) (j : Fin m) (l : Fin a) (h : qs l = j.val) : setBits x qs z j = z l := by
  have hex : ∃ i, qs i = j.val := ⟨l, h⟩
  unfold setBits
  rw [dif_pos hex]
  exact congrArg z (hinj (hex.choose_spec.trans h.symm))

lemma w4g_setBits_ne {m a : ℕ} (x : Fin m → Bool) (qs : Fin a → ℕ) (z : Fin a → Bool) (j : Fin m)
    (h : ∀ l, qs l ≠ j.val) : setBits x qs z j = x j := by
  unfold setBits
  rw [dif_neg]
  rintro ⟨l, hl⟩
  exact h l hl

lemma w4g_getBit {m : ℕ} (x : Fin m → Bool) (q : ℕ) (hq : q < m) : getBit x q = x ⟨q, hq⟩ := by
  unfold getBit
  rw [dif_pos hq]

/-- Reader A's `applyMat` on distinct qubits is the frozen `onQubits`, read through `ofFnLE`. -/
lemma w4g_applyMat {n k a : ℕ} (A : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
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
    rw [w4g_setBits_ne]
    intro l hl
    exact hp l (Fin.ext hl)
  · intro _ _
    exact Finset.mem_univ _
  · intro z _
    funext l
    rw [w4g_getBit _ _ (hq l), w4g_setBits_eq x hinj z _ l rfl]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    funext p
    by_cases hex : ∃ l, qs l = p.val
    · obtain ⟨l, hl⟩ := hex
      rw [w4g_setBits_eq x hinj _ p l hl, w4g_getBit _ _ (hq l)]
      congr 1
      exact Fin.ext hl
    · simp only [not_exists] at hex
      rw [w4g_setBits_ne _ _ _ _ hex]
      have := hy p (fun l hl => hex l (congrArg Fin.val hl))
      simpa [Fin.getElem_fin, BitVec.getElem_ofFnLE] using this
  · intro z _
    congr 1
    rw [hU]
    simp only [BitVec.cast_eq]
    congr 1
    · funext l
      simp [GatesA.bits, Crypto.pick, w4g_getBit _ _ (hq l)]
    · funext l
      simp [GatesA.bits, Crypto.pick]
      rw [w4g_setBits_eq x hinj z ⟨qs l, hq l⟩ l rfl]

/-- Reader A's matrix of the gate numbered `gg` is the frozen one. -/
lemma w4g_hU (gg : G) (g' : Gate) (hg : GatesA.idx.symm gg = g')
    (e : GatesA.readerAGates.arity gg = g'.arity) (u v : BitVec (GatesA.readerAGates.arity gg)) :
    GatesA.readerAGates.mat gg u v = gateMat g' (GatesA.bits (u.cast e)) (GatesA.bits (v.cast e)) := by
  obtain ⟨g'', rfl⟩ := GatesA.idx.surjective gg
  rw [Equiv.symm_apply_apply] at hg
  subst hg
  have := GatesA.mat_eq g'' (u.cast e) (v.cast e)
  simp only [BitVec.cast_cast, BitVec.cast_eq] at this
  exact this
lemma w4g_place_lt (a o : ℕ) {h w r : ℕ} (p : BitVec w × (Fin r → BitVec h)) (i : Fin (width a o h w r))
    (hi : i.val < w) : place a o p i = p.1.getLsbD i.val := by
  simp only [place]
  rw [if_pos hi]

lemma w4g_place_ge (a o : ℕ) {h w r : ℕ} (p q : BitVec w × (Fin r → BitVec h)) (hpq : p.2 = q.2)
    (i : Fin (width a o h w r)) (hi : w ≤ i.val) : place a o p i = place a o q i := by
  have : ¬ i.val < w := by omega
  simp only [place, this, ↓reduceIte, hpq]

lemma w4g_placed_iff (a o : ℕ) {h w r : ℕ} (x : Fin (width a o h w r) → Bool) :
    x = place a o (dec a o h w r x) ↔
      ∀ i : Fin (width a o h w r), w ≤ i.val → x i = place a o (dec a o h w r x) i := by
  constructor
  · intro hx i _
    exact congrFun hx i
  · intro H
    funext i
    by_cases hi : i.val < w
    · rw [w4g_place_lt _ _ _ _ hi]
      simp [dec, hi]
    · exact H i (by omega)

/-- The gate step, pointwise, for any number `h` of register bits. -/
lemma w4g_gate (a o h w r : ℕ) (gg : G) (qb : Fin (Gates.arity gg) → Fin w) (hd : Function.Injective qb)
    (Φ : BitVec w × (Fin r → BitVec h) → ℂ) (x : Fin (width a o h w r) → Bool) :
    applyMat (gateMat (GatesA.idx.symm gg)) (fun i => (qb (Fin.cast (arity_symm gg) i)).val) (emb a o Φ) x =
      emb a o (fun p => ∑ q1 : BitVec w, Crypto.onQubits (Gates.Matrices.mat gg) qb p.1 q1 * Φ (q1, p.2)) x := by
  set qs : Fin (GatesA.idx.symm gg).arity → ℕ := fun i => (qb (Fin.cast (arity_symm gg) i)).val with hqs
  have hqw : ∀ i, qs i < w := fun i => (qb _).isLt
  have hqW : ∀ i, qs i < width a o h w r := fun i => by have := hqw i; unfold width; omega
  have hinj : Function.Injective qs := by
    intro i j hij
    exact Fin.cast_injective _ (hd (Fin.ext hij))
  have hv : (∀ i, qs i < width a o h w r) ∧ Function.Injective qs := ⟨hqW, hinj⟩
  have hge : ∀ z (i : Fin (width a o h w r)), w ≤ i.val → setBits x qs z i = x i :=
    fun z i hi => w4g_setBits_ne x qs z i (fun l hl => by have := hqw l; omega)
  have hdec2 : ∀ z, (dec a o h w r (setBits x qs z)).2 = (dec a o h w r x).2 := by
    intro z
    funext k
    simp only [dec]
    congr 1
    funext j
    apply hge
    show w ≤ regQ a o h w k j
    unfold regQ slot
    omega
  have hplaced : ∀ z, (setBits x qs z = place a o (dec a o h w r (setBits x qs z))) ↔
      (x = place a o (dec a o h w r x)) := by
    intro z
    rw [w4g_placed_iff, w4g_placed_iff]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    rw [hge z i hi, w4g_place_ge _ _ _ _ (hdec2 z) i hi]
  let xw : Fin w → Bool := fun i => x ⟨i.val, by unfold width; omega⟩
  have hdec : ∀ z, dec a o h w r (setBits x qs z) =
      (BitVec.ofFnLE (setBits xw qs z), (dec a o h w r x).2) := fun z => Prod.ext rfl (hdec2 z)
  unfold applyMat
  rw [if_pos hv]
  simp only [emb]
  by_cases hx : x = place a o (dec a o h w r x)
  · rw [if_pos hx]
    rw [Finset.sum_congr rfl (fun z _ => by rw [if_pos ((hplaced z).mpr hx), hdec z])]
    set R := (dec a o h w r x).2
    have hX : (dec a o h w r x).1 = BitVec.ofFnLE xw := rfl
    rw [hX, ← (w4gE w).sum_comp]
    have hq' : (fun i => (⟨qs (Fin.cast (arity_symm gg).symm i), hqw _⟩ : Fin w)) = qb := by
      funext i
      rfl
    have hB := w4g_applyMat (gateMat (GatesA.idx.symm gg)) (Gates.Matrices.mat gg) (arity_symm gg).symm
      (w4g_hU gg _ rfl _) qs hqw hinj (fun y => Φ (BitVec.ofFnLE y, R)) xw
    rw [hq'] at hB
    have hC : (∑ y, Crypto.onQubits (Gates.Matrices.mat gg) qb (BitVec.ofFnLE xw) ((w4gE w) y) *
        Φ ((w4gE w) y, R)) = applyMat (gateMat (GatesA.idx.symm gg)) qs (fun y => Φ (BitVec.ofFnLE y, R)) xw :=
      hB.symm
    rw [hC]
    unfold applyMat
    rw [if_pos ⟨hqw, hinj⟩]
    apply Finset.sum_congr rfl
    intro z _
    congr 2
    funext i
    rw [w4g_getBit _ _ (hqW i), w4g_getBit _ _ (hqw i)]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (fun h' => hx ((hplaced z).mp h')), mul_zero]

theorem gate_step (a o w r : ℕ) (C : QuantumCircuit G) (O : Option Circuit) (g : Placed w G)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    runOps O (width a o C.otherQubits w r) (compileStep a o C.otherQubits w r (.gate g)) (emb a o Φ) =
      emb a o ((Template.Step.gate (r := r) g).matrix C *ᵥ Φ) := by
  funext x
  obtain ⟨gg, qb, hd⟩ := g
  simp only [compileStep, runOps]
  rw [w4g_gate a o C.otherQubits w r gg qb hd Φ x]
  have hF : (fun p : BitVec w × (Fin r → BitVec C.otherQubits) =>
      ∑ q1 : BitVec w, Crypto.onQubits (Gates.Matrices.mat gg) qb p.1 q1 * Φ (q1, p.2)) =
      (Template.Step.gate (r := r) (⟨gg, qb, hd⟩ : Placed w G)).matrix C *ᵥ Φ := by
    funext p
    simp only [Template.Step.matrix, Placed.operator, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hF]

end QA

end

#print axioms QA.gate_step
