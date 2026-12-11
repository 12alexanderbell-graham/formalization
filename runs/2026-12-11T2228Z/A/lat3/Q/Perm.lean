import QA.Iface

/-! # Elementary gates of reader A as permutations of basis strings (writer W2, run 2026-12-11T2228Z)

On qubits that are distinct qubits of the register, reader A's NOT, CNOT and Toffoli act on a state by permuting
basis strings (`applyMat` of a permutation matrix of an involution). Statements fixed by the orchestrator; do not change
them. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

variable {O : Option Circuit} {m : ℕ}

/-! ## Helpers (writer W2) -/

/-- `applyMat` of the permutation matrix of an involution on valid qubits. -/
lemma w2_applyMat_perm {a : ℕ} (f : (Fin a → Bool) → (Fin a → Bool)) (hf : Function.Involutive f)
    (qs : Fin a → ℕ) (hqs : (∀ i, qs i < m) ∧ Function.Injective qs) (ψ : QState m) :
    applyMat (permMat f) qs ψ = fun x => ψ (setBits x qs (f fun i => getBit x (qs i))) := by
  funext x
  rw [applyMat, if_pos hqs]
  simp only [permMat]
  rw [Finset.sum_eq_single (f fun i => getBit x (qs i))]
  · rw [if_pos (hf _).symm, one_mul]
  · intro z _ hz
    rw [if_neg, zero_mul]
    intro h
    apply hz
    rw [h, hf]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma w2_setBits_hit {a : ℕ} (x : Fin m → Bool) (qs : Fin a → ℕ) (hinj : Function.Injective qs)
    (z : Fin a → Bool) (i : Fin a) (l : Fin m) (hl : qs i = l.val) : setBits x qs z l = z i := by
  have h : ∃ i, qs i = l.val := ⟨i, hl⟩
  rw [setBits, dif_pos h]
  exact congrArg z (hinj (h.choose_spec.trans hl.symm))

lemma w2_setBits_miss {a : ℕ} (x : Fin m → Bool) (qs : Fin a → ℕ) (z : Fin a → Bool) (l : Fin m)
    (h : ∀ i, qs i ≠ l.val) : setBits x qs z l = x l := by
  rw [setBits, dif_neg (fun ⟨i, hi⟩ => h i hi)]

lemma w2_getBit_fin (x : Fin m → Bool) (l : Fin m) : getBit x l.val = x l := by
  simp [getBit]

lemma w2_ext {x y : Fin m → Bool} (h : ∀ l, l < m → getBit x l = getBit y l) : x = y := by
  funext l
  have := h l.val l.isLt
  rwa [w2_getBit_fin, w2_getBit_fin] at this

lemma w2_getBit_flipAt (x : Fin m → Bool) {t : ℕ} (ht : t < m) (l : ℕ) :
    getBit (flipAt x t) l = if l = t then !getBit x l else getBit x l := by
  unfold getBit flipAt
  by_cases hl : l < m
  · by_cases e : l = t <;> simp [hl, e, ht]
  · have : l ≠ t := by omega
    simp [hl, this]

lemma w2_getBit_swapBits (x : Fin m → Bool) {i j : ℕ} (hi : i < m) (hj : j < m) (l : ℕ) :
    getBit (swapBits x i j) l = if l = i then getBit x j else if l = j then getBit x i else getBit x l := by
  unfold swapBits
  by_cases hl : l < m
  · rw [getBit, dif_pos hl]
    simp only
    split_ifs <;> simp_all [getBit]
  · have h1 : l ≠ i := by omega
    have h2 : l ≠ j := by omega
    simp [getBit, hl, h1, h2]

lemma w2_getBit_ite (b : Bool) (x y : Fin m → Bool) (l : ℕ) :
    getBit (if b then x else y) l = if b then getBit x l else getBit y l := by
  split <;> rfl

lemma w2_runOps_cons_gate (g : Gate) (qs : Fin g.arity → ℕ) (ops : List Op) (ψ : QState m) :
    runOps O m (.gate g qs :: ops) ψ = runOps O m ops (runOps O m [.gate g qs] ψ) := rfl

/-! ## The gates -/

theorem xop_apply (q : ℕ) (hq : q < m) (ψ : QState m) :
    runOps O m [xop q] ψ = fun x => ψ (flipAt x q) := by
  have hv : (∀ i, (![q] : Fin 1 → ℕ) i < m) ∧ Function.Injective (![q] : Fin 1 → ℕ) :=
    ⟨fun i => by fin_cases i; simpa using hq, Function.injective_of_subsingleton _⟩
  show applyMat matX ![q] ψ = _
  rw [matX, w2_applyMat_perm _ (fun z => by funext i; simp) _ hv]
  funext x
  congr 1
  funext l
  obtain ⟨l, hlm⟩ := l
  by_cases hl : l = q
  · subst hl
    rw [w2_setBits_hit x _ hv.2 _ 0 ⟨l, hlm⟩ rfl]
    simp [flipAt, getBit, hlm]
  · rw [w2_setBits_miss x _ _ ⟨l, hlm⟩ (fun i => by fin_cases i; simp; omega)]
    simp [flipAt, hl]

theorem cnot_apply (c t : ℕ) (hc : c < m) (ht : t < m) (hne : c ≠ t) (ψ : QState m) :
    runOps O m [cnot c t] ψ = fun x => ψ (if getBit x c then flipAt x t else x) := by
  have hv : (∀ i, (![c, t] : Fin 2 → ℕ) i < m) ∧ Function.Injective (![c, t] : Fin 2 → ℕ) := by
    refine ⟨fun i => by fin_cases i <;> simpa, fun i j h => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  have hf : Function.Involutive
      (fun (z : Fin 2 → Bool) (i : Fin 2) => if i = 1 then xor (z 1) (z 0) else z i) := by
    intro z; funext i
    by_cases hi : i = 1 <;> simp [hi]
  show applyMat matCNOT ![c, t] ψ = _
  rw [matCNOT, w2_applyMat_perm _ hf _ hv]
  funext x
  congr 1
  funext l
  obtain ⟨l, hlm⟩ := l
  by_cases h1 : l = c
  · subst h1
    rw [w2_setBits_hit x _ hv.2 _ 0 ⟨l, hlm⟩ rfl]
    have e : getBit x l = x ⟨l, hlm⟩ := w2_getBit_fin x ⟨l, hlm⟩
    cases hb : x ⟨l, hlm⟩ <;> simp [hb, e, flipAt, hne, ite_apply]
  by_cases h2 : l = t
  · subst h2
    rw [w2_setBits_hit x _ hv.2 _ 1 ⟨l, hlm⟩ rfl]
    have e : getBit x l = x ⟨l, hlm⟩ := w2_getBit_fin x ⟨l, hlm⟩
    cases hb : getBit x c <;> simp [hb, e, flipAt, ite_apply]
  · rw [w2_setBits_miss x _ _ ⟨l, hlm⟩ (fun i => by fin_cases i <;> simp <;> omega)]
    cases hb : getBit x c <;> simp [flipAt, h2, ite_apply]

theorem tof_apply (c₁ c₂ t : ℕ) (h₁ : c₁ < m) (h₂ : c₂ < m) (ht : t < m) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t)
    (h2t : c₂ ≠ t) (ψ : QState m) :
    runOps O m [tof c₁ c₂ t] ψ = fun x => ψ (if getBit x c₁ && getBit x c₂ then flipAt x t else x) := by
  have hv : (∀ i, (![c₁, c₂, t] : Fin 3 → ℕ) i < m) ∧ Function.Injective (![c₁, c₂, t] : Fin 3 → ℕ) := by
    refine ⟨fun i => by fin_cases i <;> simpa, fun i j h => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  have hf : Function.Involutive
      (fun (z : Fin 3 → Bool) (i : Fin 3) => if i = 2 then xor (z 2) (z 0 && z 1) else z i) := by
    intro z; funext i
    by_cases hi : i = 2 <;> simp [hi]
  show applyMat matToffoli ![c₁, c₂, t] ψ = _
  rw [matToffoli, w2_applyMat_perm _ hf _ hv]
  funext x
  congr 1
  funext l
  obtain ⟨l, hlm⟩ := l
  by_cases e1 : l = c₁
  · subst e1
    rw [w2_setBits_hit x _ hv.2 _ 0 ⟨l, hlm⟩ rfl]
    have e : getBit x l = x ⟨l, hlm⟩ := w2_getBit_fin x ⟨l, hlm⟩
    cases hb : x ⟨l, hlm⟩ <;> cases hb' : getBit x c₂ <;> simp [hb, hb', e, flipAt, h1t, ite_apply]
  by_cases e2 : l = c₂
  · subst e2
    rw [w2_setBits_hit x _ hv.2 _ 1 ⟨l, hlm⟩ rfl]
    have e : getBit x l = x ⟨l, hlm⟩ := w2_getBit_fin x ⟨l, hlm⟩
    cases hb : getBit x c₁ <;> cases hb' : x ⟨l, hlm⟩ <;> simp [hb, hb', e, flipAt, h2t, ite_apply]
  by_cases e3 : l = t
  · subst e3
    rw [w2_setBits_hit x _ hv.2 _ 2 ⟨l, hlm⟩ rfl]
    have e : getBit x l = x ⟨l, hlm⟩ := w2_getBit_fin x ⟨l, hlm⟩
    cases hb : getBit x c₁ <;> cases hb' : getBit x c₂ <;> simp [hb, hb', e, flipAt, ite_apply]
  · rw [w2_setBits_miss x _ _ ⟨l, hlm⟩ (fun i => by fin_cases i <;> simp <;> omega)]
    cases hb : getBit x c₁ <;> cases hb' : getBit x c₂ <;> simp [flipAt, e3, ite_apply]

theorem swapOps_apply (i j : ℕ) (hi : i < m) (hj : j < m) (hne : i ≠ j) (ψ : QState m) :
    runOps O m (swapOps i j) ψ = fun x => ψ (swapBits x i j) := by
  show runOps O m [cnot i j] (runOps O m [cnot j i] (runOps O m [cnot i j] ψ)) = _
  rw [cnot_apply i j hi hj hne ψ, cnot_apply j i hj hi hne.symm, cnot_apply i j hi hj hne]
  funext x
  congr 1
  apply w2_ext
  intro l hl
  simp only [w2_getBit_ite, w2_getBit_flipAt _ hi, w2_getBit_flipAt _ hj, w2_getBit_swapBits _ hi hj, hne,
    Ne.symm hne, if_false, if_true]
  by_cases e1 : l = i
  · subst e1
    cases getBit x l <;> cases getBit x j <;> simp [hne]
  by_cases e2 : l = j
  · subst e2
    cases getBit x i <;> cases getBit x l <;> simp [hne, Ne.symm hne]
  · cases getBit x i <;> cases getBit x j <;> simp [e1, e2]

theorem fredkin_apply (c i j : ℕ) (hc : c < m) (hi : i < m) (hj : j < m) (hci : c ≠ i) (hcj : c ≠ j)
    (hij : i ≠ j) (ψ : QState m) :
    runOps O m (fredkin c i j) ψ = fun x => ψ (if getBit x c then swapBits x i j else x) := by
  show runOps O m [cnot j i] (runOps O m [tof c i j] (runOps O m [cnot j i] ψ)) = _
  rw [cnot_apply j i hj hi hij.symm ψ, tof_apply c i j hc hi hj hci hcj hij, cnot_apply j i hj hi hij.symm]
  funext x
  congr 1
  apply w2_ext
  intro l hl
  simp only [w2_getBit_ite, w2_getBit_flipAt _ hi, w2_getBit_flipAt _ hj, w2_getBit_swapBits _ hi hj, hij,
    Ne.symm hij, hci, hcj, Ne.symm hci, Ne.symm hcj, if_false, if_true]
  by_cases e1 : l = i
  · subst e1
    cases getBit x c <;> cases getBit x l <;> cases getBit x j <;> simp [hij]
  by_cases e2 : l = j
  · subst e2
    cases getBit x c <;> cases getBit x i <;> cases getBit x l <;> simp [hij, Ne.symm hij]
  · cases getBit x c <;> cases getBit x i <;> cases getBit x j <;> simp [e1, e2]

end QA

end

#print axioms QA.xop_apply
#print axioms QA.cnot_apply
#print axioms QA.tof_apply
#print axioms QA.swapOps_apply
#print axioms QA.fredkin_apply
