import QA.Perm
import QA.Unitary

/-! # Template call step (writer W5, run 2026-12-11T2228Z). Statement fixed by the orchestrator.

The given circuit `D` is reader A's; `toFrozen D` is its frozen image, with `a = D.nIn`, `o = D.nOut` and
`D.nQubits - D.nIn - D.nOut` other qubits.

Bookkeeping of the proof. The exchanges `sw` of `callOps` are disjoint transpositions (`ins ++ outs` is `Nodup`, the
template qubits are `< w`, the slots of block `k` are `≥ w` and distinct): on states they act as `ψ ↦ ψ ∘ S` with
`S = w5_swapAll (w5_pairs …)`. The whole step is therefore
`ψ' x = ∑ z, U (blk x) z * ψ (Y x z)` with `blk x j = (S x)[slot k j]` and `Y x z = S (setBits (S x) (block k) z)`.
In `Y x z` the template qubit `ins[i]` holds `z i`, `outs[j]` holds `z (a + j)`, the register bits of block `k` hold
`z (a + o + j)`, and every other qubit (in particular every scratch qubit and ancilla) holds what it holds in `x`.
So `z ↦ dec (Y x z)` is injective, hits every `q` with a nonzero matrix entry, and `U (blk x) z` is the frozen entry
(`unitary_eq`; when the input bits differ both vanish, by `unitary_input`). -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

/-! ## Lists of operations, exchanges, `setBits` -/

theorem w5_runOps_append (O : Option Circuit) (m : ℕ) (l₁ l₂ : List Op) (ψ : QState m) :
    runOps O m (l₁ ++ l₂) ψ = runOps O m l₂ (runOps O m l₁ ψ) := by
  induction l₁ generalizing ψ with
  | nil => rfl
  | cons op l ih =>
    cases op with
    | gate g qs => exact ih _
    | measure q => exact ih _
    | call inv off => exact ih _

/-- Exchanges along a list of pairs of qubits, as a map of basis strings. -/
def w5_swapAll {m : ℕ} (l : List (ℕ × ℕ)) (x : Fin m → Bool) : Fin m → Bool :=
  l.foldr (fun p y => swapBits y p.1 p.2) x

theorem w5_runOps_swaps (O : Option Circuit) (m : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2) (ψ : QState m) :
    runOps O m (l.flatMap fun p => swapOps p.1 p.2) ψ = fun x => ψ (w5_swapAll l x) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons p l ih =>
    have hp := hl p (by simp)
    rw [List.flatMap_cons, w5_runOps_append, swapOps_apply p.1 p.2 hp.1 hp.2.1 hp.2.2,
      ih (fun q hq => hl q (by simp [hq]))]
    rfl

theorem w5_getBit_val {m : ℕ} (x : Fin m → Bool) (i : Fin m) : getBit x i.val = x i := by
  simp [getBit, i.isLt]

theorem w5_getBit_swapBits {m : ℕ} (y : Fin m → Bool) {i j : ℕ} (hi : i < m) (hj : j < m) (q : ℕ) :
    getBit (swapBits y i j) q =
      if q = i then getBit y j else if q = j then getBit y i else getBit y q := by
  by_cases hq : q < m
  · simp only [getBit, swapBits, dif_pos hq]
  · have h1 : q ≠ i := by omega
    have h2 : q ≠ j := by omega
    simp only [getBit, swapBits, dif_neg hq, if_neg h1, if_neg h2]

/-- Two pairs share no qubit. -/
def w5_Disj (p p' : ℕ × ℕ) : Prop := p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2

theorem w5_swapAll_other {m : ℕ} (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < m ∧ p.2 < m)
    (x : Fin m → Bool) (q : ℕ) (hq : ∀ p ∈ l, q ≠ p.1 ∧ q ≠ p.2) :
    getBit (w5_swapAll l x) q = getBit x q := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := hl p (by simp)
    have hq' := hq p (by simp)
    show getBit (swapBits (w5_swapAll l x) p.1 p.2) q = _
    rw [w5_getBit_swapBits _ hp.1 hp.2, if_neg hq'.1, if_neg hq'.2]
    exact ih (fun p' h => hl p' (by simp [h])) (fun p' h => hq p' (by simp [h]))

theorem w5_swapAll_pair {m : ℕ} (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2)
    (hd : l.Pairwise w5_Disj) (x : Fin m → Bool) (p : ℕ × ℕ) (hp : p ∈ l) :
    getBit (w5_swapAll l x) p.1 = getBit x p.2 ∧ getBit (w5_swapAll l x) p.2 = getBit x p.1 := by
  induction l with
  | nil => simp at hp
  | cons p0 l ih =>
    have h0 := hl p0 (by simp)
    have hl' : ∀ p ∈ l, p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2 := fun p' h => hl p' (by simp [h])
    have hl'' : ∀ p ∈ l, p.1 < m ∧ p.2 < m := fun p' h => ⟨(hl' p' h).1, (hl' p' h).2.1⟩
    rw [List.pairwise_cons] at hd
    show getBit (swapBits (w5_swapAll l x) p0.1 p0.2) p.1 = _ ∧
      getBit (swapBits (w5_swapAll l x) p0.1 p0.2) p.2 = _
    rw [w5_getBit_swapBits _ h0.1 h0.2.1, w5_getBit_swapBits _ h0.1 h0.2.1]
    rcases List.mem_cons.mp hp with hpp | hp'
    · subst hpp
      refine ⟨?_, ?_⟩
      · rw [if_pos rfl]
        exact w5_swapAll_other l hl'' x _ (fun p' h => ⟨(hd.1 p' h).2.2.1, (hd.1 p' h).2.2.2⟩)
      · rw [if_neg (Ne.symm h0.2.2), if_pos rfl]
        exact w5_swapAll_other l hl'' x _ (fun p' h => ⟨(hd.1 p' h).1, (hd.1 p' h).2.1⟩)
    · have hD := hd.1 p hp'
      rw [if_neg (Ne.symm hD.1), if_neg (Ne.symm hD.2.2.1), if_neg (Ne.symm hD.2.1),
        if_neg (Ne.symm hD.2.2.2)]
      exact ih hl' hd.2 hp'

theorem w5_getBit_setBits {m n : ℕ} (y : Fin m → Bool) (off : ℕ) (z : Fin n → Bool) (hm : off + n ≤ m)
    (q : ℕ) : getBit (setBits y (fun j : Fin n => off + j.val) z) q =
      if hq : off ≤ q ∧ q < off + n then z ⟨q - off, by omega⟩ else getBit y q := by
  by_cases hqm : q < m
  · have e1 : getBit (setBits y (fun j : Fin n => off + j.val) z) q =
        setBits y (fun j : Fin n => off + j.val) z ⟨q, hqm⟩ := by simp only [getBit, dif_pos hqm]
    rw [e1]
    by_cases hin : off ≤ q ∧ q < off + n
    · rw [dif_pos hin]
      simp only [setBits]
      split_ifs with hh
      · congr 1
        apply Fin.ext
        have h' : off + hh.choose.val = q := hh.choose_spec
        show hh.choose.val = q - off
        omega
      · exact absurd ⟨⟨q - off, by omega⟩, by show off + (q - off) = q; omega⟩ hh
    · rw [dif_neg hin]
      simp only [setBits, getBit, dif_pos hqm]
      split_ifs with hh
      · exfalso
        obtain ⟨i, hi⟩ := hh
        have : off + i.val = q := hi
        exact hin ⟨by omega, by omega⟩
      · rfl
  · have hin : ¬ (off ≤ q ∧ q < off + n) := by omega
    rw [dif_neg hin]
    simp only [getBit, dif_neg hqm]

/-! ## Layout arithmetic -/

theorem w5_block_le {a o h w r k : ℕ} (hk : k < r) :
    w + k * (a + o + h) + (a + o + h) ≤ w + r * (a + o + h) := by
  have : (k + 1) * (a + o + h) ≤ r * (a + o + h) := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at this
  omega

theorem w5_block_lt {N k k' : ℕ} (h : k' < k) : k' * N + N ≤ k * N := by
  have : (k' + 1) * N ≤ k * N := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  exact this

theorem w5_slot0 (a o h w k j : ℕ) : slot a o h w k 0 + j = slot a o h w k j := by
  unfold slot; omega

theorem w5_ne_of_ge {w : ℕ} (l : List (Fin w)) (q : ℕ) (hq : w ≤ q) :
    ∀ i : Fin l.length, (l.get i).val ≠ q := fun i => by
  have := (l.get i).isLt
  omega

theorem w5_regQ_out {a o h w k k' : ℕ} (hkk : k' ≠ k) (j : ℕ) (hj : j < h) (n : ℕ) (hn : n = a + o + h) :
    regQ a o h w k' j < slot a o h w k 0 ∨ slot a o h w k 0 + n ≤ regQ a o h w k' j := by
  unfold regQ slot
  rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
  · left
    have := w5_block_lt (N := a + o + h) hlt
    omega
  · right
    have := w5_block_lt (N := a + o + h) hlt
    omega

/-! ## The exchanges of a call -/

/-- The pairs exchanged by a call on register `k`. -/
def w5_pairs (a o h w k : ℕ) (ins outs : List (Fin w)) : List (ℕ × ℕ) :=
  (List.finRange ins.length).map (fun i => ((ins.get i).val, slot a o h w k i.val)) ++
    (List.finRange outs.length).map (fun j => ((outs.get j).val, slot a o h w k (a + j.val)))

theorem w5_mem_pairs {a o h w k : ℕ} {ins outs : List (Fin w)} {p : ℕ × ℕ} :
    p ∈ w5_pairs a o h w k ins outs ↔
      (∃ i : Fin ins.length, ((ins.get i).val, slot a o h w k i.val) = p) ∨
      ∃ j : Fin outs.length, ((outs.get j).val, slot a o h w k (a + j.val)) = p := by
  simp only [w5_pairs, List.mem_append, List.mem_map, List.mem_finRange, true_and]

theorem w5_pairs_ok {a o h w r k : ℕ} {ins outs : List (Fin w)} (hk : k < r) (hins : ins.length = a)
    (houts : outs.length = o) (p : ℕ × ℕ) (hp : p ∈ w5_pairs a o h w k ins outs) :
    p.1 < width a o h w r ∧ p.2 < width a o h w r ∧ p.1 ≠ p.2 := by
  have hb := w5_block_le (a := a) (o := o) (h := h) (w := w) hk
  rcases w5_mem_pairs.mp hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have h1 := (ins.get i).isLt
    have h2 := i.isLt
    dsimp only
    unfold width slot
    refine ⟨by omega, by omega, by omega⟩
  · have h1 := (outs.get j).isLt
    have h2 := j.isLt
    dsimp only
    unfold width slot
    refine ⟨by omega, by omega, by omega⟩

theorem w5_pairs_disj {a o h w k : ℕ} {ins outs : List (Fin w)} (hins : ins.length = a)
    (hnd : (ins ++ outs).Nodup) : (w5_pairs a o h w k ins outs).Pairwise w5_Disj := by
  obtain ⟨hi, ho, hio⟩ := List.nodup_append.mp hnd
  unfold w5_pairs
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨(List.nodup_finRange _).imp ?_, (List.nodup_finRange _).imp ?_, ?_⟩
  · intro i i' hne
    have e1 : (ins.get i).val ≠ (ins.get i').val := fun e => hne (hi.get_inj_iff.mp (Fin.ext e))
    have e2 : i.val ≠ i'.val := fun e => hne (Fin.ext e)
    have := (ins.get i).isLt
    have := (ins.get i').isLt
    unfold w5_Disj slot
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro j j' hne
    have e1 : (outs.get j).val ≠ (outs.get j').val := fun e => hne (ho.get_inj_iff.mp (Fin.ext e))
    have e2 : j.val ≠ j'.val := fun e => hne (Fin.ext e)
    have := (outs.get j).isLt
    have := (outs.get j').isLt
    unfold w5_Disj slot
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro p hp p' hp'
    rw [List.mem_map] at hp hp'
    obtain ⟨i, -, rfl⟩ := hp
    obtain ⟨j, -, rfl⟩ := hp'
    have e1 : (ins.get i).val ≠ (outs.get j).val := fun e =>
      hio _ (List.mem_iff_get.mpr ⟨i, rfl⟩) _ (List.mem_iff_get.mpr ⟨j, rfl⟩) (Fin.ext e)
    have := (ins.get i).isLt
    have := (outs.get j).isLt
    have := i.isLt
    unfold w5_Disj slot
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

section Bits

variable {a o h w r k n : ℕ} {ins outs : List (Fin w)}

theorem w5_S_ins (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hnd : (ins ++ outs).Nodup) (y : Fin (width a o h w r) → Bool) (i : ℕ) (hi : i < ins.length) :
    getBit (w5_swapAll (w5_pairs a o h w k ins outs) y) (ins.get ⟨i, hi⟩).val =
        getBit y (slot a o h w k i) ∧
      getBit (w5_swapAll (w5_pairs a o h w k ins outs) y) (slot a o h w k i) =
        getBit y (ins.get ⟨i, hi⟩).val :=
  w5_swapAll_pair _ (w5_pairs_ok hk hins houts) (w5_pairs_disj hins hnd) y
    ((ins.get ⟨i, hi⟩).val, slot a o h w k i) (w5_mem_pairs.mpr (Or.inl ⟨⟨i, hi⟩, rfl⟩))

theorem w5_S_outs (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hnd : (ins ++ outs).Nodup) (y : Fin (width a o h w r) → Bool) (j : ℕ) (hj : j < outs.length) :
    getBit (w5_swapAll (w5_pairs a o h w k ins outs) y) (outs.get ⟨j, hj⟩).val =
        getBit y (slot a o h w k (a + j)) ∧
      getBit (w5_swapAll (w5_pairs a o h w k ins outs) y) (slot a o h w k (a + j)) =
        getBit y (outs.get ⟨j, hj⟩).val :=
  w5_swapAll_pair _ (w5_pairs_ok hk hins houts) (w5_pairs_disj hins hnd) y
    ((outs.get ⟨j, hj⟩).val, slot a o h w k (a + j)) (w5_mem_pairs.mpr (Or.inr ⟨⟨j, hj⟩, rfl⟩))

theorem w5_S_other (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (y : Fin (width a o h w r) → Bool) (q : ℕ)
    (h1 : ∀ i : Fin ins.length, (ins.get i).val ≠ q) (h2 : ∀ j : Fin outs.length, (outs.get j).val ≠ q)
    (h3 : ∀ j < a + o, slot a o h w k j ≠ q) :
    getBit (w5_swapAll (w5_pairs a o h w k ins outs) y) q = getBit y q := by
  refine w5_swapAll_other _ (fun p hp => ⟨(w5_pairs_ok hk hins houts p hp).1,
    (w5_pairs_ok hk hins houts p hp).2.1⟩) y q ?_
  intro p hp
  rcases w5_mem_pairs.mp hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(h1 i).symm, (h3 i.val (by have := i.isLt; omega)).symm⟩
  · exact ⟨(h2 j).symm, (h3 (a + j.val) (by have := j.isLt; omega)).symm⟩

theorem w5_S_reg (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (y : Fin (width a o h w r) → Bool) (j : ℕ) (hj : a + o ≤ j) :
    getBit (w5_swapAll (w5_pairs a o h w k ins outs) y) (slot a o h w k j) = getBit y (slot a o h w k j) :=
  w5_S_other hk hins houts y (slot a o h w k j)
    (w5_ne_of_ge ins _ (by unfold slot; omega)) (w5_ne_of_ge outs _ (by unfold slot; omega))
    (fun j' hj' => by unfold slot; omega)

theorem w5_SB_in (hk : k < r) (hn : n = a + o + h) (y : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (j : ℕ) (hj : j < n) :
    getBit (setBits y (fun i : Fin n => slot a o h w k 0 + i.val) z) (slot a o h w k j) = z ⟨j, hj⟩ := by
  have hb := w5_block_le (a := a) (o := o) (h := h) (w := w) hk
  have hm : slot a o h w k 0 + n ≤ width a o h w r := by unfold slot width; omega
  have hc : slot a o h w k 0 ≤ slot a o h w k j ∧ slot a o h w k j < slot a o h w k 0 + n := by
    unfold slot; omega
  rw [w5_getBit_setBits y (slot a o h w k 0) z hm, dif_pos hc]
  congr 1
  apply Fin.ext
  show slot a o h w k j - slot a o h w k 0 = j
  unfold slot; omega

theorem w5_SB_out (hk : k < r) (hn : n = a + o + h) (y : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (q : ℕ) (hq : q < slot a o h w k 0 ∨ slot a o h w k 0 + n ≤ q) :
    getBit (setBits y (fun i : Fin n => slot a o h w k 0 + i.val) z) q = getBit y q := by
  have hb := w5_block_le (a := a) (o := o) (h := h) (w := w) hk
  have hm : slot a o h w k 0 + n ≤ width a o h w r := by unfold slot width; omega
  have hc : ¬ (slot a o h w k 0 ≤ q ∧ q < slot a o h w k 0 + n) := by omega
  rw [w5_getBit_setBits y (slot a o h w k 0) z hm, dif_neg hc]

/-- The basis string seen by the state before the call (`ψ' x = ∑ z, U (blk x) z * ψ (w5_Y x z)`). -/
def w5_Y (a o h w k : ℕ) (ins outs : List (Fin w)) {m n : ℕ} (x : Fin m → Bool) (z : Fin n → Bool) :
    Fin m → Bool :=
  w5_swapAll (w5_pairs a o h w k ins outs)
    (setBits (w5_swapAll (w5_pairs a o h w k ins outs) x) (fun j : Fin n => slot a o h w k 0 + j.val) z)

theorem w5_Y_ins (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hnd : (ins ++ outs).Nodup) (hn : n = a + o + h) (x : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (i : ℕ) (hi : i < ins.length) :
    getBit (w5_Y a o h w k ins outs x z) (ins.get ⟨i, hi⟩).val = z ⟨i, by omega⟩ := by
  unfold w5_Y
  rw [(w5_S_ins hk hins houts hnd _ i hi).1, w5_SB_in hk hn _ z i (by omega)]

theorem w5_Y_outs (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hnd : (ins ++ outs).Nodup) (hn : n = a + o + h) (x : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (j : ℕ) (hj : j < outs.length) :
    getBit (w5_Y a o h w k ins outs x z) (outs.get ⟨j, hj⟩).val = z ⟨a + j, by omega⟩ := by
  unfold w5_Y
  rw [(w5_S_outs hk hins houts hnd _ j hj).1, w5_SB_in hk hn _ z (a + j) (by omega)]

theorem w5_Y_other (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hn : n = a + o + h) (x : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (q : ℕ) (h1 : ∀ i : Fin ins.length, (ins.get i).val ≠ q)
    (h2 : ∀ j : Fin outs.length, (outs.get j).val ≠ q)
    (hq : q < slot a o h w k 0 ∨ slot a o h w k 0 + n ≤ q) :
    getBit (w5_Y a o h w k ins outs x z) q = getBit x q := by
  have h3 : ∀ j < a + o, slot a o h w k j ≠ q := by
    intro j hj
    unfold slot at hq ⊢
    omega
  unfold w5_Y
  rw [w5_S_other hk hins houts _ q h1 h2 h3, w5_SB_out hk hn _ z q hq, w5_S_other hk hins houts _ q h1 h2 h3]

theorem w5_Y_scratch (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hnd : (ins ++ outs).Nodup) (hn : n = a + o + h) (x : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (j : ℕ) (hj : j < a + o) :
    getBit (w5_Y a o h w k ins outs x z) (slot a o h w k j) = getBit x (slot a o h w k j) := by
  unfold w5_Y
  by_cases hja : j < a
  · have hi : j < ins.length := by omega
    have hout : (ins.get ⟨j, hi⟩).val < slot a o h w k 0 ∨
        slot a o h w k 0 + n ≤ (ins.get ⟨j, hi⟩).val := by
      have := (ins.get ⟨j, hi⟩).isLt
      left
      unfold slot
      omega
    rw [(w5_S_ins hk hins houts hnd _ j hi).2, w5_SB_out hk hn _ z _ hout,
      (w5_S_ins hk hins houts hnd _ j hi).1]
  · obtain ⟨j', rfl⟩ : ∃ j', j = a + j' := ⟨j - a, by omega⟩
    have hi : j' < outs.length := by omega
    have hout : (outs.get ⟨j', hi⟩).val < slot a o h w k 0 ∨
        slot a o h w k 0 + n ≤ (outs.get ⟨j', hi⟩).val := by
      have := (outs.get ⟨j', hi⟩).isLt
      left
      unfold slot
      omega
    rw [(w5_S_outs hk hins houts hnd _ j' hi).2, w5_SB_out hk hn _ z _ hout,
      (w5_S_outs hk hins houts hnd _ j' hi).1]

theorem w5_Y_reg (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hn : n = a + o + h) (x : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (j : ℕ) (hj1 : a + o ≤ j) (hj : j < n) :
    getBit (w5_Y a o h w k ins outs x z) (slot a o h w k j) = z ⟨j, hj⟩ := by
  unfold w5_Y
  rw [w5_S_reg hk hins houts _ j hj1, w5_SB_in hk hn _ z j hj]

/-- Qubits outside the template qubits and the register bits (scratch qubits and ancillas). -/
def w5_isData (a o h w r q : ℕ) : Prop :=
  q < w ∨ ((q - w) / (a + o + h) < r ∧ a + o ≤ (q - w) % (a + o + h) ∧ q < w + r * (a + o + h))

theorem w5_dec_fst (x : Fin (width a o h w r) → Bool) (t : ℕ) (ht : t < w) :
    (dec a o h w r x).1[t] = getBit x t := by
  have ht' : t < width a o h w r := by unfold width; omega
  simp only [dec, BitVec.getElem_ofFnLE, getBit, dif_pos ht']

theorem w5_dec_snd (x : Fin (width a o h w r) → Bool) (k' : Fin r) (j : ℕ) (hj : j < h) :
    ((dec a o h w r x).2 k')[j] = getBit x (regQ a o h w k' j) := by
  simp only [dec, BitVec.getElem_ofFnLE, getBit, dif_pos (regQ_lt k'.isLt hj)]

theorem w5_place_dec_data (x : Fin (width a o h w r) → Bool) (i : Fin (width a o h w r))
    (hd : w5_isData a o h w r i.val) : place a o (dec a o h w r x) i = x i := by
  simp only [place]
  by_cases h1 : i.val < w
  · rw [if_pos h1, BitVec.getLsbD_eq_getElem h1, w5_dec_fst x _ h1, w5_getBit_val]
  · rw [if_neg h1]
    have hd' := hd.resolve_left h1
    rw [dif_pos hd'.1, if_pos hd'.2]
    have hN : 0 < a + o + h := by
      rcases Nat.eq_zero_or_pos (a + o + h) with h0 | h0
      · have := hd'.2.2
        rw [h0, Nat.mul_zero] at this
        omega
      · exact h0
    have hmod := Nat.mod_lt (i.val - w) hN
    have hj : (i.val - w) % (a + o + h) - (a + o) < h := by omega
    rw [BitVec.getLsbD_eq_getElem hj, w5_dec_snd x _ _ hj]
    have hdm := Nat.div_add_mod' (i.val - w) (a + o + h)
    have e : regQ a o h w ((i.val - w) / (a + o + h)) ((i.val - w) % (a + o + h) - (a + o)) = i.val := by
      unfold regQ slot
      have := hd'.2.1
      omega
    exact (congrArg (getBit x) e).trans (w5_getBit_val x i)

theorem w5_place_dec_non (x : Fin (width a o h w r) → Bool) (i : Fin (width a o h w r))
    (hd : ¬ w5_isData a o h w r i.val) : place a o (dec a o h w r x) i = false := by
  simp only [place]
  have h1 : ¬ i.val < w := fun h1 => hd (Or.inl h1)
  rw [if_neg h1]
  by_cases h2 : (i.val - w) / (a + o + h) < r
  · rw [dif_pos h2, if_neg]
    intro h3
    exact hd (Or.inr ⟨h2, h3⟩)
  · rw [dif_neg h2]

theorem w5_place_of_agree (x y : Fin (width a o h w r) → Bool)
    (hxy : ∀ i : Fin (width a o h w r), ¬ w5_isData a o h w r i.val → y i = x i)
    (hx : x = place a o (dec a o h w r x)) : y = place a o (dec a o h w r y) := by
  funext i
  by_cases hd : w5_isData a o h w r i.val
  · rw [w5_place_dec_data y i hd]
  · rw [w5_place_dec_non y i hd, hxy i hd]
    have := congrFun hx i
    rwa [w5_place_dec_non x i hd] at this

theorem w5_Y_agree (hk : k < r) (hins : ins.length = a) (houts : outs.length = o)
    (hnd : (ins ++ outs).Nodup) (hn : n = a + o + h) (x : Fin (width a o h w r) → Bool)
    (z : Fin n → Bool) (i : Fin (width a o h w r)) (hi : ¬ w5_isData a o h w r i.val) :
    w5_Y a o h w k ins outs x z i = x i := by
  rw [← w5_getBit_val (w5_Y a o h w k ins outs x z) i, ← w5_getBit_val x i]
  have hw : w ≤ i.val := by
    by_contra hc
    exact hi (Or.inl (by omega))
  have hb := w5_block_le (a := a) (o := o) (h := h) (w := w) hk
  by_cases hq : i.val < slot a o h w k 0 ∨ slot a o h w k 0 + n ≤ i.val
  · exact w5_Y_other hk hins houts hn x z _ (w5_ne_of_ge ins _ hw) (w5_ne_of_ge outs _ hw) hq
  · have hij : i.val = slot a o h w k (i.val - slot a o h w k 0) := by
      unfold slot at hq ⊢
      omega
    have hjn : i.val - slot a o h w k 0 < n := by omega
    by_cases hjo : i.val - slot a o h w k 0 < a + o
    · rw [hij]
      exact w5_Y_scratch hk hins houts hnd hn x z _ hjo
    · exfalso
      apply hi
      generalize hj : i.val - slot a o h w k 0 = j at hij hjn hjo
      have hjN : j < a + o + h := by omega
      have hN : 0 < a + o + h := by omega
      have e : i.val - w = (a + o + h) * k + j := by
        rw [Nat.mul_comm]
        unfold slot at hij
        omega
      right
      rw [e, Nat.mul_add_div hN, Nat.div_eq_of_lt hjN, Nat.mul_add_mod, Nat.mod_eq_of_lt hjN]
      refine ⟨by omega, by omega, ?_⟩
      unfold slot at hij
      omega

end Bits

/-! ## Reader A's call matrix and the frozen call matrix -/

theorem w5_getD_map {w : ℕ} (l : List (Fin w)) (b : BitVec w) (i : ℕ) (hi : i < l.length) :
    (l.map (b[·])).getD i false = b.getLsbD (l.get ⟨i, hi⟩).val := by
  rw [List.getD_eq_getElem?_getD]
  simp [hi, BitVec.getLsbD_eq_getElem]

theorem w5_join_ins {G' : Type} [Gates G'] (C : QuantumCircuit G') {w : ℕ} (ins outs : List (Fin w))
    (b : BitVec w) (hh : BitVec C.otherQubits) (hins : ins.length = C.inputQubits) (i : ℕ)
    (hi : i < ins.length) :
    (C.join (ins.map (b[·])) (outs.map (b[·])) hh).getLsbD i = b.getLsbD (ins.get ⟨i, hi⟩).val := by
  have h1 : i < C.inputQubits + C.outputQubits + C.otherQubits := by omega
  have hc : i < C.inputQubits := by omega
  rw [BitVec.getLsbD_eq_getElem h1]
  simp only [QuantumCircuit.join, BitVec.getElem_ofFnLE, hc, ↓reduceIte]
  exact w5_getD_map ins b i hi

theorem w5_join_outs {G' : Type} [Gates G'] (C : QuantumCircuit G') {w : ℕ} (ins outs : List (Fin w))
    (b : BitVec w) (hh : BitVec C.otherQubits) (houts : outs.length = C.outputQubits) (j : ℕ)
    (hj : j < outs.length) :
    (C.join (ins.map (b[·])) (outs.map (b[·])) hh).getLsbD (C.inputQubits + j) =
      b.getLsbD (outs.get ⟨j, hj⟩).val := by
  have h1 : C.inputQubits + j < C.inputQubits + C.outputQubits + C.otherQubits := by omega
  have hc1 : ¬ (C.inputQubits + j < C.inputQubits) := by omega
  have hc2 : C.inputQubits + j < C.inputQubits + C.outputQubits := by omega
  rw [BitVec.getLsbD_eq_getElem h1]
  simp only [QuantumCircuit.join, BitVec.getElem_ofFnLE, hc1, hc2, ↓reduceIte, Nat.add_sub_cancel_left]
  exact w5_getD_map outs b j hj

theorem w5_join_reg {G' : Type} [Gates G'] (C : QuantumCircuit G') (xs ys : List Bool)
    (hh : BitVec C.otherQubits) (j : ℕ) (hj : j < C.otherQubits) :
    (C.join xs ys hh).getLsbD (C.inputQubits + C.outputQubits + j) = hh.getLsbD j := by
  have h1 : C.inputQubits + C.outputQubits + j < C.inputQubits + C.outputQubits + C.otherQubits := by
    omega
  have hc1 : ¬ (C.inputQubits + C.outputQubits + j < C.inputQubits) := by omega
  have hc2 : ¬ (C.inputQubits + C.outputQubits + j < C.inputQubits + C.outputQubits) := by omega
  rw [BitVec.getLsbD_eq_getElem h1]
  simp only [QuantumCircuit.join, BitVec.getElem_ofFnLE, hc1, hc2, ↓reduceIte, Nat.add_sub_cancel_left]

theorem w5_toBV_join (D : Circuit) (hreg : D.nIn + D.nOut ≤ D.nQubits)
    (hn : D.nQubits = D.nIn + D.nOut + (toFrozen D).otherQubits) {w r : ℕ}
    (ins outs : List (Fin w)) (hins : ins.length = D.nIn) (houts : outs.length = D.nOut) (k : Fin r)
    (p : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits)) (u : Fin D.nQubits → Bool)
    (h1 : ∀ i (hi : i < ins.length), u ⟨i, by omega⟩ = p.1.getLsbD (ins.get ⟨i, hi⟩).val)
    (h2 : ∀ j (hj : j < outs.length), u ⟨D.nIn + j, by omega⟩ = p.1.getLsbD (outs.get ⟨j, hj⟩).val)
    (h3 : ∀ j (hj : j < (toFrozen D).otherQubits), u ⟨D.nIn + D.nOut + j, by omega⟩ = (p.2 k).getLsbD j) :
    toBV (toFrozen_width D hreg) u =
      (toFrozen D).join (ins.map (p.1[·])) (outs.map (p.1[·])) (p.2 k) := by
  have e1 : (toFrozen D).inputQubits = D.nIn := rfl
  have e2 : (toFrozen D).outputQubits = D.nOut := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : (toBV (toFrozen_width D hreg) u).getLsbD i = u ⟨i, by omega⟩ := by
    rw [BitVec.getLsbD_eq_getElem hi]
    simp only [toBV, BitVec.getElem_ofFnLE, Fin.cast_mk]
  rw [e]
  by_cases ha : i < D.nIn
  · rw [h1 i (by omega)]
    exact (w5_join_ins (toFrozen D) ins outs p.1 (p.2 k) hins i (by omega)).symm
  · by_cases ho : i < D.nIn + D.nOut
    · obtain ⟨j, rfl⟩ : ∃ j, i = D.nIn + j := ⟨i - D.nIn, by omega⟩
      rw [h2 j (by omega)]
      exact (w5_join_outs (toFrozen D) ins outs p.1 (p.2 k) houts j (by omega)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = D.nIn + D.nOut + j := ⟨i - (D.nIn + D.nOut), by omega⟩
      rw [h3 j (by omega)]
      exact (w5_join_reg (toFrozen D) _ _ (p.2 k) j (by omega)).symm

/-- One entry of reader A's call matrix is the frozen call matrix's entry, when the bit strings spell the template
states (`hu`, `hv`), the other registers agree, and the template qubits outside `outs` can differ only where the input
bits differ (where both entries vanish). -/
theorem w5_entry (D : Circuit) (hD : WellFormed D) {w r : ℕ} (inv : Bool) (ins outs : List (Fin w))
    (k : Fin r) (p q : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits)) (u v : Fin D.nQubits → Bool)
    (hu : toBV (toFrozen_width D hD.regs) u =
      (toFrozen D).join (ins.map (p.1[·])) (outs.map (p.1[·])) (p.2 k))
    (hv : toBV (toFrozen_width D hD.regs) v =
      (toFrozen D).join (ins.map (q.1[·])) (outs.map (q.1[·])) (q.2 k))
    (h2 : ∀ k' ≠ k, p.2 k' = q.2 k')
    (hc : ¬ (∀ i ∉ outs, p.1[i] = q.1[i]) → ∃ i : Fin D.nQubits, i.val < D.nIn ∧ u i ≠ v i) :
    (if inv then (unitaryOf D)ᴴ else unitaryOf D) u v =
      (Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) p q := by
  simp only [Template.Step.matrix, Matrix.of_apply]
  by_cases h1 : ∀ i ∉ outs, p.1[i] = q.1[i]
  · have hcnd : (∀ i ∉ outs, p.1[i] = q.1[i]) ∧ ∀ k' ≠ k, p.2 k' = q.2 k' := ⟨h1, h2⟩
    rw [if_pos hcnd, ← hu, ← hv]
    cases inv
    · rw [if_neg Bool.false_ne_true, cond_false]
      exact unitary_eq D hD.regs u v
    · rw [if_pos rfl, cond_true, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        unitary_eq D hD.regs v u]
  · have hcnd : ¬ ((∀ i ∉ outs, p.1[i] = q.1[i]) ∧ ∀ k' ≠ k, p.2 k' = q.2 k') := fun h => h1 h.1
    rw [if_neg hcnd]
    obtain ⟨i, hi, hne⟩ := hc h1
    cases inv
    · rw [if_neg Bool.false_ne_true]
      by_contra H
      exact hne (unitary_input D hD u v H i hi)
    · rw [if_pos rfl, Matrix.conjTranspose_apply, star_eq_zero]
      by_contra H
      exact hne (unitary_input D hD v u H i hi).symm

/-- The coefficient of `z` in the compiled call is the frozen call matrix's entry. -/
theorem w5_term (D : Circuit) (hD : WellFormed D) {w r : ℕ} (inv : Bool) (ins outs : List (Fin w))
    (k : Fin r) (hins : ins.length = D.nIn) (houts : outs.length = D.nOut) (hnd : (ins ++ outs).Nodup)
    (x : Fin (width D.nIn D.nOut (toFrozen D).otherQubits w r) → Bool) (z : Fin D.nQubits → Bool) :
    (if inv then (unitaryOf D)ᴴ else unitaryOf D)
        (fun i => getBit (w5_swapAll (w5_pairs D.nIn D.nOut (toFrozen D).otherQubits w k ins outs) x)
          (slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val)) z =
      (Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D)
        (dec D.nIn D.nOut (toFrozen D).otherQubits w r x)
        (dec D.nIn D.nOut (toFrozen D).otherQubits w r
          (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z)) := by
  have hreg := hD.regs
  have hn : D.nQubits = D.nIn + D.nOut + (toFrozen D).otherQubits := toFrozen_width D hreg
  have hk := k.isLt
  have hb := w5_block_le (a := D.nIn) (o := D.nOut) (h := (toFrozen D).otherQubits) (w := w) hk
  apply w5_entry D hD inv ins outs k
  · apply w5_toBV_join D hreg hn ins outs hins houts k
    · intro i hi
      dsimp only
      rw [w5_slot0, (w5_S_ins hk hins houts hnd x i hi).2,
        BitVec.getLsbD_eq_getElem (ins.get ⟨i, hi⟩).isLt, w5_dec_fst x _ (ins.get ⟨i, hi⟩).isLt]
    · intro j hj
      dsimp only
      rw [w5_slot0, (w5_S_outs hk hins houts hnd x j hj).2,
        BitVec.getLsbD_eq_getElem (outs.get ⟨j, hj⟩).isLt, w5_dec_fst x _ (outs.get ⟨j, hj⟩).isLt]
    · intro j hj
      dsimp only
      rw [w5_slot0, w5_S_reg hk hins houts x _ (by omega), BitVec.getLsbD_eq_getElem hj,
        w5_dec_snd x _ _ hj]
      rfl
  · apply w5_toBV_join D hreg hn ins outs hins houts k
    · intro i hi
      rw [BitVec.getLsbD_eq_getElem (ins.get ⟨i, hi⟩).isLt, w5_dec_fst _ _ (ins.get ⟨i, hi⟩).isLt,
        w5_Y_ins hk hins houts hnd hn x z i hi]
    · intro j hj
      rw [BitVec.getLsbD_eq_getElem (outs.get ⟨j, hj⟩).isLt, w5_dec_fst _ _ (outs.get ⟨j, hj⟩).isLt,
        w5_Y_outs hk hins houts hnd hn x z j hj]
    · intro j hj
      rw [BitVec.getLsbD_eq_getElem hj, w5_dec_snd _ _ _ hj]
      show _ = getBit _ (slot D.nIn D.nOut (toFrozen D).otherQubits w k (D.nIn + D.nOut + j))
      rw [w5_Y_reg hk hins houts hn x z _ (by omega) (by omega)]
  · intro k' hk'
    have hne : k'.val ≠ k.val := fun e => hk' (Fin.ext e)
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [w5_dec_snd _ _ _ hj, w5_dec_snd _ _ _ hj]
    have hw : w ≤ regQ D.nIn D.nOut (toFrozen D).otherQubits w k' j := by unfold regQ slot; omega
    exact (w5_Y_other hk hins houts hn x z _ (w5_ne_of_ge ins _ hw) (w5_ne_of_ge outs _ hw)
      (w5_regQ_out hne j hj _ hn)).symm
  · intro hc
    push_neg at hc
    obtain ⟨t, hto, hne⟩ := hc
    rw [Fin.getElem_fin, Fin.getElem_fin, w5_dec_fst x _ t.isLt, w5_dec_fst _ _ t.isLt] at hne
    by_cases hti : t ∈ ins
    · obtain ⟨⟨i, hi⟩, hit⟩ := List.mem_iff_get.mp hti
      subst hit
      refine ⟨⟨i, by omega⟩, by dsimp only; omega, ?_⟩
      dsimp only
      rw [w5_slot0, (w5_S_ins hk hins houts hnd x i hi).2]
      rwa [w5_Y_ins hk hins houts hnd hn x z i hi] at hne
    · exfalso
      apply hne
      symm
      apply w5_Y_other hk hins houts hn x z
      · intro i e
        exact hti (List.mem_iff_get.mpr ⟨i, Fin.ext e⟩)
      · intro j e
        exact hto (List.mem_iff_get.mpr ⟨j, Fin.ext e⟩)
      · left
        have := t.isLt
        unfold slot
        omega

/-- The compiled call, at one basis string: the sum over the call's matrix columns. -/
theorem w5_sum (D : Circuit) (hD : WellFormed D) {w r : ℕ} (inv : Bool) (ins outs : List (Fin w))
    (k : Fin r) (hins : ins.length = D.nIn) (houts : outs.length = D.nOut) (hnd : (ins ++ outs).Nodup)
    (Φ : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits) → ℂ)
    (x : Fin (width D.nIn D.nOut (toFrozen D).otherQubits w r) → Bool) :
    ∑ z : Fin D.nQubits → Bool, (if inv then (unitaryOf D)ᴴ else unitaryOf D)
        (fun i => getBit (w5_swapAll (w5_pairs D.nIn D.nOut (toFrozen D).otherQubits w k ins outs) x)
          (slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val)) z *
      emb D.nIn D.nOut Φ (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z) =
    emb D.nIn D.nOut ((Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) *ᵥ Φ) x := by
  have hreg := hD.regs
  have hn : D.nQubits = D.nIn + D.nOut + (toFrozen D).otherQubits := toFrozen_width D hreg
  have hk := k.isLt
  have hb := w5_block_le (a := D.nIn) (o := D.nOut) (h := (toFrozen D).otherQubits) (w := w) hk
  by_cases hx : x = place D.nIn D.nOut (dec D.nIn D.nOut (toFrozen D).otherQubits w r x)
  swap
  · have hR : emb D.nIn D.nOut ((Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) *ᵥ Φ) x
        = 0 := by
      rw [emb]
      exact if_neg hx
    rw [hR]
    apply Finset.sum_eq_zero
    intro z _
    have h0 : emb D.nIn D.nOut Φ (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z) = 0 := by
      rw [emb]
      exact if_neg (fun h => hx (w5_place_of_agree _ x
        (fun i hi => (w5_Y_agree hk hins houts hnd hn x z i hi).symm) h))
    rw [h0, mul_zero]
  · have hR : emb D.nIn D.nOut ((Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) *ᵥ Φ) x
        = ((Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) *ᵥ Φ)
          (dec D.nIn D.nOut (toFrozen D).otherQubits w r x) := by
      rw [emb]
      exact if_pos hx
    have hL : ∀ z : Fin D.nQubits → Bool,
        emb D.nIn D.nOut Φ (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z) =
          Φ (dec D.nIn D.nOut (toFrozen D).otherQubits w r
            (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z)) := fun z => by
      rw [emb]
      exact if_pos (w5_place_of_agree x _ (fun i hi => w5_Y_agree hk hins houts hnd hn x z i hi) hx)
    simp only [hL, hR, Matrix.mulVec, dotProduct]
    refine Fintype.sum_of_injective (fun z => dec D.nIn D.nOut (toFrozen D).otherQubits w r
      (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z)) ?_ _ _ ?_ ?_
    · -- injective
      intro z1 z2 he
      have he' : dec D.nIn D.nOut (toFrozen D).otherQubits w r
            (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z1) =
          dec D.nIn D.nOut (toFrozen D).otherQubits w r
            (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z2) := he
      funext jj
      obtain ⟨j, hj⟩ := jj
      by_cases hja : j < D.nIn
      · have hi : j < ins.length := by omega
        have key : ∀ z : Fin D.nQubits → Bool, z ⟨j, hj⟩ =
            (dec D.nIn D.nOut (toFrozen D).otherQubits w r
              (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z)).1.getLsbD
                (ins.get ⟨j, hi⟩).val := fun z => by
          rw [BitVec.getLsbD_eq_getElem (ins.get ⟨j, hi⟩).isLt, w5_dec_fst _ _ (ins.get ⟨j, hi⟩).isLt,
            w5_Y_ins hk hins houts hnd hn x z j hi]
        rw [key z1, key z2, he']
      · by_cases hjo : j < D.nIn + D.nOut
        · have hi : j - D.nIn < outs.length := by omega
          have key : ∀ z : Fin D.nQubits → Bool, z ⟨j, hj⟩ =
              (dec D.nIn D.nOut (toFrozen D).otherQubits w r
                (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z)).1.getLsbD
                  (outs.get ⟨j - D.nIn, hi⟩).val := fun z => by
            rw [BitVec.getLsbD_eq_getElem (outs.get ⟨j - D.nIn, hi⟩).isLt,
              w5_dec_fst _ _ (outs.get ⟨j - D.nIn, hi⟩).isLt, w5_Y_outs hk hins houts hnd hn x z _ hi]
            exact congrArg z (Fin.ext (by show j = D.nIn + (j - D.nIn); omega))
          rw [key z1, key z2, he']
        · have hi : j - (D.nIn + D.nOut) < (toFrozen D).otherQubits := by omega
          have key : ∀ z : Fin D.nQubits → Bool, z ⟨j, hj⟩ =
              ((dec D.nIn D.nOut (toFrozen D).otherQubits w r
                (w5_Y D.nIn D.nOut (toFrozen D).otherQubits w k ins outs x z)).2 k).getLsbD
                  (j - (D.nIn + D.nOut)) := fun z => by
            rw [BitVec.getLsbD_eq_getElem hi, w5_dec_snd _ _ _ hi]
            show _ = getBit _ (slot D.nIn D.nOut (toFrozen D).otherQubits w k
              (D.nIn + D.nOut + (j - (D.nIn + D.nOut))))
            rw [w5_Y_reg hk hins houts hn x z _ (by omega) (by omega)]
            exact congrArg z (Fin.ext (by show j = D.nIn + D.nOut + (j - (D.nIn + D.nOut)); omega))
          rw [key z1, key z2, he']
    · -- the entries outside the image vanish
      intro q hq
      by_contra hne
      have hM := left_ne_zero_of_mul hne
      simp only [Template.Step.matrix, Matrix.of_apply] at hM
      split_ifs at hM with hcond
      swap
      · exact hM rfl
      apply hq
      rw [Set.mem_range]
      refine ⟨fun j => ((toFrozen D).join (ins.map (q.1[·])) (outs.map (q.1[·])) (q.2 k)).getLsbD j.val, ?_⟩
      apply Prod.ext
      · apply BitVec.eq_of_getElem_eq
        intro t ht
        rw [w5_dec_fst _ _ ht]
        by_cases hti : ∃ i : Fin ins.length, (ins.get i).val = t
        · obtain ⟨⟨i, hi⟩, rfl⟩ := hti
          rw [w5_Y_ins hk hins houts hnd hn x _ i hi, ← BitVec.getLsbD_eq_getElem (ins.get ⟨i, hi⟩).isLt]
          exact w5_join_ins (toFrozen D) ins outs q.1 (q.2 k) hins i hi
        · by_cases hto : ∃ j : Fin outs.length, (outs.get j).val = t
          · obtain ⟨⟨j, hj⟩, rfl⟩ := hto
            rw [w5_Y_outs hk hins houts hnd hn x _ j hj,
              ← BitVec.getLsbD_eq_getElem (outs.get ⟨j, hj⟩).isLt]
            exact w5_join_outs (toFrozen D) ins outs q.1 (q.2 k) houts j hj
          · push_neg at hti hto
            rw [w5_Y_other hk hins houts hn x _ t hti hto (Or.inl (by unfold slot; omega)),
              ← w5_dec_fst x t ht]
            have hnot : (⟨t, ht⟩ : Fin w) ∉ outs := fun hm => by
              obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
              exact hto j (by rw [hj])
            exact hcond.1 ⟨t, ht⟩ hnot
      · funext k'
        apply BitVec.eq_of_getElem_eq
        intro j hj
        rw [w5_dec_snd _ _ _ hj]
        by_cases hkk : k' = k
        · rw [hkk]
          show getBit _ (slot D.nIn D.nOut (toFrozen D).otherQubits w k (D.nIn + D.nOut + j)) = _
          rw [w5_Y_reg hk hins houts hn x _ _ (by omega) (by omega), ← BitVec.getLsbD_eq_getElem hj]
          exact w5_join_reg (toFrozen D) _ _ (q.2 k) j hj
        · have hne : k'.val ≠ k.val := fun e => hkk (Fin.ext e)
          have hw : w ≤ regQ D.nIn D.nOut (toFrozen D).otherQubits w k' j := by unfold regQ slot; omega
          rw [w5_Y_other hk hins houts hn x _ _ (w5_ne_of_ge ins _ hw) (w5_ne_of_ge outs _ hw)
            (w5_regQ_out hne j hj _ hn), ← w5_dec_snd x _ _ hj, hcond.2 k' hkk]
    · -- the coefficients
      intro z
      rw [w5_term D hD inv ins outs k hins houts hnd x z]

theorem call_step (D : Circuit) (hD : WellFormed D) (w r : ℕ) (inv : Bool) (ins outs : List (Fin w)) (k : Fin r)
    (hs : (Template.Step.call (G := G) inv ins outs k).Formed D.nIn D.nOut)
    (Φ : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits) → ℂ) :
    runOps (some D) (width D.nIn D.nOut (toFrozen D).otherQubits w r)
        (compileStep D.nIn D.nOut (toFrozen D).otherQubits w r (.call inv ins outs k)) (emb D.nIn D.nOut Φ) =
      emb D.nIn D.nOut ((Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) *ᵥ Φ) := by
  obtain ⟨hins, houts, hnd⟩ := hs
  have hreg := hD.regs
  have hk := k.isLt
  have hb := w5_block_le (a := D.nIn) (o := D.nOut) (h := (toFrozen D).otherQubits) (w := w) hk
  have hsw : ((List.finRange ins.length).flatMap fun i =>
        swapOps (ins.get i).val (slot D.nIn D.nOut (toFrozen D).otherQubits w k i.val)) ++
      ((List.finRange outs.length).flatMap fun j =>
        swapOps (outs.get j).val (slot D.nIn D.nOut (toFrozen D).otherQubits w k (D.nIn + j.val))) =
      (w5_pairs D.nIn D.nOut (toFrozen D).otherQubits w k ins outs).flatMap fun p => swapOps p.1 p.2 := by
    simp only [w5_pairs, List.flatMap_append, List.flatMap_map]
  have hok := w5_pairs_ok (h := (toFrozen D).otherQubits) hk hins houts
  have hqs : (∀ i : Fin D.nQubits, slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val <
        width D.nIn D.nOut (toFrozen D).otherQubits w r) ∧
      Function.Injective (fun i : Fin D.nQubits => slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val) := by
    refine ⟨fun i => ?_, fun i i' e => Fin.ext (by simpa using e)⟩
    have := i.isLt
    have hn : D.nQubits = D.nIn + D.nOut + (toFrozen D).otherQubits := toFrozen_width D hreg
    unfold slot width
    omega
  have happ : ∀ (U : Matrix (Fin D.nQubits → Bool) (Fin D.nQubits → Bool) ℂ)
      (φ : QState (width D.nIn D.nOut (toFrozen D).otherQubits w r))
      (y : Fin (width D.nIn D.nOut (toFrozen D).otherQubits w r) → Bool),
      applyMat U (fun i : Fin D.nQubits => slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val) φ y =
        ∑ z : Fin D.nQubits → Bool, U (fun i => getBit y (slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val)) z *
          φ (setBits y (fun i : Fin D.nQubits => slot D.nIn D.nOut (toFrozen D).otherQubits w k 0 + i.val) z) := by
    intro U φ y
    unfold applyMat
    rw [if_pos hqs]
  simp only [compileStep, callOps]
  rw [hsw, w5_runOps_append, w5_runOps_append, w5_runOps_swaps _ _ _ hok, w5_runOps_swaps _ _ _ hok]
  funext x
  simp only [runOps, applyCall]
  rw [happ]
  exact w5_sum D hD inv ins outs k hins houts hnd Φ x

#print axioms call_step

end QA

end
