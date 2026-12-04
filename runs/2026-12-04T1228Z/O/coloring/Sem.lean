import Closure.ColorModel
import Readings.indepsets

/-!
# The colouring checker on O105 reader A's encodings (semantics of `ColorModel.chk`)

* `spY_pair`: the checker splits reader A's `pairEncode` correctly;
* `rdW_coloring`: it decodes reader A's one-hot `encodeColoring col` to the colours of `col`;
* `chk_proper`: it accepts the encoding of a graph paired with the encoding of a proper colouring of it;
* `colorable_of_chk`: whatever word `w` it accepts next to the encoding of a graph `G` on `Fin n`, `G` has a
  proper `c`-colouring (the number of decoded colours is forced to be `n` by the matrix length).
-/

namespace ColorSem

open ColorModel

theorem spY_pair (x w : List Bool) :
    ColorModel.spY (x.flatMap (fun b => [true, b]) ++ [false, false] ++ w) = some (x, w) := by
  induction x with
  | nil => simp [ColorModel.spY]
  | cons b x ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    simp only [ColorModel.spY, ih, Option.map_some]

variable {c : ℕ} [NeZero c]

/-- The one-hot bits of colour `k` at positions `j, …, j + m - 1`. -/
def blk (k : Fin c) (j m : ℕ) : List Bool := (List.range' j m).map fun i => decide (k.val = i)

theorem rdW_block (k : Fin c) (rest : List Bool) : ∀ (m : ℕ) (j : Fin c) (found : Option (Fin c)),
    c - j.val = m + 1 → found = (if k.val < j.val then some k else none) →
    ColorModel.rdW c j found (blk k j.val (c - j.val) ++ rest) =
      (ColorModel.rdW c 0 none rest).map (k :: ·) := by
  intro m
  induction m with
  | zero =>
    intro j found hc hf
    have hk := k.isLt
    have hj := j.isLt
    have h1 : j.val + 1 = c := by omega
    rw [hc]
    simp only [blk, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    by_cases hkj : k.val = j.val
    · have e : k = j := Fin.ext hkj
      subst e
      subst hf
      simp [ColorModel.rdW, h1]
    · have hlt : k.val < j.val := by omega
      subst hf
      simp [ColorModel.rdW, h1, hkj, hlt]
  | succ m ih =>
    intro j found hc hf
    have hk := k.isLt
    have hj := j.isLt
    have h1 : j.val + 1 ≠ c := by omega
    have hc' : c - j.val = (m + 1) + 1 := hc
    have := ih ⟨j.val + 1, by omega⟩ (if decide (k.val = j.val) then some j else found)
      (by simp only; omega)
      (by
        subst hf
        by_cases hkj : k.val = j.val
        · have e : k = j := Fin.ext hkj
          subst e; simp
        · by_cases hlt : k.val < j.val
          · simp [hkj, hlt]; omega
          · simp [hkj, hlt]; omega)
    have e2 : c - (j.val + 1) = m + 1 := by omega
    simp only [e2] at this
    rw [hc']
    simp only [blk, List.range'_succ] at this ⊢
    simp only [List.map_cons, List.cons_append]
    have hnot : (decide (k.val = j.val) && found.isSome) = false := by
      subst hf
      by_cases hkj : k.val = j.val
      · simp [hkj]
      · simp [hkj]
    rw [ColorModel.rdW, hnot, dif_neg h1]
    simpa [Bool.false_eq_true] using this

theorem rdW_flat : ∀ vs : List (Fin c),
    ColorModel.rdW c 0 none (vs.flatMap fun k => blk k 0 c) = some vs
  | [] => by simp [ColorModel.rdW]
  | k :: vs => by
    have hpos := NeZero.pos c
    have := rdW_block k (vs.flatMap fun k => blk k 0 c) (c - 1) 0 none (by simp; omega) (by simp)
    simp only [Fin.val_zero, Nat.sub_zero] at this
    rw [List.flatMap_cons, this, rdW_flat vs]
    rfl

theorem rdW_coloring {n c : ℕ} [NeZero c] (col : Fin n → Fin c) :
    ColorModel.rdW c 0 none (ReaderA.encodeColoring col) = some (List.ofFn col) := by
  have e : ReaderA.encodeColoring col = (List.ofFn col).flatMap fun k => blk k 0 c := by
    rw [ReaderA.encodeColoring, List.ofFn_eq_map, List.flatMap_map]
    congr 1
    funext v
    apply List.ext_getElem
    · simp [blk]
    · intro i h1 h2
      simp [blk, Fin.ext_iff]
  rw [e, rdW_flat]

/-! ## Rows -/

theorem rowOK_append (ci : Fin c) : ∀ (cs : List (Fin c)) (row rest : List Bool),
    row.length = cs.length →
    ColorModel.rowOK c ci cs (row ++ rest) =
      if (List.zip cs row).all (fun q => !(q.2 && decide (ci = q.1))) then some rest else none
  | [], [], rest, _ => by simp [ColorModel.rowOK]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | cj :: cs, b :: row, rest, h => by
    simp only [List.cons_append, ColorModel.rowOK, List.zip_cons_cons, List.all_cons]
    rw [rowOK_append ci cs row rest (by simpa using h)]
    cases b <;> by_cases hc : ci = cj <;> simp [hc]

theorem rowOK_some (ci : Fin c) : ∀ (cs : List (Fin c)) (y y' : List Bool),
    ColorModel.rowOK c ci cs y = some y' → cs.length + y'.length = y.length
  | [], y, y', h => by simp [ColorModel.rowOK] at h; subst h; simp
  | _ :: _, [], _, h => by simp [ColorModel.rowOK] at h
  | cj :: cs, b :: y, y', h => by
    simp only [ColorModel.rowOK] at h
    by_cases hb : (b && decide (ci = cj)) = true
    · simp [hb] at h
    · simp only [hb, Bool.false_eq_true, if_false] at h
      have := rowOK_some ci cs y y' h
      simp; omega

theorem allOK_length (cs : List (Fin c)) : ∀ (rs : List (Fin c)) (y : List Bool),
    ColorModel.allOK c cs rs y = true → y.length = rs.length * cs.length
  | [], y, h => by simp [ColorModel.allOK] at h; simp [h]
  | ci :: rs, y, h => by
    simp only [ColorModel.allOK] at h
    cases hr : ColorModel.rowOK c ci cs y with
    | none => simp [hr] at h
    | some y' =>
      simp only [hr] at h
      have h1 := rowOK_some ci cs y y' hr
      have h2 := allOK_length cs rs y' h
      rw [List.length_cons, Nat.succ_mul]; omega

theorem allOK_flatten (cs : List (Fin c)) : ∀ (rs : List (Fin c)) (rows : List (List Bool)),
    rs.length = rows.length → (∀ r ∈ rows, r.length = cs.length) →
    ColorModel.allOK c cs rs rows.flatten =
      (List.zip rs rows).all (fun p => (List.zip cs p.2).all (fun q => !(q.2 && decide (p.1 = q.1))))
  | [], [], _, _ => by simp [ColorModel.allOK]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | ci :: rs, row :: rows, h, hr => by
    simp only [List.flatten_cons, ColorModel.allOK, List.zip_cons_cons, List.all_cons]
    rw [rowOK_append ci cs row _ (hr row (by simp))]
    by_cases hA : (List.zip cs row).all (fun q => !(q.2 && decide (ci = q.1))) = true
    · simp only [hA, if_true, Bool.true_and]
      exact allOK_flatten cs rs rows (by simpa using h) (fun r hm => hr r (by simp [hm]))
    · simp only [hA, Bool.false_eq_true, if_false, Bool.false_and]

theorem zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    List.zip (List.ofFn f) (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem <;> simp

theorem allOK_graph {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Fin c) :
    ColorModel.allOK c (List.ofFn col) (List.ofFn col) (ReaderA.encodeGraph G) = true ↔
      ReaderA.IsProperColoring G col := by
  classical
  have he : ReaderA.encodeGraph G =
      (List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)).flatten := by
    rw [ReaderA.encodeGraph, List.flatMap_def, List.ofFn_eq_map]
    congr 1
    congr 1
    funext i
    rw [List.ofFn_eq_map]
  rw [he, allOK_flatten _ _ _ (by simp) (by intro r hr; simp at hr; obtain ⟨i, rfl⟩ := hr; simp)]
  rw [zip_ofFn]
  simp [List.all_eq_true, List.mem_ofFn, ReaderA.IsProperColoring, zip_ofFn]
  constructor
  · intro H u v huv; exact H u (col v) v rfl huv
  · intro H a b x hx hax; subst hx; exact H a x hax

theorem chk_proper {n c : ℕ} [NeZero c] (G : SimpleGraph (Fin n)) (col : Fin n → Fin c)
    (h : ReaderA.IsProperColoring G col) :
    ColorModel.chk c (ReaderA.pairEncode (ReaderA.encodeGraph G) (ReaderA.encodeColoring col)) =
      true := by
  simp only [ColorModel.chk, ReaderA.pairEncode, spY_pair, rdW_coloring]
  exact (allOK_graph G col).mpr h

theorem length_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    (ReaderA.encodeGraph G).length = n * n := by
  classical
  simp [ReaderA.encodeGraph, List.length_flatMap]

theorem colorable_of_chk {n c : ℕ} [NeZero c] (G : SimpleGraph (Fin n)) (w : List Bool)
    (h : ColorModel.chk c (ReaderA.pairEncode (ReaderA.encodeGraph G) w) = true) :
    ∃ col : Fin n → Fin c, ReaderA.IsProperColoring G col := by
  simp only [ColorModel.chk, ReaderA.pairEncode, spY_pair] at h
  cases hw : ColorModel.rdW c 0 none w with
  | none => simp [hw] at h
  | some cs =>
    simp only [hw] at h
    have hl := allOK_length cs cs _ h
    rw [length_encodeGraph] at hl
    have hn : cs.length = n := (Nat.mul_self_inj.mp hl).symm
    let col : Fin n → Fin c := fun i => cs[i.val]'(by omega)
    have hcs : cs = List.ofFn col := by
      apply List.ext_getElem
      · simp [hn]
      · intro i h1 h2; simp [col]
    rw [hcs] at h
    exact ⟨col, (allOK_graph G col).mp h⟩

end ColorSem

#print axioms ColorSem.spY_pair
#print axioms ColorSem.rdW_coloring
#print axioms ColorSem.chk_proper
#print axioms ColorSem.colorable_of_chk
