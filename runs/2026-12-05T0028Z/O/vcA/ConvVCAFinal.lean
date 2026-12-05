import Closure.VCAConvMachine

/-!
# O155 reader A, Vertex Cover: the converter's output on frozen graph words (run 2026-12-05T0028Z)

`F (G.bits) = encSGraph (toSA G)`: phase A copies `frame n.bits` and loads `n`; the loop skips the names `0 … n-1`
and the edge count; the copy phase writes the flagged edge list.
-/

open OAI OAI.UniqueGames.BinaryEncoding

namespace VCA

theorem bv_bits (n : ℕ) : bv n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bv]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b <;> simp [bv, ih, Nat.bit] <;> omega

theorem fA_frame : ∀ (l t rest : List Bool), fA t (frame l ++ rest) = frame l ++ sk (bv (t.reverse ++ l)) rest
  | [], t, rest => by simp [frame, fA]
  | b :: l, t, rest => by
    simp only [frame, List.cons_append, fA]
    rw [fA_frame l (b :: t) rest]
    simp

theorem skipName_frame : ∀ (l rest : List Bool), skipName (frame l ++ rest) = some rest
  | [], rest => by simp [frame, skipName]
  | b :: l, rest => by simp [frame, skipName, skipName_frame l rest]

theorem sk_names : ∀ (L : List ℕ) (k : ℕ) (R : List Bool),
    sk (L.length + k) (L.flatMap nameBits ++ R) = sk k R
  | [], k, R => by simp
  | x :: L, k, R => by
    rw [show (x :: L).length + k = (L.length + k) + 1 by simp; omega]
    simp only [List.flatMap_cons, List.append_assoc, sk, nameBits, skipName_frame]
    exact sk_names L k R

theorem cp_i_frame : ∀ (l : List Bool) (p : Bool) (rest : List Bool),
    cp (.i p) (frame l ++ rest) = frame l ++ cp (.s (!p)) rest
  | [], p, rest => by simp [frame, cp, cpδ]
  | b :: l, p, rest => by
    simp [frame, cp, cpδ]
    simpa [cp] using cp_i_frame l p rest

theorem cp_s_frame (l : List Bool) (p : Bool) (rest : List Bool) :
    cp (.s p) (frame l ++ rest) = (if p then [true] else []) ++ frame l ++ cp (.s (!p)) rest := by
  cases l with
  | nil => cases p <;> simp [frame, cp, cpδ]
  | cons b l =>
    have := cp_i_frame l p rest
    cases p <;> simp [frame, cp, cpδ] <;> simpa [cp] using this

theorem cp_edges : ∀ E : List (ℕ × ℕ),
    cp (.s true) ((E.flatMap fun e => [e.1, e.2]).flatMap nameBits) =
      (E.flatMap fun e => true :: (frame e.1.bits ++ frame e.2.bits)) ++ [false]
  | [] => by simp [cp]
  | e :: E => by
    simp only [List.flatMap_cons, List.flatMap_append, List.cons_append, List.nil_append, nameBits,
      List.append_assoc]
    rw [cp_s_frame, cp_s_frame]
    simp only [cp_edges E] at *
    simpa [nameBits] using cp_edges E

theorem encNat_frame : ∀ l : List Bool, (l.flatMap fun b => [true, b]) ++ [false] = frame l
  | [] => rfl
  | b :: l => by simp [frame, ← encNat_frame l]

theorem F_spec (G : VertexCover.ExplicitGraph) : F G.bits = ReaderA.encSGraph (toSA G) := by
  have hE : G.edges.flatMap (fun e => [e.1.val, e.2.val]) =
      (G.edges.map fun e => (e.1.val, e.2.val)).flatMap (fun e => [e.1, e.2]) := by
    simp [List.flatMap_map]
  simp only [F, VertexCover.ExplicitGraph.bits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, nameBits]
  rw [show (frame G.n.bits ++ _) = frame G.n.bits ++ _ from rfl, fA_frame]
  simp only [List.reverse_nil, List.nil_append, bv_bits]
  have := sk_names (List.range G.n) 0 (frame (List.length G.edges).bits ++
    (G.edges.flatMap fun e => [e.1.val, e.2.val]).flatMap nameBits)
  simp only [List.length_range, Nat.add_zero] at this
  rw [this]
  simp only [sk, skipName_frame, hE, cp_edges]
  simp [ReaderA.encSGraph, ReaderA.encList, ReaderA.encNat, encNat_frame, toSA, List.flatMap_map]

/-- **The converter for reader A's Vertex Cover readings.** -/
noncomputable def convVCA : ConvVCA where
  F := F
  spec := F_spec
  comp := comp
  fin := comp_fin

end VCA

#print axioms VCA.convVCA
