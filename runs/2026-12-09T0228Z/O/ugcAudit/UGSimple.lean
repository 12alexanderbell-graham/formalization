import Readings.ugames

/-!
# O155, the Unique Games link: which reader's "simple bipartite" says what ugt.tex says (run 2026-12-09T0228Z, auditor)

ugt.tex (openai/math 3344da5, sections/00-introduction.tex): "A simple bipartite instance has two disjoint vertex sets
and at most one constraint on each pair of opposite vertices." A pair of opposite vertices is unordered: constraints
`(u, v, π)` and `(v, u, π')` sit on the same pair. `paperSimple` below is that sentence (unordered keys `s(u, v)`,
`Sym2.mk` applied curried as this Mathlib defines it).

* `readerB_double`: reader B's `SimpleBipartite` (and `Translations`, nonempty list) holds for the two-constraint
  instance `(0, 1, +0)`, `(1, 0, +0)` on two vertices, which `paperSimple` rejects. Reader B writes
  `Sym2.mk (e.1, e.2.1)`; with the curried `Sym2.mk` that is a function, and a list of such functions is duplicate-free
  as soon as the ORDERED pairs are. So reader B's `reading_ugc` asks for less than the paper (weaker), like reader A's.
* `readerC_simpleBip_iff`: reader C's `SimpleBip` is exactly "bipartite and `paperSimple`" (same side function).
  So on simplicity, reader C's `reading_ugc` is the faithful reading of the UG link.
-/

namespace UGSimpleAudit

/-- The paper's "at most one constraint on each pair of opposite vertices": unordered endpoint pairs are distinct. -/
def paperSimple {V X : Type} (cons : List (V × V × X)) : Prop :=
  (cons.map fun e => s(e.1, e.2.1)).Nodup

/-- Two constraints on the unordered pair {0, 1}, one per orientation, both translations by 0. -/
def dupB : ReaderB.UGInstance (ReaderB.Vec 1) where
  n := 2
  cons := [(0, 1, Equiv.addRight 0), (1, 0, Equiv.addRight 0)]
  cons_ne := by simp

theorem fun_ne : (Sym2.mk ((0 : Fin 2), (1 : Fin 2)) : Fin 2 × Fin 2 → Sym2 (Fin 2 × Fin 2)) ≠
    Sym2.mk ((1 : Fin 2), (0 : Fin 2)) := by
  intro h
  have := congrFun h ((0 : Fin 2), (0 : Fin 2))
  simp at this

/-- **Reader B's simple bipartite translation instance with a doubled opposite pair.** -/
theorem readerB_double :
    dupB.SimpleBipartite ∧ ReaderB.Translations dupB ∧ ¬ paperSimple dupB.cons := by
  refine ⟨⟨⟨fun i => decide (i.val = 0), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro e he
    change e ∈ [((0 : Fin 2), (1 : Fin 2), Equiv.addRight (0 : ReaderB.Vec 1)),
      ((1 : Fin 2), (0 : Fin 2), Equiv.addRight (0 : ReaderB.Vec 1))] at he
    rcases List.mem_cons.1 he with rfl | he
    · decide
    · rcases List.mem_singleton.1 he with rfl; decide
  · change ([(0 : Fin 2), (1 : Fin 2)].zip [(1 : Fin 2), (0 : Fin 2)] |>.map
      fun p => (Sym2.mk p : Fin 2 × Fin 2 → Sym2 (Fin 2 × Fin 2))).Nodup
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    exact ⟨fun_ne, not_false⟩
  · intro e he
    change e ∈ [((0 : Fin 2), (1 : Fin 2), Equiv.addRight (0 : ReaderB.Vec 1)),
      ((1 : Fin 2), (0 : Fin 2), Equiv.addRight (0 : ReaderB.Vec 1))] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, rfl⟩
    · rcases List.mem_singleton.1 he with rfl; exact ⟨0, rfl⟩
  · intro h
    change ([s((0 : Fin 2), (1 : Fin 2)), s((1 : Fin 2), (0 : Fin 2))]).Nodup at h
    rw [Sym2.eq_swap] at h
    simp at h

/-- Reader C's key of a constraint. -/
def key {n : ℕ} {X : Type} (side : Fin n → Bool) (e : Fin n × Fin n × X) : Fin n × Fin n :=
  if side e.1 then (e.2.1, e.1) else (e.1, e.2.1)

theorem key_sides {n : ℕ} {X : Type} (side : Fin n → Bool) (e : Fin n × Fin n × X)
    (h : side e.1 ≠ side e.2.1) : side (key side e).1 = false ∧ side (key side e).2 = true := by
  unfold key
  cases h1 : side e.1 <;> cases h2 : side e.2.1 <;> simp_all

theorem sym_key {n : ℕ} {X : Type} (side : Fin n → Bool) (e : Fin n × Fin n × X) :
    s((key side e).1, (key side e).2) = s(e.1, e.2.1) := by
  unfold key; split <;> simp [Sym2.eq_swap]

/-- **Reader C's simple bipartite is the paper's notion, for the same side function.** -/
theorem readerC_simpleBip_iff {K : Type} (I : ReaderC.UGInst K) :
    I.SimpleBip ↔ ∃ side : Fin I.n → Bool, (∀ e ∈ I.cons, side e.1 ≠ side e.2.1) ∧ paperSimple I.cons := by
  have hmap : ∀ side : Fin I.n → Bool, (I.cons.map fun e => s(e.1, e.2.1)) =
      (I.cons.map (key side)).map (fun p => s(p.1, p.2)) := by
    intro side
    rw [List.map_map]
    exact List.map_congr_left (fun e _ => (sym_key side e).symm)
  constructor
  · rintro ⟨side, hs, hk⟩
    have hk' : (I.cons.map (key side)).Nodup := hk
    refine ⟨side, hs, ?_⟩
    unfold paperSimple
    rw [hmap side]
    refine hk'.map_on ?_
    intro p hp q hq hpq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
    obtain ⟨a1, a2⟩ := key_sides side e (hs e he)
    obtain ⟨b1, b2⟩ := key_sides side e' (hs e' he')
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have h3 : side (key side e).1 = side (key side e').2 := by rw [h1]
      rw [a1, b2] at h3; exact absurd h3 (by decide)
  · rintro ⟨side, hs, hp⟩
    refine ⟨side, hs, ?_⟩
    unfold paperSimple at hp
    rw [hmap side] at hp
    exact hp.of_map _

end UGSimpleAudit

#print axioms UGSimpleAudit.readerB_double
#print axioms UGSimpleAudit.readerC_simpleBip_iff
