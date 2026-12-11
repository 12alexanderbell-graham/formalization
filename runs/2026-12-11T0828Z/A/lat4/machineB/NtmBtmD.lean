import Machine4.NtmBtmC

/-!
# Writer N, part D: the query macro. From a configuration representing `c` (in a `query` state of `M`),
`h + p + 2` deterministic steps (`h` the query head, `p = |tapeContent c.qry|`) lead to an `ask` of
`decB (tapeContent c.qry)` on reader B's query tape; after either answer `b`, `p + h + 2` deterministic steps
lead to a configuration representing `{ c with q := M.onAnswer c.q b }`.
-/

noncomputable section

namespace Machine4

namespace NB

open ReaderLat4A (Move Kind readT writeT tapeContent)

/-! ## Reader B's query tape holding a word -/

/-- The tape holding `u` from cell 0, blank elsewhere. -/
def tapeOf (u : List BS) : ℤ → BS := fun z => if 0 ≤ z then u.getD z.toNat .blank else .blank

theorem tapeOf_nil : tapeOf [] = fun _ => .blank := by
  funext z; simp [tapeOf]

theorem tapeOf_len (u : List BS) : tapeOf u (u.length : ℤ) = .blank := by
  simp [tapeOf]

theorem update_tapeOf_blank (u : List BS) : Function.update (tapeOf u) (u.length : ℤ) .blank = tapeOf u := by
  rw [← tapeOf_len u, Function.update_eq_self]

theorem update_tapeOf_push (u : List BS) (s : BS) :
    Function.update (tapeOf u) (u.length : ℤ) s = tapeOf (u ++ [s]) := by
  funext z
  by_cases hz : z = u.length
  · subst hz; simp [tapeOf]
  · rw [Function.update_of_ne hz]
    unfold tapeOf
    split_ifs with h0
    · have hz' : z.toNat ≠ u.length := by omega
      by_cases hl : z.toNat < u.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

theorem wordFrom_tapeOf (u : List BS) (hu : ReaderLat4B.Sym.blank ∉ u) :
    ReaderLat4B.wordFrom (tapeOf u) = u := by
  unfold ReaderLat4B.wordFrom
  have hS : sInf {i : ℕ | tapeOf u (i : ℤ) = .blank} = u.length := by
    apply le_antisymm
    · exact Nat.sInf_le (by simp [tapeOf])
    · apply le_csInf ⟨u.length, by simp [tapeOf]⟩
      intro b hb
      by_contra hlt
      simp only [not_le] at hlt
      simp only [Set.mem_setOf_eq, tapeOf, Nat.cast_nonneg, if_true, Int.toNat_natCast,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hb
      exact hu (hb ▸ List.getElem_mem hlt)
  rw [hS]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have e : (List.range u.length).flatMap (fun a : ℕ => [(a : ℤ)]) =
      (List.range u.length).map (fun a : ℕ => (a : ℤ)) := List.map_eq_flatMap.symm
  simp [tapeOf, e]
  rw [List.getElem?_eq_getElem h2]; rfl

theorem dec3_ne (a b c : Bool) : dec3 a b c ≠ .blank := by
  cases a <;> cases b <;> cases c <;> simp [dec3]

theorem decB_ne : ∀ l : List Bool, ReaderLat4B.Sym.blank ∉ decB l
  | a :: b :: c :: rest => by
    simp only [decB, List.mem_cons, not_or]
    exact ⟨(dec3_ne a b c).symm, decB_ne rest⟩
  | [] => by simp [decB]
  | [_] => by simp [decB]
  | [_, _] => by simp [decB]

/-! ## `tapeContent` -/

theorem tapeContent_read : ∀ t : List (Option Bool),
    (∀ i (h : i < (tapeContent t).length), readT t i = some (tapeContent t)[i]) ∧
      readT t (tapeContent t).length = none
  | [] => ⟨fun i h => by simp [tapeContent] at h, rfl⟩
  | none :: t => ⟨fun i h => by simp [tapeContent] at h, by simp [tapeContent, readT]⟩
  | some b :: t => by
    have e : tapeContent (some b :: t) = b :: tapeContent t := by simp [tapeContent]
    obtain ⟨h1, h2⟩ := tapeContent_read t
    rw [e]
    refine ⟨fun i h => ?_, ?_⟩
    · cases i with
      | zero => rfl
      | succ i =>
        have := h1 i (by simp at h; omega)
        simp only [readT, List.getElem?_cons_succ, List.getElem_cons_succ] at this ⊢
        exact this
    · simp only [List.length_cons, readT, List.getElem?_cons_succ]
      exact h2

theorem tapeContent_length_le : ∀ t : List (Option Bool), (tapeContent t).length ≤ t.length
  | [] => by simp [tapeContent]
  | none :: t => by simp [tapeContent]
  | some b :: t => by
    have e : tapeContent (some b :: t) = b :: tapeContent t := by simp [tapeContent]
    rw [e]; simp only [List.length_cons]; have := tapeContent_length_le t; omega

/-! ## The macro invariant -/

variable {Γ : Type} (M : NTM Γ)

/-- During the macro for the configuration `c`: state `st`, query-copy head at `pos`, head marks `mk`, reader
B's query tape holding `u` with its head after it. -/
def MX (x : List Bool) (c : M.Cfg) (st : St M.Q) (pos : ℕ) (mk : ℕ → Bool) (u : List BS)
    (V : View (G Γ) (toB M).K (toB M).Q) : Prop :=
  V.st = st ∧
  (∀ i : Fin M.K, V.tp (wi i) = fun j => (rd (c.work i) j).map Sum.inl) ∧
  (∀ i : Fin M.K, V.wh (wi i) = c.workHead i) ∧
  (∀ j, decI (V.tp (iI M.K) j) = x[j]?) ∧
  V.wh (iI M.K) = c.inHead ∧
  (∀ j, dq (V.tp (iQ M.K) j) = (readT c.qry j, decide (j = 0), mk j)) ∧
  V.wh (iQ M.K) = pos ∧
  V.qt = tapeOf u ∧ V.qp = u.length

variable {M} (w : List BS) (x : List Bool)

theorem MX_of_RepV {c : M.Cfg} {V : View (G Γ) (toB M).K (toB M).Q} (h : RepV M x c V) :
    MX M x c (.sim c.q) c.qryHead (fun _ => false) [] V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by rw [h8, tapeOf_nil], by rw [h9]; rfl⟩

theorem RepV_of_MX {c : M.Cfg} {V : View (G Γ) (toB M).K (toB M).Q} {q : M.Q}
    (h : MX M x c (.sim q) c.qryHead (fun _ => false) [] V) :
    RepV M x { c with q := q } V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by rw [h8, tapeOf_nil], by rw [h9]; rfl⟩

theorem mstep {c : M.Cfg} {c' : (toB M).Cfg} {st st' : St M.Q} {pos : ℕ} {mk mk' : ℕ → Bool}
    {u u' : List BS} {s : Option (G Γ)} {m : Move} {b : BS} {mq : ReaderLat4B.Mv}
    (hI : MX M x c st pos mk u (view c'))
    (hδ : bdelta M st (ReaderLat4B.inputTape w (view c').ip) (fun i => (view c').tp i ((view c').wh i))
      (tapeOf u (u.length : ℤ)) =
      .step st' (act1 (fun i => (view c').tp i ((view c').wh i)) (iQ M.K) s m) b .stay mq)
    (hs : dq s = (readT c.qry pos, decide (pos = 0), mk' pos)) (hmk : ∀ j, j ≠ pos → mk' j = mk j)
    (hu : Function.update (tapeOf u) (u.length : ℤ) b = tapeOf u') (hl : (u.length : ℤ) + mq.val = u'.length) :
    ∃ c1, (toB M).next w c' = .det c1 ∧ MX M x c st' (m.apply pos) mk' u' (view c1) := by
  obtain ⟨hst, htw, hhw, htI, hhI, htQ, hhQ, hqt, hqp⟩ := hI
  have h' : (toB M).δ (view c').st (ReaderLat4B.inputTape w (view c').ip)
      (fun i => (view c').tp i ((view c').wh i)) ((view c').qt (view c').qp) =
      .step st' (act1 (fun i => (view c').tp i ((view c').wh i)) (iQ M.K) s m) b .stay mq := by
    rw [toB_δ, hst, hqt, hqp]; exact hδ
  obtain ⟨c1, h1, h2⟩ := step_act1 w rfl h'
  refine ⟨c1, h1, ?_⟩
  rw [h2]
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun j => ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  · simp only; rw [Function.update_of_ne (wi_ne_iQ i), htw]
  · simp only; rw [Function.update_of_ne (wi_ne_iQ i), hhw]
  · simp only; rw [Function.update_of_ne (iI_ne_iQ M.K), htI]
  · simp only; rw [Function.update_of_ne (iI_ne_iQ M.K), hhI]
  · simp only [Function.update_self]
    rw [hhQ]
    by_cases hj : j = pos
    · rw [if_pos hj, hs, hj]
    · rw [if_neg hj, htQ, hmk j hj]
  · simp only [Function.update_self]; rw [hhQ]
  · simp only; rw [hqt, hqp, hu]
  · simp only; rw [hqp, hl]

/-- A step that rewrites the scanned cell and writes nothing on reader B's query tape. -/
theorem mstep_keep {c : M.Cfg} {c' : (toB M).Cfg} {st st' : St M.Q} {pos : ℕ} {mk : ℕ → Bool}
    {u : List BS} {m : Move}
    (hI : MX M x c st pos mk u (view c'))
    (hδ : bdelta M st (ReaderLat4B.inputTape w (view c').ip) (fun i => (view c').tp i ((view c').wh i))
      (tapeOf u (u.length : ℤ)) =
      .step st' (act1 (fun i => (view c').tp i ((view c').wh i)) (iQ M.K)
        ((view c').tp (iQ M.K) ((view c').wh (iQ M.K))) m) .blank .stay .stay) :
    ∃ c1, (toB M).next w c' = .det c1 ∧ MX M x c st' (m.apply pos) mk u (view c1) := by
  refine mstep w x hI hδ ?_ (fun _ _ => rfl) (update_tapeOf_blank u) (by simp [ReaderLat4B.Mv.val])
  rw [hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.1]

/-! ## The loops -/

theorem dq_at {c : M.Cfg} {c' : (toB M).Cfg} {st : St M.Q} {pos : ℕ} {mk : ℕ → Bool} {u : List BS}
    (hI : MX M x c st pos mk u (view c')) :
    dq ((fun i => (view c').tp i ((view c').wh i)) (iQ M.K)) = (readT c.qry pos, decide (pos = 0), mk pos) := by
  simp only; rw [hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.1]

theorem gl_run {c : M.Cfg} (q : M.Q) (o : Option Bool) (mk : ℕ → Bool) :
    ∀ (n : ℕ) (c' : (toB M).Cfg), MX M x c (.gl q o) n mk [] (view c') →
      ∃ d, DRun (toB M) w (n + 1) c' d ∧ MX M x c (glNext q o) 0 mk [] (view d) := by
  intro n
  induction n with
  | zero =>
    intro c' hI
    obtain ⟨c1, h1, hI1⟩ := mstep_keep (st' := glNext q o) (m := .stay) w x hI (by
      simp only [bdelta]; rw [dq_at x hI]; simp)
    exact ⟨c1, DRun.one w h1, hI1⟩
  | succ n ih =>
    intro c' hI
    obtain ⟨c1, h1, hI1⟩ := mstep_keep (st' := .gl q o) (m := .left) w x hI (by
      simp only [bdelta]; rw [dq_at x hI]; simp)
    obtain ⟨d, hd, hId⟩ := ih c1 (by simpa [Move.apply] using hI1)
    refine ⟨d, ?_, hId⟩
    rw [show n + 1 + 1 = 1 + (n + 1) by ring]
    exact (DRun.one w h1).trans w hd

end NB

end Machine4
