import Machine4.Model

/-!
# Writer B1: `ztm_to_ntm` (fold each two-way work tape at cell 0)

Construction (`fold M`): same number `K` of work tapes, alphabet `Γ' := Option Γ × Option Γ × Bool`.
Cell `j` of the one-way tape `i` holds the two-way cells `j` (upper half) and `-(j+1)` (lower half) and a
mark that is set exactly on cell `0`. The NTM state is `(q, half, started)`: `q` the ZTM state, `half i`
the half the head of tape `i` is on (`false` upper, `true` lower), `started` whether a compute step has
been done (before it every head is on cell `0`, and the marks are not written yet). One NTM step per ZTM
step, kinds preserved, so `haltProb` agrees at every budget and `haltsWithin` transfers with `a = 1`.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

namespace Fold

/-- Folded symbol: upper cell, lower cell, cell-0 mark. -/
abbrev FSym (Γ : Type) := Option Γ × Option Γ × Bool

variable {Γ : Type}

/-- Decode a cell of the folded tape (blank = both halves blank, no mark). -/
def dec : Option (FSym Γ) → FSym Γ
  | none => (none, none, false)
  | some g => g

/-- Head move and new half, given the half, the ZTM move and whether the head is on cell `0`. -/
def mv : Bool → SignType → Bool → Move × Bool
  | false, .pos, _ => (.right, false)
  | false, .zero, _ => (.stay, false)
  | false, .neg, true => (.stay, true)
  | false, .neg, false => (.left, false)
  | true, .pos, true => (.stay, false)
  | true, .pos, false => (.left, true)
  | true, .zero, _ => (.stay, true)
  | true, .neg, _ => (.right, true)

/-- The ZTM symbol seen on a folded cell. -/
def zread (s : Bool) (g : Option (FSym Γ)) : Option Γ := if s then (dec g).2.1 else (dec g).1

/-- One folded-tape step: written cell, head move, new half. -/
def stepTape (st s : Bool) (g : Option (FSym Γ)) (w : Option Γ) (d : SignType) :
    Option (FSym Γ) × Move × Bool :=
  (some (if s then ((dec g).1, w, !st || (dec g).2.2) else (w, (dec g).2.1, !st || (dec g).2.2)),
    mv s d (!st || (dec g).2.2))

/-- The folded transition. -/
def foldDelta (M : ZTM Γ) (q : M.Q × (Fin M.K → Bool) × Bool) (a : Sym) (gs : Fin M.K → Option (FSym Γ))
    (b : Sym) :
    (M.Q × (Fin M.K → Bool) × Bool) × Move × (Fin M.K → Option (FSym Γ) × Move) × Sym × Move :=
  let r := M.delta q.1 a (fun i => zread (q.2.1 i) (gs i)) b
  let o := fun i => stepTape q.2.2 (q.2.1 i) (gs i) (r.2.2.1 i).1 (r.2.2.1 i).2
  ((r.1, fun i => (o i).2.2, true), r.2.1, fun i => ((o i).1, (o i).2.1), r.2.2.2.1, r.2.2.2.2)

/-- The folded machine. -/
def fold (M : ZTM Γ) : NTM (FSym Γ) :=
  letI := M.fintypeQ
  { K := M.K
    Q := M.Q × (Fin M.K → Bool) × Bool
    start := (M.start, fun _ => false, false)
    kind := fun q => M.kind q.1
    delta := foldDelta M
    onFlip := fun q b => (M.onFlip q.1 b, q.2)
    onAnswer := fun q b => (M.onAnswer q.1 b, q.2) }

/-- Absolute two-way position of a folded head. -/
def pos (s : Bool) (h : ℕ) : ℤ := if s then -((h : ℤ) + 1) else (h : ℤ)

/-- The folded tape `L` with head `h` on half `s` represents the head-relative two-way tape `T`. -/
def TapeRel (st s : Bool) (L : List (Option (FSym Γ))) (h : ℕ) (T : ℤ → Option Γ) : Prop :=
  (st = false → h = 0) ∧
    ∀ j : ℕ, dec (rd L j) = (T ((j : ℤ) - pos s h), T (-(j : ℤ) - 1 - pos s h), st && decide (j = 0))

lemma rd_wr (L : List (Option Γ)) (h j : ℕ) (g : Option Γ) :
    rd (wr L h g) j = if j = h then g else rd L j := by
  unfold rd wr
  by_cases hjh : j = h
  · subst hjh
    rw [if_pos rfl]
    split_ifs with h1
    · simp [h1]
    · have e : j - (L ++ List.replicate (j - L.length) none).length = 0 := by
        simp only [List.length_append, List.length_replicate]; omega
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate]; omega), e]
      rfl
  · rw [if_neg hjh]
    split_ifs with h1
    · simp [Ne.symm hjh]
    · by_cases hj : j < L.length
      · rw [List.append_assoc, List.getElem?_append_left hj]
      · rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_eq_none (l := L) (by omega)]
        simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate,
          List.getElem?_singleton]
        split_ifs <;> simp_all <;> omega

lemma zread_rel {st s : Bool} {L : List (Option (FSym Γ))} {h : ℕ} {T : ℤ → Option Γ}
    (hr : TapeRel st s L h T) : zread s (rd L h) = T 0 := by
  unfold zread
  rw [hr.2 h]
  cases s <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;> ring

lemma pos_step (s : Bool) (d : SignType) (h : ℕ) :
    pos (mv s d (decide (h = 0))).2 ((mv s d (decide (h = 0))).1.apply h) = pos s h + (d : ℤ) := by
  cases s <;> cases d <;> by_cases hh : h = 0 <;>
    simp [mv, pos, hh, Move.apply, SignType.cast] <;> omega

lemma tape_step {st s : Bool} {L : List (Option (FSym Γ))} {h : ℕ} {T : ℤ → Option Γ}
    (hr : TapeRel st s L h T) (w : Option Γ) (d : SignType) :
    TapeRel true (stepTape st s (rd L h) w d).2.2 (wr L h (stepTape st s (rd L h) w d).1)
      ((stepTape st s (rd L h) w d).2.1.apply h) (fun z => Function.update T 0 w (z + (d : ℤ))) := by
  obtain ⟨h0, hj⟩ := hr
  have hz : (!st || (st && decide (h = 0))) = decide (h = 0) := by
    cases st
    · simp [h0 rfl]
    · simp
  have hp := pos_step s d h
  unfold stepTape
  rw [hj h, hz]
  dsimp only
  have key : ∀ a : ℤ, Function.update T 0 w (a - (pos s h + (d : ℤ)) + (d : ℤ)) =
      if a = pos s h then w else T (a - pos s h) := by
    intro a
    have : a - (pos s h + (d : ℤ)) + (d : ℤ) = a - pos s h := by ring
    simp only [this, Function.update_apply, sub_eq_zero]
  refine ⟨fun h => absurd h (by simp), fun j => ?_⟩
  dsimp only
  rw [hp, rd_wr, key, key]
  by_cases hjh : j = h
  · subst hjh
    rw [if_pos rfl]
    cases s <;> simp only [pos, Bool.false_eq_true, ↓reduceIte, dec, Bool.true_and] <;>
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> split_ifs <;>
      first | rfl | omega | (congr 1; omega) | simp_all
  · rw [if_neg hjh, hj j]
    have hm : (st && decide (j = 0)) = (true && decide (j = 0)) := by
      cases st
      · have := h0 rfl
        simp only [Bool.false_and, Bool.true_and]
        exact (decide_eq_false (by omega)).symm
      · rfl
    rw [hm]
    cases s <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] <;>
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> split_ifs <;>
      first | rfl | omega | (congr 1; omega) | simp_all

variable (M : ZTM Γ)

/-- The simulation relation. -/
structure Rel (c' : (fold M).Cfg) (c : M.Cfg) : Prop where
  q : c'.q.1 = c.q
  inHead : c'.inHead = c.inHead
  qry : c'.qry = c.qry
  qryHead : c'.qryHead = c.qryHead
  tape : ∀ i : Fin M.K, TapeRel c'.q.2.2 (c'.q.2.1 i) (c'.work i) (c'.workHead i) (c.work i)

variable {M}

lemma kind_eq {c' : (fold M).Cfg} {c : M.Cfg} (hR : Rel M c' c) : (fold M).kind c'.q = M.kind c.q := by
  show M.kind c'.q.1 = M.kind c.q
  rw [hR.q]

lemma init_rel : Rel M (fold M).initCfg M.initCfg := by
  refine ⟨rfl, rfl, rfl, rfl, fun i => ⟨fun _ => rfl, fun j => ?_⟩⟩
  simp [NTM.initCfg, ZTM.initCfg, rd, dec, fold]

lemma flip_rel {c' : (fold M).Cfg} {c : M.Cfg} (hR : Rel M c' c) (b : Bool) :
    Rel M { c' with q := (fold M).onFlip c'.q b } { c with q := M.onFlip c.q b } :=
  ⟨by show M.onFlip c'.q.1 b = M.onFlip c.q b; rw [hR.q], hR.inHead, hR.qry, hR.qryHead, hR.tape⟩

lemma answer_rel {c' : (fold M).Cfg} {c : M.Cfg} (hR : Rel M c' c) (b : Bool) :
    Rel M { c' with q := (fold M).onAnswer c'.q b } { c with q := M.onAnswer c.q b } :=
  ⟨by show M.onAnswer c'.q.1 b = M.onAnswer c.q b; rw [hR.q], hR.inHead, hR.qry, hR.qryHead, hR.tape⟩

lemma step_rel {c' : (fold M).Cfg} {c : M.Cfg} (hR : Rel M c' c) (x : List Bool) :
    Rel M ((fold M).stepCompute x c') (M.stepCompute x c) := by
  obtain ⟨⟨q, s, st⟩, ih, L, H, qr, qh⟩ := c'
  obtain ⟨q0, ih0, T, qr0, qh0⟩ := c
  obtain ⟨hq, hi, hqr, hqh, ht⟩ := hR
  dsimp only at hq hi hqr hqh ht
  subst hq hi hqr hqh
  have hread : (fun i => zread (s i) (rd (L i) (H i))) = fun i => T i 0 :=
    funext fun i => zread_rel (ht i)
  simp only [NTM.stepCompute, ZTM.stepCompute, fold, foldDelta]
  rw [hread]
  exact ⟨rfl, rfl, rfl, rfl, fun i =>
    tape_step (ht i) ((M.delta q (x[ih]?) (fun i => T i 0) (readT qr qh)).2.2.1 i).1
      ((M.delta q (x[ih]?) (fun i => T i 0) (readT qr qh)).2.2.1 i).2⟩

theorem haltProb_eq (O : StatelessOracle) (x : List Bool) (out : Bool) :
    ∀ (N : ℕ) (c' : (fold M).Cfg) (c : M.Cfg), Rel M c' c →
      (fold M).haltProb O x out N c' = M.haltProb O x out N c := by
  intro N
  induction N with
  | zero =>
    intro c' c hR
    simp only [NTM.haltProb, ZTM.haltProb]
    rw [kind_eq hR]
  | succ N ih =>
    intro c' c hR
    simp only [NTM.haltProb, ZTM.haltProb]
    rw [kind_eq hR]
    cases M.kind c.q
    · exact ih _ _ (step_rel hR x)
    · rw [ih _ _ (flip_rel hR false), ih _ _ (flip_rel hR true)]
    · rw [ih _ _ (answer_rel hR false), ih _ _ (answer_rel hR true), hR.qry]
    · rfl
    · rfl

theorem haltsWithin_of (x : List Bool) :
    ∀ (N : ℕ) (c' : (fold M).Cfg) (c : M.Cfg), Rel M c' c →
      M.haltsWithin x N c → (fold M).haltsWithin x N c' := by
  intro N
  induction N with
  | zero =>
    intro c' c hR h
    simp only [NTM.haltsWithin, ZTM.haltsWithin] at h ⊢
    rw [kind_eq hR]
    exact h
  | succ N ih =>
    intro c' c hR h
    simp only [NTM.haltsWithin, ZTM.haltsWithin] at h ⊢
    rw [kind_eq hR]
    cases hk : M.kind c.q <;> rw [hk] at h
    · exact ih _ _ (step_rel hR x) h
    · exact fun b => ih _ _ (flip_rel hR b) (h b)
    · exact fun b => ih _ _ (answer_rel hR b) (h b)
    · trivial
    · trivial

theorem ntm_haltsWithin_mono {Γ : Type} (M : NTM Γ) (x : List Bool) :
    ∀ {N N' : ℕ} {c : M.Cfg}, M.haltsWithin x N c → N ≤ N' → M.haltsWithin x N' c := by
  intro N
  induction N with
  | zero =>
    intro N' c h _
    cases N' with
    | zero => exact h
    | succ N' =>
      simp only [NTM.haltsWithin] at h ⊢
      rcases h with h | h <;> simp [h]
  | succ N ih =>
    intro N' c h hle
    obtain ⟨N', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
    simp only [NTM.haltsWithin] at h ⊢
    cases hk : M.kind c.q <;> simp only [hk] at h ⊢
    · exact ih h (by omega)
    · exact fun b => ih (h b) (by omega)
    · exact fun b => ih (h b) (by omega)

end Fold

open Fold in
/-- Writer B1. -/
theorem ztm_to_ntm {Γ : Type} [Fintype Γ] (M : ZTM Γ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : NTM Γ') (a : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → M'.haltsWithin x (a * (N + 1)) M'.initCfg := by
  refine ⟨FSym Γ, inferInstance, fold M, 1, fun x => ⟨fun O out => ?_, fun N hN => ?_⟩⟩
  · simp only [NTM.outProb, ZTM.outProb]
    exact iSup_congr fun N => haltProb_eq O x out N _ _ init_rel
  · exact ntm_haltsWithin_mono _ x (haltsWithin_of x N _ _ init_rel hN) (by omega)

end Machine4

#print axioms Machine4.ztm_to_ntm
