import Machine4.QueryDef

/-!
# Writer Q, part 2: tape relations and the phases of a query (run 2026-12-11T0428Z)

Each phase lemma runs `MM Z` from a configuration of a given shape to the start of the next phase, as a
deterministic chain of compute steps (`Steps`), and says what happened to every tape.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

namespace QY

variable {Γ K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ] [DecidableEq Δ]

/-- Casts of naturals and moves, then `omega`. -/
macro "zc" : tactic => `(tactic| (simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero,
  Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_succ]; try omega))

/-! ## Stacks on a tape -/

/-- The stack `L` on a tape seen from the head: cells `1, 2, …` hold `L`. -/
def stkD (L : List Δ) (z : ℤ) : Option Δ := if 0 < z then L[(z - 1).toNat]? else none

theorem stkD_nil (z : ℤ) : stkD ([] : List Δ) z = none := by
  unfold stkD; split_ifs <;> simp

theorem stkD_nonpos (L : List Δ) {z : ℤ} (h : z ≤ 0) : stkD L z = none := by
  unfold stkD; rw [if_neg (by omega)]

theorem stkD_succ (L : List Δ) (j : ℕ) : stkD L ((j : ℤ) + 1) = L[j]? := by
  unfold stkD; rw [if_pos (by omega)]; simp

theorem stkD_one (L : List Δ) : stkD L 1 = L.head? := by
  have := stkD_succ L 0; simp only [Nat.cast_zero, zero_add] at this; rw [this]; cases L <;> rfl

theorem stkD_cons (a : Δ) (L : List Δ) (z : ℤ) : stkD (a :: L) z = if z = 1 then some a else stkD L (z - 1) := by
  unfold stkD
  by_cases h1 : z = 1
  · subst h1; simp
  · rw [if_neg h1]
    by_cases h2 : 0 < z
    · rw [if_pos h2, if_pos (by omega), show (z - 1).toNat = (z - 1 - 1).toNat + 1 by omega]
      simp
    · rw [if_neg h2, if_neg (by omega)]

theorem stkD_tail (L : List Δ) {z : ℤ} (hz : z ≠ 0) : stkD L.tail z = stkD L (z + 1) := by
  cases L with
  | nil => simp [stkD_nil]
  | cons a L => rw [stkD_cons, if_neg (by omega)]; simp

/-- Tape `t` holds the stack `L`, its head `off` cells right of the stack's home. -/
def StkR (t : ℤ → Option (G Γ Δ)) (L : List Δ) (off : ℤ) : Prop := ∀ z, decS (t z) = stkD L (z + off)

theorem mvT_pair {A : Type} (t : ℤ → Option A) (a : Option A) (m : SignType) (z : ℤ) :
    mvT t (a, m) z = if z + m = 0 then a else t (z + m) := mvT_apply t (a, m) z

theorem mvT_neg {A : Type} (t : ℤ → Option A) (a : Option A) (z : ℤ) :
    mvT t (a, -1) z = if z = 1 then a else t (z - 1) := by
  simp only [mvT, Function.update_apply]
  by_cases h : z = 1
  · subst h; simp
  · have h' : ¬ (z + ((-1 : SignType) : ℤ) = 0) := by simp; omega
    rw [if_neg h', if_neg h]; (try congr 1) <;> (try simp) <;> (try ring)

theorem mvT_pos {A : Type} (t : ℤ → Option A) (a : Option A) (z : ℤ) :
    mvT t (a, 1) z = if z = -1 then a else t (z + 1) := by
  simp only [mvT, Function.update_apply]
  by_cases h : z = -1
  · subst h; simp
  · have h' : ¬ (z + ((1 : SignType) : ℤ) = 0) := by simp; omega
    rw [if_neg h', if_neg h]; simp

theorem mvT_zero {A : Type} (t : ℤ → Option A) (a : Option A) (z : ℤ) :
    mvT t (a, 0) z = if z = 0 then a else t z := by
  simp only [mvT, Function.update_apply]
  simp

section StkLemmas

variable {t : ℤ → Option (G Γ Δ)} {L : List Δ} {off : ℤ}

theorem StkR.read (h : StkR t L off) : decS (t 0) = stkD L off := by simpa using h 0

theorem StkR.mv (h : StkR t L off) (m : SignType) : StkR (mvT t (t 0, m)) L (off + m) := by
  intro z; rw [mvT_self, h]; congr 1; ring

theorem StkR.push (h : StkR t L 0) (a : Δ) : StkR (mvT t (encS a, -1)) (a :: L) 0 := by
  intro z
  rw [mvT_neg, stkD_cons]
  by_cases hz : z = 1
  · rw [if_pos hz, if_pos (by omega)]; rfl
  · rw [if_neg hz, if_neg (show ¬ (z + 0 = 1) by omega), h]; congr 1; ring

theorem StkR.pop (h : StkR t L 1) : StkR (mvT t (none, 0)) L.tail 0 := by
  intro z
  rw [mvT_zero]
  by_cases hz : z = 0
  · rw [if_pos hz]; subst hz; rw [add_zero, stkD_nonpos _ (le_refl _)]; rfl
  · rw [if_neg hz, h, add_zero, stkD_tail _ hz]

theorem StkR.clr (h : StkR t L 1) : StkR (mvT t (none, 1)) L.tail 1 := by
  intro z
  rw [mvT_pos]
  by_cases hz : z = -1
  · rw [if_pos hz]; subst hz; rw [stkD_nonpos _ (by norm_num)]; rfl
  · rw [if_neg hz, h, stkD_tail _ (by omega)]

theorem StkR_nil : StkR t ([] : List Δ) off ↔ ∀ z, decS (t z) = none := by
  simp [StkR, stkD_nil]

end StkLemmas

/-! ## The emulated query tape -/

/-- Tape `t` emulates the query tape `qry` with its head at `pos` and a mark at `mk`. -/
def EmuR (t : ℤ → Option (G Γ Δ)) (qry : List Sym) (pos : ℕ) (mk : Option ℕ) : Prop :=
  ∀ p : ℕ, decE (t ((p : ℤ) - pos)) = (readT qry p, decide (p = 0), decide (mk = some p))

section EmuLemmas

variable {t : ℤ → Option (G Γ Δ)} {qry : List Sym} {pos : ℕ} {mk : Option ℕ}

theorem EmuR.at0 (h : EmuR t qry pos mk) :
    decE (t 0) = (readT qry pos, decide (pos = 0), decide (mk = some pos)) := by
  simpa using h pos

theorem EmuR.mv (h : EmuR t qry pos mk) (m : SignType) {pos' : ℕ} (hp : (pos' : ℤ) = pos + m) :
    EmuR (mvT t (t 0, m)) qry pos' mk := by
  intro p; rw [mvT_self, show (p : ℤ) - pos' + m = p - pos by omega]; exact h p

theorem EmuR.write (h : EmuR t qry pos mk) {qry' : List Sym} {mk' : Option ℕ} {e : Sym × Bool × Bool}
    {m : SignType} {pos' : ℕ} (hp : (pos' : ℤ) = pos + m)
    (he : e = (readT qry' pos, decide (pos = 0), decide (mk' = some pos)))
    (hq : ∀ p, p ≠ pos → readT qry' p = readT qry p) (hm : ∀ p, p ≠ pos → (mk' = some p ↔ mk = some p)) :
    EmuR (mvT t (encE e, m)) qry' pos' mk' := by
  intro p
  rw [mvT_pair, show (p : ℤ) - pos' + m = p - pos by omega]
  by_cases hpp : p = pos
  · subst hpp; rw [if_pos (by simp), decE_encE]; exact he
  · rw [if_neg (by omega), h p, hq p hpp]
    congr 2
    simp only [decide_eq_decide]; exact (hm p hpp).symm

end EmuLemmas

/-! ## Frames -/

section Frames

variable {Z : Dat Γ K Q Δ}

/-- The input head and `M`'s work tapes are unchanged. -/
structure Fr (Z : Dat Γ K Q Δ) (c c' : (MM Z).Cfg) : Prop where
  inH : c'.inHead = c.inHead
  wk : ∀ i, c'.work (ι Z (.inl i)) = c.work (ι Z (.inl i))

theorem Fr.refl (c : (MM Z).Cfg) : Fr Z c c := ⟨rfl, fun _ => rfl⟩

theorem Fr.trans {c c' c'' : (MM Z).Cfg} (h1 : Fr Z c c') (h2 : Fr Z c' c'') : Fr Z c c'' :=
  ⟨h2.inH.trans h1.inH, fun i => (h2.wk i).trans (h1.wk i)⟩

/-- The real query tape is unchanged (as a tape) and so is its head. -/
def QS {Z : Dat Γ K Q Δ} (c c' : (MM Z).Cfg) : Prop :=
  c'.qryHead = c.qryHead ∧ ∀ p, readT c'.qry p = readT c.qry p

theorem QS.refl (c : (MM Z).Cfg) : QS c c := ⟨rfl, fun _ => rfl⟩

theorem QS.trans {c c' c'' : (MM Z).Cfg} (h1 : QS c c') (h2 : QS c' c'') : QS c c'' :=
  ⟨h2.1.trans h1.1, fun p => (h2.2 p).trans (h1.2 p)⟩

/-- The stacks are unchanged. -/
def SS (Z : Dat Γ K Q Δ) (c c' : (MM Z).Cfg) : Prop :=
  ∀ k, c'.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))

theorem SS.trans {c c' c'' : (MM Z).Cfg} (h1 : SS Z c c') (h2 : SS Z c' c'') : SS Z c c'' :=
  fun k => (h2 k).trans (h1 k)

/-- The emulated query tape is unchanged. -/
def ES (Z : Dat Γ K Q Δ) (c c' : (MM Z).Cfg) : Prop :=
  c'.work (ι Z (.inr none)) = c.work (ι Z (.inr none))

theorem ES.trans {c c' c'' : (MM Z).Cfg} (h1 : ES Z c c') (h2 : ES Z c' c'') : ES Z c c'' := Eq.trans h2 h1

variable (x : List Bool)

theorem stp_gen {c : (MM Z).Cfg} {s' : SQ Z} {w : Idx Z → Option (G Γ Δ) × SignType} {y' : Sym} {mq : Move}
    (hk : kd Z c.q = .compute) (h : Dc Z x c = (s', .stay, w, y', mq))
    (hw : ∀ i, w (.inl i) = (c.work (ι Z (.inl i)) 0, 0)) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = s' ∧ Fr Z c c'' ∧
      (∀ o : Option K, c''.work (ι Z (.inr o)) = mvT (c.work (ι Z (.inr o))) (w (.inr o))) ∧
      c''.qry = writeT c.qry c.qryHead y' ∧ c''.qryHead = mq.apply c.qryHead := by
  obtain ⟨c'', hs, h1, h2, h3, h4, h5⟩ := stp hk h
  exact ⟨c'', hs, h1, ⟨h2, fun i => by rw [h3, hw, mvT_nop]⟩, fun o => h3 _, h4, h5⟩

theorem stp_gen' {c : (MM Z).Cfg} {s' : SQ Z} {w : Idx Z → Option (G Γ Δ) × SignType}
    (hk : kd Z c.q = .compute) (h : Dc Z x c = (s', .stay, w, readT c.qry c.qryHead, .stay))
    (hw : ∀ i, w (.inl i) = (c.work (ι Z (.inl i)) 0, 0)) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = s' ∧ Fr Z c c'' ∧ QS c c'' ∧
      (∀ o : Option K, c''.work (ι Z (.inr o)) = mvT (c.work (ι Z (.inr o))) (w (.inr o))) := by
  obtain ⟨c'', hs, h1, h2, h3, h4, h5⟩ := stp_gen x hk h hw
  exact ⟨c'', hs, h1, h2, ⟨h5, fun p => by rw [h4, readT_writeT_self]⟩, h3⟩

theorem stp_nop {c : (MM Z).Cfg} {s' : SQ Z}
    (hk : kd Z c.q = .compute)
    (h : Dc Z x c = (s', .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay)) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = s' ∧ Fr Z c c'' ∧ QS c c'' ∧
      ∀ o : Option K, c''.work (ι Z (.inr o)) = c.work (ι Z (.inr o)) := by
  obtain ⟨c'', hs, h1, h2, h3, h4⟩ := stp_gen' x hk h (fun i => rfl)
  exact ⟨c'', hs, h1, h2, h3, fun o => by rw [h4]; exact mvT_nop _⟩

theorem stp_one {c : (MM Z).Cfg} {s' : SQ Z} {o₀ : Option K} {a : Option (G Γ Δ)} {m : SignType}
    (hk : kd Z c.q = .compute)
    (h : Dc Z x c = (s', .stay, one (fun j => c.work (ι Z j) 0) (.inr o₀) (a, m), readT c.qry c.qryHead, .stay)) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = s' ∧ Fr Z c c'' ∧ QS c c'' ∧
      c''.work (ι Z (.inr o₀)) = mvT (c.work (ι Z (.inr o₀))) (a, m) ∧
      ∀ o : Option K, o ≠ o₀ → c''.work (ι Z (.inr o)) = c.work (ι Z (.inr o)) := by
  obtain ⟨c'', hs, h1, h2, h3, h4⟩ := stp_gen' x hk h (fun i => by simp [one, nop])
  refine ⟨c'', hs, h1, h2, h3, by rw [h4]; simp [one], fun o ho => ?_⟩
  rw [h4]
  have : one (fun j => c.work (ι Z j) 0) (.inr o₀) (a, m) (.inr o) = (c.work (ι Z (.inr o)) 0, 0) := by
    simp [one, nop, ho]
  rw [this, mvT_nop]

/-! ## Mark the head, go to cell `0`, go to the first blank -/

variable {q : Z.M.Q}

theorem ph_mark {c : (MM Z).Cfg} (hq : c.q = .sim q) (hk : Z.M.kind q = .query) {qry : List Sym} {pos : ℕ}
    (he : EmuR (c.work (ι Z (.inr none))) qry pos none) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = .goL q ∧ Fr Z c c'' ∧ QS c c'' ∧ SS Z c c'' ∧
      EmuR (c''.work (ι Z (.inr none))) qry pos (some pos) := by
  have hD : Dc Z x c = (.goL q, .stay, one (fun j => c.work (ι Z j) 0) (.inr none)
      (encE ((decE (c.work (ι Z (.inr none)) 0)).1, (decE (c.work (ι Z (.inr none)) 0)).2.1, true), 0),
      readT c.qry c.qryHead, .stay) := by
    unfold Dc; rw [hq]; simp only [dl, hk]
  have hkd : kd Z c.q = .compute := by rw [hq]; simp only [kd, hk]
  obtain ⟨c'', hs, h1, h2, h3, h4, h5⟩ := stp_one x hkd hD
  refine ⟨c'', hs, h1, h2, h3, fun k => h5 _ (by simp), ?_⟩
  rw [h4]
  refine he.write (by simp) ?_ (fun _ _ => rfl) (fun p hp => by simp; omega)
  rw [he.at0]; simp

theorem ph_goL {qry : List Sym} {mk : Option ℕ} : ∀ (p : ℕ) (c : (MM Z).Cfg), c.q = .goL q →
    EmuR (c.work (ι Z (.inr none))) qry p mk →
    ∃ c'', Steps (MM Z) x (p + 1) c c'' ∧ c''.q = .goR q ∧ Fr Z c c'' ∧ QS c c'' ∧ SS Z c c'' ∧
      EmuR (c''.work (ι Z (.inr none))) qry 0 mk
  | 0, c, hq, he => by
    have hfl : (decE (c.work (ι Z (.inr none)) 0)).2.1 = true := by rw [he.at0]; simp
    have hD : Dc Z x c = (.goR q, .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hfl, ↓reduceIte]
    obtain ⟨c'', hs, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD
    exact ⟨c'', hs, h1, h2, h3, fun k => h4 _, by rw [h4]; exact he⟩
  | p + 1, c, hq, he => by
    have hfl : (decE (c.work (ι Z (.inr none)) 0)).2.1 = false := by rw [he.at0]; simp
    have hD : Dc Z x c = (.goL q, .stay, one (fun j => c.work (ι Z j) 0) (.inr none)
        (c.work (ι Z (.inr none)) 0, -1), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hfl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c1, hs, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD
    obtain ⟨c'', hs', h1', h2', h3', h4', h5'⟩ := ph_goL p c1 h1
      (by rw [h4]; exact he.mv (-1) (by zc))
    exact ⟨c'', Steps.trans' hs hs' (by omega), h1', h2.trans h2', h3.trans h3',
      SS.trans (fun k => h5 _ (by simp)) h4', h5'⟩

theorem ph_goR {qry : List Sym} {mk : Option ℕ} (s : List Bool) (hs : ∀ i, i < s.length → readT qry i ≠ none)
    (hn : readT qry s.length = none) : ∀ (n p : ℕ) (c : (MM Z).Cfg), p + n = s.length → c.q = .goR q →
    EmuR (c.work (ι Z (.inr none))) qry p mk →
    ∃ c'', Steps (MM Z) x (n + 1) c c'' ∧ c''.q = .cp0 q ∧ Fr Z c c'' ∧ QS c c'' ∧ SS Z c c'' ∧
      EmuR (c''.work (ι Z (.inr none))) qry s.length mk
  | 0, p, c, hp, hq, he => by
    have hp' : p = s.length := by omega
    subst hp'
    have hb : (decE (c.work (ι Z (.inr none)) 0)).1 = none := by rw [he.at0]; exact hn
    have hD : Dc Z x c = (.cp0 q, .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hb, ↓reduceIte]
    obtain ⟨c'', hs, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD
    exact ⟨c'', hs, h1, h2, h3, fun k => h4 _, by rw [h4]; exact he⟩
  | n + 1, p, c, hp, hq, he => by
    have hb : (decE (c.work (ι Z (.inr none)) 0)).1 ≠ none := by rw [he.at0]; exact hs p (by omega)
    have hD : Dc Z x c = (.goR q, .stay, one (fun j => c.work (ι Z j) 0) (.inr none)
        (c.work (ι Z (.inr none)) 0, 1), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hb, ↓reduceIte]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD
    obtain ⟨c'', hs', h1', h2', h3', h4', h5'⟩ := ph_goR s hs hn n (p + 1) c1 (by omega) h1
      (by rw [h4]; exact he.mv 1 (by zc))
    exact ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', h3.trans h3',
      SS.trans (fun k => h5 _ (by simp)) h4', h5'⟩

/-! ## Copy the query onto stack `k₀` (backwards), return to the mark -/

theorem ph_cp_step {qry : List Sym} {mk : Option ℕ} (s : List Bool)
    (hs : ∀ i (h : i < s.length), readT qry i = some s[i]) (i : ℕ) (c : (MM Z).Cfg) (hi : i < s.length)
    (hq : c.q = .cp q) (he : EmuR (c.work (ι Z (.inr none))) qry i mk)
    (hst : StkR (c.work (ι Z (.inr (some Z.k₀)))) ((s.drop (i + 1)).map Z.emb) 0) :
    ∃ c1, Steps (MM Z) x 1 c c1 ∧ c1.q = (if decide (i = 0) then .ret q else .cp q) ∧ Fr Z c c1 ∧ QS c c1 ∧
      (∀ k, k ≠ Z.k₀ → c1.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))) ∧
      c1.work (ι Z (.inr none)) = mvT (c.work (ι Z (.inr none)))
        (c.work (ι Z (.inr none)) 0, if decide (i = 0) then 0 else -1) ∧
      StkR (c1.work (ι Z (.inr (some Z.k₀)))) ((s.drop i).map Z.emb) 0 := by
  have h0 := he.at0
  rw [hs i hi] at h0
  have hpush : StkR (mvT (c.work (ι Z (.inr (some Z.k₀)))) (encS (Z.emb s[i]), -1))
      ((s.drop i).map Z.emb) 0 := by
    rw [List.drop_eq_getElem_cons hi, List.map_cons]; exact hst.push _
  have hD : Dc Z x c = (if decide (i = 0) then .ret q else .cp q, .stay,
      Function.update (one (fun j => c.work (ι Z j) 0) (.inr none)
        (c.work (ι Z (.inr none)) 0, if decide (i = 0) then 0 else -1))
        (.inr (some Z.k₀)) (encS (Z.emb s[i]), -1), readT c.qry c.qryHead, .stay) := by
    unfold Dc; rw [hq]; simp only [dl, h0]; rfl
  obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_gen' x (by rw [hq]; rfl) hD (fun i' => by simp [one, nop])
  refine ⟨c1, hs1, h1, h2, h3, ?_, ?_, ?_⟩
  · intro k hk; rw [h4]; simp [one, nop, hk, mvT_nop]
  · rw [h4]; simp [one]
  · rw [h4]; simpa using hpush

theorem ph_cp {qry : List Sym} {mk : Option ℕ} (s : List Bool)
    (hs : ∀ i (h : i < s.length), readT qry i = some s[i]) : ∀ (i : ℕ) (c : (MM Z).Cfg), i < s.length →
    c.q = .cp q → EmuR (c.work (ι Z (.inr none))) qry i mk →
    StkR (c.work (ι Z (.inr (some Z.k₀)))) ((s.drop (i + 1)).map Z.emb) 0 →
    ∃ c'', Steps (MM Z) x (i + 1) c c'' ∧ c''.q = .ret q ∧ Fr Z c c'' ∧ QS c c'' ∧
      (∀ k, k ≠ Z.k₀ → c''.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))) ∧
      EmuR (c''.work (ι Z (.inr none))) qry 0 mk ∧
      StkR (c''.work (ι Z (.inr (some Z.k₀)))) (s.map Z.emb) 0 := by
  intro i
  induction i with
  | zero =>
    intro c hi hq he hst
    obtain ⟨c1, hs1, h1, h2, h3, hO, hE, hK⟩ := ph_cp_step x s hs 0 c hi hq he hst
    refine ⟨c1, hs1, by rw [h1]; rfl, h2, h3, hO, ?_, by simpa using hK⟩
    rw [hE]; simp only [decide_true, ↓reduceIte, mvT_nop]; exact he
  | succ i ih =>
    intro c hi hq he hst
    obtain ⟨c1, hs1, h1, h2, h3, hO, hE, hK⟩ := ph_cp_step x s hs (i + 1) c hi hq he hst
    have hd : decide (i + 1 = 0) = false := by simp
    obtain ⟨c'', hs', h1', h2', h3', h4', h5', h6'⟩ := ih c1 (by omega)
      (by rw [h1, hd]; rfl) (by rw [hE]; simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact he.mv (-1) (by zc))
      hK
    exact ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', h3.trans h3',
      fun k hk => (h4' k hk).trans (hO k hk), h5', h6'⟩

theorem ph_cp0 {qry : List Sym} {mk : Option ℕ} (s : List Bool)
    (hs : ∀ i (h : i < s.length), readT qry i = some s[i]) (c : (MM Z).Cfg) (hq : c.q = .cp0 q)
    (he : EmuR (c.work (ι Z (.inr none))) qry s.length mk)
    (hst : ∀ k, StkR (c.work (ι Z (.inr (some k)))) [] 0) :
    ∃ c'', Steps (MM Z) x (s.length + 1) c c'' ∧ c''.q = .ret q ∧ Fr Z c c'' ∧ QS c c'' ∧
      EmuR (c''.work (ι Z (.inr none))) qry 0 mk ∧
      ∀ k, StkR (c''.work (ι Z (.inr (some k)))) (Function.update (fun _ => []) Z.k₀ (s.map Z.emb) k) 0 := by
  rcases hsl : s.length with _ | n
  · have hfl : (decE (c.work (ι Z (.inr none)) 0)).2.1 = true := by rw [he.at0, hsl]; simp
    have hD : Dc Z x c = (.ret q, .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hfl, ↓reduceIte]
    obtain ⟨c'', hs1, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero hsl
    refine ⟨c'', hs1, h1, h2, h3, by rw [h4]; rw [hsl] at he; exact he, fun k => ?_⟩
    rw [h4, hs0]
    by_cases hk : k = Z.k₀
    · subst hk; simpa using hst _
    · rw [Function.update_of_ne hk]; exact hst k
  · have hfl : (decE (c.work (ι Z (.inr none)) 0)).2.1 = false := by rw [he.at0, hsl]; simp
    have hD : Dc Z x c = (.cp q, .stay, one (fun j => c.work (ι Z j) 0) (.inr none)
        (c.work (ι Z (.inr none)) 0, -1), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hfl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD
    obtain ⟨c'', hs', h1', h2', h3', h4', h5', h6'⟩ := ph_cp x s hs n c1 (by omega) h1
      (by rw [h4]; exact he.mv (-1) (by rw [hsl]; zc))
      (by rw [h5 _ (by simp)]; rw [show n + 1 = s.length from hsl.symm, List.drop_length]; exact hst _)
    refine ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', h3.trans h3', h5', fun k => ?_⟩
    by_cases hk : k = Z.k₀
    · subst hk; simpa using h6'
    · rw [Function.update_of_ne hk, h4' k hk, h5 _ (by simpa using hk)]; exact hst k

theorem ph_ret {qry : List Sym} (h : ℕ) : ∀ (n p : ℕ) (c : (MM Z).Cfg), p + n = h → c.q = .ret q →
    EmuR (c.work (ι Z (.inr none))) qry p (some h) →
    ∃ c'', Steps (MM Z) x (n + 1) c c'' ∧ c''.q = .pop1 q Z.q₀ ∧ Fr Z c c'' ∧ QS c c'' ∧ SS Z c c'' ∧
      EmuR (c''.work (ι Z (.inr none))) qry h none
  | 0, p, c, hp, hq, he => by
    have hp' : p = h := by omega
    subst hp'
    have hmk : (decE (c.work (ι Z (.inr none)) 0)).2.2 = true := by rw [he.at0]; simp
    have hD : Dc Z x c = (.pop1 q Z.q₀, .stay, one (fun j => c.work (ι Z j) 0) (.inr none)
        (encE ((decE (c.work (ι Z (.inr none)) 0)).1, (decE (c.work (ι Z (.inr none)) 0)).2.1, false), 0),
        readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hmk, ↓reduceIte]
    obtain ⟨c'', hs, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD
    refine ⟨c'', hs, h1, h2, h3, fun k => h5 _ (by simp), ?_⟩
    rw [h4]
    refine he.write (by simp) ?_ (fun _ _ => rfl) (fun p hp => by simp; omega)
    rw [he.at0]; simp
  | n + 1, p, c, hp, hq, he => by
    have hmk : (decE (c.work (ι Z (.inr none)) 0)).2.2 = false := by rw [he.at0]; simp; omega
    have hD : Dc Z x c = (.ret q, .stay, one (fun j => c.work (ι Z j) 0) (.inr none)
        (c.work (ι Z (.inr none)) 0, 1), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hmk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD
    obtain ⟨c'', hs', h1', h2', h3', h4', h5'⟩ := ph_ret h n (p + 1) c1 (by omega) h1
      (by rw [h4]; exact he.mv 1 (by zc))
    exact ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', h3.trans h3',
      SS.trans (fun k => h5 _ (by simp)) h4', h5'⟩

end Frames

end QY

end Machine4
