import Fwd4.ClockA

/-! Writer W1, part B: phase 1 of the clocked machine (rulers, rewind, odometer). -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

section Phase1

variable {Γ : Type} (M : NTM Γ) (E : ℕ) (x : List Bool)

def tapeN (c : (clocked M E).Cfg) (e : ℕ) : List (Option (G' Γ)) :=
  if h : e < M.K + 1 + E then c.work ⟨e, h⟩ else []

def headN (c : (clocked M E).Cfg) (e : ℕ) : ℕ :=
  if h : e < M.K + 1 + E then c.workHead ⟨e, h⟩ else 0

def upd {α : Type} (f : ℕ → α) (h : ℕ) (s : α) : ℕ → α := fun j => if j = h then s else f j

def pat (w : ℕ) : ℕ → Option (G' Γ) := fun p => if 1 ≤ p ∧ p ≤ w then markS else none

/-- Phase-1 configurations. -/
def G1 (c : (clocked M E).Cfg) (st : St M.Q E) (ih : ℕ) (cl : ℕ → Option (G' Γ)) (ch : ℕ)
    (dg : ℕ → ℕ → Option (G' Γ)) (dh : ℕ → ℕ) : Prop :=
  c.q = st ∧ c.inHead = ih ∧
  (∀ i : Fin (M.K + 1 + E), i.val < M.K → rd (c.work i) = (fun _ => none) ∧ c.workHead i = 0) ∧
  readT c.qry = readT [] ∧ c.qryHead = 0 ∧
  rd (tapeN M E c M.K) = cl ∧ headN M E c M.K = ch ∧
  ∀ j, j < E → rd (tapeN M E c (M.K + 1 + j)) = dg j ∧ headN M E c (M.K + 1 + j) = dh j

theorem rd_wr_self {α : Type} (t : List (Option α)) (h : ℕ) : rd (wr t h (rd t h)) = rd t := by
  funext j; rw [rd_wr']; split_ifs with hj
  · subst hj; rfl
  · rfl

theorem rd_wr_fun {α : Type} (t : List (Option α)) (h : ℕ) (s : Option α) :
    rd (wr t h s) = upd (rd t) h s := by
  funext j; rw [rd_wr']; rfl

theorem upd_self {α : Type} (f : ℕ → α) (h : ℕ) : upd f h (f h) = f := by
  funext j; unfold upd; split_ifs with hj
  · subst hj; rfl
  · rfl

theorem rdN_eq (c : (clocked M E).Cfg) (e : ℕ) (he : e < M.K + 1 + E) :
    rdN M E (fun i => rd (c.work i) (c.workHead i)) e = rd (tapeN M E c e) (headN M E c e) := by
  unfold rdN tapeN headN; rw [dif_pos he, dif_pos he, dif_pos he]; rfl

theorem g1_congr {c : (clocked M E).Cfg} {st ih cl ch dg dh cl' ch' dg' dh'}
    (h : G1 M E c st ih cl ch dg dh) (h1 : cl = cl') (h2 : ch = ch')
    (h3 : ∀ j, j < E → dg j = dg' j ∧ dh j = dh' j) : G1 M E c st ih cl' ch' dg' dh' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨a1, a2, a3, a4, a5, h1 ▸ a6, h2 ▸ a7, fun j hj => ?_⟩
  rw [← (h3 j hj).1, ← (h3 j hj).2]; exact a8 j hj

theorem g1_step (c : (clocked M E).Cfg) {st ih cl ch dg dh} (h : G1 M E c st ih cl ch dg dh)
    (st' : St M.Q E) (mi : Move) (fc : Option (G' Γ) × Move) (fd : ℕ → Option (G' Γ) × Move)
    (hd : delta' M E st (x[ih]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead) =
      (st', mi, act M E (fun i => rd (c.work i) (c.workHead i)) fc fd, readT c.qry c.qryHead, .stay)) :
    G1 M E ((clocked M E).stepCompute x c) st' (mi.apply ih) (upd cl ch fc.1) (fc.2.apply ch)
      (fun j => upd (dg j) (dh j) (fd j).1) (fun j => (fd j).2.apply (dh j)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  have hs : (clocked M E).stepCompute x c =
      { q := st', inHead := mi.apply c.inHead,
        work := fun i => wr (c.work i) (c.workHead i)
          (act M E (fun i => rd (c.work i) (c.workHead i)) fc fd i).1,
        workHead := fun i => (act M E (fun i => rd (c.work i) (c.workHead i)) fc fd i).2.apply
          (c.workHead i),
        qry := writeT c.qry c.qryHead (readT c.qry c.qryHead), qryHead := Move.stay.apply c.qryHead } := by
    unfold NTM.stepCompute
    simp only [clocked]
    rw [a1, a2]
    rw [hd]
  rw [hs]
  refine ⟨rfl, by rw [a2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := a3 i hi
    simp only [act, hi, if_true]
    refine ⟨?_, by simp [Move.apply, this.2]⟩
    rw [rd_wr_self]; exact this.1
  · rw [← a4]; funext j; rw [readT_writeT']; split_ifs with hj
    · subst hj; rfl
    · rfl
  · simp [Move.apply, a5]
  · have hK : M.K < M.K + 1 + E := by omega
    rw [← a6, ← a7]
    simp only [tapeN, headN, hK, dif_pos, act, lt_irrefl, if_false, if_true]
    rw [rd_wr_fun]
  · have hK : M.K < M.K + 1 + E := by omega
    rw [← a7]
    simp only [tapeN, headN, hK, dif_pos, act, lt_irrefl, if_false, if_true]
  · intro j hj
    have hK : M.K + 1 + j < M.K + 1 + E := by omega
    obtain ⟨b1, b2⟩ := a8 j hj
    beta_reduce
    rw [← b1, ← b2]
    have e1 : ¬ (M.K + 1 + j < M.K) := by omega
    have e2 : ¬ (M.K + 1 + j = M.K) := by omega
    have e3 : M.K + 1 + j - M.K - 1 = j := by omega
    simp only [tapeN, headN, hK, dif_pos, act, e1, e2, e3, if_false]
    exact ⟨rd_wr_fun _ _ _, trivial⟩

theorem upd_pat_zero (w : ℕ) : upd (pat (Γ := Γ) w) 0 none = pat w := by
  funext p; unfold upd pat; split_ifs <;> first | rfl | (exfalso; omega)

theorem upd_pat_succ (w : ℕ) : upd (pat (Γ := Γ) w) (w + 1) markS = pat (w + 1) := by
  funext p; unfold upd pat; split_ifs <;> first | rfl | (exfalso; omega)

variable {M E}

theorem G1.clk {c : (clocked M E).Cfg} {st ih cl ch dg dh} (h : G1 M E c st ih cl ch dg dh) :
    rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K = cl ch := by
  rw [rdN_eq M E c _ (by omega), h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]

theorem G1.dig {c : (clocked M E).Cfg} {st ih cl ch dg dh} (h : G1 M E c st ih cl ch dg dh) (j : ℕ)
    (hj : j < E) : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1 + j) = dg j (dh j) := by
  rw [rdN_eq M E c _ (by omega), (h.2.2.2.2.2.2.2 j hj).1, (h.2.2.2.2.2.2.2 j hj).2]

theorem G1.clk_keep {c : (clocked M E).Cfg} {st ih cl ch dg dh} (h : G1 M E c st ih cl ch dg dh) :
    upd cl ch (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K) = cl := by
  rw [h.clk]; exact upd_self _ _

theorem G1.dly_keep {c : (clocked M E).Cfg} {st ih cl ch dg dh} (h : G1 M E c st ih cl ch dg dh)
    (mv : ℕ → Move) (j : ℕ) (hj : j < E) :
    upd (dg j) (dh j) (dly M E (fun i => rd (c.work i) (c.workHead i)) mv j).1 = dg j := by
  unfold dly; rw [h.dig j hj]; exact upd_self _ _

theorem t_init (c : (clocked M E).Cfg) (h : G1 M E c .init 0 (pat 0) 0 (fun _ => pat 0) (fun _ => 0)) :
    G1 M E ((clocked M E).stepCompute x c) .scan 0 (pat 0) 1 (fun _ => pat 0) (fun _ => 1) := by
  have := g1_step M E x c h .scan .stay (none, .right) (fun _ => (none, .right)) rfl
  refine g1_congr M E this (upd_pat_zero 0) rfl ?_
  intro j _; exact ⟨upd_pat_zero 0, rfl⟩

theorem t_scan (c : (clocked M E).Cfg) (i : ℕ) (hi : i < x.length)
    (h : G1 M E c .scan i (pat 0) 1 (fun _ => pat i) (fun _ => i + 1)) :
    G1 M E ((clocked M E).stepCompute x c) .scan (i + 1) (pat 0) 1 (fun _ => pat (i + 1)) (fun _ => i + 2) := by
  have hx : x[i]? = some x[i] := List.getElem?_eq_getElem hi
  have := g1_step M E x c h .scan .right (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (fun _ => (markS, .right)) (by rw [hx]; rfl)
  refine g1_congr M E this h.clk_keep rfl ?_
  intro j _; exact ⟨upd_pat_succ i, rfl⟩

theorem t_scanEnd (c : (clocked M E).Cfg)
    (h : G1 M E c .scan x.length (pat 0) 1 (fun _ => pat x.length) (fun _ => x.length + 1)) :
    G1 M E ((clocked M E).stepCompute x c) .rew x.length (pat 0) 1 (fun _ => pat (x.length + 1))
      (fun _ => x.length) := by
  have hx : x[x.length]? = none := by simp
  have := g1_step M E x c h .rew .stay (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (fun _ => (markS, .left)) (by rw [hx]; rfl)
  refine g1_congr M E this h.clk_keep rfl ?_
  intro j _; exact ⟨upd_pat_succ _, rfl⟩

theorem t_rew (c : (clocked M E).Cfg) (L k : ℕ) (hk : k + 1 ≤ L) (hE : 0 < E)
    (h : G1 M E c .rew (k + 1) (pat 0) 1 (fun _ => pat L) (fun _ => k + 1)) :
    G1 M E ((clocked M E).stepCompute x c) .rew k (pat 0) 1 (fun _ => pat L) (fun _ => k) := by
  have hr : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1) = some (Sum.inr ()) := by
    have := h.dig 0 hE; simp only [Nat.add_zero] at this; rw [this]
    simp [pat, markS]; omega
  have := g1_step M E x c h .rew .left (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun _ => .left) (by simp only [delta']; rw [hr])
  refine g1_congr M E this h.clk_keep rfl ?_
  intro j hj; exact ⟨h.dly_keep _ j hj, rfl⟩

theorem t_rewEnd (c : (clocked M E).Cfg) (L : ℕ) (hE : 0 < E)
    (h : G1 M E c .rew 0 (pat 0) 1 (fun _ => pat L) (fun _ => 0)) :
    G1 M E ((clocked M E).stepCompute x c) (.inc 0) 0 (pat 0) 1 (fun _ => pat L) (fun _ => 1) := by
  have hr : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1) = none := by
    have := h.dig 0 hE; simp only [Nat.add_zero] at this; rw [this]
    simp [pat]
  have := g1_step M E x c h (.inc 0) .stay (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun _ => .right) (by simp only [delta']; rw [hr])
  refine g1_congr M E this h.clk_keep rfl ?_
  intro j hj; exact ⟨h.dly_keep _ j hj, rfl⟩

theorem t_incMark (c : (clocked M E).Cfg) (L w j : ℕ) (hj : j < E) (dh : ℕ → ℕ)
    (hp : 1 ≤ dh j ∧ dh j ≤ L)
    (h : G1 M E c (.inc ⟨j, by omega⟩) 0 (pat w) (w + 1) (fun _ => pat L) dh) :
    G1 M E ((clocked M E).stepCompute x c) (.inc 0) 0 (pat (w + 1)) (w + 2) (fun _ => pat L)
      (Function.update dh j (dh j + 1)) := by
  have hr : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1 + j) = some (Sum.inr ()) := by
    rw [h.dig j hj]; simp [pat, markS]; omega
  have := g1_step M E x c h (.inc 0) .stay (markS, .right)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun i => if i = j then .right else .stay)
    (by simp only [delta', dif_pos hj]; rw [hr])
  refine g1_congr M E this (upd_pat_succ w) rfl ?_
  intro i hi; refine ⟨h.dly_keep _ i hi, ?_⟩
  by_cases hij : i = j
  · subst hij; simp [dly, Move.apply]
  · simp [dly, Move.apply, hij, Function.update]

theorem t_incBlank (c : (clocked M E).Cfg) (L w j : ℕ) (hj : j < E) (dh : ℕ → ℕ)
    (hp : dh j = L + 1)
    (h : G1 M E c (.inc ⟨j, by omega⟩) 0 (pat w) (w + 1) (fun _ => pat L) dh) :
    G1 M E ((clocked M E).stepCompute x c) (.reset ⟨j, hj⟩) 0 (pat w) (w + 1) (fun _ => pat L)
      (Function.update dh j L) := by
  have hr : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1 + j) = none := by
    rw [h.dig j hj]; simp [pat]; omega
  have := g1_step M E x c h (.reset ⟨j, hj⟩) .stay
    (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun i => if i = j then .left else .stay)
    (by simp only [delta', dif_pos hj]; rw [hr])
  refine g1_congr M E this h.clk_keep rfl ?_
  intro i hi; refine ⟨h.dly_keep _ i hi, ?_⟩
  by_cases hij : i = j
  · subst hij; simp [dly, Move.apply, hp]
  · simp [dly, Move.apply, hij, Function.update]

theorem t_resetMark (c : (clocked M E).Cfg) (L w j : ℕ) (hj : j < E) (dh : ℕ → ℕ)
    (hp : 1 ≤ dh j ∧ dh j ≤ L)
    (h : G1 M E c (.reset ⟨j, hj⟩) 0 (pat w) (w + 1) (fun _ => pat L) dh) :
    G1 M E ((clocked M E).stepCompute x c) (.reset ⟨j, hj⟩) 0 (pat w) (w + 1) (fun _ => pat L)
      (Function.update dh j (dh j - 1)) := by
  have hr : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1 + j) = some (Sum.inr ()) := by
    rw [h.dig j hj]; simp [pat, markS]; omega
  have := g1_step M E x c h (.reset ⟨j, hj⟩) .stay
    (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun i => if i = j then .left else .stay)
    (by simp only [delta']; rw [hr])
  refine g1_congr M E this h.clk_keep rfl ?_
  intro i hi; refine ⟨h.dly_keep _ i hi, ?_⟩
  by_cases hij : i = j
  · subst hij; simp [dly, Move.apply]
  · simp [dly, Move.apply, hij, Function.update]

theorem t_resetBlank (c : (clocked M E).Cfg) (L w j : ℕ) (hj : j < E) (dh : ℕ → ℕ)
    (hp : dh j = 0)
    (h : G1 M E c (.reset ⟨j, hj⟩) 0 (pat w) (w + 1) (fun _ => pat L) dh) :
    G1 M E ((clocked M E).stepCompute x c) (.inc ⟨j + 1, by omega⟩) 0 (pat w) (w + 1) (fun _ => pat L)
      (Function.update dh j 1) := by
  have hr : rdN M E (fun i => rd (c.work i) (c.workHead i)) (M.K + 1 + j) = none := by
    rw [h.dig j hj]; simp [pat, hp]
  have := g1_step M E x c h (.inc ⟨j + 1, by omega⟩) .stay
    (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .stay)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun i => if i = j then .right else .stay)
    (by simp only [delta']; rw [hr])
  refine g1_congr M E this h.clk_keep rfl ?_
  intro i hi; refine ⟨h.dly_keep _ i hi, ?_⟩
  by_cases hij : i = j
  · subst hij; simp [dly, Move.apply, hp]
  · simp [dly, Move.apply, hij, Function.update]

theorem t_fin (c : (clocked M E).Cfg) (w : ℕ) (dg : ℕ → ℕ → Option (G' Γ)) (dh : ℕ → ℕ)
    (h : G1 M E c (.inc ⟨E, by omega⟩) 0 (pat w) (w + 1) dg dh) :
    G1 M E ((clocked M E).stepCompute x c) (.sim M.start) 0 (pat w) w dg dh := by
  have := g1_step M E x c h (.sim M.start) .stay
    (rdN M E (fun i => rd (c.work i) (c.workHead i)) M.K, .left)
    (dly M E (fun i => rd (c.work i) (c.workHead i)) fun _ => .stay)
    (by simp only [delta', lt_irrefl, dif_neg, not_false_eq_true])
  refine g1_congr M E this h.clk_keep rfl ?_
  intro i hi; exact ⟨h.dly_keep _ i hi, rfl⟩

end Phase1

end Fwd4
