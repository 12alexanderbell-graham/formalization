import Machine4.NtmBtmA

/-!
# Writer N, part B: one step through views, and the initial phase of `toB M` (copy `w` as `bEnc w` onto tape
`iI`, bring its head back to cell 0, mark cell 0 of tape `iQ`): `6 |w| + 2` deterministic steps.
-/

noncomputable section

namespace Machine4

namespace NB

open ReaderLat4A (Move Kind)

section Generic

variable {Γ' : Type} {M' : BTM Γ'} (w : List BS)

/-- One `step` action of the form `act1`, through views. -/
theorem step_act1 {c : M'.Cfg} {V : View Γ' M'.K M'.Q} (hV : view c = V) {q' : M'.Q} {i0 : Fin M'.K}
    {s : Option Γ'} {m : Move} {b : BS} {mi mq : ReaderLat4B.Mv}
    (h : M'.δ V.st (ReaderLat4B.inputTape w V.ip) (fun i => V.tp i (V.wh i)) (V.qt V.qp) =
      .step q' (act1 (fun i => V.tp i (V.wh i)) i0 s m) b mi mq) :
    ∃ c1, M'.next w c = .det c1 ∧ view c1 = ⟨q', V.ip + mi.val,
      Function.update V.tp i0 (fun j => if j = V.wh i0 then s else V.tp i0 j),
      Function.update V.wh i0 (m.apply (V.wh i0)), Function.update V.qt V.qp b, V.qp + mq.val⟩ := by
  obtain ⟨c1, h1, h2⟩ := next_step w hV h
  refine ⟨c1, h1, ?_⟩
  rw [h2]
  congr 1
  · funext i j
    by_cases hi : i = i0
    · subst hi; simp [act1]
    · simp only [act1, if_neg hi, Function.update_of_ne hi]
      split_ifs with hj <;> simp [hj]
  · funext i
    by_cases hi : i = i0
    · subst hi; simp [act1]
    · simp [act1, if_neg hi, Function.update_of_ne hi, Move.apply]

theorem next_flip {c : M'.Cfg} {k : Bool → M'.Q}
    (h : M'.δ c.st (ReaderLat4B.inputTape w c.ip) (fun i => rd (c.work i) (c.wh i)) (c.qt c.qp) = .flip k) :
    M'.next w c = .coin (fun b => { c with st := k b }) := by
  unfold BTM.next; rw [h]

theorem next_ask {c : M'.Cfg} {k : Bool → M'.Q}
    (h : M'.δ c.st (ReaderLat4B.inputTape w c.ip) (fun i => rd (c.work i) (c.wh i)) (c.qt c.qp) = .ask k) :
    M'.next w c = .ask (ReaderLat4B.wordFrom c.qt)
      (fun b => { c with st := k b, qt := fun _ => ReaderLat4B.Sym.blank, qp := 0 }) := by
  unfold BTM.next; rw [h]

theorem next_halt {c : M'.Cfg} {b : Bool}
    (h : M'.δ c.st (ReaderLat4B.inputTape w c.ip) (fun i => rd (c.work i) (c.wh i)) (c.qt c.qp) = .halt b) :
    M'.next w c = .halted b := by
  unfold BTM.next; rw [h]

end Generic

/-! ## Input tape and `bEnc` -/

theorem inputTape_lt (w : List BS) (k : ℕ) (h : k < w.length) :
    ReaderLat4B.inputTape w (k : ℤ) = w[k] := by
  unfold ReaderLat4B.inputTape
  rw [if_pos ⟨by omega, by exact_mod_cast h⟩]
  simp [h]

theorem inputTape_ge (w : List BS) (k : ℕ) (h : w.length ≤ k) :
    ReaderLat4B.inputTape w (k : ℤ) = .blank := by
  unfold ReaderLat4B.inputTape
  rw [if_neg (by intro ⟨_, h2⟩; have : (k : ℤ) < w.length := h2; omega)]

theorem inputTape_neg (w : List BS) : ReaderLat4B.inputTape w (-1) = .blank := by
  unfold ReaderLat4B.inputTape
  rw [if_neg (by omega)]

theorem bEnc_length (u : List BS) : (bEnc u).length = 3 * u.length := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    have e : bEnc (s :: u) = cB s ++ bEnc u := by simp only [bEnc, List.flatMap_cons]
    rw [e, List.length_append, ih, cB_eq]; simp; ring

theorem bEnc_take_succ (w : List BS) (k : ℕ) (h : k < w.length) :
    bEnc (w.take (k + 1)) = bEnc (w.take k) ++ [(b3 w[k]).1] ++ [(b3 w[k]).2.1] ++ [(b3 w[k]).2.2] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]
  simp only [bEnc, List.flatMap_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, cB_eq, List.append_assoc]
  rfl

theorem push_bit {Γ : Type} {f : ℕ → Option (G Γ)} {l : List Bool} (hf : ∀ j, decI (f j) = l[j]?) (b : Bool) :
    ∀ j, decI ((fun j => if j = l.length then some (bitc b) else f j) j) = (l ++ [b])[j]? := by
  intro j
  simp only
  by_cases hj : j = l.length
  · subst hj; simp [bitc, decI]
  · rw [if_neg hj, hf j]
    by_cases hl : j < l.length
    · rw [List.getElem?_append_left hl]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The initial phase -/

variable {Γ : Type} (M : NTM Γ)

theorem toB_δ : (toB M).δ = bdelta M := rfl

theorem iI_ne_iQ (K : ℕ) : iI K ≠ iQ K := by simp [iI, iQ, Fin.ext_iff]

theorem wi_ne_iI {K : ℕ} (i : Fin K) : wi i ≠ iI K := by
  simp only [wi, iI, ne_eq, Fin.ext_iff]; omega

theorem wi_ne_iQ {K : ℕ} (i : Fin K) : wi i ≠ iQ K := by
  simp only [wi, iQ, ne_eq, Fin.ext_iff]; omega

/-- The views during the initial phase. -/
def InitX (st : St M.Q) (ipv : ℤ) (l : List Bool) (h : ℕ) (V : View (G Γ) (toB M).K (toB M).Q) : Prop :=
  V.st = st ∧ V.ip = ipv ∧ (∀ i : Fin (M.K + 2), i ≠ iI M.K → V.tp i = (fun _ => none) ∧ V.wh i = 0) ∧
    (∀ j, decI (V.tp (iI M.K) j) = l[j]?) ∧ V.wh (iI M.K) = h ∧ V.qt = (fun _ => .blank) ∧ V.qp = 0

variable {M} (w : List BS)

theorem istep_write {c : (toB M).Cfg} {st st' : St M.Q} {ipv : ℤ} {l : List Bool} {b : Bool}
    {mi : ReaderLat4B.Mv} (hI : InitX M st ipv l l.length (view c))
    (h : bdelta M st (ReaderLat4B.inputTape w ipv) (fun i => (view c).tp i ((view c).wh i)) .blank =
      .step st' (act1 (fun i => (view c).tp i ((view c).wh i)) (iI M.K) (some (bitc b)) .right) .blank mi .stay) :
    ∃ c1, (toB M).next w c = .det c1 ∧ InitX M st' (ipv + mi.val) (l ++ [b]) (l ++ [b]).length (view c1) := by
  obtain ⟨hst, hip, hoth, htp, hwh, hqt, hqp⟩ := hI
  have h' : (toB M).δ (view c).st (ReaderLat4B.inputTape w (view c).ip)
      (fun i => (view c).tp i ((view c).wh i)) ((view c).qt (view c).qp) =
      .step st' (act1 (fun i => (view c).tp i ((view c).wh i)) (iI M.K) (some (bitc b)) .right) .blank mi .stay := by
    rw [toB_δ, hst, hip, hqt]; exact h
  obtain ⟨c1, h1, h2⟩ := step_act1 w rfl h'
  refine ⟨c1, h1, ?_⟩
  rw [h2]
  refine ⟨rfl, by rw [hip], fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact hoth i hi
  · simp only [Function.update_self]
    rw [hwh]
    exact push_bit htp b
  · simp only [Function.update_self, Move.apply]; rw [hwh]; simp
  · simp only; rw [hqt]; funext z; simp [Function.update]
  · simp only; rw [hqp]; rfl

theorem istep_keep {c : (toB M).Cfg} {st st' : St M.Q} {ipv : ℤ} {l : List Bool} {hd : ℕ} {m : Move}
    {mi : ReaderLat4B.Mv} (hI : InitX M st ipv l hd (view c))
    (h : bdelta M st (ReaderLat4B.inputTape w ipv) (fun i => (view c).tp i ((view c).wh i)) .blank =
      .step st' (act1 (fun i => (view c).tp i ((view c).wh i)) (iI M.K) ((view c).tp (iI M.K) ((view c).wh (iI M.K))) m)
        .blank mi .stay) :
    ∃ c1, (toB M).next w c = .det c1 ∧ InitX M st' (ipv + mi.val) l (m.apply hd) (view c1) := by
  obtain ⟨hst, hip, hoth, htp, hwh, hqt, hqp⟩ := hI
  have h' : (toB M).δ (view c).st (ReaderLat4B.inputTape w (view c).ip)
      (fun i => (view c).tp i ((view c).wh i)) ((view c).qt (view c).qp) =
      .step st' (act1 (fun i => (view c).tp i ((view c).wh i)) (iI M.K)
        ((view c).tp (iI M.K) ((view c).wh (iI M.K))) m) .blank mi .stay := by
    rw [toB_δ, hst, hip, hqt]; exact h
  obtain ⟨c1, h1, h2⟩ := step_act1 w rfl h'
  refine ⟨c1, h1, ?_⟩
  rw [h2]
  refine ⟨rfl, by rw [hip], fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact hoth i hi
  · simp only [Function.update_self]
    intro j
    by_cases hj : j = (view c).wh (iI M.K)
    · rw [if_pos hj, ← hj]; exact htp j
    · rw [if_neg hj]; exact htp j
  · simp only [Function.update_self]; rw [hwh]
  · simp only; rw [hqt]; funext z; simp [Function.update]
  · simp only; rw [hqp]; rfl

variable (hw : ReaderLat4B.Sym.blank ∉ w)
include hw

theorem getw_ne {k : ℕ} (h : k < w.length) : w[k] ≠ .blank := fun e => hw (e ▸ List.getElem_mem h)

theorem cp_loop : ∀ (n k : ℕ) (c : (toB M).Cfg), k + n = w.length →
    InitX M .cp k (bEnc (w.take k)) (3 * k) (view c) →
    ∃ d, DRun (toB M) w (3 * n) c d ∧ InitX M .cp w.length (bEnc w) (3 * w.length) (view d) := by
  intro n
  induction n with
  | zero =>
    intro k c hk hI
    refine ⟨c, rfl, ?_⟩
    have hk' : k = w.length := by omega
    subst hk'
    rwa [List.take_length] at hI
  | succ n ih =>
    intro k c hk hI
    have hkl : k < w.length := by omega
    have hne := getw_ne w hw hkl
    have hlen : (bEnc (w.take k)).length = 3 * k := by
      rw [bEnc_length, List.length_take]; congr 1; omega
    rw [← hlen] at hI
    -- three steps
    obtain ⟨c1, h1, hI1⟩ := istep_write (st' := .cp1 (b3 w[k]).2.1 (b3 w[k]).2.2) (b := (b3 w[k]).1)
      (mi := .stay) w hI (by
        simp only [bdelta]; rw [inputTape_lt w k hkl, if_neg hne])
    obtain ⟨c2, h2, hI2⟩ := istep_write (st' := .cp2 (b3 w[k]).2.2) (b := (b3 w[k]).2.1)
      (mi := .stay) w hI1 (by simp only [bdelta])
    obtain ⟨c3, h3, hI3⟩ := istep_write (st' := .cp) (b := (b3 w[k]).2.2)
      (mi := .right) w hI2 (by simp only [bdelta])
    rw [← bEnc_take_succ w k hkl] at hI3
    have hl3 : (bEnc (List.take (k + 1) w)).length = 3 * (k + 1) := by
      rw [bEnc_length, List.length_take]; congr 1; omega
    rw [hl3] at hI3
    have hip : (k : ℤ) + ReaderLat4B.Mv.stay.val + ReaderLat4B.Mv.stay.val + ReaderLat4B.Mv.right.val =
        ((k + 1 : ℕ) : ℤ) := by simp [ReaderLat4B.Mv.val]
    rw [hip] at hI3
    obtain ⟨d, hd, hId⟩ := ih (k + 1) c3 (by omega) hI3
    refine ⟨d, ?_, hId⟩
    rw [show 3 * (n + 1) = 1 + (1 + (1 + 3 * n)) by ring]
    exact (DRun.one w h1).trans w ((DRun.one w h2).trans w ((DRun.one w h3).trans w hd))

theorem rc_loop : ∀ (m : ℕ) (c : (toB M).Cfg), m ≤ w.length →
    InitX M .rc ((m : ℤ) - 1) (bEnc w) (3 * m) (view c) →
    ∃ d, DRun (toB M) w (3 * m) c d ∧ InitX M .rc (-1) (bEnc w) 0 (view d) := by
  intro m
  induction m with
  | zero => intro c _ hI; exact ⟨c, rfl, by simpa using hI⟩
  | succ m ih =>
    intro c hm hI
    have hml : m < w.length := by omega
    have hne := getw_ne w hw hml
    obtain ⟨c1, h1, hI1⟩ := istep_keep (st' := .r1) (m := .left) (mi := .left) w hI (by
        simp only [bdelta]
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, inputTape_lt w m hml, if_neg hne])
    obtain ⟨c2, h2, hI2⟩ := istep_keep (st' := .r2) (m := .left) (mi := .stay) w hI1 (by simp only [bdelta])
    obtain ⟨c3, h3, hI3⟩ := istep_keep (st' := .rc) (m := .left) (mi := .stay) w hI2 (by simp only [bdelta])
    have hip : ((m + 1 : ℕ) : ℤ) - 1 + ReaderLat4B.Mv.left.val + ReaderLat4B.Mv.stay.val +
        ReaderLat4B.Mv.stay.val = (m : ℤ) - 1 := by simp [ReaderLat4B.Mv.val]; ring
    have hh : Move.left.apply (Move.left.apply (Move.left.apply (3 * (m + 1)))) = 3 * m := by
      simp only [Move.apply]; omega
    rw [hip, hh] at hI3
    obtain ⟨d, hd, hId⟩ := ih c3 (by omega) hI3
    refine ⟨d, ?_, hId⟩
    rw [show 3 * (m + 1) = 1 + (1 + (1 + 3 * m)) by ring]
    exact (DRun.one w h1).trans w ((DRun.one w h2).trans w ((DRun.one w h3).trans w hd))

end NB

end Machine4
