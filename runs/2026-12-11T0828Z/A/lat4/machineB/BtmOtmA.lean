import Machine4.BDefs

/-!
# Writer O, part A: generic lemmas, and the 1:1 reduction of a `BTM Γ` to a `BTM Bool`
(run 2026-12-11T0828Z; adapted from run 2026-12-11T0428Z's `OneTapeA.lean`)

* `rd`/`wr` lemmas;
* reader B's `OracleTM`: runs of deterministic steps (`CRun`), monotonicity of `haltsBy` in the fuel, and stability
  of `pOut` in the fuel once every branch has halted;
* `toBoolB`: each work tape over `Option Γ` becomes `card Γ` work tapes over `Option Bool` (one-hot code, heads moving
  together); one step for one step, so `haltsBy` and `pOut` agree at every fuel.

All helper names live in the namespace `Machine4.BO`.
-/

noncomputable section

namespace Machine4
namespace BO

/-! ## Tape lemmas -/

theorem rd_wr {Γ : Type} (t : List (Option Γ)) (i : ℕ) (s : Option Γ) (j : ℕ) :
    rd (wr t i s) j = if j = i then s else rd t j := by
  unfold rd wr
  by_cases hi : i < t.length
  · rw [if_pos hi, List.getElem?_set]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Ne.symm hji, hji]
  · rw [if_neg hi]
    by_cases hji : j = i
    · subst hji
      rw [List.getElem?_append_right (by simp; omega)]
      simp
      rw [show j - (t.length + (j - t.length)) = 0 by omega]
      rfl
    · rw [if_neg hji]
      by_cases hjl : j < t.length
      · rw [List.append_assoc, List.getElem?_append_left hjl]
      · rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have h1 : t[j]? = none := List.getElem?_eq_none (by omega)
        rw [h1]
        rcases Nat.lt_or_gt_of_ne hji with h | h
        · rw [List.getElem?_append_left (by simp; omega)]
          simp [List.getElem?_replicate]
          split_ifs <;> rfl
        · rw [List.getElem?_append_right (by simp; omega)]
          simp
          try rw [List.getElem?_eq_none (by simp; omega)]
          try rfl

theorem rd_wr_rd {Γ : Type} (t : List (Option Γ)) (i : ℕ) : rd (wr t i (rd t i)) = rd t := by
  funext j; rw [rd_wr]; split_ifs with h <;> simp [h]

/-! ## Reader B's machine: deterministic runs, monotonicity -/

section OTM

open ReaderLat4B

variable (P : OracleTM) (w : List Sym)

/-- `n` deterministic steps lead from `c` to `d`. -/
def CRun : ℕ → Cfg P.Q → Cfg P.Q → Prop
  | 0, c, d => c = d
  | n + 1, c, d => ∃ c1, next P w c = .det c1 ∧ CRun n c1 d

variable {P w}

theorem CRun.trans : ∀ {a b : ℕ} {c d e : Cfg P.Q}, CRun P w a c d → CRun P w b d e → CRun P w (a + b) c e := by
  intro a
  induction a with
  | zero => intro b c d e h1 h2; cases h1; simpa using h2
  | succ a ih =>
    intro b c d e h1 h2
    obtain ⟨c1, h, h1⟩ := h1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨c1, h, ih h1 h2⟩

theorem CRun.one {c c1 : Cfg P.Q} (h : next P w c = .det c1) : CRun P w 1 c c1 := ⟨c1, h, rfl⟩

theorem CRun.hb : ∀ (n : ℕ) {c d : Cfg P.Q}, CRun P w n c d →
    ∀ m, (haltsBy P w (n + m) c ↔ haltsBy P w m d) := by
  intro n
  induction n with
  | zero => intro c d h m; have h' : c = d := h; subst h'; simp
  | succ n ih =>
    intro c d h m
    obtain ⟨c1, hn, h⟩ := h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [haltsBy, hn]
    exact ih h m

theorem CRun.po (O : List Sym → ℝ) (t : Bool) : ∀ (n : ℕ) {c d : Cfg P.Q}, CRun P w n c d →
    ∀ m, pOut P w O t (n + m) c = pOut P w O t m d := by
  intro n
  induction n with
  | zero => intro c d h m; have h' : c = d := h; subst h'; simp
  | succ n ih =>
    intro c d h m
    obtain ⟨c1, hn, h⟩ := h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [pOut, hn]
    exact ih h m

theorem otm_hb_succ : ∀ (N : ℕ) (c : Cfg P.Q), haltsBy P w N c → haltsBy P w (N + 1) c := by
  intro N
  induction N with
  | zero =>
    intro c h
    simp only [haltsBy] at h ⊢
    cases hn : next P w c <;> simp only [hn] at h ⊢
  | succ N ih =>
    intro c h
    rw [haltsBy] at h ⊢
    cases hn : next P w c <;> simp only [hn] at h ⊢
    · exact ih _ h
    · exact ⟨ih _ h.1, ih _ h.2⟩
    · exact ⟨ih _ h.1, ih _ h.2⟩

theorem otm_hb_mono {N N' : ℕ} {c : Cfg P.Q} (h : haltsBy P w N c) (hle : N ≤ N') : haltsBy P w N' c := by
  induction hle with
  | refl => exact h
  | step _ ih => exact otm_hb_succ _ _ ih

theorem otm_po_succ (O : List Sym → ℝ) (t : Bool) :
    ∀ (N : ℕ) (c : Cfg P.Q), haltsBy P w N c → pOut P w O t (N + 1) c = pOut P w O t N c := by
  intro N
  induction N with
  | zero =>
    intro c h
    simp only [haltsBy] at h
    simp only [pOut]
    cases hn : next P w c <;> simp only [hn] at h ⊢
  | succ N ih =>
    intro c h
    rw [haltsBy] at h
    rw [pOut, pOut]
    cases hn : next P w c <;> simp only [hn] at h ⊢
    · exact ih _ h
    · rw [ih _ h.1, ih _ h.2]
    · rw [ih _ h.1, ih _ h.2]

theorem otm_po_stable (O : List Sym → ℝ) (t : Bool) {N N' : ℕ} {c : Cfg P.Q} (h : haltsBy P w N c)
    (hle : N ≤ N') : pOut P w O t N' c = pOut P w O t N c := by
  induction hle with
  | refl => rfl
  | step hle' ih => rw [otm_po_succ O t _ _ (otm_hb_mono h hle'), ih]

end OTM

/-! ## The relation between two successors -/

/-- Two successors related through a relation on configurations (same kind, same answer word). -/
def NRel {C D : Type} (R : C → D → Prop) : BNext C → BNext D → Prop
  | .halted b, .halted b' => b = b'
  | .det c, .det d => R c d
  | .coin f, .coin g => ∀ b, R (f b) (g b)
  | .ask u f, .ask u' g => u = u' ∧ ∀ b, R (f b) (g b)
  | _, _ => False

/-- Generic transfer of `haltsBy` and `pOut` along a step-for-step relation of two `BTM`s. -/
theorem btm_transfer {Γ Γ' : Type} (M : BTM Γ) (M' : BTM Γ') (w : List ReaderLat4B.Sym)
    (R : M.Cfg → M'.Cfg → Prop) (hR : ∀ c c', R c c' → NRel R (M.next w c) (M'.next w c')) :
    ∀ (N : ℕ) (c : M.Cfg) (c' : M'.Cfg), R c c' →
      (M'.haltsBy w N c' ↔ M.haltsBy w N c) ∧
      ∀ (O : List ReaderLat4B.Sym → ℝ) (t : Bool), M'.pOut w O t N c' = M.pOut w O t N c := by
  intro N
  induction N with
  | zero =>
    intro c c' h
    have hn := hR c c' h
    simp only [BTM.haltsBy, BTM.pOut]
    cases h1 : M.next w c <;> cases h2 : M'.next w c' <;> rw [h1, h2] at hn <;> simp only [NRel] at hn
    · subst hn; simp
    all_goals simp
  | succ N ih =>
    intro c c' h
    have hn := hR c c' h
    simp only [BTM.haltsBy, BTM.pOut]
    cases h1 : M.next w c <;> cases h2 : M'.next w c' <;> rw [h1, h2] at hn <;> simp only [NRel] at hn
    · subst hn; simp
    · exact ih _ _ hn
    · refine ⟨and_congr (ih _ _ (hn true)).1 (ih _ _ (hn false)).1, fun O t => ?_⟩
      simp only [(ih _ _ (hn true)).2, (ih _ _ (hn false)).2]
    · obtain ⟨rfl, hn⟩ := hn
      refine ⟨and_congr (ih _ _ (hn true)).1 (ih _ _ (hn false)).1, fun O t => ?_⟩
      simp only [(ih _ _ (hn true)).2, (ih _ _ (hn false)).2]

/-! ## Reduction to the alphabet `Bool` -/

section BoolRed

variable {Γ : Type} [Fintype Γ]

/-- One-hot code of `Option Γ` on `card Γ` cells over `Option Bool` (blank ↦ all blank). -/
def encG (s : Option Γ) (k : Fin (Fintype.card Γ)) : Option Bool :=
  match s with
  | none => none
  | some g => some (decide (Fintype.equivFin Γ g = k))

theorem encG_inj : Function.Injective (encG (Γ := Γ)) := by
  intro s s' h
  cases s with
  | none =>
    cases s' with
    | none => rfl
    | some g' => have := congrFun h (Fintype.equivFin Γ g'); simp [encG] at this
  | some g =>
    cases s' with
    | none => have := congrFun h (Fintype.equivFin Γ g); simp [encG] at this
    | some g' =>
      have := congrFun h (Fintype.equivFin Γ g)
      simp [encG] at this
      rw [this]

/-- Decoding (any inverse of `encG` on its range). -/
def decG (v : Fin (Fintype.card Γ) → Option Bool) : Option Γ :=
  if h : ∃ s, encG s = v then h.choose else none

theorem decG_encG (s : Option Γ) : decG (encG s) = s := by
  have h : ∃ s', encG s' = encG s := ⟨s, rfl⟩
  simp only [decG, dif_pos h]
  exact encG_inj h.choose_spec

/-- The action of the machine over `Bool`. -/
def boolAct {K : ℕ} {Q : Type} : BAct Γ K Q → BAct Bool (K * Fintype.card Γ) Q
  | .halt b => .halt b
  | .step q' wv b mi mq => .step q' (fun t => (encG (wv (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2,
      (wv (finProdFinEquiv.symm t).1).2)) b mi mq
  | .flip k => .flip k
  | .ask k => .ask k

/-- The machine over `Bool`: tape `(i, k)` holds bit `k` of the one-hot code of tape `i`. -/
def toBoolB (M : BTM Γ) : BTM Bool where
  K := M.K * Fintype.card Γ
  Q := M.Q
  fintypeQ := M.fintypeQ
  init := M.init
  δ q s ws sq := boolAct (M.δ q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq)

variable (M : BTM Γ)

/-- The simulation relation of the reduction. -/
def Rep1 (c : M.Cfg) (c1 : (toBoolB M).Cfg) : Prop :=
  c1.st = c.st ∧ c1.ip = c.ip ∧ c1.qt = c.qt ∧ c1.qp = c.qp ∧
  (∀ t, c1.wh t = c.wh (finProdFinEquiv.symm t).1) ∧
  ∀ t j, rd (c1.work t) j = encG (rd (c.work (finProdFinEquiv.symm t).1) j) (finProdFinEquiv.symm t).2

theorem rep1_init : Rep1 M M.initCfg (toBoolB M).initCfg := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun t j => ?_⟩
  simp [BTM.initCfg, rd, encG]

theorem rep1_next (w : List ReaderLat4B.Sym) (c : M.Cfg) (c1 : (toBoolB M).Cfg) (h : Rep1 M c c1) :
    NRel (Rep1 M) (M.next w c) ((toBoolB M).next w c1) := by
  obtain ⟨hq, hi, hy, hyh, hh, hw⟩ := h
  have hsym : (fun i => decG (fun k => rd (c1.work (finProdFinEquiv (i, k)))
      (c1.wh (finProdFinEquiv (i, k))))) = fun i => rd (c.work i) (c.wh i) := by
    funext i
    have : (fun k => rd (c1.work (finProdFinEquiv (i, k))) (c1.wh (finProdFinEquiv (i, k)))) =
        encG (rd (c.work i) (c.wh i)) := by
      funext k
      have e1 := hw (finProdFinEquiv (i, k)) (c.wh i)
      have e2 := hh (finProdFinEquiv (i, k))
      simp only [Equiv.symm_apply_apply] at e1 e2
      exact (congrArg (rd (c1.work (finProdFinEquiv (i, k)))) e2).trans e1
    rw [this, decG_encG]
  unfold BTM.next
  simp only [toBoolB]
  rw [hsym, hq, hi, hy, hyh]
  cases M.δ c.st (ReaderLat4B.inputTape w c.ip) (fun i => rd (c.work i) (c.wh i)) (c.qt c.qp) with
  | halt b => rfl
  | step q' wv b mi mq =>
    refine ⟨rfl, rfl, rfl, rfl, fun t => ?_, fun t j => ?_⟩
    · simp only; rw [hh]
    · simp only
      rw [rd_wr, rd_wr, hh, hw]
      split_ifs <;> rfl
  | flip k => exact fun b => ⟨rfl, rfl, rfl, rfl, hh, hw⟩
  | ask k => exact ⟨rfl, fun b => ⟨rfl, rfl, rfl, rfl, hh, hw⟩⟩

theorem toBoolB_transfer (w : List ReaderLat4B.Sym) (N : ℕ) :
    ((toBoolB M).haltsBy w N (toBoolB M).initCfg ↔ M.haltsBy w N M.initCfg) ∧
    ∀ (O : List ReaderLat4B.Sym → ℝ) (t : Bool),
      (toBoolB M).pOut w O t N (toBoolB M).initCfg = M.pOut w O t N M.initCfg :=
  btm_transfer M (toBoolB M) w (Rep1 M) (rep1_next M w) N _ _ (rep1_init M)

end BoolRed

end BO
end Machine4
