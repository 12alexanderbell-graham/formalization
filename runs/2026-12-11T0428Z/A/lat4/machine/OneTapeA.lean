import Machine4.Model

/-!
# Writer B2, part A: generic tape lemmas, monotonicity and bounds of `haltProb`, and the 1:1 reduction
of an `NTM Γ` to an `NTM Bool` (each tape over `Option Γ` becomes `card Γ` tapes over `Option Bool`,
one-hot coded, heads moving together).
-/

noncomputable section

namespace Machine4

open ReaderLat4A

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

theorem readT_eq_rd (t : List Sym) (i : ℕ) : readT t i = rd t i := rfl

theorem readT_writeT (t : List Sym) (i : ℕ) (s : Sym) (j : ℕ) :
    readT (writeT t i s) j = if j = i then s else readT t j :=
  rd_wr t i s j

theorem readT_writeT_self (t : List Sym) (i : ℕ) :
    readT (writeT t i (readT t i)) = readT t := by
  funext j; rw [readT_writeT]; split_ifs with h <;> simp [h]

theorem tapeContent_congr : ∀ (t t' : List Sym), readT t = readT t' → tapeContent t = tapeContent t'
  | [], [], _ => rfl
  | [], b :: t', h => by
      have hb : b = none := by have := congrFun h 0; simpa [readT] using this.symm
      subst hb; simp [tapeContent]
  | a :: t, [], h => by
      have ha : a = none := by have := congrFun h 0; simpa [readT] using this
      subst ha; simp [tapeContent]
  | a :: t, b :: t', h => by
      have hab : a = b := by have := congrFun h 0; simpa [readT] using this
      subst hab
      have ht : readT t = readT t' := by
        funext j; have := congrFun h (j + 1); simpa [readT] using this
      have ih := tapeContent_congr t t' ht
      cases a with
      | none => simp [tapeContent]
      | some v =>
        simp only [tapeContent, List.takeWhile_cons, Option.isSome_some, ↓reduceIte,
          List.filterMap_cons] at ih ⊢
        rw [ih]

/-! ## `haltVal` -/

theorem haltVal_nonneg (k : Kind) (out : Bool) : 0 ≤ haltVal k out := by
  cases k <;> cases out <;> simp [haltVal]

theorem haltVal_le_one (k : Kind) (out : Bool) : haltVal k out ≤ 1 := by
  cases k <;> cases out <;> simp [haltVal]

/-! ## Reader A's machine: bounds and monotonicity of `haltProb` -/

section POTMlemmas

variable (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem potm_hp_bounds : ∀ (N : ℕ) (c : Cfg M), 0 ≤ haltProb M O x out N c ∧ haltProb M O x out N c ≤ 1 := by
  intro N
  induction N with
  | zero => intro c; simp only [haltProb]; exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
  | succ N ih =>
    intro c
    simp only [haltProb]
    cases M.kind c.q
    · exact ih _
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onFlip c.q false }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onFlip c.q true }
      constructor <;> nlinarith
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onAnswer c.q true }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      constructor <;> nlinarith
    · exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
    · exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩

theorem potm_hp_succ : ∀ (N : ℕ) (c : Cfg M), haltProb M O x out N c ≤ haltProb M O x out (N + 1) c := by
  intro N
  induction N with
  | zero =>
    intro c
    simp only [haltProb]
    cases M.kind c.q <;> simp only [haltVal, le_refl]
    · exact (potm_hp_bounds M O x out 0 _).1
    · have h1 := haltVal_nonneg (M.kind (M.onFlip c.q false)) out
      have h2 := haltVal_nonneg (M.kind (M.onFlip c.q true)) out
      simp only [haltVal] at h1 h2
      linarith
    · have h1 := haltVal_nonneg (M.kind (M.onAnswer c.q true)) out
      have h2 := haltVal_nonneg (M.kind (M.onAnswer c.q false)) out
      simp only [haltVal] at h1 h2
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_nonneg p0 h1
      have := mul_nonneg (sub_nonneg.mpr p1) h2
      linarith
  | succ N ih =>
    intro c
    rw [haltProb, haltProb]
    cases M.kind c.q
    · exact ih _
    · have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · have h1 := ih { c with q := M.onAnswer c.q true }
      have h2 := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_le_mul_of_nonneg_left h1 p0
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr p1)
      linarith
    · exact le_rfl
    · exact le_rfl

theorem potm_hp_mono (c : Cfg M) {N N' : ℕ} (h : N ≤ N') :
    haltProb M O x out N c ≤ haltProb M O x out N' c := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (potm_hp_succ M O x out _ c)

end POTMlemmas

/-! ## The `NTM`: bounds and monotonicity of `haltProb` -/

section NTMlemmas

variable {Γ : Type} (M : NTM Γ) (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem ntm_hp_bounds : ∀ (N : ℕ) (c : M.Cfg), 0 ≤ M.haltProb O x out N c ∧ M.haltProb O x out N c ≤ 1 := by
  intro N
  induction N with
  | zero => intro c; simp only [NTM.haltProb]; exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
  | succ N ih =>
    intro c
    simp only [NTM.haltProb]
    cases M.kind c.q
    · exact ih _
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onFlip c.q false }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onFlip c.q true }
      constructor <;> nlinarith
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onAnswer c.q true }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      constructor <;> nlinarith
    · exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
    · exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩

theorem ntm_hp_succ : ∀ (N : ℕ) (c : M.Cfg), M.haltProb O x out N c ≤ M.haltProb O x out (N + 1) c := by
  intro N
  induction N with
  | zero =>
    intro c
    simp only [NTM.haltProb]
    cases M.kind c.q <;> simp only [haltVal, le_refl]
    · exact (ntm_hp_bounds M O x out 0 _).1
    · have h1 := haltVal_nonneg (M.kind (M.onFlip c.q false)) out
      have h2 := haltVal_nonneg (M.kind (M.onFlip c.q true)) out
      simp only [haltVal] at h1 h2
      linarith
    · have h1 := haltVal_nonneg (M.kind (M.onAnswer c.q true)) out
      have h2 := haltVal_nonneg (M.kind (M.onAnswer c.q false)) out
      simp only [haltVal] at h1 h2
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_nonneg p0 h1
      have := mul_nonneg (sub_nonneg.mpr p1) h2
      linarith
  | succ N ih =>
    intro c
    rw [NTM.haltProb, NTM.haltProb]
    cases M.kind c.q
    · exact ih _
    · have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · have h1 := ih { c with q := M.onAnswer c.q true }
      have h2 := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_le_mul_of_nonneg_left h1 p0
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr p1)
      linarith
    · exact le_rfl
    · exact le_rfl

theorem ntm_hp_mono (c : M.Cfg) {N N' : ℕ} (h : N ≤ N') :
    M.haltProb O x out N c ≤ M.haltProb O x out N' c := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ntm_hp_succ M O x out _ c)

/-- `stepCompute` through projections. -/
theorem ntm_stepCompute_eq (c : M.Cfg) :
    M.stepCompute x c =
      { q := (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead)).1,
        inHead := (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.1.apply c.inHead,
        work := fun i => wr (c.work i) (c.workHead i) ((M.delta c.q (x[c.inHead]?)
          (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead)).2.2.1 i).1,
        workHead := fun i => ((M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.2.1 i).2.apply (c.workHead i),
        qry := writeT c.qry c.qryHead (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.2.2.1,
        qryHead := (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i))
          (readT c.qry c.qryHead)).2.2.2.2.apply c.qryHead } := rfl

end NTMlemmas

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

/-- The machine over `Bool`: tape `(i, k)` holds bit `k` of the one-hot code of tape `i`. -/
def toBool (M : NTM Γ) : NTM Bool where
  K := M.K * Fintype.card Γ
  Q := M.Q
  fintypeQ := M.fintypeQ
  start := M.start
  kind := M.kind
  delta q s ws sq :=
    ((M.delta q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq).1,
     (M.delta q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq).2.1,
     fun t => (encG ((M.delta q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq).2.2.1
                  (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2,
               ((M.delta q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq).2.2.1
                  (finProdFinEquiv.symm t).1).2),
     (M.delta q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq).2.2.2.1,
     (M.delta q s (fun i => decG (fun k => ws (finProdFinEquiv (i, k)))) sq).2.2.2.2)
  onFlip := M.onFlip
  onAnswer := M.onAnswer

variable (M : NTM Γ)

/-- The simulation relation of the reduction. -/
def Rep1 (c : M.Cfg) (c1 : (toBool M).Cfg) : Prop :=
  c1.q = c.q ∧ c1.inHead = c.inHead ∧ c1.qry = c.qry ∧ c1.qryHead = c.qryHead ∧
  (∀ t, c1.workHead t = c.workHead (finProdFinEquiv.symm t).1) ∧
  ∀ t j, rd (c1.work t) j = encG (rd (c.work (finProdFinEquiv.symm t).1) j) (finProdFinEquiv.symm t).2

theorem rep1_init : Rep1 M M.initCfg (toBool M).initCfg := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun t j => ?_⟩
  simp [NTM.initCfg, rd, encG]

theorem rep1_step (x : List Bool) (c : M.Cfg) (c1 : (toBool M).Cfg) (h : Rep1 M c c1) :
    Rep1 M (M.stepCompute x c) ((toBool M).stepCompute x c1) := by
  obtain ⟨hq, hi, hy, hyh, hh, hw⟩ := h
  have hsym : (fun i => decG (fun k => rd (c1.work (finProdFinEquiv (i, k)))
      (c1.workHead (finProdFinEquiv (i, k))))) = fun i => rd (c.work i) (c.workHead i) := by
    funext i
    have : (fun k => rd (c1.work (finProdFinEquiv (i, k))) (c1.workHead (finProdFinEquiv (i, k)))) =
        encG (rd (c.work i) (c.workHead i)) := by
      funext k
      have e1 := hw (finProdFinEquiv (i, k)) (c.workHead i)
      have e2 := hh (finProdFinEquiv (i, k))
      simp only [Equiv.symm_apply_apply] at e1 e2
      exact (congrArg (rd (c1.work (finProdFinEquiv (i, k)))) e2).trans e1
    rw [this, decG_encG]
  rw [ntm_stepCompute_eq, ntm_stepCompute_eq]
  simp only [toBool]
  rw [hsym, hq, hi, hy, hyh]
  refine ⟨rfl, rfl, rfl, rfl, fun t => ?_, fun t j => ?_⟩
  · simp only; rw [hh]
  · simp only
    rw [rd_wr, rd_wr, hh, hw]
    split_ifs <;> rfl

theorem hp_toBool (O : StatelessOracle) (x : List Bool) (out : Bool) :
    ∀ (N : ℕ) (c : M.Cfg) (c1 : (toBool M).Cfg), Rep1 M c c1 →
      (toBool M).haltProb O x out N c1 = M.haltProb O x out N c := by
  intro N
  induction N with
  | zero =>
    intro c c1 h
    simp only [NTM.haltProb]
    rw [show (toBool M).kind c1.q = M.kind c.q from by rw [← h.1]; rfl]
  | succ N ih =>
    intro c c1 h
    simp only [NTM.haltProb]
    rw [show (toBool M).kind c1.q = M.kind c.q from by rw [← h.1]; rfl]
    obtain ⟨hq, hi, hy, hyh, hh, hw⟩ := h
    cases M.kind c.q
    · exact ih _ _ (rep1_step M x c c1 ⟨hq, hi, hy, hyh, hh, hw⟩)
    · rw [ih { c with q := M.onFlip c.q false } { c1 with q := (toBool M).onFlip c1.q false }
          ⟨by simp only [toBool]; rw [hq], hi, hy, hyh, hh, hw⟩,
        ih { c with q := M.onFlip c.q true } { c1 with q := (toBool M).onFlip c1.q true }
          ⟨by simp only [toBool]; rw [hq], hi, hy, hyh, hh, hw⟩]
    · rw [ih { c with q := M.onAnswer c.q true } { c1 with q := (toBool M).onAnswer c1.q true }
          ⟨by simp only [toBool]; rw [hq], hi, hy, hyh, hh, hw⟩,
        ih { c with q := M.onAnswer c.q false } { c1 with q := (toBool M).onAnswer c1.q false }
          ⟨by simp only [toBool]; rw [hq], hi, hy, hyh, hh, hw⟩, hy]
    · rfl
    · rfl

theorem hw_toBool (x : List Bool) :
    ∀ (N : ℕ) (c : M.Cfg) (c1 : (toBool M).Cfg), Rep1 M c c1 →
      ((toBool M).haltsWithin x N c1 ↔ M.haltsWithin x N c) := by
  intro N
  induction N with
  | zero =>
    intro c c1 h
    simp only [NTM.haltsWithin]
    rw [show (toBool M).kind c1.q = M.kind c.q from by rw [← h.1]; rfl]
  | succ N ih =>
    intro c c1 h
    simp only [NTM.haltsWithin]
    rw [show (toBool M).kind c1.q = M.kind c.q from by rw [← h.1]; rfl]
    obtain ⟨hq, hi, hy, hyh, hh, hw⟩ := h
    cases M.kind c.q
    · exact ih _ _ (rep1_step M x c c1 ⟨hq, hi, hy, hyh, hh, hw⟩)
    · exact forall_congr' fun b => ih { c with q := M.onFlip c.q b }
        { c1 with q := (toBool M).onFlip c1.q b } ⟨by simp only [toBool]; rw [hq], hi, hy, hyh, hh, hw⟩
    · exact forall_congr' fun b => ih { c with q := M.onAnswer c.q b }
        { c1 with q := (toBool M).onAnswer c1.q b } ⟨by simp only [toBool]; rw [hq], hi, hy, hyh, hh, hw⟩
    · exact Iff.rfl
    · exact Iff.rfl

theorem outProb_toBool (O : StatelessOracle) (x : List Bool) (out : Bool) :
    (toBool M).outProb O x out = M.outProb O x out := by
  unfold NTM.outProb
  congr 1
  funext N
  exact hp_toBool M O x out N _ _ (rep1_init M)

theorem haltsWithin_toBool (x : List Bool) (N : ℕ) :
    (toBool M).haltsWithin x N (toBool M).initCfg ↔ M.haltsWithin x N M.initCfg :=
  hw_toBool M x N _ _ (rep1_init M)

end BoolRed

end Machine4
