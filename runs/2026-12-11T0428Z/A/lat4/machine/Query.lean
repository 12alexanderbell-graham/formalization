import Machine4.QueryT

/-!
# Writer Q: `ztm_query` (run 2026-12-11T0428Z)

A `ZTM` `M` run with the oracle `ocomp O f` is simulated by the `ZTM` `MM Z` (built in `Machine4.QueryDef`) run
with the oracle `O`: `MM Z` keeps `M`'s query tape on a work tape, and at each query of `M` it copies the query `s`
onto stack `k₀`, runs the stack machine `T` (which computes `f`), writes `f s` from cell `0` of its real query tape,
clears the stacks and asks. All extra steps are deterministic compute steps, so (with `R` the relation at `M`'s step
boundaries):
* `haltProb M N c ≤ haltProb (MM Z) N' c'` for some `N'` (`hpA`), and `haltProb (MM Z) N c' ≤ haltProb M N c`
  (`hpB`, each step of `M` costs at least one step of `MM Z`); both are monotone and bounded by `1`, so the
  `outProb` agree;
* a query costs at most `Dm m = (18 + (4P+3)a) (m+1)^(d+1)` steps when `M`'s query tape has length and head
  `≤ m`, and after `n` steps of `M` they are `≤ n`; hence the time bound `b (N+1)^(d+2)`.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

namespace QY

variable {Γ K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ] [DecidableEq Δ]

/-- The relation between `MM Z` and `M` at `M`'s step boundaries. -/
structure R (Z : Dat Γ K Q Δ) (c' : (MM Z).Cfg) (c : Z.M.Cfg) : Prop where
  q : c'.q = .sim c.q
  inH : c'.inHead = c.inHead
  qh : c'.qryHead = 0
  wk : ∀ i z, decM (c'.work (ι Z (.inl i)) z) = c.work i z
  emu : EmuR (c'.work (ι Z (.inr none))) c.qry c.qryHead none
  stk : ∀ k z, decS (c'.work (ι Z (.inr (some k))) z) = none

variable {Z : Dat Γ K Q Δ} (x : List Bool)

theorem hv (q : Z.M.Q) (out : Bool) : haltVal (kd Z (.sim q)) out = haltVal (Z.M.kind q) out := by
  simp only [kd]; cases Z.M.kind q <;> rfl

theorem kd_sim_c {q : Z.M.Q} (hk : Z.M.kind q = .compute) : kd Z (.sim q) = .compute := by simp only [kd, hk]
theorem kd_sim_f {q : Z.M.Q} (hk : Z.M.kind q = .flip) : kd Z (.sim q) = .flip := by simp only [kd, hk]
theorem kd_sim_a {q : Z.M.Q} (hk : Z.M.kind q = .accept) : kd Z (.sim q) = .accept := by simp only [kd, hk]
theorem kd_sim_r {q : Z.M.Q} (hk : Z.M.kind q = .reject) : kd Z (.sim q) = .reject := by simp only [kd, hk]

theorem R.flip {c' : (MM Z).Cfg} {c : Z.M.Cfg} (hR : R Z c' c) (b : Bool) :
    R Z { c' with q := (MM Z).onFlip c'.q b } { c with q := Z.M.onFlip c.q b } :=
  ⟨by show onF Z c'.q b = _; rw [hR.q]; rfl, hR.inH, hR.qh, hR.wk, hR.emu, hR.stk⟩

theorem sg_apply (m : Move) (h : ℕ) : ((m.apply h : ℕ) : ℤ) = h + sg m (decide (h = 0)) := by
  cases m <;> by_cases hh : h = 0 <;> simp [Move.apply, sg, hh] <;> omega

theorem init_step : ∃ c₀, Steps (MM Z) x 1 (MM Z).initCfg c₀ ∧ R Z c₀ Z.M.initCfg := by
  have hD : Dc Z x (MM Z).initCfg = (.sim Z.M.start, .stay, one (fun j => (MM Z).initCfg.work (ι Z j) 0)
      (.inr none) (encE (none, true, false), 0), readT (MM Z).initCfg.qry (MM Z).initCfg.qryHead, .stay) := rfl
  obtain ⟨c₀, hs, h1, h2, h3, h4, h5⟩ := stp_one x rfl hD
  refine ⟨c₀, hs, ⟨h1, h2.inH, h3.1, fun i z => by rw [h2.wk]; rfl, ?_, fun k z => by rw [h5 _ (by simp)]; rfl⟩⟩
  intro p
  rw [h4, mvT_zero]
  split_ifs with h0
  · have : p = 0 := by simp [ZTM.initCfg] at h0; omega
    subst this; rfl
  · have : p ≠ 0 := by intro hp; apply h0; subst hp; simp [ZTM.initCfg]
    show decE none = _
    simp [this, readT_nil, ZTM.initCfg]

theorem msim {c' : (MM Z).Cfg} {c : Z.M.Cfg} (hR : R Z c' c) (hk : Z.M.kind c.q = .compute) :
    ∃ c'', Steps (MM Z) x 1 c' c'' ∧ R Z c'' (Z.M.stepCompute x c) := by
  have hr1 : (fun i => decM (c'.work (ι Z (.inl i)) 0)) = fun i => c.work i 0 := funext fun i => hR.wk i 0
  have he0 := hR.emu.at0
  have hD : Dc Z x c' = (.sim (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).1,
      (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.1,
      wSim Z (fun j => c'.work (ι Z j) 0)
        (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)) (decide (c.qryHead = 0)),
      readT c'.qry c'.qryHead, .stay) := by
    unfold Dc; rw [hR.q, hR.inH]; simp only [dl, hk, hr1, he0]
  have hM : Z.M.stepCompute x c =
      ⟨(Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).1,
        (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.1.apply c.inHead,
        fun i z => Function.update (c.work i) 0
          ((Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.2.1 i).1
          (z + ((Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.2.1 i).2),
        writeT c.qry c.qryHead (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.2.2.1,
        (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.2.2.2.apply c.qryHead⟩ :=
    rfl
  rw [hM]
  generalize Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) = o at hD
  obtain ⟨c'', hs, h1, h2, h3, h4, h5⟩ := stp (by rw [hR.q]; exact kd_sim_c hk) hD
  refine ⟨c'', hs, ⟨h1, by rw [h2, hR.inH], by rw [h5, hR.qh]; rfl, fun i z => ?_, ?_, fun k z => ?_⟩⟩
  · rw [h3]
    show decM (mvT _ (encM (o.2.2.1 i).1, (o.2.2.1 i).2) z) = _
    rw [mvT_pair]
    show _ = Function.update (c.work i) 0 (o.2.2.1 i).1 (z + (o.2.2.1 i).2)
    rw [Function.update_apply]
    split_ifs
    · simp
    · exact hR.wk i _
  · rw [h3]
    show EmuR (mvT _ (encE (o.2.2.2.1, decide (c.qryHead = 0), false), sg o.2.2.2.2 (decide (c.qryHead = 0)))) _ _ _
    refine hR.emu.write (sg_apply _ _) ?_ (fun p hp => by rw [readT_writeT, if_neg hp]) (fun p _ => Iff.rfl)
    rw [readT_writeT, if_pos rfl]; simp
  · rw [h3]
    show decS (mvT _ (c'.work (ι Z (.inr (some k))) 0, 0) z) = none
    rw [mvT_nop]; exact hR.stk k z

theorem tc_congr {t t' : List Sym} (h : ∀ p, readT t' p = readT t p) : tapeContent t' = tapeContent t := by
  obtain ⟨h1, h2, _⟩ := tc_spec t
  exact tapeContent_eq _ _ (fun i hi => by rw [h]; exact h1 i hi) (by rw [h]; exact h2)

/-- The cost of one query. -/
def Dm (Z : Dat Γ K Q Δ) (a d m : ℕ) : ℕ := (18 + (4 * PP Z.T + 3) * a) * (m + 1) ^ (d + 1)

theorem Dm_mono (Z : Dat Γ K Q Δ) (a d : ℕ) {m m' : ℕ} (h : m ≤ m') : Dm Z a d m ≤ Dm Z a d m' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem macro_bound {m h s fs t j6 j9 P a d : ℕ} (hh : h ≤ m) (hs : s ≤ m) (ht : t ≤ a * (s + 1) ^ d)
    (hfs : fs ≤ s + P * t) (h6 : j6 ≤ t * (P + 3)) (h9 : j9 ≤ s + P * t + 1) :
    1 + (h + 1) + (s + 1) + (s + 1) + (h + 1) + j6 + (2 * fs + 4) + 1 + j9 ≤
      (18 + (4 * P + 3) * a) * (m + 1) ^ (d + 1) := by
  have hX : (s + 1) ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hX1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have ht' : t ≤ a * (m + 1) ^ d := ht.trans (Nat.mul_le_mul_left a hX)
  have hpow : (m + 1) ^ (d + 1) = (m + 1) * (m + 1) ^ d := by rw [pow_succ, mul_comm]
  rw [hpow]
  generalize (m + 1) ^ d = X at *
  have e1 : (4 * P + 3) * t ≤ (4 * P + 3) * (a * X) := Nat.mul_le_mul_left _ ht'
  have e3 : (4 * P + 3) * (a * X) ≤ (4 * P + 3) * ((m + 1) * (a * X)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have e4 : 18 * (m + 1) ≤ 18 * ((m + 1) * X) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hX1)
  have k1 : t * (P + 3) + 3 * (P * t) = (4 * P + 3) * t := by ring
  have k2 : (18 + (4 * P + 3) * a) * ((m + 1) * X) = 18 * ((m + 1) * X) + (4 * P + 3) * ((m + 1) * (a * X)) := by
    ring
  rw [k2]
  omega

/-! ## A query of `M` -/

section Macro

variable {f : List Bool → List Bool} {a d : ℕ} (hT : Z.T.Computes Z.q₀ Z.emb Z.k₀ Z.k₁ f a d)
  (hemb : Function.Injective Z.emb)
include hT hemb

theorem qmacro {c' : (MM Z).Cfg} {c : Z.M.Cfg} (hR : R Z c' c) (hk : Z.M.kind c.q = .query) (m : ℕ)
    (hm1 : c.qry.length ≤ m) (hm2 : c.qryHead ≤ m) :
    ∃ j c'', j ≤ Dm Z a d m ∧ Steps (MM Z) x j c' c'' ∧ c''.q = .ask c.q ∧
      tapeContent c''.qry = f (tapeContent c.qry) ∧
      ∀ b, R Z { c'' with q := .sim (Z.M.onAnswer c.q b) } { c with q := Z.M.onAnswer c.q b } := by
  obtain ⟨hs1, hs2, hs3⟩ := tc_spec c.qry
  -- mark, go left, go right
  obtain ⟨c1, s1, q1, f1, r1, k1, e1⟩ := ph_mark x hR.q hk hR.emu
  obtain ⟨c2, s2, q2, f2, r2, k2, e2⟩ := ph_goL x c.qryHead c1 q1 e1
  obtain ⟨c3, s3, q3, f3, r3, k3, e3⟩ := ph_goR x (tapeContent c.qry)
    (fun i hi => by rw [hs1 i hi]; simp) hs2 (tapeContent c.qry).length 0 c2 (by omega) q2 e2
  -- copy, return
  have hst3 : ∀ k, StkR (c3.work (ι Z (.inr (some k)))) [] 0 := fun k => by
    rw [k3, k2, k1, StkR_nil]; exact hR.stk k
  obtain ⟨c4, s4, q4, f4, r4, e4, k4⟩ := ph_cp0 x (tapeContent c.qry) hs1 c3 q3 e3 hst3
  obtain ⟨c5, s5, q5, f5, r5, k5, e5⟩ := ph_ret x c.qryHead c.qryHead 0 c4 (by omega) q4 e4
  -- run `T`
  obtain ⟨t, ht, S, hrun, hSk⟩ := hT (tapeContent c.qry)
  obtain ⟨j6, hj6, c6, s6, ⟨q6, hS6⟩, f6, r6, e6, hl6⟩ := ph_trun x t _ S c5 (tapeContent c.qry).length hrun
    ⟨q5, fun k => by rw [k5]; exact k4 k⟩ (fun k => by
      simp only [stks]; by_cases hk : k = Z.k₀
      · subst hk; simp
      · simp [Function.update_of_ne hk])
  -- write the answer
  have hS6' : StkR (c6.work (ι Z (.inr (some Z.k₁)))) ((f (tapeContent c.qry)).map Z.emb) 0 := by
    rw [← hSk]; exact hS6 _
  obtain ⟨c7, s7, q7, f7, e7, o7, k7, hh7, tc7⟩ := ph_write x (f (tapeContent c.qry)) hemb c6 q6 hS6'
    (by rw [r6.1, r5.1, r4.1, r3.1, r2.1, r1.1, hR.qh])
  -- clear
  have hS7 : ∀ k, StkR (c7.work (ι Z (.inr (some k)))) (S k) 0 := fun k => by
    by_cases hk : k = Z.k₁
    · subst hk; rw [hSk]; exact k7
    · rw [o7 k hk]; exact hS6 k
  obtain ⟨c8, s8, q8, f8, r8, e8, hS8⟩ := ph_clr0 x S c7 q7 hS7
  obtain ⟨j9, hj9, c9, s9, q9, f9, r9, e9, hz9⟩ :=
    ph_clr x ((tapeContent c.qry).length + PP Z.T * t) S c8 (fun k => hl6 k) q8 hS8
  have hfs : (f (tapeContent c.qry)).length ≤ (tapeContent c.qry).length + PP Z.T * t := by
    have := hl6 Z.k₁; rw [hSk, List.length_map] at this; exact this
  refine ⟨_, c9, ?_, ((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9),
    q9, ?_, fun b => ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact macro_bound hm2 (hs3.trans hm1) ht hfs hj6 hj9
  · rw [tc_congr r9.2, tc_congr r8.2, tc7]
  · show c9.inHead = c.inHead
    rw [f9.inH, f8.inH, f7.inH, f6.inH, f5.inH, f4.inH, f3.inH, f2.inH, f1.inH, hR.inH]
  · show c9.qryHead = 0
    rw [r9.1, r8.1, hh7]
  · intro i z
    show decM (c9.work _ z) = _
    rw [f9.wk, f8.wk, f7.wk, f6.wk, f5.wk, f4.wk, f3.wk, f2.wk, f1.wk]; exact hR.wk i z
  · show EmuR (c9.work _) c.qry c.qryHead none
    rw [e9, e8, e7, e6]; exact e5
  · exact hz9

end Macro

/-! ## The probabilities -/

section Probs

variable {f : List Bool → List Bool} {a d : ℕ} (hT : Z.T.Computes Z.q₀ Z.emb Z.k₀ Z.k₁ f a d)
  (hemb : Function.Injective Z.emb) (O : StatelessOracle) (out : Bool)
include hT hemb

theorem hpA : ∀ (N : ℕ) (c : Z.M.Cfg) (c' : (MM Z).Cfg), R Z c' c →
    ∃ N', Z.M.haltProb (ocomp O f) x out N c ≤ (MM Z).haltProb O x out N' c' := by
  intro N
  induction N with
  | zero =>
    intro c c' hR
    refine ⟨0, le_of_eq ?_⟩
    rw [hp_zero, hp_zero]; show _ = haltVal (kd Z c'.q) out; rw [hR.q, hv]
  | succ N ih =>
    intro c c' hR
    rcases hk : Z.M.kind c.q with _ | _ | _ | _ | _
    · obtain ⟨c'', hs, hR'⟩ := msim x hR hk
      obtain ⟨N1, h1⟩ := ih _ _ hR'
      refine ⟨N1 + 1, ?_⟩
      rw [hp_comp _ _ _ _ hk, Steps.hp O out hs]; exact h1
    · have hk' : (MM Z).kind c'.q = .flip := by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_f hk
      obtain ⟨N1, h1⟩ := ih _ _ (hR.flip false)
      obtain ⟨N2, h2⟩ := ih _ _ (hR.flip true)
      refine ⟨max N1 N2 + 1, ?_⟩
      rw [hp_flip _ _ _ _ hk, hp_flip _ _ _ _ hk']
      have := hp_mono' (MM Z) O x out (le_max_left N1 N2) { c' with q := (MM Z).onFlip c'.q false }
      have := hp_mono' (MM Z) O x out (le_max_right N1 N2) { c' with q := (MM Z).onFlip c'.q true }
      linarith
    · obtain ⟨j, c'', -, hs, hq'', htc, hR'⟩ := qmacro x hT hemb hR hk (c.qry.length + c.qryHead) (by omega) (by omega)
      obtain ⟨N1, h1⟩ := ih _ _ (hR' false)
      obtain ⟨N2, h2⟩ := ih _ _ (hR' true)
      refine ⟨max N1 N2 + 1 + j, ?_⟩
      have hk' : (MM Z).kind c''.q = .query := by rw [hq'']; rfl
      rw [hp_query _ _ _ _ hk, Steps.hp O out hs, hp_query _ _ _ _ hk', htc]
      have e : ∀ b, ({ c'' with q := (MM Z).onAnswer c''.q b } : (MM Z).Cfg) =
          { c'' with q := .sim (Z.M.onAnswer c.q b) } := fun b => by rw [hq'']; rfl
      rw [e, e]
      have m1 := hp_mono' (MM Z) O x out (le_max_left N1 N2) { c'' with q := .sim (Z.M.onAnswer c.q false) }
      have m2 := hp_mono' (MM Z) O x out (le_max_right N1 N2) { c'' with q := .sim (Z.M.onAnswer c.q true) }
      have p0 := O.prob_nonneg (f (tapeContent c.qry))
      have p1 := O.prob_le_one (f (tapeContent c.qry))
      show O.prob (f (tapeContent c.qry)) * _ + (1 - O.prob (f (tapeContent c.qry))) * _ ≤ _
      have := mul_le_mul_of_nonneg_left (h2.trans m2) p0
      have := mul_le_mul_of_nonneg_left (h1.trans m1) (by linarith : 0 ≤ 1 - O.prob (f (tapeContent c.qry)))
      linarith
    · refine ⟨0, le_of_eq ?_⟩
      rw [hp_acc _ _ _ _ hk, hp_zero]; show _ = haltVal (kd Z c'.q) out; rw [hR.q, hv, hk]
    · refine ⟨0, le_of_eq ?_⟩
      rw [hp_rej _ _ _ _ hk, hp_zero]; show _ = haltVal (kd Z c'.q) out; rw [hR.q, hv, hk]

theorem hpB : ∀ (N : ℕ) (c : Z.M.Cfg) (c' : (MM Z).Cfg), R Z c' c →
    (MM Z).haltProb O x out N c' ≤ Z.M.haltProb (ocomp O f) x out N c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c c' hR
    cases N with
    | zero =>
      apply le_of_eq
      rw [hp_zero, hp_zero]; show haltVal (kd Z c'.q) out = _; rw [hR.q, hv]
    | succ n =>
      rcases hk : Z.M.kind c.q with _ | _ | _ | _ | _
      · obtain ⟨c'', hs, hR'⟩ := msim x hR hk
        rw [hp_comp _ _ _ _ hk, Steps.hp O out hs]; exact ih n (by omega) _ _ hR'
      · have hk' : (MM Z).kind c'.q = .flip := by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_f hk
        rw [hp_flip _ _ _ _ hk, hp_flip _ _ _ _ hk']
        have := ih n (by omega) _ _ (hR.flip false)
        have := ih n (by omega) _ _ (hR.flip true)
        linarith
      · obtain ⟨j, c'', -, hs, hq'', htc, hR'⟩ := qmacro x hT hemb hR hk (c.qry.length + c.qryHead) (by omega) (by omega)
        refine (Steps.hp_le O out hs (n + 1)).trans ?_
        have hk' : (MM Z).kind c''.q = .query := by rw [hq'']; rfl
        rcases hm : n + 1 - j with _ | n''
        · rw [hp_zero, hk']; exact hp_nonneg _ _ _ _ _ _
        · rw [hp_query _ _ _ _ hk', htc]
          have e : ∀ b, ({ c'' with q := (MM Z).onAnswer c''.q b } : (MM Z).Cfg) =
              { c'' with q := .sim (Z.M.onAnswer c.q b) } := fun b => by rw [hq'']; rfl
          rw [e, e]
          have h1 := ih n'' (by omega) _ _ (hR' false)
          have h2 := ih n'' (by omega) _ _ (hR' true)
          have hmono := hp_mono' Z.M (ocomp O f) x out (show n'' + 1 ≤ n + 1 by omega) c
          rw [hp_query _ _ _ _ hk] at hmono
          have p0 := O.prob_nonneg (f (tapeContent c.qry))
          have p1 := O.prob_le_one (f (tapeContent c.qry))
          refine le_trans ?_ hmono
          show _ ≤ O.prob (f (tapeContent c.qry)) * _ + (1 - O.prob (f (tapeContent c.qry))) * _
          have := mul_le_mul_of_nonneg_left h2 p0
          have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - O.prob (f (tapeContent c.qry)))
          linarith
      · apply le_of_eq
        rw [hp_acc _ _ _ _ hk]
        have hk' : (MM Z).kind c'.q = .accept := by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_a hk
        rw [hp_acc _ _ _ _ hk']
      · apply le_of_eq
        rw [hp_rej _ _ _ _ hk]
        have hk' : (MM Z).kind c'.q = .reject := by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_r hk
        rw [hp_rej _ _ _ _ hk']

end Probs

/-! ## Time -/

section Time

variable {f : List Bool → List Bool} {a d : ℕ} (hT : Z.T.Computes Z.q₀ Z.emb Z.k₀ Z.k₁ f a d)
  (hemb : Function.Injective Z.emb)
include hT hemb

theorem hwC : ∀ (n : ℕ) (c : Z.M.Cfg) (c' : (MM Z).Cfg) (m : ℕ), R Z c' c → c.qry.length ≤ m →
    c.qryHead ≤ m → Z.M.haltsWithin x n c → (MM Z).haltsWithin x (n * (Dm Z a d (m + n) + 1)) c' := by
  intro n
  induction n with
  | zero =>
    intro c c' m hR _ _ h
    rw [Nat.zero_mul]
    have hk : Z.M.kind c.q = .accept ∨ Z.M.kind c.q = .reject := h
    rcases hk with hk | hk
    · exact hw_acc _ x (by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_a hk) 0
    · exact hw_rej _ x (by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_r hk) 0
  | succ n ih =>
    intro c c' m hR hm1 hm2 h
    have hE : 1 ≤ Dm Z a d (m + (n + 1)) + 1 := by omega
    have hmono : Dm Z a d (m + n) ≤ Dm Z a d (m + (n + 1)) := Dm_mono Z a d (by omega)
    have hsplit : (n + 1) * (Dm Z a d (m + (n + 1)) + 1) =
        n * (Dm Z a d (m + (n + 1)) + 1) + (Dm Z a d (m + (n + 1)) + 1) := by ring
    have hn1 : n * (Dm Z a d (m + n) + 1) ≤ n * (Dm Z a d (m + (n + 1)) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rcases hk : Z.M.kind c.q with _ | _ | _ | _ | _
    · rw [hw_comp _ x hk] at h
      obtain ⟨c'', hs, hR'⟩ := msim x hR hk
      have := ih _ _ (m + 1) hR' (by
          show (writeT c.qry c.qryHead _).length ≤ m + 1
          exact (writeT_length _ _ _).trans (max_le (by omega) (by omega)))
        (by
          show Move.apply _ c.qryHead ≤ m + 1
          cases (Z.M.delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead)).2.2.2.2 <;>
            simp [Move.apply] <;> omega) h
      rw [show m + 1 + n = m + (n + 1) by omega] at this
      exact hw_mono' _ x (Steps.hw hs _ this) (by omega)
    · rw [hw_flip _ x hk] at h
      have hk' : (MM Z).kind c'.q = .flip := by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_f hk
      have : (MM Z).haltsWithin x (n * (Dm Z a d (m + n) + 1) + 1) c' := by
        rw [hw_flip _ x hk']
        exact fun b => ih _ _ m (hR.flip b) hm1 hm2 (h b)
      exact hw_mono' _ x this (by omega)
    · rw [hw_query _ x hk] at h
      obtain ⟨j, c'', hj, hs, hq'', _, hR'⟩ := qmacro x hT hemb hR hk m hm1 hm2
      have hk' : (MM Z).kind c''.q = .query := by rw [hq'']; rfl
      have : (MM Z).haltsWithin x (n * (Dm Z a d (m + n) + 1) + 1) c'' := by
        rw [hw_query _ x hk']
        intro b
        have e : ({ c'' with q := (MM Z).onAnswer c''.q b } : (MM Z).Cfg) =
            { c'' with q := .sim (Z.M.onAnswer c.q b) } := by rw [hq'']; rfl
        rw [e]
        exact ih _ _ m (hR' b) hm1 hm2 (h b)
      have hj' : Dm Z a d m ≤ Dm Z a d (m + (n + 1)) := Dm_mono Z a d (by omega)
      exact hw_mono' _ x (Steps.hw hs _ this) (by omega)
    · exact hw_acc _ x (by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_a hk) _
    · exact hw_rej _ x (by show kd Z c'.q = _; rw [hR.q]; exact kd_sim_r hk) _

end Time

end QY

open QY in
/-- Writer Q. -/
theorem ztm_query' {Γ : Type} [Fintype Γ] (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [Fintype Δ] [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (hemb : Function.Injective emb)
    (k₀ k₁ : K) (f : List Bool → List Bool) (a d : ℕ) (hT : T.Computes q₀ emb k₀ k₁ f a d) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : ZTM Γ') (b : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb (ocomp O f) x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → M'.haltsWithin x (b * (N + 1) ^ (d + 2)) M'.initCfg := by
  let Z : Dat Γ K Q Δ := ⟨M, T, q₀, emb, k₀, k₁⟩
  refine ⟨G Γ Δ, inferInstance, MM Z, 18 + (4 * PP T + 3) * a + 2, fun x => ⟨fun O out => ?_, fun N hN => ?_⟩⟩
  · obtain ⟨c₀, hs₀, hR₀⟩ := init_step (Z := Z) x
    have bdd : ∀ (M₀ : ZTM Γ) (O₀ : StatelessOracle),
        BddAbove (Set.range fun n => M₀.haltProb O₀ x out n M₀.initCfg) :=
      fun M₀ O₀ => ⟨1, by rintro _ ⟨n, rfl⟩; exact hp_le_one M₀ O₀ x out n _⟩
    have bdd' : BddAbove (Set.range fun n => (MM Z).haltProb O x out n (MM Z).initCfg) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact hp_le_one _ O x out n _⟩
    unfold ZTM.outProb
    apply le_antisymm
    · refine ciSup_le fun N => ?_
      have h1 := hp_mono (MM Z) O x out N (MM Z).initCfg
      rw [Steps.hp O out hs₀] at h1
      have h2 := hpB (Z := Z) x hT hemb O out N M.initCfg c₀ hR₀
      exact h1.trans (h2.trans (le_ciSup (bdd M (ocomp O f)) N))
    · refine ciSup_le fun N => ?_
      obtain ⟨N', h1⟩ := hpA (Z := Z) x hT hemb O out N M.initCfg c₀ hR₀
      have h2 : (MM Z).haltProb O x out N' c₀ = (MM Z).haltProb O x out (N' + 1) (MM Z).initCfg :=
        (Steps.hp O out hs₀ N').symm
      exact h1.trans (h2 ▸ le_ciSup bdd' (N' + 1))
  · obtain ⟨c₀, hs₀, hR₀⟩ := init_step (Z := Z) x
    have h1 := hwC (Z := Z) x hT hemb N M.initCfg c₀ 0 hR₀ (by simp [ZTM.initCfg]) (by simp [ZTM.initCfg]) hN
    have h2 := Steps.hw hs₀ _ h1
    refine hw_mono' _ x h2 ?_
    rw [zero_add]
    unfold Dm
    show N * ((18 + (4 * PP T + 3) * a) * (N + 1) ^ (d + 1) + 1) + 1 ≤
      (18 + (4 * PP T + 3) * a + 2) * (N + 1) ^ (d + 2)
    generalize 18 + (4 * PP T + 3) * a = C
    have hY : 1 ≤ (N + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : (N + 1) ^ (d + 2) = (N + 1) * (N + 1) ^ (d + 1) := by rw [pow_succ, mul_comm]
    rw [hpow]
    generalize (N + 1) ^ (d + 1) = Y at *
    have k1 : N * (C * Y + 1) = C * (N * Y) + N := by ring
    have k2 : (C + 2) * ((N + 1) * Y) = C * (N * Y) + C * Y + 2 * ((N + 1) * Y) := by ring
    have k3 : N + 1 ≤ (N + 1) * Y := Nat.le_mul_of_pos_right _ hY
    rw [k1, k2]
    omega

example : type_of% @ztm_query' = type_of% @ztm_query := rfl

end Machine4

#print axioms Machine4.ztm_query'
