import Machine4.QueryPh

/-!
# Writer Q, part 3: running `T`, writing the answer, clearing the stacks (run 2026-12-11T0428Z)
-/

noncomputable section

namespace Machine4

open ReaderLat4A

namespace QY

variable {Γ K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ] [DecidableEq Δ]

/-- The `MM Z` configuration `c` runs `T` in the configuration `cT`. -/
def TR (Z : Dat Γ K Q Δ) (q : Z.M.Q) (c : (MM Z).Cfg) : Spec.Cfg K Q Δ → Prop
  | .run u S => c.q = .pop1 q u ∧ ∀ k, StkR (c.work (ι Z (.inr (some k)))) (S k) 0
  | .done S => c.q = .wA q ∧ ∀ k, StkR (c.work (ι Z (.inr (some k)))) (S k) 0

def stks : Spec.Cfg K Q Δ → K → List Δ
  | .run _ S => S
  | .done S => S

/-- The state after a pop. -/
def nxt (Z : Dat Γ K Q Δ) (q : Z.M.Q) (u : Q) (o : Option Δ) : SQ Z :=
  match Z.T.δ u o with
  | none => .wA q
  | some _ => .push q u o 0

variable {Z : Dat Γ K Q Δ} (x : List Bool) {q : Z.M.Q}

theorem dl_pop2 (u : Q) (a : Sym) (r : Idx Z → Option (G Γ Δ)) (y : Sym) :
    dl Z (.pop2 q u) a r y = (nxt Z q u (popO Z u r), .stay, popW2 Z u r, y, .stay) := by
  simp only [dl, nxt]; cases Z.T.δ u (popO Z u r) <;> rfl

theorem popS_len (T : Spec K Q Δ) (u : Q) (S : K → List Δ) (k : K) :
    ((Spec.popS T u S).2 k).length ≤ (S k).length := by
  unfold Spec.popS
  split
  · exact le_rfl
  · rename_i k₂ _
    by_cases hk : k = k₂
    · subst hk; simp
    · simp [Function.update_of_ne hk]

/-! ## One step of `T` -/

theorem ph_pop (u : Q) (S : K → List Δ) (c : (MM Z).Cfg) (hq : c.q = .pop1 q u)
    (hS : ∀ k, StkR (c.work (ι Z (.inr (some k)))) (S k) 0) :
    ∃ c'', Steps (MM Z) x 2 c c'' ∧ c''.q = nxt Z q u (Spec.popS Z.T u S).1 ∧ Fr Z c c'' ∧ QS c c'' ∧
      ES Z c c'' ∧ ∀ k, StkR (c''.work (ι Z (.inr (some k)))) ((Spec.popS Z.T u S).2 k) 0 := by
  rcases hrd : Z.T.rd u with _ | k₂
  · have hD1 : Dc Z x c = (.pop2 q u, .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, popW1, hrd]
    obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD1
    have hD2 : Dc Z x c1 = (nxt Z q u none, .stay, nop (fun j => c1.work (ι Z j) 0),
        readT c1.qry c1.qryHead, .stay) := by
      unfold Dc; rw [h1, dl_pop2]; simp only [popO, popW2, hrd]
    obtain ⟨c2, hs2, h1', h2', h3', h4'⟩ := stp_nop x (by rw [h1]; rfl) hD2
    have hp : Spec.popS Z.T u S = (none, S) := by simp only [Spec.popS, hrd]
    refine ⟨c2, Steps.trans' hs1 hs2 rfl, by rw [h1', hp], h2.trans h2', h3.trans h3', ?_, fun k => ?_⟩
    · show c2.work _ = _; rw [h4', h4]
    · rw [hp, h4', h4]; exact hS k
  · have hD1 : Dc Z x c = (.pop2 q u, .stay, one (fun j => c.work (ι Z j) 0) (.inr (some k₂))
        (c.work (ι Z (.inr (some k₂))) 0, 1), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, popW1, hrd]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD1
    have hK1 : StkR (c1.work (ι Z (.inr (some k₂)))) (S k₂) 1 := by rw [h4]; simpa using (hS k₂).mv 1
    have ho : decS (c1.work (ι Z (.inr (some k₂))) 0) = (S k₂).head? := by rw [hK1.read, stkD_one]
    have hD2 : Dc Z x c1 = (nxt Z q u (S k₂).head?, .stay, one (fun j => c1.work (ι Z j) 0) (.inr (some k₂))
        (none, 0), readT c1.qry c1.qryHead, .stay) := by
      unfold Dc; rw [h1, dl_pop2]; simp only [popO, popW2, hrd, ho]
    obtain ⟨c2, hs2, h1', h2', h3', h4', h5'⟩ := stp_one x (by rw [h1]; rfl) hD2
    have hp : Spec.popS Z.T u S = ((S k₂).head?, Function.update S k₂ (S k₂).tail) := by
      simp only [Spec.popS, hrd]
    refine ⟨c2, Steps.trans' hs1 hs2 rfl, by rw [h1', hp], h2.trans h2', h3.trans h3', ?_, fun k => ?_⟩
    · show c2.work _ = _; rw [h5' _ (by simp), h5 _ (by simp)]
    · rw [hp]; dsimp only
      by_cases hk : k = k₂
      · subst hk; rw [Function.update_self, h4']; exact hK1.pop
      · rw [Function.update_of_ne hk, h5' _ (by simpa using hk), h5 _ (by simpa using hk)]; exact hS k

theorem ph_push {u u' : Q} {o : Option Δ} {pu : K → List Δ} (hδ : Z.T.δ u o = some (u', pu))
    (S' : K → List Δ) : ∀ (n : ℕ) (i : Fin (PP Z.T + 1)) (c : (MM Z).Cfg), i.val + n = PP Z.T →
    c.q = .push q u o i →
    (∀ k, StkR (c.work (ι Z (.inr (some k)))) ((pu k).drop ((pu k).length - i.val) ++ S' k) 0) →
    ∃ c'', Steps (MM Z) x (n + 1) c c'' ∧ c''.q = .pop1 q u' ∧ Fr Z c c'' ∧ QS c c'' ∧ ES Z c c'' ∧
      ∀ k, StkR (c''.work (ι Z (.inr (some k)))) (pu k ++ S' k) 0 := by
  intro n
  induction n with
  | zero =>
    intro i c hi hq hS
    have hD : Dc Z x c = (.pop1 q u', .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hδ]; rw [dif_neg (show ¬ (i.val < PP Z.T) by omega)]
    obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD
    refine ⟨c1, hs1, h1, h2, h3, h4 none, fun k => ?_⟩
    rw [h4]
    have : (pu k).length - i.val = 0 := by have := len_le_PP hδ k; omega
    simpa [this] using hS k
  | succ n ih =>
    intro i c hi hq hS
    have hlt : i.val < PP Z.T := by omega
    have hD : Dc Z x c = (.push q u o ⟨i.val + 1, by omega⟩, .stay, pushAll Z pu i.val (fun j => c.work (ι Z j) 0),
        readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hδ]; rw [dif_pos hlt]
    obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_gen' x (by rw [hq]; rfl) hD (fun _ => rfl)
    have hS1 : ∀ k, StkR (c1.work (ι Z (.inr (some k))))
        ((pu k).drop ((pu k).length - (i.val + 1)) ++ S' k) 0 := by
      intro k
      rw [h4]
      have hS' := hS k
      simp only [pushAll, pushW]
      split_ifs with hk
      · rw [show (pu k).length - (i.val + 1) = (pu k).length - 1 - i.val by omega,
          List.drop_eq_getElem_cons (by omega),
          show (pu k).length - 1 - i.val + 1 = (pu k).length - i.val by omega, List.cons_append]
        exact hS'.push _
      · rw [show (pu k).length - (i.val + 1) = (pu k).length - i.val by omega, mvT_nop]; exact hS'
    obtain ⟨c'', hs', h1', h2', h3', h4', h5'⟩ := ih ⟨i.val + 1, by omega⟩ c1
      (by show i.val + 1 + n = PP Z.T; omega) h1 hS1
    exact ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', h3.trans h3',
      ES.trans (show c1.work _ = _ by rw [h4]; exact mvT_nop _) h4', h5'⟩

theorem ph_tstep (u : Q) (S : K → List Δ) (c : (MM Z).Cfg) (h : TR Z q c (.run u S)) :
    ∃ j ≤ PP Z.T + 3, ∃ c'', Steps (MM Z) x j c c'' ∧
      (∀ cT', Z.T.step (.run u S) = some cT' →
        TR Z q c'' cT' ∧ ∀ k, (stks cT' k).length ≤ (S k).length + PP Z.T) ∧
      Fr Z c c'' ∧ QS c c'' ∧ ES Z c c'' := by
  obtain ⟨hq, hS⟩ := h
  obtain ⟨c2, hs2, hq2, f2, q2, e2, hS2⟩ := ph_pop x u S c hq hS
  have hstep : Z.T.step (.run u S) = some (match Z.T.δ u (Spec.popS Z.T u S).1 with
      | none => .done (Spec.popS Z.T u S).2
      | some (u', pu) => .run u' (fun k => pu k ++ (Spec.popS Z.T u S).2 k)) := rfl
  rcases hδ : Z.T.δ u (Spec.popS Z.T u S).1 with _ | ⟨u', pu⟩
  · refine ⟨2, by omega, c2, hs2, fun cT' hT' => ?_, f2, q2, e2⟩
    obtain rfl : cT' = .done (Spec.popS Z.T u S).2 := by
      rw [hstep, hδ] at hT'; exact (Option.some.inj hT').symm
    refine ⟨⟨by rw [hq2]; simp only [nxt, hδ], hS2⟩, fun k => ?_⟩
    have := popS_len Z.T u S k
    simp only [stks]; omega
  · obtain ⟨c3, hs3, hq3, f3, q3, e3, hS3⟩ := ph_push x (q := q) hδ (Spec.popS Z.T u S).2 (PP Z.T) 0 c2 (by simp)
      (by rw [hq2]; simp only [nxt, hδ]) (fun k => by simpa using hS2 k)
    refine ⟨2 + (PP Z.T + 1), by omega, c3, Steps.trans' hs2 hs3 rfl, fun cT' hT' => ?_,
      f2.trans f3, q2.trans q3, ES.trans e2 e3⟩
    obtain rfl : cT' = .run u' (fun k => pu k ++ (Spec.popS Z.T u S).2 k) := by
      rw [hstep, hδ] at hT'; exact (Option.some.inj hT').symm
    refine ⟨⟨hq3, hS3⟩, fun k => ?_⟩
    have := popS_len Z.T u S k
    have := len_le_PP hδ k
    simp only [stks, List.length_append]; omega

theorem iter_none (T : Spec K Q Δ) : ∀ t : ℕ,
    (flip bind (Spec.step T))^[t] (none : Option (Spec.Cfg K Q Δ)) = none
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; exact iter_none T t

theorem ph_trun : ∀ (t : ℕ) (cT : Spec.Cfg K Q Δ) (S : K → List Δ) (c : (MM Z).Cfg) (ℓ : ℕ),
    Z.T.Runs cT (.done S) t → TR Z q c cT → (∀ k, (stks cT k).length ≤ ℓ) →
    ∃ j ≤ t * (PP Z.T + 3), ∃ c'', Steps (MM Z) x j c c'' ∧ TR Z q c'' (.done S) ∧ Fr Z c c'' ∧ QS c c'' ∧
      ES Z c c'' ∧ ∀ k, (S k).length ≤ ℓ + PP Z.T * t
  | 0, cT, S, c, ℓ, hr, hTR, hl => by
    have hr' : some cT = some (.done S) := hr
    obtain rfl := Option.some.inj hr'
    exact ⟨0, by simp, c, Steps.zero, hTR, Fr.refl c, QS.refl c, rfl, fun k => by simpa [stks] using hl k⟩
  | t + 1, cT, S, c, ℓ, hr, hTR, hl => by
    unfold Spec.Runs at hr
    rw [Function.iterate_succ_apply] at hr
    cases cT with
    | done S0 =>
      rw [show flip bind (Spec.step Z.T) (some (Spec.Cfg.done S0)) = none from rfl, iter_none] at hr
      exact absurd hr (by simp)
    | run u S0 =>
      obtain ⟨cT', hcT'⟩ : ∃ cT', Z.T.step (.run u S0) = some cT' := ⟨_, rfl⟩
      rw [show flip bind (Spec.step Z.T) (some (Spec.Cfg.run u S0)) = some cT' from hcT'] at hr
      obtain ⟨j₁, hj₁, c1, hs1, hT1, f1, q1, e1⟩ := ph_tstep x u S0 c hTR
      obtain ⟨hTR1, hl1⟩ := hT1 cT' hcT'
      obtain ⟨j₂, hj₂, c'', hs2, hTR2, f2, q2, e2, hl2⟩ :=
        ph_trun t cT' S c1 (ℓ + PP Z.T) hr hTR1 (fun k => by have := hl k; have := hl1 k; simp only [stks] at *; omega)
      refine ⟨j₁ + j₂, ?_, c'', Steps.trans' hs1 hs2 rfl, hTR2, f1.trans f2, q1.trans q2, ES.trans e1 e2,
        fun k => ?_⟩
      · have : (t + 1) * (PP Z.T + 3) = t * (PP Z.T + 3) + (PP Z.T + 3) := by ring
        omega
      · have := hl2 k
        have : PP Z.T * (t + 1) = PP Z.T * t + PP Z.T := by ring
        omega

/-! ## Writing the answer on the real query tape -/

theorem decB {emb : Bool → Δ} (hemb : Function.Injective emb) (b : Bool) : decide (emb b = emb true) = b := by
  cases b <;> simp [hemb.eq_iff]

theorem ph_wA (L : List Δ) (c : (MM Z).Cfg) (hq : c.q = .wA q)
    (hL : StkR (c.work (ι Z (.inr (some Z.k₁)))) L 0) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = .wB q ∧ Fr Z c c'' ∧ QS c c'' ∧ ES Z c c'' ∧
      (∀ k, k ≠ Z.k₁ → c''.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))) ∧
      StkR (c''.work (ι Z (.inr (some Z.k₁)))) L 1 := by
  have hD : Dc Z x c = (.wB q, .stay, one (fun j => c.work (ι Z j) 0) (.inr (some Z.k₁))
      (c.work (ι Z (.inr (some Z.k₁))) 0, 1), readT c.qry c.qryHead, .stay) := by
    unfold Dc; rw [hq]; simp only [dl]
  obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_one x (by rw [hq]; rfl) hD
  exact ⟨c1, hs1, h1, h2, h3, h5 _ (by simp), fun k hk => h5 _ (by simpa using hk),
    by rw [h4]; simpa using hL.mv 1⟩

theorem ph_wB (l : List Bool) (hemb : Function.Injective Z.emb) : ∀ (n j : ℕ) (c : (MM Z).Cfg),
    j + n = l.length → c.q = .wB q →
    StkR (c.work (ι Z (.inr (some Z.k₁)))) (l.map Z.emb) ((j : ℤ) + 1) → c.qryHead = j →
    (∀ i (hi : i < l.length), i < j → readT c.qry i = some l[i]) →
    ∃ c'', Steps (MM Z) x (n + 1) c c'' ∧ c''.q = .bk1 q ∧ Fr Z c c'' ∧ ES Z c c'' ∧
      (∀ k, k ≠ Z.k₁ → c''.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))) ∧
      StkR (c''.work (ι Z (.inr (some Z.k₁)))) (l.map Z.emb) ((l.length : ℤ) + 1) ∧
      c''.qryHead = l.length ∧ (∀ i (hi : i < l.length), readT c''.qry i = some l[i]) ∧
      readT c''.qry l.length = none
  | 0, j, c, hj, hq, hL, hh, hr => by
    have hj' : j = l.length := by omega
    subst hj'
    have hread : decS (c.work (ι Z (.inr (some Z.k₁))) 0) = none := by
      rw [hL.read, stkD_succ]; simp
    have hD : Dc Z x c = (.bk1 q, .stay, nop (fun j => c.work (ι Z j) 0), none, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hread]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_gen x (by rw [hq]; rfl) hD (fun _ => rfl)
    refine ⟨c1, hs1, h1, h2, by show c1.work _ = _; rw [h3]; exact mvT_nop _,
      fun k _ => by rw [h3]; exact mvT_nop _, by rw [h3]; exact (mvT_nop _).symm ▸ hL,
      by rw [h5, hh]; rfl, fun i hi => ?_, ?_⟩
    · rw [h4, readT_writeT, if_neg (by omega)]; exact hr i hi hi
    · rw [h4, readT_writeT, if_pos hh.symm]
  | n + 1, j, c, hj, hq, hL, hh, hr => by
    have hjl : j < l.length := by omega
    have hread : decS (c.work (ι Z (.inr (some Z.k₁))) 0) = some (Z.emb l[j]) := by
      rw [hL.read, stkD_succ]; simp [hjl]
    have hD : Dc Z x c = (.wB q, .stay, one (fun j => c.work (ι Z j) 0) (.inr (some Z.k₁))
        (c.work (ι Z (.inr (some Z.k₁))) 0, 1), some l[j], .right) := by
      unfold Dc; rw [hq]; simp only [dl, hread, decB hemb]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_gen x (by rw [hq]; rfl) hD (fun _ => by simp [one, nop])
    have hK : c1.work (ι Z (.inr (some Z.k₁))) = mvT (c.work (ι Z (.inr (some Z.k₁))))
        (c.work (ι Z (.inr (some Z.k₁))) 0, 1) := by rw [h3]; simp [one]
    have hO : ∀ o : Option K, o ≠ some Z.k₁ → c1.work (ι Z (.inr o)) = c.work (ι Z (.inr o)) := by
      intro o ho; rw [h3]
      have : one (fun j => c.work (ι Z j) 0) (.inr (some Z.k₁)) (c.work (ι Z (.inr (some Z.k₁))) 0, 1) (.inr o) =
          (c.work (ι Z (.inr o)) 0, 0) := by simp [one, nop, ho]
      rw [this, mvT_nop]
    obtain ⟨c'', hs', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := ph_wB l hemb n (j + 1) c1 (by omega) h1
      (by rw [hK]; have := hL.mv 1; push_cast at this ⊢; simpa [add_assoc] using this)
      (by rw [h5, hh]; rfl)
      (fun i hi hij' => by
        rw [h4, readT_writeT]
        split_ifs with hij
        · subst hij; simp [hh]
        · exact hr i hi (by omega))
    exact ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', ES.trans (hO none (by simp)) h3',
      fun k hk => (h4' k hk).trans (hO _ (by simpa using hk)), h5', h6', h7', h8'⟩

theorem ph_bk2 (L : List Δ) : ∀ (j : ℕ) (c : (MM Z).Cfg), j ≤ L.length → c.q = .bk2 q →
    StkR (c.work (ι Z (.inr (some Z.k₁)))) L (j : ℤ) → c.qryHead = j - 1 →
    ∃ c'', Steps (MM Z) x (j + 1) c c'' ∧ c''.q = .clr0 q ∧ Fr Z c c'' ∧ ES Z c c'' ∧
      (∀ k, k ≠ Z.k₁ → c''.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))) ∧
      StkR (c''.work (ι Z (.inr (some Z.k₁)))) L 0 ∧ c''.qryHead = 0 ∧
      ∀ p, readT c''.qry p = readT c.qry p
  | 0, c, _, hq, hL, hh => by
    have hread : decS (c.work (ι Z (.inr (some Z.k₁))) 0) = none := by
      rw [hL.read, stkD_nonpos _ (by simp)]
    have hD : Dc Z x c = (.clr0 q, .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl, hread]
    obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD
    exact ⟨c1, hs1, h1, h2, h4 none, fun k _ => h4 _, by rw [h4]; simpa using hL, by rw [h3.1, hh],
      h3.2⟩
  | j + 1, c, hj, hq, hL, hh => by
    have hread : decS (c.work (ι Z (.inr (some Z.k₁))) 0) = some L[j] := by
      rw [hL.read]; push_cast; rw [stkD_succ]; simp [show j < L.length by omega]
    have hD : Dc Z x c = (.bk2 q, .stay, one (fun j => c.work (ι Z j) 0) (.inr (some Z.k₁))
        (c.work (ι Z (.inr (some Z.k₁))) 0, -1), readT c.qry c.qryHead, .left) := by
      unfold Dc; rw [hq]; simp only [dl, hread]
    obtain ⟨c1, hs1, h1, h2, h3, h4, h5⟩ := stp_gen x (by rw [hq]; rfl) hD (fun _ => by simp [one, nop])
    have hO : ∀ o : Option K, o ≠ some Z.k₁ → c1.work (ι Z (.inr o)) = c.work (ι Z (.inr o)) := by
      intro o ho; rw [h3]
      have : one (fun j => c.work (ι Z j) 0) (.inr (some Z.k₁)) (c.work (ι Z (.inr (some Z.k₁))) 0, -1) (.inr o) =
          (c.work (ι Z (.inr o)) 0, 0) := by simp [one, nop, ho]
      rw [this, mvT_nop]
    obtain ⟨c'', hs', h1', h2', h3', h4', h5', h6', h7'⟩ := ph_bk2 L j c1 (by omega) h1
      (by rw [h3]; simp only [one, Function.update_self]; have := hL.mv (-1); push_cast at this ⊢
          simpa using this)
      (by rw [h5, hh]; simp [Move.apply])
    exact ⟨c'', Steps.trans' hs1 hs' (by omega), h1', h2.trans h2', ES.trans (hO none (by simp)) h3',
      fun k hk => (h4' k hk).trans (hO _ (by simpa using hk)), h5', h6',
      fun p => by rw [h7', h4, readT_writeT_self]⟩

theorem ph_write (l : List Bool) (hemb : Function.Injective Z.emb) (c : (MM Z).Cfg) (hq : c.q = .wA q)
    (hL : StkR (c.work (ι Z (.inr (some Z.k₁)))) (l.map Z.emb) 0) (hh : c.qryHead = 0) :
    ∃ c'', Steps (MM Z) x (2 * l.length + 4) c c'' ∧ c''.q = .clr0 q ∧ Fr Z c c'' ∧ ES Z c c'' ∧
      (∀ k, k ≠ Z.k₁ → c''.work (ι Z (.inr (some k))) = c.work (ι Z (.inr (some k)))) ∧
      StkR (c''.work (ι Z (.inr (some Z.k₁)))) (l.map Z.emb) 0 ∧ c''.qryHead = 0 ∧
      tapeContent c''.qry = l := by
  obtain ⟨c1, hs1, h1, f1, q1, e1, o1, k1⟩ := ph_wA x _ c hq hL
  obtain ⟨c2, hs2, h2, f2, e2, o2, k2, hh2, r2, n2⟩ := ph_wB x l hemb l.length 0 c1 (by omega) h1
    (by simpa using k1) (by rw [q1.1, hh]) (fun i _ hi => by omega)
  -- bk1
  have hD : Dc Z x c2 = (.bk2 q, .stay, one (fun j => c2.work (ι Z j) 0) (.inr (some Z.k₁))
      (c2.work (ι Z (.inr (some Z.k₁))) 0, -1), readT c2.qry c2.qryHead, .left) := by
    unfold Dc; rw [h2]; simp only [dl]
  obtain ⟨c3, hs3, h3, f3, w3, qr3, qh3⟩ := stp_gen x (by rw [h2]; rfl) hD (fun _ => by simp [one, nop])
  have hO : ∀ o : Option K, o ≠ some Z.k₁ → c3.work (ι Z (.inr o)) = c2.work (ι Z (.inr o)) := by
    intro o ho; rw [w3]
    have : one (fun j => c2.work (ι Z j) 0) (.inr (some Z.k₁)) (c2.work (ι Z (.inr (some Z.k₁))) 0, -1) (.inr o) =
        (c2.work (ι Z (.inr o)) 0, 0) := by simp [one, nop, ho]
    rw [this, mvT_nop]
  obtain ⟨c4, hs4, h4, f4, e4, o4, k4, hh4, r4⟩ := ph_bk2 x (l.map Z.emb) l.length c3 (by simp) h3
    (by rw [w3]; simp only [one, Function.update_self]; have := k2.mv (-1); push_cast at this ⊢
        simpa using this)
    (by rw [qh3, hh2]; simp [Move.apply])
  refine ⟨c4, Steps.trans' (Steps.trans' (Steps.trans' hs1 hs2 rfl) hs3 rfl) hs4 (by ring), h4,
    ((f1.trans f2).trans f3).trans f4,
    ES.trans (ES.trans (ES.trans e1 e2) (hO none (by simp))) e4,
    fun k hk => by rw [o4 k hk, hO _ (by simpa using hk), o2 k hk, o1 k hk], k4, hh4, ?_⟩
  apply tapeContent_eq
  · intro i hi; rw [r4, qr3, readT_writeT_self]; exact r2 i hi
  · rw [r4, qr3, readT_writeT_self]; exact n2

/-! ## Clearing the stacks -/

theorem ph_clr0 (S : K → List Δ) (c : (MM Z).Cfg) (hq : c.q = .clr0 q)
    (hS : ∀ k, StkR (c.work (ι Z (.inr (some k)))) (S k) 0) :
    ∃ c'', Steps (MM Z) x 1 c c'' ∧ c''.q = .clr q ∧ Fr Z c c'' ∧ QS c c'' ∧ ES Z c c'' ∧
      ∀ k, StkR (c''.work (ι Z (.inr (some k)))) (S k) 1 := by
  have hD : Dc Z x c = (.clr q, .stay, shW Z (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
    unfold Dc; rw [hq]; simp only [dl]
  obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_gen' x (by rw [hq]; rfl) hD (fun _ => rfl)
  exact ⟨c1, hs1, h1, h2, h3, by show c1.work _ = _; rw [h4]; exact mvT_nop _,
    fun k => by rw [h4]; simp only [shW]; simpa using (hS k).mv 1⟩

theorem ph_clr_step (S : K → List Δ) (c : (MM Z).Cfg) (hq : c.q = .clr q)
    (hS : ∀ k, StkR (c.work (ι Z (.inr (some k)))) (S k) 1) :
    ∃ c1, Steps (MM Z) x 1 c c1 ∧ Fr Z c c1 ∧ QS c c1 ∧ ES Z c c1 ∧
      ((∀ k, S k = []) → c1.q = .ask q ∧ ∀ k z, decS (c1.work (ι Z (.inr (some k))) z) = none) ∧
      (¬ (∀ k, S k = []) → c1.q = .clr q ∧ ∀ k, StkR (c1.work (ι Z (.inr (some k)))) (S k).tail 1) := by
  have hrd : ∀ k, decS (c.work (ι Z (.inr (some k))) 0) = (S k).head? := fun k => by
    rw [(hS k).read, stkD_one]
  by_cases hall : ∀ k, S k = []
  · have hc : ∀ k, decS (c.work (ι Z (.inr (some k))) 0) = none := fun k => by rw [hrd, hall k]; rfl
    have hD : Dc Z x c = (.ask q, .stay, nop (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl]; rw [if_pos hc]
    obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_nop x (by rw [hq]; rfl) hD
    refine ⟨c1, hs1, h2, h3, h4 none, fun _ => ⟨h1, fun k z => ?_⟩, fun h => absurd hall h⟩
    rw [h4]; have := hS k; rw [hall k, StkR_nil] at this; exact this z
  · have hc : ¬ ∀ k, decS (c.work (ι Z (.inr (some k))) 0) = none := by
      intro h; apply hall; intro k; have := h k; rw [hrd] at this; cases hk : S k with
      | nil => rfl
      | cons a l => rw [hk] at this; simp at this
    have hD : Dc Z x c = (.clr q, .stay, clrW Z (fun j => c.work (ι Z j) 0), readT c.qry c.qryHead, .stay) := by
      unfold Dc; rw [hq]; simp only [dl]; rw [if_neg hc]
    obtain ⟨c1, hs1, h1, h2, h3, h4⟩ := stp_gen' x (by rw [hq]; rfl) hD (fun _ => rfl)
    refine ⟨c1, hs1, h2, h3, by show c1.work _ = _; rw [h4]; exact mvT_nop _, fun h => absurd h hall,
      fun _ => ⟨h1, fun k => ?_⟩⟩
    rw [h4]
    simp only [clrW]
    cases hk : S k with
    | nil =>
      rw [if_pos (by rw [hrd, hk]; rfl), mvT_nop]; have := hS k; rw [hk] at this; exact this
    | cons a l =>
      rw [if_neg (by rw [hrd, hk]; simp)]; have := (hS k).clr; rw [hk] at this; exact this

theorem ph_clr : ∀ (n : ℕ) (S : K → List Δ) (c : (MM Z).Cfg), (∀ k, (S k).length ≤ n) → c.q = .clr q →
    (∀ k, StkR (c.work (ι Z (.inr (some k)))) (S k) 1) →
    ∃ j ≤ n + 1, ∃ c'', Steps (MM Z) x j c c'' ∧ c''.q = .ask q ∧ Fr Z c c'' ∧ QS c c'' ∧ ES Z c c'' ∧
      ∀ k z, decS (c''.work (ι Z (.inr (some k))) z) = none := by
  intro n
  induction n with
  | zero =>
    intro S c hl hq hS
    have hall : ∀ k, S k = [] := fun k => List.eq_nil_of_length_eq_zero (by have := hl k; omega)
    obtain ⟨c1, hs1, f1, q1, e1, hA, _⟩ := ph_clr_step x S c hq hS
    obtain ⟨hq1, hz⟩ := hA hall
    exact ⟨1, le_rfl, c1, hs1, hq1, f1, q1, e1, hz⟩
  | succ n ih =>
    intro S c hl hq hS
    obtain ⟨c1, hs1, f1, q1, e1, hA, hB⟩ := ph_clr_step x S c hq hS
    by_cases hall : ∀ k, S k = []
    · obtain ⟨hq1, hz⟩ := hA hall
      exact ⟨1, by omega, c1, hs1, hq1, f1, q1, e1, hz⟩
    · obtain ⟨hq1, hS1⟩ := hB hall
      obtain ⟨j, hj, c'', hs', hq', f', q', e', hz⟩ := ih (fun k => (S k).tail) c1
        (fun k => by have := hl k; simp; omega) hq1 hS1
      exact ⟨1 + j, by omega, c'', Steps.trans' hs1 hs' rfl, hq', f1.trans f', q1.trans q', ES.trans e1 e', hz⟩

end QY

end Machine4
