import Machine4.IfaceA

/-!
# Writer A, stage A: generic lemmas (run 2026-12-11T0428Z)

* `ZTM` facts: `haltProb` is nonnegative, monotone in the budget and constant once the machine halts;
  `haltsWithin` is monotone; `outProb` is `haltProb` at any budget within which the machine halts;
  deterministic runs of compute steps (`Steps`).
* Probability: the log of `Kof O` is irrelevant (`run_logfree`), coins, fair bits, Bernoulli.
* Strings: Anthropic's `string`, reader A's `tapeContent`, `readT`/`writeT`.
-/

noncomputable section

open QL QL.Cryptography ReaderLat4A

namespace Machine4
namespace SA

/-! ## Generic `ZTM` facts -/

section ZGen

variable {Γ : Type} (M : ZTM Γ) (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem haltVal_nonneg (κ : Kind) (b : Bool) : 0 ≤ haltVal κ b := by
  cases κ <;> cases b <;> simp [haltVal]

theorem hp_zero (c : M.Cfg) : M.haltProb O x out 0 c = haltVal (M.kind c.q) out := rfl

theorem hp_acc {c : M.Cfg} (h : M.kind c.q = .accept) (N : ℕ) :
    M.haltProb O x out N c = haltVal .accept out := by
  cases N <;> simp [ZTM.haltProb, h]

theorem hp_rej {c : M.Cfg} (h : M.kind c.q = .reject) (N : ℕ) :
    M.haltProb O x out N c = haltVal .reject out := by
  cases N <;> simp [ZTM.haltProb, h]

theorem hp_comp {c : M.Cfg} (h : M.kind c.q = .compute) (N : ℕ) :
    M.haltProb O x out (N + 1) c = M.haltProb O x out N (M.stepCompute x c) := by
  simp [ZTM.haltProb, h]

theorem hp_flip {c : M.Cfg} (h : M.kind c.q = .flip) (N : ℕ) :
    M.haltProb O x out (N + 1) c =
      (1 / 2) * M.haltProb O x out N { c with q := M.onFlip c.q false } +
      (1 / 2) * M.haltProb O x out N { c with q := M.onFlip c.q true } := by
  simp [ZTM.haltProb, h]

theorem hp_query {c : M.Cfg} (h : M.kind c.q = .query) (N : ℕ) :
    M.haltProb O x out (N + 1) c =
      O.prob (tapeContent c.qry) * M.haltProb O x out N { c with q := M.onAnswer c.q true } +
      (1 - O.prob (tapeContent c.qry)) * M.haltProb O x out N { c with q := M.onAnswer c.q false } := by
  simp [ZTM.haltProb, h]

theorem hw_zero {c : M.Cfg} :
    M.haltsWithin x 0 c ↔ (M.kind c.q = .accept) ∨ (M.kind c.q = .reject) := Iff.rfl

theorem hw_acc {c : M.Cfg} (h : M.kind c.q = .accept) (N : ℕ) : M.haltsWithin x N c := by
  cases N <;> simp [ZTM.haltsWithin, h]

theorem hw_rej {c : M.Cfg} (h : M.kind c.q = .reject) (N : ℕ) : M.haltsWithin x N c := by
  cases N <;> simp [ZTM.haltsWithin, h]

theorem hw_comp {c : M.Cfg} (h : M.kind c.q = .compute) (N : ℕ) :
    M.haltsWithin x (N + 1) c ↔ M.haltsWithin x N (M.stepCompute x c) := by
  simp [ZTM.haltsWithin, h]

theorem hw_flip {c : M.Cfg} (h : M.kind c.q = .flip) (N : ℕ) :
    M.haltsWithin x (N + 1) c ↔ ∀ b, M.haltsWithin x N { c with q := M.onFlip c.q b } := by
  simp [ZTM.haltsWithin, h]

theorem hw_query {c : M.Cfg} (h : M.kind c.q = .query) (N : ℕ) :
    M.haltsWithin x (N + 1) c ↔ ∀ b, M.haltsWithin x N { c with q := M.onAnswer c.q b } := by
  simp [ZTM.haltsWithin, h]

theorem hw_zero_not {c : M.Cfg} (h : M.kind c.q = .compute ∨ M.kind c.q = .flip ∨ M.kind c.q = .query) :
    ¬ M.haltsWithin x 0 c := by
  rw [hw_zero]; rcases h with h | h | h <;> simp [h]

theorem hp_nonneg : ∀ (N : ℕ) (c : M.Cfg), 0 ≤ M.haltProb O x out N c
  | 0, c => haltVal_nonneg _ _
  | N + 1, c => by
    have ih := hp_nonneg N
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk]; exact ih _
    · rw [hp_flip M O x out hk]
      have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      positivity
    · rw [hp_query M O x out hk]
      have := ih { c with q := M.onAnswer c.q false }
      have := ih { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      positivity
    · rw [hp_acc M O x out hk]; exact haltVal_nonneg _ _
    · rw [hp_rej M O x out hk]; exact haltVal_nonneg _ _

theorem hp_mono : ∀ (N : ℕ) (c : M.Cfg), M.haltProb O x out N c ≤ M.haltProb O x out (N + 1) c
  | 0, c => by
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    have hn := hp_nonneg M O x out 0
    rw [hp_zero]
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk]; simpa [haltVal] using hn _
    · rw [hp_flip M O x out hk]
      have := hn { c with q := M.onFlip c.q false }
      have := hn { c with q := M.onFlip c.q true }
      simp only [haltVal]; positivity
    · rw [hp_query M O x out hk]
      have := hn { c with q := M.onAnswer c.q false }
      have := hn { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      simp only [haltVal]; positivity
    · rw [hp_acc M O x out hk]
    · rw [hp_rej M O x out hk]
  | N + 1, c => by
    have ih := hp_mono N
    have p0 := O.prob_nonneg (tapeContent c.qry)
    have p1 := O.prob_le_one (tapeContent c.qry)
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hp_comp M O x out hk, hp_comp M O x out hk]; exact ih _
    · rw [hp_flip M O x out hk, hp_flip M O x out hk]
      have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · rw [hp_query M O x out hk, hp_query M O x out hk]
      have h1 := ih { c with q := M.onAnswer c.q false }
      have h2 := ih { c with q := M.onAnswer c.q true }
      have : 0 ≤ 1 - O.prob (tapeContent c.qry) := by linarith
      have := mul_le_mul_of_nonneg_left h1 this
      have := mul_le_mul_of_nonneg_left h2 p0
      linarith
    · rw [hp_acc M O x out hk, hp_acc M O x out hk]
    · rw [hp_rej M O x out hk, hp_rej M O x out hk]

theorem hp_const : ∀ (N : ℕ) (c : M.Cfg), M.haltsWithin x N c →
    ∀ j, M.haltProb O x out (N + j) c = M.haltProb O x out N c
  | 0, c, h, j => by
    rcases h with h | h
    · rw [hp_acc M O x out h, hp_acc M O x out h]
    · rw [hp_rej M O x out h, hp_rej M O x out h]
  | N + 1, c, h, j => by
    have ih := hp_const N
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hw_comp M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hp_comp M O x out hk, hp_comp M O x out hk,
        ih _ h]
    · rw [hw_flip M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hp_flip M O x out hk, hp_flip M O x out hk,
        ih _ (h false), ih _ (h true)]
    · rw [hw_query M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hp_query M O x out hk, hp_query M O x out hk,
        ih _ (h false), ih _ (h true)]
    · rw [hp_acc M O x out hk, hp_acc M O x out hk]
    · rw [hp_rej M O x out hk, hp_rej M O x out hk]

theorem hw_mono : ∀ (N : ℕ) (c : M.Cfg), M.haltsWithin x N c → ∀ j, M.haltsWithin x (N + j) c
  | 0, c, h, j => by
    rcases h with h | h
    · exact hw_acc M x h _
    · exact hw_rej M x h _
  | N + 1, c, h, j => by
    have ih := hw_mono N
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · rw [hw_comp M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hw_comp M x hk]; exact ih _ h _
    · rw [hw_flip M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hw_flip M x hk]; exact fun b => ih _ (h b) _
    · rw [hw_query M x hk] at h
      rw [show N + 1 + j = (N + j) + 1 by omega, hw_query M x hk]; exact fun b => ih _ (h b) _
    · exact hw_acc M x hk _
    · exact hw_rej M x hk _

theorem hw_mono' {N N' : ℕ} {c : M.Cfg} (h : M.haltsWithin x N c) (hN : N ≤ N') :
    M.haltsWithin x N' c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN; exact hw_mono M x N c h j

theorem outProb_eq {N : ℕ} (h : M.haltsWithin x N M.initCfg) :
    M.outProb O x out = M.haltProb O x out N M.initCfg := by
  have hmono : Monotone fun n => M.haltProb O x out n M.initCfg :=
    monotone_nat_of_le_succ fun n => hp_mono M O x out n _
  have hle : ∀ n, M.haltProb O x out n M.initCfg ≤ M.haltProb O x out N M.initCfg := by
    intro n
    rcases le_total n N with hn | hn
    · exact hmono hn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hp_const M O x out N _ h j]
  unfold ZTM.outProb
  exact le_antisymm (ciSup_le hle) (le_ciSup ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩ N)

/-- `j` deterministic compute steps lead from `c` to `c'`. -/
def Steps : ℕ → M.Cfg → M.Cfg → Prop
  | 0, c, c' => c = c'
  | j + 1, c, c' => M.kind c.q = .compute ∧ Steps j (M.stepCompute x c) c'

variable {M x}

theorem Steps.zero {c : M.Cfg} : Steps M x 0 c c := rfl

theorem Steps.one {c c' : M.Cfg} (h : M.kind c.q = .compute) (h' : M.stepCompute x c = c') :
    Steps M x 1 c c' := ⟨h, h'⟩

theorem Steps.trans : ∀ {a b : ℕ} {c c' c'' : M.Cfg}, Steps M x a c c' → Steps M x b c' c'' →
    Steps M x (a + b) c c''
  | 0, b, c, c', c'', h, h' => by cases h; simpa using h'
  | a + 1, b, c, c', c'', h, h' => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨h.1, Steps.trans h.2 h'⟩

theorem Steps.trans' {a b n : ℕ} {c c' c'' : M.Cfg} (h : Steps M x a c c') (h' : Steps M x b c' c'')
    (hn : n = a + b) : Steps M x n c c'' := hn ▸ h.trans h'

theorem Steps.hp : ∀ {j : ℕ} {c c' : M.Cfg}, Steps M x j c c' → ∀ N,
    M.haltProb O x out (N + j) c = M.haltProb O x out N c'
  | 0, c, c', h, N => by cases h; rfl
  | j + 1, c, c', h, N => by
    rw [show N + (j + 1) = (N + j) + 1 by omega, hp_comp M O x out h.1]; exact Steps.hp h.2 N

theorem Steps.hw : ∀ {j : ℕ} {c c' : M.Cfg}, Steps M x j c c' → ∀ N,
    M.haltsWithin x N c' → M.haltsWithin x (N + j) c
  | 0, c, c', h, N, h' => by cases h; exact h'
  | j + 1, c, c', h, N, h' => by
    rw [show N + (j + 1) = (N + j) + 1 by omega, hw_comp M x h.1]; exact Steps.hw h.2 N h'

theorem Steps.hw_inv : ∀ {j : ℕ} {c c' : M.Cfg}, Steps M x j c c' → ∀ N,
    M.haltsWithin x N c → ∃ N', N = N' + j ∧ M.haltsWithin x N' c'
  | 0, c, c', h, N, h' => by cases h; exact ⟨N, rfl, h'⟩
  | j + 1, c, c', h, N, h' => by
    cases N with
    | zero => exact absurd h' (hw_zero_not M x (Or.inl h.1))
    | succ N =>
      rw [hw_comp M x h.1] at h'
      obtain ⟨N', rfl, h''⟩ := Steps.hw_inv h.2 N h'
      exact ⟨N', by omega, h''⟩

end ZGen

/-! ## Probability -/

/-- The oracle `Kof O` with an empty log. -/
def K0 (O : StatelessOracle) : BitSequence → PMF BitSequence := fun s => Kof O [] s

theorem run_logfree (O : StatelessOracle) {α : Type} :
    ∀ (t : Process (functionInterface BitSequence BitSequence) α) (l : List (BitSequence × BitSequence)),
      (t.run (Kof O).logging l).map Prod.fst = t.call (K0 O)
  | .ret a, l => by simp [Process.run, Process.call, PMF.pure_map]
  | .ask q k, l => by
    simp only [Process.run, Process.call, StringOracle.logging, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    exact run_logfree O (k a) _
  | .draw μ k, l => by
    simp only [Process.run, Process.call, PMF.map_bind]
    congr 1
    funext a
    exact run_logfree O (k a) _

theorem coins_cons_mem {m : ℕ} {rest : List Bool} (h : rest ∈ (coins m).support) (b : Bool) :
    b :: rest ∈ (coins (m + 1)).support := by
  simp only [coins, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image]
  exact ⟨b, by simp [fair], rest, h, rfl⟩

theorem fair_bind_apply {β : Type} (g : Bool → PMF β) (y : β) :
    (fair.bind g) y = 2⁻¹ * g false y + 2⁻¹ * g true y := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [fair, PMF.uniformOfFintype_apply]
  ring

theorem bernoulli_bind_apply {β : Type} {p : NNReal} (hp : p ≤ 1) (g : Bool → PMF β) (y : β) :
    ((PMF.bernoulli p hp).bind g) y = (p : ENNReal) * g true y + ((1 - p : NNReal) : ENNReal) * g false y := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.bernoulli_apply]

theorem clampP_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ((clampP x : NNReal) : ℝ) = x := by
  unfold clampP
  have : Real.toNNReal x ≤ 1 := by
    rw [Real.toNNReal_le_one]; exact h1
  rw [min_eq_left this, Real.coe_toNNReal _ h0]

theorem clampP_sub_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ((1 - clampP x : NNReal) : ℝ) = 1 - x := by
  rw [NNReal.coe_sub (clampP_le_one x), NNReal.coe_one, clampP_eq h0 h1]

/-! ## Strings -/

theorem fm_range {β : Type} (f : ℕ → Option β) : ∀ N : ℕ, (∀ i < N, f i ≠ none) →
    ((List.range N).filterMap f).length = N ∧
      ∀ i (hi : i < ((List.range N).filterMap f).length), f i = some (((List.range N).filterMap f)[i])
  | 0, _ => by simp
  | N + 1, h => by
    obtain ⟨ih1, ih2⟩ := fm_range f N (fun i hi => h i (by omega))
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (h N (by omega))
    rw [List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, hv, List.filterMap_nil]
    refine ⟨by simp [ih1], fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton, ih1] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [List.getElem_append_left (by omega)]; exact ih2 i (by omega)
    · subst hi; rw [List.getElem_append_right (by omega)]; simp [ih1, hv]

theorem string_char {Γ : Type} (T : ℤ → Option Γ) (h : ∃ n : ℕ, T n = none) :
    T ((Turing.string T).length : ℕ) = none ∧
      ∀ i (hi : i < (Turing.string T).length), T (i : ℕ) = some ((Turing.string T)[i]) := by
  classical
  have hN : T (Nat.find h : ℕ) = none := Nat.find_spec h
  have hlt : ∀ i < Nat.find h, (fun n : ℕ => T n) i ≠ none := fun i hi => Nat.find_min h hi
  obtain ⟨h1, h2⟩ := fm_range (fun n : ℕ => T n) _ hlt
  have hs : Turing.string T = (List.range (Nat.find h)).filterMap fun n : ℕ => T n := by
    unfold Turing.string; rw [dif_pos h]
  rw [hs]
  exact ⟨by rw [h1]; exact hN, h2⟩

theorem string_eq {Γ : Type} (T : ℤ → Option Γ) (l : List Γ)
    (h1 : ∀ i (hi : i < l.length), T (i : ℕ) = some l[i]) (h2 : T (l.length : ℕ) = none) :
    Turing.string T = l := by
  obtain ⟨g1, g2⟩ := string_char T ⟨_, h2⟩
  have hlen : (Turing.string T).length = l.length := by
    rcases lt_trichotomy (Turing.string T).length l.length with h | h | h
    · rw [h1 _ h] at g1; cases g1
    · exact h
    · rw [g2 _ h] at h2; cases h2
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have := (g2 i hi1).symm.trans (h1 i hi2)
  exact Option.some_injective _ this

theorem string_ttf (T : ℤ → Option Bool) :
    Turing.string T = [true, false, false] ↔
      T 0 = some true ∧ T 1 = some false ∧ T 2 = some false ∧ T 3 = none := by
  constructor
  · intro hs
    by_cases h : ∃ n : ℕ, T n = none
    · obtain ⟨g1, g2⟩ := string_char T h
      rw [hs] at g1 g2
      exact ⟨g2 0 (by simp), g2 1 (by simp), g2 2 (by simp), g1⟩
    · unfold Turing.string at hs; rw [dif_neg h] at hs; cases hs
  · rintro ⟨h0, h1, h2, h3⟩
    apply string_eq
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i <;> simpa
    · simpa using h3

theorem tapeContent_eq : ∀ (l : List Bool) (t : List Sym),
    (∀ i (hi : i < l.length), readT t i = some l[i]) → readT t l.length = none → tapeContent t = l
  | [], [], _, _ => rfl
  | [], a :: t, _, h => by
    simp [readT] at h; subst h; simp [tapeContent]
  | b :: l, [], h, _ => by
    have := h 0 (by simp); simp [readT] at this
  | b :: l, a :: t, h, h' => by
    have ha := h 0 (by simp); simp [readT] at ha; subst ha
    have ih := tapeContent_eq l t (fun i hi => by
      have := h (i + 1) (by simp; omega); simpa [readT] using this) (by simpa [readT] using h')
    simp only [tapeContent] at ih ⊢
    simp [List.takeWhile_cons]
    exact ih

theorem readT_writeT (t : List Sym) (i j : ℕ) (s : Sym) :
    readT (writeT t i s) j = if j = i then s else readT t j := by
  unfold readT writeT
  split_ifs with h1 h2 h2
  · subst h2; simp [h1]
  · rw [List.getElem?_set_ne (Ne.symm h2)]
  · subst h2
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show j - (t.length + (j - t.length)) = 0 by omega]
  · rcases lt_or_ge j t.length with h3 | h3
    · rw [List.append_assoc, List.getElem?_append_left h3]
    · rw [List.getElem?_eq_none_iff.mpr h3]
      rw [List.append_assoc, List.getElem?_append_right h3]
      simp only [Option.getD_none]
      rcases lt_or_ge (j - t.length) (i - t.length) with h4 | h4
      · rw [List.getElem?_append_left (by simpa using h4)]; simp [h4]
      · rw [List.getElem?_append_right (by simpa using h4)]
        simp only [List.length_replicate]
        rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl

end SA
end Machine4
