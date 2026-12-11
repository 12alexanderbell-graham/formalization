import QA.Iface

/-! # Running a compiled template: frame lemmas (writer W1, run 2026-12-11T2228Z). Statements fixed by the
orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem runOps_append (O : Option Circuit) (m : ℕ) (ops ops' : List Op) (ψ : QState m) :
    runOps O m (ops ++ ops') ψ = runOps O m ops' (runOps O m ops ψ) := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gate g qs => simp only [List.cons_append, runOps]; exact ih _
    | measure q => simp only [List.cons_append, runOps]; exact ih _
    | call inv off => simp only [List.cons_append, runOps]; exact ih _

lemma w1_noMeas_tail {op : Op} {ops : List Op} (h : NoMeas (op :: ops)) : NoMeas ops :=
  fun op' hop => h op' (List.mem_cons_of_mem _ hop)

theorem evolve_append_noMeas (O : Option Circuit) (m : ℕ) (ops rest : List Op) (rec : List Bool) (ψ : QState m)
    (h : NoMeas ops) : evolve O m (ops ++ rest) rec ψ = evolve O m rest rec (runOps O m ops ψ) := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons op ops ih =>
    have h' := w1_noMeas_tail h
    cases op with
    | gate g qs => simp only [List.cons_append, evolve, runOps]; exact ih _ h'
    | measure q => exact absurd rfl (h _ (by simp) q)
    | call inv off => simp only [List.cons_append, evolve, runOps]; exact ih _ h'

/-! ## No measurement in a compiled template -/

lemma w1_measure_not_mem_andChain (rq an : ℕ → ℕ) (q : ℕ) : ∀ n, Op.measure q ∉ andChain rq an n
  | 0 => by simp [andChain]
  | 1 => by simp [andChain, cnot]
  | n + 2 => by
    have := w1_measure_not_mem_andChain rq an q (n + 1)
    simp [andChain, tof, this]

lemma w1_noMeas_compileStep (a o h w r : ℕ) (s : Template.Step w r G) : NoMeas (compileStep a o h w r s) := by
  intro op hop q heq
  subst heq
  cases s with
  | gate g => simp [compileStep] at hop
  | call inv ins outs k => simp [compileStep, callOps, swapOps, cnot] at hop
  | zero k t =>
    simp only [compileStep, zeroOps] at hop
    split_ifs at hop
    · simp [xop] at hop
    · simp [xop, cnot, w1_measure_not_mem_andChain] at hop
  | swap c k k' => simp [compileStep, fredkin, cnot, tof] at hop

theorem noMeas_compile (a o h : ℕ) (T : Template G) : NoMeas (compile a o h T).ops := by
  intro op hop q heq
  simp only [compile, List.mem_flatMap] at hop
  obtain ⟨s, -, hs⟩ := hop
  exact w1_noMeas_compileStep a o h _ _ s op hs q heq

/-! ## `place` and `dec` -/

lemma w1_ofFnLE_inj {n : ℕ} {f g : Fin n → Bool} : BitVec.ofFnLE f = BitVec.ofFnLE g ↔ f = g := by
  constructor
  · intro hfg
    funext i
    have := congrArg (fun v : BitVec n => v.getLsbD i.val) hfg
    simpa [BitVec.getLsbD_ofFnLE] using this
  · rintro rfl; rfl

lemma w1_place_regQ (a o : ℕ) {h w r : ℕ} (p : BitVec w × (Fin r → BitVec h)) (k : Fin r) (j : Fin h) :
    place a o p ⟨regQ a o h w k j, regQ_lt k.isLt j.isLt⟩ = (p.2 k).getLsbD j := by
  have hN : 0 < a + o + h := by have := j.isLt; omega
  have hsub : regQ a o h w k j - w = (a + o + j) + (a + o + h) * k := by
    unfold regQ slot; rw [Nat.mul_comm (a + o + h)]; omega
  have hlt : a + o + j.val < a + o + h := by have := j.isLt; omega
  have hdiv : (regQ a o h w k j - w) / (a + o + h) = k := by
    rw [hsub, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (regQ a o h w k j - w) % (a + o + h) = a + o + j := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hw : ¬ regQ a o h w k j < w := by unfold regQ slot; omega
  have hr : regQ a o h w k j < w + r * (a + o + h) := by
    have := regQ_lt (a := a) (o := o) (w := w) k.isLt j.isLt
    unfold width at this
    have h2 : (k.val + 1) * (a + o + h) ≤ r * (a + o + h) := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.succ_mul] at h2
    unfold regQ slot; omega
  unfold place
  simp only [hw, if_false]
  rw [dif_pos (by rw [hdiv]; exact k.isLt)]
  rw [if_pos ⟨by rw [hmod]; omega, hr⟩]
  have hk : (⟨(regQ a o h w k j - w) / (a + o + h), by rw [hdiv]; exact k.isLt⟩ : Fin r) = k := Fin.ext hdiv
  rw [hk, hmod]
  congr 1
  omega

lemma w1_dec_place (a o : ℕ) {h w r : ℕ} (p : BitVec w × (Fin r → BitVec h)) :
    dec a o h w r (place a o p) = p := by
  obtain ⟨b, R⟩ := p
  simp only [dec, Prod.mk.injEq]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ofFnLE, dif_pos hi]
    simp [place, hi]
  · funext k
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ofFnLE, dif_pos hj]
    exact w1_place_regQ a o (b, R) k ⟨j, hj⟩

lemma w1_place_zero (a o : ℕ) {h w r : ℕ} :
    place a o ((0, 0) : BitVec w × (Fin r → BitVec h)) = fun _ => false := by
  funext i
  unfold place
  simp

lemma w1_init_aux (a o h w r : ℕ) :
    (basisState (fun _ => false) : QState (width a o h w r)) =
      emb a o (h := h) (w := w) (r := r) (fun p => if p = (0, 0) then 1 else 0) := by
  funext x
  simp only [basisState, emb]
  by_cases hx : x = fun _ => false
  · subst hx
    have hz := w1_place_zero a o (h := h) (w := w) (r := r)
    rw [if_pos rfl, ← hz, w1_dec_place, if_pos rfl, if_pos rfl]
  · rw [if_neg hx]
    split_ifs with h1 h2
    · exact absurd (h1.trans (by rw [h2, w1_place_zero])) hx
    · rfl
    · rfl

theorem init_emb (a o h : ℕ) (T : Template G) :
    initState (compile a o h T) (fun _ => false) =
      emb a o (h := h) (w := T.qubits) (r := T.registerCount) (fun p => if p = (0, 0) then 1 else 0) := by
  have hinit : (fun j : Fin (compile a o h T).nQubits => if j.val < (compile a o h T).nIn then
      (fun _ : ℕ => false) j.val else false) = fun _ => false := by
    funext j; simp
  simp only [initState, hinit]
  exact w1_init_aux a o h T.qubits T.registerCount

/-! ## The outcome law of an embedded state -/

lemma w1_numMeas_zero (ops : List Op) (h : NoMeas ops) : numMeas ops = 0 := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have h' := w1_noMeas_tail h
    cases op with
    | gate g qs => simp only [numMeas]; exact ih h'
    | measure q => exact absurd rfl (h _ (by simp) q)
    | call inv off => simp only [numMeas]; exact ih h'

lemma w1_evolve_measures (O : Option Circuit) (m : ℕ) :
    ∀ (n : ℕ) (f : Fin n → ℕ) (y : Fin n → Bool) (ψ : QState m),
      evolve O m (List.ofFn fun i => Op.measure (f i)) (List.ofFn y) ψ =
        some (fun x => if ∀ i, getBit x (f i) = y i then ψ x else 0)
  | 0, f, y, ψ => by simp [evolve]
  | n + 1, f, y, ψ => by
    rw [List.ofFn_succ, List.ofFn_succ, evolve,
      w1_evolve_measures O m n (fun i => f i.succ) (fun i => y i.succ)]
    congr 1
    funext x
    simp only [proj, Fin.forall_fin_succ]
    by_cases h0 : getBit x (f 0) = y 0
    · simp [h0]
    · simp [h0]

lemma w1_sum_emb {a o h w r : ℕ} (F : BitVec w × (Fin r → BitVec h) → ℝ)
    (G' : (Fin (width a o h w r) → Bool) → ℝ)
    (hG : ∀ x, G' x = if x = place a o (dec a o h w r x) then F (dec a o h w r x) else 0) :
    ∑ x, G' x = ∑ p, F p := by
  have hx : ∀ x, G' x = ∑ p, if x = place a o p then F p else 0 := by
    intro x
    rw [hG]
    by_cases hp : x = place a o (dec a o h w r x)
    · rw [if_pos hp]
      have : ∀ p, (x = place a o p) ↔ p = dec a o h w r x := by
        intro p
        constructor
        · rintro rfl; rw [w1_dec_place]
        · rintro rfl; exact hp
      simp only [this]
      rw [Finset.sum_ite_eq']
      simp
    · rw [if_neg hp]
      symm
      apply Finset.sum_eq_zero
      intro p _
      rw [if_neg]
      rintro rfl
      exact hp (by rw [w1_dec_place])
  simp only [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_ite_eq' Finset.univ (place a o p) (fun _ => F p)]
  simp

lemma w1_prob_core (a o h w r : ℕ) (O : Option Circuit) (ops : List Op) (hnm : NoMeas ops)
    (Φ : BitVec w × (Fin r → BitVec h) → ℂ)
    (hrun : runOps O (width a o h w r) ops
      (initState ⟨width a o h w r, 0, w, ops⟩ (fun _ => false)) = emb a o Φ)
    (y : Fin w → Bool) :
    outProb O ⟨width a o h w r, 0, w, ops⟩ (fun _ => false) y = ∑ hh, ‖Φ (BitVec.ofFnLE y, hh)‖ ^ 2 := by
  have h0 := w1_numMeas_zero _ hnm
  have hnil : ∀ rr : Fin (numMeas ops) → Bool, List.ofFn rr = [] := fun rr =>
    List.eq_nil_of_length_eq_zero (by simp [h0])
  simp only [outProb, endMeasures]
  simp only [hnil, List.nil_append]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, h0,
    pow_zero, one_smul]
  rw [evolve_append_noMeas _ _ _ _ _ _ hnm, hrun, w1_evolve_measures]
  simp only [normSqState, Nat.zero_add]
  -- the measured condition is the first component of `dec`
  have hcond : ∀ x : Fin (width a o h w r) → Bool,
      (∀ i : Fin w, getBit x i.val = y i) ↔ (dec a o h w r x).1 = BitVec.ofFnLE y := by
    intro x
    simp only [dec, w1_ofFnLE_inj, funext_iff]
    apply forall_congr'
    intro i
    have hi : i.val < width a o h w r := by unfold width; omega
    simp [getBit, hi]
  rw [w1_sum_emb (a := a) (o := o) (fun p => if p.1 = BitVec.ofFnLE y then ‖Φ p‖ ^ 2 else 0)]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (BitVec.ofFnLE y)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro x
    simp only [hcond x]
    unfold emb
    by_cases hp : x = place a o (dec a o h w r x)
    · rw [if_pos hp, if_pos hp]
      split_ifs <;> simp [Complex.normSq_eq_norm_sq]
    · rw [if_neg hp, if_neg hp]
      simp

theorem prob_of_emb (a o h : ℕ) (T : Template G) (O : Option Circuit)
    (Φ : BitVec T.qubits × (Fin T.registerCount → BitVec h) → ℂ)
    (hrun : runOps O _ (compile a o h T).ops (initState (compile a o h T) (fun _ => false)) = emb a o Φ)
    (y : Fin T.qubits → Bool) :
    outProb O (compile a o h T) (fun _ => false) y = ∑ hh, ‖Φ (BitVec.ofFnLE y, hh)‖ ^ 2 :=
  w1_prob_core a o h T.qubits T.registerCount O _ (noMeas_compile a o h T) Φ hrun y

end QA

end

#print axioms QA.runOps_append
#print axioms QA.evolve_append_noMeas
#print axioms QA.noMeas_compile
#print axioms QA.init_emb
#print axioms QA.prob_of_emb
