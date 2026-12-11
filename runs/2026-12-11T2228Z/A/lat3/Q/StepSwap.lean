import QA.Perm

/-! # Template exchange step (writer W2, run 2026-12-11T2228Z). Statement fixed by the orchestrator.

Proof: for `k ≠ k'` the compiled step is `h` Fredkin gates on distinct qubits (`fredkin_apply`); their product is the
controlled exchange `w2sF` of the register blocks of `k` and `k'` on basis strings, which commutes with `dec`/`place`
and the frozen exchange. For `k = k'` every gate acts on a repeated qubit, hence is the identity, as is the frozen
exchange. Only the statements of `Perm.lean` are used. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

section W2S

variable {O : Option Circuit} {m : ℕ}

/-! ## Generic helpers on basis strings (writer W2, step file) -/

lemma w2s_runOps_append (l₁ l₂ : List Op) (ψ : QState m) :
    runOps O m (l₁ ++ l₂) ψ = runOps O m l₂ (runOps O m l₁ ψ) := by
  induction l₁ generalizing ψ with
  | nil => rfl
  | cons op l ih =>
    cases op with
    | gate g qs => exact ih _
    | measure q => exact ih _
    | call inv off => exact ih _

lemma w2s_runOps_flatMap_id (l : List ℕ) (f : ℕ → List Op) (hf : ∀ j ψ, runOps O m (f j) ψ = ψ)
    (ψ : QState m) : runOps O m (l.flatMap f) ψ = ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, w2s_runOps_append, hf, ih]

lemma w2s_getBit_mk (x : Fin m → Bool) {p : ℕ} (hp : p < m) : getBit x p = x ⟨p, hp⟩ := by
  simp [getBit, hp]

lemma w2s_ext {x y : Fin m → Bool} (h : ∀ l, l < m → getBit x l = getBit y l) : x = y := by
  funext l
  have := h l.val l.isLt
  rwa [w2s_getBit_mk x l.isLt, w2s_getBit_mk y l.isLt] at this

lemma w2s_getBit_swapBits (x : Fin m → Bool) {i j : ℕ} (hi : i < m) (hj : j < m) (l : ℕ) :
    getBit (swapBits x i j) l = if l = i then getBit x j else if l = j then getBit x i else getBit x l := by
  unfold swapBits
  by_cases hl : l < m
  · rw [getBit, dif_pos hl]
    simp only
    split_ifs <;> simp_all [getBit]
  · have h1 : l ≠ i := by omega
    have h2 : l ≠ j := by omega
    simp [getBit, hl, h1, h2]

lemma w2s_getBit_ite (b : Bool) (x y : Fin m → Bool) (l : ℕ) :
    getBit (if b then x else y) l = if b then getBit x l else getBit y l := by
  split <;> rfl

/-- The product of the controlled exchanges of `R j` and `R' j` (control `c`) for `j < n`, as a map on basis strings
(`runOps` of the gates gives `ψ ∘ w2sF n`). -/
def w2sF (c : ℕ) (R R' : ℕ → ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | 0, x => x
  | n + 1, x => w2sF c R R' n (if getBit x c then swapBits x (R n) (R' n) else x)

/-- The qubits of the exchanged pairs are valid and distinct, and the control is none of them. -/
structure W2SHyp (m H c : ℕ) (R R' : ℕ → ℕ) : Prop where
  hc : c < m
  hR : ∀ j < H, R j < m
  hR' : ∀ j < H, R' j < m
  cR : ∀ j < H, c ≠ R j
  cR' : ∀ j < H, c ≠ R' j
  RR' : ∀ j < H, ∀ j' < H, R j ≠ R' j'
  RR : ∀ j < H, ∀ j' < H, R j = R j' → j = j'
  R'R' : ∀ j < H, ∀ j' < H, R' j = R' j' → j = j'

lemma w2s_runOps_F {H c : ℕ} {R R' : ℕ → ℕ} (hy : W2SHyp m H c R R') (n : ℕ) (hn : n ≤ H) (ψ : QState m) :
    runOps O m ((List.range n).flatMap fun j => fredkin c (R j) (R' j)) ψ = fun x => ψ (w2sF c R R' n x) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, w2s_runOps_append, ih (by omega), List.flatMap_singleton,
      fredkin_apply c (R n) (R' n) hy.hc (hy.hR n (by omega)) (hy.hR' n (by omega)) (hy.cR n (by omega))
        (hy.cR' n (by omega)) (hy.RR' n (by omega) n (by omega))]
    rfl

lemma w2s_bits {H c : ℕ} {R R' : ℕ → ℕ} (hy : W2SHyp m H c R R') (n : ℕ) (hn : n ≤ H) (x : Fin m → Bool) :
    (∀ j < n, getBit (w2sF c R R' n x) (R j) = if getBit x c then getBit x (R' j) else getBit x (R j)) ∧
    (∀ j < n, getBit (w2sF c R R' n x) (R' j) = if getBit x c then getBit x (R j) else getBit x (R' j)) ∧
    (∀ l, (∀ j < n, l ≠ R j ∧ l ≠ R' j) → getBit (w2sF c R R' n x) l = getBit x l) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _), fun l _ => rfl⟩
  | succ n ih =>
    have hnH : n < H := by omega
    obtain ⟨i1, i2, i3⟩ := ih (by omega) (if getBit x c then swapBits x (R n) (R' n) else x)
    have hF : w2sF c R R' (n + 1) x = w2sF c R R' n (if getBit x c then swapBits x (R n) (R' n) else x) := rfl
    have hy' : ∀ l, getBit (if getBit x c then swapBits x (R n) (R' n) else x) l =
        if getBit x c then (if l = R n then getBit x (R' n) else if l = R' n then getBit x (R n) else getBit x l)
        else getBit x l := by
      intro l
      rw [w2s_getBit_ite, w2s_getBit_swapBits _ (hy.hR n hnH) (hy.hR' n hnH)]
    have hcn : c ≠ R n := hy.cR n hnH
    have hcn' : c ≠ R' n := hy.cR' n hnH
    have hnn : R n ≠ R' n := hy.RR' n hnH n hnH
    rw [hF]
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun l hl => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have a1 : R' j ≠ R n := fun e => hy.RR' n hnH j (by omega) e.symm
        have a2 : R' j ≠ R' n := fun e => absurd (hy.R'R' j (by omega) n hnH e) (by omega)
        have a3 : R j ≠ R n := fun e => absurd (hy.RR j (by omega) n hnH e) (by omega)
        have a4 : R j ≠ R' n := hy.RR' j (by omega) n hnH
        rw [i1 j hj]
        simp only [hy', hcn, hcn', a1, a2, a3, a4, if_false, ite_self]
      · have av : ∀ j' < j, R j ≠ R j' ∧ R j ≠ R' j' := fun j' hj' =>
          ⟨fun e => absurd (hy.RR j hnH j' (by omega) e) (by omega), hy.RR' j hnH j' (by omega)⟩
        rw [i3 (R j) av]
        simp only [hy', if_true]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have a1 : R' j ≠ R n := fun e => hy.RR' n hnH j (by omega) e.symm
        have a2 : R' j ≠ R' n := fun e => absurd (hy.R'R' j (by omega) n hnH e) (by omega)
        have a3 : R j ≠ R n := fun e => absurd (hy.RR j (by omega) n hnH e) (by omega)
        have a4 : R j ≠ R' n := hy.RR' j (by omega) n hnH
        rw [i2 j hj]
        simp only [hy', hcn, hcn', a1, a2, a3, a4, if_false, ite_self]
      · have av : ∀ j' < j, R' j ≠ R j' ∧ R' j ≠ R' j' := fun j' hj' =>
          ⟨fun e => hy.RR' j' (by omega) j hnH e.symm,
            fun e => absurd (hy.R'R' j hnH j' (by omega) e) (by omega)⟩
        rw [i3 (R' j) av]
        simp only [hy', Ne.symm hnn, if_true, if_false]
    · rw [i3 l (fun j hj => hl j (by omega)), hy', if_neg (hl n (by omega)).1, if_neg (hl n (by omega)).2,
        ite_self]

end W2S

/-! ## The layout -/

section Layout

variable {a o h w r : ℕ}

lemma w2s_regQ_inj {k k' j j' : ℕ} (hj : j < h) (hj' : j' < h)
    (e : regQ a o h w k j = regQ a o h w k' j') : k = k' ∧ j = j' := by
  unfold regQ slot at e
  rcases lt_trichotomy k k' with hk | hk | hk
  · exfalso
    have := Nat.mul_le_mul_right (a + o + h) (show k + 1 ≤ k' from hk)
    rw [Nat.succ_mul] at this
    omega
  · subst hk
    exact ⟨rfl, by omega⟩
  · exfalso
    have := Nat.mul_le_mul_right (a + o + h) (show k' + 1 ≤ k from hk)
    rw [Nat.succ_mul] at this
    omega

lemma w2s_le_regQ (k j : ℕ) : w ≤ regQ a o h w k j := by
  unfold regQ slot; omega

lemma w2s_regQ_divmod (k j : ℕ) (hj : j < h) :
    (regQ a o h w k j - w) / (a + o + h) = k ∧ (regQ a o h w k j - w) % (a + o + h) = a + o + j := by
  have hN : 0 < a + o + h := by omega
  have e : regQ a o h w k j - w = (a + o + j) + (a + o + h) * k := by
    unfold regQ slot; rw [Nat.mul_comm (a + o + h) k]; omega
  rw [e, Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, rfl⟩

lemma w2s_place_lt (p : BitVec w × (Fin r → BitVec h)) (l : ℕ) (hl : l < width a o h w r) (hlw : l < w) :
    place a o p ⟨l, hl⟩ = p.1.getLsbD l := by
  simp only [place, hlw, if_true]

lemma w2s_place_regQ (p : BitVec w × (Fin r → BitVec h)) (k : Fin r) (j : ℕ) (hj : j < h) :
    place a o p ⟨regQ a o h w k.val j, regQ_lt k.isLt hj⟩ = (p.2 k).getLsbD j := by
  obtain ⟨e1, e2⟩ := w2s_regQ_divmod (a := a) (o := o) (w := w) k.val j hj
  have hw := w2s_le_regQ (a := a) (o := o) (h := h) (w := w) k.val j
  have hlt := regQ_lt (a := a) (o := o) (w := w) k.isLt hj
  simp only [place]
  have hlt' : regQ a o h w k.val j < w + r * (a + o + h) := by
    have := Nat.mul_le_mul_right (a + o + h) (show k.val + 1 ≤ r from k.isLt)
    rw [Nat.succ_mul] at this
    unfold regQ slot
    omega
  rw [if_neg (by omega), dif_pos (by rw [e1]; exact k.isLt), if_pos ⟨by omega, hlt'⟩]
  exact congrArg₂ (fun (k : Fin r) j => (p.2 k).getLsbD j) (Fin.ext e1) (by omega)

/-- Every qubit of the compiled circuit is a template qubit, a register bit, or always `0` under `place`. -/
lemma w2s_classify (l : ℕ) (hl : l < width a o h w r) :
    l < w ∨ (∃ k : Fin r, ∃ j < h, l = regQ a o h w k.val j) ∨
      ∀ p : BitVec w × (Fin r → BitVec h), place a o p ⟨l, hl⟩ = false := by
  by_cases h0 : l < w
  · exact Or.inl h0
  right
  by_cases hk : (l - w) / (a + o + h) < r
  · by_cases hc : a + o ≤ (l - w) % (a + o + h) ∧ l < w + r * (a + o + h)
    · left
      have hN : 0 < a + o + h := by
        rcases Nat.eq_zero_or_pos (a + o + h) with e | e
        · rw [e, Nat.mul_zero] at hc; omega
        · exact e
      refine ⟨⟨(l - w) / (a + o + h), hk⟩, (l - w) % (a + o + h) - (a + o), ?_, ?_⟩
      · have := Nat.mod_lt (l - w) hN; omega
      · have := Nat.div_add_mod' (l - w) (a + o + h)
        unfold regQ slot; simp only; omega
    · right
      intro p
      simp only [place]
      rw [if_neg h0, dif_pos hk, if_neg hc]
  · right
    intro p
    simp only [place]
    rw [if_neg h0, dif_neg hk]

end Layout

/-! ## The frozen exchange -/

lemma w2s_swap_mulVec {w r : ℕ} (C : QuantumCircuit G) (c : Fin w) (k k' : Fin r)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    (Template.Step.swap (G := G) c k k').matrix C *ᵥ Φ =
      fun p => Φ (p.1, if p.1[c] then p.2 ∘ Equiv.swap k k' else p.2) := by
  have inv : ∀ q : BitVec w × (Fin r → BitVec C.otherQubits),
      ((q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2).1,
        if (q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2).1[c] then
          (q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2).2 ∘ Equiv.swap k k'
        else (q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2).2) = q := by
    intro q
    cases hb : q.1[c]
    · simp
    · ext1
      · rfl
      · funext i; simp [Equiv.swap_apply_self]
  funext p
  simp only [Template.Step.matrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (p.1, if p.1[c] then p.2 ∘ Equiv.swap k k' else p.2)]
  · rw [if_pos (inv p).symm, one_mul]
  · intro q _ hq
    rw [if_neg, zero_mul]
    intro e
    apply hq
    rw [e, inv q]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-! ## The exchange step -/

/-- The frozen exchange on template states. -/
def w2sσ {w r h : ℕ} (c : Fin w) (k k' : Fin r) (p : BitVec w × (Fin r → BitVec h)) :
    BitVec w × (Fin r → BitVec h) :=
  (p.1, if p.1[c] then p.2 ∘ Equiv.swap k k' else p.2)

lemma w2s_swap_main (a o h w r : ℕ) (O : Option Circuit) (c : Fin w) (k k' : Fin r)
    (Φ : BitVec w × (Fin r → BitVec h) → ℂ) :
    runOps O (width a o h w r)
        ((List.range h).flatMap fun j => fredkin c.val (regQ a o h w k.val j) (regQ a o h w k'.val j))
        (emb a o Φ) =
      emb a o (fun p => Φ (w2sσ c k k' p)) := by
  have hcm : c.val < width a o h w r := by unfold width; omega
  have hcR : ∀ (k'' : Fin r) (j : ℕ), c.val ≠ regQ a o h w k''.val j := fun k'' j e =>
    absurd (w2s_le_regQ (a := a) (o := o) (h := h) (w := w) k''.val j) (by omega)
  by_cases hkk : k = k'
  · -- an exchange of a register with itself: every gate acts on a repeated qubit
    subst hkk
    have hid : ∀ (j : ℕ) (ψ : QState (width a o h w r)),
        runOps O (width a o h w r) (fredkin c.val (regQ a o h w k.val j) (regQ a o h w k.val j)) ψ = ψ := by
      intro j ψ
      have h1 : ∀ (q : ℕ) (χ : QState (width a o h w r)), runOps O (width a o h w r) [cnot q q] χ = χ := by
        intro q χ
        have hn : ¬((∀ i, (![q, q] : Fin 2 → ℕ) i < width a o h w r) ∧ Function.Injective (![q, q] : Fin 2 → ℕ)) :=
          fun ⟨_, hinj⟩ => absurd (hinj (show (![q, q] : Fin 2 → ℕ) 0 = ![q, q] 1 from rfl)) (by decide)
        exact if_neg hn
      have h2 : ∀ (q : ℕ) (χ : QState (width a o h w r)), runOps O (width a o h w r) [tof c.val q q] χ = χ := by
        intro q χ
        have hn : ¬((∀ i, (![c.val, q, q] : Fin 3 → ℕ) i < width a o h w r) ∧
            Function.Injective (![c.val, q, q] : Fin 3 → ℕ)) :=
          fun ⟨_, hinj⟩ => absurd (hinj (show (![c.val, q, q] : Fin 3 → ℕ) 1 = ![c.val, q, q] 2 from rfl))
            (by decide)
        exact if_neg hn
      show runOps O (width a o h w r) [cnot _ _] (runOps O (width a o h w r) [tof _ _ _] (runOps O (width a o h w r) [cnot _ _] ψ)) = ψ
      rw [h1, h2, h1]
    rw [w2s_runOps_flatMap_id _ _ hid]
    congr 1
    funext p
    simp [w2sσ, Equiv.swap_self]
  · -- two different registers
    have hy : W2SHyp (width a o h w r) h c.val (fun j => regQ a o h w k.val j) (fun j => regQ a o h w k'.val j) :=
      { hc := hcm
        hR := fun j hj => regQ_lt k.isLt hj
        hR' := fun j hj => regQ_lt k'.isLt hj
        cR := fun j _ => hcR k j
        cR' := fun j _ => hcR k' j
        RR' := fun j hj j' hj' e => hkk (Fin.ext (w2s_regQ_inj hj hj' e).1)
        RR := fun j hj j' hj' e => (w2s_regQ_inj hj hj' e).2
        R'R' := fun j hj j' hj' e => (w2s_regQ_inj hj hj' e).2 }
    rw [w2s_runOps_F hy h le_rfl]
    have hbits := w2s_bits hy h le_rfl
    generalize w2sF (m := width a o h w r) c.val (fun j => regQ a o h w k.val j) (fun j => regQ a o h w k'.val j) h
      = F at hbits ⊢
    -- `F` on the register bits, the control, and the other qubits
    have Freg : ∀ (x : Fin (width a o h w r) → Bool) (k'' : Fin r) (j : ℕ), j < h →
        getBit (F x) (regQ a o h w k''.val j) =
          getBit x (regQ a o h w (if getBit x c.val then Equiv.swap k k' k'' else k'').val j) := by
      intro x k'' j hj
      obtain ⟨i1, i2, i3⟩ := hbits x
      by_cases e1 : k'' = k
      · subst e1
        rw [i1 j hj]
        cases getBit x c.val <;> simp [Equiv.swap_apply_left]
      by_cases e2 : k'' = k'
      · subst e2
        rw [i2 j hj]
        cases getBit x c.val <;> simp [Equiv.swap_apply_right]
      rw [i3 _ (fun j' hj' => ⟨fun e => e1 (Fin.ext (w2s_regQ_inj hj hj' e).1),
        fun e => e2 (Fin.ext (w2s_regQ_inj hj hj' e).1)⟩), Equiv.swap_apply_of_ne_of_ne e1 e2, ite_self]
    have Fnon : ∀ (x : Fin (width a o h w r) → Bool) (l : ℕ), (∀ (k'' : Fin r) (j : ℕ), j < h → l ≠ regQ a o h w k''.val j) →
        getBit (F x) l = getBit x l := fun x l hl =>
      (hbits x).2.2 l (fun j hj => ⟨hl k j hj, hl k' j hj⟩)
    have Fc : ∀ x : Fin (width a o h w r) → Bool, getBit (F x) c.val = getBit x c.val := fun x =>
      Fnon x c.val (fun k'' j _ => hcR k'' j)
    -- `F` is an involution
    have Finv : ∀ x, F (F x) = x := by
      intro x
      apply w2s_ext
      intro l hl
      by_cases hreg : ∃ k'' : Fin r, ∃ j < h, l = regQ a o h w k''.val j
      · obtain ⟨k'', j, hj, rfl⟩ := hreg
        rw [Freg _ _ _ hj, Freg _ _ _ hj, Fc]
        cases getBit x c.val <;> simp [Equiv.swap_apply_self]
      · simp only [not_exists, not_and] at hreg
        rw [Fnon _ _ (fun k'' j hj => hreg k'' j hj), Fnon _ _ (fun k'' j hj => hreg k'' j hj)]
    -- the frozen exchange on template states
    have hdc : ∀ x : Fin (width a o h w r) → Bool, (dec a o h w r x).1[c] = getBit x c.val := by
      intro x
      rw [w2s_getBit_mk x hcm]
      simp [dec]
    have hpc : ∀ p : BitVec w × (Fin r → BitVec h), getBit (place a o p) c.val = p.1[c] := by
      intro p
      rw [w2s_getBit_mk _ hcm, w2s_place_lt p c.val hcm c.isLt]
      simp
    -- `dec ∘ F = σ ∘ dec`
    have Hdec : ∀ x, dec a o h w r (F x) = w2sσ c k k' (dec a o h w r x) := by
      intro x
      rw [w2sσ]
      simp only [hdc]
      ext1
      · show BitVec.ofFnLE _ = BitVec.ofFnLE _
        congr 1
        funext i
        rw [← w2s_getBit_mk (F x), ← w2s_getBit_mk x]
        exact Fnon x _ (fun k'' j _ e => absurd (w2s_le_regQ (a := a) (o := o) (h := h) (w := w) k''.val j)
          (by have := i.isLt; omega))
      · funext k''
        have hR : ∀ k₀ : Fin r, (dec a o h w r x).2 k₀ =
            BitVec.ofFnLE fun j : Fin h => getBit x (regQ a o h w k₀.val j) := by
          intro k₀
          show BitVec.ofFnLE _ = BitVec.ofFnLE _
          congr 1
          funext j
          rw [w2s_getBit_mk x (regQ_lt k₀.isLt j.isLt)]
        show BitVec.ofFnLE _ = _
        dsimp only
        have e : (if getBit x c.val then (dec a o h w r x).2 ∘ Equiv.swap k k' else (dec a o h w r x).2) k'' =
            (dec a o h w r x).2 (if getBit x c.val then Equiv.swap k k' k'' else k'') := by
          cases getBit x c.val <;> rfl
        rw [e, hR]
        congr 1
        funext j
        rw [← w2s_getBit_mk (F x) (regQ_lt k''.isLt j.isLt), Freg x k'' j j.isLt]
    -- `place ∘ σ = F ∘ place`
    have Hplace : ∀ p, place a o (w2sσ c k k' p) = F (place a o p) := by
      intro p
      apply w2s_ext
      intro l hl
      by_cases hreg : ∃ k'' : Fin r, ∃ j < h, l = regQ a o h w k''.val j
      · obtain ⟨k'', j, hj, rfl⟩ := hreg
        rw [Freg _ _ _ hj, hpc, w2s_getBit_mk _ (regQ_lt k''.isLt hj), w2s_getBit_mk _ (regQ_lt (Fin.isLt _) hj),
          w2s_place_regQ _ _ _ hj, w2s_place_regQ _ _ _ hj, w2sσ]
        cases p.1[c] <;> rfl
      · simp only [not_exists, not_and] at hreg
        rw [Fnon _ _ (fun k'' j hj => hreg k'' j hj), w2s_getBit_mk _ hl, w2s_getBit_mk _ hl]
        rcases w2s_classify l hl with hw | hex | hz
        · rw [w2s_place_lt _ _ hl hw, w2s_place_lt _ _ hl hw]
          rfl
        · obtain ⟨k'', j, hj, e⟩ := hex
          exact absurd e (hreg k'' j hj)
        · rw [hz, hz]
    -- conclusion
    funext x
    simp only [emb]
    rw [Hdec, Hplace]
    by_cases hx : x = place a o (dec a o h w r x)
    · rw [if_pos (congrArg F hx), if_pos hx]
    · rw [if_neg, if_neg hx]
      intro e
      apply hx
      have := congrArg F e
      rwa [Finv, Finv] at this

theorem swap_step (a o w r : ℕ) (C : QuantumCircuit G) (O : Option Circuit) (c : Fin w) (k k' : Fin r)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    runOps O (width a o C.otherQubits w r) (compileStep a o C.otherQubits w r (.swap c k k')) (emb a o Φ) =
      emb a o ((Template.Step.swap (G := G) c k k').matrix C *ᵥ Φ) := by
  rw [w2s_swap_mulVec]
  exact w2s_swap_main a o C.otherQubits w r O c k k' Φ

end QA

end

#print axioms QA.swap_step
