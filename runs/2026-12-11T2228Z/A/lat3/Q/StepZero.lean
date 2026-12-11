import QA.Perm

/-! # Template zero-test step (writer W3, run 2026-12-11T2228Z). Statement fixed by the orchestrator.

Proof plan. Every gate of `zeroOps` permutes basis strings (`Perm.lean`), so the compiled step acts on states by
pulling back along one map `σ` of basis strings (`W3IsPerm`). With `h > 0`,
`σ = xs ∘ lad ∘ cnotP ∘ rev ∘ xs` (`xs`: NOT on the register bits, `rev`: the Toffoli ladder computing the prefix ANDs
into the ancillas, `lad`: its inverse); `σ` is an involution, and on a string `place p` (ancillas `0`) it flips the
target qubit `t` iff the register is `0`, i.e. `σ (place p) = place (f p)` with `f` the frozen step's permutation.
This determines `emb Φ ∘ σ = emb (Φ ∘ f)`, and `M *ᵥ Φ = Φ ∘ f` for the frozen matrix `M`. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

/-! ## Operation lists acting as permutations of basis strings -/

/-- The list `L` acts on states by pulling back along `σ`. -/
def W3IsPerm (O : Option Circuit) (m : ℕ) (L : List Op) (σ : (Fin m → Bool) → (Fin m → Bool)) : Prop :=
  ∀ ψ : QState m, runOps O m L ψ = fun x => ψ (σ x)

section perm

variable {O : Option Circuit} {m : ℕ}

lemma w3_runOps_append (L L' : List Op) (ψ : QState m) :
    runOps O m (L ++ L') ψ = runOps O m L' (runOps O m L ψ) := by
  induction L generalizing ψ with
  | nil => rfl
  | cons op L ih => cases op <;> simp only [List.cons_append, runOps] <;> exact ih _

lemma w3_isPerm_nil : W3IsPerm O m [] id := fun _ => rfl

lemma w3_isPerm_append {L L' : List Op} {σ σ' : (Fin m → Bool) → (Fin m → Bool)} (h : W3IsPerm O m L σ)
    (h' : W3IsPerm O m L' σ') : W3IsPerm O m (L ++ L') (fun x => σ (σ' x)) := by
  intro ψ; rw [w3_runOps_append, h, h']

/-! ## Bits -/

lemma w3_getBit_lt (x : Fin m → Bool) {q : ℕ} (hq : q < m) : getBit x q = x ⟨q, hq⟩ := dif_pos hq

lemma w3_ext {x y : Fin m → Bool} (h : ∀ q, getBit x q = getBit y q) : x = y := by
  funext i; have := h i.val; rwa [w3_getBit_lt _ i.isLt, w3_getBit_lt _ i.isLt] at this

lemma w3_getBit_flipAt (x : Fin m → Bool) (t q : ℕ) (ht : t < m) :
    getBit (flipAt x t) q = (getBit x q ^^ decide (q = t)) := by
  unfold getBit flipAt
  by_cases hq : q < m
  · rw [dif_pos hq, dif_pos hq]; by_cases e : q = t <;> simp [e]
  · rw [dif_neg hq, dif_neg hq]
    have : q ≠ t := by omega
    simp [this]

lemma w3_getBit_flipAt_ne (x : Fin m → Bool) {t q : ℕ} (h : q ≠ t) : getBit (flipAt x t) q = getBit x q := by
  unfold getBit flipAt
  by_cases hq : q < m
  · rw [dif_pos hq, dif_pos hq]; simp [h]
  · rw [dif_neg hq, dif_neg hq]

lemma w3_flipAt_flipAt (x : Fin m → Bool) (t : ℕ) : flipAt (flipAt x t) t = x := by
  funext i; simp only [flipAt]; split_ifs <;> simp

lemma w3_flipAt_comm (x : Fin m → Bool) (s t : ℕ) : flipAt (flipAt x s) t = flipAt (flipAt x t) s := by
  funext i; simp only [flipAt]; split_ifs <;> rfl

/-- CNOT on basis strings. -/
def w3_cnotP (c t : ℕ) (x : Fin m → Bool) : Fin m → Bool := if getBit x c then flipAt x t else x

/-- Toffoli on basis strings. -/
def w3_tofP (c₁ c₂ t : ℕ) (x : Fin m → Bool) : Fin m → Bool :=
  if getBit x c₁ && getBit x c₂ then flipAt x t else x

lemma w3_getBit_cnotP (x : Fin m → Bool) (c t q : ℕ) (ht : t < m) :
    getBit (w3_cnotP c t x) q = (getBit x q ^^ (getBit x c && decide (q = t))) := by
  unfold w3_cnotP
  cases hc : getBit x c
  · simp
  · simp [w3_getBit_flipAt _ _ _ ht]

lemma w3_getBit_tofP (x : Fin m → Bool) (c₁ c₂ t q : ℕ) (ht : t < m) :
    getBit (w3_tofP c₁ c₂ t x) q = (getBit x q ^^ (getBit x c₁ && getBit x c₂ && decide (q = t))) := by
  unfold w3_tofP
  cases hc : (getBit x c₁ && getBit x c₂)
  · simp
  · simp [w3_getBit_flipAt _ _ _ ht]

lemma w3_cnotP_cnotP {c t : ℕ} (ht : t < m) (hct : c ≠ t) (x : Fin m → Bool) :
    w3_cnotP c t (w3_cnotP c t x) = x := by
  apply w3_ext; intro q
  simp only [w3_getBit_cnotP _ _ _ _ ht, hct, decide_false, Bool.and_false, Bool.xor_false]
  cases getBit x q <;> cases getBit x c <;> cases decide (q = t) <;> rfl

lemma w3_tofP_tofP {c₁ c₂ t : ℕ} (ht : t < m) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) (x : Fin m → Bool) :
    w3_tofP c₁ c₂ t (w3_tofP c₁ c₂ t x) = x := by
  apply w3_ext; intro q
  simp only [w3_getBit_tofP _ _ _ _ _ ht, h1, h2, decide_false, Bool.and_false, Bool.xor_false]
  cases getBit x q <;> cases getBit x c₁ <;> cases getBit x c₂ <;> cases decide (q = t) <;> rfl

lemma w3_cnotP_flipAt {c t s : ℕ} (ht : t < m) (hs : s < m) (hsc : s ≠ c) (x : Fin m → Bool) :
    w3_cnotP c t (flipAt x s) = flipAt (w3_cnotP c t x) s := by
  apply w3_ext; intro q
  simp only [w3_getBit_cnotP _ _ _ _ ht, w3_getBit_flipAt _ _ _ hs, Ne.symm hsc, decide_false, Bool.xor_false]
  cases getBit x q <;> cases getBit x c <;> cases decide (q = t) <;> cases decide (q = s) <;> rfl

lemma w3_tofP_flipAt {c₁ c₂ t s : ℕ} (ht : t < m) (hs : s < m) (h1 : s ≠ c₁) (h2 : s ≠ c₂)
    (x : Fin m → Bool) : w3_tofP c₁ c₂ t (flipAt x s) = flipAt (w3_tofP c₁ c₂ t x) s := by
  apply w3_ext; intro q
  simp only [w3_getBit_tofP _ _ _ _ _ ht, w3_getBit_flipAt _ _ _ hs, Ne.symm h1, Ne.symm h2, decide_false,
    Bool.xor_false]
  cases getBit x q <;> cases getBit x c₁ <;> cases getBit x c₂ <;> cases decide (q = t) <;>
    cases decide (q = s) <;> rfl

/-! ## The NOT layer -/

/-- NOT on bits `rq 0, …, rq (n-1)`. -/
def w3_xs (rq : ℕ → ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | 0 => id
  | n + 1 => fun x => w3_xs rq n (flipAt x (rq n))

lemma w3_isPerm_xs (rq : ℕ → ℕ) : ∀ n, (∀ j < n, rq j < m) →
    W3IsPerm O m ((List.range n).map fun j => xop (rq j)) (w3_xs rq n)
  | 0, _ => w3_isPerm_nil
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact (w3_isPerm_append (w3_isPerm_xs rq n fun j hj => h j (by omega)) (xop_apply (rq n) (h n (by omega))) :)

lemma w3_xs_flipAt (rq : ℕ → ℕ) (s : ℕ) : ∀ n (x : Fin m → Bool),
    w3_xs rq n (flipAt x s) = flipAt (w3_xs rq n x) s
  | 0, _ => rfl
  | n + 1, x => by
    show w3_xs rq n (flipAt (flipAt x s) (rq n)) = flipAt (w3_xs rq n (flipAt x (rq n))) s
    rw [w3_flipAt_comm, w3_xs_flipAt rq s n]

lemma w3_xs_xs (rq : ℕ → ℕ) : ∀ n (x : Fin m → Bool), w3_xs rq n (w3_xs rq n x) = x
  | 0, _ => rfl
  | n + 1, x => by
    show w3_xs rq n (flipAt (w3_xs rq n (flipAt x (rq n))) (rq n)) = x
    rw [← w3_xs_flipAt, w3_flipAt_flipAt, w3_xs_xs rq n]

lemma w3_getBit_xs_of_ne (rq : ℕ → ℕ) : ∀ n (x : Fin m → Bool) q, (∀ j < n, q ≠ rq j) →
    getBit (w3_xs rq n x) q = getBit x q
  | 0, _, _, _ => rfl
  | n + 1, x, q, hq => by
    show getBit (w3_xs rq n (flipAt x (rq n))) q = _
    rw [w3_getBit_xs_of_ne rq n _ q (fun j hj => hq j (by omega)), w3_getBit_flipAt_ne _ (hq n (by omega))]

lemma w3_getBit_xs (rq : ℕ → ℕ) : ∀ n, (∀ j < n, rq j < m) → (∀ i < n, ∀ j < n, rq i = rq j → i = j) →
    ∀ (x : Fin m → Bool), ∀ j < n, getBit (w3_xs rq n x) (rq j) = !getBit x (rq j)
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, hlt, hinj, x, j, hj => by
    show getBit (w3_xs rq n (flipAt x (rq n))) (rq j) = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hne : rq j ≠ rq n := fun e => by have := hinj j (by omega) n (by omega) e; omega
      rw [w3_getBit_xs rq n (fun i hi => hlt i (by omega)) (fun i hi l hl => hinj i (by omega) l (by omega)) _ j hj,
        w3_getBit_flipAt_ne _ hne]
    · have hne : ∀ i < j, rq j ≠ rq i := fun i hi e => by have := hinj j (by omega) i (by omega) e; omega
      rw [w3_getBit_xs_of_ne rq j _ _ hne, w3_getBit_flipAt _ _ _ (hlt j (by omega))]
      simp

/-! ## The Toffoli ladder -/

/-- Conditions on the ladder qubits `rq j`, `an j` for `j < n`. -/
structure W3Ok (m : ℕ) (rq an : ℕ → ℕ) (n : ℕ) : Prop where
  rq_lt : ∀ j < n, rq j < m
  an_lt : ∀ j < n, an j < m
  ne : ∀ i < n, ∀ j < n, rq i ≠ an j
  an_inj : ∀ i < n, ∀ j < n, an i = an j → i = j

lemma W3Ok.mono {rq an : ℕ → ℕ} {n : ℕ} (h : W3Ok m rq an (n + 1)) : W3Ok m rq an n where
  rq_lt j hj := h.rq_lt j (by omega)
  an_lt j hj := h.an_lt j (by omega)
  ne i hi j hj := h.ne i (by omega) j (by omega)
  an_inj i hi j hj := h.an_inj i (by omega) j (by omega)

/-- The ladder run forwards (the pull-back map of the reversed `andChain`). -/
def w3_rev (rq an : ℕ → ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | 0 => id
  | 1 => w3_cnotP (rq 0) (an 0)
  | n + 2 => fun x => w3_tofP (rq (n + 1)) (an n) (an (n + 1)) (w3_rev rq an (n + 1) x)

/-- The ladder run backwards (the pull-back map of `andChain`). -/
def w3_lad (rq an : ℕ → ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | 0 => id
  | 1 => w3_cnotP (rq 0) (an 0)
  | n + 2 => fun x => w3_lad rq an (n + 1) (w3_tofP (rq (n + 1)) (an n) (an (n + 1)) x)

lemma w3_isPerm_chain (rq an : ℕ → ℕ) : ∀ n, W3Ok m rq an n →
    W3IsPerm O m (andChain rq an n) (w3_lad rq an n) ∧ W3IsPerm O m (andChain rq an n).reverse (w3_rev rq an n)
  | 0, _ => ⟨w3_isPerm_nil, w3_isPerm_nil⟩
  | 1, h => by
    have hc : W3IsPerm O m [cnot (rq 0) (an 0)] (w3_cnotP (rq 0) (an 0)) :=
      cnot_apply _ _ (h.rq_lt 0 (by omega)) (h.an_lt 0 (by omega)) (h.ne 0 (by omega) 0 (by omega))
    exact ⟨hc, hc⟩
  | n + 2, h => by
    have ih := w3_isPerm_chain rq an (n + 1) h.mono
    have hne : an n ≠ an (n + 1) := fun e => by have := h.an_inj n (by omega) (n + 1) (by omega) e; omega
    have ht : W3IsPerm O m [tof (rq (n + 1)) (an n) (an (n + 1))] (w3_tofP (rq (n + 1)) (an n) (an (n + 1))) :=
      tof_apply _ _ _ (h.rq_lt _ (by omega)) (h.an_lt _ (by omega)) (h.an_lt _ (by omega))
        (h.ne _ (by omega) _ (by omega)) (h.ne _ (by omega) _ (by omega)) hne
    refine ⟨(w3_isPerm_append ih.1 ht :), ?_⟩
    show W3IsPerm O m (andChain rq an (n + 1) ++ [tof (rq (n + 1)) (an n) (an (n + 1))]).reverse _
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact (w3_isPerm_append (L := [_]) ht ih.2 :)

lemma w3_lad_rev (rq an : ℕ → ℕ) : ∀ n, W3Ok m rq an n → ∀ x : Fin m → Bool, w3_lad rq an n (w3_rev rq an n x) = x
  | 0, _, _ => rfl
  | 1, h, x => w3_cnotP_cnotP (h.an_lt 0 (by omega)) (h.ne 0 (by omega) 0 (by omega)) x
  | n + 2, h, x => by
    have hne : an n ≠ an (n + 1) := fun e => by have := h.an_inj n (by omega) (n + 1) (by omega) e; omega
    show w3_lad rq an (n + 1) (w3_tofP (rq (n + 1)) (an n) (an (n + 1))
      (w3_tofP (rq (n + 1)) (an n) (an (n + 1)) (w3_rev rq an (n + 1) x))) = x
    rw [w3_tofP_tofP (h.an_lt _ (by omega)) (h.ne _ (by omega) _ (by omega)) hne, w3_lad_rev rq an (n + 1) h.mono]

lemma w3_rev_lad (rq an : ℕ → ℕ) : ∀ n, W3Ok m rq an n → ∀ x : Fin m → Bool, w3_rev rq an n (w3_lad rq an n x) = x
  | 0, _, _ => rfl
  | 1, h, x => w3_cnotP_cnotP (h.an_lt 0 (by omega)) (h.ne 0 (by omega) 0 (by omega)) x
  | n + 2, h, x => by
    have hne : an n ≠ an (n + 1) := fun e => by have := h.an_inj n (by omega) (n + 1) (by omega) e; omega
    show w3_tofP (rq (n + 1)) (an n) (an (n + 1))
      (w3_rev rq an (n + 1) (w3_lad rq an (n + 1) (w3_tofP (rq (n + 1)) (an n) (an (n + 1)) x))) = x
    rw [w3_rev_lad rq an (n + 1) h.mono, w3_tofP_tofP (h.an_lt _ (by omega)) (h.ne _ (by omega) _ (by omega)) hne]

lemma w3_rev_flipAt (rq an : ℕ → ℕ) (s : ℕ) (hs : s < m) : ∀ n, W3Ok m rq an n →
    (∀ j < n, s ≠ rq j ∧ s ≠ an j) → ∀ x : Fin m → Bool, w3_rev rq an n (flipAt x s) = flipAt (w3_rev rq an n x) s
  | 0, _, _, _ => rfl
  | 1, h, hs', x => w3_cnotP_flipAt (h.an_lt 0 (by omega)) hs (hs' 0 (by omega)).1 x
  | n + 2, h, hs', x => by
    show w3_tofP (rq (n + 1)) (an n) (an (n + 1)) (w3_rev rq an (n + 1) (flipAt x s)) =
      flipAt (w3_tofP (rq (n + 1)) (an n) (an (n + 1)) (w3_rev rq an (n + 1) x)) s
    rw [w3_rev_flipAt rq an s hs (n + 1) h.mono (fun j hj => hs' j (by omega)),
      w3_tofP_flipAt (h.an_lt _ (by omega)) hs (hs' (n + 1) (by omega)).1 (hs' n (by omega)).2]

lemma w3_getBit_rev_of_ne (rq an : ℕ → ℕ) : ∀ n, W3Ok m rq an n → ∀ (x : Fin m → Bool) q, (∀ j < n, q ≠ an j) →
    getBit (w3_rev rq an n x) q = getBit x q
  | 0, _, _, _, _ => rfl
  | 1, hok, x, q, hq => by
    show getBit (w3_cnotP (rq 0) (an 0) x) q = _
    rw [w3_getBit_cnotP _ _ _ _ (hok.an_lt 0 (by omega))]
    simp [hq 0 (by omega)]
  | n + 2, hok, x, q, hq => by
    show getBit (w3_tofP (rq (n + 1)) (an n) (an (n + 1)) (w3_rev rq an (n + 1) x)) q = _
    rw [w3_getBit_tofP _ _ _ _ _ (hok.an_lt (n + 1) (by omega)),
      w3_getBit_rev_of_ne rq an (n + 1) hok.mono x q (fun j hj => hq j (by omega))]
    simp [hq (n + 1) (by omega)]

/-- `f 0 && … && f (n-1)`. -/
def w3_all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => w3_all f n && f n

lemma w3_all_iff (f : ℕ → Bool) : ∀ n, w3_all f n = true ↔ ∀ j < n, f j = true
  | 0 => by simp [w3_all]
  | n + 1 => by
    rw [w3_all, Bool.and_eq_true, w3_all_iff f n]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

lemma w3_getBit_rev_last (rq an : ℕ → ℕ) : ∀ n, W3Ok m rq an (n + 1) → ∀ x : Fin m → Bool,
    (∀ j < n + 1, getBit x (an j) = false) →
    getBit (w3_rev rq an (n + 1) x) (an n) = w3_all (fun j => getBit x (rq j)) (n + 1)
  | 0, hok, x, hx => by
    show getBit (w3_cnotP (rq 0) (an 0) x) (an 0) = _
    rw [w3_getBit_cnotP _ _ _ _ (hok.an_lt 0 (by omega)), hx 0 (by omega)]
    simp [w3_all]
  | n + 1, hok, x, hx => by
    show getBit (w3_tofP (rq (n + 1)) (an n) (an (n + 1)) (w3_rev rq an (n + 1) x)) (an (n + 1)) = _
    have hne : ∀ j < n + 1, an (n + 1) ≠ an j := fun j hj e => by
      have := hok.an_inj _ (by omega) _ (by omega) e; omega
    have hrne : ∀ j < n + 1, rq (n + 1) ≠ an j := fun j hj => hok.ne _ (by omega) _ (by omega)
    rw [w3_getBit_tofP _ _ _ _ _ (hok.an_lt (n + 1) (by omega)),
      w3_getBit_rev_of_ne rq an (n + 1) hok.mono x _ hne, w3_getBit_rev_of_ne rq an (n + 1) hok.mono x _ hrne,
      w3_getBit_rev_last rq an n hok.mono x (fun j hj => hx j (by omega)), hx (n + 1) (by omega)]
    show _ = (w3_all (fun j => getBit x (rq j)) (n + 1) && getBit x (rq (n + 1)))
    cases w3_all (fun j => getBit x (rq j)) (n + 1) <;> cases getBit x (rq (n + 1)) <;> simp

/-! ## The zero test on basis strings -/

/-- The pull-back map of `zeroOps (n+1)`. -/
def w3_zσ (rq an : ℕ → ℕ) (t n : ℕ) (x : Fin m → Bool) : Fin m → Bool :=
  w3_xs rq (n + 1) (w3_lad rq an (n + 1) (w3_cnotP (an n) t (w3_rev rq an (n + 1) (w3_xs rq (n + 1) x))))

lemma w3_isPerm_zeroOps (rq an : ℕ → ℕ) (t n : ℕ) (hok : W3Ok m rq an (n + 1)) (ht : t < m)
    (hta : ∀ j < n + 1, t ≠ an j) :
    W3IsPerm O m (zeroOps (n + 1) rq an t) (w3_zσ rq an t n) := by
  rw [zeroOps, if_neg (Nat.succ_ne_zero n)]
  simp only [Nat.add_sub_cancel]
  have hxs := w3_isPerm_xs (O := O) rq (n + 1) hok.rq_lt
  have hch := w3_isPerm_chain (O := O) rq an (n + 1) hok
  have hc : W3IsPerm O m [cnot (an n) t] (w3_cnotP (an n) t) :=
    cnot_apply _ _ (hok.an_lt n (by omega)) ht (Ne.symm (hta n (by omega)))
  exact (w3_isPerm_append (w3_isPerm_append (w3_isPerm_append (w3_isPerm_append hxs hch.1) hc) hch.2) hxs :)

lemma w3_zσ_zσ (rq an : ℕ → ℕ) (t n : ℕ) (hok : W3Ok m rq an (n + 1)) (ht : t < m)
    (hta : ∀ j < n + 1, t ≠ an j) (x : Fin m → Bool) : w3_zσ rq an t n (w3_zσ rq an t n x) = x := by
  unfold w3_zσ
  rw [w3_xs_xs, w3_rev_lad rq an _ hok, w3_cnotP_cnotP ht (Ne.symm (hta n (by omega))), w3_lad_rev rq an _ hok,
    w3_xs_xs]

lemma w3_zσ_val (rq an : ℕ → ℕ) (t n : ℕ) (hok : W3Ok m rq an (n + 1)) (ht : t < m)
    (htr : ∀ j < n + 1, t ≠ rq j) (hta : ∀ j < n + 1, t ≠ an j) (x : Fin m → Bool)
    (hx : ∀ j < n + 1, getBit x (an j) = false) :
    w3_zσ rq an t n x = if w3_all (fun j => getBit (w3_xs rq (n + 1) x) (rq j)) (n + 1) then flipAt x t else x := by
  have hy : ∀ j < n + 1, getBit (w3_xs rq (n + 1) x) (an j) = false := fun j hj => by
    rw [w3_getBit_xs_of_ne rq (n + 1) x _ (fun i hi => Ne.symm (hok.ne i hi j hj))]; exact hx j hj
  have hc := w3_getBit_rev_last rq an n hok _ hy
  unfold w3_zσ w3_cnotP
  rw [hc]
  split
  · rw [← w3_rev_flipAt rq an t ht _ hok (fun j hj => ⟨htr j hj, hta j hj⟩), w3_lad_rev rq an _ hok, w3_xs_flipAt,
      w3_xs_xs]
  · rw [w3_lad_rev rq an _ hok, w3_xs_xs]

end perm

/-! ## The layout -/

section layout

variable {a o h w r : ℕ}

lemma w3_place_lt (p : BitVec w × (Fin r → BitVec h)) (i : Fin (width a o h w r)) (hi : i.val < w) :
    place a o p i = p.1.getLsbD i.val := by
  unfold place; rw [if_pos hi]

lemma w3_place_regQ (p : BitVec w × (Fin r → BitVec h)) (k : Fin r) {j : ℕ} (hj : j < h)
    (i : Fin (width a o h w r)) (hi : i.val = regQ a o h w k.val j) : place a o p i = (p.2 k).getLsbD j := by
  have hN : 0 < a + o + h := by omega
  have hkN : (k.val + 1) * (a + o + h) ≤ r * (a + o + h) := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.succ_mul] at hkN
  have hsub : i.val - w = (a + o + h) * k.val + (a + o + j) := by
    rw [hi]; unfold regQ slot; rw [Nat.mul_comm (a + o + h) k.val]; omega
  have hdiv : (i.val - w) / (a + o + h) = k.val := by
    rw [hsub, Nat.mul_add_div hN, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (i.val - w) % (a + o + h) = a + o + j := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hlt : i.val < w + r * (a + o + h) := by
    rw [hi]; unfold regQ slot; omega
  have hw : ¬ i.val < w := by rw [hi]; unfold regQ slot; omega
  have hfin : ∀ (n : ℕ) (hn : n < r), n = k.val → p.2 ⟨n, hn⟩ = p.2 k := by
    rintro n hn rfl; rfl
  unfold place
  rw [if_neg hw, dif_pos (by rw [hdiv]; exact k.isLt), if_pos ⟨by omega, hlt⟩, hfin _ _ hdiv, hmod]
  congr 1; omega

lemma w3_place_anc (p : BitVec w × (Fin r → BitVec h)) {j : ℕ} (hj : j < h)
    (i : Fin (width a o h w r)) (hi : i.val = anc a o h w r j) : place a o p i = false := by
  have hN : 0 < a + o + h := by omega
  have hw : ¬ i.val < w := by rw [hi]; unfold anc; omega
  have hk : ¬ (i.val - w) / (a + o + h) < r := by
    rw [Nat.not_lt, Nat.le_div_iff_mul_le hN, hi]; unfold anc; omega
  unfold place; rw [if_neg hw, dif_neg hk]

lemma w3_dec_place (p : BitVec w × (Fin r → BitVec h)) : dec a o h w r (place a o p) = p := by
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    show (BitVec.ofFnLE fun i : Fin w => place a o p ⟨i.val, _⟩).getLsbD i = _
    rw [BitVec.getLsbD_ofFnLE, dif_pos hi, w3_place_lt _ _ hi]
  · funext k; apply BitVec.eq_of_getLsbD_eq; intro j hj
    show (BitVec.ofFnLE fun j : Fin h => place a o p ⟨regQ a o h w k j, _⟩).getLsbD j = _
    rw [BitVec.getLsbD_ofFnLE, dif_pos hj, w3_place_regQ _ k hj _ rfl]

lemma w3_flipAt_place (p : BitVec w × (Fin r → BitVec h)) (t : Fin w) :
    flipAt (place a o p) t.val = place a o (p.1 ^^^ BitVec.twoPow w t.val, p.2) := by
  funext i
  unfold flipAt
  by_cases hi : i.val < w
  · rw [w3_place_lt _ _ hi, w3_place_lt _ _ hi, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
    by_cases ht : i.val = t.val
    · rw [if_pos ht, ht]; simp [t.isLt]
    · rw [if_neg ht]; simp [Ne.symm ht]
  · have : i.val ≠ t.val := by have := t.isLt; omega
    rw [if_neg this]; unfold place; rw [if_neg hi, if_neg hi]

/-- The frozen zero test as a map of template basis states. -/
def w3_f (k : Fin r) (t : Fin w) (p : BitVec w × (Fin r → BitVec h)) : BitVec w × (Fin r → BitVec h) :=
  (if p.2 k = 0 then p.1 ^^^ BitVec.twoPow w t.val else p.1, p.2)

lemma w3_f_f (k : Fin r) (t : Fin w) (p : BitVec w × (Fin r → BitVec h)) : w3_f k t (w3_f k t p) = p := by
  unfold w3_f
  dsimp only
  by_cases h0 : p.2 k = 0
  · rw [if_pos h0, if_pos h0, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · rw [if_neg h0, if_neg h0]

lemma w3_emb_perm (P : (Fin (width a o h w r) → Bool) → (Fin (width a o h w r) → Bool))
    (f : BitVec w × (Fin r → BitVec h) → BitVec w × (Fin r → BitVec h)) (hinv : ∀ x, P (P x) = x)
    (hpl : ∀ p, P (place a o p) = place a o (f p)) (Φ : BitVec w × (Fin r → BitVec h) → ℂ) :
    (fun x => emb a o Φ (P x)) = emb a o (fun p => Φ (f p)) := by
  funext x
  unfold emb
  by_cases hx : x = place a o (dec a o h w r x)
  · rw [if_pos hx]
    have hPx : P x = place a o (f (dec a o h w r x)) := (congrArg P hx).trans (hpl _)
    rw [hPx, w3_dec_place, if_pos rfl]
  · rw [if_neg hx, if_neg]
    intro hPx
    apply hx
    have hxe : x = place a o (f (dec a o h w r (P x))) :=
      ((hinv x).symm.trans (congrArg P hPx)).trans (hpl _)
    rw [hxe, w3_dec_place]

lemma w3_zero_perm (O : Option Circuit) (k : Fin r) (t : Fin w) :
    ∃ P : (Fin (width a o h w r) → Bool) → (Fin (width a o h w r) → Bool),
      W3IsPerm O (width a o h w r) (compileStep a o h w r (.zero k t)) P ∧ (∀ x, P (P x) = x) ∧
      ∀ p, P (place a o p) = place a o (w3_f k t p) := by
  have htw : t.val < width a o h w r := by have := t.isLt; unfold width; omega
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · refine ⟨fun x => flipAt x t.val, ?_, fun x => w3_flipAt_flipAt x _, fun p => ?_⟩
    · show W3IsPerm O _ (zeroOps 0 _ _ _) _
      rw [zeroOps, if_pos rfl]
      exact xop_apply _ htw
    · have h0 : p.2 k = 0 := BitVec.eq_of_getLsbD_eq (fun i hi => absurd hi (Nat.not_lt_zero _))
      unfold w3_f; rw [if_pos h0]
      exact w3_flipAt_place p t
  · obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
    have hkN : (k.val + 1) * (a + o + (n + 1)) ≤ r * (a + o + (n + 1)) := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.succ_mul] at hkN
    have hok : W3Ok (width a o (n + 1) w r) (regQ a o (n + 1) w k.val) (anc a o (n + 1) w r) (n + 1) := by
      constructor
      · intro j hj; exact regQ_lt k.isLt hj
      · intro j hj; unfold anc width; omega
      · intro i hi j hj; unfold regQ slot anc; omega
      · intro i _ j _ e; unfold anc at e; omega
    have hrq : ∀ i < n + 1, ∀ j < n + 1, regQ a o (n + 1) w k.val i = regQ a o (n + 1) w k.val j → i = j := by
      intro i _ j _ e; unfold regQ slot at e; omega
    have htr : ∀ j < n + 1, t.val ≠ regQ a o (n + 1) w k.val j := by
      intro j _; have := t.isLt; unfold regQ slot; omega
    have hta : ∀ j < n + 1, t.val ≠ anc a o (n + 1) w r j := by
      intro j _; have := t.isLt; unfold anc; omega
    refine ⟨w3_zσ (regQ a o (n + 1) w k.val) (anc a o (n + 1) w r) t.val n,
      w3_isPerm_zeroOps _ _ _ _ hok htw hta, w3_zσ_zσ _ _ _ _ hok htw hta, fun p => ?_⟩
    have hx : ∀ j < n + 1, getBit (place a o p) (anc a o (n + 1) w r j) = false := fun j hj => by
      rw [w3_getBit_lt _ (hok.an_lt j hj), w3_place_anc p hj _ rfl]
    rw [w3_zσ_val _ _ _ _ hok htw htr hta _ hx]
    have hcond : w3_all (fun j => getBit (w3_xs (regQ a o (n + 1) w k.val) (n + 1) (place a o p))
        (regQ a o (n + 1) w k.val j)) (n + 1) = true ↔ p.2 k = 0 := by
      rw [w3_all_iff]
      constructor
      · intro hall
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        have := hall j hj
        rw [w3_getBit_xs _ _ hok.rq_lt hrq _ j hj, w3_getBit_lt _ (hok.rq_lt j hj),
          w3_place_regQ p k hj _ rfl] at this
        simpa using this
      · intro h0 j hj
        rw [w3_getBit_xs _ _ hok.rq_lt hrq _ j hj, w3_getBit_lt _ (hok.rq_lt j hj), w3_place_regQ p k hj _ rfl, h0]
        simp
    unfold w3_f
    by_cases h0 : p.2 k = 0
    · rw [if_pos (hcond.2 h0), if_pos h0]; exact w3_flipAt_place p t
    · rw [if_neg (fun hc => h0 (hcond.1 hc)), if_neg h0]

end layout

lemma w3_zero_matrix {w r : ℕ} (C : QuantumCircuit G) (k : Fin r) (t : Fin w)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    (Template.Step.zero (G := G) k t).matrix C *ᵥ Φ = fun p => Φ (w3_f k t p) := by
  have hM : ∀ p q, (Template.Step.zero (G := G) k t).matrix C p q = if p = w3_f k t q then 1 else 0 :=
    fun _ _ => rfl
  funext p
  simp only [Matrix.mulVec, dotProduct, hM]
  rw [Finset.sum_eq_single (w3_f k t p)]
  · rw [w3_f_f, if_pos rfl, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro e; apply hb; rw [e, w3_f_f]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem zero_step (a o w r : ℕ) (C : QuantumCircuit G) (O : Option Circuit) (k : Fin r) (t : Fin w)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    runOps O (width a o C.otherQubits w r) (compileStep a o C.otherQubits w r (.zero k t)) (emb a o Φ) =
      emb a o ((Template.Step.zero (G := G) k t).matrix C *ᵥ Φ) := by
  obtain ⟨P, hP, hinv, hpl⟩ := w3_zero_perm (a := a) (o := o) (h := C.otherQubits) O k t
  rw [hP, w3_zero_matrix]
  exact w3_emb_perm P (w3_f k t) hinv hpl Φ

end QA

end

#print axioms QA.zero_step
