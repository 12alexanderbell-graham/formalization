import Readings.SingleFold

/-!
# O24: the Corollary (undecidability under an at-most-one-solution promise) from Theorem 1.1 (run 2026-12-18T0627Z)

General tool: a single-fold Diophantine representation of a non-computable r.e. set gives an undecidable promise
problem, for any term-list encoding of polynomials whose decoder is `L ↦ (L.map τ).sum`.

The set is `K = {a : Fin 1 → ℕ | Nat.Partrec.Code.eval (ofNat (a 0)) 0 halts}` (Mathlib's halting problem, r.e. and
not computable). From `P` representing `K` single-fold, `F_ℓ = P(W₀ ↦ W_last)² + (W_last − ℓ)²` has a zero iff
`ℓ ∈ K` and at most one zero, total degree `≤ 2 deg P + 2`; its term list is a fixed list for `P(…)² + W_last²` followed
by `ℓ` copies of `(W_last, −2)` and `ℓ²` copies of `(1, 1)` (primitive recursive in `ℓ`). A decider for the promise
problem would decide `K`.
-/

namespace SingleFoldCor

open MvPolynomial Nat.Partrec

/-! ## The halting set on `Fin 1 → ℕ` -/

/-- The halting set, indexed by `Fin 1 → ℕ`. -/
def K : Set (Fin 1 → ℕ) := {a | (Code.eval (Denumerable.ofNat Code (a 0)) 0).Dom}

theorem prim_app0 : Primrec (fun a : Fin 1 → ℕ => a 0) :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1))).of_eq fun _ => rfl

theorem comp_ofNat : Computable (fun a : Fin 1 → ℕ => Denumerable.ofNat Code (a 0)) :=
  (Primrec.ofNat Code).to_comp.comp prim_app0.to_comp

theorem K_re : REPred (fun a : Fin 1 → ℕ => a ∈ K) := by
  have h := ComputablePred.halting_problem_re 0
  unfold REPred at h ⊢
  exact h.comp comp_ofNat

theorem K_not_computable : ¬ ComputablePred (fun a : Fin 1 → ℕ => a ∈ K) := by
  intro h
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, hp⟩ := ComputablePred.computable_iff.1 h
  refine ComputablePred.computable_iff.2 ⟨fun c => f (fun _ => Encodable.encode c), ?_, ?_⟩
  · have he : Computable (fun c : Code => (fun _ : Fin 1 => Encodable.encode c)) := by
      have : Primrec (fun c : Code => (fun _ : Fin 1 => Encodable.encode c)) :=
        Primrec.fin_curry.2 ((Primrec.encode.comp Primrec.fst).to₂)
      exact this.to_comp
    exact hf.comp he
  · funext c
    have := congrFun hp (fun _ => Encodable.encode c)
    simp only [K, Set.mem_setOf_eq, Denumerable.ofNat_encode] at this
    exact this

/-- A total computable decider reducing `K`. -/
theorem no_total {β : Type*} [Primcodable β] (L : (Fin 1 → ℕ) → β) (hL : Computable L)
    (g : β → Bool) (hg : Computable g) (hs : ∀ a, (g (L a) = true ↔ a ∈ K)) : False := by
  apply K_not_computable
  refine ComputablePred.computable_iff.2 ⟨fun a => g (L a), hg.comp hL, ?_⟩
  funext a
  exact propext (hs a).symm

/-- A partial computable decider, halting on the reduction's outputs, reducing `K`. -/
theorem no_partial {β : Type*} [Primcodable β] (L : (Fin 1 → ℕ) → β) (hL : Computable L)
    (g : β →. Bool) (hg : Partrec g) (hs : ∀ a, ∃ b ∈ g (L a), (b = true ↔ a ∈ K)) : False := by
  have hdom : ∀ a, (g (L a)).Dom := fun a => by
    obtain ⟨b, hb, _⟩ := hs a; exact Part.dom_iff_mem.2 ⟨b, hb⟩
  have hc : Computable fun a => (g (L a)).get (hdom a) :=
    (hg.comp hL).of_eq fun a => (Part.some_get (hdom a)).symm
  refine no_total (fun a => a) Computable.id (fun a => (g (L a)).get (hdom a)) hc (fun a => ?_)
  obtain ⟨b, hb, hb'⟩ := hs a
  rw [Part.get_eq_of_mem hb]
  exact hb'

/-! ## The promise polynomial -/

variable {m : ℕ}

/-- `P` with the parameter `A₁` renamed to the new last variable. -/
noncomputable def P' (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  rename (Sum.elim (fun _ => Fin.last m) Fin.castSucc) P

/-- The fixed part `P'² + W_last²`. -/
noncomputable def Q (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) : MvPolynomial (Fin (m + 1)) ℤ :=
  P' P ^ 2 + X (Fin.last m) ^ 2

/-- `F_ℓ = P'² + (W_last − ℓ)²`, written as the decoder produces it. -/
noncomputable def F (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (ℓ : ℕ) : MvPolynomial (Fin (m + 1)) ℤ :=
  Q P + ℓ • (C (-2) * X (Fin.last m)) + (ℓ * ℓ) • (1 : MvPolynomial (Fin (m + 1)) ℤ)

/-- The readers' evaluation of `P` at `(a, w)`. -/
noncomputable def ev (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : Fin 1 → ℕ) (w : Fin m → ℕ) : ℤ :=
  eval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P

theorem eval_F (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (ℓ : ℕ) (w : Fin (m + 1) → ℕ) :
    eval (fun j => (w j : ℤ)) (F P ℓ) =
      ev P (fun _ => w (Fin.last m)) (fun j => w (Fin.castSucc j)) ^ 2 +
        ((w (Fin.last m) : ℤ) - ℓ) ^ 2 := by
  have h1 : eval (fun j => (w j : ℤ)) (P' P) = ev P (fun _ => w (Fin.last m)) (fun j => w (Fin.castSucc j)) := by
    have e : ((fun j => (w j : ℤ)) ∘ Sum.elim (fun (_ : Fin 1) => Fin.last m) Fin.castSucc) =
        Sum.elim (fun (_ : Fin 1) => (w (Fin.last m) : ℤ)) (fun j : Fin m => (w (Fin.castSucc j) : ℤ)) := by
      funext i; cases i <;> rfl
    rw [P', eval_rename, ev, e]
  simp only [F, Q, map_add, map_pow, map_mul, eval_C, eval_X, map_one, h1, nsmul_eq_mul, map_natCast]
  push_cast
  ring

theorem eval_F_eq_zero {P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ} {ℓ : ℕ} {w : Fin (m + 1) → ℕ} :
    eval (fun j => (w j : ℤ)) (F P ℓ) = 0 ↔
      w (Fin.last m) = ℓ ∧ ev P (fun _ => ℓ) (fun j => w (Fin.castSucc j)) = 0 := by
  rw [eval_F]
  constructor
  · intro h
    have ha := sq_nonneg (ev P (fun _ => w (Fin.last m)) (fun j => w (Fin.castSucc j)))
    have hb := sq_nonneg ((w (Fin.last m) : ℤ) - ℓ)
    have h1 : ev P (fun _ => w (Fin.last m)) (fun j => w (Fin.castSucc j)) ^ 2 = 0 := by linarith
    have h2 : ((w (Fin.last m) : ℤ) - ℓ) ^ 2 = 0 := by linarith
    have hw : w (Fin.last m) = ℓ := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      omega
    refine ⟨hw, ?_⟩
    rw [← hw]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  · rintro ⟨hw, h⟩
    rw [hw, h]
    ring

theorem totalDegree_F_le (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (ℓ : ℕ) :
    (F P ℓ).totalDegree ≤ 2 * P.totalDegree + 2 := by
  have hP' : (P' P).totalDegree ≤ P.totalDegree := totalDegree_rename_le _ _
  have hX : (X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℤ).totalDegree = 1 := totalDegree_X _
  have h1 : (P' P ^ 2).totalDegree ≤ 2 * P.totalDegree :=
    (totalDegree_pow _ _).trans (by omega)
  have h2 : ((X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℤ) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by omega)
  have hQ : (Q P).totalDegree ≤ 2 * P.totalDegree + 2 :=
    (totalDegree_add _ _).trans (max_le (h1.trans (by omega)) (h2.trans (by omega)))
  have hsmul : ∀ (k : ℕ) (p : MvPolynomial (Fin (m + 1)) ℤ), (k • p).totalDegree ≤ p.totalDegree := by
    intro k p
    rw [nsmul_eq_mul, ← map_natCast C]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
  have h3 : (C (-2) * X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℤ).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, hX])
  have h4 : (1 : MvPolynomial (Fin (m + 1)) ℤ).totalDegree = 0 := totalDegree_one
  unfold F
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hQ ?_)) ?_)
  · exact (hsmul _ _).trans (h3.trans (by omega))
  · exact (hsmul _ _).trans (by omega)

/-- The zeros of `F_ℓ`: exist iff `ℓ ∈ K` (as `fun _ => ℓ`), and at most one. -/
theorem zeros_F {P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ}
    (hiff : ∀ a, a ∈ K ↔ ∃ w, ev P a w = 0)
    (huniq : ∀ a w v, ev P a w = 0 → ev P a v = 0 → w = v) (a : Fin 1 → ℕ) :
    ((∃ w : Fin (m + 1) → ℕ, eval (fun j => (w j : ℤ)) (F P (a 0)) = 0) ↔ a ∈ K) ∧
      ∀ w v : Fin (m + 1) → ℕ, eval (fun j => (w j : ℤ)) (F P (a 0)) = 0 →
        eval (fun j => (v j : ℤ)) (F P (a 0)) = 0 → w = v := by
  have ha : (fun _ : Fin 1 => a 0) = a := by funext i; fin_cases i; rfl
  constructor
  · constructor
    · rintro ⟨w, hw⟩
      rw [eval_F_eq_zero, ha] at hw
      exact (hiff a).2 ⟨_, hw.2⟩
    · intro hK
      obtain ⟨w, hw⟩ := (hiff a).1 hK
      refine ⟨Fin.lastCases (a 0) w, ?_⟩
      rw [eval_F_eq_zero, ha]
      refine ⟨by simp, ?_⟩
      simpa using hw
  · intro w v hw hv
    rw [eval_F_eq_zero, ha] at hw hv
    have he := huniq a _ _ hw.2 hv.2
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hw.1, hv.1]
    · exact congrFun he j

/-! ## Term lists -/

theorem iter_cons {T : Type*} (t : T) (k : ℕ) : (List.cons t)^[k] [] = List.replicate k t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]

/-- The reduction's term list. -/
def Lst {T : Type*} (LQ : List T) (t₁ t₂ : T) (ℓ : ℕ) : List T :=
  LQ ++ (List.cons t₁)^[ℓ] [] ++ (List.cons t₂)^[ℓ * ℓ] []

theorem dec_Lst {T : Type*} (τ : T → MvPolynomial (Fin (m + 1)) ℤ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (LQ : List T) (hQ : (LQ.map τ).sum = Q P) (t₁ t₂ : T) (h₁ : τ t₁ = C (-2) * X (Fin.last m))
    (h₂ : τ t₂ = 1) (ℓ : ℕ) : ((Lst LQ t₁ t₂ ℓ).map τ).sum = F P ℓ := by
  simp only [Lst, iter_cons, List.map_append, List.sum_append, List.map_replicate,
    List.sum_replicate, hQ, h₁, h₂, F]

theorem prim_Lst {T : Type*} [Primcodable T] (LQ : List T) (t₁ t₂ : T) :
    Computable (fun a : Fin 1 → ℕ => Lst LQ t₁ t₂ (a 0)) := by
  have hc₁ : Primrec₂ (fun (_ : Fin 1 → ℕ) (l : List T) => t₁ :: l) :=
    (Primrec.list_cons.comp (Primrec.const t₁) Primrec.snd).to₂
  have hc₂ : Primrec₂ (fun (_ : Fin 1 → ℕ) (l : List T) => t₂ :: l) :=
    (Primrec.list_cons.comp (Primrec.const t₂) Primrec.snd).to₂
  have i1 : Primrec (fun a : Fin 1 → ℕ => (List.cons t₁)^[a 0] []) :=
    Primrec.nat_iterate prim_app0 (Primrec.const []) hc₁
  have i2 : Primrec (fun a : Fin 1 → ℕ => (List.cons t₂)^[a 0 * a 0] []) :=
    Primrec.nat_iterate (Primrec.nat_mul.comp prim_app0 prim_app0) (Primrec.const []) hc₂
  exact (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const LQ) i1) i2).to_comp

end SingleFoldCor
