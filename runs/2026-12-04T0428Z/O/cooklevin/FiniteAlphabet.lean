import Mathlib

/-!
# Finite work alphabets for free (general tool for target O; O105 NP-definition bridge)

Mathlib's `FinTM2` asks only the **input** stack alphabet `Γ k₀` to be finite; the other stack
alphabets are arbitrary types. OpenAI's `Complexity.FinitePolyTime` (frozen in
`ComparatorChallenges/KMedianThreshold.lean`, and the hypothesis of its Cook–Levin construction
`MetricKMedian.PCP.CookLevin`) asks **every** stack alphabet to be finite. The readers' `InNP`
(O105 readers A, B) use bare `TM2ComputableInPolyTime`, so their NP is a priori larger.

It is not: a TM2 program can only ever put on a stack the values of its `push` functions
`σ → Γ k` (finitely many `push` nodes, finite `σ`), plus the input word (on `k₀`, already finite).
This file restricts every stack alphabet to those symbols (plus all of `Γ k₀` and `Γ k₁`) and
proves that the restricted machine makes exactly the same steps.

* `FiniteAlphabet.exists_finite`: every `TM2ComputableInPolyTime ea eb f` with a finite output
  alphabet has a version with **all** stack alphabets finite (same time polynomial).

Not yet written (next step): reader B's `InNP L → L ∈ OAI.MetricKMedian.Complexity.NP`, i.e.
`exists_finite` plus a reindexing of the verifier machine (reader B's `pairEnc x w` is literally
OpenAI's `encodePair (x, w)`, via `Nat.size_eq_bits_len`).

STATUS (run 2026-12-04T0428Z): written, NOT COMPILED. Two compile attempts against the pin
(Lean 4.34.1) timed out: the machine was saturated by other agents' lean processes, and even a
bare `import Mathlib` did not finish in 5 minutes.
-/

open Turing

namespace FiniteAlphabet

section Pushed

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The symbols a statement can push on stack `k`. -/
def pushed (k : K) : TM2.Stmt Γ Λ σ → Set (Γ k)
  | .push k' f q => (if h : k' = k then Set.range (fun s => (h ▸ f s : Γ k)) else ∅) ∪ pushed k q
  | .peek _ _ q => pushed k q
  | .pop _ _ q => pushed k q
  | .load _ q => pushed k q
  | .branch _ q₁ q₂ => pushed k q₁ ∪ pushed k q₂
  | .goto _ => ∅
  | .halt => ∅

theorem pushed_finite [Finite σ] (k : K) (q : TM2.Stmt Γ Λ σ) : (pushed k q).Finite := by
  induction q with
  | push k' f q ih =>
    refine Set.Finite.union ?_ ih
    split_ifs with h
    · subst h; exact Set.finite_range _
    · exact Set.finite_empty
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

theorem mem_pushed_push (k : K) (f : σ → Γ k) (q : TM2.Stmt Γ Λ σ) (s : σ) :
    f s ∈ pushed k (.push k f q) :=
  Or.inl (by rw [dif_pos rfl]; exact ⟨s, rfl⟩)

end Pushed

variable (tm : FinTM2)

/-- The symbols kept on stack `k`. -/
def Good (k : tm.K) (g : tm.Γ k) : Prop :=
  k = tm.k₀ ∨ k = tm.k₁ ∨ ∃ l, g ∈ pushed k (tm.m l)

/-- The restricted alphabets. -/
abbrev Γ' (k : tm.K) : Type := {g : tm.Γ k // Good tm k g}

/-- Translation of a statement whose pushed symbols are all good. -/
def tr : (q : TM2.Stmt tm.Γ tm.Λ tm.σ) → (∀ k, pushed k q ⊆ {g | Good tm k g}) →
    TM2.Stmt (Γ' tm) tm.Λ tm.σ
  | .push k f q, h => .push k (fun s => ⟨f s, h k (mem_pushed_push k f q s)⟩)
      (tr q fun k' => Set.subset_union_right.trans (h k'))
  | .peek k f q, h => .peek k (fun s o => f s (o.map Subtype.val)) (tr q h)
  | .pop k f q, h => .pop k (fun s o => f s (o.map Subtype.val)) (tr q h)
  | .load f q, h => .load f (tr q h)
  | .branch f q₁ q₂, h => .branch f (tr q₁ fun k => Set.subset_union_left.trans (h k))
      (tr q₂ fun k => Set.subset_union_right.trans (h k))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

/-- The machine with restricted alphabets. -/
noncomputable def machine : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := Γ' tm
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  Γk₀Fin := by classical; haveI := tm.Γk₀Fin; infer_instance
  m l := tr tm (tm.m l) fun _ _ hg => Or.inr (Or.inr ⟨l, hg⟩)

/-- Forget the restriction on a stack family. -/
def absStk (S : ∀ k, List (Γ' tm k)) : ∀ k, List (tm.Γ k) := fun k => (S k).map Subtype.val

/-- Forget the restriction on a configuration. -/
def absCfg (c : (machine tm).Cfg) : tm.Cfg := ⟨c.l, c.var, absStk tm c.stk⟩

theorem absStk_update (S : ∀ k, List (Γ' tm k)) (k : tm.K) (L : List (Γ' tm k)) :
    absStk tm (Function.update S k L) = Function.update (absStk tm S) k (L.map Subtype.val) := by
  funext j
  by_cases h : j = k
  · subst h; simp [absStk]
  · simp [absStk, h]

theorem stepAux_abs (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    ∀ (h : ∀ k, pushed k q ⊆ {g | Good tm k g}) (v : tm.σ) (S : ∀ k, List (Γ' tm k)),
      absCfg tm (TM2.stepAux (tr tm q h) v S) = TM2.stepAux q v (absStk tm S) := by
  induction q with
  | push k f q ih =>
    intro h v S
    simp only [tr, TM2.stepAux]
    rw [ih, absStk_update]
    rfl
  | peek k f q ih =>
    intro h v S
    simp only [tr, TM2.stepAux]
    rw [ih]
    simp [absStk, List.head?_map]
  | pop k f q ih =>
    intro h v S
    simp only [tr, TM2.stepAux]
    rw [ih, absStk_update]
    simp [absStk, List.head?_map, List.map_tail]
  | load f q ih =>
    intro h v S
    simp only [tr, TM2.stepAux]
    rw [ih]
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro h v S
    simp only [tr, TM2.stepAux]
    cases f v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto f => intro h v S; rfl
  | halt => intro h v S; rfl

theorem step_abs (c : (machine tm).Cfg) :
    ((machine tm).step c).map (absCfg tm) = tm.step (absCfg tm c) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
    change some (absCfg tm (TM2.stepAux (tr tm (tm.m l) _) v S)) = some (TM2.stepAux (tm.m l) v _)
    rw [stepAux_abs]

theorem iter_abs (n : ℕ) : ∀ c : Option (machine tm).Cfg,
    ((flip bind (machine tm).step)^[n] c).map (absCfg tm) =
      (flip bind tm.step)^[n] (c.map (absCfg tm)) := by
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    cases c with
    | none => rfl
    | some c => exact step_abs tm c

theorem absCfg_injective : Function.Injective (absCfg tm) := by
  rintro ⟨l, v, S⟩ ⟨l', v', S'⟩ h
  simp only [absCfg, TM2.Cfg.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  congr
  funext k
  exact List.map_injective_iff.mpr Subtype.val_injective (congrFun h k)

theorem absCfg_initList (s : List (Γ' tm tm.k₀)) :
    absCfg tm (initList (machine tm) s) = initList tm (s.map Subtype.val) := by
  simp only [absCfg, initList, TM2.Cfg.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [absStk, machine]
  · simp [absStk, machine, h]

theorem absCfg_haltList (s : List (Γ' tm tm.k₁)) :
    absCfg tm (haltList (machine tm) s) = haltList tm (s.map Subtype.val) := by
  simp only [absCfg, haltList, TM2.Cfg.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp [absStk, machine]
  · simp [absStk, machine, h]

theorem finite_Γ' [Finite (tm.Γ tm.k₁)] (k : tm.K) : Finite (Γ' tm k) := by
  by_cases h0 : k = tm.k₀
  · subst h0; haveI := tm.Γk₀Fin; infer_instance
  by_cases h1 : k = tm.k₁
  · subst h1; infer_instance
  have hfin : {g : tm.Γ k | Good tm k g}.Finite := by
    haveI := tm.ΛFin; haveI := tm.σFin
    refine (Set.finite_iUnion fun l => pushed_finite k (tm.m l)).subset ?_
    intro g hg
    rcases hg with hg | hg | ⟨l, hl⟩
    · exact absurd hg h0
    · exact absurd hg h1
    · exact Set.mem_iUnion.mpr ⟨l, hl⟩
  exact hfin.to_subtype

/-- **Every polynomial-time TM2 computation with a finite output alphabet has a version whose
stack alphabets are all finite**, with the same time polynomial. -/
theorem exists_finite {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  haveI : Finite (M.tm.Γ M.tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let iA : Γ' M.tm M.tm.k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (p := Good M.tm M.tm.k₀) fun _ => Or.inl rfl).trans M.inputAlphabet
  let oA : Γ' M.tm M.tm.k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (p := Good M.tm M.tm.k₁) fun _ => Or.inr (Or.inl rfl)).trans
      M.outputAlphabet
  refine ⟨{ tm := machine M.tm, inputAlphabet := iA, outputAlphabet := oA, time := M.time,
            outputsFun := fun a => ?_ }, fun k => finite_Γ' M.tm k⟩
  have hM := M.outputsFun a
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  apply Option.map_injective (absCfg_injective M.tm)
  rw [iter_abs]
  simp only [Option.map_some, Option.map_map]
  change (flip bind M.tm.step)^[hM.steps] (some (absCfg M.tm (initList (machine M.tm) _))) =
    some (absCfg M.tm (haltList (machine M.tm) _))
  rw [absCfg_initList, absCfg_haltList, List.map_map, List.map_map]
  have h1 : (Subtype.val ∘ iA.invFun) = M.inputAlphabet.invFun := rfl
  have h2 : (Subtype.val ∘ oA.invFun) = M.outputAlphabet.invFun := rfl
  rw [h1, h2]
  exact hM.evals_in_steps

end FiniteAlphabet
