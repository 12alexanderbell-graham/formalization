import Machine4.Model
import QLStatement.Base.Model.Turing
import PaperDefs.P04

/-!
# A5 paper 4, machine closures, round 2: translators (stubs, run 2026-12-11T0428Z)

Frozen before the writers start. Reader A's oracle is asked reader A's encoding of the samples
(`ReaderLat4A.encSamples`), and reader A's machine gets reader A's input (`ReaderLat4A.thmInput`); Anthropic's machine
asks `bitsOf` of its samples and reads `bitsOf (x.data, B, d)`. So the chain needs two translators and two composition
lemmas. Translators are deterministic stack machines (`Spec`, the model of `runs/2026-12-10T2028Z/A/eth/closure/
StackMachineG.lean`: a state pops at most one symbol from one stack and pushes constant lists on every stack).

* `ztm_query` (writer Q): a `ZTM` that asks `f s` instead of `s` simulates a `ZTM` run with the oracle `O ∘ f`.
* `ztm_input` (writer I): a `ZTM` on `x` simulates a `ZTM` on `g x`.
* `queryXd` (writer F): a stack machine for `f` with `f (bitsOf S) = encSamples S` (as values `ZMod.val`).
* `inputXd` (writer G): a stack machine for `g` with `g (thmInput … B d) = bitsOf ((n,q,k,m,p,a²), Bᵀ, d)`.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

/-! ## Deterministic stack machines -/

/-- A stack machine over the alphabet `Γ`: in state `q` it pops at most one symbol from the stack `rd q`, then
`δ q o` halts (`none`) or gives the next state and a constant list pushed on every stack. -/
structure Spec (K Q Γ : Type) where
  rd : Q → Option K
  δ : Q → Option Γ → Option (Q × (K → List Γ))

namespace Spec

variable {K Q Γ : Type} [DecidableEq K]

/-- Configurations: running in a state, or halted. -/
inductive Cfg (K Q Γ : Type)
  | run (q : Q) (S : K → List Γ)
  | done (S : K → List Γ)

/-- Pop from the stack the state reads (if any). -/
def popS (M : Spec K Q Γ) (q : Q) (S : K → List Γ) : Option Γ × (K → List Γ) :=
  match M.rd q with
  | none => (none, S)
  | some k => ((S k).head?, Function.update S k (S k).tail)

/-- One step. -/
def step (M : Spec K Q Γ) : Cfg K Q Γ → Option (Cfg K Q Γ)
  | .run q S =>
    some (match M.δ q (popS M q S).1 with
      | none => .done (popS M q S).2
      | some (q', pu) => .run q' (fun k => pu k ++ (popS M q S).2 k))
  | .done _ => none

/-- `t` steps lead from `c` to `c'`. -/
def Runs (M : Spec K Q Γ) (c c' : Cfg K Q Γ) (t : ℕ) : Prop :=
  (flip bind (step M))^[t] (some c) = some c'

/-- Started in `q₀` with the letters of `s` on stack `k₀` (first letter on top) and the other stacks empty, `M` halts
within `a (|s| + 1)^d` steps with the letters of `f s` on stack `k₁`. -/
def Computes (M : Spec K Q Γ) (q₀ : Q) (emb : Bool → Γ) (k₀ k₁ : K) (f : List Bool → List Bool) (a d : ℕ) : Prop :=
  ∀ s : List Bool, ∃ t ≤ a * (s.length + 1) ^ d, ∃ S : K → List Γ,
    M.Runs (.run q₀ (Function.update (fun _ => []) k₀ (s.map emb))) (.done S) t ∧ S k₁ = (f s).map emb

end Spec

/-- The oracle that answers `s` as `O` answers `f s`. -/
def ocomp (O : StatelessOracle) (f : List Bool → List Bool) : StatelessOracle :=
  ⟨fun s => O.prob (f s), fun _ => O.prob_nonneg _, fun _ => O.prob_le_one _⟩

/-! ## The four stubs -/

/-- Writer Q. -/
theorem ztm_query {Γ : Type} [Fintype Γ] (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [Fintype Δ] [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (hemb : Function.Injective emb)
    (k₀ k₁ : K) (f : List Bool → List Bool) (a d : ℕ) (hT : T.Computes q₀ emb k₀ k₁ f a d) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : ZTM Γ') (b : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb (ocomp O f) x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → M'.haltsWithin x (b * (N + 1) ^ (d + 2)) M'.initCfg := by
  sorry

/-- Writer I. -/
theorem ztm_input {Γ : Type} [Fintype Γ] (M : ZTM Γ) {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [Fintype Δ] [DecidableEq Δ] (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (hemb : Function.Injective emb)
    (k₀ k₁ : K) (g : List Bool → List Bool) (a d : ℕ) (hT : T.Computes q₀ emb k₀ k₁ g a d) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : ZTM Γ') (b : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), M'.outProb O x out = M.outProb O (g x) out) ∧
      ∀ N : ℕ, M.haltsWithin (g x) N M.initCfg →
        M'.haltsWithin x (b * (N + x.length + 1) ^ (d + 1)) M'.initCfg := by
  sorry

/-- Writer I (also): the output of a stack machine is at most polynomially long. -/
theorem Spec.computes_length {K Q Δ : Type} [Fintype K] [DecidableEq K] [Fintype Q] [Fintype Δ]
    {T : Spec K Q Δ} {q₀ : Q} {emb : Bool → Δ} (hemb : Function.Injective emb) {k₀ k₁ : K}
    {f : List Bool → List Bool} {a d : ℕ} (hT : T.Computes q₀ emb k₀ k₁ f a d) :
    ∃ c : ℕ, ∀ s : List Bool, (f s).length ≤ c * (s.length + 1) ^ (d + 1) := by
  sorry

/-- Writer F. -/
theorem queryXd : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (f : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ f a d ∧
      ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val)) := by
  sorry

/-- Writer G. -/
theorem inputXd : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ),
        g (thmInput n q k m p a2 B d0) =
          QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (Matrix.of fun i j => B j i : QL.RatMatrix n n), d0) := by
  sorry

end Machine4
