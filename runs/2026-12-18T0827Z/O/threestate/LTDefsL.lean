-- Copy of runs/2026-12-04T2028Z/O/threestateC/LTDefs.lean (run 2026-12-18T0827Z): imports retargeted from the comparator challenge (and its closure modules) to OpenAI's library module OAI.Probability.ThreeState.Main; otherwise verbatim.
import Readings.threestate
import OAI.Probability.ThreeState.Main
import ComparatorChallenges.ThreeStateTreeClauses

/-!
# Reader C's labelled trees as recursive trees (O152 `threestate`, run 2026-12-04T2028Z)

Shared definitions for the proof of `BridgeC_reg` and `BridgeC_poi` (named Props of
`runs/2026-12-03T2228Z/O/threestate/closure/ClosureTC.lean`).

* `LT ℓ`: a full labelled ordered tree of depth at most `ℓ`, every vertex carrying a spin: a spin at depth
  zero; above, a root spin and the ordered list of the children's subtrees.
* `root`, `fg` (forget every spin except those at depth exactly `ℓ`, giving reader B's observation
  `ReaderB.Obs ℓ`), `wt` (the probability of the tree and all its spins given the root spin: offspring
  masses at every vertex of depth below `ℓ`, channel entries on every edge).
* `enc`: the tree as reader C's finite set of (word, spin) pairs; the `j`-th child of the vertex `v` is the
  word `v ++ [j]`, so the subtree of child `j` of the root is the image of its own set under `j :: ·`.
-/

namespace ThreeStateC

/-- Full labelled ordered trees of depth at most `ℓ`. -/
def LT : ℕ → Type
  | 0 => Fin 3
  | ℓ + 1 => Fin 3 × List (LT ℓ)

/-- The root spin. -/
def root : (ℓ : ℕ) → LT ℓ → Fin 3
  | 0, t => t
  | ℓ + 1, t => (show Fin 3 × List (LT ℓ) from t).1

/-- Forget every spin but those at depth exactly `ℓ`: reader B's observation. -/
def fg : (ℓ : ℕ) → LT ℓ → ReaderB.Obs ℓ
  | 0, t => t
  | ℓ + 1, t => (show Fin 3 × List (LT ℓ) from t).2.map (fg ℓ)

/-- The probability of the tree and all its spins, given its root spin. -/
noncomputable def wt (off : ℕ → ℝ) (lam : ℝ) : (ℓ : ℕ) → LT ℓ → ℝ
  | 0, _ => 1
  | ℓ + 1, t => off (show Fin 3 × List (LT ℓ) from t).2.length *
      ((show Fin 3 × List (LT ℓ) from t).2.map
        (fun c => ReaderC.Kchan lam (show Fin 3 × List (LT ℓ) from t).1 (root ℓ c) * wt off lam ℓ c)).prod

/-- Prefix a word with the child index `j`. -/
def pre (j : ℕ) : List ℕ × Fin 3 ↪ List ℕ × Fin 3 :=
  ⟨fun p => (j :: p.1, p.2), by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
    rw [h.1, h.2]⟩

/-- The children's sets, child `j` (counted from `j₀`) prefixed by `j`. -/
def encL {ℓ : ℕ} (e : LT ℓ → Finset (List ℕ × Fin 3)) : ℕ → List (LT ℓ) → Finset (List ℕ × Fin 3)
  | _, [] => ∅
  | j, c :: cs => (e c).map (pre j) ∪ encL e (j + 1) cs

/-- A tree as reader C's finite set of (word, spin) pairs. -/
def enc : (ℓ : ℕ) → LT ℓ → Finset (List ℕ × Fin 3)
  | 0, t => {([], t)}
  | ℓ + 1, t => insert ([], (show Fin 3 × List (LT ℓ) from t).1)
      (encL (enc ℓ) 0 (show Fin 3 × List (LT ℓ) from t).2)

end ThreeStateC
