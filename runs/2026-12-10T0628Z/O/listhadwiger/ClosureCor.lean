import Mathlib
import Readings.ListHadwiger
import ComparatorChallenges.ListHadwiger
import Closure.ListHadwiger

/-! # Target O, family O42 (linear list Hadwiger): Corollary 1.2 closures (run 2026-12-10T0628Z).
Frozen statement taken with `type_of%`, never retyped. Core fact: χ(G) ≤ ℓ(G), by giving every vertex the same
list of `k` colors (`Finset.range k` over `ℕ` for readers A and C, `Finset.univ : Finset (Fin k)` for reader B),
so a list coloring is a proper `k`-coloring. Each reader's `ℓ` is shown to be a genuine minimum (never junk) via
`TargetO.ListHadwiger.choosable_card` (Hall). Reader A needs the frozen theorem (an existential); readers B and C
are implications from a list bound and need no frozen statement. -/

namespace TargetO.ListHadwigerCor

open OAI.LinearListHadwiger TargetO.ListHadwiger

/-- A proper coloring by naturals below `k` gives a proper `k`-coloring. -/
theorem colorable_of_nat {V : Type} (G : SimpleGraph V) (k : ℕ) (c : V → ℕ)
    (hc : ∀ v, c v ∈ Finset.range k) (hp : ∀ u v, G.Adj u v → c u ≠ c v) : G.Colorable k :=
  ⟨SimpleGraph.Coloring.mk (fun v => (⟨c v, Finset.mem_range.1 (hc v)⟩ : Fin k))
    (fun {u v} huv h => hp u v huv (congrArg Fin.val h))⟩

/-! Reader A: χ ≤ ℓ for A's own `chromatic` and `listChromatic`. -/

theorem A_chromatic_le_list {V : Type} [Fintype V] (G : SimpleGraph V) :
    ReaderA.chromatic G ≤ ReaderA.listChromatic G := by
  classical
  unfold ReaderA.chromatic
  apply Nat.find_min'
  have hs : ReaderA.ListColorableWith G (ReaderA.listChromatic G) := by
    unfold ReaderA.listChromatic
    exact Nat.find_spec (⟨Fintype.card V, ReaderA.listColorableWith_card G⟩ :
      ∃ k, ReaderA.ListColorableWith G k)
  obtain ⟨c, hc, hp⟩ := hs (fun _ => Finset.range (ReaderA.listChromatic G)) (fun _ => by simp)
  exact colorable_of_nat G _ c hc hp

theorem closure_A_cor_1_2 (H : type_of% @main_theorem) : type_of% @ReaderA.reading_cor_1_2 := by
  obtain ⟨C, hC, hb⟩ := A_thm H
  exact ⟨C, hC, hb, fun W _ _ G => (A_chromatic_le_list G).trans (hb W G)⟩

/-! Reader B: any `ℓ` with `IsListChromaticNumber` exists and bounds χ. -/

theorem B_listColorable_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    ReaderB.ListColorable G (Fintype.card V) := by
  intro κ L hL
  obtain ⟨c, hc, hp⟩ := choosable_card G κ L hL
  exact ⟨c, hc, fun u v huv => hp huv⟩

theorem B_exists_list {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ ℓ, ReaderB.IsListChromaticNumber G ℓ := by
  classical
  have hex : ∃ k, ReaderB.ListColorable G k := ⟨_, B_listColorable_card G⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩

theorem B_chromatic_le {V : Type} (G : SimpleGraph V) (ℓ : ℕ) (hℓ : ReaderB.IsListChromaticNumber G ℓ) :
    G.chromaticNumber ≤ (ℓ : ℕ∞) := by
  obtain ⟨c, -, hp⟩ := hℓ.1 (Fin ℓ) (fun _ => Finset.univ) (fun _ => by simp)
  exact SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hp u v huv)⟩

theorem closure_B_cor_1_2 : type_of% @ReaderB.reading_cor_1_2 := by
  intro C _ hb V _ _ G h hh
  obtain ⟨ℓ, hℓ⟩ := B_exists_list G
  exact (B_chromatic_le G ℓ hℓ).trans (by exact_mod_cast hb V G ℓ h hℓ hh)

/-! Reader C: `ReaderC.listChromatic` (an `sInf`) is attained and bounds χ. -/

theorem C_chromatic_le_list {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (ReaderC.listChromatic G : ℕ∞) := by
  have hne : ∃ k, ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) → ReaderC.IsLColorable G L := by
    refine ⟨Fintype.card V, fun L hL => ?_⟩
    obtain ⟨c, hc, hp⟩ := choosable_card G ℕ L hL
    exact ⟨c, hc, fun u v huv => hp huv⟩
  have hs : ReaderC.listChromatic G ∈
      {k : ℕ | ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) → ReaderC.IsLColorable G L} :=
    Nat.sInf_mem hne
  obtain ⟨c, hc, hp⟩ := hs (fun _ => Finset.range (ReaderC.listChromatic G)) (fun _ => by simp)
  exact (colorable_of_nat G _ c hc hp).chromaticNumber_le

theorem closure_C_cor_1_2 : type_of% @ReaderC.reading_cor_1_2 := by
  intro C hb V _ _ G
  exact (C_chromatic_le_list G).trans (by exact_mod_cast hb V G)

end TargetO.ListHadwigerCor

#print axioms TargetO.ListHadwigerCor.closure_A_cor_1_2
#print axioms TargetO.ListHadwigerCor.closure_B_cor_1_2
#print axioms TargetO.ListHadwigerCor.closure_C_cor_1_2
