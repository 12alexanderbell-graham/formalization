import Mathlib
import Readings.seymourcor
import ComparatorChallenges.SeymourSecondNeighborhood
import Closure.SeymourWLemmas

/-! # Target O, family O44 (Seymour's second neighbourhood conjecture): closures of the weighted corollary
`cor:weighted-forms` (run 2026-12-10T0828Z). Frozen statement taken with `type_of%`, never retyped.
Each reader's neighbourhoods are identified with the frozen `firstNeighbors`/`secondNeighbors` of its arc relation,
then the general results of `Closure.SeymourWLemmas` apply: (iii) by an integer blow-up of the frozen theorem,
(i) as (iii) with `w(us) = η(s)`, (ii) by strict separation plus (i) on the reversed graph. -/

namespace TargetO.SeymourW

open OAI.SeymourSecondNeighborhood Closure.SeymourW Finset

universe u

/-! ### Reader A -/

lemma A_out1 {V : Type*} [Fintype V] [DecidableEq V] (G : ReaderA.OrientedGraph V) (v : V) :
    ReaderA.out1 G v = firstNeighbors G.adj v := by
  classical
  ext x; simp [ReaderA.out1, mem_first]

lemma A_out2 {V : Type*} [Fintype V] [DecidableEq V] (G : ReaderA.OrientedGraph V) (v : V) :
    ReaderA.out2 G v = secondNeighbors G.adj v := by
  classical
  ext x; simp [ReaderA.out2, ReaderA.out1, mem_second, and_assoc]

lemma A_oriented {V : Type*} (G : ReaderA.OrientedGraph V) : IsOriented G.adj :=
  ⟨G.loopless, fun h => G.no_opposite _ _ h⟩

lemma A_beta_ge {V : Type*} [Fintype V] (G : ReaderA.OrientedGraph V) (w : ReaderA.Arc G → ℝ)
    {v u s : V} (h1 : G.adj v u) (h2 : G.adj u s) :
    ReaderA.wExt G w u s - ReaderA.wExt G w v s ≤ ReaderA.beta G w v s := by
  classical
  have hmem : ReaderA.wExt G w u s - ReaderA.wExt G w v s ∈ ReaderA.betaSet G w v s := by
    unfold ReaderA.betaSet
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, by simp [h1, h2], rfl⟩)
  unfold ReaderA.beta
  exact Finset.le_max' _ _ hmem

theorem closure_A_reading_weighted_i :
    (type_of% @exists_goodVertex.{u}) → (type_of% @ReaderA.reading_weighted_i.{u}) := by
  intro H V _ _ G η hη
  classical
  obtain ⟨v, hv⟩ := vertex_weighted H G.adj (A_oriented G) η hη
  refine ⟨v, ?_⟩
  unfold ReaderA.wt
  rw [A_out1, A_out2]; exact hv

theorem closure_A_reading_weighted_ii :
    (type_of% @exists_goodVertex.{u}) → (type_of% @ReaderA.reading_weighted_ii.{u}) := by
  intro H V _ _ G
  classical
  obtain ⟨η, h0, h1, hv⟩ := vertex_weighted_dist H G.adj (A_oriented G)
  refine ⟨η, h0, h1, fun v => ?_⟩
  unfold ReaderA.wt
  rw [A_out1, A_out2]; exact hv v

theorem closure_A_reading_weighted_iii :
    (type_of% @exists_goodVertex.{u}) → (type_of% @ReaderA.reading_weighted_iii.{u}) := by
  intro H V _ _ G w hw
  classical
  obtain ⟨v, hv⟩ := arc_weighted H G.adj (A_oriented G) (ReaderA.wExt G w)
    (fun u s => by unfold ReaderA.wExt; split_ifs; exacts [hw _, le_rfl])
    (fun u s h => by simp [ReaderA.wExt, h])
    (ReaderA.beta G w)
    (fun v s => by
      unfold ReaderA.beta
      exact Finset.le_max' _ _ (by simp [ReaderA.betaSet]))
    (fun v u s h1 h2 => A_beta_ge G w h1 h2)
  refine ⟨v, ?_⟩
  rw [A_out1]; exact hv

/-! ### Reader B -/

lemma B_out1 {V : Type} [Fintype V] [DecidableEq V] (D : ReaderB.Oriented V) (v : V) :
    ReaderB.N1p D v = firstNeighbors D.adj v := by
  classical
  ext x; simp [ReaderB.N1p, mem_first]

lemma B_out2 {V : Type} [Fintype V] [DecidableEq V] (D : ReaderB.Oriented V) (v : V) :
    ReaderB.N2p D v = secondNeighbors D.adj v := by
  classical
  ext x; simp [ReaderB.N2p, ReaderB.N1p, mem_second, and_assoc]

lemma B_oriented {V : Type} (D : ReaderB.Oriented V) : IsOriented D.adj :=
  ⟨D.loopless, fun h => D.no_opposite _ _ h⟩

lemma B_beta_ge {V : Type} [Fintype V] (D : ReaderB.Oriented V) (w : V → V → ℝ)
    {v u s : V} (h1 : D.adj v u) (h2 : D.adj u s) :
    ReaderB.wext D w u s - ReaderB.wext D w v s ≤ ReaderB.beta D w v s := by
  classical
  have hu : u ∈ Finset.univ.filter (fun u => D.adj v u ∧ D.adj u s) := by simp [h1, h2]
  have hmem : ReaderB.wext D w u s - ReaderB.wext D w v s ∈ insert (0 : ℝ)
      ((Finset.univ.filter (fun u => D.adj v u ∧ D.adj u s)).image
        (fun u => ReaderB.wext D w u s - ReaderB.wext D w v s)) :=
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, hu, rfl⟩)
  unfold ReaderB.beta
  exact Finset.le_max' _ _ hmem

theorem closure_B_reading_weighted_i :
    (type_of% @exists_goodVertex.{0}) → (type_of% @ReaderB.reading_weighted_i) := by
  intro H V _ D _ η hη
  classical
  obtain ⟨v, hv⟩ := vertex_weighted H D.adj (B_oriented D) η hη
  refine ⟨v, ?_⟩
  unfold ReaderB.wsum
  rw [B_out1, B_out2]; exact hv

theorem closure_B_reading_weighted_ii :
    (type_of% @exists_goodVertex.{0}) → (type_of% @ReaderB.reading_weighted_ii) := by
  intro H V _ D _
  classical
  obtain ⟨η, h0, h1, hv⟩ := vertex_weighted_dist H D.adj (B_oriented D)
  refine ⟨η, h0, h1, fun v => ?_⟩
  unfold ReaderB.wsum
  rw [B_out1, B_out2]; exact hv v

theorem closure_B_reading_weighted_iii :
    (type_of% @exists_goodVertex.{0}) → (type_of% @ReaderB.reading_weighted_iii) := by
  intro H V _ D _ w hw
  classical
  obtain ⟨v, hv⟩ := arc_weighted H D.adj (B_oriented D) (ReaderB.wext D w)
    (fun u s => by unfold ReaderB.wext; split_ifs with h; exacts [hw _ _ h, le_rfl])
    (fun u s h => by simp [ReaderB.wext, h])
    (ReaderB.beta D w)
    (fun v s => by
      unfold ReaderB.beta
      exact Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    (fun v u s h1 h2 => B_beta_ge D w h1 h2)
  refine ⟨v, ?_⟩
  rw [B_out1]; exact hv

/-! ### Reader C -/

lemma C_out1 {V : Type*} [Fintype V] [DecidableEq V] (D : ReaderC.OrientedGraph V) (v : V) :
    ReaderC.outN1 D v = firstNeighbors D.adj v := by
  classical
  ext x; simp [ReaderC.outN1, mem_first]

lemma C_out2 {V : Type*} [Fintype V] [DecidableEq V] (D : ReaderC.OrientedGraph V) (v : V) :
    ReaderC.outN2 D v = secondNeighbors D.adj v := by
  classical
  ext x; simp [ReaderC.outN2, mem_second]

lemma C_oriented {V : Type*} (D : ReaderC.OrientedGraph V) : IsOriented D.adj :=
  ⟨D.loopless, fun h => D.no_opposite _ _ h⟩

lemma C_beta_ge {V : Type*} [Fintype V] (D : ReaderC.OrientedGraph V) (w : ReaderC.ArcWeight D → ℝ)
    {v u s : V} (h1 : D.adj v u) (h2 : D.adj u s) :
    ReaderC.wExt D w u s - ReaderC.wExt D w v s ≤ ReaderC.beta D w v s := by
  classical
  have hu : u ∈ Finset.univ.filter (fun u => D.adj v u ∧ D.adj u s) := by simp [h1, h2]
  have hmem : ReaderC.wExt D w u s - ReaderC.wExt D w v s ∈ insert (0 : ℝ)
      ((Finset.univ.filter (fun u => D.adj v u ∧ D.adj u s)).image
        (fun u => ReaderC.wExt D w u s - ReaderC.wExt D w v s)) :=
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, hu, rfl⟩)
  unfold ReaderC.beta
  exact Finset.le_max' _ _ hmem

theorem closure_C_reading_weighted_i :
    (type_of% @exists_goodVertex.{u}) → (type_of% @ReaderC.reading_weighted_i.{u}) := by
  intro H V _ _ D η hη
  classical
  obtain ⟨v, hv⟩ := vertex_weighted H D.adj (C_oriented D) η hη
  refine ⟨v, ?_⟩
  rw [C_out1, C_out2]; exact hv

theorem closure_C_reading_weighted_ii :
    (type_of% @exists_goodVertex.{u}) → (type_of% @ReaderC.reading_weighted_ii.{u}) := by
  intro H V _ _ D
  classical
  obtain ⟨η, h0, h1, hv⟩ := vertex_weighted_dist H D.adj (C_oriented D)
  refine ⟨η, h0, h1, fun v => ?_⟩
  rw [C_out1, C_out2]; exact hv v

theorem closure_C_reading_weighted_iii :
    (type_of% @exists_goodVertex.{u}) → (type_of% @ReaderC.reading_weighted_iii.{u}) := by
  intro H V _ _ D w hw
  classical
  obtain ⟨v, hv⟩ := arc_weighted H D.adj (C_oriented D) (ReaderC.wExt D w)
    (fun u s => by unfold ReaderC.wExt; split_ifs; exacts [hw _, le_rfl])
    (fun u s h => by simp [ReaderC.wExt, h])
    (ReaderC.beta D w)
    (fun v s => by
      unfold ReaderC.beta
      exact Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    (fun v u s h1 h2 => C_beta_ge D w h1 h2)
  refine ⟨v, ?_⟩
  rw [C_out1]; exact hv

end TargetO.SeymourW

#print axioms TargetO.SeymourW.closure_A_reading_weighted_i
#print axioms TargetO.SeymourW.closure_A_reading_weighted_ii
#print axioms TargetO.SeymourW.closure_A_reading_weighted_iii
#print axioms TargetO.SeymourW.closure_B_reading_weighted_i
#print axioms TargetO.SeymourW.closure_B_reading_weighted_ii
#print axioms TargetO.SeymourW.closure_B_reading_weighted_iii
#print axioms TargetO.SeymourW.closure_C_reading_weighted_i
#print axioms TargetO.SeymourW.closure_C_reading_weighted_ii
#print axioms TargetO.SeymourW.closure_C_reading_weighted_iii
