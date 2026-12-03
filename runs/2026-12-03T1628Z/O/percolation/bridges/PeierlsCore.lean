import Mathlib

/-!
# Planar Peierls bound, generic (target O, family O145, auditor run 2026-12-03T1628Z)

Bridge for `PeierlsA/B/C d` (`p_c(ℤ^d) < 1`, every `d ≥ 2`) of the `percolation` closure.

Sections `FiniteTrails` and `PlanarBoundary` are copied verbatim (namespace and imports only
changed) from OpenAI's `openai/math` at 3344da59991ed94f9ba711217b29c1d760badfa6,
`lean/OAI/Probability/CriticalZ3/FiniteTrails.lean` and `PlanarBoundary.lean` (Apache License 2.0,
copyright OpenAI): every finite set `X ∋ 0` of `ℤ²` has a closed edge-simple trail of oriented
boundary sides, encoded by a code of `4 n 4^n` possibilities (no Jordan curve theorem). They are
copied, not imported, because every module of OpenAI's `CriticalZ3` library imports its `Model`,
whose names clash with the frozen challenge `ComparatorChallenges.CriticalZ3` that the
quasi-transitive closure also imports.

The probabilistic part (section `Peierls`) is written here: blocks `J v` of at most two edges per
site of `ℤ²`, pairwise disjoint; under the product of Bernoulli(`p`) laws with
`2 (1 - p) ≤ 10⁻⁸`, the cluster of active sites containing the origin is infinite with positive
probability (outer measure: no measurability of the target event is needed). The contour bound
uses only the outer sites of the trail: at most four boundary sides share an outer site.
-/

set_option autoImplicit false

namespace PercPeierls

open MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators






/-! Finite balanced directed boundaries admit closed edge-simple trails.
This is used only for the planar contour dependency of the main proof. -/
open Classical Function
namespace FiniteTrails
variable {D : Type*} {V : Type*} [Fintype D]

noncomputable def successor (tail head : D → V)
    (hbal : ∀ v, Fintype.card {d // head d = v} = Fintype.card {d // tail d = v}) :
    Equiv.Perm D :=
  (Equiv.sigmaFiberEquiv head).symm.trans
    ((Equiv.sigmaCongrRight (fun v => Fintype.equivOfCardEq (hbal v))).trans
      (Equiv.sigmaFiberEquiv tail))

theorem successor_tail (tail head : D → V)
    (hbal : ∀ v, Fintype.card {d // head d = v} = Fintype.card {d // tail d = v})
    (d : D) : tail (successor tail head hbal d) = head d := by
  exact (Fintype.equivOfCardEq (hbal (head d)) ⟨d,rfl⟩).property

/-- Some cycle class has nonzero weight whenever the total weight does. -/
theorem exists_cycle_nonzero (σ : Equiv.Perm D) (w : D → ℤ)
    (hw : ∑ d, w d ≠ 0) :
    ∃ d, (∑ e : D, if σ.SameCycle d e then w e else 0) ≠ 0 := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let q : D → Q := Quotient.mk _
  have hs : ∑ c : Q, (∑ e : D, if q e = c then w e else 0) = ∑ e, w e := by
    calc
      _ = ∑ e : D, ∑ c : Q, if q e = c then w e else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        exact (Finset.sum_ite_eq Finset.univ (q e) (fun _ => w e)).trans (ite_eq_left (Finset.mem_univ _))
  by_contra! h
  have hz : (∑ c : Q, ∑ e : D, if q e = c then w e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    obtain ⟨d,rfl⟩ := Quotient.exists_rep c
    convert h d using 1
    apply Finset.sum_congr rfl
    intro e _
    have he : q e = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) d ↔ σ.SameCycle d e := by
      rw [Quotient.eq]
      exact Equiv.Perm.sameCycle_comm
    simp only [he]
  exact hw (hs.symm.trans hz)

theorem period_pos (σ : Equiv.Perm D) (d : D) : 0 < minimalPeriod σ d :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)

noncomputable def cycleEquiv (σ : Equiv.Perm D) (d : D) :
    Fin (minimalPeriod σ d) ≃ {e // σ.SameCycle d e} := by
  let f : Fin (minimalPeriod σ d) → {e // σ.SameCycle d e} := fun i =>
    ⟨σ^[i.val] d,by
      rw [←Equiv.Perm.coe_pow]
      exact Equiv.Perm.SameCycle.rfl.pow_right⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp (congrArg Subtype.val hij)
  · intro e
    obtain ⟨k,hk⟩ := e.property.exists_nat_pow_eq
    refine ⟨⟨k % minimalPeriod σ d,Nat.mod_lt _ (period_pos σ d)⟩,?_⟩
    apply Subtype.ext
    change σ^[k % minimalPeriod σ d] d = e.val
    rw [iterate_mod_minimalPeriod_eq,←Equiv.Perm.coe_pow]
    exact hk

def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩

/-- A closed trail has distinct edges and retains the nonzero marked crossing sum. -/
theorem exists_closed_trail (tail head : D → V)
    (hbal : ∀ v, Fintype.card {d // head d = v} = Fintype.card {d // tail d = v})
    (w : D → ℤ) (hw : ∑ d, w d ≠ 0) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∃ e : Fin n → D, Function.Injective e ∧
      (∀ i : Fin n, tail (e (next hn i)) = head (e i)) ∧ (∑ i, w (e i)) ≠ 0 := by
  let σ := successor tail head hbal
  obtain ⟨d,hd⟩ := exists_cycle_nonzero σ w hw
  let n := minimalPeriod σ d
  have hn : 0 < n := period_pos σ d
  let e : Fin n → D := fun i => σ^[i.val] d
  refine ⟨n,hn,e,?_,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hij
  · intro i
    have he : e (next hn i) = σ (e i) := by
      change σ^[(i.val+1)%n] d = σ (σ^[i.val] d)
      rw [iterate_mod_minimalPeriod_eq,Function.iterate_succ_apply']
    rw [he]
    exact successor_tail tail head hbal (e i)
  · have hs := (cycleEquiv σ d).sum_comp (fun z : {e // σ.SameCycle d e} => w z.val)
    have ht : (∑ z : {e // σ.SameCycle d e}, w z.val) =
        ∑ e : D, if σ.SameCycle d e then w e else 0 := by
      rw [←Finset.sum_filter]; exact (Finset.sum_subtype _ (by simp) w).symm
    rw [ht] at hs
    exact hs.symm ▸ hd

end FiniteTrails






/-! Oriented planar edge boundary with exact nearest-neighbor conventions. -/
open Classical
namespace PlanarBoundary
abbrev Point := ℤ × ℤ
abbrev Direction := Fin 4

def tailOffset : Direction → Point := ![(0,0),(1,0),(1,1),(0,1)]
def headOffset : Direction → Point := ![(1,0),(1,1),(0,1),(0,0)]
def outward : Direction → Point := ![(0,-1),(1,0),(0,1),(-1,0)]

abbrev Boundary (X : Finset Point) := {e : Point × Direction // e.1 ∈ X ∧ e.1+outward e.2 ∉ X}

noncomputable instance (X : Finset Point) : Fintype (Boundary X) :=
  Fintype.ofInjective (fun e : Boundary X => (⟨e.val.1,e.property.1⟩,e.val.2) : Boundary X → X × Direction)
    (by intro e e' h; apply Subtype.ext; exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z : X × Direction => z.2) h))

def tail {X : Finset Point} (e : Boundary X) : Point := e.val.1+tailOffset e.val.2
def head {X : Finset Point} (e : Boundary X) : Point := e.val.1+headOffset e.val.2

noncomputable def atVertex (X : Finset Point) (v : Point) (offset : Direction → Point) :
    {e : Boundary X // e.val.1+offset e.val.2 = v} ≃
      {d : Direction // v-offset d ∈ X ∧ v-offset d+outward d ∉ X} where
  toFun e := ⟨e.val.val.2,by
    have he : e.val.val.1 = v-offset e.val.val.2 := eq_sub_iff_add_eq.mpr e.property
    rw [←he]
    exact e.val.property⟩
  invFun d := ⟨⟨(v-offset d.val,d.val),d.property⟩,sub_add_cancel _ _⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (eq_sub_iff_add_eq.mpr e.property).symm
    · rfl
  right_inv d := by rfl

/-- At each dual vertex incoming and outgoing boundary degrees agree. -/
theorem balanced (X : Finset Point) (v : Point) :
    Fintype.card {e : Boundary X // head e = v} =
      Fintype.card {e : Boundary X // tail e = v} := by
  apply (Fintype.card_congr (atVertex X v headOffset)).trans
  apply Eq.trans _ (Fintype.card_congr (atVertex X v tailOffset)).symm
  simp only [Fintype.card_subtype,Finset.card_filter]
  simp only [Fin.sum_univ_succ,headOffset,tailOffset,outward,Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  have ha : v-(1,0)+(0,-1) = v-(1,1) := by ext <;> simp [sub_eq_add_neg,add_assoc]
  have hb : v-(1,1)+(1,0) = v-(0,1) := by ext <;> simp
  have hc : v-(0,1)+(0,1) = v := sub_add_cancel _ _
  have hd : v+(-1,0) = v-(1,0) := by ext <;> simp [sub_eq_add_neg]
  have he : v+(0,-1) = v-(0,1) := by ext <;> simp [sub_eq_add_neg]
  have hf : v-(1,0)+(1,0) = v := sub_add_cancel _ _
  have hg : v-(1,1)+(0,1) = v-(1,0) := by ext <;> simp
  have hh : v-(0,1)+(-1,0) = v-(1,1) := by ext <;> simp [sub_eq_add_neg,add_assoc]
  simp only [show ((0,0) : Point) = 0 from rfl,sub_zero,ha,hb,hc,hd,he,hf,hg,hh]
  by_cases h0 : v ∈ X <;> by_cases h1 : v-(1,0) ∈ X <;>
    by_cases h2 : v-(1,1) ∈ X <;> by_cases h3 : v-(0,1) ∈ X <;> simp [h0,h1,h2,h3]

theorem head_ne_tail {X : Finset Point} (e : Boundary X) : head e ≠ tail e := by
  intro h
  have he : headOffset e.val.2 = tailOffset e.val.2 := add_left_cancel h
  generalize hd : e.val.2 = d at he
  fin_cases d <;> simp [headOffset,tailOffset] at he

def opposite (d : Direction) : Direction := d+2

theorem opposite_opposite (d : Direction) : opposite (opposite d) = d := by
  fin_cases d <;> decide

theorem outward_opposite (d : Direction) : outward (opposite d) = -outward d := by
  fin_cases d <;> decide

theorem reverse_tail (d : Direction) : outward d+tailOffset (opposite d) = headOffset d := by
  fin_cases d <;> decide

theorem reverse_head (d : Direction) : outward d+headOffset (opposite d) = tailOffset d := by
  fin_cases d <;> decide

/-- Signed intersections with the positive horizontal ray; dual vertex (a,b)
represents the point (a-1/2,b-1/2). -/
def rayFlux (a b : Point) : ℤ :=
  (if a.2 = 0 ∧ b.2 = 1 ∧ 0 < a.1 then 1 else 0) -
  (if b.2 = 0 ∧ a.2 = 1 ∧ 0 < b.1 then 1 else 0)

theorem rayFlux_reverse (a b : Point) : rayFlux b a = -rayFlux a b := by
  unfold rayFlux
  ring

def sideFlux (cell : Point) (d : Direction) : ℤ :=
  rayFlux (cell+tailOffset d) (cell+headOffset d)

theorem sideFlux_reverse (cell : Point) (d : Direction) :
    sideFlux (cell+outward d) (opposite d) = -sideFlux cell d := by
  unfold sideFlux
  simp only [add_assoc,reverse_tail,reverse_head]
  exact rayFlux_reverse _ _

/-- The oriented boundary of one unit cell has ray intersection number one
exactly when it contains the ray's origin. No Jordan curve theorem is assumed. -/
theorem cell_flux (cell : Point) :
    (∑ d : Direction, sideFlux cell d) = if cell = (0,0) then 1 else 0 := by
  rcases cell with ⟨x,y⟩
  simp only [Fin.sum_univ_succ]
  simp [sideFlux,rayFlux,tailOffset,headOffset,Prod.ext_iff]
  split_ifs <;> omega

abbrev FullSide (X : Finset Point) := X × Direction

def isInternal {X : Finset Point} (e : FullSide X) : Prop := e.1.val+outward e.2 ∈ X

noncomputable def internalReverse (X : Finset Point) :
    {e : FullSide X // isInternal e} ≃ {e : FullSide X // isInternal e} := by
  let f : {e : FullSide X // isInternal e} → {e : FullSide X // isInternal e} :=
    fun e => ⟨(⟨e.val.1.val+outward e.val.2,e.property⟩,opposite e.val.2),by
      change e.val.1.val+outward e.val.2+outward (opposite e.val.2) ∈ X
      rw [outward_opposite,add_neg_cancel_right]
      exact e.val.1.property⟩
  have hf : Function.Involutive f := by
    intro e
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact by simp [f,outward_opposite]
    · exact opposite_opposite _
  exact ⟨f,f,hf,hf⟩

theorem internal_flux_zero (X : Finset Point) :
    (∑ e : {e : FullSide X // isInternal e}, sideFlux e.val.1.val e.val.2) = 0 := by
  let F : {e : FullSide X // isInternal e} → ℤ := fun e => sideFlux e.val.1.val e.val.2
  have hs := (internalReverse X).sum_comp F
  have he : (∑ e, F (internalReverse X e)) = -(∑ e, F e) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact sideFlux_reverse _ _
  rw [he] at hs
  dsimp [F] at hs
  omega

noncomputable def boundaryEquiv (X : Finset Point) :
    Boundary X ≃ {e : FullSide X // ¬isInternal e} where
  toFun e := ⟨(⟨e.val.1,e.property.1⟩,e.val.2),e.property.2⟩
  invFun e := ⟨(e.val.1.val,e.val.2),e.val.1.property,e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The whole finite boundary has nonzero positive-ray intersection number. -/
theorem boundary_flux (X : Finset Point) :
    (∑ e : Boundary X, rayFlux (tail e) (head e)) = if (0,0) ∈ X then 1 else 0 := by
  have hfull : (∑ e : FullSide X, sideFlux e.1.val e.2) = if (0,0) ∈ X then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [cell_flux]
    rw [←Finset.sum_subtype X (by simp) (fun cell => if cell = (0,0) then (1 : ℤ) else 0)]
    simp
  have hpart : (∑ e : {e : FullSide X // isInternal e}, sideFlux e.val.1.val e.val.2) +
      (∑ e : {e : FullSide X // ¬isInternal e}, sideFlux e.val.1.val e.val.2) =
      ∑ e : FullSide X, sideFlux e.1.val e.2 := by
    have h₁ := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter (isInternal (X := X)))
      (by simp : ∀ e : FullSide X, e ∈ Finset.univ.filter isInternal ↔ isInternal e)
      (fun e : FullSide X => sideFlux e.1.val e.2)
    have h₂ := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter (fun e : FullSide X => ¬isInternal e))
      (by simp : ∀ e : FullSide X, e ∈ Finset.univ.filter (fun e => ¬isInternal e) ↔ ¬isInternal e)
      (fun e : FullSide X => sideFlux e.1.val e.2)
    rw [←h₁,←h₂]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [internal_flux_zero,zero_add] at hpart
  rw [←hfull,←hpart]
  exact (boundaryEquiv X).sum_comp (fun e => sideFlux e.val.1.val e.val.2)

end PlanarBoundary

namespace PlanarBoundary
open Classical

def Neighbor (a b : Point) : Prop := ∃ d : Direction, b = a+outward d

theorem side_neighbor (cell : Point) (d : Direction) :
    Neighbor (cell+tailOffset d) (cell+headOffset d) := by
  refine ⟨d+1,?_⟩
  fin_cases d <;> ext <;> simp [headOffset,tailOffset,outward]

theorem head_neighbor {X : Finset Point} (e : Boundary X) : Neighbor (tail e) (head e) :=
  side_neighbor _ _

theorem neighbor_coord {a b : Point} (h : Neighbor a b) : |b.1-a.1| ≤ 1 := by
  obtain ⟨d,rfl⟩ := h
  fin_cases d <;> simp [outward]

def lineFlux (a b : Point) : ℤ := (if 1 ≤ b.2 then 1 else 0)-(if 1 ≤ a.2 then 1 else 0)

theorem rayFlux_eq_lineFlux {a b : Point} (h : Neighbor a b) :
    rayFlux a b = if 0 < a.1 then lineFlux a b else 0 := by
  obtain ⟨d,rfl⟩ := h
  rcases a with ⟨x,y⟩
  fin_cases d <;> simp [outward,rayFlux,lineFlux] <;> split_ifs <;> omega

theorem next_eq_rotate {n : ℕ} (hn : 0 < n) (i : Fin n) :
    FiniteTrails.next hn i = finRotate n i := by
  ext
  simp [FiniteTrails.next,finRotate_apply,Fin.add_def,Nat.add_mod_mod]

theorem lineFlux_sum_zero {n : ℕ} (hn : 0 < n) (v : Fin n → Point) :
    (∑ i, lineFlux (v i) (v (FiniteTrails.next hn i))) = 0 := by
  simp only [lineFlux,Finset.sum_sub_distrib,next_eq_rotate]
  exact sub_eq_zero.mpr (Equiv.sum_comp (finRotate n) (fun i => if 1 ≤ (v i).2 then (1 : ℤ) else 0))

/-- Nonzero positive-ray flux forces a crossing on each side of the vertical axis. -/
theorem two_sides {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (hedge : ∀ i, Neighbor (v i) (v (FiniteTrails.next hn i)))
    (hw : (∑ i, rayFlux (v i) (v (FiniteTrails.next hn i))) ≠ 0) :
    (∃ i, 0 < (v i).1 ∧ rayFlux (v i) (v (FiniteTrails.next hn i)) ≠ 0) ∧
      ∃ j, (v j).1 ≤ 0 := by
  constructor
  · obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    refine ⟨i,?_,hi⟩
    by_contra! hh
    exact hi (by rw [rayFlux_eq_lineFlux (hedge i),ite_eq_right (not_lt.mpr hh)])
  · by_contra! hh
    have he : (∑ i, rayFlux (v i) (v (FiniteTrails.next hn i))) = 0 := by
      simp_rw [rayFlux_eq_lineFlux (hedge _),ite_eq_left (hh _)]
      exact lineFlux_sum_zero hn v
    exact hw he

/-- A coarse diameter bound adequate for the same Peierls argument. -/
theorem coordinate_diameter {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (hedge : ∀ i, Neighbor (v i) (v (FiniteTrails.next hn i))) (i j : Fin n) :
    (v i).1-(v j).1 < 2*(n : ℤ) := by
  let a : ℕ → ℤ := fun k => (v ⟨k%n,Nat.mod_lt _ hn⟩).1
  have hs (k : ℕ) : |a (k+1)-a k| ≤ 1 := by
    have he : FiniteTrails.next hn ⟨k%n,Nat.mod_lt _ hn⟩ =
        (⟨(k+1)%n,Nat.mod_lt _ hn⟩ : Fin n) := by
      ext
      exact Nat.mod_add_mod k n 1
    simpa only [he] using neighbor_coord (hedge ⟨k%n,Nat.mod_lt _ hn⟩)
  have hb (k : ℕ) : |a k-a 0| ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        |a (k+1)-a 0| ≤ |a (k+1)-a k|+|a k-a 0| := abs_sub_le _ _ _
        _ ≤ 1+(k : ℤ) := add_le_add (hs k) ih
        _ = (k+1 : ℕ) := by omega
  have hi := (abs_le.mp (hb i.val)).2
  have hj := (abs_le.mp (hb j.val)).1
  dsimp [a] at hi hj
  simp only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Fin.eta] at hi hj
  have hin : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hjn : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  omega

/-- Every finite region containing zero contains an edge-simple closed boundary
trail with a positive-ray anchor of coordinate less than 2n. This deliberately
uses a harmless overcount rather than an unformalized Jordan theorem. -/
theorem exists_anchored_trail (X : Finset Point) (hX : (0,0) ∈ X) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∃ e : Fin n → Boundary X,
      Function.Injective e ∧
      (∀ i, tail (e (FiniteTrails.next hn i)) = head (e i)) ∧
      ∃ i, 0 < (tail (e i)).1 ∧ (tail (e i)).1 < 2*(n : ℤ) ∧
        rayFlux (tail (e i)) (head (e i)) ≠ 0 := by
  have hw : (∑ e : Boundary X, rayFlux (tail e) (head e)) ≠ 0 := by
    rw [boundary_flux,ite_eq_left hX]
    norm_num
  obtain ⟨n,hn,e,he,hnext,hsum⟩ :=
    FiniteTrails.exists_closed_trail tail head (fun v => by
      simpa only [←Nat.card_eq_fintype_card] using balanced X v) (fun e => rayFlux (tail e) (head e)) hw
  let v : Fin n → Point := fun i => tail (e i)
  have hed : ∀ i, Neighbor (v i) (v (FiniteTrails.next hn i)) := by
    intro i
    dsimp [v]
    rw [hnext]
    exact head_neighbor _
  have hs : (∑ i, rayFlux (v i) (v (FiniteTrails.next hn i))) ≠ 0 := by
    simpa only [v,hnext] using hsum
  obtain ⟨⟨i,hi,hir⟩,j,hj⟩ := two_sides hn v hed hs
  have hd := coordinate_diameter hn v hed i j
  change (tail (e i)).1-(tail (e j)).1 < 2*(n : ℤ) at hd
  change (tail (e j)).1 ≤ 0 at hj
  refine ⟨n,hn,e,he,hnext,i,hi,by omega,?_⟩
  simpa only [v,hnext] using hir

end PlanarBoundary

namespace PlanarBoundary
open Classical

abbrev Code (n : ℕ) := Fin (2*n) × Bool × (Fin n → Direction)

def anchor {n : ℕ} (c : Code n) : Point := (c.1.val,if c.2.1 then 0 else 1)

def wordAt {n : ℕ} (w : Fin n → Direction) (k : ℕ) : Direction :=
  if hk : k < n then w ⟨k,hk⟩ else 0

def displacement (d : Direction) : Point := headOffset d-tailOffset d

def tracePosition {n : ℕ} (c : Code n) (k : ℕ) : Point :=
  anchor c+∑ j ∈ Finset.range k, displacement (wordAt c.2.2 j)

def traceSide {n : ℕ} (c : Code n) (i : Fin n) : Point × Direction :=
  (tracePosition c i.val-tailOffset (c.2.2 i),c.2.2 i)

theorem trace_succ {n : ℕ} (c : Code n) (k : ℕ) :
    tracePosition c (k+1) = tracePosition c k+displacement (wordAt c.2.2 k) := by
  simp only [tracePosition,Finset.sum_range_succ,add_assoc]

theorem trace_reconstruct {n : ℕ} (hn : 0 < n) {X : Finset Point}
    (e : Fin n → Boundary X) (he : ∀ i, tail (e (FiniteTrails.next hn i)) = head (e i))
    (c : Code n) (hanchor : anchor c = tail (e ⟨0,hn⟩))
    (hword : ∀ i, c.2.2 i = (e i).val.2) :
    ∀ i, traceSide c i = (e i).val := by
  have ht (k : ℕ) (hk : k < n) : tracePosition c k = tail (e ⟨k,hk⟩) := by
    induction k with
    | zero => simpa only [tracePosition,Finset.range_zero,Finset.sum_empty,add_zero] using hanchor
    | succ k ih =>
      have hkn : k < n := Nat.lt_trans (Nat.lt_succ_self _) hk
      rw [trace_succ,ih hkn]
      simp only [wordAt,dite_eq_left hkn,hword,displacement]
      have hx := he ⟨k,hkn⟩
      have hnxt : FiniteTrails.next hn ⟨k,hkn⟩ = (⟨k+1,hk⟩ : Fin n) := by
        ext
        exact Nat.mod_eq_of_lt hk
      rw [hnxt] at hx
      rw [hx]
      simp only [tail,head]
      abel
  intro i
  rw [traceSide,ht,hword]
  apply Prod.ext
  · exact add_sub_cancel_right _ _
  · rfl

def shiftIndex {n : ℕ} (hn : 0 < n) (a i : Fin n) : Fin n :=
  ⟨(i.val+a.val)%n,Nat.mod_lt _ hn⟩

theorem shiftIndex_injective {n : ℕ} (hn : 0 < n) (a : Fin n) :
    Function.Injective (shiftIndex hn a) := by
  intro i j he
  have h : (i+a : Fin n) = j+a := by
    apply Fin.ext
    exact congrArg Fin.val he
  exact add_right_cancel h

theorem shiftIndex_next {n : ℕ} (hn : 0 < n) (a i : Fin n) :
    shiftIndex hn a (FiniteTrails.next hn i) = FiniteTrails.next hn (shiftIndex hn a i) := by
  ext
  simp only [shiftIndex,FiniteTrails.next,Nat.mod_add_mod]
  congr 1
  omega

theorem rayFlux_ne_zero_height {a b : Point} (h : rayFlux a b ≠ 0) : a.2 = 0 ∨ a.2 = 1 := by
  unfold rayFlux at h
  split_ifs at h <;> aesop

/-- The finite deterministic code family has at most 4n4^n members. -/
theorem card_code (n : ℕ) : Fintype.card (Code n) = 4*n*4^n := by
  simp only [Code,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fun,Direction]
  ring

/-- Every actual boundary supplies one of these finitely encoded trails. -/
theorem exists_boundary_code (X : Finset Point) (hX : (0,0) ∈ X) :
    ∃ n : ℕ, ∃ _hn : 0 < n, ∃ c : Code n, ∃ e : Fin n → Boundary X,
      Function.Injective e ∧ ∀ i, traceSide c i = (e i).val := by
  obtain ⟨n,hn,e,he,hnext,a,ha0,haN,ha⟩ := exists_anchored_trail X hX
  let e' : Fin n → Boundary X := fun i => e (shiftIndex hn a i)
  have he' : Function.Injective e' := he.comp (shiftIndex_injective hn a)
  have hs' (i : Fin n) : tail (e' (FiniteTrails.next hn i)) = head (e' i) := by
    dsimp [e']
    rw [shiftIndex_next,hnext]
  have hz : e' ⟨0,hn⟩ = e a := by
    dsimp [e']
    congr 1
    apply Fin.ext
    simpa only [shiftIndex,Nat.zero_add] using Nat.mod_eq_of_lt a.isLt
  let x := (tail (e a)).1
  have hx0 : 0 ≤ x := le_of_lt ha0
  have hxn : x.toNat < 2*n := by omega
  obtain hy | hy := rayFlux_ne_zero_height ha
  · let c : Code n := (⟨x.toNat,hxn⟩,true,fun i => (e' i).val.2)
    refine ⟨n,hn,c,e',he',trace_reconstruct hn e' hs' c ?_ (fun _ => rfl)⟩
    rw [hz]
    apply Prod.ext
    · exact Int.toNat_of_nonneg hx0
    · exact hy.symm
  · let c : Code n := (⟨x.toNat,hxn⟩,false,fun i => (e' i).val.2)
    refine ⟨n,hn,c,e',he',trace_reconstruct hn e' hs' c ?_ (fun _ => rfl)⟩
    rw [hz]
    apply Prod.ext
    · exact Int.toNat_of_nonneg hx0
    · exact hy.symm

end PlanarBoundary



/-! ## Peierls survival for disjoint blocks of at most two bits (written in this run)

The definitions `active`, `Bad`, `Adj`, `cluster` and the lemmas `root_mem_iff`, `cluster_active`,
`outside_bad` follow OpenAI's `BlockPercolation` (`Subunit.lean`, same release, Apache 2.0); the
probability bounds below are this run's own (product of Bernoulli laws directly, outer measure,
outer sites only, natural exponents). -/

namespace Peierls

open PlanarBoundary

variable {E : Type*}

/-- Site `v` of `ℤ²` is active when every edge of its block is open. -/
def active (J : Point → Finset E) (ω : E → Bool) (v : Point) : Prop :=
  ∀ e ∈ J v, ω e = true

/-- The configurations in which site `v` is not active. -/
def Bad (J : Point → Finset E) (v : Point) : Set (E → Bool) :=
  {ω | ¬active J ω v}

/-- Active nearest neighbours of `ℤ²`. -/
def Adj (J : Point → Finset E) (ω : E → Bool) (x y : Point) : Prop :=
  (∃ d : Direction, y = x+outward d) ∧ active J ω x ∧ active J ω y

/-- The active cluster of the origin (empty when the origin is not active). -/
def cluster (J : Point → Finset E) (ω : E → Bool) : Set Point :=
  {v | active J ω (0,0) ∧ Relation.ReflTransGen (Adj J ω) (0,0) v}

theorem root_mem_iff (J : Point → Finset E) (ω : E → Bool) :
    (0,0) ∈ cluster J ω ↔ active J ω (0,0) :=
  ⟨And.left,fun h => ⟨h,.refl⟩⟩

theorem cluster_active {J : Point → Finset E} {ω : E → Bool} {v : Point}
    (hv : v ∈ cluster J ω) : active J ω v := by
  obtain ⟨h,hv⟩ := hv
  induction hv with
  | refl => exact h
  | tail _ hab _ => exact hab.2.2

theorem outside_bad (J : Point → Finset E) (ω : E → Bool) (x : Point)
    (hx : x ∈ cluster J ω) (d : Direction) (hy : x+outward d ∉ cluster J ω) :
    ω ∈ Bad J (x+outward d) := by
  intro ha
  exact hy ⟨hx.1,hx.2.tail ⟨⟨d,rfl⟩,cluster_active hx,ha⟩⟩

/-- Every edge open independently with probability `p`. -/
noncomputable def law (p : unitInterval) : Measure (E → Bool) :=
  Measure.infinitePi (fun _ : E => bernoulliMeasure true false p)

instance (p : unitInterval) : IsProbabilityMeasure (law (E := E) p) := by
  unfold law; infer_instance

/-- A finite set of edges is all closed with probability `(1-p)^|T|`. -/
theorem closed_real (p : unitInterval) (T : Finset E) :
    (law p).real {ω : E → Bool | ∀ e ∈ T, ω e = false} = (1-(p : ℝ))^T.card := by
  have hs : {ω : E → Bool | ∀ e ∈ T, ω e = false} = Set.pi (↑T) (fun _ => ({false} : Set Bool)) := by
    ext ω; simp
  rw [hs, measureReal_def, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  have h1 : ∀ e ∈ T, ((bernoulliMeasure true false p) ({false} : Set Bool)).toReal = 1-(p : ℝ) := by
    intro e _
    rw [← measureReal_def]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp)
  rw [Finset.prod_congr rfl h1, Finset.prod_const]

/-- Disjoint blocks of at most two edges: a set `s` of sites is all inactive with probability at
most `(2(1-p))^|s|` (one closed edge chosen per site; distinct sites give distinct edges). -/
theorem bad_bound (p : unitInterval) (J : Point → Finset E)
    (hJ : Pairwise (fun u v => Disjoint (J u) (J v))) (hcard : ∀ v, (J v).card ≤ 2)
    (s : Finset Point) :
    (law p).real {ω | ∀ v ∈ s, ω ∈ Bad J v} ≤ (2*(1-(p : ℝ)))^s.card := by
  have h1p : (0 : ℝ) ≤ 1-(p : ℝ) := sub_nonneg.mpr p.2.2
  have hsub : {ω | ∀ v ∈ s, ω ∈ Bad J v} ⊆
      ⋃ g ∈ s.pi J, {ω : E → Bool | ∀ v (hv : v ∈ s), ω (g v hv) = false} := by
    intro ω hω
    have hex : ∀ v ∈ s, ∃ e ∈ J v, ω e = false := by
      intro v hv
      have h := hω v hv
      simp only [Bad, active, Set.mem_setOf_eq, not_forall] at h
      obtain ⟨e, he, h⟩ := h
      exact ⟨e, he, by simpa using h⟩
    choose g hg using hex
    simp only [Set.mem_iUnion]
    exact ⟨g, Finset.mem_pi.mpr (fun v hv => (hg v hv).1), fun v hv => (hg v hv).2⟩
  have hterm : ∀ g ∈ s.pi J,
      (law p).real {ω : E → Bool | ∀ v (hv : v ∈ s), ω (g v hv) = false} = (1-(p : ℝ))^s.card := by
    intro g hg
    have hgJ : ∀ v (hv : v ∈ s), g v hv ∈ J v := fun v hv => Finset.mem_pi.mp hg v hv
    let T : Finset E := s.attach.image (fun v => g v.1 v.2)
    have hinj : Function.Injective (fun v : s => g v.1 v.2) := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      have hd := hJ hne'
      exact Finset.disjoint_left.mp hd (hgJ a.1 a.2) (by
        have : g a.1 a.2 = g b.1 b.2 := hab
        rw [this]; exact hgJ b.1 b.2)
    have hT : T.card = s.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hset : {ω : E → Bool | ∀ v (hv : v ∈ s), ω (g v hv) = false} =
        {ω : E → Bool | ∀ e ∈ T, ω e = false} := by
      ext ω
      simp only [Set.mem_setOf_eq, T, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro h e ⟨v, rfl⟩
        exact h v.1 v.2
      · intro h v hv
        exact h _ ⟨⟨v, hv⟩, rfl⟩
    rw [hset, closed_real, hT]
  calc (law p).real {ω | ∀ v ∈ s, ω ∈ Bad J v}
      ≤ (law p).real (⋃ g ∈ s.pi J, {ω : E → Bool | ∀ v (hv : v ∈ s), ω (g v hv) = false}) :=
        measureReal_mono (h₂ := measure_ne_top _ _) hsub
    _ ≤ ∑ g ∈ s.pi J, (law p).real {ω : E → Bool | ∀ v (hv : v ∈ s), ω (g v hv) = false} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _g ∈ s.pi J, (1-(p : ℝ))^s.card := Finset.sum_congr rfl hterm
    _ = ((s.pi J).card : ℝ) * (1-(p : ℝ))^s.card := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ)^s.card * (1-(p : ℝ))^s.card := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg h1p _)
        rw [Finset.card_pi]
        have : ∏ v ∈ s, (J v).card ≤ 2^s.card := Finset.prod_le_pow_card s _ 2 (fun v _ => hcard v)
        exact_mod_cast this
    _ = (2*(1-(p : ℝ)))^s.card := by rw [mul_pow]

/-- The outer sites of the boundary sides encoded by `c`. -/
def outerSet {n : ℕ} (c : Code n) : Finset Point :=
  Finset.univ.image (fun i => (traceSide c i).1+outward (traceSide c i).2)

/-- Candidate event of a code: its outer sites (at least `n/4` of them) are all inactive. -/
def cand (J : Point → Finset E) {n : ℕ} (c : Code n) : Set (E → Bool) :=
  {ω | n ≤ 4*(outerSet c).card ∧ ∀ v ∈ outerSet c, ω ∈ Bad J v}

/-- A finite active cluster of the origin lies in some candidate event. -/
theorem finite_subset (J : Point → Finset E) :
    {ω | (cluster J ω).Finite ∧ (0,0) ∈ cluster J ω} ⊆ ⋃ n, ⋃ c : Code n, cand J c := by
  intro ω hω
  let X := hω.1.toFinset
  have hX : (0,0) ∈ X := by simpa only [X, Set.Finite.mem_toFinset] using hω.2
  obtain ⟨n, _, c, e, hinj, he⟩ := exists_boundary_code X hX
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨c, ?_, ?_⟩⟩
  · let F : Fin n → (outerSet c) × Direction := fun i =>
      (⟨(traceSide c i).1+outward (traceSide c i).2,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, (traceSide c i).2)
    have hF : Function.Injective F := by
      intro i j hij
      have h1 : (traceSide c i).1+outward (traceSide c i).2 =
          (traceSide c j).1+outward (traceSide c j).2 := congrArg (fun z => z.1.val) hij
      have h2 : (traceSide c i).2 = (traceSide c j).2 :=
        congrArg (fun z : (outerSet c) × Direction => z.2) hij
      have h3 : (traceSide c i).1 = (traceSide c j).1 := by
        rw [h2] at h1; exact add_right_cancel h1
      have h4 : traceSide c i = traceSide c j := Prod.ext h3 h2
      rw [he i, he j] at h4
      exact hinj (Subtype.ext h4)
    have hc := Fintype.card_le_of_injective F hF
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Direction] at hc
    omega
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [he i]
    exact outside_bad J ω _ (by simpa only [X, Set.Finite.mem_toFinset] using (e i).property.1) _
      (by simpa only [X, Set.Finite.mem_toFinset] using (e i).property.2)

theorem cand_bound (p : unitInterval) (J : Point → Finset E)
    (hJ : Pairwise (fun u v => Disjoint (J u) (J v))) (hcard : ∀ v, (J v).card ≤ 2)
    (hp : 2*(1-(p : ℝ)) ≤ (1/100 : ℝ)^4) {n : ℕ} (c : Code n) :
    (law p).real (cand J c) ≤ (1/100 : ℝ)^n := by
  by_cases h : n ≤ 4*(outerSet c).card
  · have hs : cand J c = {ω | ∀ v ∈ outerSet c, ω ∈ Bad J v} := by
      ext ω; simp only [cand, Set.mem_setOf_eq, h, true_and]
    rw [hs]
    refine (bad_bound p J hJ hcard _).trans ?_
    have h0 : (0 : ℝ) ≤ 2*(1-(p : ℝ)) := by have := p.2.2; linarith
    calc (2*(1-(p : ℝ)))^(outerSet c).card ≤ ((1/100 : ℝ)^4)^(outerSet c).card :=
          pow_le_pow_left₀ h0 hp _
      _ = (1/100 : ℝ)^(4*(outerSet c).card) := by rw [← pow_mul]
      _ ≤ (1/100 : ℝ)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · have hs : cand J c = ∅ := by
      ext ω; simp only [cand, Set.mem_setOf_eq, h, false_and, Set.mem_empty_iff_false]
    rw [hs, measureReal_empty]; positivity

theorem budget_hasSum :
    HasSum (fun n : ℕ => 4*(n : ℝ)*4^n*(1/100 : ℝ)^n) (25/144 : ℝ) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(4/100 : ℝ)‖ < 1)).mul_left 4
  have he : (fun n : ℕ => 4*(n : ℝ)*4^n*(1/100 : ℝ)^n) = fun n : ℕ => 4*((n : ℝ)*(4/100 : ℝ)^n) := by
    funext n
    have hp : (4/100 : ℝ)^n = 4^n*(1/100 : ℝ)^n := by rw [← mul_pow]; congr 1; norm_num
    rw [hp]; ring
  rw [he]
  have hz : 4*((4/100 : ℝ)/(1-4/100)^2) = 25/144 := by norm_num
  rwa [hz] at h

/-- A summable real bound for countably many events bounds their union (outer measure). -/
theorem union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : Summable g) (hA : ∀ n, μ.real (A n) ≤ g n) :
    μ.real (⋃ n, A n) ≤ ∑' n, g n := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (tsum_nonneg hg0)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hg0 hg]
  apply (measure_iUnion_le A).trans
  apply ENNReal.tsum_le_tsum
  intro n
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hg0 n)).mpr (hA n)

theorem finite_bound (p : unitInterval) (J : Point → Finset E)
    (hJ : Pairwise (fun u v => Disjoint (J u) (J v))) (hcard : ∀ v, (J v).card ≤ 2)
    (hp : 2*(1-(p : ℝ)) ≤ (1/100 : ℝ)^4) :
    (law p).real {ω | (cluster J ω).Finite ∧ (0,0) ∈ cluster J ω} ≤ 25/144 := by
  apply (measureReal_mono (h₂ := measure_ne_top _ _) (finite_subset J)).trans
  have h := union_bound (law p) (fun n => ⋃ c : Code n, cand J c)
    (fun n => 4*(n : ℝ)*4^n*(1/100 : ℝ)^n) (fun n => by positivity) budget_hasSum.summable
    (fun n => by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ c : Code n, (law p).real (cand J c) ≤ ∑ _c : Code n, (1/100 : ℝ)^n :=
            Finset.sum_le_sum (fun c _ => cand_bound p J hJ hcard hp c)
        _ = 4*(n : ℝ)*4^n*(1/100 : ℝ)^n := by
            rw [Finset.sum_const, Finset.card_univ, card_code, nsmul_eq_mul]; push_cast; ring)
  rwa [budget_hasSum.tsum_eq] at h

/-- **Peierls survival.** Pairwise disjoint blocks of at most two edges per site of `ℤ²`; if
`2(1-p) ≤ 10⁻⁸`, any set of configurations containing every configuration whose active cluster
of the origin is infinite has positive probability (outer measure). -/
theorem survival (p : unitInterval) (J : Point → Finset E)
    (hJ : Pairwise (fun u v => Disjoint (J u) (J v))) (hcard : ∀ v, (J v).card ≤ 2)
    (hp : 2*(1-(p : ℝ)) ≤ (1/100 : ℝ)^4)
    (A : Set (E → Bool)) (hA : ∀ ω, (cluster J ω).Infinite → ω ∈ A) :
    0 < law p A := by
  let μ : Measure (E → Bool) := law p
  have hroot : 1-(1/100 : ℝ)^4 ≤ μ.real {ω | active J ω (0,0)} := by
    have hb := bad_bound p J hJ hcard {(0,0)}
    have hs : {ω | ∀ v ∈ ({(0,0)} : Finset Point), ω ∈ Bad J v} = Bad J (0,0) := by
      ext ω; simp
    rw [hs, Finset.card_singleton, pow_one] at hb
    have hu : (Set.univ : Set (E → Bool)) ⊆ {ω | active J ω (0,0)} ∪ Bad J (0,0) := by
      intro ω _
      by_cases h : active J ω (0,0)
      · exact Or.inl h
      · exact Or.inr h
    have h1 := (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hu).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h1
    change 1 ≤ μ.real {ω | active J ω (0,0)} + (law p).real (Bad J (0,0)) at h1
    linarith
  have hcover : {ω | active J ω (0,0)} ⊆
      {ω | (cluster J ω).Finite ∧ (0,0) ∈ cluster J ω} ∪ A := by
    intro ω hω
    by_cases hfinite : (cluster J ω).Finite
    · exact Or.inl ⟨hfinite, (root_mem_iff J ω).mpr hω⟩
    · exact Or.inr (hA ω hfinite)
  have hle := (measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _) hcover).trans (measureReal_union_le _ _)
  have hf := finite_bound p J hJ hcard hp
  have hpos : 0 < μ.real A := by
    change μ.real {ω | active J ω (0,0)} ≤ (law p).real _ + μ.real A at hle
    norm_num at hroot hf ⊢
    linarith
  exact (ENNReal.toReal_pos_iff.mp hpos).1

end Peierls

end PercPeierls
