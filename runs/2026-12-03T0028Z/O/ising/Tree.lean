import Closure.Ising
import Closure.IsingTreeCore

/-!
# O122 (`FreeIsing`): the three tree bridges, proved (run 2026-12-03T0028Z, target O)

Run 2026-12-02T2228Z closed ten of the thirteen reading theorems of family `ising` modulo three
Props (`ClosureIsing.BridgeA`, `BridgeB`, `BridgeC`): the readers' trees are isomorphic to the
frozen word tree `W d`. This file proves all three, so those ten closures hold outright.

* `bridgeA`, `bridgeB`: from `IsingTree.exists_equiv` (`TreeCore.lean`: a tree whose neighbour
  sets are all in bijection with `Fin d` is the word tree; uniqueness of the `d`-regular tree, which
  Mathlib lacks), with the neighbour bijections from Reader A's `encard = d` and Reader B's
  `Cardinal.mk = d`.
* `bridgeC`: Reader C's Cayley graph of the free product of `d` copies of `ℤ/2` (left
  multiplication by the generators). A reduced word `w` goes to the product of its letters in
  reverse order; injective and surjective by Mathlib's normal form `Monoid.CoprodI.Word.equiv`
  (every nontrivial element of `ℤ/2` is the generator), and appending a letter to `w` is left
  multiplication by that generator (cancellation when the letter is the last one, since `s_a² = 1`).
-/

namespace ClosureIsingTree

open SimpleGraph OAI.Problem367 ClosureIsing

/-- An equivalence carrying `treeAdj` to `G.Adj` is a graph isomorphism `G ≃g W d`. -/
def isoOfEquiv {V : Type*} {G : SimpleGraph V} {d : ℕ} (e : TreeVertex d ≃ V)
    (he : ∀ u v, G.Adj (e u) (e v) ↔ treeAdj u v) : G ≃g W d where
  toEquiv := e.symm
  map_rel_iff' := by
    intro a b
    change treeAdj (e.symm a) (e.symm b) ↔ G.Adj a b
    rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem bridgeA : BridgeA := by
  intro d _ V G hG
  have E : ∀ v, Fin d ≃ G.neighborSet v := fun v =>
    (IsingTree.equiv_of_encard (hG.regular v)).some
  obtain ⟨e, he⟩ := IsingTree.exists_equiv hG.isTree E
  exact ⟨isoOfEquiv e he⟩

theorem bridgeB : BridgeB := by
  intro d _ V G hG
  have E : ∀ v, Fin d ≃ G.neighborSet v := fun v =>
    (IsingTree.equiv_of_mk (hG.2 v)).some
  obtain ⟨e, he⟩ := IsingTree.exists_equiv hG.1 E
  exact ⟨isoOfEquiv e he⟩

/-! ### Reader C: the Cayley graph of `(ℤ/2)^{*d}` -/

section C

open Monoid

variable {d : ℕ}

/-- The generator of `ℤ/2` as a multiplicative element. -/
abbrev one2 : ReaderC.Z2 := Multiplicative.ofAdd (1 : ZMod 2)

lemma one2_ne : one2 ≠ 1 := by decide

lemma eq_one2 (m : ReaderC.Z2) (h : m ≠ 1) : m = one2 := by
  revert m; decide

lemma gen_mul_gen (a : Fin d) : ReaderC.gen a * ReaderC.gen a = 1 := by
  unfold ReaderC.gen
  rw [← map_mul]
  have : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [this, map_one]

/-- The normal-form word of a reduced list of letters. -/
def toWord (l : List (Fin d)) (hl : l.IsChain (· ≠ ·)) :
    CoprodI.Word (fun _ : Fin d => ReaderC.Z2) where
  toList := l.map fun a => ⟨a, one2⟩
  ne_one := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact one2_ne
  chain_ne := (List.isChain_map _).2 (hl.imp fun _ _ h => h)

lemma prod_toWord (l : List (Fin d)) (hl : l.IsChain (· ≠ ·)) :
    (toWord l hl).prod = (l.map ReaderC.gen).prod := by
  simp only [CoprodI.Word.prod, toWord, List.map_map]
  rfl

lemma toList_inj {l₁ l₂ : List (Fin d)} (h : (l₁.map fun a => (⟨a, one2⟩ : Σ _ : Fin d, ReaderC.Z2))
    = l₂.map fun a => ⟨a, one2⟩) : l₁ = l₂ := by
  have h' : ∀ l : List (Fin d),
      (l.map fun a => (⟨a, one2⟩ : Σ _ : Fin d, ReaderC.Z2)).map Sigma.fst = l := by
    intro l; induction l <;> simp_all
  have := congrArg (List.map Sigma.fst) h
  rwa [h', h'] at this

/-- The map: a reduced word, read backwards, as a product of generators. -/
def f (u : TreeVertex d) : ReaderC.Word d := (u.1.reverse.map ReaderC.gen).prod

lemma rev_chain (u : TreeVertex d) : u.1.reverse.IsChain (· ≠ ·) :=
  List.isChain_reverse.2 (u.2.imp fun _ _ hab => Ne.symm hab)

lemma f_eq (u : TreeVertex d) : f u = (toWord _ (rev_chain u)).prod := by
  rw [prod_toWord]; rfl

/-- Two reduced reversed lists with the same product are equal (normal form). -/
lemma list_inj {l₁ l₂ : List (Fin d)} (h₁ : l₁.IsChain (· ≠ ·)) (h₂ : l₂.IsChain (· ≠ ·))
    (h : (l₁.map ReaderC.gen).prod = (l₂.map ReaderC.gen).prod) : l₁ = l₂ := by
  classical
  rw [← prod_toWord l₁ h₁, ← prod_toWord l₂ h₂] at h
  have hw : toWord l₁ h₁ = toWord l₂ h₂ := CoprodI.Word.equiv.symm.injective h
  exact toList_inj (congrArg CoprodI.Word.toList hw)

lemma f_inj : Function.Injective (f (d := d)) := by
  intro u v h
  have := list_inj (rev_chain u) (rev_chain v) h
  exact Subtype.ext (List.reverse_injective this)

/-- `f v` for a reversed list `l`: `v` is `l` reversed. -/
lemma f_rec (v : TreeVertex d) (l : List (Fin d)) (hl : l.IsChain (· ≠ ·))
    (h : (l.map ReaderC.gen).prod = f v) : v.1 = l.reverse := by
  have := list_inj hl (rev_chain v) h
  rw [this, List.reverse_reverse]

lemma f_surj : Function.Surjective (f (d := d)) := by
  classical
  intro x
  set w := CoprodI.Word.equiv x with hw
  let l := w.toList.map Sigma.fst
  have hl : l.IsChain (· ≠ ·) := (List.isChain_map _).2 w.chain_ne
  have hwl : toWord l hl = w := by
    ext1
    simp only [toWord, l, List.map_map]
    conv_rhs => rw [← List.map_id w.toList]
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, m⟩ := x
    simp only [Function.comp_apply, id_eq]
    rw [eq_one2 m (w.ne_one _ hx)]
  refine ⟨⟨l.reverse, List.isChain_reverse.2 (hl.imp fun _ _ hab => Ne.symm hab)⟩, ?_⟩
  simp only [f, List.reverse_reverse]
  rw [← prod_toWord l hl, hwl, hw]
  exact (CoprodI.Word.equiv).symm_apply_apply x

lemma f_append (u : TreeVertex d) (c : Fin d) (v : TreeVertex d) (h : v.1 = u.1 ++ [c]) :
    f v = ReaderC.gen c * f u := by
  simp [f, h]

/-- Left multiplication by a generator is a step in the word tree. -/
lemma adj_of_mul (u v : TreeVertex d) (a : Fin d) (h : f v = ReaderC.gen a * f u) :
    treeAdj u v := by
  have hu := rev_chain u
  rcases hl : u.1.reverse with _ | ⟨b, l'⟩
  · have hv := f_rec v [a] (.singleton a) (by rw [h, f, hl]; simp)
    left; refine ⟨a, ?_⟩
    have : u.1 = [] := by simpa using hl
    rw [hv, this]; rfl
  · rw [hl] at hu
    by_cases hab : a = b
    · subst hab
      have hv := f_rec v l' hu.tail (by
        rw [h, f, hl, List.map_cons, List.prod_cons, ← mul_assoc, gen_mul_gen, one_mul])
      right; refine ⟨a, ?_⟩
      have : u.1 = (a :: l').reverse := by rw [← hl, List.reverse_reverse]
      rw [this, hv, List.reverse_cons]
    · have hcl : (a :: b :: l').IsChain (· ≠ ·) := List.isChain_cons_cons.2 ⟨hab, hu⟩
      have hv := f_rec v (a :: b :: l') hcl (by rw [h, f, hl]; simp)
      left; refine ⟨a, ?_⟩
      rw [hv, List.reverse_cons, ← hl, List.reverse_reverse]

lemma f_adj (u v : TreeVertex d) : (ReaderC.tree d).Adj (f u) (f v) ↔ treeAdj u v := by
  unfold ReaderC.tree
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨a, h⟩ | ⟨a, h⟩⟩
    · exact adj_of_mul u v a h
    · exact treeAdj_symm (adj_of_mul v u a h)
  · intro h
    refine ⟨fun e => treeAdj_len h (by rw [f_inj e]), ?_⟩
    rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, f_append u c v hc⟩
    · exact Or.inr ⟨c, f_append v c u hc⟩

end C

theorem bridgeC : BridgeC := by
  intro d _
  exact ⟨isoOfEquiv (Equiv.ofBijective f ⟨f_inj, f_surj⟩) f_adj⟩

/-! ### The ten closures, unconditional -/

theorem ising_A_readingMain : type_of% @ReaderA.readingMain := closure_A_readingMain bridgeA
theorem ising_A_readingPositive : type_of% @ReaderA.readingPositive :=
  closure_A_readingPositive bridgeA
theorem ising_A_readingStrictConverse : type_of% @ReaderA.readingStrictConverse :=
  closure_A_readingStrictConverse bridgeA
theorem ising_B_readingMain : type_of% @ReaderB.readingMain := closure_B_readingMain bridgeB
theorem ising_B_readingPositive : type_of% @ReaderB.readingPositive :=
  closure_B_readingPositive bridgeB
theorem ising_B_readingConverse : type_of% @ReaderB.readingConverse :=
  closure_B_readingConverse bridgeB
theorem ising_C_reading_equivalence : type_of% @ReaderC.reading_equivalence :=
  closure_C_reading_equivalence bridgeC
theorem ising_C_reading_positive : type_of% @ReaderC.reading_positive :=
  closure_C_reading_positive bridgeC
theorem ising_C_reading_converse : type_of% @ReaderC.reading_converse :=
  closure_C_reading_converse bridgeC

end ClosureIsingTree

/-- The tenth: Reader B's existence-and-uniqueness of the free Ising law below the threshold. -/
theorem ClosureIsingTree.ising_B_readingFreeIsingExists_below :
    ∀ (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type} (G : SimpleGraph V)
      (hG : ReaderB.IsRegularTree G d), Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) →
      ∃! μ, ReaderB.IsFreeIsing G (Real.tanh β) μ :=
  ClosureIsing.closure_B_readingFreeIsingExists_below ClosureIsingTree.bridgeB

#print axioms IsingTree.exists_equiv
#print axioms ClosureIsingTree.bridgeA
#print axioms ClosureIsingTree.bridgeB
#print axioms ClosureIsingTree.bridgeC
#print axioms ClosureIsingTree.ising_A_readingMain
#print axioms ClosureIsingTree.ising_A_readingPositive
#print axioms ClosureIsingTree.ising_A_readingStrictConverse
#print axioms ClosureIsingTree.ising_B_readingMain
#print axioms ClosureIsingTree.ising_B_readingPositive
#print axioms ClosureIsingTree.ising_B_readingConverse
#print axioms ClosureIsingTree.ising_B_readingFreeIsingExists_below
#print axioms ClosureIsingTree.ising_C_reading_equivalence
#print axioms ClosureIsingTree.ising_C_reading_positive
#print axioms ClosureIsingTree.ising_C_reading_converse
