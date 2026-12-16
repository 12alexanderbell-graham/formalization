import Mathlib
import Readings.ZetaA
import Readings.ZetaB
import Readings.ZetaC
import ComparatorChallenges.HoffmanBasis
import ComparatorChallenges.ZagierMZV

/-!
# Closure, run 2026-12-16T0027Z, family 382: π/odd zeta, Hoffman basis, Zagier dimensions

Readers `ReaderZetaA/B/C` against OpenAI's frozen
`Hoffman.algebraicIndependent_pi_oddZeta`, `Hoffman.hoffman_basis_rat`, `Hoffman.hoffman_basis_alg`
(`ComparatorChallenges/HoffmanBasis.lean`) and `ZagierMZV.zagier_conjecture`
(`ComparatorChallenges/ZagierMZV.lean`).

Fidelity facts proved here:
* OpenAI's Hoffman `mzv` sums over strictly increasing `m : Fin r → ℕ` with `1/(m i + 1)^(s i)`;
  this is exactly the readers' `0 < m₁ < ⋯ < m_r`, exponent `n_i` on `m_i`, `n_r ≥ 2` (lemma
  `mzv_bridge`, an unconditional identity of `tsum`s via the shift `m ↦ m - 1`). Admissibility
  agrees (`admA`, `admB`, `admC`). Hoffman words: OpenAI's `List Bool` (`true ↦ 2`, `false ↦ 3`)
  are in bijection with the readers' lists over `{2,3}` (`eW`).
* OpenAI's Zagier `multiZeta` uses the OPPOSITE convention (`n₁ > ⋯ > n_k > 0`, first entry ≥ 2):
  as functions `multiZeta s = mzv s.reverse` on admissible `s`; the SETS of weight-`n` values
  agree. This bridge is OpenAI's private library lemma `multiZeta_eq`, taken as hypothesis
  `MultiZetaEqLib` (not proved here). Without it, the readers' Zagier readings are derived from
  the frozen `hoffman_basis_rat` (`zagier_*_of_hoffman`).
-/

namespace TargetO.ZetaMZV
open OAI.NumberTheory.Transcendence.MixedTate

noncomputable abbrev Qb : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- the frozen family -/
noncomputable def F : Option ℕ → ℂ := fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)

theorem frozen_iff : type_of% @Hoffman.algebraicIndependent_pi_oddZeta ↔ AlgebraicIndependent Qb F :=
  Iff.rfl

theorem famA : ReaderZetaA.piOddZeta = F := by
  funext o; cases o <;> simp [ReaderZetaA.piOddZeta, F]

def eB : Option ℕ ≃ ℕ where
  toFun o := o.elim 0 Nat.succ
  invFun n := n.casesOn none some
  left_inv o := by cases o <;> rfl
  right_inv n := by cases n <;> rfl

theorem famB : ReaderZetaB.piOddZeta ∘ eB = F := by
  funext o; cases o <;> simp [ReaderZetaB.piOddZeta, F, eB]

def eC : Option ℕ ≃ Option {n : ℕ // 3 ≤ n ∧ Odd n} :=
  Equiv.optionCongr
  { toFun n := ⟨2 * n + 3, by omega, ⟨n + 1, by ring⟩⟩
    invFun m := (m.1 - 3) / 2
    left_inv n := by simp
    right_inv m := by
      obtain ⟨m, h3, k, rfl⟩ := m
      ext; simp; omega }

theorem famC : ReaderZetaC.oddZetaFamily ∘ eC = F := by
  funext o; cases o <;> simp [ReaderZetaC.oddZetaFamily, F, eC]

theorem iff_rat (f : Option ℕ → ℂ) : AlgebraicIndependent ℚ f ↔ AlgebraicIndependent Qb f :=
  Algebra.IsAlgebraic.algebraicIndependent_iff ℚ Qb

theorem pi_oddzeta_closes_A : type_of% @Hoffman.algebraicIndependent_pi_oddZeta →
    type_of% @ReaderZetaA.reading_pi_oddzeta := by
  intro h; show AlgebraicIndependent _ _; rw [famA]; exact h

theorem pi_oddzeta_A_converse : type_of% @ReaderZetaA.reading_pi_oddzeta →
    type_of% @Hoffman.algebraicIndependent_pi_oddZeta := by
  intro h; have : AlgebraicIndependent Qb ReaderZetaA.piOddZeta := h
  rw [famA] at this; exact this

theorem pi_oddzeta_closes_B : type_of% @Hoffman.algebraicIndependent_pi_oddZeta →
    type_of% @ReaderZetaB.reading_pi_oddzeta := by
  intro h; show AlgebraicIndependent _ _
  rw [← algebraicIndependent_equiv eB, famB]; exact h

theorem pi_oddzeta_B_converse : type_of% @ReaderZetaB.reading_pi_oddzeta →
    type_of% @Hoffman.algebraicIndependent_pi_oddZeta := by
  intro h; have : AlgebraicIndependent Qb ReaderZetaB.piOddZeta := h
  rw [← algebraicIndependent_equiv eB, famB] at this; exact this

theorem pi_oddzeta_closes_C : type_of% @Hoffman.algebraicIndependent_pi_oddZeta →
    type_of% @ReaderZetaC.reading_pi_oddzeta := by
  intro h; show AlgebraicIndependent _ _
  rw [← algebraicIndependent_equiv eC, famC]; exact h

theorem pi_oddzeta_C_converse : type_of% @ReaderZetaC.reading_pi_oddzeta →
    type_of% @Hoffman.algebraicIndependent_pi_oddZeta := by
  intro h; have : AlgebraicIndependent Qb ReaderZetaC.oddZetaFamily := h
  rw [← algebraicIndependent_equiv eC, famC] at this; exact this

theorem rat_A : (type_of% @ReaderZetaA.reading_pi_oddzeta_rat) ↔ (type_of% @ReaderZetaA.reading_pi_oddzeta) :=
  iff_rat _
theorem rat_B : (type_of% @ReaderZetaB.reading_pi_oddzeta_rat) ↔ (type_of% @ReaderZetaB.reading_pi_oddzeta) :=
  Algebra.IsAlgebraic.algebraicIndependent_iff ℚ Qb
theorem rat_C : (type_of% @ReaderZetaC.reading_pi_oddzeta_rat) ↔ (type_of% @ReaderZetaC.reading_pi_oddzeta) :=
  Algebra.IsAlgebraic.algebraicIndependent_iff ℚ Qb

theorem pi_oddzeta_rat_closes_A : type_of% @Hoffman.algebraicIndependent_pi_oddZeta →
    type_of% @ReaderZetaA.reading_pi_oddzeta_rat := fun h => rat_A.mpr (pi_oddzeta_closes_A h)
theorem pi_oddzeta_rat_closes_B : type_of% @Hoffman.algebraicIndependent_pi_oddZeta →
    type_of% @ReaderZetaB.reading_pi_oddzeta_rat := fun h => rat_B.mpr (pi_oddzeta_closes_B h)
theorem pi_oddzeta_rat_closes_C : type_of% @Hoffman.algebraicIndependent_pi_oddZeta →
    type_of% @ReaderZetaC.reading_pi_oddzeta_rat := fun h => rat_C.mpr (pi_oddzeta_closes_C h)
theorem pi_oddzeta_rat_A_converse : type_of% @ReaderZetaA.reading_pi_oddzeta_rat →
    type_of% @Hoffman.algebraicIndependent_pi_oddZeta := fun h => pi_oddzeta_A_converse (rat_A.mp h)
theorem pi_oddzeta_rat_B_converse : type_of% @ReaderZetaB.reading_pi_oddzeta_rat →
    type_of% @Hoffman.algebraicIndependent_pi_oddZeta := fun h => pi_oddzeta_B_converse (rat_B.mp h)
theorem pi_oddzeta_rat_C_converse : type_of% @ReaderZetaC.reading_pi_oddzeta_rat →
    type_of% @Hoffman.algebraicIndependent_pi_oddZeta := fun h => pi_oddzeta_C_converse (rat_C.mp h)
/-! ## Common bridges -/

abbrev W23 : Type := {u : List ℕ // ∀ n ∈ u, n = 2 ∨ n = 3}

/-- OpenAI encodes Hoffman words as `List Bool` (`true ↦ 2`, `false ↦ 3`). -/
def eW : List Bool ≃ W23 where
  toFun w := ⟨Hoffman.digits w, by
    intro n hn; simp only [Hoffman.digits, List.mem_map] at hn
    obtain ⟨b, -, rfl⟩ := hn; cases b <;> simp [Hoffman.digit]⟩
  invFun u := u.1.map (fun n => decide (n = 2))
  left_inv w := by
    simp only [Hoffman.digits, List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left (fun b _ => by cases b <;> simp [Hoffman.digit])
  right_inv u := by
    apply Subtype.ext
    simp only [Hoffman.digits, List.map_map]
    conv_rhs => rw [← List.map_id u.1]
    exact List.map_congr_left (fun n hn => by
      rcases u.2 n hn with rfl | rfl <;> simp [Hoffman.digit])

theorem adm_digits (w : List Bool) : Hoffman.Admissible (Hoffman.digits w) := by
  have h : ∀ n ∈ Hoffman.digits w, n = 2 ∨ n = 3 := (eW w).2
  refine ⟨fun k hk => by rcases h k hk with rfl | rfl <;> norm_num, fun k hk => ?_⟩
  rcases h k (List.mem_of_getLast? hk) with rfl | rfl <;> norm_num

theorem weight_eW (w : List Bool) : (eW w).1.sum = Hoffman.weight w := rfl

/-- Strictly increasing positive tuples ≃ strictly increasing tuples (shift by one). -/
def eM (r : ℕ) : {m : Fin r → ℕ // StrictMono m ∧ ∀ i, 0 < m i} ≃ {m : Fin r → ℕ // StrictMono m} where
  toFun m := ⟨fun i => m.1 i - 1, fun i j hij => by
    have := m.2.1 hij; have := m.2.2 i; have := m.2.2 j; simp only; omega⟩
  invFun m := ⟨fun i => m.1 i + 1, fun i j hij => by have := m.2 hij; simp only; omega,
    fun i => Nat.succ_pos _⟩
  left_inv m := by
    apply Subtype.ext; funext i; have := m.2.2 i; show m.1 i - 1 + 1 = m.1 i; omega
  right_inv m := by apply Subtype.ext; funext i; simp

/-- The readers' real MZV series (A and B) is OpenAI's `Hoffman.mzv`, for every list. -/
theorem mzv_bridge (u : List ℕ) :
    (∑' m : {m : Fin u.length → ℕ // StrictMono m ∧ ∀ i, 0 < m i},
      ∏ i : Fin u.length, (((m.1 i : ℕ) : ℝ) ^ (u.get i))⁻¹) = Hoffman.mzv u := by
  rw [Hoffman.mzv, ← (eM u.length).symm.tsum_eq]
  congr 1; funext m
  simp [Hoffman.mzvTerm, eM]

theorem mzvA (u : List ℕ) : ReaderZetaA.mzv u = (Hoffman.mzv u : ℂ) := by
  simp only [ReaderZetaA.mzv, ReaderZetaA.mzvReal, ReaderZetaA.MZVRange]; rw [mzv_bridge]

theorem mzvB (u : List ℕ) : ReaderZetaB.mzvC u = (Hoffman.mzv u : ℂ) := by
  simp only [ReaderZetaB.mzvC, ReaderZetaB.mzv]; rw [mzv_bridge]

theorem mzvC (u : List ℕ) : ReaderZetaC.MZVsum u = (Hoffman.mzv u : ℂ) := by
  rw [← mzv_bridge, Complex.ofReal_tsum, ReaderZetaC.MZVsum]
  congr 1; funext m; push_cast; simp

theorem MZVC (u : List ℕ) (h : Hoffman.Admissible u) : ReaderZetaC.MZV u = (Hoffman.mzv u : ℂ) := by
  unfold ReaderZetaC.MZV; split_ifs with h'
  · exact mzvC u
  · exact absurd h h'

theorem admA (u : List ℕ) : ReaderZetaA.Admissible u ↔ Hoffman.Admissible u := Iff.rfl
theorem admC (u : List ℕ) : ReaderZetaC.Admissible u ↔ Hoffman.Admissible u := Iff.rfl

theorem admB (u : List ℕ) : ReaderZetaB.IsAllowed u ↔ Hoffman.Admissible u := by
  induction u using List.reverseRecOn with
  | nil => simp [ReaderZetaB.IsAllowed, Hoffman.Admissible]
  | append_singleton l a _ =>
    simp only [ReaderZetaB.IsAllowed, ReaderZetaB.IsAdmissible, Hoffman.Admissible,
      List.getLast?_concat, Option.some.injEq, forall_eq', ne_eq, List.append_eq_nil_iff,
      List.cons_ne_nil, and_false, not_false_eq_true, List.getLast_concat, exists_const,
      true_and, false_or]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun k hk => h1 k hk, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun k hk => h1 k hk, h2⟩

/-- The frozen set of all MZVs (as a set in ℂ) and of weight `n`. -/
def S : Set ℂ := {z | ∃ s, Hoffman.Admissible s ∧ (Hoffman.mzv s : ℂ) = z}
def Sw (n : ℕ) : Set ℂ := {z | ∃ s, Hoffman.Admissible s ∧ s.sum = n ∧ (Hoffman.mzv s : ℂ) = z}

theorem SA : ReaderZetaA.allMZV = S := by
  ext z; simp [ReaderZetaA.allMZV, S, mzvA, admA]
theorem SwA (n : ℕ) : ReaderZetaA.mzvOfWeight n = Sw n := by
  ext z; simp [ReaderZetaA.mzvOfWeight, Sw, mzvA, admA, ReaderZetaA.weight, and_assoc]
theorem SB : ReaderZetaB.mzvSet = S := by
  ext z; simp [ReaderZetaB.mzvSet, S, mzvB, admB, eq_comm]
theorem SwB (n : ℕ) : ReaderZetaB.mzvSetW n = Sw n := by
  ext z; simp [ReaderZetaB.mzvSetW, Sw, mzvB, admB, eq_comm, ReaderZetaB.weight]
theorem SC : ReaderZetaC.MZVset = S := by
  ext z; simp only [ReaderZetaC.MZVset, S, Set.mem_ofPred_eq, admC]
  constructor
  · rintro ⟨u, h, rfl⟩; exact ⟨u, h, by rw [MZVC u h]⟩
  · rintro ⟨u, h, rfl⟩; exact ⟨u, h, by rw [MZVC u h]⟩
theorem SwC (n : ℕ) : ReaderZetaC.MZVset_wt n = Sw n := by
  ext z; simp only [ReaderZetaC.MZVset_wt, Sw, Set.mem_ofPred_eq, admC, ReaderZetaC.weight]
  constructor
  · rintro ⟨u, h, hw, rfl⟩; exact ⟨u, h, hw, by rw [MZVC u h]⟩
  · rintro ⟨u, h, hw, rfl⟩; exact ⟨u, h, hw, by rw [MZVC u h]⟩

/-- Generic Hoffman family over the word type `W23`. -/
noncomputable def hW (u : W23) : ℂ := (Hoffman.mzv u.1 : ℂ)

theorem hW_comp : hW ∘ eW = Hoffman.hoffman := rfl

theorem range_hW : Set.range hW = Set.range Hoffman.hoffman := by
  rw [← hW_comp, Set.range_comp, eW.range_eq_univ, Set.image_univ]

theorem range_hW_wt (n : ℕ) : Set.range (fun u : {u : W23 // u.1.sum = n} => hW u.1) =
    Hoffman.hoffman '' {w | Hoffman.weight w = n} := by
  ext z; constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    refine ⟨eW.symm u, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, ← weight_eW, Equiv.apply_symm_apply]; exact hu
    · rw [← hW_comp]; simp
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨eW w, hw⟩, rfl⟩

theorem range_sub_S : Set.range Hoffman.hoffman ⊆ S := by
  rintro _ ⟨w, rfl⟩; exact ⟨_, adm_digits w, rfl⟩

/-- What the frozen `HoffmanBasisOver E` says, transported to `W23`. -/
theorem frozen_unpack (E : Type) [Field E] [Algebra E ℂ] (h : Hoffman.HoffmanBasisOver E) :
    LinearIndependent E hW ∧ Submodule.span E (Set.range hW) = Submodule.span E S ∧
    Submodule.span E S = Subalgebra.toSubmodule (Algebra.adjoin E S) ∧
    ∀ n, LinearIndependent E (fun u : {u : W23 // u.1.sum = n} => hW u.1) ∧
      Submodule.span E (Set.range (fun u : {u : W23 // u.1.sum = n} => hW u.1)) =
        Submodule.span E (Sw n) := by
  obtain ⟨hli, halg, hw⟩ := h
  have hli' : LinearIndependent E hW := (linearIndependent_equiv eW).mp (by rw [hW_comp]; exact hli)
  have h1 : Submodule.span E S ≤ Subalgebra.toSubmodule (Algebra.adjoin E S) :=
    Submodule.span_le.mpr (Algebra.subset_adjoin)
  have h2 : Subalgebra.toSubmodule (Algebra.adjoin E S) ≤ Submodule.span E S := by
    have : Subalgebra.toSubmodule (Algebra.adjoin E S) = Submodule.span E (Set.range Hoffman.hoffman) :=
      halg
    rw [this]; exact Submodule.span_mono range_sub_S
  have h3 : Submodule.span E S = Subalgebra.toSubmodule (Algebra.adjoin E S) := le_antisymm h1 h2
  refine ⟨hli', ?_, h3, fun n => ⟨hli'.comp _ Subtype.val_injective, ?_⟩⟩
  · rw [range_hW, h3]; exact halg.symm
  · rw [range_hW_wt]; exact (hw n).1.symm


/-! ## Counting Hoffman words -/

theorem weight_cons (b : Bool) (w : List Bool) :
    Hoffman.weight (b :: w) = Hoffman.digit b + Hoffman.weight w := by
  simp [Hoffman.weight, Hoffman.digits]

theorem weight_eq_zero (w : List Bool) : Hoffman.weight w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [Hoffman.weight, Hoffman.digits]
  | cons b w => rw [weight_cons]; cases b <;> simp [Hoffman.digit]

def Wf : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => ∅
  | 2 => {[true]}
  | n + 3 => (Wf (n + 1)).map ⟨List.cons true, List.cons_injective⟩ ∪
      (Wf n).map ⟨List.cons false, List.cons_injective⟩

theorem mem_Wf (w : List Bool) (n : ℕ) : w ∈ Wf n ↔ Hoffman.weight w = n := by
  induction w generalizing n with
  | nil =>
    have h0 : Hoffman.weight [] = 0 := rfl
    rw [h0]
    match n with
    | 0 => simp [Wf]
    | 1 => simp [Wf]
    | 2 => simp [Wf]
    | n + 3 => simp [Wf]
  | cons b w ih =>
    rw [weight_cons]
    match n with
    | 0 => cases b <;> simp [Wf, Hoffman.digit]
    | 1 => cases b <;> simp [Wf, Hoffman.digit] <;> omega
    | 2 => cases b <;> simp [Wf, Hoffman.digit, weight_eq_zero] <;> omega
    | n + 3 =>
      cases b <;> simp [Wf, Hoffman.digit, ih] <;> omega

theorem card_Wf (n : ℕ) : (Wf n).card = ZagierMZV.zagierDim n := by
  induction n using ZagierMZV.zagierDim.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 n ih1 ih2 =>
    rw [Wf, ZagierMZV.zagierDim, Finset.card_union_of_disjoint, Finset.card_map,
      Finset.card_map, ih1, ih2]
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, hy⟩ := hb
    simp at hy

open PowerSeries in
/-- Copied from OpenAI's library proof (`ZagierMZV.lean`, private `coeff_eq`). -/
theorem coeff_inv_eq (n : ℕ) :
    coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) = (ZagierMZV.zagierDim n : ℚ) := by
  let P := (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹
  have hp : (1 - X ^ 2 - X ^ 3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h (m : ℕ) := congrArg (coeff m) hp
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one] at h
  change coeff n P = _
  have h0 : coeff 0 P = 1 := by simpa using h 0
  induction n using ZagierMZV.zagierDim.induct with
  | case1 => simpa [ZagierMZV.zagierDim] using h0
  | case2 => simpa [ZagierMZV.zagierDim] using h 1
  | case3 => simpa [ZagierMZV.zagierDim, h0, sub_eq_zero] using h 2
  | case4 n ih1 ih2 =>
    have hn := h (n + 3)
    rw [ZagierMZV.zagierDim, Nat.cast_add, ← ih1, ← ih2]
    simp [show 2 ≤ n + 3 by omega] at hn
    linarith

open PowerSeries in
theorem mk_zagier_eq_inv :
    PowerSeries.mk (fun n => (ZagierMZV.zagierDim n : ℚ)) = (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹ := by
  ext n; rw [coeff_mk, coeff_inv_eq]

open PowerSeries in
theorem mk_mul_eq_one_iff (d : ℕ → ℕ) :
    PowerSeries.mk (fun n => (d n : ℚ)) * (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ) = 1 ↔
      ∀ n, d n = ZagierMZV.zagierDim n := by
  have hc : constantCoeff (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ) ≠ 0 := by simp
  constructor
  · intro h n
    have : PowerSeries.mk (fun n => (d n : ℚ)) = (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹ :=
      (PowerSeries.eq_inv_iff_mul_eq_one hc).mpr h
    have h2 := congrArg (coeff n) this
    rw [coeff_mk, coeff_inv_eq] at h2
    exact_mod_cast h2
  · intro h
    have : (fun n => (d n : ℚ)) = fun n => (ZagierMZV.zagierDim n : ℚ) := by
      funext n; rw [h n]
    rw [this, mk_zagier_eq_inv]
    exact PowerSeries.inv_mul_cancel _ hc

theorem finrank_hoffman_wt (E : Type) [Field E] [Algebra E ℂ]
    (hli : LinearIndependent E Hoffman.hoffman) (n : ℕ) :
    Module.finrank E (Submodule.span E (Hoffman.hoffman '' {w | Hoffman.weight w = n})) =
      ZagierMZV.zagierDim n := by
  have hs : {w | Hoffman.weight w = n} = ((Wf n : Finset (List Bool)) : Set (List Bool)) := by
    ext w; simp [mem_Wf]
  have hli' : LinearIndependent E (fun w : Wf n => Hoffman.hoffman w.1) :=
    hli.comp _ Subtype.val_injective
  have hr : Set.range (fun w : Wf n => Hoffman.hoffman w.1) =
      Hoffman.hoffman '' {w | Hoffman.weight w = n} := by
    rw [hs]; ext z; simp
  rw [← hr, finrank_span_eq_card hli', Fintype.card_coe, card_Wf]

/-- Converse unpacking: the readers' content implies the frozen `HoffmanBasisOver E`. -/
theorem frozen_of (E : Type) [Field E] [Algebra E ℂ] (hli : LinearIndependent E hW)
    (hspan : Submodule.span E (Set.range hW) = Subalgebra.toSubmodule (Algebra.adjoin E S))
    (hw : ∀ n, Submodule.span E (Set.range (fun u : {u : W23 // u.1.sum = n} => hW u.1)) =
        Submodule.span E (Sw n)) : Hoffman.HoffmanBasisOver E := by
  have hli' : LinearIndependent E Hoffman.hoffman := by
    rw [← hW_comp]; exact (linearIndependent_equiv eW).mpr hli
  refine ⟨hli', ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [← range_hW]; exact hspan.symm
  · rw [← range_hW_wt]; exact (hw n).symm
  · have : Hoffman.mzvSpace E n = Submodule.span E (Hoffman.hoffman '' {w | Hoffman.weight w = n}) := by
      rw [← range_hW_wt]; exact (hw n).symm
    rw [this, finrank_hoffman_wt E hli' n, coeff_inv_eq]

/-! ## Hoffman: reader A -/

theorem hA : (ReaderZetaA.hoffman : W23 → ℂ) = hW := funext fun u => mzvA u.1

theorem A_of_frozen (E : Type) [Field E] [Algebra E ℂ] (h : Hoffman.HoffmanBasisOver E) :
    ReaderZetaA.HoffmanBasisStatement E ∧ ReaderZetaA.HoffmanWeightStatement E := by
  obtain ⟨h1, h2, h3, h4⟩ := frozen_unpack E h
  refine ⟨⟨?_, ?_, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · show LinearIndependent E (ReaderZetaA.hoffman : W23 → ℂ); rw [hA]; exact h1
  · show Submodule.span E (Set.range (ReaderZetaA.hoffman : W23 → ℂ)) = _
    rw [hA, SA]; exact h2
  · rw [SA]; exact h3
  · show LinearIndependent E (fun u : {u : W23 // u.1.sum = w} => ReaderZetaA.hoffman u.1)
    rw [hA]; exact (h4 w).1
  · show Submodule.span E (Set.range (fun u : {u : W23 // u.1.sum = w} => ReaderZetaA.hoffman u.1)) = _
    rw [hA, SwA]; exact (h4 w).2

theorem frozen_of_A (E : Type) [Field E] [Algebra E ℂ]
    (h : ReaderZetaA.HoffmanBasisStatement E ∧ ReaderZetaA.HoffmanWeightStatement E) :
    Hoffman.HoffmanBasisOver E := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine frozen_of E ?_ ?_ fun n => ?_
  · have : LinearIndependent E (ReaderZetaA.hoffman : W23 → ℂ) := h1
    rwa [hA] at this
  · have : Submodule.span E (Set.range (ReaderZetaA.hoffman : W23 → ℂ)) = _ := h2
    rw [hA, SA] at this; rw [SA] at h3; exact this.trans h3
  · have : Submodule.span E (Set.range (fun u : {u : W23 // u.1.sum = n} =>
        ReaderZetaA.hoffman u.1)) = _ := (h4 n).2
    rwa [hA, SwA] at this

theorem hoffman_basis_closes_A : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @Hoffman.hoffman_basis_alg → type_of% @ReaderZetaA.reading_hoffman_basis :=
  fun hr ha => ⟨(A_of_frozen ℚ hr).1, (A_of_frozen _ ha).1⟩

theorem hoffman_weight_closes_A : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @Hoffman.hoffman_basis_alg → type_of% @ReaderZetaA.reading_hoffman_weight :=
  fun hr ha => ⟨(A_of_frozen ℚ hr).2, (A_of_frozen _ ha).2⟩

theorem hoffman_A_converse_rat : type_of% @ReaderZetaA.reading_hoffman_basis →
    type_of% @ReaderZetaA.reading_hoffman_weight → type_of% @Hoffman.hoffman_basis_rat :=
  fun hb hw => frozen_of_A ℚ ⟨hb.1, hw.1⟩

theorem hoffman_A_converse_alg : type_of% @ReaderZetaA.reading_hoffman_basis →
    type_of% @ReaderZetaA.reading_hoffman_weight → type_of% @Hoffman.hoffman_basis_alg :=
  fun hb hw => frozen_of_A _ ⟨hb.2, hw.2⟩


/-! ## Hoffman: reader B -/

theorem hB : (ReaderZetaB.hoff : W23 → ℂ) = hW := funext fun u => mzvB u.1

theorem B_of_frozen (E : Type) [Field E] [Algebra E ℂ] (h : Hoffman.HoffmanBasisOver E) :
    ReaderZetaB.HoffmanStatement E := by
  obtain ⟨h1, h2, h3, h4⟩ := frozen_unpack E h
  refine ⟨⟨?_, ?_⟩, fun w => ⟨?_, ?_⟩⟩
  · show LinearIndependent E (ReaderZetaB.hoff : W23 → ℂ); rw [hB]; exact h1
  · show Submodule.span E (Set.range (ReaderZetaB.hoff : W23 → ℂ)) = _
    rw [hB, SB]; exact h2.trans h3
  · show LinearIndependent E (fun u : {u : W23 // u.1.sum = w} => ReaderZetaB.hoff u.1)
    rw [hB]; exact (h4 w).1
  · show Submodule.span E (Set.range (fun u : {u : W23 // u.1.sum = w} => ReaderZetaB.hoff u.1)) = _
    rw [hB, SwB]; exact (h4 w).2

theorem frozen_of_B (E : Type) [Field E] [Algebra E ℂ] (h : ReaderZetaB.HoffmanStatement E) :
    Hoffman.HoffmanBasisOver E := by
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  refine frozen_of E ?_ ?_ fun n => ?_
  · have : LinearIndependent E (ReaderZetaB.hoff : W23 → ℂ) := h1
    rwa [hB] at this
  · have : Submodule.span E (Set.range (ReaderZetaB.hoff : W23 → ℂ)) = _ := h2
    rwa [hB, SB] at this
  · have : Submodule.span E (Set.range (fun u : {u : W23 // u.1.sum = n} =>
        ReaderZetaB.hoff u.1)) = _ := (h4 n).2
    rwa [hB, SwB] at this

theorem hoffman_basis_closes_B : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @Hoffman.hoffman_basis_alg → type_of% @ReaderZetaB.reading_hoffman_basis :=
  fun hr ha => ⟨B_of_frozen ℚ hr, B_of_frozen _ ha⟩

theorem hoffman_weight_closes_B : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @Hoffman.hoffman_basis_alg → type_of% @ReaderZetaB.reading_hoffman_weight :=
  fun hr ha => ⟨(B_of_frozen ℚ hr).2, (B_of_frozen _ ha).2⟩

theorem hoffman_B_converse_rat : type_of% @ReaderZetaB.reading_hoffman_basis →
    type_of% @Hoffman.hoffman_basis_rat := fun hb => frozen_of_B ℚ hb.1

theorem hoffman_B_converse_alg : type_of% @ReaderZetaB.reading_hoffman_basis →
    type_of% @Hoffman.hoffman_basis_alg := fun hb => frozen_of_B _ hb.2

/-! ## Hoffman: reader C -/

theorem adm_W (u : W23) : Hoffman.Admissible u.1 := by
  refine ⟨fun k hk => by rcases u.2 k hk with rfl | rfl <;> norm_num, fun k hk => ?_⟩
  rcases u.2 k (List.mem_of_getLast? hk) with rfl | rfl <;> norm_num

theorem hC : (fun u : W23 => ReaderZetaC.MZV u.1) = hW := funext fun u => MZVC u.1 (adm_W u)

def eCk (k : ℕ) : {u : W23 // u.1.sum = k} ≃ ReaderZetaC.HoffWordsWt k where
  toFun u := ⟨u.1.1, u.1.2, u.2⟩
  invFun u := ⟨⟨u.1, u.2.1⟩, u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hCk (k : ℕ) : (fun u : ReaderZetaC.HoffWordsWt k => ReaderZetaC.MZV u.1) ∘ eCk k =
    fun u : {u : W23 // u.1.sum = k} => hW u.1 := by
  funext u; exact MZVC u.1.1 (adm_W u.1)

theorem C_basis_of_frozen (E : Type) [Field E] [Algebra E ℂ] (h : Hoffman.HoffmanBasisOver E) :
    LinearIndependent E (fun w : ReaderZetaC.HoffWords => ReaderZetaC.MZV w.1) ∧
    Submodule.span E (Set.range (fun w : ReaderZetaC.HoffWords => ReaderZetaC.MZV w.1)) =
      (Algebra.adjoin E ReaderZetaC.MZVset).toSubmodule := by
  obtain ⟨h1, h2, h3, -⟩ := frozen_unpack E h
  refine ⟨?_, ?_⟩
  · show LinearIndependent E (fun u : W23 => ReaderZetaC.MZV u.1); rw [hC]; exact h1
  · show Submodule.span E (Set.range (fun u : W23 => ReaderZetaC.MZV u.1)) = _
    rw [hC, SC]; exact h2.trans h3

theorem C_weight_of_frozen (E : Type) [Field E] [Algebra E ℂ] (h : Hoffman.HoffmanBasisOver E)
    (k : ℕ) :
    LinearIndependent E (fun w : ReaderZetaC.HoffWordsWt k => ReaderZetaC.MZV w.1) ∧
    Submodule.span E (Set.range (fun w : ReaderZetaC.HoffWordsWt k => ReaderZetaC.MZV w.1)) =
      Submodule.span E (ReaderZetaC.MZVset_wt k) := by
  obtain ⟨-, -, -, h4⟩ := frozen_unpack E h
  refine ⟨?_, ?_⟩
  · rw [← linearIndependent_equiv (eCk k), hCk]; exact (h4 k).1
  · rw [← EquivLike.range_comp _ (eCk k), hCk, SwC]; exact (h4 k).2

theorem frozen_of_C (E : Type) [Field E] [Algebra E ℂ]
    (hb : LinearIndependent E (fun w : ReaderZetaC.HoffWords => ReaderZetaC.MZV w.1) ∧
      Submodule.span E (Set.range (fun w : ReaderZetaC.HoffWords => ReaderZetaC.MZV w.1)) =
        (Algebra.adjoin E ReaderZetaC.MZVset).toSubmodule)
    (hw : ∀ k, Submodule.span E (Set.range (fun w : ReaderZetaC.HoffWordsWt k => ReaderZetaC.MZV w.1)) =
      Submodule.span E (ReaderZetaC.MZVset_wt k)) :
    Hoffman.HoffmanBasisOver E := by
  obtain ⟨h1, h2⟩ := hb
  refine frozen_of E ?_ ?_ fun n => ?_
  · have : LinearIndependent E (fun u : W23 => ReaderZetaC.MZV u.1) := h1
    rwa [hC] at this
  · have : Submodule.span E (Set.range (fun u : W23 => ReaderZetaC.MZV u.1)) = _ := h2
    rwa [hC, SC] at this
  · have := hw n
    rwa [← EquivLike.range_comp _ (eCk n), hCk, SwC] at this

theorem hoffman_basis_rat_closes_C : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @ReaderZetaC.reading_hoffman_basis_rat := C_basis_of_frozen ℚ
theorem hoffman_basis_Qbar_closes_C : type_of% @Hoffman.hoffman_basis_alg →
    type_of% @ReaderZetaC.reading_hoffman_basis_Qbar := C_basis_of_frozen _
theorem hoffman_weight_rat_closes_C : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @ReaderZetaC.reading_hoffman_weight_rat := C_weight_of_frozen ℚ
theorem hoffman_weight_Qbar_closes_C : type_of% @Hoffman.hoffman_basis_alg →
    type_of% @ReaderZetaC.reading_hoffman_weight_Qbar := C_weight_of_frozen _

theorem hoffman_C_converse_rat : type_of% @ReaderZetaC.reading_hoffman_basis_rat →
    type_of% @ReaderZetaC.reading_hoffman_weight_rat → type_of% @Hoffman.hoffman_basis_rat :=
  fun hb hw => frozen_of_C ℚ hb fun k => (hw k).2
theorem hoffman_C_converse_alg : type_of% @ReaderZetaC.reading_hoffman_basis_Qbar →
    type_of% @ReaderZetaC.reading_hoffman_weight_Qbar → type_of% @Hoffman.hoffman_basis_alg :=
  fun hb hw => frozen_of_C _ hb fun k => (hw k).2

/-! ## Zagier -/

/-- Exact type of OpenAI's library lemma `multiZeta_eq` (private), file
`OAI/NumberTheory/Transcendence/MixedTate/ZagierMZV.lean`, line 128: the frozen `multiZeta`
(largest summation index on the FIRST entry) is OpenAI's Hoffman `mzv` of the reversed index. -/
def MultiZetaEqLib : Prop :=
  ∀ {s : List ℕ}, ZagierMZV.AdmissibleIndex s → ZagierMZV.multiZeta s = Hoffman.mzv s.reverse

/-- Copied from OpenAI's library (`admissible_reverse`). -/
theorem admissible_reverse (s : List ℕ) :
    Hoffman.Admissible s.reverse ↔ ZagierMZV.AdmissibleIndex s := by
  cases s with
  | nil => simp [ZagierMZV.AdmissibleIndex, Hoffman.Admissible]
  | cons k s =>
    rw [List.reverse_cons, ZagierMZV.AdmissibleIndex]
    constructor
    · rintro ⟨hpos, hlast⟩
      exact ⟨hlast k (by simp), fun i hi => hpos i (by simp [hi])⟩
    · rintro ⟨hk, hs⟩
      constructor
      · intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact hs i (List.mem_reverse.mp h)
        · exact (List.mem_singleton.mp h).symm ▸ (by omega : 0 < k)
      · intro i hi
        simp at hi
        omega

/-- Adapted from OpenAI's library (`finrank_eq`), with `multiZeta_eq` as hypothesis. -/
theorem finrank_eq (hb : MultiZetaEqLib) (n : ℕ) :
    Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight n) = Module.finrank ℚ (Submodule.span ℚ (Sw n)) := by
  let f := (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
  have hf : Function.Injective f := Complex.ofReal_injective
  rw [(Submodule.equivMapOfInjective f hf (ZagierMZV.mzvSpanOfWeight n)).finrank_eq]
  have he : f '' ZagierMZV.mzvSetOfWeight n = Sw n := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, ⟨ha, hw⟩, rfl⟩, rfl⟩
      exact ⟨s.reverse, (admissible_reverse s).mpr ha, by simpa [ZagierMZV.weight] using hw,
        congrArg Complex.ofReal (hb ha).symm⟩
    · rintro ⟨s, ha, hw, rfl⟩
      have h : ZagierMZV.AdmissibleIndex s.reverse := (admissible_reverse _).mp (by simpa)
      refine ⟨ZagierMZV.multiZeta s.reverse, ⟨s.reverse, ⟨h, by simpa [ZagierMZV.weight]⟩, rfl⟩, ?_⟩
      rw [hb h, List.reverse_reverse]
      rfl
  rw [ZagierMZV.mzvSpanOfWeight, Submodule.map_span, he]

theorem zagier_iff (hb : MultiZetaEqLib) : type_of% @ZagierMZV.zagier_conjecture ↔
    ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n := by
  constructor
  · intro h n; rw [← finrank_eq hb]; exact h n
  · intro h n; rw [finrank_eq hb]; exact h n

/-- `hoffman_basis_rat` alone (no bridge) gives the dimension formula for the
readers' (= Hoffman-convention) MZVs. -/
theorem dims_of_hoffman_rat (h : type_of% @Hoffman.hoffman_basis_rat) (n : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n := by
  have := (h.2.2 n).2
  rw [coeff_inv_eq] at this
  exact_mod_cast this

theorem zagierSeq_eq (n : ℕ) : ReaderZetaA.zagierSeq n = ZagierMZV.zagierDim n := by
  induction n using ZagierMZV.zagierDim.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 n ih1 ih2 => rw [ReaderZetaA.zagierSeq, ZagierMZV.zagierDim, ih1, ih2]

theorem zd_pos (n : ℕ) (hn : n ≠ 1) : 0 < ZagierMZV.zagierDim n := by
  induction n using ZagierMZV.zagierDim.induct with
  | case1 => decide
  | case2 => exact absurd rfl hn
  | case3 => decide
  | case4 n ih1 ih2 =>
    rw [ZagierMZV.zagierDim]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · decide
    · have := ih1 (by omega); omega

theorem Sw_one : Sw 1 = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨s, ⟨hpos, hlast⟩, hsum, -⟩
  match s, hpos, hlast, hsum with
  | [], _, _, hsum => simp at hsum
  | [a], _, hlast, hsum =>
    simp at hsum; subst hsum; have := hlast 1 (by simp); omega
  | a :: b :: t, hpos, _, hsum =>
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    simp at hsum; omega

theorem fd_of_dims (h : ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n)
    (n : ℕ) : FiniteDimensional ℚ (Submodule.span ℚ (Sw n)) := by
  by_cases hn : n = 1
  · subst hn; rw [Sw_one, Submodule.span_empty]; infer_instance
  · exact Module.finite_of_finrank_pos (by rw [h n]; exact zd_pos n hn)

/-- Reader A's Zagier content from the dimension statement on the Hoffman-convention sets. -/
theorem A_zagier_of_dims (h : ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n) :
    type_of% @ReaderZetaA.reading_zagier := by
  have hd : ∀ w, ReaderZetaA.mzvDim w = ZagierMZV.zagierDim w := fun w => by
    rw [ReaderZetaA.mzvDim, SwA, h]
  exact ⟨fun w => by rw [hd, zagierSeq_eq], (mk_mul_eq_one_iff _).mpr hd⟩

theorem dims_of_A (h : type_of% @ReaderZetaA.reading_zagier) :
    ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n := fun n => by
  have := h.1 n; rw [ReaderZetaA.mzvDim, SwA, zagierSeq_eq] at this; exact this

theorem B_zagier_of_dims (h : ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n) :
    type_of% @ReaderZetaB.reading_zagier := by
  have hd : ∀ w, ReaderZetaB.dW w = ZagierMZV.zagierDim w := fun w => by
    rw [ReaderZetaB.dW, SwB, h]
  refine ⟨fun w => ?_, (mk_mul_eq_one_iff _).mpr hd⟩
  rw [SwB]; exact fd_of_dims h w

theorem B_zagier_rec_of_dims (h : ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n) :
    type_of% @ReaderZetaB.reading_zagier_rec := by
  have hd : ∀ w, ReaderZetaB.dW w = ZagierMZV.zagierDim w := fun w => by
    rw [ReaderZetaB.dW, SwB, h]
  refine ⟨by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl, fun w => by rw [hd, hd, hd]; rfl⟩

theorem dims_of_B (h : type_of% @ReaderZetaB.reading_zagier) :
    ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n := fun n => by
  have := (mk_mul_eq_one_iff _).mp h.2 n; rw [ReaderZetaB.dW, SwB] at this; exact this

theorem dims_of_B_rec (h : type_of% @ReaderZetaB.reading_zagier_rec) :
    ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hd : ∀ n, ReaderZetaB.dW n = ZagierMZV.zagierDim n := by
    intro n
    induction n using ZagierMZV.zagierDim.induct with
    | case1 => exact h0
    | case2 => exact h1
    | case3 => exact h2
    | case4 n ih1 ih2 => rw [h3, ih1, ih2, ZagierMZV.zagierDim]
  intro n; have := hd n; rw [ReaderZetaB.dW, SwB] at this; exact this

theorem C_zagier_of_dims (h : ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n) :
    type_of% @ReaderZetaC.reading_zagier := by
  have hd : ∀ w, ReaderZetaC.zagierDim w = ZagierMZV.zagierDim w := fun w => by
    rw [ReaderZetaC.zagierDim, ← h w, ← SwC]; rfl
  exact (mk_mul_eq_one_iff _).mpr hd

theorem dims_of_C (h : type_of% @ReaderZetaC.reading_zagier) :
    ∀ n, Module.finrank ℚ (Submodule.span ℚ (Sw n)) = ZagierMZV.zagierDim n := fun n => by
  have := (mk_mul_eq_one_iff _).mp h n; rw [ReaderZetaC.zagierDim] at this
  rw [← SwC]; exact this

/-- frozen Zagier ⇒ readings (given the library bridge `multiZeta_eq`). -/
theorem zagier_closes_A (hb : MultiZetaEqLib) : type_of% @ZagierMZV.zagier_conjecture →
    type_of% @ReaderZetaA.reading_zagier := fun h => A_zagier_of_dims ((zagier_iff hb).mp h)
theorem zagier_closes_B (hb : MultiZetaEqLib) : type_of% @ZagierMZV.zagier_conjecture →
    type_of% @ReaderZetaB.reading_zagier := fun h => B_zagier_of_dims ((zagier_iff hb).mp h)
theorem zagier_rec_closes_B (hb : MultiZetaEqLib) : type_of% @ZagierMZV.zagier_conjecture →
    type_of% @ReaderZetaB.reading_zagier_rec := fun h => B_zagier_rec_of_dims ((zagier_iff hb).mp h)
theorem zagier_closes_C (hb : MultiZetaEqLib) : type_of% @ZagierMZV.zagier_conjecture →
    type_of% @ReaderZetaC.reading_zagier := fun h => C_zagier_of_dims ((zagier_iff hb).mp h)

/-- readings ⇒ frozen Zagier (given the same bridge). -/
theorem zagier_A_converse (hb : MultiZetaEqLib) : type_of% @ReaderZetaA.reading_zagier →
    type_of% @ZagierMZV.zagier_conjecture := fun h => (zagier_iff hb).mpr (dims_of_A h)
theorem zagier_B_converse (hb : MultiZetaEqLib) : type_of% @ReaderZetaB.reading_zagier →
    type_of% @ZagierMZV.zagier_conjecture := fun h => (zagier_iff hb).mpr (dims_of_B h)
theorem zagier_rec_B_converse (hb : MultiZetaEqLib) : type_of% @ReaderZetaB.reading_zagier_rec →
    type_of% @ZagierMZV.zagier_conjecture := fun h => (zagier_iff hb).mpr (dims_of_B_rec h)
theorem zagier_C_converse (hb : MultiZetaEqLib) : type_of% @ReaderZetaC.reading_zagier →
    type_of% @ZagierMZV.zagier_conjecture := fun h => (zagier_iff hb).mpr (dims_of_C h)

/-- The readers' Zagier readings follow from the frozen `hoffman_basis_rat` with no bridge. -/
theorem zagier_A_of_hoffman : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @ReaderZetaA.reading_zagier := fun h => A_zagier_of_dims (dims_of_hoffman_rat h)
theorem zagier_B_of_hoffman : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @ReaderZetaB.reading_zagier := fun h => B_zagier_of_dims (dims_of_hoffman_rat h)
theorem zagier_rec_B_of_hoffman : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @ReaderZetaB.reading_zagier_rec := fun h => B_zagier_rec_of_dims (dims_of_hoffman_rat h)
theorem zagier_C_of_hoffman : type_of% @Hoffman.hoffman_basis_rat →
    type_of% @ReaderZetaC.reading_zagier := fun h => C_zagier_of_dims (dims_of_hoffman_rat h)


end TargetO.ZetaMZV

#print axioms TargetO.ZetaMZV.frozen_iff
#print axioms TargetO.ZetaMZV.pi_oddzeta_closes_A
#print axioms TargetO.ZetaMZV.pi_oddzeta_A_converse
#print axioms TargetO.ZetaMZV.pi_oddzeta_closes_B
#print axioms TargetO.ZetaMZV.pi_oddzeta_B_converse
#print axioms TargetO.ZetaMZV.pi_oddzeta_closes_C
#print axioms TargetO.ZetaMZV.pi_oddzeta_C_converse
#print axioms TargetO.ZetaMZV.rat_A
#print axioms TargetO.ZetaMZV.rat_B
#print axioms TargetO.ZetaMZV.rat_C
#print axioms TargetO.ZetaMZV.pi_oddzeta_rat_closes_A
#print axioms TargetO.ZetaMZV.pi_oddzeta_rat_closes_B
#print axioms TargetO.ZetaMZV.pi_oddzeta_rat_closes_C
#print axioms TargetO.ZetaMZV.pi_oddzeta_rat_A_converse
#print axioms TargetO.ZetaMZV.pi_oddzeta_rat_B_converse
#print axioms TargetO.ZetaMZV.pi_oddzeta_rat_C_converse
#print axioms TargetO.ZetaMZV.mzv_bridge
#print axioms TargetO.ZetaMZV.hoffman_basis_closes_A
#print axioms TargetO.ZetaMZV.hoffman_weight_closes_A
#print axioms TargetO.ZetaMZV.hoffman_A_converse_rat
#print axioms TargetO.ZetaMZV.hoffman_A_converse_alg
#print axioms TargetO.ZetaMZV.hoffman_basis_closes_B
#print axioms TargetO.ZetaMZV.hoffman_weight_closes_B
#print axioms TargetO.ZetaMZV.hoffman_B_converse_rat
#print axioms TargetO.ZetaMZV.hoffman_B_converse_alg
#print axioms TargetO.ZetaMZV.hoffman_basis_rat_closes_C
#print axioms TargetO.ZetaMZV.hoffman_basis_Qbar_closes_C
#print axioms TargetO.ZetaMZV.hoffman_weight_rat_closes_C
#print axioms TargetO.ZetaMZV.hoffman_weight_Qbar_closes_C
#print axioms TargetO.ZetaMZV.hoffman_C_converse_rat
#print axioms TargetO.ZetaMZV.hoffman_C_converse_alg
#print axioms TargetO.ZetaMZV.zagier_closes_A
#print axioms TargetO.ZetaMZV.zagier_closes_B
#print axioms TargetO.ZetaMZV.zagier_rec_closes_B
#print axioms TargetO.ZetaMZV.zagier_closes_C
#print axioms TargetO.ZetaMZV.zagier_A_converse
#print axioms TargetO.ZetaMZV.zagier_B_converse
#print axioms TargetO.ZetaMZV.zagier_rec_B_converse
#print axioms TargetO.ZetaMZV.zagier_C_converse
#print axioms TargetO.ZetaMZV.zagier_A_of_hoffman
#print axioms TargetO.ZetaMZV.zagier_B_of_hoffman
#print axioms TargetO.ZetaMZV.zagier_rec_B_of_hoffman
#print axioms TargetO.ZetaMZV.zagier_C_of_hoffman
