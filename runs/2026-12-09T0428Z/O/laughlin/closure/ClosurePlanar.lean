import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinPlanar

/-! # Target O, Laughlin family: reader C's planar corollary against the frozen `OAI.Laughlin.planar_gap`
(run 2026-12-09T0428Z).

Frozen statement taken with `type_of%`, never retyped. Main results:
* `C_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLC.reading_plane)`;
* `C_plane_mpr` (the converse) and `C_plane_iff` (the two statements are equivalent).

Route.
1. Fermionic annihilators (`annihilate_basis`): in Mathlib's exterior-algebra basis `(Pi.basisFun).ExteriorAlgebra`,
   `contractLeft (proj i)` sends the wedge `e_T` to `(-1)^{#{t ∈ T, t < i}} e_{T \ i}` if `i ∈ T`, else `0`. Proof by
   induction on `T` from its minimum (`basis_insert_min`: `e_{insert a s} = ι(e_a) * e_s` when `a < s`, from
   `ιMulti_succ_apply` and the sorted enumeration) and `contractLeft_ι_mul`. So the matrix of the frozen
   `annihilate i` is exactly reader C's `cAnn i` (same sign convention), and `annihilate` anticommute
   (`contractLeft_comm`), giving `cAnn_anticomm`.
2. Pair operators (`planarPairMatrix_eq`): the frozen sum over ALL ordered pairs with `planarCoefficient p i j`
   (antisymmetric, `pairLimit_antisymm`) is twice the sum over `i < j`; and reader C's normalized coefficient
   `pairVecPl (p+1) i j` equals `2 · planarCoefficient p i j = (i-j)·√(p!/(2^p i! j!))` (`pairVecPl_eq`): the raw
   coefficient is `(i-j)·p!/√(i! j!)` (`rawPl_eq`) and the squared norm is `p!·2^p` (`normSum_eq`, from
   `∑_a (m-2a)² C(m,a) = m 2^m`, `sum_sq_choose`). So the frozen `P_p` IS reader C's `B_{p+1}`, with no sign.
3. Blocks. All `B_m` shift (particle number, degree) by `(2, m)` (`Bm_shift`), so `H = ∑ B†B` preserves blocks
   (`pres_planarH`); on a vector of the block `(N, L)`, `B_0 = 0` and `B_m` kills it for `m > L`, so reader C's
   `planarH (L+1) = ∑_{m ≤ L} B_m†B_m` and the frozen `planarHamiltonian L = ∑_{p ≤ 2L} B_{p+1}†B_{p+1}` agree on it
   (`HC_eq_HF`), as do the energies (`energy_eq`). Hence reader C's quadratic form of `H_b² - γ H_b` on the block
   equals `squareNorm - γ · pairEnergy` of the frozen statement (`quad_block`).
4. Frozen to C: put the block vector in block `L` of a `HomogeneousState`, zero elsewhere (`single`); the `tsum`s
   collapse to that one term. C to frozen: every block of a `HomogeneousState` is supported in its block; for
   `N ≥ 2` use reader C's block inequality, for `N < 2` the pair energy is `0`; then sum with `ENNReal.tsum_le_tsum`.
Toward reader B (partial, last section): reader B's coefficients, extracted from the `MvPolynomial`
`w Z^p`, are the frozen ones: `relVec_eq` (B's coefficient is `2^{-(p+1)/2}` times reader C's raw one),
`relNormSq_eq` (`‖w Z^p‖² = p!`), `relVec_norm` (B's normalized coefficient IS `pairLimitCoefficient p a b`), and
`B_pairMatPl_eq` (B's pair matrix elements are `∑_p v_p(a,b) v_p(c,d)` with the frozen `v_p`). Not done for B: the
tensor-to-wedge dictionary on Bargmann blocks and the identification of B's `Hpl` (as an operator, not only its
quadratic form) with the second-quantized `planarHamiltonian`. Reader A (eigenspace of `w ∂_w`) is not addressed.
What this does NOT cover: that `(z₁-z₂)(z₁+z₂)^{m-1}` is the relative-degree-one vector (reader C's own derivation,
not checked here), and anything analytic about the Bargmann space (both statements are per finite block).
-/

open scoped Matrix ComplexOrder
open Finset

namespace TargetO.LaughlinPlanar

theorem orderEmbOfFin_insert_min {I : Type*} [LinearOrder I] (a : I) (s : Finset I)
    (h : ∀ x ∈ s, a < x) (hc : (insert a s).card = s.card + 1) :
    ((insert a s).orderEmbOfFin hc : Fin (s.card + 1) → I) =
      Fin.cons a (s.orderEmbOfFin rfl) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · simp
  · intro x y hxy
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact absurd hxy (lt_irrefl _)
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact h _ (Finset.orderEmbOfFin_mem _ _ _)
    | succ i =>
      induction y using Fin.cases with
      | zero => exact absurd hxy (Fin.not_lt_zero _)
      | succ j =>
        simp only [Fin.cons_succ]
        exact (s.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hxy)

theorem basis_insert_min {I R M : Type*} [LinearOrder I] [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis I R M) (a : I) (s : Finset I) (h : ∀ x ∈ s, a < x) :
    b.ExteriorAlgebra (insert a s) = ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra s := by
  have ha : a ∉ s := fun h' => lt_irrefl a (h a h')
  have hc : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
  rw [ExteriorAlgebra.basis_apply_ofCard b hc, ExteriorAlgebra.basis_apply_ofCard b rfl]
  simp only [ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  have e1 := orderEmbOfFin_insert_min a s h hc
  congr 2
  · simp [Set.powersetCard.ofCard, e1]
  · ext i
    simp [Matrix.vecTail, Set.powersetCard.ofCard, e1]

open OAI.Laughlin.Fock in
theorem basis_empty (L : ℕ) : occupationBasis L ∅ = 1 := by
  rw [occupationBasis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
  simp

open OAI.Laughlin.Fock in
theorem occ_insert_min (L : ℕ) (a : Fin (L + 1)) (s : Finset (Fin (L + 1))) (h : ∀ x ∈ s, a < x) :
    occupationBasis L (insert a s) =
      ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin (L + 1)) a) * occupationBasis L s :=
  basis_insert_min _ a s h

theorem fsign_insert_lt {M : ℕ} {a i : Fin M} (h : a < i) {T : Finset (Fin M)} (ha : a ∉ T) :
    ReaderLC.fsign i (insert a T) = -ReaderLC.fsign i T := by
  unfold ReaderLC.fsign
  rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
  ring

open OAI.Laughlin.Fock in
theorem annihilate_basis (L : ℕ) (i : Fin (L + 1)) (T : Finset (Fin (L + 1))) :
    annihilate i (occupationBasis L T) =
      if i ∈ T then ReaderLC.fsign i (T.erase i) • occupationBasis L (T.erase i) else 0 := by
  induction T using Finset.induction_on_min with
  | empty =>
    rw [basis_empty, annihilate]
    simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl a (hs a h')
    rw [occ_insert_min L a s hs]
    unfold annihilate at ih ⊢
    erw [CliffordAlgebra.contractLeft_ι_mul]
    rw [ih]
    by_cases hia : i = a
    · subst hia
      have hfs : ReaderLC.fsign i s = 1 := by
        unfold ReaderLC.fsign
        rw [Finset.filter_false_of_mem (fun x hx => not_lt.mpr (hs x hx).le)]
        simp
      simp [ha, Finset.erase_insert ha, hfs]
    · by_cases his : i ∈ s
      · have hne : a ≠ i := Ne.symm hia
        have hai : a < i := hs i his
        rw [ite_eq_left his, ite_eq_left (Finset.mem_insert_of_mem his), Finset.erase_insert_of_ne hne,
          fsign_insert_lt hai (by simp [ha]), occ_insert_min L a (s.erase i) (fun x hx => hs x (Finset.mem_of_mem_erase hx))]
        simp [hia]
      · rw [ite_eq_right his, ite_eq_right (by simp [hia, his])]
        simp [hia]

/-! ## Normalization of reader C's planar pair vector -/

theorem sum_sq_choose (n : ℕ) :
    ∑ a ∈ range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * a) ^ 2 * ((n + 1).choose a : ℝ) =
      ((n : ℝ) + 1) * 2 ^ (n + 1) := by
  have h0 : ∑ a ∈ range (n + 2), ((n + 1).choose a : ℝ) = 2 ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  have h0' : ∑ a ∈ range (n + 1), (n.choose a : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have h1 : ∑ a ∈ range (n + 2), (a : ℝ) * (n + 1).choose a = (n + 1) * 2 ^ n := by
    have := Nat.sum_range_mul_choose (n + 1)
    simp only [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hA : (∑ a ∈ range (n + 1), (a : ℝ) * n.choose a) * 2 = n * 2 ^ n := by
    have := Nat.sum_range_mul_choose n
    have h' : ((∑ a ∈ range (n + 1), a * n.choose a : ℕ) : ℝ) = (n * 2 ^ (n - 1) : ℕ) := by
      rw [this]
    push_cast at h'
    rw [h']
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring
  have h2 : ∑ a ∈ range (n + 2), (a : ℝ) ^ 2 * (n + 1).choose a =
      (n + 1) * (∑ a ∈ range (n + 1), (a : ℝ) * n.choose a + 2 ^ n) := by
    rw [Finset.sum_range_succ', ← h0', ← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := Nat.add_one_mul_choose_eq n k
    have e' : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast e
    push_cast at e' ⊢
    linear_combination (-(k + 1) : ℝ) * e'
  have expand : ∀ a ∈ range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * a) ^ 2 * ((n + 1).choose a : ℝ) =
      ((n : ℝ) + 1) ^ 2 * ((n + 1).choose a : ℝ) - 4 * ((n : ℝ) + 1) * ((a : ℝ) * (n + 1).choose a) +
        4 * ((a : ℝ) ^ 2 * (n + 1).choose a) := by
    intro a _; push_cast; ring
  rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2]
  linear_combination (2 * ((n : ℝ) + 1)) * hA

theorem rawPl_eq (p a b : ℕ) (hab : a + b = p + 1) :
    ReaderLC.rawPl (p + 1) a b = ((a : ℝ) - b) * p.factorial / Real.sqrt (a.factorial * b.factorial) := by
  have hF : (0 : ℝ) < a.factorial * b.factorial := by positivity
  have hs := Real.sqrt_pos.mpr hF
  have hss := Real.mul_self_sqrt hF.le
  have g1 : (if 1 ≤ a then (p.choose (a - 1) : ℝ) else 0) * (a.factorial * b.factorial) =
      a * p.factorial := by
    split_ifs with h
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hb : p - a' = b := by omega
      have := Nat.choose_mul_factorial_mul_factorial (n := p) (k := a') (by omega)
      rw [hb] at this
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have this' : (p.choose a' : ℝ) * a'.factorial * b.factorial = p.factorial := by exact_mod_cast this
      linear_combination ((a' : ℝ) + 1) * this'
    · obtain rfl : a = 0 := by omega
      simp
  have g2 : (p.choose a : ℝ) * (a.factorial * b.factorial) = b * p.factorial := by
    rcases b with _ | b'
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have hb : p - a = b' := by omega
      have := Nat.choose_mul_factorial_mul_factorial (n := p) (k := a) (by omega)
      rw [hb] at this
      have this' : (p.choose a : ℝ) * a.factorial * b'.factorial = p.factorial := by exact_mod_cast this
      rw [Nat.factorial_succ]
      push_cast
      linear_combination ((b' : ℝ) + 1) * this'
  unfold ReaderLC.rawPl
  rw [Nat.add_sub_cancel, eq_div_iff hs.ne', mul_assoc, hss, sub_mul, g1, g2]
  ring

theorem halve (n : ℕ) (G : ℕ → ℕ → ℝ) (hs : ∀ a b, G a b = G b a) (hd : ∀ a, G a a = 0) :
    2 * ∑ a ∈ range n, ∑ b ∈ range n, (if a < b then G a b else 0) =
      ∑ a ∈ range n, ∑ b ∈ range n, G a b := by
  have hsplit : ∀ a b, G a b = (if a < b then G a b else 0) + (if b < a then G b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.mpr h.le, hs a b]
  conv_rhs => rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then G b a else 0)]
  ring

theorem normSum_eq (p : ℕ) :
    ∑ a ∈ range (p + 1 + 1), ∑ b ∈ range (p + 1 + 1),
      (if a < b ∧ a + b = p + 1 then ReaderLC.rawPl (p + 1) a b ^ 2 else 0) =
      p.factorial * 2 ^ p := by
  set G : ℕ → ℕ → ℝ := fun a b =>
    if a + b = p + 1 then ((a : ℝ) - b) ^ 2 * ((p + 1).choose a : ℝ) else 0 with hG
  set c : ℝ := (p.factorial : ℝ) ^ 2 / (p + 1).factorial with hc
  have hpt : ∀ a b, (if a < b ∧ a + b = p + 1 then ReaderLC.rawPl (p + 1) a b ^ 2 else 0) =
      c * (if a < b then G a b else 0) := by
    intro a b
    by_cases hab : a + b = p + 1
    · by_cases hlt : a < b
      · simp only [hlt, hab, and_self, ite_true, hG, hc]
        rw [rawPl_eq p a b hab, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have := Nat.choose_mul_factorial_mul_factorial (n := p + 1) (k := a) (by omega)
        rw [show p + 1 - a = b by omega] at this
        have this' : ((p + 1).choose a : ℝ) * a.factorial * b.factorial = (p + 1).factorial := by
          exact_mod_cast this
        have h1 : (0 : ℝ) < a.factorial := by positivity
        have h2 : (0 : ℝ) < b.factorial := by positivity
        have h3 : (0 : ℝ) < (p + 1).factorial := by positivity
        field_simp
        rw [← this']
        ring
      · simp [hlt]
    · simp [hab, hG]
  have hsym : ∀ a b, G a b = G b a := by
    intro a b
    simp only [hG]
    by_cases hab : a + b = p + 1
    · rw [ite_eq_left hab, ite_eq_left (by omega), Nat.choose_symm_of_eq_add hab.symm]
      ring
    · rw [ite_eq_right hab, ite_eq_right (by omega)]
  have hdiag : ∀ a, G a a = 0 := by intro a; simp [hG]
  have hfull : ∑ a ∈ range (p + 1 + 1), ∑ b ∈ range (p + 1 + 1), G a b =
      ((p : ℝ) + 1) * 2 ^ (p + 1) := by
    rw [← sum_sq_choose p]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ p + 1 := by simpa [Nat.lt_succ_iff] using ha
    simp only [hG]
    rw [Finset.sum_congr rfl (g := fun b => if p + 1 - a = b then
        ((a : ℝ) - ((p + 1 - a : ℕ) : ℝ)) ^ 2 * ((p + 1).choose a : ℝ) else 0)]
    · rw [Finset.sum_ite_eq, ite_eq_left (by simp only [Finset.mem_range]; omega), Nat.cast_sub ha']
      push_cast; ring
    · intro b _
      by_cases h : a + b = p + 1
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        rw [show p + 1 - a = b by omega]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
  simp only [← Finset.mul_sum]
  have h2 := halve (p + 1 + 1) G hsym hdiag
  rw [hfull] at h2
  have hX : ∑ a ∈ range (p + 1 + 1), ∑ b ∈ range (p + 1 + 1), (if a < b then G a b else 0) =
      ((p : ℝ) + 1) * 2 ^ p := by
    rw [pow_succ] at h2; linarith
  rw [hX, hc, Nat.factorial_succ]
  push_cast
  have h3 : (0 : ℝ) < p.factorial := by positivity
  field_simp

theorem pairVecPl_eq (p a b : ℕ) (hlt : a < b) :
    ReaderLC.pairVecPl (p + 1) a b =
      2 * (OAI.Laughlin.pairLimitCoefficient p a b / Real.sqrt ((2 : ℕ) : ℝ)) := by
  unfold ReaderLC.pairVecPl OAI.Laughlin.pairLimitCoefficient
  by_cases hab : a + b = p + 1
  · rw [ite_eq_left ⟨hlt, hab⟩, ite_eq_left hab, normSum_eq, rawPl_eq p a b hab]
    have h2 : Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) = 2 := by
      rw [Real.mul_self_sqrt (by positivity)]; norm_num
    have hpos2 : 0 < Real.sqrt ((2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hA : (0 : ℝ) < a.factorial * b.factorial := by positivity
    have hP : (0 : ℝ) < p.factorial * 2 ^ p := by positivity
    have hsA := Real.sqrt_pos.mpr hA
    have hsP := Real.sqrt_pos.mpr hP
    have key : Real.sqrt ((p.factorial : ℝ) / (((2 : ℕ) : ℝ) ^ p * a.factorial * b.factorial)) =
        p.factorial / Real.sqrt (a.factorial * b.factorial) / Real.sqrt (p.factorial * 2 ^ p) := by
      rw [← Real.sqrt_sq (le_of_lt (div_pos (div_pos (by positivity) hsA) hsP))]
      congr 1
      rw [div_pow, div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hP.le]
      push_cast
      field_simp
    rw [key]
    field_simp
    rw [sq, h2]
  · rw [ite_eq_right (fun h => hab h.2), ite_eq_right hab]
    simp

/-! ## The frozen pair operator is reader C's `Bop` -/

open OAI.Laughlin.Fock in
theorem annihilate_repr (L : ℕ) (i : Fin (L + 1)) (A B : Finset (Fin (L + 1))) :
    (occupationBasis L).repr (annihilate i (occupationBasis L B)) A = ReaderLC.cAnn i A B := by
  rw [annihilate_basis]
  unfold ReaderLC.cAnn
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hA : A = B.erase i
    · subst hA; simp [hi]
    · rw [ite_eq_right (Ne.symm hA), ite_eq_right (fun h => hA h.2)]; simp
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1)]; simp

open OAI.Laughlin.Fock in
theorem pair_repr (L : ℕ) (i j : Fin (L + 1)) (A B : Finset (Fin (L + 1))) :
    (occupationBasis L).repr (annihilate j (annihilate i (occupationBasis L B))) A =
      (ReaderLC.cAnn j * ReaderLC.cAnn i) A B := by
  have h1 : ∀ k, LinearMap.toMatrix (occupationBasis L) (occupationBasis L) (annihilate k) =
      ReaderLC.cAnn k := by
    intro k; ext A B; rw [LinearMap.toMatrix_apply, annihilate_repr]
  rw [← h1, ← h1, ← LinearMap.toMatrix_mul, LinearMap.toMatrix_apply, Module.End.mul_apply]

open OAI.Laughlin.Fock in
theorem cAnn_anticomm (L : ℕ) (i j : Fin (L + 1)) :
    ReaderLC.cAnn j * ReaderLC.cAnn i = -(ReaderLC.cAnn i * ReaderLC.cAnn j) := by
  ext A B
  rw [Matrix.neg_apply, ← pair_repr, ← pair_repr, ← Finsupp.neg_apply, ← map_neg]
  congr 2
  unfold annihilate
  exact CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℂ (Orbital L))) _ _ _

theorem sum_symm_halve {ι β : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid β]
    (f : ι → ι → β) (hs : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 0) :
    ∑ a, ∑ b, f a b = ∑ a, ∑ b, (if a < b then f a b + f a b else 0) := by
  have hsplit : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.mpr h.le, hs a b]
  have hite : ∀ a b, (if a < b then f a b + f a b else 0) =
      (if a < b then f a b else 0) + (if a < b then f a b else 0) := by
    intro a b; split_ifs <;> simp
  simp only [hite, Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then f b a else 0)]

theorem pairLimit_antisymm (p a b : ℕ) :
    OAI.Laughlin.pairLimitCoefficient p b a = -OAI.Laughlin.pairLimitCoefficient p a b := by
  unfold OAI.Laughlin.pairLimitCoefficient
  by_cases h : a + b = p + 1
  · rw [ite_eq_left (by omega), ite_eq_left h, mul_right_comm (((2 : ℕ) : ℝ) ^ p)]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right h]; simp

theorem planarPairMatrix_eq (L p : ℕ) :
    OAI.Laughlin.Planar.planarPairMatrix L p =
      ReaderLC.Bop (fun i j : Fin (L + 1) => ((ReaderLC.pairVecPl (p + 1) i.1 j.1 : ℝ) : ℂ)) := by
  have hpm : OAI.Laughlin.Planar.planarPairMatrix L p = ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      OAI.Laughlin.Planar.planarCoefficient p i j • (ReaderLC.cAnn j * ReaderLC.cAnn i) := by
    ext A B
    simp only [OAI.Laughlin.Planar.planarPairMatrix, OAI.Laughlin.Planar.pairMatrix, pair_repr,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hpm, sum_symm_halve]
  · unfold ReaderLC.Bop
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · dsimp only
      rw [ite_eq_left hij, ite_eq_left hij, ← add_smul,
        pairVecPl_eq p i j (Fin.lt_def.mp hij)]
      congr 1
      simp only [OAI.Laughlin.Planar.planarCoefficient, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    · rw [ite_eq_right hij, ite_eq_right hij]
  · intro a b
    rw [cAnn_anticomm L a b, smul_neg, ← neg_smul]
    congr 1
    simp only [OAI.Laughlin.Planar.planarCoefficient, pairLimit_antisymm p a.1 b.1]
    push_cast; ring
  · intro a
    have h := pairLimit_antisymm p a.1 a.1
    have h0 : OAI.Laughlin.pairLimitCoefficient p a a = 0 := by linarith
    simp [OAI.Laughlin.Planar.planarCoefficient, h0]

/-! ## Block structure: particle number and total degree -/

/-- Total degree of an occupation set. -/
def wt {M : ℕ} (T : Finset (Fin M)) : ℕ := ∑ i ∈ T, (i : ℕ)

/-- `A U T ≠ 0` only if `T` has `c` more particles and degree `w` more than `U` (`A` lowers by `(c, w)`). -/
def Shift {M : ℕ} (A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ) (c w : ℕ) : Prop :=
  ∀ U T, A U T ≠ 0 → T.card = U.card + c ∧ wt T = wt U + w

/-- `A` preserves particle number and degree. -/
def Pres {M : ℕ} (A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ) : Prop :=
  ∀ S T, A S T ≠ 0 → S.card = T.card ∧ wt S = wt T

/-- `x` lives in the block `(N, L)`. -/
def Supp {M : ℕ} (N L : ℕ) (x : Finset (Fin M) → ℂ) : Prop :=
  ∀ T, ¬(T.card = N ∧ wt T = L) → x T = 0

theorem cAnn_ne {M : ℕ} {i : Fin M} {V T : Finset (Fin M)} (h : ReaderLC.cAnn i V T ≠ 0) :
    i ∈ T ∧ V = T.erase i := by
  unfold ReaderLC.cAnn at h
  by_contra h'
  exact h (ite_eq_right h')

theorem Bop_shift {M : ℕ} (a : Fin M → Fin M → ℂ) (m : ℕ)
    (ha : ∀ i j, i < j → a i j ≠ 0 → (i : ℕ) + j = m) : Shift (ReaderLC.Bop a) 2 m := by
  intro U T h
  unfold ReaderLC.Bop at h
  simp only [Matrix.sum_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  by_cases hij : i < j
  · rw [ite_eq_left hij, Matrix.smul_apply, smul_eq_mul] at hj
    have hstar : a i j ≠ 0 := by
      intro h0; apply hj; rw [h0, star_zero, zero_mul]
    have hm := ha i j hij hstar
    have hp : (ReaderLC.cAnn j * ReaderLC.cAnn i) U T ≠ 0 := by
      intro h0; apply hj; rw [h0, mul_zero]
    rw [Matrix.mul_apply] at hp
    obtain ⟨V, -, hV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have h1 := cAnn_ne (left_ne_zero_of_mul hV)
    have h2 := cAnn_ne (right_ne_zero_of_mul hV)
    obtain ⟨hjV, rfl⟩ := h1
    obtain ⟨hiT, rfl⟩ := h2
    have c1 := Finset.card_erase_add_one hiT
    have c2 := Finset.card_erase_add_one hjV
    have w1 := Finset.add_sum_erase T (fun k : Fin M => (k : ℕ)) hiT
    have w2 := Finset.add_sum_erase (T.erase i) (fun k : Fin M => (k : ℕ)) hjV
    unfold wt
    constructor <;> omega
  · rw [ite_eq_right hij] at hj; exact absurd rfl hj

theorem pres_BdagB {M : ℕ} {B : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ} {c w : ℕ}
    (hB : Shift B c w) : Pres (Bᴴ * B) := by
  intro S T h
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : B U S ≠ 0 := by
    intro h0; apply left_ne_zero_of_mul hU; rw [Matrix.conjTranspose_apply, h0, star_zero]
  have h2 := right_ne_zero_of_mul hU
  have e1 := hB U S h1
  have e2 := hB U T h2
  constructor <;> omega

theorem pres_sum {M : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ) (hf : ∀ k ∈ s, Pres (f k)) :
    Pres (∑ k ∈ s, f k) := by
  intro S T h
  rw [Matrix.sum_apply] at h
  obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hf k hk S T hk'

theorem supp_pres {M N L : ℕ} {A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ}
    {x : Finset (Fin M) → ℂ} (hA : Pres A) (hx : Supp N L x) : Supp N L (A *ᵥ x) := by
  intro S hS
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases h : A S T = 0
  · rw [h, zero_mul]
  · obtain ⟨e1, e2⟩ := hA S T h
    rw [hx T (by rw [← e1, ← e2]; exact hS), mul_zero]

theorem shift_kill {M N L c w : ℕ} {A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ}
    {x : Finset (Fin M) → ℂ} (hA : Shift A c w) (hw : L < w) (hx : Supp N L x) : A *ᵥ x = 0 := by
  funext U
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases h : A U T = 0
  · rw [h, zero_mul]
  · obtain ⟨-, e2⟩ := hA U T h
    rw [hx T (by omega), mul_zero]

/-! ## Reader C's planar matrices and the frozen ones on a block -/

/-- Reader C's pair operator of total degree `m` on modes `Fin (L+1)`. -/
noncomputable def Bm (L m : ℕ) : Matrix (Finset (Fin (L + 1))) (Finset (Fin (L + 1))) ℂ :=
  ReaderLC.Bop (fun i j : Fin (L + 1) => ((ReaderLC.pairVecPl m i.1 j.1 : ℝ) : ℂ))

theorem Bm_shift (L m : ℕ) : Shift (Bm L m) 2 m := by
  refine Bop_shift _ m fun i j _ h => ?_
  by_contra h'
  apply h
  unfold ReaderLC.pairVecPl
  rw [ite_eq_right (fun h'' => h' h''.2)]
  simp

theorem Bm_zero (L : ℕ) : Bm L 0 = 0 := by
  have h : ∀ i j : ℕ, ReaderLC.pairVecPl 0 i j = 0 := by
    intro i j; unfold ReaderLC.pairVecPl; rw [ite_eq_right]; omega
  simp [Bm, ReaderLC.Bop, h]

theorem planarH_eq (L : ℕ) :
    ReaderLC.planarH (L + 1) = ∑ m : Fin (L + 1), (Bm L m)ᴴ * Bm L m := rfl

theorem planarHamiltonian_eq (L : ℕ) :
    OAI.Laughlin.Planar.planarHamiltonian L =
      ∑ p ∈ range (2 * L + 1), (Bm L (p + 1))ᴴ * Bm L (p + 1) := by
  unfold OAI.Laughlin.Planar.planarHamiltonian
  simp only [planarPairMatrix_eq, Bm]

theorem reindex {β : Type*} [AddCommMonoid β] (L : ℕ) (g : ℕ → β) (h0 : g 0 = 0)
    (hL : ∀ m, L < m → g m = 0) :
    ∑ p ∈ range (2 * L + 1), g (p + 1) = ∑ m : Fin (L + 1), g m := by
  rw [Fin.sum_univ_eq_sum_range g (L + 1)]
  have h1 : ∑ m ∈ range (2 * L + 1 + 1), g m = ∑ p ∈ range (2 * L + 1), g (p + 1) := by
    rw [Finset.sum_range_succ', h0, add_zero]
  rw [← h1]
  symm
  apply Finset.sum_subset
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m _ hm; simp only [Finset.mem_range, not_lt] at hm; exact hL m (by omega)

theorem pres_planarH (L : ℕ) : Pres (ReaderLC.planarH (L + 1)) := by
  rw [planarH_eq]
  exact pres_sum _ _ fun m _ => pres_BdagB (Bm_shift L m)

theorem Bm_kill {N L : ℕ} {x : Finset (Fin (L + 1)) → ℂ} (hx : Supp N L x) (m : ℕ)
    (hm : m = 0 ∨ L < m) : Bm L m *ᵥ x = 0 := by
  rcases hm with rfl | hm
  · rw [Bm_zero, Matrix.zero_mulVec]
  · exact shift_kill (Bm_shift L m) hm hx

theorem HC_eq_HF {N L : ℕ} {x : Finset (Fin (L + 1)) → ℂ} (hx : Supp N L x) :
    ReaderLC.planarH (L + 1) *ᵥ x = OAI.Laughlin.Planar.planarHamiltonian L *ᵥ x := by
  rw [planarH_eq, planarHamiltonian_eq, Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  symm
  refine reindex L (fun m => (Bm L m)ᴴ *ᵥ (Bm L m *ᵥ x)) ?_ ?_
  · simp [Bm_kill hx 0 (Or.inl rfl)]
  · intro m hm; simp [Bm_kill hx m (Or.inr hm)]

theorem energy_eq {N L : ℕ} {x : Finset (Fin (L + 1)) → ℂ} (hx : Supp N L x) :
    OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x =
      ∑ m : Fin (L + 1), ∑ T, Complex.normSq ((Bm L m *ᵥ x) T) := by
  unfold OAI.Laughlin.Planar.pairEnergy
  simp only [planarPairMatrix_eq, Complex.sq_norm]
  refine reindex L (fun m => ∑ T, Complex.normSq ((Bm L m *ᵥ x) T)) ?_ ?_
  · simp [Bm_kill hx 0 (Or.inl rfl)]
  · intro m hm; simp [Bm_kill hx m (Or.inr hm)]

/-! ## Reader C's block quadratic form -/

theorem sum_sub {α β : Type*} [Fintype α] [AddCommMonoid β] (P : α → Prop) [DecidablePred P]
    (g : α → β) (hg : ∀ a, ¬P a → g a = 0) : ∑ a : {a // P a}, g a.1 = ∑ a, g a := by
  rw [← Finset.sum_subtype (univ.filter P) (by simp) g, Finset.sum_filter_of_ne]
  intro a _ h; by_contra h'; exact h (hg a h')

theorem star_dot_self {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    star w ⬝ᵥ w = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rfl

theorem dot_herm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v w : ι → ℂ) :
    star v ⬝ᵥ (A *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA.eq]

theorem planarH_herm (M : ℕ) : (ReaderLC.planarH M).IsHermitian := by
  unfold ReaderLC.planarH Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem planarBlock_herm (N L : ℕ) : (ReaderLC.planarBlock N L).IsHermitian :=
  (planarH_herm (L + 1)).submatrix Subtype.val

theorem gapBlock_herm (N L : ℕ) (γ : ℝ) :
    (ReaderLC.planarBlock N L * ReaderLC.planarBlock N L -
      (γ : ℂ) • ReaderLC.planarBlock N L).IsHermitian := by
  have h := planarBlock_herm N L
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, h.eq,
    Complex.star_def, Complex.conj_ofReal]

theorem block_mulVec {N L : ℕ} {x : Finset (Fin (L + 1)) → ℂ} (hx : Supp N L x)
    (S : {S : Finset (Fin (L + 1)) // S.card = N ∧ ∑ i ∈ S, (i : ℕ) = L}) :
    (ReaderLC.planarBlock N L *ᵥ fun T => x T.1) S = (ReaderLC.planarH (L + 1) *ᵥ x) S.1 := by
  simp only [Matrix.mulVec, dotProduct, ReaderLC.planarBlock, ReaderLC.restrictTo]
  refine sum_sub (fun T : Finset (Fin (L + 1)) => T.card = N ∧ ∑ i ∈ T, (i : ℕ) = L)
    (fun T => ReaderLC.planarH (L + 1) S.1 T * x T) ?_
  intro T hT; rw [hx T hT, mul_zero]

theorem quad_block {N L : ℕ} (γ : ℝ) {x : Finset (Fin (L + 1)) → ℂ} (hx : Supp N L x) :
    star (fun T : {S : Finset (Fin (L + 1)) // S.card = N ∧ ∑ i ∈ S, (i : ℕ) = L} => x T.1) ⬝ᵥ
      ((ReaderLC.planarBlock N L * ReaderLC.planarBlock N L - (γ : ℂ) • ReaderLC.planarBlock N L) *ᵥ
        fun T => x T.1) =
      ((OAI.Laughlin.Planar.squareNorm L (OAI.Laughlin.Planar.planarHamiltonian L) x -
        γ * OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x : ℝ) : ℂ) := by
  set φ := fun T : {S : Finset (Fin (L + 1)) // S.card = N ∧ ∑ i ∈ S, (i : ℕ) = L} => x T.1
  have hsupp : Supp N L (ReaderLC.planarH (L + 1) *ᵥ x) := supp_pres (pres_planarH L) hx
  have hHφ : (ReaderLC.planarBlock N L *ᵥ φ) = fun S => (ReaderLC.planarH (L + 1) *ᵥ x) S.1 :=
    funext (block_mulVec hx)
  -- the squared term
  have hsq : star φ ⬝ᵥ (ReaderLC.planarBlock N L *ᵥ (ReaderLC.planarBlock N L *ᵥ φ)) =
      ((OAI.Laughlin.Planar.squareNorm L (OAI.Laughlin.Planar.planarHamiltonian L) x : ℝ) : ℂ) := by
    rw [dot_herm (planarBlock_herm N L), star_dot_self, hHφ]
    congr 1
    unfold OAI.Laughlin.Planar.squareNorm
    rw [← HC_eq_HF hx]
    simp only [Complex.sq_norm]
    exact sum_sub (fun T : Finset (Fin (L + 1)) => T.card = N ∧ ∑ i ∈ T, (i : ℕ) = L)
      (fun T => Complex.normSq ((ReaderLC.planarH (L + 1) *ᵥ x) T))
      (fun T hT => by rw [hsupp T hT, map_zero])
  -- the linear term
  have hlin : star φ ⬝ᵥ (ReaderLC.planarBlock N L *ᵥ φ) =
      ((OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x : ℝ) : ℂ) := by
    rw [hHφ, energy_eq hx]
    have e1 : star φ ⬝ᵥ (fun S => (ReaderLC.planarH (L + 1) *ᵥ x) S.1) =
        star x ⬝ᵥ (ReaderLC.planarH (L + 1) *ᵥ x) := by
      simp only [dotProduct, Pi.star_apply]
      exact sum_sub (fun T : Finset (Fin (L + 1)) => T.card = N ∧ ∑ i ∈ T, (i : ℕ) = L)
        (fun T => star (x T) * (ReaderLC.planarH (L + 1) *ᵥ x) T)
        (fun T hT => by rw [hx T hT, star_zero, zero_mul])
    rw [e1, planarH_eq, Matrix.sum_mulVec, dotProduct_sum]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (Bm L m),
      ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_dot_self]
    push_cast; rfl
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, hsq, hlin, smul_eq_mul]
  push_cast; ring

/-! ## The two statements -/

theorem gammaStar_eq : ReaderLC.gammaStar = OAI.Laughlin.gammaStar := by
  unfold ReaderLC.gammaStar OAI.Laughlin.gammaStar; rfl

theorem gammaStar_nonneg : 0 ≤ OAI.Laughlin.gammaStar := by
  unfold OAI.Laughlin.gammaStar; positivity

theorem squareNorm_nonneg (L : ℕ) (H : Matrix (Finset (Fin (L + 1))) (Finset (Fin (L + 1))) ℂ)
    (x : Finset (Fin (L + 1)) → ℂ) : 0 ≤ OAI.Laughlin.Planar.squareNorm L H x := by
  unfold OAI.Laughlin.Planar.squareNorm; positivity

theorem pairEnergy_nonneg (L : ℕ) (P : ℕ → Matrix (Finset (Fin (L + 1))) (Finset (Fin (L + 1))) ℂ)
    (x : Finset (Fin (L + 1)) → ℂ) : 0 ≤ OAI.Laughlin.Planar.pairEnergy L P x := by
  unfold OAI.Laughlin.Planar.pairEnergy; positivity

theorem shift_kill_card {M N L c w : ℕ} {A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ}
    {x : Finset (Fin M) → ℂ} (hA : Shift A c w) (hc : N < c) (hx : Supp N L x) : A *ᵥ x = 0 := by
  funext U
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases h : A U T = 0
  · rw [h, zero_mul]
  · obtain ⟨e1, -⟩ := hA U T h
    rw [hx T (by omega), mul_zero]

/-- The per-block inequality, for vectors supported in the block `(N, L)`, follows from reader C's
reading (for `N ≥ 2`) and holds trivially for `N < 2` (no pair to annihilate). -/
theorem block_ineq_of_C (hC : type_of% @ReaderLC.reading_plane) (N L : ℕ)
    {x : Finset (Fin (L + 1)) → ℂ} (hx : Supp N L x) :
    OAI.Laughlin.gammaStar * OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x ≤
      OAI.Laughlin.Planar.squareNorm L (OAI.Laughlin.Planar.planarHamiltonian L) x := by
  by_cases hN : 2 ≤ N
  · have hq := (hC N hN L).dotProduct_mulVec_nonneg (fun T => x T.1)
    rw [quad_block _ hx, Complex.zero_le_real, gammaStar_eq] at hq
    linarith
  · have hE : OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x = 0 := by
      rw [energy_eq hx]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [shift_kill_card (Bm_shift L m) (by omega) hx]
      simp
    rw [hE, mul_zero]
    exact squareNorm_nonneg _ _ _

theorem supp_of_homogeneous {N : ℕ} (ψ : OAI.Laughlin.Planar.HomogeneousState N) (L : ℕ) :
    Supp N L (fun A => (OAI.Laughlin.Fock.occupationBasis L).repr (ψ.block L) A) := by
  intro T hT
  exact ψ.homogeneous L T (not_and_or.mp hT)

/-- Reader C's per-block reading implies OpenAI's frozen planar statement. -/
theorem C_plane_mpr : (type_of% @ReaderLC.reading_plane) → (type_of% @OAI.Laughlin.planar_gap) := by
  intro hC N ψ
  unfold OAI.Laughlin.Planar.fullEnergy OAI.Laughlin.Planar.fullSquareNorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun L => ?_
  rw [← ENNReal.ofReal_mul gammaStar_nonneg]
  exact ENNReal.ofReal_le_ofReal (block_ineq_of_C hC N L (supp_of_homogeneous ψ L))

/-- The homogeneous state with the single block `x` in degree `L` (and zero blocks elsewhere). -/
noncomputable def single {N L : ℕ} (x : Finset (Fin (L + 1)) → ℂ) (hx : Supp N L x) :
    OAI.Laughlin.Planar.HomogeneousState N where
  block L' := if h : L' = L then
      (by subst h; exact (OAI.Laughlin.Fock.occupationBasis L').repr.symm (Finsupp.equivFunOnFinite.symm x))
    else 0
  homogeneous L' := by
    intro A hA
    by_cases h : L' = L
    · subst h
      rw [dite_eq_left rfl]
      simp only [LinearEquiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]
      exact hx A (fun h' => by rcases hA with hA | hA <;> exact hA (by first | exact h'.1 | exact h'.2))
    · rw [dite_eq_right h]; simp

theorem single_block {N L : ℕ} (x : Finset (Fin (L + 1)) → ℂ) (hx : Supp N L x) (L' : ℕ) :
    (fun A => (OAI.Laughlin.Fock.occupationBasis L').repr ((single x hx).block L') A) =
      if h : L' = L then (by subst h; exact x) else 0 := by
  by_cases h : L' = L
  · subst h
    simp [single]
  · simp [single, h]
    rfl

theorem fullEnergy_single {N L : ℕ} (x : Finset (Fin (L + 1)) → ℂ) (hx : Supp N L x) :
    OAI.Laughlin.Planar.fullEnergy (single x hx) =
      ENNReal.ofReal (OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x) := by
  unfold OAI.Laughlin.Planar.fullEnergy
  rw [tsum_eq_single L]
  · rw [single_block, dite_eq_left rfl]
  · intro L' h
    rw [single_block, dite_eq_right h]
    simp [OAI.Laughlin.Planar.pairEnergy]

theorem fullSquareNorm_single {N L : ℕ} (x : Finset (Fin (L + 1)) → ℂ) (hx : Supp N L x) :
    OAI.Laughlin.Planar.fullSquareNorm (single x hx) =
      ENNReal.ofReal (OAI.Laughlin.Planar.squareNorm L (OAI.Laughlin.Planar.planarHamiltonian L) x) := by
  unfold OAI.Laughlin.Planar.fullSquareNorm
  rw [tsum_eq_single L]
  · rw [single_block, dite_eq_left rfl]
  · intro L' h
    rw [single_block, dite_eq_right h]
    simp [OAI.Laughlin.Planar.squareNorm]

/-- OpenAI's frozen planar statement implies reader C's per-block reading. -/
theorem C_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLC.reading_plane) := by
  intro hF N _ L
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gapBlock_herm N L _, fun φ => ?_⟩
  set x : Finset (Fin (L + 1)) → ℂ := fun T =>
    if hT : T.card = N ∧ ∑ i ∈ T, (i : ℕ) = L then φ ⟨T, hT⟩ else 0 with hxdef
  have hx : Supp N L x := fun T hT => by simp only [hxdef]; exact dite_eq_right hT
  have hφ : φ = fun T => x T.1 := by
    funext T; simp only [hxdef]; rw [dite_eq_left T.2]
  rw [hφ, quad_block _ hx, Complex.zero_le_real, sub_nonneg, gammaStar_eq]
  have h := hF (single x hx)
  rw [fullEnergy_single, fullSquareNorm_single, ← ENNReal.ofReal_mul gammaStar_nonneg,
    ENNReal.ofReal_le_ofReal_iff (squareNorm_nonneg _ _ _)] at h
  exact h

theorem C_plane_iff : (type_of% @OAI.Laughlin.planar_gap) ↔ (type_of% @ReaderLC.reading_plane) :=
  ⟨C_plane, C_plane_mpr⟩

end TargetO.LaughlinPlanar

/-! ## Toward reader B: its MvPolynomial pair coefficients are the frozen ones -/

namespace TargetO.LaughlinPlanar

open MvPolynomial

/-- Exponent `z₁^k z₂^l`. -/
noncomputable def sg (k l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 l

theorem sg_eq_iff (k l a b : ℕ) : sg k l = Finsupp.equivFunOnFinite.symm ![a, b] ↔ k = a ∧ l = b := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [sg] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    ext x; fin_cases x <;> simp [sg]

theorem expand_rel (p : ℕ) :
    ((X 0 - X 1) * (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℝ) =
      ∑ k ∈ range (p + 1), (monomial (sg (k + 1) (p - k)) (p.choose k : ℝ) -
        monomial (sg k (p - k + 1)) (p.choose k : ℝ)) := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_natCast (C (σ := Fin 2) (R := ℝ)), C_apply]
  simp only [sg, sub_mul, X, monomial_pow, monomial_mul_monomial, mul_one, one_mul, one_pow, add_zero]
  have e1 : (Finsupp.single (0 : Fin 2) 1 + (k • Finsupp.single (0 : Fin 2) 1 +
      (p - k) • Finsupp.single (1 : Fin 2) 1)) = Finsupp.single 0 (k + 1) + Finsupp.single 1 (p - k) := by
    ext x; fin_cases x <;> simp; omega
  have e2 : (Finsupp.single (1 : Fin 2) 1 + (k • Finsupp.single (0 : Fin 2) 1 +
      (p - k) • Finsupp.single (1 : Fin 2) 1)) = Finsupp.single 0 k + Finsupp.single 1 (p - k + 1) := by
    ext x; fin_cases x <;> simp; omega
  rw [e1, e2]

theorem relPoly_eq (p : ℕ) :
    ReaderLB.relPoly p = C ((1 / Real.sqrt 2) ^ (p + 1)) * ((X 0 - X 1) * (X 0 + X 1) ^ p) := by
  unfold ReaderLB.relPoly
  rw [map_pow, mul_pow]
  ring

theorem coeff_rel (p a b : ℕ) :
    ((X 0 - X 1) * (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℝ).coeff
        (Finsupp.equivFunOnFinite.symm ![a, b]) =
      if a + b = p + 1 then (if 1 ≤ a then (p.choose (a - 1) : ℝ) else 0) - p.choose a else 0 := by
  rw [expand_rel, coeff_sum]
  simp only [coeff_sub, coeff_monomial, sg_eq_iff, Finset.sum_sub_distrib]
  have s1 : ∑ k ∈ range (p + 1), (if k + 1 = a ∧ p - k = b then (p.choose k : ℝ) else 0) =
      if 1 ≤ a ∧ a + b = p + 1 then (p.choose (a - 1) : ℝ) else 0 := by
    by_cases h : 1 ≤ a ∧ a + b = p + 1
    · rw [ite_eq_left h, Finset.sum_eq_single (a - 1)]
      · rw [ite_eq_left (by omega)]
      · intro k _ hk; rw [ite_eq_right (by omega)]
      · intro hk; simp at hk; omega
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]
  have s2 : ∑ k ∈ range (p + 1), (if k = a ∧ p - k + 1 = b then (p.choose k : ℝ) else 0) =
      if a + b = p + 1 then (p.choose a : ℝ) else 0 := by
    by_cases h : a + b = p + 1 ∧ a ≤ p
    · rw [ite_eq_left h.1, Finset.sum_eq_single a]
      · rw [ite_eq_left (by omega)]
      · intro k _ hk; rw [ite_eq_right (by omega)]
      · intro hk; simp at hk; omega
    · have h0 : (if a + b = p + 1 then (p.choose a : ℝ) else 0) = 0 := by
        by_cases h' : a + b = p + 1
        · rw [ite_eq_left h', Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        · rw [ite_eq_right h']
      rw [h0]
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]
  rw [s1, s2]
  by_cases h : a + b = p + 1
  · by_cases ha : 1 ≤ a
    · simp [h, ha]
    · simp [h, ha]
  · simp [h]

theorem relVec_eq (p a b : ℕ) :
    ReaderLB.relVec p a b =
      (1 / Real.sqrt 2) ^ (p + 1) * (if a + b = p + 1 then ReaderLC.rawPl (p + 1) a b else 0) := by
  unfold ReaderLB.relVec
  rw [relPoly_eq, coeff_C_mul, coeff_rel]
  by_cases h : a + b = p + 1
  · rw [ite_eq_left h, ite_eq_left h, ReaderLC.rawPl, Nat.add_sub_cancel]; ring
  · rw [ite_eq_right h, ite_eq_right h]; ring

theorem rawPl_sq_symm (p a b : ℕ) (h : a + b = p + 1) :
    ReaderLC.rawPl (p + 1) a b ^ 2 = ReaderLC.rawPl (p + 1) b a ^ 2 := by
  rw [rawPl_eq p a b h, rawPl_eq p b a (by omega), mul_comm ((b.factorial : ℝ))]
  ring

theorem relNormSq_eq (p : ℕ) : ReaderLB.relNormSq p = p.factorial := by
  unfold ReaderLB.relNormSq
  simp only [relVec_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((1 / Real.sqrt 2) ^ (p + 1) *
    (if a + b = p + 1 then ReaderLC.rawPl (p + 1) a b else 0)) ^ 2)]
  set G : ℕ → ℕ → ℝ := fun a b => if a + b = p + 1 then ReaderLC.rawPl (p + 1) a b ^ 2 else 0 with hG
  have hsym : ∀ a b, G a b = G b a := by
    intro a b
    simp only [hG]
    by_cases hab : a + b = p + 1
    · rw [ite_eq_left hab, ite_eq_left (by omega), rawPl_sq_symm p a b hab]
    · rw [ite_eq_right hab, ite_eq_right (by omega)]
  have hdiag : ∀ a, G a a = 0 := by
    intro a
    simp only [hG]
    by_cases h : a + a = p + 1
    · rw [ite_eq_left h, rawPl_eq p a a h]; simp
    · rw [ite_eq_right h]
  have h2 := halve (p + 1 + 1) G hsym hdiag
  have hlt : ∀ a b, (if a < b then G a b else 0) =
      (if a < b ∧ a + b = p + 1 then ReaderLC.rawPl (p + 1) a b ^ 2 else 0) := by
    intro a b; simp only [hG, ite_and]
  simp only [hlt] at h2
  rw [normSum_eq] at h2
  have hfull : ∑ a ∈ range (p + 1 + 1), ∑ b ∈ range (p + 1 + 1), G a b =
      ∑ k ∈ range (p + 1).succ, G k (p + 1 - k) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ p + 1 := by simpa [Nat.lt_succ_iff] using ha
    rw [Finset.sum_eq_single (p + 1 - a)]
    · intro b _ hb; simp only [hG]; rw [ite_eq_right (by omega)]
    · intro hb; simp only [Finset.mem_range] at hb; omega
  rw [hfull] at h2
  have hterm : ∀ k ∈ range (p + 1).succ, ((1 / Real.sqrt 2) ^ (p + 1) *
      (if k + (p + 1 - k) = p + 1 then ReaderLC.rawPl (p + 1) k (p + 1 - k) else 0)) ^ 2 =
      (1 / 2) ^ (p + 1) * G k (p + 1 - k) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    simp only [hG]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), mul_pow, ← pow_mul, mul_comm (p + 1) 2,
      pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← h2, pow_succ]
  field_simp
  rw [← mul_pow]; norm_num

theorem relVec_norm (p a b : ℕ) :
    ReaderLB.relVec p a b / Real.sqrt (ReaderLB.relNormSq p) =
      OAI.Laughlin.pairLimitCoefficient p a b := by
  rw [relVec_eq, relNormSq_eq]
  unfold OAI.Laughlin.pairLimitCoefficient
  by_cases h : a + b = p + 1
  · rw [ite_eq_left h, ite_eq_left h, rawPl_eq p a b h]
    have hA : (0 : ℝ) < a.factorial * b.factorial := by positivity
    have hP : (0 : ℝ) < p.factorial := by positivity
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have key : Real.sqrt ((p.factorial : ℝ) / (((2 : ℕ) : ℝ) ^ p * a.factorial * b.factorial)) /
        Real.sqrt ((2 : ℕ) : ℝ) =
        (1 / Real.sqrt 2) ^ (p + 1) * (p.factorial / Real.sqrt (a.factorial * b.factorial)) /
          Real.sqrt p.factorial := by
      simp only [Nat.cast_ofNat]
      rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
      have e : ((1 / Real.sqrt 2) ^ (p + 1)) ^ 2 = (1 / 2) ^ (p + 1) := by
        rw [← pow_mul, mul_comm (p + 1) 2, pow_mul, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.sqrt_sq (le_of_lt (div_pos (mul_pos (by positivity)
        (div_pos hP (Real.sqrt_pos.mpr hA))) (Real.sqrt_pos.mpr hP)))]
      congr 1
      rw [div_pow, mul_pow, e, div_pow (p.factorial : ℝ), Real.sq_sqrt hA.le, Real.sq_sqrt hP.le]
      field_simp
      rw [one_div, inv_pow, pow_succ]
      field_simp
    linear_combination (-((a : ℝ) - b)) * key
  · rw [ite_eq_right h, ite_eq_right h]; simp

/-- Reader B's planar pair matrix elements are `∑_p v_p(a,b) v_p(c,d)` with the frozen tensor
coefficients `v_p = pairLimitCoefficient p` (relative-degree-one vectors, normalized in `𝓑 ⊗ 𝓑`). -/
theorem B_pairMatPl_eq (a b c d : ℕ) :
    ReaderLB.pairMatPl a b c d = ((∑ p ∈ range (a + b),
      OAI.Laughlin.pairLimitCoefficient p a b * OAI.Laughlin.pairLimitCoefficient p c d : ℝ) : ℂ) := by
  unfold ReaderLB.pairMatPl
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← relVec_norm, ← relVec_norm]
  have hR : 0 < ReaderLB.relNormSq p := by rw [relNormSq_eq]; positivity
  have hs := Real.mul_self_sqrt hR.le
  have hs' := Real.sqrt_pos.mpr hR
  field_simp
  rw [sq, hs]

end TargetO.LaughlinPlanar

#print axioms TargetO.LaughlinPlanar.C_plane
#print axioms TargetO.LaughlinPlanar.C_plane_mpr
#print axioms TargetO.LaughlinPlanar.C_plane_iff
#print axioms TargetO.LaughlinPlanar.B_pairMatPl_eq
