import Closure.A4BKFrame
import Closure.A4BTime

/-!
# A4, reader B, Corollary 39: the zero-weight k-clique claim (run 2026-12-10T2228Z)

Reader B's statement of Corollary 39 (zero weight), derived from Anthropic's frozen statement through the compiler
`prog` of `A4BKProg` and the interface `zero`, `solve` (from `A4BKIface`, later `A4BKFrame`), and the proved
`A4B.size_all`, `A4B.names_all`, `A4B.log2_eq`, `A4C.bigO_real`, `A4C.pow_le_rpow`.

Recipe: for `k ≥ 3` and `ν ≥ 1`, Anthropic's claim at `k`, `κ = ν` gives `P b T`. Shape
`⟨k, k * k, 2, none, false, k * k + 4⟩`; reader B's program is `prog sh c' P` with `c' = max b c0 + j + 8`
(`c0` from `names_all`), reader B's word-size constant `c = 2c'`, threshold `N0 = 2`. n = 0: `zero`. n ≥ 1:
Anthropic's word `W = c' (⌊log₂ n⌋ + 1)`, reader B's word `2W`; reader B's instance `I` (only the blocks p < q are
read and bounded) is mapped to Anthropic's instance `w p q u v = if p < q then I p q u v else 0`, whose input list is
`expand k n xs` for reader B's integer input `xs`, and `solve`.
-/

namespace A4BK

open ReaderB3S

-- Helpers in their own namespace, so that no name can clash with `A4BKFrame`.
namespace KGlue

/-! ## Lists -/

theorem flat_eq (w n : ℕ) (f : Fin n → Fin n → ℤ) :
    flat w n f = (EndStatement.rowByRow f).map (enc w) := by
  simp [flat, EndStatement.rowByRow, List.ofFn_eq_map, List.flatMap, List.map_flatten, List.map_map,
    Function.comp_def]

theorem length_rowByRow {n : ℕ} (f : Fin n → Fin n → ℤ) : (EndStatement.rowByRow f).length = n * n := by
  simp [EndStatement.rowByRow, List.length_flatten, List.sum_ofFn]

theorem natAbs_le_of_abs {a : ℤ} {n ν : ℕ} (h : |a| ≤ (n : ℤ) ^ ν) : a.natAbs ≤ n ^ ν := by
  have h' : ((a.natAbs : ℕ) : ℤ) ≤ ((n ^ ν : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast h'

theorem getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (d : α) (i : ℕ) (hi : i < m) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem getD_flatten_blocks {α : Type} (L : List (List α)) (d : α) (m : ℕ) (hL : ∀ l ∈ L, l.length = m)
    (r s : ℕ) (hs : s < m) : L.flatten.getD (r * m + s) d = (L.getD r []).getD s d := by
  induction L generalizing r with
  | nil => simp
  | cons l L ih =>
    have hl : l.length = m := hL l (by simp)
    have hL' : ∀ l ∈ L, l.length = m := fun l' h' => hL l' (by simp [h'])
    cases r with
    | zero =>
      rw [List.flatten_cons, List.getD_append _ _ _ _ (by rw [hl]; omega)]
      simp
    | succ r =>
      rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by rw [hl, add_mul, one_mul]; omega)]
      have : (r + 1) * m + s - l.length = r * m + s := by rw [hl, add_mul, one_mul]; omega
      rw [this, ih hL' r]
      simp

theorem rowByRow_getD {n : ℕ} (f : Fin n → Fin n → ℤ) (s : ℕ) (hs : s < n * n) :
    (EndStatement.rowByRow f).getD s 0 =
      f ⟨s / n, Nat.div_lt_of_lt_mul hs⟩ ⟨s % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hs))⟩ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  unfold EndStatement.rowByRow
  have h1 : s = s / n * n + s % n := (Nat.div_add_mod' s n).symm
  conv_lhs => rw [h1]
  rw [getD_flatten_blocks _ _ n ?_ _ _ (Nat.mod_lt _ hn), getD_ofFn _ _ _ (Nat.div_lt_of_lt_mul hs),
    getD_ofFn _ _ _ (Nat.mod_lt _ hn)]
  intro l hl
  rw [List.mem_ofFn] at hl
  obtain ⟨u, rfl⟩ := hl
  simp

theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (m : ℕ) (h : ∀ a, (f a).length = m) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, h, ih]; ring

/-! ## Reader B's pair list -/

/-- Reader B's blocks p < q of `Fin k`, in lexicographic order (as in `KInit`). -/
def BL (k : ℕ) : List (Fin k × Fin k) :=
  ((List.finRange k).flatMap fun p => (List.finRange k).map fun q => (p, q)).filter
    (fun pq => decide (pq.1 < pq.2))

theorem BL_pairs (k : ℕ) : (BL k).map (fun pq => (pq.1.val, pq.2.val)) = pairs k := by
  unfold pairs BL
  rw [List.filter_flatMap, List.map_flatMap]
  simp only [List.filter_map, Function.comp_def, List.map_map]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  generalize List.finRange k = l
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : a < x
    · have h' : (a : ℕ) < x := h
      simp [h, h', ih]
    · have h' : ¬ (a : ℕ) < x := h
      simp [h, h', ih]

/-- Reader B's input as integers. -/
def xsOf {k n : ℕ} (I : KInst k n) : List ℤ :=
  (BL k).flatMap fun pq => EndStatement.rowByRow (I pq.1 pq.2)

/-- Reader B's blocks indexed by ℕ (0 outside `k`). -/
def Wn {k n : ℕ} (I : KInst k n) (p q : ℕ) : Fin n → Fin n → ℤ :=
  if h : p < k ∧ q < k then I ⟨p, h.1⟩ ⟨q, h.2⟩ else fun _ _ => 0

theorem xs_eq {k n : ℕ} (I : KInst k n) :
    xsOf I = (pairs k).flatMap fun pq => EndStatement.rowByRow (Wn I pq.1 pq.2) := by
  rw [← BL_pairs, List.flatMap_map]
  unfold xsOf
  apply List.flatMap_congr
  intro x _
  simp [Wn]

theorem init_eq {k n : ℕ} (w : ℕ) (I : KInst k n) :
    KInit k n w I = memOfList ([0, n] ++ (xsOf I).map (enc w)) := by
  unfold KInit xsOf BL
  rw [List.map_flatMap]
  simp only [flat_eq]

theorem xs_length {k n : ℕ} (I : KInst k n) : (xsOf I).length = (pairs k).length * (n * n) := by
  rw [xs_eq]
  exact length_flatMap_const _ _ _ (fun _ => length_rowByRow _)

theorem xs_getD {k n : ℕ} (I : KInst k n) (p q : ℕ) (hpq : p < q) (hq : q < k) (s : ℕ) (hs : s < n * n) :
    (xsOf I).getD ((pairs k).idxOf (p, q) * (n * n) + s) 0 =
      I ⟨p, by omega⟩ ⟨q, hq⟩ ⟨s / n, Nat.div_lt_of_lt_mul hs⟩
        ⟨s % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hs))⟩ := by
  have hmem : (p, q) ∈ pairs k := by
    simp [pairs]
    omega
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [xs_eq, List.flatMap_def, getD_flatten_blocks _ _ (n * n) ?_ _ _ hs]
  · rw [List.getD_eq_getElem (List.map _ (pairs k)) _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]
    rw [rowByRow_getD _ _ hs]
    have h2 : p < k ∧ q < k := ⟨by omega, hq⟩
    simp [Wn, h2]
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨pq, _, rfl⟩ := hl
    exact length_rowByRow _

/-! ## Anthropic's instance -/

/-- Anthropic's instance from reader B's: the blocks p ≥ q set to 0. -/
def wOf {k n : ℕ} (I : KInst k n) : Fin k → Fin k → Fin n → Fin n → ℤ :=
  fun p q u v => if p < q then I p q u v else 0

/-- Anthropic's input list of `wOf I`. -/
def inpOf {k n : ℕ} (I : KInst k n) : List ℤ :=
  (List.ofFn fun i => (List.ofFn fun j => EndStatement.rowByRow (wOf I i j)).flatten).flatten

theorem inp_length {k n : ℕ} (I : KInst k n) : (inpOf I).length = k * k * n ^ 2 := by
  have h1 : ∀ i : Fin k, (List.ofFn fun j => EndStatement.rowByRow (wOf I i j)).flatten.length = k * (n * n) := by
    intro i
    simp [List.length_flatten, length_rowByRow, List.sum_ofFn]
  simp only [inpOf, List.length_flatten, List.map_ofFn, Function.comp_def, h1, List.sum_ofFn]
  simp
  ring

theorem inp_getD {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (I : KInst k n) (a : ℕ) (ha : a < k * k * n ^ 2) :
    (inpOf I).getD a 0 = expand k n (xsOf I) a := by
  have hm : 0 < n * n := Nat.mul_pos hn hn
  unfold expand
  dsimp only
  have hd1 := Nat.div_add_mod' a (n * n)
  generalize hb : a / (n * n) = b at hd1 ⊢
  generalize hs : a % (n * n) = s at hd1 ⊢
  have hd2 := Nat.div_add_mod' b k
  generalize hp : b / k = p at hd2 ⊢
  generalize hq : b % k = q at hd2 ⊢
  have hsm : s < n * n := by rw [← hs]; exact Nat.mod_lt _ hm
  have hqk : q < k := by rw [← hq]; exact Nat.mod_lt _ (by omega)
  have ha' : a = p * (k * (n * n)) + (q * (n * n) + s) := by
    rw [← hd1, ← hd2]; ring
  have hbk : b < k * k := by
    by_contra hc
    have h3 : k * k * (n * n) ≤ b * (n * n) := Nat.mul_le_mul_right _ (by omega)
    have h4 : k * k * n ^ 2 = k * k * (n * n) := by ring
    omega
  have hpk : p < k := by rw [← hp]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hbk)
  have hqs : q * (n * n) + s < k * (n * n) := by
    have := Nat.mul_le_mul_right (n * n) (show q + 1 ≤ k by omega)
    rw [add_mul, one_mul] at this
    omega
  rw [ha']
  unfold inpOf
  rw [getD_flatten_blocks _ _ (k * (n * n)) ?_ p _ hqs, getD_ofFn _ _ _ hpk,
    getD_flatten_blocks _ _ (n * n) ?_ q s hsm, getD_ofFn _ _ _ hqk, rowByRow_getD _ _ hsm]
  · by_cases hpq : p < q
    · rw [if_pos hpq, xs_getD I p q hpq hqk s hsm]
      have : (⟨p, hpk⟩ : Fin k) < ⟨q, hqk⟩ := hpq
      simp [wOf, this]
    · rw [if_neg hpq]
      have : ¬ (⟨p, hpk⟩ : Fin k) < ⟨q, hqk⟩ := hpq
      simp [wOf, this]
  · intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    exact length_rowByRow _
  · intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    simp [List.length_flatten, length_rowByRow, List.sum_ofFn]

theorem inp_bound {k n ν : ℕ} (I : KInst k n) (hI : KGood k ν n I) : ∀ z ∈ inpOf I, z.natAbs ≤ n ^ ν := by
  intro z hz
  simp [inpOf, EndStatement.rowByRow, List.mem_flatten, List.mem_ofFn] at hz
  obtain ⟨p, q, u, v, rfl⟩ := hz
  by_cases h : p < q
  · simp only [wOf, if_pos h]
    exact natAbs_le_of_abs (hI p q u v h)
  · simp [wOf, h]

theorem yes_iff {k n : ℕ} (I : KInst k n) :
    (∃ v : Fin k → Fin n, (List.ofFn fun j => (List.ofFn fun i =>
      if i < j then wOf I i j (v i) (v j) else 0).sum).sum = 0) ↔ KYes I := by
  have key : ∀ v : Fin k → Fin n, (List.ofFn fun j => (List.ofFn fun i =>
      if i < j then wOf I i j (v i) (v j) else 0).sum).sum =
        ∑ p, ∑ q, (if p < q then I p q (v p) (v q) else 0) := by
    intro v
    simp only [List.sum_ofFn]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : p < q <;> simp [wOf, h]
  unfold KYes
  simp only [key]

end KGlue

open KGlue

/-! ## Corollary 39 -/

theorem B_cor39_zero_of (h : EndStatement.Corollary_39_ZeroWeight) : type_of% @ReaderB3S.reading_cor39_zero := by
  intro k hk ν _
  have hr : (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ) = (k : ℝ) - epsT * ((k / 3 : ℕ) : ℝ) := by
    push_cast
    norm_num [EndStatement.ε_T, epsT]
  have hk3 : ((k / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℚ) ≤ (k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ) := by
    have hq : ((k / 3 : ℕ) : ℚ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
    have hq0 : (0 : ℚ) ≤ ((k / 3 : ℕ) : ℚ) := by positivity
    norm_num [EndStatement.ε_T]
    linarith
  have hr2 : ((2 : ℕ) : ℝ) ≤ (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ) := by
    rw [hr]
    norm_num [epsT]
    linarith
  rw [← hr]
  obtain ⟨P, b, T, hT, hsol⟩ := h k hk ν
  obtain ⟨K, -, hK⟩ := A4C.bigO_real T _ hr0 hT
  obtain ⟨c0, hc0⟩ := A4B.names_all P
  set sh : Shape := ⟨k, k * k, 2, none, false, k * k + 4⟩ with hsh
  set c' := max b c0 + (k * k + 4) + 8 with hc'
  refine ⟨prog sh c' P, 2 * c', 17 * K + ((60 * (k * k) + 280 : ℕ) : ℝ), 2, by omega, by norm_num, ?_⟩
  intro n I hI
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hinit : ∀ w, KInit k 0 w I = memOfList [0, 0] := by
      intro w
      simp only [KInit, flat, List.finRange_zero, List.flatMap_nil]
      rw [List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
      rfl
    obtain ⟨hs, hm⟩ := zero sh c' P (wordSize (2 * c') 0)
    refine ⟨1, ?_, ?_, ?_⟩
    · rw [hinit]; exact hs
    · rw [hinit]
      refine ⟨fun ⟨v, _⟩ => (v ⟨0, by omega⟩).elim0, fun _ => hm⟩
    · intro h2; omega
  · set W := c' * (Nat.log 2 n + 1) with hWdef
    have hw : wordSize (2 * c') n = 2 * W := by simp only [wordSize, hWdef]; ring
    have hW8 : c' ≤ W := by
      rw [hWdef]
      calc c' = c' * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hWb : W ≥ b * (Nat.log2 n + 1) := by
      rw [A4B.log2_eq, hWdef]
      exact Nat.mul_le_mul_right _ (by omega)
    have hbound := inp_bound I hI
    obtain ⟨v, m', hex, hv, -⟩ := hsol n (show (EndStatement.ZeroWeightKClique k).Instance n from wOf I)
      hbound W hWb
    have hL : sh.L n = k * k * (n * n) := by simp [hsh, Shape.L, sq]
    have hj : 16 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j := by
      have h1 : k * k + 4 < 2 ^ (k * k + 4) := Nat.lt_two_pow_self
      have h2 : 2 ^ 4 ≤ 2 ^ (k * k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [hsh]
      constructor <;> omega
    have hsz : 2 ^ sh.j * (n * n) + 16 + sh.L n < 2 ^ (W - 1) := by
      have := A4B.size_all (k * k + 4) (k * k) (by simpa [hsh] using hj.2) c' (by omega) n hn
      rw [hL, hWdef]
      simp only [hsh]
      omega
    have hinp : (inpOf I).length = sh.L n ∧ ∀ a < sh.L n, (inpOf I).getD a 0 = expand sh.k n (xsOf I) a := by
      refine ⟨by rw [inp_length, hL, sq], fun a ha => ?_⟩
      rw [hL] at ha
      exact inp_getD (by omega) hn I a (by rw [sq]; exact ha)
    obtain ⟨t', ht', hstep, hfin⟩ := solve sh c' P W n (by omega) hWdef (by omega) (hc0 c' (by omega) n) hn
      ⟨rfl, rfl, rfl, rfl⟩ hj hsz (xsOf I) (xs_length I) (inpOf I) hinp (T n) v m' hex
    have hy : (EndStatement.ZeroWeightKClique k).yes (show (EndStatement.ZeroWeightKClique k).Instance n from wOf I)
        ↔ KYes I := yes_iff I
    refine ⟨t', ?_, ?_, ?_⟩
    · rw [hw, init_eq]; exact hstep
    · rw [hw, init_eq]
      refine ⟨fun hy' => ?_, fun hy' => ?_⟩
      · rw [hfin, if_pos (hv.mpr (hy.mpr hy'))]
      · have : v = false := by
          cases v
          · rfl
          · exact absurd (hy.mp (hv.mp rfl)) hy'
        rw [hfin, this]
        rfl
    · intro hn2
      have hov : overheadK sh n ≤ 60 * (k * k * n ^ 2) + 280 * n ^ 2 := by
        have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
        have hlog := Nat.log_le_self 2 n
        have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
        have hkk : k * k ≤ k * k * n ^ 2 := Nat.le_mul_of_pos_right _ h1
        simp only [overheadK, Shape.L, hsh]
        omega
      have h1 : (t' : ℝ) ≤ 17 * (T n : ℝ) + (overheadK sh n : ℝ) := by exact_mod_cast ht'
      have h2 := hK n hn2
      have h3 : (overheadK sh n : ℝ) ≤ ((60 * (k * k) + 280 : ℕ) : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
        have : overheadK sh n ≤ (60 * (k * k) + 280) * n ^ 2 := by
          calc overheadK sh n ≤ 60 * (k * k * n ^ 2) + 280 * n ^ 2 := hov
            _ = (60 * (k * k) + 280) * n ^ 2 := by ring
        exact_mod_cast this
      have h4 := A4C.pow_le_rpow 2 _ hr2 n (by omega)
      have h5 : ((60 * (k * k) + 280 : ℕ) : ℝ) * (n : ℝ) ^ (2 : ℕ) ≤
          ((60 * (k * k) + 280 : ℕ) : ℝ) * (n : ℝ) ^ (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      calc (t' : ℝ) ≤ 17 * (K * (n : ℝ) ^ (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ)) +
            ((60 * (k * k) + 280 : ℕ) : ℝ) * (n : ℝ) ^ (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ) := by
            linarith
        _ = _ := by ring

end A4BK

#print axioms A4BK.B_cor39_zero_of
