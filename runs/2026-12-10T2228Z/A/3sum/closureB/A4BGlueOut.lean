import Closure.A4BFrame
import Closure.A4BTime

/-!
# A4, reader B: Anthropic's frozen Theorem 22 ((min,+) and APSP) gives reader B's readings (run 2026-12-10T2228Z)

Given `ν`, Anthropic's claim at `κ = ν` gives `P b T`; reader B's program is `prog sh c' P` with
`c' = max b c0 + 12` (`c0` from `names_all`), reader word constant `c = 2 c'`, threshold `N0 = 2`.
`n = 0`: `zero` (the output conditions quantify over `Fin 0`). `n ≥ 1`: Anthropic's word size is
`W = c' (⌊log₂ n⌋ + 1)`, reader B's is `2W`; reader B's initial memory is `[0, n]` followed by Anthropic's input
encoded in `2W` bits (APSP: the 0/1 flags encode to themselves, absent weights are 0 in both), `solve` turns
Anthropic's run into a halting run of `prog sh c' P`, and Anthropic's output condition on `toInt` becomes the
reader's (`Path` ↔ `Walk`, both over `Fin n`).
Uses from the interface only `zero`, `solve`, `size_all`, `names_all`, `log2_eq`.
-/

namespace A4B

open ReaderB3S

/-! ## Lists -/

theorem rowByRow_eq_out {n : ℕ} (f : ℕ → ℤ) (w : Fin n → Fin n → ℤ)
    (hw : ∀ u v : Fin n, w u v = f (u.val * n + v.val)) :
    EndStatement.rowByRow w = List.ofFn (fun i : Fin (n * n) => f i.val) := by
  rw [List.ofFn_mul]
  unfold EndStatement.rowByRow
  simp [hw]

/-- Entry `k` of the row-by-row listing. -/
def ent {n : ℕ} (w : Fin n → Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : k < n * n then
    w ⟨k / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by rintro rfl; simp at h))).2 h⟩
      ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩
  else 0

theorem ent_eq {n : ℕ} (w : Fin n → Fin n → ℤ) (u v : Fin n) : w u v = ent w (u.val * n + v.val) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact u.elim0)
  have h1 : u.val * n + v.val < n * n := by
    have := u.isLt; have := v.isLt; nlinarith
  have hd : (u.val * n + v.val) / n = u.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.isLt, zero_add]
  have hm : (u.val * n + v.val) % n = v.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  unfold ent
  rw [dif_pos h1]
  congr 1 <;> ext <;> simp [hd, hm]

theorem rowByRow_ent {n : ℕ} (w : Fin n → Fin n → ℤ) :
    EndStatement.rowByRow w = List.ofFn (fun i : Fin (n * n) => ent w i.val) :=
  rowByRow_eq_out _ w (ent_eq w)

theorem getD_ofFn' {N : ℕ} (f : ℕ → ℤ) (i : ℕ) (hi : i < N) :
    (List.ofFn (fun k : Fin N => f k.val)).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_two {N : ℕ} (f g : ℕ → ℤ) (i : ℕ) (hi : i < 2 * N) :
    (List.ofFn (fun k : Fin N => f k.val) ++ List.ofFn (fun k : Fin N => g k.val)).getD i 0 =
      if i < N then f i else g (i - N) := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    exact getD_ofFn' f i h
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    exact getD_ofFn' g _ (by omega)

theorem length_rowByRow_o {n : ℕ} (w : Fin n → Fin n → ℤ) : (EndStatement.rowByRow w).length = n * n := by
  rw [rowByRow_ent]; simp

theorem mem_rowByRow_o {n : ℕ} {w : Fin n → Fin n → ℤ} {a : ℤ} (h : a ∈ EndStatement.rowByRow w) :
    ∃ i j, w i j = a := by
  simpa [EndStatement.rowByRow] using h

theorem flat_gen (n w : ℕ) (f : Fin n → Fin n → ℤ) (g : Fin n → Fin n → ℕ) (h : ∀ i j, g i j = enc w (f i j)) :
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => g i j) =
      (EndStatement.rowByRow f).map (enc w) := by
  simp [EndStatement.rowByRow, h, List.map_flatten, List.ofFn_eq_map, List.flatMap_def, Function.comp_def]

theorem flat_eq_o (n w : ℕ) (f : Fin n → Fin n → ℤ) : flat w n f = (EndStatement.rowByRow f).map (enc w) :=
  flat_gen n w f _ (fun _ _ => rfl)

/-! ## Words -/

theorem natAbs_le {a : ℤ} {n ν : ℕ} (h : |a| ≤ (n : ℤ) ^ ν) : a.natAbs ≤ n ^ ν := by
  have : ((a.natAbs : ℕ) : ℤ) ≤ ((n ^ ν : ℕ) : ℤ) := by
    push_cast; simpa using h
  exact_mod_cast this

theorem enc_one {w : ℕ} (hw : 1 ≤ w) : enc w 1 = 1 := by
  unfold enc
  have h2 : (2 : ℤ) ≤ 2 ^ w := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  rw [Int.emod_eq_of_lt (by norm_num) (by omega)]; rfl

theorem enc_zero (w : ℕ) : enc w 0 = 0 := by simp [enc]

/-! ## Time -/

theorem time_bound (T : ℕ → ℕ) (hT : EndStatement.BigO T (2.99942 : ℚ)) (sh : Shape)
    (hov : ∀ n, 1 ≤ n → overhead sh n ≤ 500 * n ^ 2) :
    ∃ C : ℝ, ∀ n ≥ 2, ∀ t' : ℕ, t' ≤ 17 * T n + overhead sh n →
      (t' : ℝ) ≤ C * (n : ℝ) ^ ((299942 : ℝ) / 100000) := by
  obtain ⟨K, _, hK⟩ := A4C.bigO_real T _ (by norm_num) hT
  have hr : (((2.99942 : ℚ)) : ℝ) = (299942 : ℝ) / 100000 := by norm_num
  rw [hr] at hK
  refine ⟨17 * K + 500, fun n hn t' ht' => ?_⟩
  have h1 := hK n hn
  have h2 := A4C.pow_le_rpow 2 ((299942 : ℝ) / 100000) (by norm_num) n (by omega)
  have h3 : (t' : ℝ) ≤ 17 * (T n : ℝ) + 500 * (n : ℝ) ^ 2 := by
    have := hov n (by omega)
    have : t' ≤ 17 * T n + 500 * n ^ 2 := by omega
    exact_mod_cast this
  nlinarith

/-- (min,+): `2 n²` input words, one group of `n²` output words. -/
def shMP : Shape := ⟨2, 2, some 1, false, 4⟩

/-- APSP: `2 n²` input words (flags, weights), two output words per pair, the fix pass. -/
def shAP : Shape := ⟨2, 2, some 2, true, 4⟩

theorem ov_MP (n : ℕ) (hn : 1 ≤ n) : overhead shMP n ≤ 500 * n ^ 2 := by
  have hl := Nat.log_le_self 2 n
  have hnn := Nat.le_mul_self n
  have e : n ^ 2 = n * n := sq n
  simp only [overhead, shMP, Shape.L, Shape.M, Option.getD, Bool.false_eq_true, ↓reduceIte, e]
  generalize n * n = N at *
  omega

theorem ov_AP (n : ℕ) (hn : 1 ≤ n) : overhead shAP n ≤ 500 * n ^ 2 := by
  have hl := Nat.log_le_self 2 n
  have hnn := Nat.le_mul_self n
  have e : n ^ 2 = n * n := sq n
  simp only [overhead, shAP, Shape.L, Shape.M, Option.getD, ↓reduceIte, e]
  generalize n * n = N at *
  omega

/-! ## (min,+) -/

theorem B_thm22_minplus_of (h : EndStatement.Theorem_22_MinPlus) :
    type_of% @ReaderB3S.reading_thm22_minplus := by
  intro ν
  obtain ⟨P, b, T, hT, hs⟩ := h ν
  obtain ⟨c0, hc0⟩ := names_all P
  obtain ⟨C, hC⟩ := time_bound T hT shMP ov_MP
  set c' := max b c0 + 12 with hc'
  refine ⟨prog shMP c' P, 2 * c', C, 2, by omega, by norm_num, ?_⟩
  rintro n ⟨A, B⟩ ⟨hA, hB⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hi : MPInit 0 (wordSize (2 * c') 0) (A, B) = memOfList [0, 0] := by
      simp [MPInit, flat]
    obtain ⟨h1, -⟩ := zero shMP c' P (wordSize (2 * c') 0)
    refine ⟨1, by rw [hi]; exact h1, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun h => by omega⟩
  set Wd := c' * (Nat.log 2 n + 1) with hWd
  have hw : wordSize (2 * c') n = 2 * Wd := by simp only [wordSize, hWd]; ring
  have hWb : Wd ≥ b * (Nat.log2 n + 1) := by
    rw [log2_eq]; exact Nat.mul_le_mul_right _ (by omega)
  have hW2 : 2 ≤ Wd := by
    have : 1 ≤ Nat.log 2 n + 1 := by omega
    have : 12 ≤ c' := by omega
    nlinarith
  let x : EndStatement.MinPlusProduct.Instance n := (A, B)
  have hinp : EndStatement.MinPlusProduct.input x = EndStatement.rowByRow A ++ EndStatement.rowByRow B := rfl
  have hlen : (EndStatement.MinPlusProduct.input x).length = shMP.L n := by
    rw [hinp, List.length_append, length_rowByRow_o, length_rowByRow_o]
    simp only [shMP, Shape.L]; ring
  have hbound : ∀ a ∈ EndStatement.MinPlusProduct.input x, a.natAbs ≤ n ^ ν := by
    intro a ha
    rw [hinp, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      exact natAbs_le (hA i j)
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      exact natAbs_le (hB i j)
  obtain ⟨v, m', hex, hyes, hout⟩ := hs n x hbound Wd hWb
  have hsz : 2 ^ shMP.j * (n * n) + 16 + shMP.L n + shMP.M n < 2 ^ (Wd - 1) := by
    have := size_all 4 2 (by norm_num) c' (by omega) n hn
    rw [← hWd] at this
    have e : n ^ 2 = n * n := sq n
    simp only [shMP, Shape.L, Shape.M, Option.getD, e]
    generalize n * n = N at *
    generalize 2 ^ (Wd - 1) = X at *
    omega
  obtain ⟨t', ht', hstop, hok⟩ := solve shMP c' P Wd n (by omega) hWd hW2 (hc0 c' (by omega) n) hn
    (by simp [shMP]) (by simp [shMP]) (fun g hg => by simp [shMP] at hg; omega)
    (fun h => by simp [shMP] at h) hsz
    (EndStatement.MinPlusProduct.input x) hlen (fun h => by simp [shMP] at h)
    (EndStatement.MinPlusProduct.input x) ⟨hlen, fun i _ => by simp [fixList, shMP]⟩ (T n) v m' hex
  have hinit : MPInit n (2 * Wd) (A, B) =
      memOfList ([0, n] ++ (EndStatement.MinPlusProduct.input x).map (enc (2 * Wd))) := by
    rw [hinp]; simp only [MPInit, flat_eq_o, List.map_append, List.append_assoc]
  have hv : v = true := hyes.2 trivial
  rw [hw, hinit]
  refine ⟨t', hstop, ?_, fun h2 => hC n h2 t' ht'⟩
  set mem := (runFor (2 * Wd) (prog shMP c' P) t'
    (memOfList ([0, n] ++ (EndStatement.MinPlusProduct.input x).map (enc (2 * Wd))))).mem
  have hO : v = true → ∀ I < n * n, ∀ r < 1, mem (2 + 2 * (n * n) + r * (n * n) + I) =
      enc (2 * Wd) (m' ((1 + shMP.L n + 1 * I + r : ℕ) : Int)).toInt := hok
  refine ⟨fun i j => (m' ((1 + (EndStatement.MinPlusProduct.input x).length + (i.val * n + j.val) : ℕ) :
      Int)).toInt, hout, fun i j => ?_⟩
  have hI : i.val * n + j.val < n * n := by
    have := i.isLt; have := j.isLt; nlinarith
  have := hO hv _ hI 0 (by norm_num)
  have e1 : 2 + 2 * (n * n) + 0 * (n * n) + (i.val * n + j.val) = 2 + 2 * (n * n) + (i.val * n + j.val) := by
    ring
  have e2 : 1 + shMP.L n + 1 * (i.val * n + j.val) + 0 =
      1 + (EndStatement.MinPlusProduct.input x).length + (i.val * n + j.val) := by
    rw [hlen]; ring
  rw [e1, e2] at this
  exact this

/-! ## APSP -/

theorem path_to_walk {n : ℕ} {w : Fin n → Fin n → Option ℤ} {i j : Fin n} {d : ℤ}
    (h : EndStatement.Path w i j d) : Walk w i j d := by
  induction h with
  | nil i => exact Walk.refl i
  | cons hij _ ih => exact Walk.step hij ih

theorem walk_to_path {n : ℕ} {w : Fin n → Fin n → Option ℤ} {i j : Fin n} {d : ℤ}
    (h : Walk w i j d) : EndStatement.Path w i j d := by
  induction h with
  | refl i => exact EndStatement.Path.nil i
  | step hij _ ih => exact EndStatement.Path.cons hij ih

theorem ent_01 {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ i j, f i j = 0 ∨ f i j = 1) (k : ℕ) :
    ent f k = 0 ∨ ent f k = 1 := by
  unfold ent
  by_cases hk : k < n * n
  · rw [dif_pos hk]; exact hf _ _
  · rw [dif_neg hk]; exact Or.inl rfl

theorem ent_imp {n : ℕ} (f g : Fin n → Fin n → ℤ) (hfg : ∀ i j, f i j = 0 → g i j = 0) (k : ℕ)
    (h : ent f k = 0) : ent g k = 0 := by
  unfold ent at *
  by_cases hk : k < n * n
  · rw [dif_pos hk] at h ⊢; exact hfg _ _ h
  · rw [dif_neg hk]

theorem B_thm22_apsp_of (h : EndStatement.Theorem_22_APSP) :
    type_of% @ReaderB3S.reading_thm22_apsp := by
  intro ν
  obtain ⟨P, b, T, hT, hs⟩ := h ν
  obtain ⟨c0, hc0⟩ := names_all P
  obtain ⟨C, hC⟩ := time_bound T hT shAP ov_AP
  set c' := max b c0 + 12 with hc'
  refine ⟨prog shAP c' P, 2 * c', C, 2, by omega, by norm_num, ?_⟩
  rintro n Wg ⟨hneg, hbd⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hi : APSPInit 0 (wordSize (2 * c') 0) Wg = memOfList [0, 0] := by
      simp [APSPInit]
    obtain ⟨h1, -⟩ := zero shAP c' P (wordSize (2 * c') 0)
    exact ⟨1, by rw [hi]; exact h1, fun i => i.elim0, fun h => by omega⟩
  set Wd := c' * (Nat.log 2 n + 1) with hWd
  have hw : wordSize (2 * c') n = 2 * Wd := by simp only [wordSize, hWd]; ring
  have hWb : Wd ≥ b * (Nat.log2 n + 1) := by
    rw [log2_eq]; exact Nat.mul_le_mul_right _ (by omega)
  have hW2 : 2 ≤ Wd := by
    have : 1 ≤ Nat.log 2 n + 1 := by omega
    have : 12 ≤ c' := by omega
    nlinarith
  have hneg' : ∀ i d, EndStatement.Path Wg i i d → 0 ≤ d := fun i d hp => hneg i d (path_to_walk hp)
  let x : EndStatement.APSP.Instance n :=
    (Subtype.mk Wg hneg' : {w : Fin n → Fin n → Option ℤ // ∀ i d, EndStatement.Path w i i d → 0 ≤ d})
  let flagI : Fin n → Fin n → ℤ := fun i j => if (Wg i j).isSome then 1 else 0
  let wtI : Fin n → Fin n → ℤ := fun i j => (Wg i j).getD 0
  have hinp : EndStatement.APSP.input x = EndStatement.rowByRow flagI ++ EndStatement.rowByRow wtI := rfl
  have hlen : (EndStatement.APSP.input x).length = shAP.L n := by
    rw [hinp, List.length_append, length_rowByRow_o, length_rowByRow_o]
    simp only [shAP, Shape.L]; ring
  have hbound : ∀ a ∈ EndStatement.APSP.input x, a.natAbs ≤ n ^ ν := by
    intro a ha
    rw [hinp, List.mem_append] at ha
    have h1 : 1 ≤ n ^ ν := Nat.one_le_pow _ _ hn
    rcases ha with ha | ha
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      simp only [flagI]
      split_ifs
      · simpa using h1
      · simp
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      simp only [wtI]
      cases hc : Wg i j with
      | none => simp
      | some y => simpa using natAbs_le (hbd i j y hc)
  obtain ⟨v, m', hex, hyes, hout⟩ := hs n x hbound Wd hWb
  have hsz : 2 ^ shAP.j * (n * n) + 16 + shAP.L n + shAP.M n < 2 ^ (Wd - 1) := by
    have := size_all 4 2 (by norm_num) c' (by omega) n hn
    rw [← hWd] at this
    have e : n ^ 2 = n * n := sq n
    simp only [shAP, Shape.L, Shape.M, Option.getD, e]
    generalize n * n = N at *
    generalize 2 ^ (Wd - 1) = X at *
    omega
  have hxs : EndStatement.APSP.input x =
      List.ofFn (fun k : Fin (n * n) => ent flagI k.val) ++ List.ofFn (fun k : Fin (n * n) => ent wtI k.val) := by
    rw [hinp, rowByRow_ent, rowByRow_ent]
  have hpres : shAP.fix = true → ∀ i < n * n,
      (EndStatement.APSP.input x).getD i 0 = 0 ∨ (EndStatement.APSP.input x).getD i 0 = 1 := by
    intro _ i hi
    rw [hxs, getD_two _ _ i (by omega), if_pos hi]
    exact ent_01 flagI (fun u w => by simp only [flagI]; split_ifs <;> simp) i
  have hfx : ∀ i < shAP.L n, (EndStatement.APSP.input x).getD i 0 = fixList shAP n (EndStatement.APSP.input x) i := by
    intro i hi
    have hi' : i < 2 * (n * n) := by
      have : shAP.L n = 2 * (n * n) := by simp only [shAP, Shape.L]; ring
      omega
    unfold fixList
    split_ifs with hc
    · obtain ⟨-, h1, -, h3⟩ := hc
      rw [hxs, getD_two _ _ (i - n * n) (by omega), if_pos (by omega)] at h3
      rw [hxs, getD_two _ _ i hi', if_neg (by omega)]
      exact ent_imp flagI wtI (fun u w hu => by
        simp only [flagI, wtI] at hu ⊢
        cases hc : Wg u w <;> simp_all) _ h3
    · rfl
  obtain ⟨t', ht', hstop, hok⟩ := solve shAP c' P Wd n (by omega) hWd hW2 (hc0 c' (by omega) n) hn
    (by simp [shAP]) (by simp [shAP]) (fun g hg => by simp [shAP] at hg; omega)
    (fun _ => ⟨by simp only [shAP, Shape.L]; ring, rfl⟩) hsz
    (EndStatement.APSP.input x) hlen hpres
    (EndStatement.APSP.input x) ⟨hlen, hfx⟩ (T n) v m' hex
  have hinit : APSPInit n (2 * Wd) Wg =
      memOfList ([0, n] ++ (EndStatement.APSP.input x).map (enc (2 * Wd))) := by
    rw [hinp]
    simp only [APSPInit, List.map_append, List.append_assoc]
    rw [flat_gen n (2 * Wd) flagI _ (fun i j => by
        simp only [flagI]; split_ifs
        · exact (enc_one (by omega)).symm
        · exact (enc_zero _).symm),
      flat_gen n (2 * Wd) wtI _ (fun i j => rfl)]
  have hv : v = true := hyes.2 trivial
  rw [hw, hinit]
  refine ⟨t', hstop, ?_, fun h2 => hC n h2 t' ht'⟩
  set mem := (runFor (2 * Wd) (prog shAP c' P) t'
    (memOfList ([0, n] ++ (EndStatement.APSP.input x).map (enc (2 * Wd))))).mem
  have hO : v = true → ∀ I < n * n, ∀ r < 2, mem (2 + 2 * (n * n) + r * (n * n) + I) =
      enc (2 * Wd) (m' ((1 + shAP.L n + 2 * I + r : ℕ) : Int)).toInt := hok
  intro i j
  have hI : i.val * n + j.val < n * n := by
    have := i.isLt; have := j.isLt; nlinarith
  have hf := hO hv _ hI 0 (by norm_num)
  have hd := hO hv _ hI 1 (by norm_num)
  have e1 : 2 + 2 * (n * n) + 0 * (n * n) + (i.val * n + j.val) = 2 + 2 * (n * n) + (i.val * n + j.val) := by
    ring
  have e2 : 1 + shAP.L n + 2 * (i.val * n + j.val) + 0 =
      1 + (EndStatement.APSP.input x).length + 2 * (i.val * n + j.val) := by
    rw [hlen]; ring
  have e3 : 2 + 2 * (n * n) + 1 * (n * n) + (i.val * n + j.val) = 2 + 3 * (n * n) + (i.val * n + j.val) := by
    ring
  have e4 : 1 + shAP.L n + 2 * (i.val * n + j.val) + 1 =
      1 + (EndStatement.APSP.input x).length + (2 * (i.val * n + j.val) + 1) := by
    rw [hlen]; ring
  rw [e1, e2] at hf
  rw [e3, e4] at hd
  have hout' :
      ((m' ((1 + (EndStatement.APSP.input x).length + 2 * (i.val * n + j.val) : ℕ) : ℤ)).toInt = 1 ∧
        EndStatement.Path Wg i j
          (m' ((1 + (EndStatement.APSP.input x).length + (2 * (i.val * n + j.val) + 1) : ℕ) : ℤ)).toInt ∧
        ∀ e, EndStatement.Path Wg i j e →
          (m' ((1 + (EndStatement.APSP.input x).length + (2 * (i.val * n + j.val) + 1) : ℕ) : ℤ)).toInt ≤ e) ∨
      ((m' ((1 + (EndStatement.APSP.input x).length + 2 * (i.val * n + j.val) : ℕ) : ℤ)).toInt = 0 ∧
        ∀ e, ¬ EndStatement.Path Wg i j e) := hout i j
  rcases hout' with ⟨hf1, hp, hmin⟩ | ⟨hf0, hnp⟩
  · refine ⟨fun _ => ⟨by rw [hf, hf1]; exact enc_one (by omega), _,
      ⟨path_to_walk hp, fun e he => hmin e (walk_to_path he)⟩, hd⟩,
      fun hno => absurd ⟨_, path_to_walk hp⟩ hno⟩
  · refine ⟨fun ⟨e, he⟩ => absurd (walk_to_path he) (hnp e), fun _ => ?_⟩
    rw [hf, hf0]; exact enc_zero _

end A4B

#print axioms A4B.B_thm22_minplus_of
#print axioms A4B.B_thm22_apsp_of
