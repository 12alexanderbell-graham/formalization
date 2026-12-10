import Closure.A4CFrame
import Closure.A4CTime

/-!
# A4, reader C: Anthropic's frozen Theorem 22 ((min,+) and APSP) gives reader C's readings (run 2026-12-10T2228Z)

Given `ν ≥ 1`, Anthropic's claim at `κ = ⌈ν⌉₊` gives `P b T`; reader C's program is `prog sh P` at `c = b + 3`.
Eventually in `n`, the reader's instance becomes Anthropic's instance (APSP: edge `u → v` iff the presence cell is
nonzero, so the instance is `apspEdge` itself), `solve` turns Anthropic's run into a halting run of `prog sh P`,
and Anthropic's output condition becomes the reader's (`Path` over `Fin n` ↔ `Walk` over `ℕ`).
Uses from the interface only `solve`, `bigO_real`, `log2_le_clog`, `eventually_size`, `namesOK_eventually`,
`decodeInt_toNat`, `natAbs_le_ceil`, `pow_le_rpow`.
-/

namespace A4C

open Reader3SC Filter

/-! ## Lists -/

theorem rowByRow_eq_out {n : ℕ} (f : ℕ → ℤ) (w : Fin n → Fin n → ℤ)
    (hw : ∀ u v : Fin n, w u v = f (u.val * n + v.val)) :
    EndStatement.rowByRow w = List.ofFn (fun i : Fin (n * n) => f i.val) := by
  rw [List.ofFn_mul]
  unfold EndStatement.rowByRow
  simp [hw]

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

theorem mem_two {N : ℕ} (f g : ℕ → ℤ) (a : ℤ)
    (ha : a ∈ List.ofFn (fun k : Fin N => f k.val) ++ List.ofFn (fun k : Fin N => g k.val)) :
    ∃ k < N, a = f k ∨ a = g k := by
  simp only [List.mem_append, List.mem_ofFn] at ha
  rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k.val, k.isLt, Or.inl hk.symm⟩
  · exact ⟨k.val, k.isLt, Or.inr hk.symm⟩

theorem length_two {N : ℕ} (f g : ℕ → ℤ) :
    (List.ofFn (fun k : Fin N => f k.val) ++ List.ofFn (fun k : Fin N => g k.val)).length = 2 * N := by
  simp; omega

/-! ## Output -/

theorem expectedOut_some (sh : Shape) (W n γ f : ℕ) (hout : sh.out = some (γ, f)) (m' : Int → BitVec W) :
    (expectedOut sh W n true m').length = sh.M n ∧ ∀ idx < sh.M n,
      (expectedOut sh W n true m').getD idx 0 = (m' ((1 + sh.L n + idx : ℕ) : ℤ)).toNat := by
  simp only [expectedOut, hout, if_true]
  refine ⟨by simp, fun idx hidx => ?_⟩
  simp [List.getD_eq_getElem?_getD, hidx]

theorem toNat_of_toInt_one {W : ℕ} (hW : 2 ≤ W) (x : BitVec W) (h : x.toInt = 1) : x.toNat = 1 := by
  have hlt := x.isLt
  have h4 : 4 ≤ 2 ^ W := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [BitVec.toInt_eq_toNat_cond] at h
  generalize x.toNat = a at *
  generalize 2 ^ W = M at *
  split_ifs at h <;> omega

theorem toNat_of_toInt_zero {W : ℕ} (x : BitVec W) (h : x.toInt = 0) : x.toNat = 0 := by
  have hlt := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h
  generalize x.toNat = a at *
  generalize 2 ^ W = M at *
  split_ifs at h <;> omega

/-! ## Word size, time -/

theorem W_ge (b n : ℕ) : 3 ≤ wordSize (b + 3) n ∧ b * (Nat.log2 n + 1) ≤ wordSize (b + 3) n := by
  have h := log2_le_clog n
  unfold wordSize
  constructor
  · nlinarith
  · exact Nat.mul_le_mul (by omega) h

theorem setup_ev (P : List EndStatement.Instr) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ NamesOK (wordSize (b + 3) n) P ∧
      6 * (n + 1) ^ 2 + 6 < 2 ^ (wordSize (b + 3) n - 1) := by
  filter_upwards [eventually_ge_atTop 2, namesOK_eventually P (b + 3) (by omega),
    eventually_size (b + 3) (by omega) 6] with n h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem time_bound (T : ℕ → ℕ) (hT : EndStatement.BigO T (2.99942 : ℚ)) (sh : Shape)
    (hov : ∀ n, 1 ≤ n → overhead sh n ≤ 400 * n ^ 2) :
    ∃ C : ℝ, ∀ n ≥ 2, ∀ t' : ℕ, t' ≤ 10 * T n + overhead sh n →
      (t' : ℝ) ≤ C * (n : ℝ) ^ ((299942 : ℝ) / 100000) := by
  obtain ⟨K, _, hK⟩ := bigO_real T _ (by norm_num) hT
  have hr : (((2.99942 : ℚ)) : ℝ) = (299942 : ℝ) / 100000 := by norm_num
  rw [hr] at hK
  refine ⟨10 * K + 400, fun n hn t' ht' => ?_⟩
  have h1 := hK n hn
  have h2 := pow_le_rpow 2 ((299942 : ℝ) / 100000) (by norm_num) n (by omega)
  have h3 : (t' : ℝ) ≤ 10 * (T n : ℝ) + 400 * (n : ℝ) ^ 2 := by
    have := hov n (by omega)
    have : t' ≤ 10 * T n + 400 * n ^ 2 := by omega
    exact_mod_cast this
  nlinarith

/-! ## (min,+) -/

theorem C_thm22_minplus_of (h : EndStatement.Theorem_22_MinPlus) :
    type_of% @Reader3SC.reading_thm22_minplus := by
  intro ν hν
  obtain ⟨P, b, T, hT, hs⟩ := h ⌈ν⌉₊
  let sh : Shape := ⟨2, 2, some (1, 2), false⟩
  have hL : ∀ n, sh.L n = 2 * (n * n) := fun n => by simp only [sh, Shape.L]; ring
  have hM : ∀ n, sh.M n = n * n := fun n => by simp only [sh, Shape.M]; ring
  obtain ⟨C, hC⟩ := time_bound T hT sh (fun n hn => by
    simp only [overhead, hL, hM]
    simp only [sh, Option.map, Option.getD, Bool.false_eq_true, ↓reduceIte]
    nlinarith)
  refine ⟨b + 3, R, prog sh P, by omega, C, ?_⟩
  filter_upwards [setup_ev P b] with n ⟨hn2, hN, hsz⟩
  rintro cells ⟨hval, -⟩
  obtain ⟨hW3, hWb⟩ := W_ge b n
  let A : Fin n → Fin n → ℤ := fun i k => cells (i.val * n + k.val)
  let B : Fin n → Fin n → ℤ := fun k j => cells (n * n + (k.val * n + j.val))
  have hinp : EndStatement.MinPlusProduct.input (A, B) =
      List.ofFn (fun i : Fin (n * n) => cells i.val) ++
        List.ofFn (fun i : Fin (n * n) => cells (n * n + i.val)) := by
    show EndStatement.rowByRow A ++ EndStatement.rowByRow B = _
    rw [rowByRow_eq_out (fun i => cells i) A (fun _ _ => rfl),
      rowByRow_eq_out (fun i => cells (n * n + i)) B (fun _ _ => rfl)]
  have hbound : ∀ a ∈ EndStatement.MinPlusProduct.input (A, B), a.natAbs ≤ n ^ ⌈ν⌉₊ := by
    rw [hinp]
    intro a ha
    obtain ⟨k, hk, rfl | rfl⟩ := mem_two (fun i => cells i) (fun i => cells (n * n + i)) a ha
    · exact natAbs_le_ceil ν n (by omega) _ (hval _ (by nlinarith))
    · exact natAbs_le_ceil ν n (by omega) _ (hval _ (by nlinarith))
  obtain ⟨v, m', hex, hyes, hout⟩ := hs n (A, B) hbound (wordSize (b + 3) n) hWb
  have hlen : (EndStatement.MinPlusProduct.input (A, B)).length = sh.L n := by
    rw [hinp, length_two (fun i => cells i) (fun i => cells (n * n + i)), hL]
  have hget : ∀ i < sh.L n,
      (EndStatement.MinPlusProduct.input (A, B)).getD i 0 = fixCells sh n cells i := by
    intro i hi
    rw [hL] at hi
    rw [hinp, getD_two (fun i => cells i) (fun i => cells (n * n + i)) i hi]
    have hf : fixCells sh n cells i = cells i := by simp [fixCells, sh]
    rw [hf]
    split_ifs with h1
    · rfl
    · congr 1; omega
  have hsz' : n + 2 + sh.L n + sh.M n + n * n < 2 ^ (wordSize (b + 3) n - 1) := by
    rw [hL, hM]
    exact lt_of_le_of_lt (b := 6 * (n + 1) ^ 2 + 6) (by nlinarith) hsz
  obtain ⟨t', ht', d, hrun, hdout⟩ := solve sh P (wordSize (b + 3) n) n (by omega) hN
    (by simp [sh]) hsz' cells (by simp [sh]) _ hlen hget (T n) v m' hex
  have hv : v = true := hyes.2 trivial
  subst hv
  refine ⟨t', hC n hn2 t' ht', d, hrun, ?_⟩
  obtain ⟨hol, hog⟩ := expectedOut_some sh (wordSize (b + 3) n) n 1 2 rfl m'
  rw [hlen] at hout
  have hout' : ∀ i j : Fin n,
      (∃ k, (m' ((1 + sh.L n + (i.val * n + j.val) : ℕ) : ℤ)).toInt = A i k + B k j) ∧
        ∀ k, (m' ((1 + sh.L n + (i.val * n + j.val) : ℕ) : ℤ)).toInt ≤ A i k + B k j := hout
  rw [hdout]
  refine ⟨by rw [hol, hM], fun i j hi hj => ?_⟩
  have hij : i * n + j < sh.M n := by rw [hM]; nlinarith
  rw [hog _ hij, decodeInt_toNat _ (by omega)]
  obtain ⟨⟨k, hk⟩, hle⟩ := hout' ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨⟨k.val, k.isLt, ?_⟩, fun k' hk' => ?_⟩
  · rw [hk]; simp only [A, B]; rw [Nat.add_assoc (n * n)]
  · have := hle ⟨k', hk'⟩
    simp only [A, B] at this
    rw [Nat.add_assoc (n * n)]
    exact this


/-! ## APSP -/

theorem path_to_walk {n : ℕ} (cells : ℕ → ℤ) {i j : Fin n} {d : ℤ}
    (h : EndStatement.Path (fun u v : Fin n => apspEdge n cells u.val v.val) i j d) :
    Walk (apspEdge n cells) i.val j.val d := by
  induction h with
  | nil i => exact Walk.nil _
  | cons hij _ ih => exact Walk.cons hij ih

theorem walk_to_path {n : ℕ} (cells : ℕ → ℤ) {u t : ℕ} {d : ℤ}
    (h : Walk (apspEdge n cells) u t d) :
    ∀ hu : u < n, ∃ ht : t < n,
      EndStatement.Path (fun u v : Fin n => apspEdge n cells u.val v.val) ⟨u, hu⟩ ⟨t, ht⟩ d := by
  induction h with
  | nil u => exact fun hu => ⟨hu, EndStatement.Path.nil _⟩
  | @cons u v t x d he _ ih =>
    intro hu
    have hv : v < n := by
      by_contra hv
      simp [apspEdge, hv] at he
    obtain ⟨ht, hp⟩ := ih hv
    exact ⟨ht, EndStatement.Path.cons (j := ⟨v, hv⟩) he hp⟩

theorem C_thm22_apsp_of (h : EndStatement.Theorem_22_APSP) :
    type_of% @Reader3SC.reading_thm22_apsp := by
  intro ν hν
  obtain ⟨P, b, T, hT, hs⟩ := h ⌈ν⌉₊
  let sh : Shape := ⟨2, 2, some (2, 2), true⟩
  have hL : ∀ n, sh.L n = 2 * (n * n) := fun n => by simp only [sh, Shape.L]; ring
  have hM : ∀ n, sh.M n = 2 * (n * n) := fun n => by simp only [sh, Shape.M]; ring
  obtain ⟨C, hC⟩ := time_bound T hT sh (fun n hn => by
    simp only [overhead, hL, hM]
    simp only [sh, Option.map, Option.getD, ↓reduceIte]
    nlinarith)
  refine ⟨b + 3, R, prog sh P, by omega, C, ?_⟩
  filter_upwards [setup_ev P b] with n ⟨hn2, hN, hsz⟩
  rintro cells ⟨hval1, hval2, -, hneg⟩
  obtain ⟨hW3, hWb⟩ := W_ge b n
  let w : Fin n → Fin n → Option ℤ := fun u v => apspEdge n cells u.val v.val
  have hnegw : ∀ i d, EndStatement.Path w i i d → 0 ≤ d :=
    fun i d hp => hneg i.val i.isLt d (path_to_walk cells hp)
  let x : EndStatement.APSP.Instance n :=
    (Subtype.mk w hnegw : {w : Fin n → Fin n → Option ℤ // ∀ i d, EndStatement.Path w i i d → 0 ≤ d})
  let g : ℕ → ℤ := fun k => if cells k = 0 then 0 else cells (n * n + k)
  have hinp : EndStatement.APSP.input x =
      List.ofFn (fun i : Fin (n * n) => cells i.val) ++ List.ofFn (fun i : Fin (n * n) => g i.val) := by
    show EndStatement.rowByRow (fun i j => if (w i j).isSome then 1 else 0) ++
      EndStatement.rowByRow (fun i j => (w i j).getD 0) = _
    rw [rowByRow_eq_out (fun i => cells i) _ (fun u v => ?_), rowByRow_eq_out g _ (fun u v => ?_)]
    · have h1 : u.val * n + v.val < n * n := by
        have := u.isLt; have := v.isLt; nlinarith
      simp only [w, g, apspEdge, u.isLt, v.isLt, true_and]
      by_cases hc : cells (u.val * n + v.val) = 0
      · simp [hc]
      · simp [hc]; ring_nf
    · have h1 : u.val * n + v.val < n * n := by
        have := u.isLt; have := v.isLt; nlinarith
      simp only [w, apspEdge, u.isLt, v.isLt, true_and]
      rcases hval1 _ h1 with hc | hc <;> simp [hc]
  have hbound : ∀ a ∈ EndStatement.APSP.input x, a.natAbs ≤ n ^ ⌈ν⌉₊ := by
    rw [hinp]
    intro a ha
    obtain ⟨k, hk, rfl | rfl⟩ := mem_two (fun i => cells i) g a ha
    · have h1 : 1 ≤ n ^ ⌈ν⌉₊ := Nat.one_le_pow _ _ (by omega)
      rcases hval1 k hk with hc | hc <;> simp [hc] <;> omega
    · simp only [g]
      split_ifs
      · simp
      · exact natAbs_le_ceil ν n (by omega) _ (hval2 _ (by omega) (by nlinarith))
  obtain ⟨v, m', hex, hyes, hout⟩ := hs n x hbound (wordSize (b + 3) n) hWb
  have hlen : (EndStatement.APSP.input x).length = sh.L n := by
    rw [hinp, length_two (fun i => cells i) g, hL]
  have hget : ∀ i < sh.L n, (EndStatement.APSP.input x).getD i 0 = fixCells sh n cells i := by
    intro i hi
    rw [hL] at hi
    rw [hinp, getD_two (fun i => cells i) g i hi]
    simp only [fixCells, sh, g, true_and]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  have hsz' : n + 2 + sh.L n + sh.M n + n * n < 2 ^ (wordSize (b + 3) n - 1) := by
    rw [hL, hM]
    exact lt_of_le_of_lt (b := 6 * (n + 1) ^ 2 + 6) (by nlinarith) hsz
  obtain ⟨t', ht', d, hrun, hdout⟩ := solve sh P (wordSize (b + 3) n) n (by omega) hN
    (fun _ => hL n) hsz' cells (fun _ => hval1) _ hlen hget (T n) v m' hex
  have hv : v = true := hyes.2 trivial
  subst hv
  refine ⟨t', hC n hn2 t' ht', d, hrun, ?_⟩
  obtain ⟨hol, hog⟩ := expectedOut_some sh (wordSize (b + 3) n) n 2 2 rfl m'
  rw [hlen] at hout
  rw [hdout]
  refine ⟨by rw [hol, hM]; ring, fun u v hu hv => ?_⟩
  have hI : 2 * (u * n + v) + 1 < sh.M n := by rw [hM]; nlinarith
  rw [hog _ hI, hog _ (by omega), decodeInt_toNat _ (by omega)]
  have hout' :
      ((m' ((1 + sh.L n + 2 * (u * n + v) : ℕ) : ℤ)).toInt = 1 ∧
        EndStatement.Path w ⟨u, hu⟩ ⟨v, hv⟩ (m' ((1 + sh.L n + (2 * (u * n + v) + 1) : ℕ) : ℤ)).toInt ∧
        ∀ e, EndStatement.Path w ⟨u, hu⟩ ⟨v, hv⟩ e →
          (m' ((1 + sh.L n + (2 * (u * n + v) + 1) : ℕ) : ℤ)).toInt ≤ e) ∨
      ((m' ((1 + sh.L n + 2 * (u * n + v) : ℕ) : ℤ)).toInt = 0 ∧
        ∀ e, ¬ EndStatement.Path w ⟨u, hu⟩ ⟨v, hv⟩ e) := hout ⟨u, hu⟩ ⟨v, hv⟩
  rcases hout' with ⟨hf, hp, hmin⟩ | ⟨hf, hnp⟩
  · refine ⟨fun _ => ⟨toNat_of_toInt_one (by omega) _ hf, path_to_walk cells hp, fun e he => ?_⟩,
      fun hno => absurd ⟨_, path_to_walk cells hp⟩ hno⟩
    obtain ⟨_, hpe⟩ := walk_to_path cells he hu
    exact hmin e hpe
  · refine ⟨fun ⟨e, he⟩ => ?_, fun _ => toNat_of_toInt_zero _ hf⟩
    obtain ⟨_, hpe⟩ := walk_to_path cells he hu
    exact absurd hpe (hnp e)

end A4C

#print axioms A4C.C_thm22_minplus_of
#print axioms A4C.C_thm22_apsp_of
