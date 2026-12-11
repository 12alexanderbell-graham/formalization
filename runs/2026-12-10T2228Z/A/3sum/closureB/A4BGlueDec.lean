import Closure.A4BFrame
import Closure.A4BTime

/-!
# A4, reader B: the decision claims (run 2026-12-10T2228Z)

Reader B's statements of Theorem 22 (3SUM) and Theorem 19 (Exact Triangle), derived from Anthropic's frozen
statements through the compiler `prog` of `A4BProg` and the interface `zero`, `solve`, `size_all`, `names_all`,
`log2_eq`.

Recipe: for `ν`, Anthropic's claim at `κ = ν` gives `P b T`. Reader B's program is `prog sh c' P` with
`c' = max b c0 + j + 8` (`c0` from `names_all`), reader B's word-size constant `c = 2c'`, threshold `N0 = 2`.
n = 0: `zero`. n ≥ 1: Anthropic's word `W = c' (⌊log₂ n⌋ + 1)`, reader B's word `2W`, and `solve`.
-/

namespace A4B

open ReaderB3S

/-! ## Lists -/

theorem flat_eq (w n : ℕ) (f : Fin n → Fin n → ℤ) :
    flat w n f = (EndStatement.rowByRow f).map (enc w) := by
  simp [flat, EndStatement.rowByRow, List.ofFn_eq_map, List.flatMap, List.map_flatten, List.map_map,
    Function.comp_def]

theorem length_rowByRow {n : ℕ} (f : Fin n → Fin n → ℤ) : (EndStatement.rowByRow f).length = n * n := by
  simp [EndStatement.rowByRow, List.length_flatten, List.sum_ofFn]

theorem mem_rowByRow {n : ℕ} (f : Fin n → Fin n → ℤ) (a : ℤ) (h : a ∈ EndStatement.rowByRow f) :
    ∃ i j, f i j = a := by
  simpa [EndStatement.rowByRow, List.mem_flatten, List.mem_ofFn] using h

theorem natAbs_le_of_abs {a : ℤ} {n ν : ℕ} (h : |a| ≤ (n : ℤ) ^ ν) : a.natAbs ≤ n ^ ν := by
  have h' : ((a.natAbs : ℕ) : ℤ) ≤ ((n ^ ν : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast h'

/-! ## The generic step -/

/-- A decision problem of shape `sh` (no output, no fix), with reader B's instance mapped to Anthropic's. -/
theorem generic {Q : EndStatement.Problem} {r : ℚ} (hr0 : 0 ≤ r) (h : Q.SolvedInTime r)
    (sh : Shape) (hout : sh.out = none) (hfix : sh.fix = false) (he : sh.e ≤ 2)
    (hj : 16 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j) (hL : ∀ n, sh.L n ≤ sh.α * (n * n))
    (hov : ∃ A : ℝ, ∀ n ≥ 1, (overhead sh n : ℝ) ≤ A * (n : ℝ) ^ (r : ℝ)) (κ : ℕ)
    {Inst : ℕ → Type} {Good : ∀ n, Inst n → Prop} {init : ∀ n, ℕ → Inst n → ℕ → ℕ}
    {ok : ∀ n, ℕ → Inst n → (ℕ → ℕ) → Prop}
    (h0 : ∀ I : Inst 0, Good 0 I → ∀ w, init 0 w I = memOfList [0, 0] ∧ ∀ m : ℕ → ℕ, m 0 = 0 → ok 0 w I m)
    (henc : ∀ n ≥ 1, ∀ I : Inst n, Good n I → ∃ x : Q.Instance n,
      (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) ∧ (Q.input x).length = sh.L n ∧
      (∀ w, init n w I = memOfList ([0, n] ++ (Q.input x).map (enc w))) ∧
      ∀ w (m : ℕ → ℕ), (Q.yes x → m 0 = 1) → (¬ Q.yes x → m 0 = 0) → ok n w I m) :
    Solves (r : ℝ) Inst Good init ok := by
  obtain ⟨P, b, T, hT, hsol⟩ := h κ
  obtain ⟨K, -, hK⟩ := A4C.bigO_real T r hr0 hT
  obtain ⟨A, hA⟩ := hov
  obtain ⟨c0, hc0⟩ := names_all P
  refine ⟨prog sh (max b c0 + sh.j + 8) P, 2 * (max b c0 + sh.j + 8), 17 * K + A, 2, by omega, by norm_num, ?_⟩
  intro n I hI
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hinit, hok⟩ := h0 I hI (wordSize (2 * (max b c0 + sh.j + 8)) 0)
    obtain ⟨hs, hm⟩ := zero sh (max b c0 + sh.j + 8) P (wordSize (2 * (max b c0 + sh.j + 8)) 0)
    refine ⟨1, ?_, ?_, ?_⟩
    · rw [hinit]; exact hs
    · rw [hinit]; exact hok _ hm
    · intro h2; omega
  · obtain ⟨x, hin, hlen, hinit, hok⟩ := henc n hn I hI
    set c' := max b c0 + sh.j + 8 with hc'
    set W := c' * (Nat.log 2 n + 1) with hWdef
    have hw : wordSize (2 * c') n = 2 * W := by simp only [wordSize, hWdef]; ring
    have hW8 : c' ≤ W := by
      rw [hWdef]
      calc c' = c' * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hWb : W ≥ b * (Nat.log2 n + 1) := by
      rw [log2_eq, hWdef]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨v, m', hex, hv, -⟩ := hsol n x hin W hWb
    have hM : sh.M n = 0 := by unfold Shape.M; rw [hout]; simp
    have hsz : 2 ^ sh.j * (n * n) + 16 + sh.L n + sh.M n < 2 ^ (W - 1) := by
      have := size_all sh.j sh.α hj.2 c' (by omega) n hn
      have := hL n
      rw [hM, hWdef]
      omega
    obtain ⟨t', ht', hstep, hfin⟩ := solve sh c' P W n (by omega) hWdef (by omega) (hc0 c' (by omega) n) hn he
      hj (by simp [hout]) (by simp [hfix]) hsz (Q.input x) hlen (by simp [hfix]) (Q.input x)
      ⟨hlen, by intro i _; simp [fixList, hfix]⟩ (T n) v m' hex
    unfold OutOK at hfin
    rw [hout] at hfin
    simp only at hfin
    refine ⟨t', ?_, ?_, ?_⟩
    · rw [hw, hinit]; exact hstep
    · rw [hw, hinit]
      apply hok
      · intro hy
        rw [hfin, if_pos (hv.mpr hy)]
      · intro hy
        have : v = false := by
          cases v
          · rfl
          · exact absurd (hv.mp rfl) hy
        rw [hfin, this]
        rfl
    · intro hn2
      have h1 : (t' : ℝ) ≤ 17 * (T n : ℝ) + (overhead sh n : ℝ) := by exact_mod_cast ht'
      have h2 := hK n hn2
      have h3 := hA n (by omega)
      calc (t' : ℝ) ≤ 17 * (K * (n : ℝ) ^ (r : ℝ)) + A * (n : ℝ) ^ (r : ℝ) := by linarith
        _ = (17 * K + A) * (n : ℝ) ^ (r : ℝ) := by ring

/-! ## 3SUM (Theorem 22) -/

/-- Three distinct positions summing to 0 give three increasing ones. -/
theorem sort3 {n : ℕ} (a : Fin n → ℤ) (i j k : Fin n) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k)
    (h : a i + a j + a k = 0) : ∃ i j k : Fin n, i < j ∧ j < k ∧ a i + a j + a k = 0 := by
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3
  all_goals first
    | exact ⟨i, j, k, by assumption, by assumption, by linarith⟩
    | exact ⟨i, k, j, by assumption, by assumption, by linarith⟩
    | exact ⟨j, i, k, by assumption, by assumption, by linarith⟩
    | exact ⟨j, k, i, by assumption, by assumption, by linarith⟩
    | exact ⟨k, i, j, by assumption, by assumption, by linarith⟩
    | exact ⟨k, j, i, by assumption, by assumption, by linarith⟩

theorem B_thm22_3sum_of (h : EndStatement.Theorem_22_3SUM) : type_of% @ReaderB3S.reading_thm22_3sum := by
  intro ν
  have hr : ((1.9992 : ℚ) : ℝ) = (19992 : ℝ) / 10000 := by norm_num
  rw [← hr]
  refine generic (Q := EndStatement.ThreeSum) (r := 1.9992) (by norm_num) h ⟨1, 1, none, false, 4⟩ rfl rfl
    (by norm_num) (by norm_num) ?_ ?_ ν ?_ ?_
  · intro n
    simp only [Shape.L, pow_one, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.le_mul_of_pos_left n hn
  · refine ⟨290, fun n hn => ?_⟩
    have hA : overhead ⟨1, 1, none, false, 4⟩ n ≤ 290 * n := by
      have := Nat.log_le_self 2 n
      simp [overhead, Shape.L, Shape.M]
      omega
    calc (overhead _ n : ℝ) ≤ (290 : ℝ) * (n : ℝ) ^ (1 : ℕ) := by rw [pow_one]; exact_mod_cast hA
      _ ≤ _ := by
        gcongr
        exact A4C.pow_le_rpow 1 _ (by rw [hr]; norm_num) n hn
  · rintro (a : Fin 0 → ℤ) _ w
    refine ⟨by simp [ThreeSumInit], fun m hm => ⟨fun ⟨i, _⟩ => i.elim0, fun _ => hm⟩⟩
  · rintro n _ (a : Fin n → ℤ) ha
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro z hz
      change z ∈ List.ofFn a at hz
      rw [List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact natAbs_le_of_abs (ha i)
    · change (List.ofFn a).length = _
      simp [Shape.L]
    · intro w
      change memOfList ([0, n] ++ List.ofFn fun i => enc w (a i)) = memOfList ([0, n] ++ (List.ofFn a).map (enc w))
      rw [List.map_ofFn]
      rfl
    · intro w m hy hn'
      have hiff : EndStatement.ThreeSum.yes (a : Fin n → ℤ) ↔ ThreeSumYes a := by
        change (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ a i + a j + a k = 0) ↔ _
        constructor
        · rintro ⟨i, j, k, h1, h2, h3, h4⟩
          exact sort3 a i j k h1 h2 h3 h4
        · rintro ⟨i, j, k, h1, h2, h4⟩
          exact ⟨i, j, k, ne_of_lt h1, ne_of_lt h2, ne_of_lt (h1.trans h2), h4⟩
      exact ⟨fun hy' => hy (hiff.mpr hy'), fun hy' => hn' (fun h' => hy' (hiff.mp h'))⟩

/-! ## Exact Triangle (Theorem 19) -/

theorem B_thm19_of (h : EndStatement.Theorem_19) : type_of% @ReaderB3S.reading_thm19 := by
  intro ν _
  have hr : (((3 - EndStatement.ε_T : ℚ)) : ℝ) = 3 - epsT := by
    norm_num [EndStatement.ε_T, epsT]
  rw [← hr]
  refine generic (Q := EndStatement.ExactTriangle) (r := 3 - EndStatement.ε_T)
    (by norm_num [EndStatement.ε_T]) h ⟨3, 2, none, false, 4⟩ rfl rfl (by norm_num) (by norm_num) ?_ ?_ ν ?_ ?_
  · intro n
    simp [Shape.L, pow_two]
  · refine ⟨340, fun n hn => ?_⟩
    have hA : overhead ⟨3, 2, none, false, 4⟩ n ≤ 340 * n ^ 2 := by
      have := Nat.log_le_self 2 n
      have h1 : n ≤ n ^ 2 := by nlinarith
      have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      simp [overhead, Shape.L, Shape.M]
      omega
    calc (overhead _ n : ℝ) ≤ (340 : ℝ) * (n : ℝ) ^ (2 : ℕ) := by exact_mod_cast hA
      _ ≤ _ := by
        gcongr
        exact A4C.pow_le_rpow 2 _ (by rw [hr]; norm_num [epsT]) n hn
  · intro I _ w
    refine ⟨by simp [ETInit, flat], fun m hm => ⟨fun ⟨a, _⟩ => a.elim0, fun _ => hm⟩⟩
  · intro n _ I hI
    obtain ⟨A, B, C⟩ := I
    obtain ⟨hA, hB, hC⟩ := hI
    refine ⟨((A, B, C) : (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)), ?_, ?_, ?_, ?_⟩
    · intro z hz
      change z ∈ EndStatement.rowByRow A ++ EndStatement.rowByRow B ++ EndStatement.rowByRow C at hz
      simp only [List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · obtain ⟨i, j, rfl⟩ := mem_rowByRow A z hz
        exact natAbs_le_of_abs (hA i j)
      · obtain ⟨i, j, rfl⟩ := mem_rowByRow B z hz
        exact natAbs_le_of_abs (hB i j)
      · obtain ⟨i, j, rfl⟩ := mem_rowByRow C z hz
        exact natAbs_le_of_abs (hC i j)
    · change (EndStatement.rowByRow A ++ EndStatement.rowByRow B ++ EndStatement.rowByRow C).length = _
      simp only [List.length_append, length_rowByRow, Shape.L]
      ring
    · intro w
      change memOfList ([0, n] ++ flat w n A ++ flat w n B ++ flat w n C) =
        memOfList ([0, n] ++ (EndStatement.rowByRow A ++ EndStatement.rowByRow B ++
          EndStatement.rowByRow C).map (enc w))
      simp only [flat_eq, List.map_append, List.append_assoc]
    · intro w m hy hn'
      exact ⟨fun hy' => hy hy', fun hy' => hn' hy'⟩

end A4B

#print axioms A4B.B_thm22_3sum_of
#print axioms A4B.B_thm19_of
