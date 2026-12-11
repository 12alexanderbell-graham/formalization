import Closure.A4AFrame
import Closure.A4ATime

/-!
# A4, reader A: the decision claims (run 2026-12-10T2228Z)

Reader A's statements of Theorem 22 (3SUM), Theorem 19 (Exact Triangle) and Corollary 39 (zero-weight k-clique),
derived from Anthropic's frozen statements through the compiler `prog` of `A4AProg` and the interface `zero`,
`solve`, `size_all`, `names_all`.

Recipe: for `ν`, Anthropic's claim at `κ = ⌈ν⌉₊` gives `P b T`. Reader A's program is `prog sh c' P` with
`c' = max b c0 + j + 8` (`c0` from `names_all`), reader A's word-size constant `c = 2c'`, threshold `N = 2`.
n = 0: `zero`. n ≥ 1: Anthropic's word `W = c' ⌈log₂ (n+2)⌉`, reader A's word `2W`, and `solve` on reader A's cells
transported along `Q.len n = sh.L n`.
-/

namespace A4A

open Reader3SA

/-! ## Lists and layouts -/

theorem initMem_cast (w n : ℕ) {L L' : ℕ} (hL : L = L') (f : Fin L → ℤ) :
    initMem w n L f = initMem w n L' (fun i => f (Fin.cast hL.symm i)) := by
  subst hL
  rfl

theorem symm_mk {a b : ℕ} (p : Fin a) (q : Fin b) (h : (p : ℕ) * b + q < a * b) :
    finProdFinEquiv.symm (⟨p * b + q, h⟩ : Fin (a * b)) = (p, q) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  ring

/-- Reader A's row-major `flat` is Anthropic's block-by-block `rowByRow`. -/
theorem ofFn_flat {m n : ℕ} (F : Fin m → Fin n → Fin n → ℤ) :
    List.ofFn (flat F) = (List.ofFn fun b => EndStatement.rowByRow (F b)).flatten := by
  have e1 : ∀ (i : Fin (m * n)) (j : Fin n) (h : (i : ℕ) * n + j < m * n * n),
      flat F ⟨i * n + j, h⟩ = F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j := by
    intro i j h
    unfold flat
    rw [symm_mk i j h]
  rw [List.ofFn_mul]
  simp_rw [e1]
  rw [List.ofFn_mul (fun i : Fin (m * n) =>
    List.ofFn fun j => F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 j)]
  simp_rw [symm_mk]
  rw [List.flatten_flatten, List.map_ofFn]
  rfl

theorem decisionOut_of_iff {P Q : Prop} (h : P ↔ Q) {m : ℕ → ℕ} (hd : DecisionOut P m) : DecisionOut Q m :=
  ⟨fun hq => hd.1 (h.mpr hq), fun hq => hd.2 (fun hp => hq (h.mp hp))⟩

/-! ## The generic step -/

theorem overhead_le (sh : Shape) (hout : sh.out = none) (hfix : sh.fix = false) (he1 : 1 ≤ sh.e) (r : ℝ)
    (hr : (sh.e : ℝ) ≤ r) : ∃ A : ℝ, ∀ n ≥ 1, (overhead sh n : ℝ) ≤ A * (n : ℝ) ^ r := by
  refine ⟨((20 * sh.α + 20 * (sh.j + 5) + 20 + (10 * (sh.j + sh.e) + 400) : ℕ) : ℝ), fun n hn => ?_⟩
  have h1 : overhead sh n ≤ (20 * sh.α + 20 * (sh.j + 5) + 20 + (10 * (sh.j + sh.e) + 400)) * n ^ sh.e := by
    have hX1 : 1 ≤ n ^ sh.e := Nat.one_le_pow _ _ hn
    have hnX : n ≤ n ^ sh.e := Nat.le_self_pow (by omega) n
    have hcl : Nat.clog 2 (n + 2) ≤ n + 1 := by
      apply Nat.clog_le_of_le_pow
      have := @Nat.lt_two_pow_self (n + 1)
      omega
    have hM : sh.M n = 0 := by unfold Shape.M; rw [hout]; simp
    have ha : (sh.j + 5) * (n + 1) ≤ (sh.j + 5) * (2 * n ^ sh.e) := Nat.mul_le_mul_left _ (by omega)
    have hb : (10 * (sh.j + sh.e) + 400) * 1 ≤ (10 * (sh.j + sh.e) + 400) * n ^ sh.e :=
      Nat.mul_le_mul_left _ hX1
    unfold overhead
    rw [hM, hfix]
    unfold Shape.L
    simp only [Bool.false_eq_true, if_false, add_zero, mul_zero]
    nlinarith
  calc (overhead sh n : ℝ)
      ≤ ((20 * sh.α + 20 * (sh.j + 5) + 20 + (10 * (sh.j + sh.e) + 400) : ℕ) : ℝ) * (n : ℝ) ^ sh.e := by
        exact_mod_cast h1
    _ ≤ _ := by
        gcongr
        exact A4C.pow_le_rpow _ r hr n hn

/-- A decision problem of shape `sh` (no output, no fix) whose reader-A cells are, in order, Anthropic's input. -/
theorem generic {Q : EndStatement.Problem} {r : ℚ} (hr0 : 0 ≤ r) (h : Q.SolvedInTime r)
    (sh : Shape) (hout : sh.out = none) (hfix : sh.fix = false) (he1 : 1 ≤ sh.e) (he : sh.e ≤ 2)
    (hj : 32 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j) (hre : (sh.e : ℝ) ≤ (r : ℝ))
    (Pb : Problem) (hLen : ∀ n, Pb.len n = sh.L n) (κ : ℕ)
    (hbd : ∀ n ≥ 1, ∀ x, Pb.valid n x → ∀ i, (Pb.cells n x i).natAbs ≤ n ^ κ)
    (h0 : ∀ x : Pb.Inst 0, Pb.valid 0 x → ∀ w (m : ℕ → ℕ), m 0 = 0 → Pb.correct w 0 x m)
    (henc : ∀ n ≥ 1, ∀ x : Pb.Inst n, Pb.valid n x → ∃ y : Q.Instance n,
      Q.input y = List.ofFn (Pb.cells n x) ∧
        ∀ w (m : ℕ → ℕ), DecisionOut (Q.yes y) m → Pb.correct w n x m) :
    SolvesInTime Pb (r : ℝ) := by
  obtain ⟨P, b, T, hT, hsol⟩ := h κ
  obtain ⟨K, -, hK⟩ := A4C.bigO_real T r hr0 hT
  obtain ⟨A, hA⟩ := overhead_le sh hout hfix he1 _ hre
  obtain ⟨c0, hc0⟩ := names_all P
  refine ⟨2 * (max b c0 + sh.j + 8), prog sh (max b c0 + sh.j + 8) P, 17 * K + A, 2, ?_⟩
  intro n x hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨t, hs, hm⟩ := zero sh (max b c0 + sh.j + 8) P (wordSize (2 * (max b c0 + sh.j + 8)) 0) he1
      (fun i => Pb.cells 0 x (Fin.cast (hLen 0).symm i))
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [initMem_cast _ _ (hLen 0)]; exact hs
    · rw [initMem_cast _ _ (hLen 0)]; exact h0 x hx _ _ hm
    · intro h2; omega
  · obtain ⟨y, hy, hcor⟩ := henc n hn x hx
    set c' := max b c0 + sh.j + 8 with hc'
    set W := c' * Nat.clog 2 (n + 2) with hWdef
    have hw : wordSize (2 * c') n = 2 * W := by simp only [wordSize, hWdef]; ring
    have hcl := A4C.log2_le_clog n
    have hW8 : c' ≤ W := by
      rw [hWdef]
      calc c' = c' * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hWb : W ≥ b * (Nat.log2 n + 1) := by
      rw [hWdef]
      exact Nat.mul_le_mul (by omega) hcl
    have hin : ∀ a ∈ Q.input y, a.natAbs ≤ n ^ κ := by
      intro a ha
      rw [hy, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hbd n hn x hx i
    obtain ⟨v, m', hex, hv, -⟩ := hsol n y hin W hWb
    have hM : sh.M n = 0 := by unfold Shape.M; rw [hout]; simp
    have hLe : sh.L n ≤ sh.α * (n * n) := by
      unfold Shape.L
      apply Nat.mul_le_mul_left
      calc n ^ sh.e ≤ n ^ 2 := Nat.pow_le_pow_right hn he
        _ = n * n := by ring
    have hsz : 2 ^ sh.j * (n * n) + 32 + sh.L n + sh.M n < 2 ^ (W - 1) := by
      have := size_all sh.j sh.α hj.2 c' (by omega) n
      rw [hM, hWdef]
      omega
    have hlen : (Q.input y).length = sh.L n := by rw [hy, List.length_ofFn, hLen]
    have hget : ∀ i < sh.L n, (Q.input y).getD i 0 =
        fixF sh n (fun i => Pb.cells n x (Fin.cast (hLen n).symm i)) i := by
      intro i hi
      have hi' : i < Pb.len n := by rw [hLen]; exact hi
      rw [hy]
      simp [fixF, hfix, hi, hi', List.getD_eq_getElem?_getD]
    obtain ⟨t', ht', hstep, hfin⟩ := solve sh c' P W n (by omega) hWdef (by omega) (hc0 c' (by omega) n) hn
      ⟨he1, he⟩ hj (by simp [hout]) (by simp [hfix]) hsz
      (fun i => Pb.cells n x (Fin.cast (hLen n).symm i)) (by simp [hfix]) (Q.input y)
      ⟨hlen, hget⟩ (T n) v m' hex
    unfold OutOK at hfin
    rw [hout] at hfin
    simp only at hfin
    refine ⟨t', ?_, ?_, ?_⟩
    · rw [hw, initMem_cast _ _ (hLen n)]; exact hstep
    · rw [hw, initMem_cast _ _ (hLen n)]
      apply hcor
      constructor
      · intro hyes
        rw [hfin, if_pos (hv.mpr hyes)]
      · intro hno
        have : v = false := by
          cases v
          · rfl
          · exact absurd (hv.mp rfl) hno
        rw [hfin, this]
        rfl
    · intro hn2
      have h1 : (t' : ℝ) ≤ 17 * (T n : ℝ) + (overhead sh n : ℝ) := by exact_mod_cast ht'
      have h2 := hK n hn2
      have h3 := hA n (by omega)
      calc (t' : ℝ) ≤ 17 * (K * (n : ℝ) ^ (r : ℝ)) + A * (n : ℝ) ^ (r : ℝ) := by linarith
        _ = (17 * K + A) * (n : ℝ) ^ (r : ℝ) := by ring

/-! ## 3SUM (Theorem 22) -/

theorem A_thm22_3sum_of (h : EndStatement.Theorem_22_3SUM) : type_of% @Reader3SA.reading_thm22_3sum := by
  intro ν
  have hr : ((1.9992 : ℚ) : ℝ) = (19992 : ℝ) / 10000 := by norm_num
  rw [← hr]
  refine generic (Q := EndStatement.ThreeSum) (r := 1.9992) (by norm_num) h ⟨1, 1, none, false, 5⟩ rfl rfl
    le_rfl (by norm_num) (by norm_num) (by rw [hr]; norm_num) (threeSum ν)
    (fun n => by show n = 1 * n ^ 1; ring) ⌈ν⌉₊ ?_ ?_ ?_
  · intro n hn a ha i
    exact A4C.natAbs_le_ceil ν n hn _ (ha i)
  · intro a _ w m hm
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun _ => hm⟩
  · intro n _ a _
    exact ⟨a, rfl, fun w m hd => hd⟩

/-! ## Exact Triangle (Theorem 19) -/

theorem A_thm19_of (h : EndStatement.Theorem_19) : type_of% @Reader3SA.reading_thm19 := by
  intro ν _
  have hr : (((3 - EndStatement.ε_T : ℚ)) : ℝ) = 3 - epsT := by
    norm_num [EndStatement.ε_T, epsT]
  rw [← hr]
  refine generic (Q := EndStatement.ExactTriangle) (r := 3 - EndStatement.ε_T)
    (by norm_num [EndStatement.ε_T]) h ⟨3, 2, none, false, 5⟩ rfl rfl (by norm_num) le_rfl (by norm_num)
    (by rw [hr]; norm_num [epsT]) (exactTriangle ν) (fun n => by show 3 * n * n = 3 * n ^ 2; ring) ⌈ν⌉₊
    ?_ ?_ ?_
  · intro n hn W hW i
    unfold exactTriangle flat
    exact A4C.natAbs_le_ceil ν n hn _ (hW _ _ _)
  · intro W _ w m hm
    exact ⟨fun ⟨a, _⟩ => a.elim0, fun _ => hm⟩
  · intro n _ (W : Fin 3 → Fin n → Fin n → ℤ) _
    refine ⟨((W 0, W 1, W 2) : (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)), ?_,
      fun w m hd => hd⟩
    change EndStatement.rowByRow (W 0) ++ EndStatement.rowByRow (W 1) ++ EndStatement.rowByRow (W 2) =
      List.ofFn (flat W)
    rw [ofFn_flat]
    simp [List.ofFn_succ, List.append_assoc]

/-! ## Zero-weight k-clique (Corollary 39) -/

theorem clique_sum {k n : ℕ} (W : Fin k → Fin k → Fin n → Fin n → ℤ) (v : Fin k → Fin n) :
    (List.ofFn fun j : Fin k => (List.ofFn fun i : Fin k =>
      if i < j then (if i < j then W i j (v i) (v j) else 0) else 0).sum).sum = cliqueWeight W v := by
  unfold cliqueWeight
  simp only [List.sum_ofFn]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hpq : p < q <;> simp [hpq]

theorem A_cor39_zero_of (h : EndStatement.Corollary_39_ZeroWeight) :
    type_of% @Reader3SA.reading_cor39_zero := by
  intro k hk ν _
  have hr : (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ) = (k : ℝ) - epsT * ((k / 3 : ℕ) : ℝ) := by
    unfold epsT
    push_cast
    norm_num [EndStatement.ε_T]
  have hk3 : ((k / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hj : 32 ≤ 2 ^ (k * k + 5) ∧ k * k + 2 ≤ 2 ^ (k * k + 5) := by
    have := @Nat.lt_two_pow_self (k * k)
    rw [pow_add]
    norm_num
    constructor <;> omega
  rw [← hr]
  refine generic (Q := EndStatement.ZeroWeightKClique k) (r := (k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ))
    ?_ (h k hk) ⟨k * k, 2, none, false, k * k + 5⟩ rfl rfl (by norm_num) le_rfl hj ?_ (zeroClique k ν)
    (fun n => by show k * k * n * n = k * k * n ^ 2; ring) ⌈ν⌉₊ ?_ ?_ ?_
  · have hq : ((k / 3 : ℕ) : ℚ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
    have hq0 : (0 : ℚ) ≤ ((k / 3 : ℕ) : ℚ) := by positivity
    norm_num [EndStatement.ε_T]
    linarith
  · rw [hr]
    unfold epsT
    push_cast
    linarith
  · intro n hn W hW i
    unfold zeroClique flat
    dsimp only
    split_ifs with hpq
    · exact A4C.natAbs_le_ceil ν n hn _ (hW _ _ hpq _ _)
    · simp
  · intro W _ w m hm
    exact ⟨fun ⟨v, _⟩ => (v ⟨0, by omega⟩).elim0, fun _ => hm⟩
  · intro n _ W _
    refine ⟨fun p q x z => if p < q then W p q x z else 0, ?_, ?_⟩
    · change (List.ofFn fun p => (List.ofFn fun q =>
          EndStatement.rowByRow (fun x z => if p < q then W p q x z else 0)).flatten).flatten =
        List.ofFn (flat fun b x y =>
          if (finProdFinEquiv.symm b).1 < (finProdFinEquiv.symm b).2 then
            W (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 x y else 0)
      rw [ofFn_flat, List.ofFn_mul]
      simp_rw [symm_mk]
      rw [List.flatten_flatten, List.map_ofFn]
      rfl
    · intro w m hd
      refine decisionOut_of_iff ?_ hd
      exact exists_congr fun v => by rw [clique_sum W v]

end A4A

#print axioms A4A.A_thm22_3sum_of
#print axioms A4A.A_thm19_of
#print axioms A4A.A_cor39_zero_of
