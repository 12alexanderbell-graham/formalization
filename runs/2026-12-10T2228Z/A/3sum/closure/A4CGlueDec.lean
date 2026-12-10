import Closure.A4CFrame
import Closure.A4CTime

/-!
# A4, reader C: the decision claims (run 2026-12-10T2228Z)

Reader C's statements of Theorem 19 (Exact Triangle) and Corollary 39 (zero-weight k-clique), derived from
Anthropic's frozen statements through the compiler `prog` of `A4CProg` and the interface `solve`.

And reader C's statement of Theorem 22 for 3SUM: for the 3SUM shape (no fix) the overhead of `solve` is `O(n)`.
-/

namespace A4C

open Reader3SC Filter

/-! ## Lists -/

theorem ofFn_eq_range_map {α : Type*} {n : ℕ} (h : Fin n → α) (g : ℕ → α) (hh : ∀ v : Fin n, h v = g v) :
    List.ofFn h = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [hh]

theorem flatten_blocks {α : Type*} (B : ℕ) (g : ℕ → α) :
    ∀ (m : ℕ) (rows : Fin m → List α), (∀ u : Fin m, rows u = (List.range B).map (fun t => g (u * B + t))) →
      (List.ofFn rows).flatten = (List.range (m * B)).map g := by
  intro m
  induction m with
  | zero => intro rows _; simp
  | succ m ih =>
    intro rows hrows
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_concat,
      ih (fun i => rows i.castSucc) (fun u => by rw [hrows]; simp), hrows, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map]
    simp [Function.comp_def]

theorem rowByRow_eq {n : ℕ} (w : Fin n → Fin n → ℤ) (f : ℕ → ℤ) (hw : ∀ a b : Fin n, w a b = f (a * n + b)) :
    EndStatement.rowByRow w = (List.range (n * n)).map f := by
  unfold EndStatement.rowByRow
  exact flatten_blocks n f n _ (fun u => ofFn_eq_range_map _ _ (fun v => hw u v))

theorem map_range_add {α : Type*} (f : ℕ → α) (a b : ℕ) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-! ## The generic step -/

theorem decisionOut_of_iff {P Q : Prop} (h : P ↔ Q) {out : List ℕ} (hd : decisionOut P out) :
    decisionOut Q out := by
  cases propext h
  exact hd

theorem overhead_le (sh : Shape) (hout : sh.out = none) (hfix : sh.fix = false) (he : sh.e ≤ 2) (r : ℝ)
    (hr : 2 ≤ r) :
    ∃ A : ℝ, ∀ n ≥ 1, (overhead sh n : ℝ) ≤ A * (n : ℝ) ^ r := by
  refine ⟨((20 * sh.α + 20 + 40 * sh.e + 100 : ℕ) : ℝ), fun n hn => ?_⟩
  have h1 : overhead sh n ≤ (20 * sh.α + 20 + 40 * sh.e + 100) * n ^ 2 := by
    have hM : sh.M n = 0 := by unfold Shape.M; rw [hout]
    have hL : sh.L n ≤ sh.α * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn he)
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    have he2 : sh.e * 1 ≤ sh.e * n ^ 2 := Nat.mul_le_mul_left _ hn2
    unfold overhead
    rw [hM, hout]
    simp only [Option.map_none, Option.getD_none, add_zero, hfix, Bool.false_eq_true, if_false]
    nlinarith
  calc (overhead sh n : ℝ) ≤ ((20 * sh.α + 20 + 40 * sh.e + 100 : ℕ) : ℝ) * (n : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast h1
    _ ≤ _ := by
        gcongr
        exact pow_le_rpow 2 r (by exact_mod_cast hr) n hn

/-- A decision problem of shape `sh` (input of length `L n` read cell by cell, no output, no fix). -/
theorem generic {Q : EndStatement.Problem} {r : ℚ} (hr0 : 0 ≤ r) (h : Q.SolvedInTime r)
    (sh : Shape) (hout : sh.out = none) (hfix : sh.fix = false) (he : sh.e ≤ 2)
    (hov : ∃ A : ℝ, ∀ n ≥ 1, (overhead sh n : ℝ) ≤ A * (n : ℝ) ^ (r : ℝ))
    (Pb : Reader3SC.Problem) (ν : ℝ)
    (henc : ∀ n ≥ 1, ∀ cells : ℕ → ℤ, Pb.valid ν n cells →
      (∀ m < sh.L n, |((cells m : ℤ) : ℝ)| ≤ (n : ℝ) ^ ν) ∧
      ∃ x : Q.Instance n, Q.input x = (List.range (sh.L n)).map cells ∧
        ∀ W out, decisionOut (Q.yes x) out → Pb.Correct W n cells out) :
    ∃ (c R' : ℕ) (P : List (Instr R')), 1 ≤ c ∧ SolvesInTime Pb ν c P (r : ℝ) := by
  obtain ⟨P, b, T, hT, hsol⟩ := h ⌈ν⌉₊
  obtain ⟨K, -, hK⟩ := bigO_real T r hr0 hT
  obtain ⟨A, hA⟩ := hov
  refine ⟨b + 3, R, prog sh P, by omega, ?_⟩
  unfold SolvesInTime
  refine ⟨10 * K + A, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_size (b + 3) (by omega) (sh.α + 1),
    namesOK_eventually P (b + 3) (by omega)] with n hn2 hsz hN
  intro cells hval
  obtain ⟨hbd, x, hx, hcor⟩ := henc n (by omega) cells hval
  have hclog := log2_le_clog n
  have hW2 : 2 ≤ wordSize (b + 3) n := by
    unfold wordSize
    calc 2 = 2 * 1 := by norm_num
      _ ≤ (b + 3) * Nat.clog 2 (n + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hWb : wordSize (b + 3) n ≥ b * (Nat.log2 n + 1) := by
    unfold wordSize
    exact Nat.mul_le_mul (by omega) hclog
  have hin : ∀ a ∈ Q.input x, a.natAbs ≤ n ^ ⌈ν⌉₊ := by
    intro a ha
    rw [hx, List.mem_map] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    exact natAbs_le_ceil ν n (by omega) _ (hbd m (List.mem_range.mp hm))
  obtain ⟨v, mem, hex, hv, -⟩ := hsol n x hin _ hWb
  have hM : sh.M n = 0 := by unfold Shape.M; rw [hout]
  have hLe : sh.L n ≤ sh.α * (n + 1) ^ 2 := by
    unfold Shape.L
    apply Nat.mul_le_mul_left
    calc n ^ sh.e ≤ (n + 1) ^ sh.e := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have hsz' : n + 2 + sh.L n + sh.M n + n * n < 2 ^ (wordSize (b + 3) n - 1) := by
    unfold wordSize
    rw [hM]
    calc n + 2 + sh.L n + 0 + n * n ≤ (sh.α + 1) * (n + 1) ^ 2 + (sh.α + 1) := by nlinarith
      _ < _ := hsz
  obtain ⟨t', ht', d, hrun, hd⟩ := solve sh P (wordSize (b + 3) n) n hW2 hN (by simp [hfix]) hsz' cells
    (by simp [hfix]) (Q.input x) (by rw [hx]; simp)
    (by intro i hi; rw [hx]; simp [fixCells, hfix, hi, List.getD_eq_getElem?_getD]) (T n) v mem hex
  refine ⟨t', ?_, d, hrun, hcor _ _ ?_⟩
  · have h1 : (t' : ℝ) ≤ 10 * (T n : ℝ) + (overhead sh n : ℝ) := by exact_mod_cast ht'
    have h2 := hK n hn2
    have h3 := hA n (by omega)
    calc (t' : ℝ) ≤ 10 * (K * (n : ℝ) ^ (r : ℝ)) + A * (n : ℝ) ^ (r : ℝ) := by linarith
      _ = (10 * K + A) * (n : ℝ) ^ (r : ℝ) := by ring
  · rw [hd]
    simp only [expectedOut, hout]
    unfold decisionOut
    constructor
    · intro hy
      simp [hv.mpr hy]
    · intro hy
      have : v = false := by
        cases v
        · rfl
        · exact absurd (hv.mp rfl) hy
      simp [this]

/-! ## Exact Triangle (Theorem 19) -/

theorem C_thm19_of (h : EndStatement.Theorem_19) : type_of% @Reader3SC.reading_thm19 := by
  intro ν hν
  have hr : (((3 - EndStatement.ε_T : ℚ)) : ℝ) = (3 : ℝ) - (17 : ℝ) / 10000 := by
    norm_num [EndStatement.ε_T]
  rw [← hr]
  refine generic (Q := EndStatement.ExactTriangle) (r := 3 - EndStatement.ε_T)
    (by norm_num [EndStatement.ε_T]) h ⟨3, 2, none, false⟩ rfl rfl (by norm_num)
    (overhead_le _ rfl rfl (by norm_num) _ (by rw [hr]; norm_num)) exactTriangleProblem ν ?_
  intro n hn cells hval
  have hL : Shape.L ⟨3, 2, none, false⟩ n = n * n + n * n + n * n := by simp [Shape.L]; ring
  refine ⟨fun m hm => hval.1 m (lt_of_lt_of_eq (hL ▸ hm) (by ring)),
    ((fun a b : Fin n => cells (a * n + b), fun b c : Fin n => cells (n * n + b * n + c),
      fun a c : Fin n => cells (2 * n * n + a * n + c)) :
      (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)), ?_, ?_⟩
  · have e1 := rowByRow_eq (fun a b : Fin n => cells (a * n + b)) cells (fun _ _ => rfl)
    have e2 := rowByRow_eq (fun b c : Fin n => cells (n * n + b * n + c)) (fun m => cells (n * n + m))
      (fun _ _ => congrArg cells (by ring))
    have e3 := rowByRow_eq (fun a c : Fin n => cells (2 * n * n + a * n + c))
      (fun m => cells (n * n + n * n + m)) (fun _ _ => congrArg cells (by ring))
    show EndStatement.rowByRow _ ++ EndStatement.rowByRow _ ++ EndStatement.rowByRow _ = _
    rw [e1, e2, e3, hL, map_range_add, map_range_add]
  · intro W out hd
    refine decisionOut_of_iff ?_ hd
    constructor
    · rintro ⟨a, b, c, habc⟩
      exact ⟨a, b, c, a.isLt, b.isLt, c.isLt, habc⟩
    · rintro ⟨a, b, c, ha, hb, hc, habc⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, habc⟩

/-! ## Zero-weight k-clique (Corollary 39) -/

theorem clique_sum_eq (k n : ℕ) (cells : ℕ → ℤ) (v : Fin k → Fin n) (V : ℕ → ℕ)
    (hV : ∀ p (hp : p < k), V p = v ⟨p, hp⟩) :
    (List.ofFn fun j : Fin k => (List.ofFn fun i : Fin k =>
      if i < j then cells (kIdx k n i j (v i) (v j)) else 0).sum).sum = cliqueWeight k n cells V := by
  unfold cliqueWeight
  rw [Finset.sum_comm]
  simp only [List.sum_ofFn, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hV i i.isLt, hV j j.isLt]
  simp

theorem C_cor39_zero_of (h : EndStatement.Corollary_39_ZeroWeight) :
    type_of% @Reader3SC.reading_cor39_zero := by
  intro k hk ν hν
  have hr : (((k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ)) : ℝ) =
      (k : ℝ) - (17 : ℝ) / 10000 * ((k / 3 : ℕ) : ℝ) := by
    push_cast
    norm_num [EndStatement.ε_T]
  have hk3 : ((k / 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← hr]
  refine generic (Q := EndStatement.ZeroWeightKClique k) (r := (k - EndStatement.ε_T * (k / 3 : ℕ) : ℚ))
    ?_ (h k hk) ⟨k * k, 2, none, false⟩ rfl rfl (by norm_num)
    (overhead_le _ rfl rfl (by norm_num) _ ?_) (kCliqueZeroProblem k) ν ?_
  · have hq : ((k / 3 : ℕ) : ℚ) ≤ k := by exact_mod_cast Nat.div_le_self k 3
    have hq0 : (0 : ℚ) ≤ ((k / 3 : ℕ) : ℚ) := by positivity
    norm_num [EndStatement.ε_T]
    linarith
  · rw [hr]
    linarith
  intro n hn cells hval
  have hL : Shape.L ⟨k * k, 2, none, false⟩ n = k * (k * (n * n)) := by simp [Shape.L]; ring
  refine ⟨fun m hm => hval.1 m (lt_of_lt_of_eq (hL ▸ hm) (by ring)),
    (fun p q i j => cells (kIdx k n p q i j) : Fin k → Fin k → Fin n → Fin n → ℤ), ?_, ?_⟩
  · show (List.ofFn fun p => (List.ofFn fun q => EndStatement.rowByRow _).flatten).flatten = _
    rw [hL]
    apply flatten_blocks (k * (n * n)) cells k
    intro p
    apply flatten_blocks (n * n) (fun s => cells (p * (k * (n * n)) + s)) k
    intro q
    apply rowByRow_eq
    intro i j
    congr 1
    unfold kIdx
    ring
  · intro W out hd
    refine decisionOut_of_iff ?_ hd
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun p => if hp : p < k then (v ⟨p, hp⟩ : ℕ) else 0, fun p hp => by simp [hp], ?_⟩
      exact (clique_sum_eq k n cells v _ (fun p hp => by simp [hp])).symm.trans hv
    · rintro ⟨V, hb, hV⟩
      exact ⟨fun p => ⟨V p, hb p p.isLt⟩, (clique_sum_eq k n cells _ V (fun p hp => rfl)).trans hV⟩

/-! ## 3SUM (Theorem 22) -/

theorem C_thm22_3sum_of (h : EndStatement.Theorem_22_3SUM) : type_of% @Reader3SC.reading_thm22_3sum := by
  intro ν hν
  have hr : ((1.9992 : ℚ) : ℝ) = (19992 : ℝ) / 10000 := by norm_num
  rw [← hr]
  refine generic (Q := EndStatement.ThreeSum) (r := 1.9992) (by norm_num) h ⟨1, 1, none, false⟩ rfl rfl
    (by norm_num) ?_ threeSumProblem ν ?_
  · refine ⟨160, fun n hn => ?_⟩
    have hA : overhead ⟨1, 1, none, false⟩ n ≤ 160 * n := by
      simp [overhead, Shape.L, Shape.M]
      omega
    calc (overhead _ n : ℝ) ≤ (160 : ℝ) * (n : ℝ) ^ (1 : ℕ) := by rw [pow_one]; exact_mod_cast hA
      _ ≤ _ := by
        gcongr
        exact pow_le_rpow 1 _ (by rw [hr]; norm_num) n hn
  intro n hn cells hval
  have hL : Shape.L ⟨1, 1, none, false⟩ n = n := by simp [Shape.L]
  refine ⟨fun m hm => hval.1 m (hL ▸ hm), fun i : Fin n => cells i, ?_, ?_⟩
  · show List.ofFn _ = _
    rw [hL]
    exact ofFn_eq_range_map _ _ (fun _ => rfl)
  · intro W out hd
    refine decisionOut_of_iff ?_ hd
    constructor
    · rintro ⟨i, j, k, h1, h2, h3, h4⟩
      exact ⟨i, j, k, i.isLt, j.isLt, k.isLt, fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e),
        fun e => h3 (Fin.ext e), h4⟩
    · rintro ⟨i, j, k, hi, hj, hk, h1, h2, h3, h4⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, fun e => h1 (congrArg Fin.val e),
        fun e => h2 (congrArg Fin.val e), fun e => h3 (congrArg Fin.val e), h4⟩

end A4C

#print axioms A4C.C_thm19_of
#print axioms A4C.C_cor39_zero_of
#print axioms A4C.C_thm22_3sum_of
