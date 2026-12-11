import Closure.A4AFrame
import Closure.A4ATime

/-!
# A4, reader A: Anthropic's frozen Theorem 22 ((min,+) and APSP) gives reader A's readings (run 2026-12-10T2228Z)

Given `ν`, Anthropic's claim at `κ = ⌈ν⌉₊` gives `P b T`; reader A's program is `prog sh c' P` with
`c' = max b c0 + 13` (`c0` from `names_all`), reader word constant `c = 2 c'`, threshold `N = 2`.
`n = 0`: `zero` (the output conditions quantify over `Fin 0`). `n ≥ 1`: Anthropic's word size is
`W = c' ⌈log₂ (n+2)⌉ ≥ b (⌊log₂ n⌋ + 1)`, reader A's is `2W`; reader A's input cells (`flat` of two blocks) are
Anthropic's input list (APSP: flags, then weights with 0 for an absent edge, in both), `solve` turns Anthropic's run
into a halting run of `prog sh c' P`, the output words `enc (2W)` of Anthropic's `toInt` decode back (`dec_enc`),
and Anthropic's output condition becomes the reader's (`Path` ↔ `Walk`).
Uses from the interface only `zero`, `solve`, `size_all`, `names_all`.
-/

namespace A4A

open Reader3SA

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

/-- Reader A's cell `k` of two blocks is entry `k` of Anthropic's two row-by-row listings. -/
theorem flat_idx {n : ℕ} (F : Fin 2 → Fin n → Fin n → ℤ) (k : ℕ) (hk : k < 2 * n * n) :
    flat F ⟨k, hk⟩ = (EndStatement.rowByRow (F 0) ++ EndStatement.rowByRow (F 1)).getD k 0 := by
  set q : Fin (2 * n * n) := ⟨k, hk⟩ with hq
  have e1 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have e2 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm q).1)
  rw [finProdFinEquiv_apply_val] at e1 e2
  have hflat : flat F q = F (finProdFinEquiv.symm (finProdFinEquiv.symm q).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm q).1).2 (finProdFinEquiv.symm q).2 := rfl
  rw [hflat]
  rw [← e2] at e1
  generalize (finProdFinEquiv.symm (finProdFinEquiv.symm q).1).1 = b at e1 ⊢
  generalize (finProdFinEquiv.symm (finProdFinEquiv.symm q).1).2 = u at e1 ⊢
  generalize (finProdFinEquiv.symm q).2 = v at e1 ⊢
  have hkq : q.val = k := rfl
  rw [hkq] at e1
  rw [rowByRow_ent, rowByRow_ent, getD_two _ _ k (by rw [← Nat.mul_assoc]; exact hk)]
  have hu := u.isLt
  have hv := v.isLt
  fin_cases b
  · simp only [mul_zero, add_zero] at e1
    have hlt : k < n * n := by rw [← e1]; nlinarith
    show F 0 u v = _
    rw [if_pos hlt, ent_eq (F 0) u v]
    congr 1; rw [← e1]; ring
  · simp only [mul_one] at e1
    have hlt : ¬ k < n * n := by rw [← e1]; nlinarith
    show F 1 u v = _
    rw [if_neg hlt, ent_eq (F 1) u v]
    congr 1
    have : k = n * n + (u.val * n + v.val) := by rw [← e1]; ring
    omega

theorem initMem_cast_o {L₁ L₂ : ℕ} (h : L₁ = L₂) (f : Fin L₂ → ℤ) (w n : ℕ) :
    initMem w n L₁ (fun q => f (Fin.cast h q)) = initMem w n L₂ f := by
  subst h; rfl

/-! ## Words -/

theorem enc_one {w : ℕ} (hw : 1 ≤ w) : enc w 1 = 1 := by
  unfold enc
  have h2 : (2 : ℤ) ≤ 2 ^ w := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  rw [Int.emod_eq_of_lt (by norm_num) (by omega)]; rfl

theorem enc_zero (w : ℕ) : enc w 0 = 0 := by simp [enc]

/-- A `W`-bit signed value survives `enc (2W)` then `dec (2W)`. -/
theorem dec_enc (W : ℕ) (hW : 1 ≤ W) (y : ℤ) (h1 : -2 ^ (W - 1) ≤ y) (h2 : y < 2 ^ (W - 1)) :
    dec (2 * W) (enc (2 * W) y) = y := by
  have hM : (2 : ℤ) ^ (2 * W) = 2 * 2 ^ (2 * W - 1) := by rw [← pow_succ']; congr 1; omega
  have hle : (2 : ℤ) ^ (W - 1) ≤ 2 ^ (2 * W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  unfold dec enc
  by_cases hy : 0 ≤ y
  · have e : y % 2 ^ (2 * W) = y := Int.emod_eq_of_lt hy (by linarith)
    rw [e]
    have hc : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy
    have hlt : y.toNat < 2 ^ (2 * W - 1) := by
      have : ((y.toNat : ℕ) : ℤ) < ((2 ^ (2 * W - 1) : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    rw [if_pos hlt, hc]
  · have e : y % 2 ^ (2 * W) = y + 2 ^ (2 * W) := by
      rw [← Int.add_emod_right y (2 ^ (2 * W))]; exact Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [e]
    have hnn : 0 ≤ y + 2 ^ (2 * W) := by linarith
    have hc : (((y + 2 ^ (2 * W)).toNat : ℕ) : ℤ) = y + 2 ^ (2 * W) := Int.toNat_of_nonneg hnn
    have hlt : ¬ (y + 2 ^ (2 * W)).toNat < 2 ^ (2 * W - 1) := by
      intro h
      have : (((y + 2 ^ (2 * W)).toNat : ℕ) : ℤ) < ((2 ^ (2 * W - 1) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at this
      linarith
    rw [if_neg hlt, hc]; ring

theorem dec_enc_toInt {W : ℕ} (hW : 1 ≤ W) (x : BitVec W) : dec (2 * W) (enc (2 * W) x.toInt) = x.toInt :=
  dec_enc W hW _ (BitVec.le_toInt x) BitVec.toInt_lt

/-! ## Time -/

theorem clog_le (n : ℕ) : Nat.clog 2 (n + 2) ≤ n + 2 :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem time_bound (T : ℕ → ℕ) (hT : EndStatement.BigO T (2.99942 : ℚ)) (sh : Shape)
    (hov : ∀ n, 1 ≤ n → overhead sh n ≤ 1000 * n ^ 2) :
    ∃ C : ℝ, ∀ n ≥ 2, ∀ t' : ℕ, t' ≤ 17 * T n + overhead sh n →
      (t' : ℝ) ≤ C * (n : ℝ) ^ ((299942 : ℝ) / 100000) := by
  obtain ⟨K, _, hK⟩ := A4C.bigO_real T _ (by norm_num) hT
  have hr : (((2.99942 : ℚ)) : ℝ) = (299942 : ℝ) / 100000 := by norm_num
  rw [hr] at hK
  refine ⟨17 * K + 1000, fun n hn t' ht' => ?_⟩
  have h1 := hK n hn
  have h2 := A4C.pow_le_rpow 2 ((299942 : ℝ) / 100000) (by norm_num) n (by omega)
  have h3 : (t' : ℝ) ≤ 17 * (T n : ℝ) + 1000 * (n : ℝ) ^ 2 := by
    have := hov n (by omega)
    have : t' ≤ 17 * T n + 1000 * n ^ 2 := by omega
    exact_mod_cast this
  nlinarith

/-- (min,+): `2 n²` input words, one group of `n²` output words. -/
def shMP : Shape := ⟨2, 2, some 1, false, 5⟩

/-- APSP: `2 n²` input words (flags, weights), two output words per pair, the fix pass. -/
def shAP : Shape := ⟨2, 2, some 2, true, 5⟩

theorem ov_MP (n : ℕ) (hn : 1 ≤ n) : overhead shMP n ≤ 1000 * n ^ 2 := by
  have hl := clog_le n
  have hnn := Nat.le_mul_self n
  have e : n ^ 2 = n * n := sq n
  simp only [overhead, shMP, Shape.L, Shape.M, Option.getD, Bool.false_eq_true, ↓reduceIte, e]
  generalize n * n = N at *
  omega

theorem ov_AP (n : ℕ) (hn : 1 ≤ n) : overhead shAP n ≤ 1000 * n ^ 2 := by
  have hl := clog_le n
  have hnn := Nat.le_mul_self n
  have e : n ^ 2 = n * n := sq n
  simp only [overhead, shAP, Shape.L, Shape.M, Option.getD, ↓reduceIte, e]
  generalize n * n = N at *
  omega

/-! ## Common setup -/

theorem wsetup (b c0 n : ℕ) (_hn : 1 ≤ n) :
    let c' := max b c0 + 13
    wordSize (2 * c') n = 2 * (c' * Nat.clog 2 (n + 2)) ∧ c' * Nat.clog 2 (n + 2) ≥ b * (Nat.log2 n + 1) ∧
      4 ≤ c' * Nat.clog 2 (n + 2) := by
  intro c'
  have hcl := A4C.log2_le_clog n
  refine ⟨by simp only [wordSize]; ring, Nat.mul_le_mul (by omega) hcl, ?_⟩
  have : 13 ≤ c' := by omega
  nlinarith

/-! ## (min,+) -/

theorem A_thm22_minplus_of (h : EndStatement.Theorem_22_MinPlus) :
    type_of% @Reader3SA.reading_thm22_minplus := by
  intro ν
  obtain ⟨P, b, T, hT, hs⟩ := h ⌈ν⌉₊
  obtain ⟨c0, hc0⟩ := names_all P
  obtain ⟨C, hC⟩ := time_bound T hT shMP ov_MP
  set c' := max b c0 + 13 with hc'
  refine ⟨2 * c', prog shMP c' P, C, 2, ?_⟩
  intro n M hM
  have hL : shMP.L n = 2 * n * n := by simp only [shMP, Shape.L]; ring
  set f : Fin (shMP.L n) → ℤ := fun q => (minPlus ν).cells n M (Fin.cast hL q) with hf
  have hinit : ∀ w, initMem w n ((minPlus ν).len n) ((minPlus ν).cells n M) = initMem w n (shMP.L n) f :=
    fun w => (initMem_cast_o hL _ w n).symm
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    obtain ⟨t, h1, -⟩ := zero shMP c' P (wordSize (2 * c') 0) (by simp [shMP]) f
    exact ⟨t, by rw [hinit]; exact h1, fun i => i.elim0, fun h2 => absurd h2 (by norm_num)⟩
  obtain ⟨hw, hWb, hW4⟩ := wsetup b c0 n hn
  set W := c' * Nat.clog 2 (n + 2) with hWdef
  let x : EndStatement.MinPlusProduct.Instance n := (M 0, M 1)
  have hinp : EndStatement.MinPlusProduct.input x = EndStatement.rowByRow (M 0) ++ EndStatement.rowByRow (M 1) :=
    rfl
  have hlen : (EndStatement.MinPlusProduct.input x).length = shMP.L n := by
    rw [hinp, List.length_append, length_rowByRow_o, length_rowByRow_o]
    simp only [shMP, Shape.L]; ring
  have hbound : ∀ a ∈ EndStatement.MinPlusProduct.input x, a.natAbs ≤ n ^ ⌈ν⌉₊ := by
    intro a ha
    rw [hinp, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      exact A4C.natAbs_le_ceil ν n hn _ (hM 0 i j)
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      exact A4C.natAbs_le_ceil ν n hn _ (hM 1 i j)
  obtain ⟨v, m', hex, hyes, hout⟩ := hs n x hbound W hWb
  have hsz : 2 ^ shMP.j * (n * n) + 32 + shMP.L n + shMP.M n < 2 ^ (W - 1) := by
    have := size_all 5 2 (by norm_num) c' (by omega) n
    rw [← hWdef] at this
    have e : n ^ 2 = n * n := sq n
    simp only [shMP, Shape.L, Shape.M, Option.getD, e]
    generalize n * n = N at *
    generalize 2 ^ (W - 1) = X at *
    omega
  have hfx : ∀ i < shMP.L n, (EndStatement.MinPlusProduct.input x).getD i 0 = fixF shMP n f i := by
    intro i hi
    show _ = if shMP.fix = true ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧
        (if h : i - n * n < shMP.L n then f ⟨i - n * n, h⟩ else 0) = 0 then 0
      else (if h : i < shMP.L n then f ⟨i, h⟩ else 0)
    rw [if_neg (by simp [shMP]), dif_pos hi]
    have hfi : f ⟨i, hi⟩ = flat M ⟨i, by rw [← hL]; exact hi⟩ := rfl
    rw [hfi, flat_idx M i]
    rfl
  obtain ⟨t', ht', hstop, hok⟩ := solve shMP c' P W n (by omega) hWdef hW4 (hc0 c' (by omega) n) hn
    (by simp [shMP]) (by simp [shMP]) (fun g hg => by simp [shMP] at hg; omega)
    (fun h => by simp [shMP] at h) hsz f (fun h => by simp [shMP] at h)
    (EndStatement.MinPlusProduct.input x) ⟨hlen, hfx⟩ (T n) v m' hex
  have hv : v = true := hyes.2 trivial
  rw [hw, hinit]
  refine ⟨t', hstop, ?_, fun h2 => hC n h2 t' ht'⟩
  set mem := (run (2 * W) (prog shMP c' P) t' ⟨0, initMem (2 * W) n (shMP.L n) f⟩).mem
  have hO : v = true → ∀ I < n * n, ∀ r < 1, mem (1 + r * (n * n) + I) =
      enc (2 * W) (m' ((1 + shMP.L n + 1 * I + r : ℕ) : Int)).toInt := hok
  have hout' : ∀ i j : Fin n,
      (∃ k, (m' ((1 + (EndStatement.MinPlusProduct.input x).length + (i.val * n + j.val) : ℕ) : ℤ)).toInt =
        M 0 i k + M 1 k j) ∧
      ∀ k, (m' ((1 + (EndStatement.MinPlusProduct.input x).length + (i.val * n + j.val) : ℕ) : ℤ)).toInt ≤
        M 0 i k + M 1 k j := hout
  intro i j
  have hI : i.val * n + j.val < n * n := by
    have := i.isLt; have := j.isLt; nlinarith
  have hc := hO hv _ hI 0 (by norm_num)
  have e1 : 1 + 0 * (n * n) + (i.val * n + j.val) = 1 + (i.val * n + j.val) := by ring
  have e2 : 1 + shMP.L n + 1 * (i.val * n + j.val) + 0 =
      1 + (EndStatement.MinPlusProduct.input x).length + (i.val * n + j.val) := by
    rw [hlen]; ring
  rw [e1, e2] at hc
  show IsMinPlus (M 0) (M 1) i j (dec (2 * W) (mem (1 + (i.val * n + j.val))))
  rw [hc, dec_enc_toInt (by omega)]
  exact hout' i j

/-! ## APSP -/

theorem walk_path {n : ℕ} (G : Digraph n) :
    ∀ (len : ℕ) (v : Fin (len + 1) → Fin n), Walk.Ok G ⟨len, v⟩ →
      EndStatement.Path G (v 0) (v (Fin.last len)) (Walk.weight G ⟨len, v⟩)
  | 0, v, _ => by
    have : Walk.weight G ⟨0, v⟩ = 0 := by simp [Walk.weight]
    rw [this]
    exact EndStatement.Path.nil _
  | len + 1, v, hok => by
    have ih := walk_path G len (fun k => v k.succ) (fun k => by
      have := hok k.succ
      simpa only [Fin.castSucc_succ] using this)
    have h0 := hok 0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h0
    have hw : Walk.weight G ⟨len + 1, v⟩ = d + Walk.weight G ⟨len, fun k => v k.succ⟩ := by
      simp only [Walk.weight]
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hd, Option.getD_some, Fin.castSucc_succ]
    rw [hw]
    have := EndStatement.Path.cons hd ih
    simpa only [Fin.succ_zero_eq_one, Fin.succ_last] using this

theorem walk_to_path {n : ℕ} {G : Digraph n} {p : Walk n} {i j : Fin n} (hok : p.Ok G) (hf : p.From i j) :
    EndStatement.Path G i j (p.weight G) := by
  obtain ⟨len, v⟩ := p
  obtain ⟨h0, hl⟩ := hf
  have := walk_path G len v hok
  simp only at h0 hl
  rw [h0, hl] at this
  exact this

theorem path_to_walk {n : ℕ} {G : Digraph n} {i j : Fin n} {d : ℤ} (h : EndStatement.Path G i j d) :
    ∃ p : Walk n, p.Ok G ∧ p.From i j ∧ p.weight G = d := by
  induction h with
  | nil i =>
    exact ⟨⟨0, fun _ => i⟩, fun k => k.elim0, ⟨rfl, rfl⟩, by simp [Walk.weight]⟩
  | @cons i j k d e hij _ ih =>
    obtain ⟨⟨len, v⟩, hok, ⟨h0, hl⟩, hw⟩ := ih
    simp only at h0 hl
    refine ⟨⟨len + 1, Fin.cons i v⟩, ?_, ⟨by simp, ?_⟩, ?_⟩
    · intro q
      refine Fin.cases ?_ (fun q => ?_) q
      · simp [Fin.castSucc_zero, Fin.cons_zero, h0, hij]
      · show (G ((Fin.cons i v : Fin (len + 1 + 1) → Fin n) q.castSucc.succ)
          ((Fin.cons i v : Fin (len + 1 + 1) → Fin n) q.succ.succ)).isSome
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hok q
    · show (Fin.cons i v : Fin (len + 1 + 1) → Fin n) (Fin.last len).succ = k
      rw [Fin.cons_succ]; exact hl
    · rw [← hw]
      simp only [Walk.weight]
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
      rw [h0, hij]
      rfl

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

theorem A_thm22_apsp_of (h : EndStatement.Theorem_22_APSP) :
    type_of% @Reader3SA.reading_thm22_apsp := by
  intro ν
  obtain ⟨P, b, T, hT, hs⟩ := h ⌈ν⌉₊
  obtain ⟨c0, hc0⟩ := names_all P
  obtain ⟨C, hC⟩ := time_bound T hT shAP ov_AP
  set c' := max b c0 + 13 with hc'
  refine ⟨2 * c', prog shAP c' P, C, 2, ?_⟩
  intro n G ⟨hbd, hneg⟩
  have hL : shAP.L n = 2 * n * n := by simp only [shAP, Shape.L]; ring
  set f : Fin (shAP.L n) → ℤ := fun q => (apsp ν).cells n G (Fin.cast hL q) with hf
  have hinit : ∀ w, initMem w n ((apsp ν).len n) ((apsp ν).cells n G) = initMem w n (shAP.L n) f :=
    fun w => (initMem_cast_o hL _ w n).symm
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    obtain ⟨t, h1, -⟩ := zero shAP c' P (wordSize (2 * c') 0) (by simp [shAP]) f
    exact ⟨t, by rw [hinit]; exact h1, fun i => i.elim0, fun h2 => absurd h2 (by norm_num)⟩
  obtain ⟨hw, hWb, hW4⟩ := wsetup b c0 n hn
  set W := c' * Nat.clog 2 (n + 2) with hWdef
  have hneg' : ∀ i d, EndStatement.Path G i i d → 0 ≤ d := by
    intro i d hp
    obtain ⟨p, hok, ⟨h0, hl⟩, hwt⟩ := path_to_walk hp
    rw [← hwt]
    exact hneg p hok (by rw [h0, hl])
  let x : EndStatement.APSP.Instance n :=
    (Subtype.mk G hneg' : {w : Fin n → Fin n → Option ℤ // ∀ i d, EndStatement.Path w i i d → 0 ≤ d})
  let flagI : Fin n → Fin n → ℤ := fun i j => if (G i j).isSome then 1 else 0
  let wtI : Fin n → Fin n → ℤ := fun i j => (G i j).getD 0
  have hinp : EndStatement.APSP.input x = EndStatement.rowByRow flagI ++ EndStatement.rowByRow wtI := rfl
  have hlen : (EndStatement.APSP.input x).length = shAP.L n := by
    rw [hinp, List.length_append, length_rowByRow_o, length_rowByRow_o]
    simp only [shAP, Shape.L]; ring
  have hbound : ∀ a ∈ EndStatement.APSP.input x, a.natAbs ≤ n ^ ⌈ν⌉₊ := by
    intro a ha
    rw [hinp, List.mem_append] at ha
    have h1 : 1 ≤ n ^ ⌈ν⌉₊ := Nat.one_le_pow _ _ hn
    rcases ha with ha | ha
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      simp only [flagI]
      split_ifs
      · simpa using h1
      · simp
    · obtain ⟨i, j, rfl⟩ := mem_rowByRow_o ha
      simp only [wtI]
      cases hc : G i j with
      | none => simp
      | some y => exact A4C.natAbs_le_ceil ν n hn _ (hbd i j y hc)
  obtain ⟨v, m', hex, hyes, hout⟩ := hs n x hbound W hWb
  have hsz : 2 ^ shAP.j * (n * n) + 32 + shAP.L n + shAP.M n < 2 ^ (W - 1) := by
    have := size_all 5 2 (by norm_num) c' (by omega) n
    rw [← hWdef] at this
    have e : n ^ 2 = n * n := sq n
    simp only [shAP, Shape.L, Shape.M, Option.getD, e]
    generalize n * n = N at *
    generalize 2 ^ (W - 1) = X at *
    omega
  have hxs : EndStatement.APSP.input x =
      List.ofFn (fun k : Fin (n * n) => ent flagI k.val) ++ List.ofFn (fun k : Fin (n * n) => ent wtI k.val) := by
    rw [hinp, rowByRow_ent, rowByRow_ent]
  have hfk : ∀ k (hk : k < shAP.L n), f ⟨k, hk⟩ = (EndStatement.APSP.input x).getD k 0 := by
    intro k hk
    simp only [hf, apsp, Fin.cast_mk]
    rw [flat_idx _ k (by rw [← hL]; exact hk)]
    rfl
  have hL2 : shAP.L n = 2 * (n * n) := by rw [hL, Nat.mul_assoc]
  have hpres : shAP.fix = true → ∀ i (h : i < shAP.L n), i < n * n → f ⟨i, h⟩ = 0 ∨ f ⟨i, h⟩ = 1 := by
    intro _ i hi hi'
    rw [hfk, hxs, getD_two _ _ i (by omega), if_pos hi']
    exact ent_01 flagI (fun u w => by simp only [flagI]; split_ifs <;> simp) i
  have hfx : ∀ i < shAP.L n, (EndStatement.APSP.input x).getD i 0 = fixF shAP n f i := by
    intro i hi
    have hg : ∀ k (hk : k < shAP.L n), (if h : k < shAP.L n then f ⟨k, h⟩ else 0) =
        (EndStatement.APSP.input x).getD k 0 := fun k hk => by rw [dif_pos hk]; exact hfk k hk
    have hi' : i < 2 * (n * n) := by omega
    show _ = if shAP.fix = true ∧ n * n ≤ i ∧ i < 2 * (n * n) ∧
        (if h : i - n * n < shAP.L n then f ⟨i - n * n, h⟩ else 0) = 0 then 0
      else (if h : i < shAP.L n then f ⟨i, h⟩ else 0)
    rw [hg (i - n * n) (by omega), hg i hi]
    split_ifs with hc
    · obtain ⟨-, h1, -, h3⟩ := hc
      rw [hxs, getD_two _ _ (i - n * n) (by omega), if_pos (by omega)] at h3
      rw [hxs, getD_two _ _ i hi', if_neg (by omega)]
      exact ent_imp flagI wtI (fun u w hu => by
        simp only [flagI, wtI] at hu ⊢
        cases hc : G u w <;> simp_all) _ h3
    · rfl
  obtain ⟨t', ht', hstop, hok⟩ := solve shAP c' P W n (by omega) hWdef hW4 (hc0 c' (by omega) n) hn
    (by simp [shAP]) (by simp [shAP]) (fun g hg => by simp [shAP] at hg; omega)
    (fun _ => ⟨hL2, rfl⟩) hsz f hpres
    (EndStatement.APSP.input x) ⟨hlen, hfx⟩ (T n) v m' hex
  have hv : v = true := hyes.2 trivial
  rw [hw, hinit]
  refine ⟨t', hstop, ?_, fun h2 => hC n h2 t' ht'⟩
  set mem := (run (2 * W) (prog shAP c' P) t' ⟨0, initMem (2 * W) n (shAP.L n) f⟩).mem
  have hO : v = true → ∀ I < n * n, ∀ r < 2, mem (1 + r * (n * n) + I) =
      enc (2 * W) (m' ((1 + shAP.L n + 2 * I + r : ℕ) : Int)).toInt := hok
  intro i j
  have hI : i.val * n + j.val < n * n := by
    have := i.isLt; have := j.isLt; nlinarith
  have hfl := hO hv _ hI 0 (by norm_num)
  have hd := hO hv _ hI 1 (by norm_num)
  have e1 : 1 + 0 * (n * n) + (i.val * n + j.val) = 1 + (i.val * n + j.val) := by ring
  have e2 : 1 + shAP.L n + 2 * (i.val * n + j.val) + 0 =
      1 + (EndStatement.APSP.input x).length + 2 * (i.val * n + j.val) := by
    rw [hlen]; ring
  have e3 : 1 + 1 * (n * n) + (i.val * n + j.val) = 1 + n * n + (i.val * n + j.val) := by ring
  have e4 : 1 + shAP.L n + 2 * (i.val * n + j.val) + 1 =
      1 + (EndStatement.APSP.input x).length + (2 * (i.val * n + j.val) + 1) := by
    rw [hlen]; ring
  rw [e1, e2] at hfl
  rw [e3, e4] at hd
  have hout' :
      ((m' ((1 + (EndStatement.APSP.input x).length + 2 * (i.val * n + j.val) : ℕ) : ℤ)).toInt = 1 ∧
        EndStatement.Path G i j
          (m' ((1 + (EndStatement.APSP.input x).length + (2 * (i.val * n + j.val) + 1) : ℕ) : ℤ)).toInt ∧
        ∀ e, EndStatement.Path G i j e →
          (m' ((1 + (EndStatement.APSP.input x).length + (2 * (i.val * n + j.val) + 1) : ℕ) : ℤ)).toInt ≤ e) ∨
      ((m' ((1 + (EndStatement.APSP.input x).length + 2 * (i.val * n + j.val) : ℕ) : ℤ)).toInt = 0 ∧
        ∀ e, ¬ EndStatement.Path G i j e) := hout i j
  show ((∃ p : Walk n, p.Ok G ∧ p.From i j) →
        mem (1 + (i.val * n + j.val)) = 1 ∧
        (∃ p : Walk n, p.Ok G ∧ p.From i j ∧ dec (2 * W) (mem (1 + n * n + (i.val * n + j.val))) = p.weight G) ∧
        ∀ p : Walk n, p.Ok G → p.From i j → dec (2 * W) (mem (1 + n * n + (i.val * n + j.val))) ≤ p.weight G) ∧
    ((¬ ∃ p : Walk n, p.Ok G ∧ p.From i j) → mem (1 + (i.val * n + j.val)) = 0)
  rw [hfl, hd, dec_enc_toInt (by omega)]
  rcases hout' with ⟨hf1, hp, hmin⟩ | ⟨hf0, hnp⟩
  · obtain ⟨p, hpo, hpf, hpw⟩ := path_to_walk hp
    refine ⟨fun _ => ⟨by rw [hf1]; exact enc_one (by omega), ⟨p, hpo, hpf, hpw.symm⟩,
      fun q hqo hqf => hmin _ (walk_to_path hqo hqf)⟩, fun hno => absurd ⟨p, hpo, hpf⟩ hno⟩
  · refine ⟨fun ⟨q, hqo, hqf⟩ => absurd (walk_to_path hqo hqf) (hnp _), fun _ => ?_⟩
    rw [hf0]; exact enc_zero _

end A4A

#print axioms A4A.A_thm22_minplus_of
#print axioms A4A.A_thm22_apsp_of
