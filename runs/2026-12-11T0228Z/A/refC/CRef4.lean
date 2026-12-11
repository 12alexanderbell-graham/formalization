import Readings.Lat4C

/-! # Referee check (run 2026-12-11T0228Z, paper 4, reader C): Theorem 1.2

The task was to prove reader C's `reading_thm_1_2` outright with a zero-work witness (a machine
whose tree at each input is a single leaf carrying the answer of the instance decoded from that
input, chosen by classical choice). That cannot be done, and not because the reading asks for real
work: the reading is FALSE, for a reason internal to reader C's translation.

Reader C hands the machine the *string* `encParams n k m p q a2 ++ encInst x` and asks, for that
one string, both `2/3 ≤ pAcc …` (when `λ₁ ≤ d`) and `2/3 ≤ 1 - pAcc …` (when `F·d < λ₁`), with the
same fuel `budget12 C P n k` and the same oracle `acc`. But reader C's code is not self-delimiting:
`encZ z = decide (z < 0) :: Nat.bits |z|` has no length field and no terminator, so a block boundary
can move. Concretely

    encQ (1/3) ++ encQ 1  =  [f,t]++[f,t,t]++[f,t]++[f,t]
                          =  [f,t]++[f,t]++[t,f,t]++[f,t]  =  encQ 1 ++ encQ (-2)

(the bit `t` at the end of the denominator `3` is re-read as the sign bit of the numerator `-2`).
Hence two *different* bases, differing only in the entries `(0,0)` and `(0,1)`, have the same code
(`encInst_collision` below). Choosing them so that one is a YES instance and the other a NO
instance at the same `d` (`Bq` has the lattice vector `(1/M,0,0)` of norm `d = 1/M`; every nonzero
vector of `Bn` has norm `≥ 1 > F·d` once `M > F`) makes the two demands contradictory for every
`C`, `P` and every machine. So no `C, P, M` satisfies the reading: the obstruction is reader C's
input code, not the paper.

What is proved here (standard axioms only, no `sorry`, no `native_decide`):

* `encInst_collision`, `encoding_ambiguous` : the two instances have equal codes, and for every
  promise factor `F` one of them is a YES and the other a NO instance at the same `d > 0` (so the
  reading's input string does not determine the answer, for any choice of `C`);
* `readerC4_thm_1_2_refuted : ¬ type_of% @ReaderLat4C.reading_thm_1_2` — the reading is refuted
  outright, using the LWE oracle `acc0` built below (a single-query distinguisher at
  `n = 3, k = m = 1, q = 100, α² = 1/625`, whose advantage is `≥ 10⁻⁷ = 1/p` with `p = 10⁷ ≤ 3²⁰`,
  proved from `roundErr 100 (1/25) 0 ≥ 0.23 > 1/100`: the rounded Gaussian of width `αq = 4` puts
  mass `≥ 0.23` on the residue `0`, far from the uniform `1/100`);
* `readerC4_thm_1_2_forces_no_distinguisher` : the same collision argument without the analytic
  input — the reading implies that *no* `[0,1]`-valued oracle has advantage `≥ 10⁻⁷` on
  `LWE_{3,1,100,1/25}`.

The same defect sits in reader C's other claims: `reading_thm_1_3`, `reading_cor_8_3` and
`reading_cor_1_4a/b` all hand the machine `encInst x` (through `OSolves` resp. `SolvesPrg`), so the
code again fails to determine the answer. Refuting each of them needs the collision rebuilt for its
own predicate and rank (`ndmin` instead of `λ₁` for 1.3, arbitrarily large `n` for the `∀ᶠ n`
statements); that is not done here.
-/

open Real MeasureTheory

namespace CRef4

open ReaderLat4C

noncomputable section

/-! ## 1. Reader C's integer code and its ambiguity -/

lemma bits_two : Nat.bits 2 = [false, true] := by
  simpa using Nat.bit0_bits 1 (by norm_num)

lemma bits_three : Nat.bits 3 = [true, true] := by
  simpa using Nat.bit1_bits 1

lemma bits_eq_nil_imp : ∀ n : ℕ, Nat.bits n = [] → n = 0 := by
  intro n
  induction n using Nat.binaryRec' with
  | zero => intro _; rfl
  | bit b m hm _ =>
      intro hb
      rw [Nat.bits_append_bit m b hm] at hb
      simp at hb

lemma encZ_zero : encZ 0 = [false] := by simp [encZ]

lemma encZ_one : encZ 1 = [false, true] := by simp [encZ]

lemma encZ_three : encZ 3 = [false, true, true] := by
  simp [encZ, bits_three]

lemma encZ_negTwo : encZ (-2) = [true, false, true] := by
  simp [encZ, bits_two]

/-- The code of an integer is one sign bit followed by the bits of its absolute value. -/
lemma encZ_length (z : ℤ) : (encZ z).length = (Nat.bits z.natAbs).length + 1 := by
  simp [encZ]

lemma finRange1 : List.finRange 1 = [0] := by decide

lemma finRange3 : List.finRange 3 = [0, 1, 2] := by decide

/-- **Reader C's code is not self-delimiting.** The entry pair `(1/3, 1)` and the entry pair
`(1, -2)` have the same code: the last bit of the denominator `3` is re-read as the sign of `-2`. -/
lemma encQ_collision : encQ (1/3 : ℚ) ++ encQ (1 : ℚ) = encQ (1 : ℚ) ++ encQ (-2 : ℚ) := by
  have h1 : (1/3 : ℚ).num = 1 := by norm_num
  have h2 : (((1/3 : ℚ).den : ℤ)) = 3 := by norm_num
  have h3 : (1 : ℚ).num = 1 := by norm_num
  have h4 : (((1 : ℚ).den : ℤ)) = 1 := by norm_num
  have h5 : (-2 : ℚ).num = -2 := by norm_num
  have h6 : (((-2 : ℚ).den : ℤ)) = 1 := by norm_num
  simp only [encQ, h1, h2, h3, h4, h5, h6, encZ_one, encZ_three, encZ_negTwo]
  rfl

/-! ## 2. The two colliding instances -/

/-- The YES basis: `λ₁ ≤ 1/M` (the vector `3·row₀ - row₁ = (1/M, 0, 0)`). -/
def Bq (M : ℕ) : Fin 3 → Fin 3 → ℚ :=
  ![![1/3, 1, 0], ![1 - 1/(M : ℚ), 3, 0], ![0, 0, 1]]

/-- The NO basis: every nonzero lattice vector has norm `≥ 1`. It differs from `Bq M` only in the
entries `(0,0)` and `(0,1)`, which is exactly where the code is ambiguous. -/
def Bn (M : ℕ) : Fin 3 → Fin 3 → ℚ :=
  ![![1, -2, 0], ![1 - 1/(M : ℚ), 3, 0], ![0, 0, 1]]

lemma det_Bq (M : ℕ) : (Matrix.of (Bq M)).det = 1/(M : ℚ) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Bq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma det_Bn (M : ℕ) : (Matrix.of (Bn M)).det = 5 - 2/(M : ℚ) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Bn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

lemma indep_Bq (M : ℕ) (hM : 1 ≤ M) : LinearIndependent ℚ (Bq M) := by
  have hM0 : (M : ℚ) ≠ 0 := by
    have : (1:ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have h : (Matrix.of (Bq M)).det ≠ 0 := by
    rw [det_Bq]
    simpa using hM0
  exact Matrix.linearIndependent_rows_of_det_ne_zero h

lemma indep_Bn (M : ℕ) (hM : 1 ≤ M) : LinearIndependent ℚ (Bn M) := by
  have hM1 : (1:ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hinv : 2/(M : ℚ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h : (Matrix.of (Bn M)).det ≠ 0 := by
    rw [det_Bn]
    intro hc
    rw [sub_eq_zero] at hc
    linarith [hc]
  exact Matrix.linearIndependent_rows_of_det_ne_zero h

/-- The two instances. -/
def xYes (M : ℕ) (hM : 1 ≤ M) : GapInst 3 := ⟨Bq M, indep_Bq M hM, 1/(M : ℚ)⟩

def xNo (M : ℕ) (hM : 1 ≤ M) : GapInst 3 := ⟨Bn M, indep_Bn M hM, 1/(M : ℚ)⟩

/-- **The collision.** Two different GapSVP instances with the same code. -/
lemma encInst_collision (M : ℕ) (hM : 1 ≤ M) :
    encInst (xYes M hM) = encInst (xNo M hM) := by
  have h : ∀ (u : List Bool), encQ (1/3 : ℚ) ++ (encQ (1 : ℚ) ++ u)
      = encQ (1 : ℚ) ++ (encQ (-2 : ℚ) ++ u) := by
    intro u
    rw [← List.append_assoc, ← List.append_assoc, encQ_collision]
  simp only [encInst, xYes, xNo, Bq, Bn, finRange3,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, List.append_assoc]
  rw [h]

/-! ## 3. The two first minima -/

lemma comb_apply (c : Fin 3 → ℤ) (B : Fin 3 → Fin 3 → ℚ) (j : Fin 3) :
    (∑ i, ((c i : ℚ)) • B i) j = (c 0 : ℚ) * B 0 j + (c 1 : ℚ) * B 1 j + (c 2 : ℚ) * B 2 j := by
  simp [Finset.sum_apply, Fin.sum_univ_three]

lemma bddBelow_lamSet {n : ℕ} (B : Fin n → Fin n → ℚ) :
    BddBelow {r : ℝ | ∃ v ∈ latticeSet B, v ≠ 0 ∧ r = euclid v} := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, -, -, rfl⟩
  exact Real.sqrt_nonneg _

/-- A single large coordinate forces a large norm. -/
lemma one_le_euclid_of_comp {n : ℕ} (v : Fin n → ℚ) (j : Fin n) (h : (1:ℚ) ≤ |v j|) :
    (1:ℝ) ≤ euclid v := by
  have h1 : (1:ℝ) ≤ |((v j : ℚ) : ℝ)| := by
    have : ((1:ℚ):ℝ) ≤ ((|v j| : ℚ) : ℝ) := by exact_mod_cast h
    rw [Rat.cast_abs] at this
    simpa using this
  have h2 : ((v j : ℚ):ℝ)^2 ≤ ∑ i, ((v i : ℚ):ℝ)^2 :=
    Finset.single_le_sum (f := fun i => ((v i : ℚ):ℝ)^2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h3 : (1:ℝ) ≤ ∑ i, ((v i : ℚ):ℝ)^2 := by
    have : (1:ℝ) ≤ ((v j : ℚ):ℝ)^2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  calc (1:ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (∑ i, ((v i : ℚ):ℝ)^2) := Real.sqrt_le_sqrt h3
    _ = euclid v := rfl

/-- The short vector of the YES lattice. -/
def vShort (M : ℕ) : Fin 3 → ℚ := ![1/(M : ℚ), 0, 0]

lemma vShort_mem (M : ℕ) : vShort M ∈ latticeSet (Bq M) := by
  refine ⟨![3, -1, 0], ?_⟩
  funext j
  rw [comb_apply]
  fin_cases j <;>
    simp only [vShort, Bq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Int.cast_ofNat,
      Int.cast_one, Int.cast_neg, Int.cast_zero, Fin.zero_eta, Fin.mk_one] <;>
    push_cast <;> ring

lemma euclid_vShort (M : ℕ) (hM : 1 ≤ M) : euclid (vShort M) = ((1/(M:ℚ) : ℚ) : ℝ) := by
  have hM1 : (1:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpos : (0:ℝ) ≤ 1/(M:ℝ) := by positivity
  rw [euclid, Fin.sum_univ_three]
  simp only [vShort, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Rat.cast_zero]
  rw [show ((1/(M:ℚ) : ℚ) : ℝ) = 1/(M:ℝ) by push_cast; ring]
  rw [show ((1:ℝ)/(M:ℝ))^2 + (0:ℝ)^2 + (0:ℝ)^2 = (1/(M:ℝ))^2 by ring]
  exact Real.sqrt_sq hpos

lemma lambda1_Bq_le (M : ℕ) (hM : 1 ≤ M) :
    lambda1 (Bq M) ≤ ((1/(M:ℚ) : ℚ) : ℝ) := by
  have hne : vShort M ≠ 0 := by
    intro hc
    have hM1 : (1:ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    have h0 : vShort M 0 = 0 := by rw [hc]; rfl
    simp only [vShort, Matrix.cons_val_zero] at h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h | h
    · norm_num at h
    · linarith
  rw [lambda1, ← euclid_vShort M hM]
  exact csInf_le (bddBelow_lamSet _) ⟨vShort M, vShort_mem M, hne, rfl⟩

lemma one_le_lambda1_Bn (M : ℕ) (hM : 1 ≤ M) : (1:ℝ) ≤ lambda1 (Bn M) := by
  have hM1 : (1:ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hM0 : (0:ℚ) < (M : ℚ) := by linarith
  have hinv1 : 1/(M:ℚ) ≤ 1 := by
    rw [div_le_one hM0]; exact hM1
  have hinv0 : (0:ℚ) < 1/(M:ℚ) := by positivity
  rw [lambda1]
  apply le_csInf
  · refine ⟨euclid (Bn M 2), Bn M 2, ⟨![0, 0, 1], ?_⟩, ?_, rfl⟩
    · funext j
      rw [comb_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Int.cast_zero,
        Int.cast_one]
      ring
    · intro hc
      have : Bn M 2 2 = 0 := by rw [hc]; rfl
      simp only [Bn, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      norm_num at this
  · rintro r ⟨v, ⟨c, rfl⟩, hv0, rfl⟩
    have e0 : (∑ i, ((c i : ℚ)) • Bn M i) 0
        = (c 0 : ℚ) + (c 1 : ℚ) * (1 - 1/(M:ℚ)) := by
      rw [comb_apply]
      simp only [Bn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      ring
    have e1 : (∑ i, ((c i : ℚ)) • Bn M i) 1
        = -2 * (c 0 : ℚ) + 3 * (c 1 : ℚ) := by
      rw [comb_apply]
      simp only [Bn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      ring
    have e2 : (∑ i, ((c i : ℚ)) • Bn M i) 2 = (c 2 : ℚ) := by
      rw [comb_apply]
      simp only [Bn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      ring
    by_cases hc2 : c 2 = 0
    · by_cases ht : -2 * c 0 + 3 * c 1 = 0
      · -- then 2·c₀ = 3·c₁; both are nonzero, and the first coordinate is ≥ 3/2
        have hc1 : c 1 ≠ 0 := by
          intro hc1
          have hc0 : c 0 = 0 := by omega
          apply hv0
          funext j
          rw [comb_apply, hc0, hc1, hc2]
          simp
        have hQ : -2 * (c 0 : ℚ) + 3 * (c 1 : ℚ) = 0 := by
          have := ht
          exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) ht
        have hc1abs : (1:ℚ) ≤ |(c 1 : ℚ)| := by
          have : (1:ℤ) ≤ |c 1| := Int.one_le_abs (by omega)
          have h' : ((1:ℤ):ℚ) ≤ ((|c 1| : ℤ) : ℚ) := by exact_mod_cast this
          rw [Int.cast_abs] at h'
          simpa using h'
        refine one_le_euclid_of_comp _ 0 ?_
        rw [e0]
        have hval : (c 0 : ℚ) + (c 1 : ℚ) * (1 - 1/(M:ℚ))
            = (c 1 : ℚ) * (5/2 - 1/(M:ℚ)) := by
          have hc0 : (c 0 : ℚ) = 3/2 * (c 1 : ℚ) := by linarith
          rw [hc0]; ring
        rw [hval, abs_mul, abs_of_pos (by linarith : (0:ℚ) < 5/2 - 1/(M:ℚ))]
        nlinarith
      · refine one_le_euclid_of_comp _ 1 ?_
        rw [e1]
        have : (1:ℤ) ≤ |-2 * c 0 + 3 * c 1| := Int.one_le_abs (by omega)
        have h' : ((1:ℤ):ℚ) ≤ ((|-2 * c 0 + 3 * c 1| : ℤ) : ℚ) := by exact_mod_cast this
        rw [Int.cast_abs] at h'
        push_cast at h' ⊢
        simpa using h'
    · refine one_le_euclid_of_comp _ 2 ?_
      rw [e2]
      have : (1:ℤ) ≤ |c 2| := Int.one_le_abs (by omega)
      have h' : ((1:ℤ):ℚ) ≤ ((|c 2| : ℤ) : ℚ) := by exact_mod_cast this
      rw [Int.cast_abs] at h'
      simpa using h'

/-- **The defect, in one statement.** For every promise factor `F` there are two GapSVP instances of
rank 3 with the *same* code and the same `d > 0`, one a YES instance (`λ₁ ≤ d`) and the other a NO
instance at factor `F` (`F·d < λ₁`). Reader C's machine sees only the code, and `OSolves` demands
`2/3 ≤ pAcc …` on the first and `2/3 ≤ 1 - pAcc …` on the second, with the same fuel and the same
oracle: no machine can meet both. -/
theorem encoding_ambiguous (F : ℝ) :
    ∃ x y : GapInst 3, encInst x = encInst y ∧ x.d = y.d ∧ 0 < x.d ∧
      lambda1 x.B ≤ ((x.d : ℚ) : ℝ) ∧ F * ((y.d : ℚ) : ℝ) < lambda1 y.B := by
  set N : ℕ := ⌈F⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNR : F < (N : ℝ) := by
    have h1 : F ≤ (⌈F⌉₊ : ℝ) := Nat.le_ceil F
    have h2 : ((N : ℕ) : ℝ) = (⌈F⌉₊ : ℝ) + 1 := by rw [hNdef]; push_cast; ring
    rw [h2]; linarith
  have hNpos : (0:ℝ) < (N : ℝ) := by
    have : (1:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hNQ : (0:ℚ) < (N : ℚ) := by
    have : (1:ℚ) ≤ (N : ℚ) := by exact_mod_cast hN1
    linarith
  have hdQ : ((1/(N:ℚ) : ℚ) : ℝ) = 1/(N:ℝ) := by push_cast; ring
  refine ⟨xYes N hN1, xNo N hN1, encInst_collision N hN1, rfl, ?_, ?_, ?_⟩
  · show (0:ℚ) < 1/(N:ℚ)
    exact div_pos one_pos hNQ
  · show lambda1 (Bq N) ≤ ((1/(N:ℚ) : ℚ) : ℝ)
    exact lambda1_Bq_le N hN1
  · show F * ((1/(N:ℚ) : ℚ) : ℝ) < lambda1 (Bn N)
    have hlam : (1:ℝ) ≤ lambda1 (Bn N) := one_le_lambda1_Bn N hN1
    have hlt : F * (1/(N:ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hNpos]
      exact hNR
    rw [hdQ]
    linarith

/-! ## 4. A single-query LWE distinguisher at `n' = 3, m = 1, q = 100, α = 1/25`

The oracle accepts exactly the query `(a, b) = (0, 0)`, whose code is `[f,f,f,f]`. Its advantage is
`(1/100)³ · |roundErr 100 (1/25) 0 - 1/100|`, and the rounded Gaussian of width `αq = 4` puts mass
at least `0.23` on the residue `0`. -/

def w0 : List Bool := [false, false, false, false]

def x0 : Fin 1 → (Fin 3 → Fin 100) × Fin 100 := fun _ => (fun _ => 0, 0)

def acc0 : List Bool → ℝ := fun w => if w = w0 then 1 else 0

lemma acc0_mem (w : List Bool) : 0 ≤ acc0 w ∧ acc0 w ≤ 1 := by
  unfold acc0; split <;> norm_num

lemma encQuery_x0 : encQuery 3 1 100 x0 = w0 := by
  simp [encQuery, x0, w0, encZ, finRange1, finRange3]

/-- `[f,f,f,f]` has only one preimage: four codes of length one are four zeros. -/
lemma encQuery_eq_w0 (x : Fin 1 → (Fin 3 → Fin 100) × Fin 100)
    (h : encQuery 3 1 100 x = w0) : x = x0 := by
  have hlen := congrArg List.length h
  simp only [encQuery, w0, finRange1, finRange3, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil, encZ_length, Int.natAbs_natCast] at hlen
  have h0 : (Nat.bits ((x 0).1 0).val).length = 0 ∧ (Nat.bits ((x 0).1 1).val).length = 0 ∧
      (Nat.bits ((x 0).1 2).val).length = 0 ∧ (Nat.bits ((x 0).2).val).length = 0 := by
    omega
  obtain ⟨g0, g1, g2, g3⟩ := h0
  have z0 : ((x 0).1 0).val = 0 := bits_eq_nil_imp _ (List.length_eq_zero_iff.mp g0)
  have z1 : ((x 0).1 1).val = 0 := bits_eq_nil_imp _ (List.length_eq_zero_iff.mp g1)
  have z2 : ((x 0).1 2).val = 0 := bits_eq_nil_imp _ (List.length_eq_zero_iff.mp g2)
  have z3 : ((x 0).2).val = 0 := bits_eq_nil_imp _ (List.length_eq_zero_iff.mp g3)
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  refine Prod.ext ?_ ?_
  · funext j
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Fin.ext (by simpa [x0] using z0)
    · exact Fin.ext (by simpa [x0] using z1)
    · exact Fin.ext (by simpa [x0] using z2)
  · exact Fin.ext (by simpa [x0] using z3)

/-- The Gaussian of width `αq = 4`, as it appears in `roundErr`. -/
def gauss (x : ℝ) : ℝ := Real.exp (-Real.pi * x^2 / 4^2) / 4

lemma gauss_nonneg (x : ℝ) : 0 ≤ gauss x := by
  unfold gauss; positivity

lemma gauss_cont : Continuous gauss := by
  unfold gauss
  exact (Real.continuous_exp.comp (by continuity)).div_const 4

lemma gauss_integrable : Integrable gauss := by
  have h : Integrable (fun x : ℝ => Real.exp (-(Real.pi/16) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have e : gauss = fun x : ℝ => Real.exp (-(Real.pi/16) * x ^ 2) / 4 := by
    funext x
    unfold gauss
    congr 1
    ring_nf
  rw [e]
  exact h.div_const 4

lemma hasSum_gauss :
    HasSum (fun k : ℤ => ∫ x in ((k:ℝ) - 1/2)..((k:ℝ) + 1/2), gauss x) (∫ x, gauss x) := by
  have h := gauss_integrable.hasSum_intervalIntegral (-1/2 : ℝ)
  have e : (fun k : ℤ => ∫ x in (-1/2 + (k:ℝ))..(-1/2 + (k:ℝ) + 1), gauss x)
      = (fun k : ℤ => ∫ x in ((k:ℝ) - 1/2)..((k:ℝ) + 1/2), gauss x) := by
    funext k
    rw [show (-1/2 + (k:ℝ)) = (k:ℝ) - 1/2 by ring,
      show ((k:ℝ) - 1/2 + 1) = (k:ℝ) + 1/2 by ring]
  rwa [e] at h

lemma integral_gauss_unit : (0.23 : ℝ) ≤ ∫ x in (-1/2 : ℝ)..(1/2 : ℝ), gauss x := by
  have hconst : (∫ _ in (-1/2 : ℝ)..(1/2 : ℝ), (0.23:ℝ)) = 0.23 := by
    rw [intervalIntegral.integral_const]; norm_num
  rw [← hconst]
  refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
    (gauss_cont.intervalIntegrable _ _) ?_
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx4 : x^2 ≤ 1/4 := by nlinarith
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hmono : Real.exp (-Real.pi/64) ≤ Real.exp (-Real.pi * x^2 / 4^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hpi, hx4]
  have hlow : (1:ℝ) - Real.pi/64 ≤ Real.exp (-Real.pi/64) := by
    have := Real.add_one_le_exp (-Real.pi/64)
    linarith
  unfold gauss
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma roundErr_lower : (0.23 : ℝ) ≤ roundErr 100 (1/25) 0 := by
  have hq : (1/25 : ℝ) * ((100:ℕ):ℝ) = 4 := by norm_num
  have hF0 : ∀ k : ℤ, 0 ≤ ∫ x in ((k:ℝ) - 1/2)..((k:ℝ) + 1/2), gauss x := by
    intro k
    exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => gauss_nonneg x)
  set f : ℤ → ℝ := fun k => if k % ((100:ℕ):ℤ) = (0:ℤ) % ((100:ℕ):ℤ) then
      ∫ x in ((k:ℝ) - 1/2)..((k:ℝ) + 1/2), gauss x else 0 with hf
  have hre : roundErr 100 (1/25) 0 = ∑' k : ℤ, f k := by
    rw [hf]
    simp only [roundErr, gauss, hq]
  rw [hre]
  have hfnn : ∀ k, 0 ≤ f k := by
    intro k; rw [hf]; dsimp only; split
    · exact hF0 k
    · exact le_refl 0
  have hfle : ∀ k, f k ≤ ∫ x in ((k:ℝ) - 1/2)..((k:ℝ) + 1/2), gauss x := by
    intro k; rw [hf]; dsimp only; split
    · exact le_refl _
    · exact hF0 k
  have hsum : Summable f := Summable.of_nonneg_of_le hfnn hfle hasSum_gauss.summable
  have hle : f 0 ≤ ∑' k, f k := hsum.le_tsum 0 (fun j _ => hfnn j)
  have hf0 : f 0 = ∫ x in (-1/2 : ℝ)..(1/2 : ℝ), gauss x := by
    rw [hf]
    dsimp only
    rw [if_pos rfl]
    norm_num
  rw [hf0] at hle
  linarith [integral_gauss_unit]

lemma lweMass_x0 :
    lweMass 3 1 100 (1/25) x0 = (1/(100:ℝ))^3 * roundErr 100 (1/25) 0 := by
  have hcard : (Fintype.card (Fin 3 → Fin 100)) = 100 ^ 3 := by
    simp
  have key : ∀ s : Fin 3 → Fin 100,
      (1/((100:ℕ):ℝ))^3 * ∏ i : Fin 1, ((1/((100:ℕ):ℝ))^3 * roundErr 100 (1/25)
        (((x0 i).2.val : ℤ) - ∑ j, (((x0 i).1 j).val : ℤ) * ((s j).val : ℤ)))
      = (1/((100:ℕ):ℝ))^3 * ((1/((100:ℕ):ℝ))^3 * roundErr 100 (1/25) 0) := by
    intro s
    simp [x0]
  rw [lweMass, Finset.sum_congr rfl (fun s _ => key s), Finset.sum_const, Finset.card_univ,
    hcard, nsmul_eq_mul]
  push_cast
  ring

lemma sum_lweMass_acc0 :
    ∑ x : Fin 1 → (Fin 3 → Fin 100) × Fin 100,
        lweMass 3 1 100 (1/25) x * acc0 (encQuery 3 1 100 x)
      = (1/(100:ℝ))^3 * roundErr 100 (1/25) 0 := by
  rw [Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _)]
  · rw [encQuery_x0]
    have hone : acc0 w0 = 1 := by simp [acc0]
    rw [hone, mul_one]
    exact lweMass_x0
  · intro y _ hy
    have hne : encQuery 3 1 100 y ≠ w0 := fun hc => hy (encQuery_eq_w0 y hc)
    simp [acc0, hne]

lemma sum_unif_acc0 :
    ∑ _x : Fin 1 → (Fin 3 → Fin 100) × Fin 100,
        unifMass 3 1 100 * acc0 (encQuery 3 1 100 _x)
      = (1/(100:ℝ))^4 := by
  rw [Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _)]
  · rw [encQuery_x0]
    simp [acc0, unifMass]
  · intro y _ hy
    have hne : encQuery 3 1 100 y ≠ w0 := fun hc => hy (encQuery_eq_w0 y hc)
    simp [acc0, hne]

lemma adv_lower :
    (1:ℝ)/10^7 ≤ lweAdv 3 1 100 (1/25) (encQuery 3 1 100) acc0 := by
  rw [lweAdv, sum_lweMass_acc0, sum_unif_acc0]
  refine le_trans ?_ (le_abs_self _)
  have h := roundErr_lower
  nlinarith

/-! ## 5. The refutation -/

/-- Reader C's Theorem 1.2 reading forces the LWE distribution it names to be statistically
indistinguishable from uniform at level `10⁻⁷` — i.e. the reading can only hold if the parameters
it allows carry no distinguisher at all. The proof uses only the encoding collision. -/
theorem readerC4_thm_1_2_forces_no_distinguisher
    (h : type_of% @ReaderLat4C.reading_thm_1_2) :
    ∀ acc : List Bool → ℝ, (∀ w, 0 ≤ acc w ∧ acc w ≤ 1) →
      lweAdv 3 1 100 (1/25) (encQuery 3 1 100) acc < 1/10^7 := by
  intro acc hacc
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨C, P, Mach, hM⟩ := h 20 (by norm_num)
  -- the common denominator, chosen past the promise factor
  set F : ℝ := fac12 C 3 1 (1/625) with hFdef
  set N : ℕ := ⌈F⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNR : F < (N : ℝ) := by
    have h1 : F ≤ (⌈F⌉₊ : ℝ) := Nat.le_ceil F
    have h2 : ((N : ℕ) : ℝ) = (⌈F⌉₊ : ℝ) + 1 := by rw [hNdef]; push_cast; ring
    rw [h2]; linarith
  have hNpos : (0:ℝ) < (N : ℝ) := by
    have : (1:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hdQ : ((1/(N:ℚ) : ℚ) : ℝ) = 1/(N:ℝ) := by push_cast; ring
  -- numeric side conditions
  have hsq : Real.sqrt (((1/625 : ℚ) : ℝ)) = 1/25 := by
    rw [show (((1/625 : ℚ) : ℝ)) = (1/25 : ℝ)^2 by push_cast; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h320 : ((3:ℕ):ℝ) ^ (20:ℝ) = 3486784401 := by
    rw [show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hrp2 : (2:ℝ) ^ (2:ℝ) = 4 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2n : (2:ℝ) ^ (((3:ℕ):ℝ)/2) ≤ Real.sqrt (((1/625 : ℚ) : ℝ)) * ((100:ℕ):ℝ) := by
    rw [hsq]
    have hle : (2:ℝ) ^ (((3:ℕ):ℝ)/2) ≤ (2:ℝ) ^ (2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [hrp2] at hle
    norm_num at hle ⊢
    linarith
  have hadv : 1/((10^7 : ℕ) : ℝ) ≤
      lweAdv (1*3) 1 100 (Real.sqrt (((1/625 : ℚ) : ℝ))) (encQuery (1*3) 1 100) acc := by
    rw [hsq]
    norm_num
    norm_num at hcon
    exact hcon
  -- the two instances
  have hyes : lambda1 (xYes N hN1).B ≤ (((xYes N hN1).d : ℚ) : ℝ) := by
    simpa [xYes] using lambda1_Bq_le N hN1
  have hno : F * (((xNo N hN1).d : ℚ) : ℝ) < lambda1 (xNo N hN1).B := by
    have hlam : (1:ℝ) ≤ lambda1 (Bn N) := one_le_lambda1_Bn N hN1
    have hlt : F * (1/(N:ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hNpos]
      exact hNR
    simp only [xNo]
    rw [hdQ]
    linarith
  have hd : (0:ℚ) < (xYes N hN1).d := by
    have : (0:ℚ) < (N:ℚ) := by
      have : (1:ℚ) ≤ (N:ℚ) := by exact_mod_cast hN1
      linarith
    simpa [xYes] using by positivity
  have key1 := hM 3 1 1 (10^7) 100 (1/625) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h320]; norm_num) (by rw [h320]; norm_num) (by rw [h320]; norm_num)
    (by rw [hsq, h320]; norm_num) h2n (xYes N hN1) acc hacc hadv hd (Or.inl hyes)
  have hd' : (0:ℚ) < (xNo N hN1).d := hd
  have key2 := hM 3 1 1 (10^7) 100 (1/625) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h320]; norm_num) (by rw [h320]; norm_num) (by rw [h320]; norm_num)
    (by rw [hsq, h320]; norm_num) h2n (xNo N hN1) acc hacc hadv hd' (Or.inr hno)
  -- the two instances carry the same input string
  have hstr : encParams 3 1 1 (10^7) 100 (1/625) ++ encInst (xYes N hN1)
      = encParams 3 1 1 (10^7) 100 (1/625) ++ encInst (xNo N hN1) := by
    rw [encInst_collision]
  rw [OSolves, hstr] at key1
  rw [OSolves] at key2
  have A1 := key1.2.1 hyes
  have A2 := key2.2.2 hno
  linarith

/-- **Reader C's Theorem 1.2 reading is false.** -/
theorem readerC4_thm_1_2_refuted : ¬ type_of% @ReaderLat4C.reading_thm_1_2 := by
  intro h
  have := readerC4_thm_1_2_forces_no_distinguisher h acc0 acc0_mem
  linarith [adv_lower]

/- No `readerC4_thm_1_2_proved : type_of% @ReaderLat4C.reading_thm_1_2` is given, and none can be:
by `readerC4_thm_1_2_refuted` that type is empty, so neither the zero-work witness the brief asked
for nor any other witness exists. The unformalized input is only the direction of
`readerC4_thm_1_2_forces_no_distinguisher`'s conclusion: its `acc0` (the indicator of the single
query `(a,b) = (0,0)`) has advantage `≥ 2.2·10⁻⁷ > 10⁻⁷`, which is `adv_lower`, proved above. -/

end

end CRef4

#print axioms CRef4.encQ_collision
#print axioms CRef4.encoding_ambiguous
#print axioms CRef4.adv_lower
#print axioms CRef4.readerC4_thm_1_2_forces_no_distinguisher
#print axioms CRef4.readerC4_thm_1_2_refuted
