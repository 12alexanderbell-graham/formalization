import Closure.Bridge2Defs

/-! # A5 paper 2 bridges, writer V4: SIS (both readers) and the reader-B GapSVP defect probe

Run 2026-12-11T0628Z. Statements copied verbatim from `Bridge2Iface.lean`. -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2

/-- V4 helper: the kernel condition of frozen SIS is reader A's/B's divisibility condition. -/
theorem V4_ker {n m q : ℕ} [NeZero q] (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) :
    A *ᵥ (fun j => (z j : ZMod q)) = 0 ↔ ∀ i, (q : ℤ) ∣ ∑ j, (((A i j).val : ℕ) : ℤ) * z j := by
  constructor
  · intro h i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun h i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    push_cast
    simpa [ZMod.natCast_val, ZMod.cast_id] using this
  · intro h
    funext i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (h i)
    simp only [mulVec, dotProduct, Pi.zero_apply]
    push_cast at this
    simpa [ZMod.natCast_val, ZMod.cast_id] using this

/-- V4 helper: the frozen norm bound. -/
theorem V4_norm {m : ℕ} (βsq : ℕ) (z : Fin m → ℤ) :
    (√(((∑ j, z j ^ 2 : ℤ)) : ℝ) ≤ √(βsq : ℝ)) ↔ ∑ j, z j ^ 2 ≤ (βsq : ℤ) := by
  have h0 : (0 : ℝ) ≤ ((∑ j, z j ^ 2 : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [Real.sqrt_le_sqrt_iff (by positivity)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem sis_A {n m q : ℕ} [NeZero q] (βsq : ℕ) (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) :
    (SIS n m q √βsq).IsSolution A z ↔ ReaderLat2A.SISsol n m q βsq (fun i j => zf (A i j)) z := by
  show (z ∈ {z : Fin m → ℤ | √(∑ j, z j ^ 2 : ℤ) ≤ √(βsq : ℝ)} ∧ z ≠ 0 ∧
      A *ᵥ (fun j => (z j : ZMod q)) = 0) ↔ _
  unfold ReaderLat2A.SISsol ReaderLat2A.eucl
  simp only [Set.mem_setOf_eq, V4_ker, zf]
  have : (((∑ j, z j ^ 2 : ℤ)) : ℝ) = ∑ j, ((z j : ℝ)) ^ 2 := by push_cast; rfl
  rw [this]
  tauto

theorem sis_B {n m q : ℕ} [NeZero q] (βsq : ℕ) (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) :
    (SIS n m q √βsq).IsSolution A z ↔ ReaderLat2B.IsSISSol m q βsq n (fun i j => zf (A i j)) z := by
  show (z ∈ {z : Fin m → ℤ | √(∑ j, z j ^ 2 : ℤ) ≤ √(βsq : ℝ)} ∧ z ≠ 0 ∧
      A *ᵥ (fun j => (z j : ZMod q)) = 0) ↔ _
  unfold ReaderLat2B.IsSISSol
  simp only [Set.mem_setOf_eq, V4_ker, V4_norm, zf, Fin.val_mk]
  tauto

/-- V4 helper: every vector of reader B's lattice of the identity has integer coordinates. -/
theorem V4_intCoord {k : ℕ} (x : Fin k → ℝ) (hx : x ∈ ReaderLat2B.latt (1 : Matrix (Fin k) (Fin k) ℚ)) :
    ∀ i, ∃ z : ℤ, x i = z := by
  unfold ReaderLat2B.latt at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    intro i
    by_cases h : i = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
  | zero => intro i; exact ⟨0, by simp⟩
  | add y w _ _ hy hw =>
    intro i
    obtain ⟨a, ha⟩ := hy i
    obtain ⟨b, hb⟩ := hw i
    exact ⟨a + b, by simp [ha, hb]⟩
  | smul c y _ hy =>
    intro i
    obtain ⟨a, ha⟩ := hy i
    exact ⟨c * a, by simp [ha]⟩

/-- V4 helper: `λ₁(ℤ^k) = 1` in reader B's terms (`k ≥ 1`). -/
theorem V4_succMin_one (m : ℕ) :
    ReaderLat2B.succMin (ReaderLat2B.latt (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)) 1 = 1 := by
  set L := ReaderLat2B.latt (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
  -- e₀ ∈ L with norm 1
  set e : Fin (m + 1) → ℝ := fun i => (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) i 0 : ℚ) : ℝ) with he
  have heL : e ∈ L := Submodule.subset_span ⟨0, rfl⟩
  have hen : ReaderLat2B.vnorm e = 1 := by
    unfold ReaderLat2B.vnorm ReaderLat2B.vdot
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [he]
    · intro b _ hb; simp [he, Matrix.one_apply_ne hb]
    · simp
  have he0 : e ≠ 0 := by
    intro h; have := congrFun h 0; simp [he] at this
  have hmem : (1 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ {x : Fin (m + 1) → ℝ | x ∈ L ∧ ReaderLat2B.vnorm x ≤ r})} := by
    refine ⟨zero_le_one, ?_⟩
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have : e ∈ Submodule.span ℝ {x : Fin (m + 1) → ℝ | x ∈ L ∧ ReaderLat2B.vnorm x ≤ 1} :=
      Submodule.subset_span ⟨heL, hen.le⟩
    rw [h0, Submodule.mem_bot] at this
    exact he0 this
  unfold ReaderLat2B.succMin
  apply le_antisymm
  · exact csInf_le ⟨0, fun r hr => hr.1⟩ hmem
  · refine le_csInf ⟨1, hmem⟩ ?_
    rintro r ⟨hr0, hr⟩
    by_contra hlt
    push_neg at hlt
    have hbot : Submodule.span ℝ {x : Fin (m + 1) → ℝ | x ∈ L ∧ ReaderLat2B.vnorm x ≤ r} = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro x ⟨hxL, hxn⟩
      by_contra hx0
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hx0 (funext hall)
      obtain ⟨zi, hzi⟩ := V4_intCoord x hxL i
      have hz : zi ≠ 0 := by rintro rfl; simp at hzi; exact hi hzi
      have h1 : (1 : ℝ) ≤ x i * x i := by
        rw [hzi, ← Int.cast_mul, ← Int.cast_one]
        exact_mod_cast (Int.one_le_abs hz).trans (by nlinarith [abs_mul_abs_self zi, abs_nonneg zi])
      have h2 : x i * x i ≤ ReaderLat2B.vdot x x := by
        unfold ReaderLat2B.vdot
        exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      have h3 : (1 : ℝ) ≤ ReaderLat2B.vnorm x := by
        unfold ReaderLat2B.vnorm
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (h1.trans h2)
      linarith
    rw [hbot, finrank_bot] at hr
    omega

/-- Suspected reader-B defect: its GapSVP circuit must be right with probability `2/3` on gap instances too, where no
answer is right, so for `γ' > 1` and a bit bound admitting the instance `(1, 1/γ')` no circuit satisfies it. -/
theorem gapB_defect (G : ReaderLat2B.GateSet) (m : ℕ) (γ' : ℚ) (hγ : 1 < γ') (b : ℕ)
    (hb : ReaderLat2B.bitLen (ReaderLat2B.matList (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ), γ'⁻¹) ≤ b)
    (D : ReaderLat2B.Circuit) : ¬ ReaderLat2B.IsGapSVPCircuit G m γ' b D := by
  rintro ⟨-, -, -, -, hD⟩
  have hγ0 : (0 : ℚ) < γ' := lt_trans zero_lt_one hγ
  have key := hD 1 γ'⁻¹ (by simp) (inv_pos.mpr hγ0) hb
  rw [V4_succMin_one] at key
  have hγR : (1 : ℝ) < (γ' : ℝ) := by exact_mod_cast hγ
  have hγR0 : (0 : ℝ) < (γ' : ℝ) := by linarith
  have hfalse : ∀ o : List Bool, ¬ ∃ y, o.head? = some y ∧
      ((y = true → (1 : ℝ) ≤ ((γ'⁻¹ : ℚ) : ℝ)) ∧
        (y = false → (γ' : ℝ) * ((γ'⁻¹ : ℚ) : ℝ) < 1)) := by
    rintro o ⟨y, -, h1, h2⟩
    have hinv : ((γ'⁻¹ : ℚ) : ℝ) < 1 := by
      push_cast; exact inv_lt_one_of_one_lt₀ hγR
    have hmul : (γ' : ℝ) * ((γ'⁻¹ : ℚ) : ℝ) = 1 := by
      push_cast; exact mul_inv_cancel₀ hγR0.ne'
    cases y
    · have := h2 rfl; rw [hmul] at this; exact lt_irrefl _ this
    · have := h1 rfl; linarith
  have hzero : D.probWhere G.gates (Finsupp.single ∅ 1)
      (ReaderLat2B.Codec.enc (ReaderLat2B.matList (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ), γ'⁻¹))
      (fun o => ∃ y, o.head? = some y ∧
        ((y = true → (1 : ℝ) ≤ ((γ'⁻¹ : ℚ) : ℝ)) ∧
          (y = false → (γ' : ℝ) * ((γ'⁻¹ : ℚ) : ℝ) < 1))) = 0 := by
    unfold ReaderLat2B.Circuit.probWhere
    exact Finset.sum_eq_zero fun S _ => if_neg (hfalse _)
  rw [hzero] at key
  norm_num at key

end Bridge2

#print axioms Bridge2.sis_A
#print axioms Bridge2.sis_B
#print axioms Bridge2.gapB_defect
