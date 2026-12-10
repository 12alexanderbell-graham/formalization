import Mathlib
import Challenge
import Readings.VPA
import Readings.VPB
import Readings.VPC

/-!
# Helper lemmas for the VP ≠ VNP closure (target A, run 2026-12-10T1228Z)

Circuit algebra for the frozen `Statement.Computes` (monotonicity, ring homomorphisms, joining two circuits;
`computes_mono` and `computes_join` follow Anthropic's `Nc/Final/CClasses.lean`, Apache 2.0), bridges between
the frozen circuits and the three readers' circuits (in both directions), the frozen `perm`/`hc` against the
readers' `PERM`/`HC`, and polynomial bounds.
-/

open MvPolynomial Statement

namespace TargetA.VPVNP

universe u

/-! ## Circuit algebra for the frozen `Computes` -/

section Circ

variable {R : Type u} [CommSemiring R] {V W : Type}

theorem computes_mono {p : MvPolynomial V R} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, a, ha, rfl⟩ := h
  refine ⟨fun k => if k < s then l k else C 0, fun k hk => ?_, a, by omega, if_pos ha⟩
  by_cases h : k < s
  · rcases hl k h with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
    · exact Or.inl ⟨i, by simp only [h, if_true, h1]⟩
    · exact Or.inr (Or.inl ⟨c, by simp only [h, if_true, h1]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simp only [h, if_true, h1, show i < s by omega, show j < s by omega]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simp only [h, if_true, h1, show i < s by omega, show j < s by omega]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp only [h, if_false]⟩)

/-- A ring homomorphism sending variables to variables or constants and constants to constants maps
circuits to circuits of the same size. -/
theorem computes_hom {S : Type u} [CommSemiring S] (φ : MvPolynomial V R →+* MvPolynomial W S)
    (hX : ∀ v, (∃ w, φ (X v) = X w) ∨ ∃ a, φ (X v) = C a) (hC : ∀ a, ∃ b, φ (C a) = C b)
    {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) : Computes (φ p) s := by
  obtain ⟨l, hl, a, ha, rfl⟩ := h
  refine ⟨fun k => φ (l k), fun k hk => ?_, a, ha, rfl⟩
  rcases hl k hk with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
  · rcases hX i with ⟨w, hw⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨w, by simp only [h1, hw]⟩
    · exact Or.inr (Or.inl ⟨b, by simp only [h1, hb]⟩)
  · obtain ⟨b, hb⟩ := hC c
    exact Or.inr (Or.inl ⟨b, by simp only [h1, hb]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp only [h1, map_add]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp only [h1, map_mul]⟩))

theorem computes_rename (f : V → W) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (rename f p) s :=
  computes_hom (rename f).toRingHom (fun v => Or.inl ⟨f v, by simp⟩) (fun a => ⟨a, by simp⟩) h

/-- Substituting variables or zero. -/
theorem computes_bind₁ (ρ : V → MvPolynomial W R) (hρ : ∀ v, (∃ w, ρ v = X w) ∨ ρ v = 0)
    {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) : Computes (bind₁ ρ p) s := by
  refine computes_hom (bind₁ ρ).toRingHom (fun v => ?_) (fun a => ⟨a, by simp⟩) h
  rcases hρ v with ⟨w, hw⟩ | hw
  · exact Or.inl ⟨w, by simp [hw]⟩
  · exact Or.inr ⟨0, by simp [hw]⟩

theorem computes_X (v : V) : Computes (X v : MvPolynomial V R) 1 :=
  ⟨fun _ => X v, fun _ _ => Or.inl ⟨v, rfl⟩, 0, by omega, rfl⟩

theorem computes_C (a : R) : Computes (C a : MvPolynomial V R) 1 :=
  ⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by omega, rfl⟩

/-- Two circuits side by side, and one more gate. -/
theorem computes_join {p q r : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (hr : r = p + q ∨ r = p * q) : Computes r (s + t + 1) := by
  obtain ⟨l, hl, a, ha, rfl⟩ := hp
  obtain ⟨l', hl', b, hb, rfl⟩ := hq
  let L : ℕ → MvPolynomial V R := fun k => if k < s then l k else if k < s + t then l' (k - s) else r
  have L1 : ∀ k < s, L k = l k := fun k hk => if_pos hk
  have L2 : ∀ k < t, L (s + k) = l' k := fun k hk => by
    simp only [L]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have L3 : L (s + t) = r := by
    simp only [L]
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨L, fun k hk => ?_, s + t, by omega, L3⟩
  rcases lt_or_ge k s with h | h
  · rw [L1 k h]
    rcases hl k h with e | e | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [L1 i (by omega), L1 j (by omega), e]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [L1 i (by omega), L1 j (by omega), e]⟩))
  · rcases lt_or_ge k (s + t) with h' | h'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk' : k < t := by omega
      rw [L2 k hk']
      rcases hl' k hk' with e | e | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl ⟨s + i, by omega, s + j, by omega, by
          rw [L2 i (by omega), L2 j (by omega), e]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s + i, by omega, s + j, by omega, by
          rw [L2 i (by omega), L2 j (by omega), e]⟩))
    · obtain rfl : k = s + t := by omega
      rw [L3]
      rcases hr with hr | hr
      · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s + b, by omega, by rw [L1 a ha, L2 b hb, hr]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s + b, by omega, by rw [L1 a ha, L2 b hb, hr]⟩))

end Circ

/-! ## Bridges: readers' circuits ↔ frozen `Computes` -/

section BridgeA

variable {R : Type u} [CommSemiring R] {V : Type}

theorem computes_of_A {f : MvPolynomial V R} {s : ℕ} (h : ReaderVPA.HasCircuitOfSize f s) :
    Computes f s := by
  obtain ⟨g, hg, ⟨i, hi⟩⟩ := h
  refine ⟨fun k => if h : k < s then g ⟨k, h⟩ else 0, fun k hk => ?_, i, i.2, by
    simp only [dif_pos i.2, Fin.eta, hi]⟩
  rcases hg ⟨k, hk⟩ with ⟨j, hj⟩ | ⟨r, hr⟩ | ⟨a, b, ha, hb, h1 | h1⟩
  · exact Or.inl ⟨j, by simp only [dif_pos hk, hj]⟩
  · exact Or.inr (Or.inl ⟨r, by simp only [dif_pos hk, hr]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
      simp only [dif_pos hk, dif_pos a.2, dif_pos b.2, Fin.eta, h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
      simp only [dif_pos hk, dif_pos a.2, dif_pos b.2, Fin.eta, h1]⟩))

theorem A_of_computes {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    ReaderVPA.HasCircuitOfSize f s := by
  obtain ⟨l, hl, a, ha, hfa⟩ := h
  refine ⟨fun i => l i, fun i => ?_, ⟨a, ha⟩, hfa⟩
  rcases hl i i.2 with ⟨j, hj⟩ | ⟨r, hr⟩ | ⟨a, ha, b, hb, h1⟩ | ⟨a, ha, b, hb, h1⟩
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr (Or.inl ⟨r, hr⟩)
  · exact Or.inr (Or.inr ⟨⟨a, lt_trans ha i.2⟩, ⟨b, lt_trans hb i.2⟩, ha, hb, Or.inl h1⟩)
  · exact Or.inr (Or.inr ⟨⟨a, lt_trans ha i.2⟩, ⟨b, lt_trans hb i.2⟩, ha, hb, Or.inr h1⟩)

end BridgeA

section BridgeB

variable {R : Type u} [CommSemiring R] {V : Type}

theorem computes_of_B {L : List (MvPolynomial V R)} {f : MvPolynomial V R}
    (h : ReaderVPB.CircuitFor L f) : Computes f L.length := by
  obtain ⟨hL, hf⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have e : ∀ j (hj : j < L.length), L.getD j 0 = L[j] := fun j hj => List.getD_eq_getElem L 0 hj
  refine ⟨fun k => L.getD k 0, fun k hk => ?_, i, hi, e i hi⟩
  rcases hL ⟨k, hk⟩ with ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨j, j', hj, hj', h1⟩ | ⟨j, j', hj, hj', h1⟩
  · exact Or.inl ⟨x, by beta_reduce; rw [e k hk]; exact hx⟩
  · exact Or.inr (Or.inl ⟨c, by beta_reduce; rw [e k hk]; exact hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, j', hj', by
      beta_reduce; rw [e k hk, e j j.2, e j' j'.2]; exact h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, j', hj', by
      beta_reduce; rw [e k hk, e j j.2, e j' j'.2]; exact h1⟩))

theorem B_of_computes {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    ∃ L : List (MvPolynomial V R), ReaderVPB.CircuitFor L f ∧ L.length = s := by
  obtain ⟨l, hl, a, ha, hfa⟩ := h
  refine ⟨List.ofFn (fun i : Fin s => l i), ⟨fun i => ?_, ?_⟩, List.length_ofFn⟩
  · have hi : (i : ℕ) < s := by simpa using i.2
    have e : ∀ j (hj : j < (List.ofFn (fun i : Fin s => l i)).length),
        (List.ofFn (fun i : Fin s => l i))[j] = l j := fun j hj => by simp
    rw [Fin.getElem_fin, e]
    rcases hl i hi with ⟨j, hj⟩ | ⟨r, hr⟩ | ⟨a, ha, b, hb, h1⟩ | ⟨a, ha, b, hb, h1⟩
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr (Or.inl ⟨r, hr⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨⟨a, by simp; omega⟩, ⟨b, by simp; omega⟩, ha, hb, ?_⟩))
      rw [Fin.getElem_fin, Fin.getElem_fin, e, e]; exact h1
    · refine Or.inr (Or.inr (Or.inr ⟨⟨a, by simp; omega⟩, ⟨b, by simp; omega⟩, ha, hb, ?_⟩))
      rw [Fin.getElem_fin, Fin.getElem_fin, e, e]; exact h1
  · rw [List.mem_ofFn']
    exact ⟨⟨a, ha⟩, hfa⟩

end BridgeB

section BridgeC

variable {R : Type u} [CommRing R] {V : Type}

theorem computes_of_C {gs : List (ReaderVPC.Gate R V)} {f : MvPolynomial V R}
    (h : ReaderVPC.CircuitFor gs f) : Computes f gs.length := by
  obtain ⟨hv, P, hP, k, hk, hPk⟩ := h
  refine ⟨P, fun j hj => ?_, k, hk, hPk⟩
  have h1 := hP j hj
  have h2 := hv j hj
  generalize gs[j] = g at h1 h2
  cases g with
  | var x => exact Or.inl ⟨x, h1⟩
  | const c => exact Or.inr (Or.inl ⟨c, h1⟩)
  | add a b => exact Or.inr (Or.inr (Or.inl ⟨a, h2.1, b, h2.2, h1⟩))
  | mul a b => exact Or.inr (Or.inr (Or.inr ⟨a, h2.1, b, h2.2, h1⟩))

theorem C_of_computes {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    ∃ gs : List (ReaderVPC.Gate R V), ReaderVPC.CircuitFor gs f ∧ gs.length = s := by
  obtain ⟨l, hl, a, ha, hfa⟩ := h
  have : ∀ i : Fin s, ∃ g : ReaderVPC.Gate R V, l i = ReaderVPC.gateVal l g ∧
      ∀ a b : ℕ, (g = .add a b ∨ g = .mul a b) → a < i ∧ b < i := by
    intro i
    rcases hl i i.2 with ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨a, ha, b, hb, h1⟩ | ⟨a, ha, b, hb, h1⟩
    · exact ⟨.var x, hx, fun a b h => by rcases h with h | h <;> cases h⟩
    · exact ⟨.const c, hc, fun a b h => by rcases h with h | h <;> cases h⟩
    · refine ⟨.add a b, h1, fun a' b' h => ?_⟩
      rcases h with h | h <;> cases h
      exact ⟨ha, hb⟩
    · refine ⟨.mul a b, h1, fun a' b' h => ?_⟩
      rcases h with h | h <;> cases h
      exact ⟨ha, hb⟩
  choose G hG1 hG2 using this
  refine ⟨List.ofFn G, ⟨fun j hj => ?_, l, fun j hj => ?_, a, by simpa using ha, hfa⟩, by simp⟩
  · have hj' : j < s := by simpa using hj
    have h2 := hG2 ⟨j, hj'⟩
    simp only [List.getElem_ofFn]
    revert h2
    generalize G ⟨j, _⟩ = g
    cases g with
    | var x => intro _; trivial
    | const c => intro _; trivial
    | add a b => intro h2; exact h2 a b (Or.inl rfl)
    | mul a b => intro h2; exact h2 a b (Or.inr rfl)
  · have hj' : j < s := by simpa using hj
    simp only [List.getElem_ofFn]
    exact hG1 ⟨j, hj'⟩

end BridgeC

/-! ## PERM and HC -/

section PermHC

variable (k : Type u) [CommSemiring k] (m : ℕ)

/-- The frozen `perm` (∏ X (σ i, i)) is literally the readers' `∑ σ, ∏ X (i, σ i)`: reindex by σ⁻¹. -/
theorem perm_eq : Statement.perm k m = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, X (i, σ i) := by
  have h : ∀ σ : Equiv.Perm (Fin m), (∏ i : Fin m, (X (i, σ i) : MvPolynomial (Fin m × Fin m) k)) =
      ∏ i, X ((σ⁻¹ : Equiv.Perm (Fin m)) i, i) := by
    intro σ
    rw [← Equiv.prod_comp σ⁻¹ (fun i => (X (i, σ i) : MvPolynomial (Fin m × Fin m) k))]
    simp
  rw [Finset.sum_congr rfl (fun σ _ => h σ)]
  exact (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))
    (fun τ => ∏ i, (X (τ i, i) : MvPolynomial (Fin m × Fin m) k))).symm

open Classical in
theorem hc_eq : Statement.hc k m = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter
    (fun σ => σ.IsCycleOn (Set.univ : Set (Fin m))), ∏ i : Fin m, X (i, σ i) := by
  unfold Statement.hc
  rfl

theorem isCycleOn_univ_iff (σ : Equiv.Perm (Fin m)) :
    σ.IsCycleOn Set.univ ↔ ∀ x y : Fin m, σ.SameCycle x y := by
  constructor
  · intro h x y
    exact h.2 (Set.mem_univ x) (Set.mem_univ y)
  · intro h
    exact ⟨⟨fun x _ => Set.mem_univ _, fun _ _ _ _ hxy => σ.injective hxy,
      fun y _ => ⟨σ⁻¹ y, Set.mem_univ _, by simp⟩⟩, fun x _ y _ => h x y⟩

open Classical in
theorem hc_eq_C : Statement.hc k m = ∑ σ : Equiv.Perm (Fin m),
    if (∀ x y : Fin m, σ.SameCycle x y) then ∏ i : Fin m, X (i, σ i) else 0 := by
  rw [hc_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ x y : Fin m, σ.SameCycle x y
  · rw [if_pos h, if_pos ((isCycleOn_univ_iff m σ).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((isCycleOn_univ_iff m σ).1 h'))]

end PermHC

/-! ## The bound -/

/-- The bound decreases with `c` for `m ≥ 1`. -/
theorem beyond_anti {c c' : ℝ} (hcc : c' ≤ c) {m s : ℕ} (hm : 1 ≤ m) (h : Beyond c m s) :
    Beyond c' m s := by
  unfold Beyond at *
  refine lt_of_le_of_lt ?_ h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.rpow_le_rpow_of_exponent_le hm'
  have hL : 0 ≤ Real.logb 2 m ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (Real.logb_nonneg (by norm_num) hm') _
  exact mul_le_mul_of_nonneg_right hcc hL

/-! ## Polynomial bounds -/

theorem poly_eval_le (q : Polynomial ℕ) (n : ℕ) : q.eval n ≤ q.eval 1 * (n + 1) ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
    _ ≤ (n + 1) ^ q.natDegree :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem exists_pow_add_bound (A d : ℕ) : ∃ a : ℕ, ∀ n, A * (n + 1) ^ d ≤ n ^ a + a := by
  obtain ⟨T, hT⟩ : ∃ T, T = 3 ^ (A + d) := ⟨_, rfl⟩
  refine ⟨2 * (A + d) + T + 1, fun n => ?_⟩
  have h1 : A * (n + 1) ^ d ≤ (n + 2) ^ (A + d) := by
    have : A ≤ (n + 2) ^ A :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) A)
    calc A * (n + 1) ^ d ≤ (n + 2) ^ A * (n + 2) ^ d :=
          Nat.mul_le_mul this (Nat.pow_le_pow_left (by omega) d)
      _ = (n + 2) ^ (A + d) := by rw [← pow_add]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : (n + 2) ^ (A + d) ≤ T := hT ▸ Nat.pow_le_pow_left (by omega) _
    omega
  · have h2 : (n + 2) ^ (A + d) ≤ n ^ (2 * (A + d)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h3 : n ^ (2 * (A + d)) ≤ n ^ (2 * (A + d) + T + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem pow_add_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) : n ^ a + a ≤ n ^ b + b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · simp [zero_pow hb.ne']; omega
    · simp [zero_pow ha.ne', zero_pow (by omega : b ≠ 0)]; omega
  · have := Nat.pow_le_pow_right hn h; omega

theorem bound_of_poly {b : ℕ → ℕ} (q : Polynomial ℕ) (h : ∀ n, b n ≤ q.eval n) :
    ∃ a, ∀ n, b n ≤ n ^ a + a := by
  obtain ⟨a, ha⟩ := exists_pow_add_bound (q.eval 1) q.natDegree
  exact ⟨a, fun n => (h n).trans ((poly_eval_le q n).trans (ha n))⟩

theorem bound_of_mulpow {b : ℕ → ℕ} (A d : ℕ) (h : ∀ n, b n ≤ A * (n + 1) ^ d) :
    ∃ a, ∀ n, b n ≤ n ^ a + a := by
  obtain ⟨a, ha⟩ := exists_pow_add_bound A d
  exact ⟨a, fun n => (h n).trans (ha n)⟩

theorem eval_powadd (a n : ℕ) : (Polynomial.X ^ a + Polynomial.C a : Polynomial ℕ).eval n = n ^ a + a := by
  simp

theorem powadd_le_mulpow (a n : ℕ) : n ^ a + a ≤ (a + 1) * (n + 1) ^ a := by
  have h1 : n ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  have h2 : 1 ≤ (n + 1) ^ a := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-! ## Pulling a renamed polynomial back -/

section Pull

variable {R : Type u} [CommSemiring R] {V : Type}

open Classical in
/-- Left inverse of an injective `ι : V → ℕ` at the level of variables: `ι v ↦ X v`, others `↦ 0`. -/
noncomputable def pull (ι : V → ℕ) (j : ℕ) : MvPolynomial V R :=
  if h : ∃ v, ι v = j then X h.choose else 0

theorem pull_cases (ι : V → ℕ) (j : ℕ) :
    (∃ v, (pull ι j : MvPolynomial V R) = X v) ∨ (pull ι j : MvPolynomial V R) = 0 := by
  unfold pull
  split_ifs with h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem pull_apply {ι : V → ℕ} (hι : Function.Injective ι) (v : V) :
    (pull ι (ι v) : MvPolynomial V R) = X v := by
  have h : ∃ w, ι w = ι v := ⟨v, rfl⟩
  unfold pull
  rw [dif_pos h, hι h.choose_spec]

theorem bind₁_pull_rename {ι : V → ℕ} (hι : Function.Injective ι) (p : MvPolynomial V R) :
    bind₁ (pull ι) (rename ι p) = p := by
  rw [bind₁_rename]
  have : (pull ι ∘ ι : V → MvPolynomial V R) = X := funext fun v => pull_apply hι v
  rw [this, bind₁_X_left, AlgHom.id_apply]

theorem computes_pull {ι : V → ℕ} (hι : Function.Injective ι) {p : MvPolynomial V R} {s : ℕ}
    (h : Computes (rename ι p) s) : Computes p s := by
  have := computes_bind₁ (pull ι) (pull_cases ι) h
  rwa [bind₁_pull_rename hι] at this

/-- `0` or a monomial with coefficient `1`. -/
def IsMon {W : Type} (x : MvPolynomial W R) : Prop := x = 0 ∨ ∃ e, x = monomial e (1 : R)

theorem isMon_mul {W : Type} {x y : MvPolynomial W R} (hx : IsMon x) (hy : IsMon y) : IsMon (x * y) := by
  rcases hx with rfl | ⟨e, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hy with rfl | ⟨e', rfl⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨e + e', by rw [monomial_mul, one_mul]⟩

theorem isMon_pow {W : Type} {x : MvPolynomial W R} (hx : IsMon x) (n : ℕ) : IsMon (x ^ n) := by
  induction n with
  | zero => exact Or.inr ⟨0, by rw [pow_zero]; rfl⟩
  | succ n ih => rw [pow_succ]; exact isMon_mul ih hx

/-- Substituting variables or zero keeps all coefficients in an additive submonoid. -/
theorem coeff_bind₁_mem {W : Type} (S : AddSubmonoid R) (ρ : W → MvPolynomial V R)
    (hρ : ∀ w, (∃ v, ρ w = X v) ∨ ρ w = 0) (p : MvPolynomial W R) (hp : ∀ d, coeff d p ∈ S) (d : V →₀ ℕ) :
    coeff d (bind₁ ρ p) ∈ S := by
  classical
  conv => enter [2, 2, 2]; rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine sum_mem fun e _ => ?_
  rw [bind₁_monomial]
  have hm : IsMon (∏ i ∈ e.support, ρ i ^ e i) := by
    refine Finset.prod_induction _ IsMon (fun a b ha hb => isMon_mul ha hb) (Or.inr ⟨0, rfl⟩) ?_
    intro i _
    refine isMon_pow ?_ _
    rcases hρ i with ⟨v, hv⟩ | hv
    · exact Or.inr ⟨Finsupp.single v 1, by rw [hv]; rfl⟩
    · exact Or.inl hv
  rcases hm with h | ⟨e', h⟩
  · rw [h, mul_zero, coeff_zero]; exact zero_mem S
  · rw [h, C_mul_monomial, mul_one, coeff_monomial]
    split_ifs
    · exact hp e
    · exact zero_mem S

theorem totalDegree_rename_inj {W : Type} {f : V → W} (hf : Function.Injective f) (p : MvPolynomial V R) :
    (rename f p).totalDegree = p.totalDegree := by
  classical
  unfold totalDegree
  rw [support_rename_of_injective hf, Finset.sup_image]
  congr 1
  funext s
  simp only [Function.comp_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end Pull

/-! ## Approximation -/

section Approx

variable {k : Type u} [Field k] {V : Type}

/-- A Laurent series with zero coefficients at all exponents `≤ 0` (i.e. in `ε k[[ε]]`). -/
def Pos (x : LaurentSeries k) : Prop := ∀ i : ℤ, i ≤ 0 → x.coeff i = 0

def posSub (k : Type u) [Field k] : AddSubmonoid (LaurentSeries k) where
  carrier := {x | Pos x}
  zero_mem' := fun i _ => HahnSeries.coeff_zero
  add_mem' := fun {a b} ha hb i hi => by
    rw [HahnSeries.coeff_add, ha i hi, hb i hi, add_zero]

theorem coeff_algebraMap (a : k) (i : ℤ) :
    (algebraMap k (LaurentSeries k) a).coeff i = if i = 0 then a else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.coeff_coe]
  rcases lt_trichotomy i 0 with h | rfl | h
  · simp [h, h.ne]
  · simp
  · have h1 : i.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h.ne'
    simp [h.ne', not_lt.mpr h.le, h1, PowerSeries.coeff_C]

/-- The frozen coefficientwise approximation condition, in terms of `q - f`. -/
theorem apx_iff {q : MvPolynomial V (LaurentSeries k)} {f : MvPolynomial V k} :
    (∀ (d : V →₀ ℕ) (i : ℤ), i ≤ 0 → (coeff d q).coeff i = if i = 0 then coeff d f else 0) ↔
    ∀ d, Pos (coeff d (q - map (algebraMap k (LaurentSeries k)) f)) := by
  refine forall_congr' fun d => forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [coeff_sub, coeff_map, HahnSeries.coeff_sub, coeff_algebraMap, sub_eq_zero]

theorem pos_eps_mul {x : LaurentSeries k} (hx : ∀ i : ℤ, i < 0 → x.coeff i = 0) :
    Pos (HahnSeries.single (1 : ℤ) (1 : k) * x) := by
  intro i hi
  rw [HahnSeries.coeff_single_mul, one_mul]
  exact hx _ (by omega)

theorem apx_of_eq {q : MvPolynomial V (LaurentSeries k)} {f : MvPolynomial V k}
    {g : MvPolynomial V (LaurentSeries k)} (hg : ∀ d (i : ℤ), i < 0 → (coeff d g).coeff i = 0)
    (hq : q = map (algebraMap k (LaurentSeries k)) f + C (HahnSeries.single (1 : ℤ) (1 : k)) * g) :
    ∀ (d : V →₀ ℕ) (i : ℤ), i ≤ 0 → (coeff d q).coeff i = if i = 0 then coeff d f else 0 := by
  rw [apx_iff]
  intro d
  rw [hq, add_sub_cancel_left, coeff_C_mul]
  exact pos_eps_mul (hg d)

theorem neg_coeff_of_range {x : LaurentSeries k} (hx : x ∈ Set.range (HahnSeries.ofPowerSeries ℤ k))
    (i : ℤ) (hi : i < 0) : x.coeff i = 0 := by
  obtain ⟨p, rfl⟩ := hx
  rw [PowerSeries.coeff_coe, if_pos hi]

/-- Pull an approximation of a renamed polynomial back. -/
theorem approximates_pull {ι : V → ℕ} (hι : Function.Injective ι) {f₀ : MvPolynomial V k} {s : ℕ}
    (h : Approximates (rename ι f₀) s) : Approximates f₀ s := by
  obtain ⟨q, hq, hc⟩ := h
  refine ⟨bind₁ (pull ι) q, computes_bind₁ (pull ι) (pull_cases ι) hq, ?_⟩
  rw [apx_iff] at hc ⊢
  have e : bind₁ (pull ι) q - map (algebraMap k (LaurentSeries k)) f₀ =
      bind₁ (pull ι) (q - map (algebraMap k (LaurentSeries k)) (rename ι f₀)) := by
    rw [map_sub, map_rename, bind₁_pull_rename hι]
  intro d
  rw [e]
  exact coeff_bind₁_mem (posSub k) (pull ι) (pull_cases ι) _ hc d

end Approx

/-! ## Readers' approximating circuits → frozen `Approximates` -/

section ApproxBridge

variable {k : Type u} [Field k] {V : Type}

theorem approx_mono {f : MvPolynomial V k} {s t : ℕ} (h : Approximates f s) (hst : s ≤ t) :
    Approximates f t := by
  obtain ⟨q, hq, hc⟩ := h
  exact ⟨q, computes_mono hq hst, hc⟩

theorem approx_of_A {s : ℕ} {g : Fin s → MvPolynomial V (LaurentSeries k)} {f : MvPolynomial V k}
    (hg : ReaderVPA.IsCircuit g) (h : ReaderVPA.Approximates g f) : Approximates f s := by
  obtain ⟨i, hi⟩ := h
  refine ⟨g i, computes_of_A ⟨g, hg, i, rfl⟩, fun d j hj => ?_⟩
  by_cases h0 : j = 0
  · subst h0
    rw [if_pos rfl]
    exact (hi d).2
  · rw [if_neg h0]
    exact (hi d).1 j (lt_of_le_of_ne hj h0)

theorem approx_of_B {L : List (MvPolynomial V (LaurentSeries k))} {f : MvPolynomial V k}
    (h : ReaderVPB.ApproxCircuitFor k L f) : Approximates f L.length := by
  obtain ⟨hL, P, hP, g, hg, hPg⟩ := h
  exact ⟨P, computes_of_B ⟨hL, hP⟩, apx_of_eq (fun d i hi => neg_coeff_of_range (hg d) i hi) hPg⟩

theorem approx_of_C {gs : List (ReaderVPC.Gate (LaurentSeries k) V)} {f : MvPolynomial V k}
    (h : ReaderVPC.ApproxCircuitFor gs f) : Approximates f gs.length := by
  obtain ⟨g, hg, hc⟩ := h
  exact ⟨_, computes_of_C hc, apx_of_eq hg rfl⟩

end ApproxBridge

/-! ## Padding circuits (reader C's VNP sums over exactly `r.eval n` bits) -/

section Pad

variable {R : Type u} [CommRing R] {V : Type}

theorem computes_one_sub (y : V) : Computes (1 - X y : MvPolynomial V R) 5 := by
  have h1 : Computes (C (-1) * X y : MvPolynomial V R) 3 :=
    computes_join (computes_C _) (computes_X y) (Or.inr rfl)
  have h2 := computes_join (computes_C (1 : R)) h1 (Or.inl rfl)
  rw [map_one, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at h2
  exact h2

theorem computes_prod_one_sub {ι : Type} (A : Finset ι) (y : ι → V) :
    Computes (∏ i ∈ A, (1 - X (y i)) : MvPolynomial V R) (A.card * 6 + 1) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have := computes_C (V := V) (1 : R)
    rw [map_one] at this
    simpa using this
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact computes_mono (computes_join (computes_one_sub (R := R) (y i)) ih (Or.inr rfl)) (by omega)

theorem totalDegree_prod_one_sub [Nontrivial R] {ι : Type} (A : Finset ι) (y : ι → V) :
    (∏ i ∈ A, (1 - X (y i)) : MvPolynomial V R).totalDegree ≤ A.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have : ∀ i ∈ A, (1 - X (y i) : MvPolynomial V R).totalDegree ≤ 1 := by
    intro i _
    refine (totalDegree_sub _ _).trans ?_
    simp [totalDegree_X]
  calc ∑ i ∈ A, (1 - X (y i) : MvPolynomial V R).totalDegree ≤ ∑ _i ∈ A, 1 := Finset.sum_le_sum this
    _ = A.card := by simp

theorem vars_prod_one_sub [Nontrivial R] {ι : Type} (A : Finset ι) (y : ι → V) (i : V)
    (hi : i ∈ (∏ j ∈ A, (1 - X (y j)) : MvPolynomial V R).vars) : ∃ j ∈ A, i = y j := by
  classical
  have := vars_prod (s := A) (fun j => (1 - X (y j) : MvPolynomial V R)) hi
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, hj, hij⟩ := this
  have := vars_sub_subset (1 : MvPolynomial V R) hij
  rw [vars_one, vars_X, Finset.empty_union, Finset.mem_singleton] at this
  exact ⟨j, hj, this⟩

end Pad

/-! ## Transport of frozen families to the readers' families `ℕ → MvPolynomial ℕ k` -/

section Transport

variable {k : Type u} [Field k]

/-- The variables of a frozen family, numbered `0, …, card - 1`. -/
noncomputable def idx (f : Family k) (n : ℕ) (v : f.vars n) : ℕ := (Fintype.equivFin (f.vars n) v : ℕ)

theorem idx_inj (f : Family k) (n : ℕ) : Function.Injective (idx f n) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

theorem idx_lt (f : Family k) (n : ℕ) (v : f.vars n) : idx f n v < Fintype.card (f.vars n) :=
  (Fintype.equivFin _ v).2

/-- The transported family. -/
noncomputable def tr (f : Family k) : ℕ → MvPolynomial ℕ k := fun n => rename (idx f n) (f.poly n)

theorem vars_tr_lt (f : Family k) (n i : ℕ) (hi : i ∈ (tr f n).vars) : i < Fintype.card (f.vars n) := by
  classical
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
  exact idx_lt f n v

theorem vnp_data {f : Family k} (hf : f ∈ VNP k) :
    ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) k) (a : ℕ),
      (∀ n, Fintype.card (f.vars n) + r n ≤ n ^ a + a ∧ (g n).totalDegree ≤ n ^ a + a ∧
        Computes (g n) (n ^ a + a)) ∧
      ∀ n, tr f n = ∑ e : Fin (r n) → Bool,
        bind₁ (Sum.elim (fun v => X (idx f n v)) (fun i => if e i then 1 else 0)) (g n) := by
  obtain ⟨r, g, ⟨a, ha⟩, hsum⟩ := hf
  refine ⟨r, g, a, fun n => ?_, fun n => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ha n
    have h1' : Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ a + a := h1
    refine ⟨?_, h2, h3⟩
    simpa using h1'
  · unfold tr
    rw [hsum n, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aeval_eq_bind₁, rename_bind₁]
    congr 1
    congr 1
    funext x
    cases x with
    | inl v => simp [idx]
    | inr i =>
      simp only [Sum.elim_inr]
      split_ifs <;> simp

theorem vp_of_tr {f : Family k} (hf : f ∈ VNP k) (a₁ a₂ : ℕ)
    (hdeg : ∀ n, (tr f n).totalDegree ≤ n ^ a₁ + a₁) (hc : ∀ n, Computes (tr f n) (n ^ a₂ + a₂)) :
    f ∈ VP k := by
  obtain ⟨r, g, a, hb, -⟩ := vnp_data hf
  refine ⟨max a (max a₁ a₂), fun n => ⟨?_, ?_, ?_⟩⟩
  · have := (hb n).1
    have := pow_add_mono (le_max_left a (max a₁ a₂)) n
    omega
  · rw [← totalDegree_rename_inj (idx_inj f n)]
    exact (hdeg n).trans (pow_add_mono (by omega) n)
  · exact computes_pull (idx_inj f n) (computes_mono (hc n) (pow_add_mono (by omega) n))

theorem vpbar_of_tr {f : Family k} (hf : f ∈ VNP k) (a₁ a₂ : ℕ)
    (hdeg : ∀ n, (tr f n).totalDegree ≤ n ^ a₁ + a₁) (hc : ∀ n, Approximates (tr f n) (n ^ a₂ + a₂)) :
    f ∈ VPBar k := by
  obtain ⟨r, g, a, hb, -⟩ := vnp_data hf
  refine ⟨max a (max a₁ a₂), fun n => ⟨?_, ?_, ?_⟩⟩
  · have := (hb n).1
    have := pow_add_mono (le_max_left a (max a₁ a₂)) n
    omega
  · rw [← totalDegree_rename_inj (idx_inj f n)]
    exact (hdeg n).trans (pow_add_mono (by omega) n)
  · exact approximates_pull (idx_inj f n) (approx_mono (hc n) (pow_add_mono (by omega) n))

/-! ### Reader A -/

theorem substE_add {N r : ℕ} (e : Fin r → Fin 2) (j : Fin r) :
    (ReaderVPA.substE N r e (N + j) : MvPolynomial ℕ k) = ((e j : ℕ) : MvPolynomial ℕ k) := by
  unfold ReaderVPA.substE
  rw [if_neg (by omega), dif_pos (by simp)]
  simp only [Nat.add_sub_cancel_left, Fin.eta]

theorem A_sum {V : Type} {N r : ℕ} (ι : V → ℕ) (hι : ∀ v, ι v < N) (g : MvPolynomial (V ⊕ Fin r) k) :
    ∑ e : Fin r → Bool, bind₁ (Sum.elim (fun v => X (ι v)) (fun i => if e i then 1 else 0)) g =
    ∑ e : Fin r → Fin 2, bind₁ (ReaderVPA.substE N r e) (rename (Sum.elim ι (fun j : Fin r => N + j)) g) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm) _ _ (fun e => ?_)
  rw [bind₁_rename]
  congr 1
  congr 1
  funext x
  cases x with
  | inl v => simp [ReaderVPA.substE, hι v]
  | inr j =>
    simp only [Function.comp_apply, Sum.elim_inr]
    rw [substE_add]
    have hb : ((((Equiv.refl (Fin r)).arrowCongr finTwoEquiv.symm) e j : Fin 2) : ℕ) =
        if e j then 1 else 0 := by
      simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
      cases e j <;> decide
    rw [hb]
    split_ifs <;> simp

theorem A_vnp_of_frozen {f : Family k} (hf : f ∈ VNP k) : tr f ∈ ReaderVPA.VNP k := by
  classical
  obtain ⟨r, g, a, hb, hsum⟩ := vnp_data hf
  refine ⟨fun n => rename (Sum.elim (idx f n) (fun j : Fin (r n) => Fintype.card (f.vars n) + j)) (g n),
    ⟨⟨fun n => n ^ a + a, ⟨Polynomial.X ^ a + Polynomial.C a, fun n => (eval_powadd a n).ge⟩, fun n => ?_⟩,
     ⟨Polynomial.X ^ a + Polynomial.C a, fun n => ?_⟩,
     ⟨fun n => n ^ a + a, ⟨Polynomial.X ^ a + Polynomial.C a, fun n => (eval_powadd a n).ge⟩,
      fun n => A_of_computes (computes_rename _ (hb n).2.2)⟩⟩,
    fun n => Fintype.card (f.vars n), r, ⟨Polynomial.X ^ a + Polynomial.C a, fun n => ?_⟩, fun n => ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    have := (hb n).1
    rw [Finset.mem_range]
    cases x with
    | inl v => have := idx_lt f n v; simp; omega
    | inr j => have := j.2; simp; omega
  · rw [eval_powadd]
    exact (totalDegree_rename_le _ _).trans (hb n).2.1
  · rw [eval_powadd]
    have := (hb n).1
    omega
  · rw [hsum n]
    exact A_sum (idx f n) (idx_lt f n) (g n)

theorem A_vp_sub_vnp (k : Type u) [Field k] : ReaderVPA.VP k ⊆ ReaderVPA.VNP k := by
  intro f hf
  obtain ⟨⟨v, _, hv⟩, _, _⟩ := id hf
  refine ⟨f, hf, v, fun _ => 0, ⟨0, fun n => Nat.zero_le _⟩, fun n => ?_⟩
  rw [Fintype.sum_unique]
  symm
  refine hom_congr_vars (f₁ := (bind₁ (ReaderVPA.substE (v n) 0 default)).toRingHom)
    (f₂ := RingHom.id _) ?_ (fun i hi _ => ?_) rfl
  · ext a
    simp
  · have := Finset.mem_range.1 (hv n hi)
    simp [ReaderVPA.substE, this]

theorem A_vp_tr {f : Family k} (hf : f ∈ VNP k) (h : tr f ∈ ReaderVPA.VP k) : f ∈ VP k := by
  obtain ⟨_, ⟨q₁, hq₁⟩, ⟨s, ⟨q₂, hq₂⟩, hs⟩⟩ := h
  obtain ⟨a₁, ha₁⟩ := bound_of_poly q₁ hq₁
  obtain ⟨a₂, ha₂⟩ := bound_of_poly q₂ hq₂
  exact vp_of_tr hf a₁ a₂ ha₁ (fun n => computes_mono (computes_of_A (hs n)) (ha₂ n))

theorem A_vpbar_tr {f : Family k} (hf : f ∈ VNP k) (h : tr f ∈ ReaderVPA.VPbar k) : f ∈ VPBar k := by
  obtain ⟨_, ⟨q₁, hq₁⟩, ⟨s, ⟨q₂, hq₂⟩, hs⟩⟩ := h
  obtain ⟨a₁, ha₁⟩ := bound_of_poly q₁ hq₁
  obtain ⟨a₂, ha₂⟩ := bound_of_poly q₂ hq₂
  refine vpbar_of_tr hf a₁ a₂ ha₁ (fun n => ?_)
  obtain ⟨g, hg, hap⟩ := hs n
  exact approx_mono (approx_of_A hg hap) (ha₂ n)

/-! ### Reader B -/

theorem B_sum {V : Type} {r : ℕ} (ι : V → ℕ) (g : MvPolynomial (V ⊕ Fin r) k) :
    ∑ e : Fin r → Bool, bind₁ (Sum.elim (fun v => X (ι v)) (fun i => if e i then 1 else 0)) g =
    ∑ e : Fin r → Bool, bind₁ (ReaderVPB.subst r e) (rename (Sum.map ι Fin.val) g) := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [bind₁_rename]
  congr 1
  congr 1
  funext x
  cases x with
  | inl v => rfl
  | inr j =>
    simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, ReaderVPB.subst, dif_pos j.2, Fin.eta]
    split_ifs <;> simp

theorem B_card_vars_rename {V W : Type} (f : V → W) (p : MvPolynomial V k) :
    (rename f p).vars.card ≤ p.vars.card := by
  classical
  exact (Finset.card_le_card (vars_rename f p)).trans Finset.card_image_le

theorem B_vnp_of_frozen {f : Family k} (hf : f ∈ VNP k) : tr f ∈ ReaderVPB.VNP k := by
  classical
  obtain ⟨r, g, a, hb, hsum⟩ := vnp_data hf
  refine ⟨r, fun n => rename (Sum.map (idx f n) Fin.val) (g n), ⟨a + 1, a, fun n => ?_⟩,
    ⟨⟨a + 1, a, fun n => ?_⟩, ⟨a + 1, a, fun n => ?_⟩, ⟨a + 1, a, fun n => ?_⟩⟩, fun n => ?_⟩
  · have := (hb n).1
    have := powadd_le_mulpow a n
    omega
  · refine (B_card_vars_rename _ _).trans ((Finset.card_le_univ _).trans ?_)
    have := (hb n).1
    have := powadd_le_mulpow a n
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · exact (totalDegree_rename_le _ _).trans ((hb n).2.1.trans (powadd_le_mulpow a n))
  · obtain ⟨L, hL, hlen⟩ := B_of_computes (computes_rename (Sum.map (idx f n) Fin.val) (hb n).2.2)
    exact ⟨L, hL, hlen ▸ powadd_le_mulpow a n⟩
  · rw [hsum n]
    exact B_sum (idx f n) (g n)

theorem B_vp_sub_vnp (k : Type u) [Field k] : ReaderVPB.VP k ⊆ ReaderVPB.VNP k := by
  intro f hf
  obtain ⟨⟨A₁, d₁, h₁⟩, ⟨A₂, d₂, h₂⟩, ⟨A₃, d₃, h₃⟩⟩ := hf
  refine ⟨fun _ => 0, fun n => rename Sum.inl (f n), ⟨0, 0, fun n => Nat.zero_le _⟩,
    ⟨⟨A₁, d₁, fun n => (B_card_vars_rename _ _).trans (h₁ n)⟩,
     ⟨A₂, d₂, fun n => (totalDegree_rename_le _ _).trans (h₂ n)⟩, ⟨A₃, d₃, fun n => ?_⟩⟩, fun n => ?_⟩
  · obtain ⟨L, hL, hlen⟩ := h₃ n
    obtain ⟨L', hL', hlen'⟩ := B_of_computes (computes_rename (Sum.inl : ℕ → ℕ ⊕ ℕ) (computes_of_B hL))
    exact ⟨L', hL', hlen' ▸ hlen⟩
  · beta_reduce
    rw [Fintype.sum_unique, bind₁_rename]
    show f n = bind₁ (X : ℕ → MvPolynomial ℕ k) (f n)
    rw [bind₁_X_left, AlgHom.id_apply]

theorem B_vp_tr {f : Family k} (hf : f ∈ VNP k) (h : tr f ∈ ReaderVPB.VP k) : f ∈ VP k := by
  obtain ⟨_, ⟨A₁, d₁, h₁⟩, ⟨A₂, d₂, h₂⟩⟩ := h
  obtain ⟨a₁, ha₁⟩ := bound_of_mulpow A₁ d₁ h₁
  obtain ⟨a₂, ha₂⟩ := exists_pow_add_bound A₂ d₂
  refine vp_of_tr hf a₁ a₂ ha₁ (fun n => ?_)
  obtain ⟨L, hL, hlen⟩ := h₂ n
  exact computes_mono (computes_of_B hL) (hlen.trans (ha₂ n))

theorem B_vpbar_tr {f : Family k} (hf : f ∈ VNP k) (h : tr f ∈ ReaderVPB.VPbar k) : f ∈ VPBar k := by
  obtain ⟨_, ⟨A₁, d₁, h₁⟩, ⟨A₂, d₂, h₂⟩⟩ := h
  obtain ⟨a₁, ha₁⟩ := bound_of_mulpow A₁ d₁ h₁
  obtain ⟨a₂, ha₂⟩ := exists_pow_add_bound A₂ d₂
  refine vpbar_of_tr hf a₁ a₂ ha₁ (fun n => ?_)
  obtain ⟨L, hL, hlen⟩ := h₂ n
  exact approx_mono (approx_of_B hL) (hlen.trans (ha₂ n))

/-! ### Reader C -/

theorem substEps_lt {Nx r i : ℕ} (e : Fin r → Bool) (h : i < Nx) :
    (ReaderVPC.substEps Nx r e i : MvPolynomial ℕ k) = X i := by
  unfold ReaderVPC.substEps
  rw [if_pos h]

theorem substEps_add {Nx r j : ℕ} (hj : j < r) (e : Fin r → Bool) :
    (ReaderVPC.substEps Nx r e (Nx + j) : MvPolynomial ℕ k) = C (if e ⟨j, hj⟩ then 1 else 0) := by
  unfold ReaderVPC.substEps
  rw [if_neg (by omega), dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- Reader C's VNP polynomial: the frozen `g`, renamed, times `∏ (1 - y_j)` over the padding bits. -/
noncomputable def padG {V : Type} {r : ℕ} (M : ℕ) (ι : V → ℕ) (g : MvPolynomial (V ⊕ Fin r) k) :
    MvPolynomial ℕ k :=
  rename (Sum.elim ι (fun j : Fin r => M + j)) g * ∏ j ∈ Finset.Ico r M, (1 - X (M + j))

theorem padG_vars {V : Type} {r M : ℕ} (hrM : r ≤ M) (ι : V → ℕ) (hι : ∀ v, ι v < M)
    (g : MvPolynomial (V ⊕ Fin r) k) : ∀ i ∈ (padG M ι g).vars, i < M + M := by
  classical
  intro i hi
  rcases Finset.mem_union.1 (vars_mul _ _ hi) with h | h
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ h)
    cases x with
    | inl v => have := hι v; simp; omega
    | inr j => have := j.2; simp; omega
  · obtain ⟨j, hj, rfl⟩ := vars_prod_one_sub _ _ i h
    have := Finset.mem_Ico.1 hj
    omega

theorem padG_deg {V : Type} {r M : ℕ} (ι : V → ℕ) (g : MvPolynomial (V ⊕ Fin r) k)
    (hdeg : g.totalDegree ≤ M) : (padG M ι g).totalDegree ≤ M + M := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans hdeg)
    ((totalDegree_prod_one_sub _ _).trans ?_))
  simp

theorem padG_computes {V : Type} {r M : ℕ} (ι : V → ℕ) (g : MvPolynomial (V ⊕ Fin r) k)
    (hg : Computes g M) : Computes (padG M ι g) (7 * M + 2) := by
  refine computes_mono (computes_join (computes_rename _ hg) (computes_prod_one_sub _ _) (Or.inr rfl)) ?_
  simp
  omega

theorem C_sum {V : Type} {r M : ℕ} (hrM : r ≤ M) (ι : V → ℕ) (hι : ∀ v, ι v < M)
    (g : MvPolynomial (V ⊕ Fin r) k) :
    ∑ e : Fin r → Bool, bind₁ (Sum.elim (fun v => X (ι v)) (fun i => if e i then 1 else 0)) g =
    ∑ e : Fin M → Bool, aeval (ReaderVPC.substEps M M e) (padG M ι g) := by
  classical
  let ext : (Fin r → Bool) → (Fin M → Bool) := fun e' j => if h : (j : ℕ) < r then e' ⟨j, h⟩ else false
  have ext_inj : Function.Injective ext := by
    intro e₁ e₂ h
    funext j
    have := congrFun h ⟨j, lt_of_lt_of_le j.2 hrM⟩
    simpa [ext, j.2] using this
  have hterm : ∀ e : Fin M → Bool, aeval (ReaderVPC.substEps M M e) (padG M ι g) =
      bind₁ (ReaderVPC.substEps M M e ∘ Sum.elim ι (fun j : Fin r => M + j)) g *
        ∏ j ∈ Finset.Ico r M, (1 - ReaderVPC.substEps M M e (M + j)) := by
    intro e
    rw [padG, aeval_eq_bind₁, map_mul, bind₁_rename, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, bind₁_X_right]
  have hzero : ∀ e ∈ (Finset.univ : Finset (Fin M → Bool)), e ∉ Finset.univ.image ext →
      aeval (ReaderVPC.substEps (k := k) M M e) (padG M ι g) = 0 := by
    intro e _ he
    rw [hterm]
    have : ∃ j ∈ Finset.Ico r M, ∃ h : j < M, e ⟨j, h⟩ = true := by
      by_contra hne
      push Not at hne
      apply he
      refine Finset.mem_image.2 ⟨fun i => e ⟨i, lt_of_lt_of_le i.2 hrM⟩, Finset.mem_univ _, ?_⟩
      funext j
      simp only [ext]
      split_ifs with h
      · rfl
      · have := hne j (Finset.mem_Ico.2 ⟨not_lt.1 h, j.2⟩) j.2
        simp only [Fin.eta, ne_eq, Bool.not_eq_true] at this
        exact this.symm
    obtain ⟨j, hj, hjM, hej⟩ := this
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hj ?_)
    rw [substEps_add hjM, hej]
    simp
  have hval : ∀ e' : Fin r → Bool, aeval (ReaderVPC.substEps (k := k) M M (ext e')) (padG M ι g) =
      bind₁ (Sum.elim (fun v => X (ι v)) (fun i => if e' i then 1 else 0)) g := by
    intro e'
    rw [hterm]
    have hp : ∏ j ∈ Finset.Ico r M, (1 - ReaderVPC.substEps M M (ext e') (M + j) : MvPolynomial ℕ k) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      obtain ⟨hrj, hjM⟩ := Finset.mem_Ico.1 hj
      rw [substEps_add hjM]
      simp [ext, not_lt.2 hrj]
    rw [hp, mul_one]
    congr 1
    congr 1
    funext x
    cases x with
    | inl v => exact substEps_lt _ (hι v)
    | inr j =>
      simp only [Function.comp_apply, Sum.elim_inr]
      rw [substEps_add (lt_of_lt_of_le j.2 hrM)]
      simp only [ext, dif_pos j.2, Fin.eta]
      split_ifs <;> simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ext)) hzero,
    Finset.sum_image (fun x _ y _ h => ext_inj h)]
  exact Finset.sum_congr rfl fun e' _ => (hval e').symm

theorem C_vnp_of_frozen {f : Family k} (hf : f ∈ VNP k) : ReaderVPC.InVNP (tr f) := by
  classical
  obtain ⟨r, g, a, hb, hsum⟩ := vnp_data hf
  have hN : ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a := fun n => by have := (hb n).1; omega
  have hr : ∀ n, r n ≤ n ^ a + a := fun n => by have := (hb n).1; omega
  have hι : ∀ n v, idx f n v < n ^ a + a := fun n v => lt_of_lt_of_le (idx_lt f n v) (hN n)
  refine ⟨Polynomial.X ^ a + Polynomial.C a, Polynomial.X ^ a + Polynomial.C a,
    fun n => padG (n ^ a + a) (idx f n) (g n),
    ⟨⟨2 * (Polynomial.X ^ a + Polynomial.C a), fun n => ?_⟩,
     ⟨2 * (Polynomial.X ^ a + Polynomial.C a), fun n => ?_⟩,
     ⟨7 * (Polynomial.X ^ a + Polynomial.C a) + 2, fun n => ?_⟩⟩, fun n i hi => ?_, fun n i hi => ?_,
    fun n => ?_⟩
  · refine (Finset.card_le_card (fun i hi => Finset.mem_range.2
      (padG_vars (hr n) (idx f n) (hι n) (g n) i hi))).trans ?_
    simp
    omega
  · refine (padG_deg (idx f n) (g n) (hb n).2.1).trans ?_
    simp
    omega
  · obtain ⟨gs, hgs, hlen⟩ := C_of_computes (padG_computes (idx f n) (g n) (hb n).2.2)
    refine ⟨gs, hgs, ?_⟩
    simp [hlen]
  · rw [eval_powadd]
    exact lt_of_lt_of_le (vars_tr_lt f n i hi) (hN n)
  · rw [eval_powadd]
    exact padG_vars (hr n) (idx f n) (hι n) (g n) i hi
  · rw [eval_powadd, hsum n]
    exact C_sum (hr n) (idx f n) (hι n) (g n)

theorem C_vp_tr {f : Family k} (hf : f ∈ VNP k) (h : ReaderVPC.InVP (tr f)) : f ∈ VP k := by
  obtain ⟨_, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := h
  obtain ⟨a₁, ha₁⟩ := bound_of_poly q₁ hq₁
  obtain ⟨a₂, ha₂⟩ := exists_pow_add_bound (q₂.eval 1) q₂.natDegree
  refine vp_of_tr hf a₁ a₂ ha₁ (fun n => ?_)
  obtain ⟨gs, hgs, hlen⟩ := hq₂ n
  exact computes_mono (computes_of_C hgs) (hlen.trans ((poly_eval_le q₂ n).trans (ha₂ n)))

theorem C_vpbar_tr {f : Family k} (hf : f ∈ VNP k) (h : ReaderVPC.InVbar (tr f)) : f ∈ VPBar k := by
  obtain ⟨_, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := h
  obtain ⟨a₁, ha₁⟩ := bound_of_poly q₁ hq₁
  obtain ⟨a₂, ha₂⟩ := exists_pow_add_bound (q₂.eval 1) q₂.natDegree
  refine vpbar_of_tr hf a₁ a₂ ha₁ (fun n => ?_)
  obtain ⟨gs, hgs, hlen⟩ := hq₂ n
  exact approx_mono (approx_of_C hgs) (hlen.trans ((poly_eval_le q₂ n).trans (ha₂ n)))

/-- Reader C's `VP ⊆ VNP` fails: `X_{(n+1)^n}` has one variable, degree one and a one-gate circuit, but
reader C's VNP asks for the variables of `f n` to lie below a polynomial `Nx n`. -/
theorem C_vp_not_sub_vnp (k : Type u) [Field k] :
    ¬ ∀ F : ℕ → MvPolynomial ℕ k, ReaderVPC.InVP F → ReaderVPC.InVNP F := by
  intro h
  have hF : ReaderVPC.InVP (fun n => (X ((n + 1) ^ n) : MvPolynomial ℕ k)) := by
    refine ⟨⟨1, fun n => by simp [vars_X]⟩, ⟨1, fun n => by simp [totalDegree_X]⟩, ⟨1, fun n => ?_⟩⟩
    obtain ⟨gs, hgs, hlen⟩ := C_of_computes (computes_X (R := k) ((n + 1) ^ n))
    exact ⟨gs, hgs, by simp [hlen]⟩
  obtain ⟨Nx, _, _, _, hx, _, _⟩ := h _ hF
  set A := Nx.eval 1
  set d := Nx.natDegree
  have h1 := hx (A + d + 1) ((A + d + 1 + 1) ^ (A + d + 1)) (by simp [vars_X])
  have h2 : Polynomial.eval (A + d + 1) Nx ≤ A * (A + d + 1 + 1) ^ d := poly_eval_le Nx (A + d + 1)
  have h3 : A * (A + d + 1 + 1) ^ d ≤ (A + d + 1 + 1) ^ (A + d + 1) := by
    calc A * (A + d + 1 + 1) ^ d ≤ (A + d + 1 + 1) * (A + d + 1 + 1) ^ d :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (A + d + 1 + 1) ^ (d + 1) := by ring
      _ ≤ (A + d + 1 + 1) ^ (A + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Transport

end TargetA.VPVNP
