import Mathlib

/-!
# The strong exchange condition for Coxeter systems, for every word

Mathlib (`Mathlib/GroupTheory/Coxeter/Inversion.lean`) proves one direction only: a reflection in
the right inversion sequence of a *reduced* word is a right inversion. This file proves the converse
for *every* word (not necessarily reduced), via the reflection cocycle (Björner–Brenti, Combinatorics
of Coxeter Groups, Theorem 1.4.3; the permutation representation of `W` on `W × ZMod 2`):

* `CoxeterSystem.mem_rightInvSeq_of_length_mul_lt` : if `t` is a reflection and
  `ℓ (π ω * t) < ℓ (π ω)`, then `t ∈ ris ω`, so `π ω * t` is the product of `ω` with one letter
  deleted (`exists_eraseIdx_of_length_mul_lt`).
* `CoxeterSystem.mem_leftInvSeq_of_length_mul_lt` and `exists_eraseIdx_of_length_mul_lt_left`:
  the same for left multiplication.

Proof: `f i (r, ε) = (s i * r * s i, ε + [r = s i])` satisfies the Coxeter relations, so it lifts to
`ρ : W →* Perm (W × ZMod 2)`, and `ρ (π ω) (r, ε) = (π ω * r * (π ω)⁻¹, ε + #{r in ris ω})`. Hence the
parity `η w r` of the number of occurrences of `r` in the right inversion sequence of a word for `w`
depends on `w` only, it satisfies the cocycle law, `η t t = 1` for every reflection, so exactly one of
`η w t`, `η (w * t) t` is one; for a reduced word occurrences are at most one, and a reflection in the
sequence of a reduced word shortens it (Mathlib). Standard axioms only.
-/

namespace CoxeterSystem

open List CoxeterSystem
open scoped Classical

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length
local prefix:100 "ris " => cs.rightInvSeq
local prefix:100 "lis " => cs.leftInvSeq

/-! ## 1. The generators of the permutation representation -/

/-- The underlying map of a generator: `(r, ε) ↦ (s i * r * s i, ε + [r = s i])`. -/
noncomputable def ex_genFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (s i * p.1 * s i, p.2 + if p.1 = s i then 1 else 0)

theorem ex_genFun_genFun (i : B) (p : W × ZMod 2) : cs.ex_genFun i (cs.ex_genFun i p) = p := by
  obtain ⟨r, ε⟩ := p
  have h1 : s i * (s i * r * s i) * s i = r := by
    simp [cs.simple_mul_simple_self, mul_assoc]
  have h2 : (s i * r * s i = s i) ↔ r = s i := by
    constructor
    · intro h
      have := congrArg (fun x => s i * x * s i) h
      simpa [h1, cs.simple_mul_simple_self, mul_assoc] using this
    · rintro rfl; simp [cs.simple_mul_simple_self]
  unfold ex_genFun
  simp only [Prod.mk.injEq, h1, true_and]
  by_cases hr : r = s i
  · have : s i * r * s i = s i := h2.mpr hr
    rw [if_pos this, if_pos hr, add_assoc, ← two_mul]
    simp only [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  · have : ¬ s i * r * s i = s i := fun h => hr (h2.mp h)
    rw [if_neg this, if_neg hr, add_zero, add_zero]

/-- `f i (r, ε) = (s i * r * s i, ε + [r = s i])`, an involution. -/
noncomputable def ex_gen (i : B) : Equiv.Perm (W × ZMod 2) where
  toFun := cs.ex_genFun i
  invFun := cs.ex_genFun i
  left_inv p := cs.ex_genFun_genFun i p
  right_inv p := cs.ex_genFun_genFun i p

theorem ex_gen_apply (i : B) (p : W × ZMod 2) :
    cs.ex_gen i p = (s i * p.1 * s i, p.2 + if p.1 = s i then 1 else 0) := rfl

/-- The product of the generators along a word: conjugation by `π ω`, and the number of occurrences
of `r` in the right inversion sequence of `ω`. -/
theorem ex_prod_map_gen (ω : List B) (r : W) (ε : ZMod 2) :
    (ω.map cs.ex_gen).prod (r, ε) = (π ω * r * (π ω)⁻¹, ε + ((ris ω).count r : ZMod 2)) := by
  induction ω generalizing r ε with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, ex_gen_apply]
    simp only [rightInvSeq, wordProd_cons, List.count_cons, Prod.mk.injEq, mul_inv_rev,
      inv_simple]
    refine ⟨by group, ?_⟩
    have : (π ω * r * (π ω)⁻¹ = s i) ↔ (r = (π ω)⁻¹ * s i * π ω) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [h]; group
    by_cases h : r = (π ω)⁻¹ * s i * π ω
    · have h' : π ω * r * (π ω)⁻¹ = s i := this.mpr h
      subst h
      simp [mul_assoc]; ring
    · have h' : ¬ π ω * r * (π ω)⁻¹ = s i := fun e => h (this.mp e)
      have h'' : ¬ ((π ω)⁻¹ * s i * π ω == r) = true := by
        simpa [beq_iff_eq] using fun e => h e.symm
      simp [h', h'']

/-! ## 2. The Coxeter relations -/

theorem ex_prod_map_alternatingWord {G : Type*} [Monoid G] (g : B → G) (i i' : B) (m : ℕ) :
    ((alternatingWord i i' (2 * m)).map g).prod = (g i * g i') ^ m := by
  induction m with
  | zero => simp [alternatingWord]
  | succ m ih =>
    have e : alternatingWord i i' (2 * (m + 1)) = i :: i' :: alternatingWord i i' (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, alternatingWord_succ',
        alternatingWord_succ']
      have h1 : ¬ Even (2 * m + 1) := by simp [Nat.even_add_one]
      have h2 : Even (2 * m) := even_two_mul m
      simp [h1, h2]
    rw [e, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, pow_succ', mul_assoc]

/-- A word with product `1` has equal right and left inversion sequences. -/
theorem ex_rightInvSeq_eq_leftInvSeq_of_wordProd_eq_one (ω : List B) (h : π ω = 1) :
    ris ω = lis ω := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < ω.length := by simpa using h1
  rw [cs.getElem_rightInvSeq ω j hj, cs.getElem_leftInvSeq ω j hj]
  have hsplit : π ω = π (ω.take j) * s ω[j] * π (ω.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j ω, List.drop_eq_getElem_cons hj]
    rw [wordProd_append, wordProd_cons, mul_assoc]
  rw [h] at hsplit
  have hd : π (ω.drop (j + 1)) = s ω[j] * (π (ω.take j))⁻¹ := by
    have := hsplit.symm
    calc π (ω.drop (j + 1)) = (π (ω.take j) * s ω[j])⁻¹ * (π (ω.take j) * s ω[j] *
        π (ω.drop (j + 1))) := by group
      _ = _ := by rw [this]; simp [mul_inv_rev, inv_simple]
  rw [hd, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some, mul_inv_rev, inv_inv, inv_simple]
  simp only [mul_assoc, cs.simple_mul_simple_cancel_left]

theorem ex_even_count_of_periodic (L : List W) (m : ℕ) (hlen : L.length = 2 * m)
    (hper : ∀ k (hk : k + m < L.length), L[k + m] = L[k]'(by omega)) (r : W) :
    Even (L.count r) := by
  have hsplit : L = L.take m ++ L.take m := by
    apply List.ext_getElem (by simp [hlen]; omega)
    intro k hk1 hk2
    by_cases hk : k < m
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_take, List.length_take]
      have e := hper (k - m) (by omega)
      have hk' : k - m + m = k := by omega
      simp only [hk'] at e
      rw [e]
      congr 1
      omega
  rw [hsplit, List.count_append]
  exact ⟨_, rfl⟩

theorem ex_count_rightInvSeq_braid_even (i i' : B) (r : W) :
    Even ((ris (alternatingWord i i' (2 * M i i'))).count r) := by
  have hprod : π (alternatingWord i i' (2 * M i i')) = 1 := by
    have := ex_prod_map_alternatingWord cs.simple i i' (M i i')
    simpa [wordProd, cs.simple_mul_simple_pow] using this
  rw [ex_rightInvSeq_eq_leftInvSeq_of_wordProd_eq_one cs _ hprod]
  have hper : (s i' * s i) ^ M i i' = 1 := cs.simple_mul_simple_pow' i i'
  have hval : ∀ k (hk : k < 2 * M i i'),
      (lis (alternatingWord i i' (2 * M i i')))[k]'(by simp; omega) =
        s i * (s i' * s i) ^ k := by
    intro k hk
    rw [getElem_leftInvSeq_alternatingWord cs i i' (M i i') k hk,
      prod_alternatingWord_eq_mul_pow]
    have : ¬ Even (2 * k + 1) := by simp
    simp only [this, if_false]
    congr 2
    omega
  apply ex_even_count_of_periodic _ (M i i') (by simp)
  intro k hk
  simp only [length_leftInvSeq, length_alternatingWord] at hk
  rw [hval (k + M i i') hk, hval k (by omega), pow_add, hper, mul_one]

theorem ex_gen_isLiftable : M.IsLiftable cs.ex_gen := by
  intro i i'
  rw [← ex_prod_map_alternatingWord]
  ext ⟨r, ε⟩
  · rw [ex_prod_map_gen]
    have hprod : π (alternatingWord i i' (2 * M i i')) = 1 := by
      have := ex_prod_map_alternatingWord cs.simple i i' (M i i')
      simpa [wordProd, cs.simple_mul_simple_pow] using this
    simp [hprod]
  · rw [ex_prod_map_gen]
    obtain ⟨k, hk⟩ := ex_count_rightInvSeq_braid_even cs i i' r
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [hk]; push_cast; rw [← two_mul]
    have : (2 : ZMod 2) = 0 := rfl
    rw [this, zero_mul, add_zero]

/-! ## 3. The representation and the cocycle -/

/-- The permutation representation `ρ : W →* Perm (W × ZMod 2)`. -/
noncomputable def ex_rho : W →* Equiv.Perm (W × ZMod 2) := cs.lift ⟨cs.ex_gen, cs.ex_gen_isLiftable⟩

theorem ex_rho_wordProd (ω : List B) : cs.ex_rho (π ω) = (ω.map cs.ex_gen).prod := by
  rw [wordProd, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [ex_rho]

/-- The reflection cocycle: the parity of the number of occurrences of `r` in the right inversion
sequence of any word for `w`. -/
noncomputable def ex_eta (w r : W) : ZMod 2 := (cs.ex_rho w (r, 0)).2

theorem ex_eta_wordProd (ω : List B) (r : W) : cs.ex_eta (π ω) r = ((ris ω).count r : ZMod 2) := by
  simp [ex_eta, ex_rho_wordProd, ex_prod_map_gen]

theorem ex_rho_apply (w r : W) (ε : ZMod 2) : cs.ex_rho w (r, ε) = (w * r * w⁻¹, ε + cs.ex_eta w r) := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  rw [ex_eta_wordProd, ex_rho_wordProd, ex_prod_map_gen]

theorem ex_eta_mul (w w' r : W) : cs.ex_eta (w * w') r = cs.ex_eta w' r + cs.ex_eta w (w' * r * w'⁻¹) := by
  have h := congrArg Prod.snd (congrArg (fun p => p) (show cs.ex_rho (w * w') (r, 0) =
    cs.ex_rho w (cs.ex_rho w' (r, 0)) by rw [map_mul, Equiv.Perm.mul_apply]))
  rw [ex_rho_apply, ex_rho_apply, ex_rho_apply] at h
  simpa using h

theorem ex_eta_one (r : W) : cs.ex_eta 1 r = 0 := by
  simpa using cs.ex_eta_wordProd [] r

theorem ex_eta_simple_self (i : B) : cs.ex_eta (s i) (s i) = 1 := by
  have := cs.ex_eta_wordProd [i] (s i)
  simpa using this

theorem ex_eta_reflection_self {t : W} (ht : cs.IsReflection t) : cs.ex_eta t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  have hmul := cs.ex_eta_mul (u * s i) u⁻¹ (u * s i * u⁻¹)
  have hmul2 := cs.ex_eta_mul u (s i) (u⁻¹ * (u * s i * u⁻¹) * u⁻¹⁻¹)
  have e1 : u⁻¹ * (u * s i * u⁻¹) * u⁻¹⁻¹ = s i := by group
  rw [e1] at hmul2
  have e2 : s i * s i * (s i)⁻¹ = s i := by simp [cs.simple_mul_simple_self]
  rw [e2] at hmul2
  have hinv := cs.ex_eta_mul u u⁻¹ (u * s i * u⁻¹)
  rw [mul_inv_cancel, ex_eta_one, e1] at hinv
  rw [e1] at hmul
  rw [hmul, hmul2, ex_eta_simple_self]
  -- hinv : 0 = η u⁻¹ t + η u (s i)
  have : cs.ex_eta u⁻¹ (u * s i * u⁻¹) = cs.ex_eta u (s i) := by
    have h2 : cs.ex_eta u⁻¹ (u * s i * u⁻¹) = - cs.ex_eta u (s i) := by
      linear_combination -hinv
    rw [h2]
    exact ZMod.neg_eq_self_mod_two _
  rw [this]
  have : cs.ex_eta u (s i) + cs.ex_eta u (s i) = 0 := by
    rw [← two_mul]; exact (show (2 : ZMod 2) = 0 from rfl) ▸ zero_mul _
  linear_combination this

/-- Exactly one of `η w t`, `η (w * t) t` is one. -/
theorem ex_eta_mul_reflection {t : W} (ht : cs.IsReflection t) (w : W) :
    cs.ex_eta (w * t) t = 1 + cs.ex_eta w t := by
  rw [ex_eta_mul, ex_eta_reflection_self cs ht]
  congr 2
  rw [ht.inv, ht.mul_self, one_mul]

/-! ## 4. Strong exchange -/

theorem ex_count_le_one_of_isReduced {ω : List B} (hω : cs.IsReduced ω) (r : W) :
    (ris ω).count r ≤ 1 :=
  List.nodup_iff_count_le_one.mp (hω.nodup_rightInvSeq) r

theorem ex_mem_of_eta_eq_one {ω : List B} {r : W} (h : cs.ex_eta (π ω) r = 1) : r ∈ ris ω := by
  rw [ex_eta_wordProd] at h
  by_contra hn
  rw [List.count_eq_zero_of_not_mem hn] at h
  simp at h

theorem ex_eta_eq_one_of_length_mul_lt {t : W} (ht : cs.IsReflection t) {w : W}
    (h : ℓ (w * t) < ℓ w) : cs.ex_eta w t = 1 := by
  by_contra hne
  have h0 : cs.ex_eta w t = 0 := by
    have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact this _ hne
  have h1 : cs.ex_eta (w * t) t = 1 := by rw [ex_eta_mul_reflection cs ht, h0, add_zero]
  obtain ⟨ω, hred, hω⟩ := cs.exists_isReduced (w * t)
  rw [hω] at h1
  have hmem := ex_mem_of_eta_eq_one cs h1
  have h2 := (cs.isRightInversion_of_mem_rightInvSeq hred hmem).2
  rw [← hω, mul_assoc, ht.mul_self, mul_one] at h2
  exact absurd (lt_trans h2 h) (lt_irrefl _)

/-- **Strong exchange (right), every word.** -/
theorem mem_rightInvSeq_of_length_mul_lt {t : W} (ht : cs.IsReflection t) (ω : List B)
    (h : ℓ (π ω * t) < ℓ (π ω)) : t ∈ ris ω :=
  ex_mem_of_eta_eq_one cs (ex_eta_eq_one_of_length_mul_lt cs ht h)

theorem exists_eraseIdx_of_length_mul_lt {t : W} (ht : cs.IsReflection t) (ω : List B)
    (h : ℓ (π ω * t) < ℓ (π ω)) : ∃ j < ω.length, π ω * t = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_rightInvSeq_of_length_mul_lt cs ht ω h)
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem _ 1 hj, wordProd_mul_getD_rightInvSeq]

/-- **Strong exchange (left), every word.** -/
theorem mem_leftInvSeq_of_length_mul_lt {t : W} (ht : cs.IsReflection t) (ω : List B)
    (h : ℓ (t * π ω) < ℓ (π ω)) : t ∈ lis ω := by
  have h' : ℓ (π ω.reverse * t) < ℓ (π ω.reverse) := by
    rw [wordProd_reverse, length_inv, ← length_inv, mul_inv_rev, inv_inv, ht.inv]
    exact h
  have := mem_rightInvSeq_of_length_mul_lt cs ht ω.reverse h'
  have e := cs.leftInvSeq_reverse ω.reverse
  rw [List.reverse_reverse] at e
  rw [e, List.mem_reverse]
  exact this

theorem exists_eraseIdx_of_length_mul_lt_left {t : W} (ht : cs.IsReflection t) (ω : List B)
    (h : ℓ (t * π ω) < ℓ (π ω)) : ∃ j < ω.length, t * π ω = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_leftInvSeq_of_length_mul_lt cs ht ω h)
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem _ 1 hj, getD_leftInvSeq_mul_wordProd]

end CoxeterSystem
