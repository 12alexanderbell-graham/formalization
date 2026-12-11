import C3.ParseB

/-! # X3 helper (run 2026-12-11T1828Z): the parser and its correctness on reader A's strings

`parseP s` reads the numbers of `s` (`fld s m`, the `m`-th one), clamps the dimensions (`1 ≤ N, k, q`; `N, k, t` at
most `s.length`, so that the frozen decoder's input has polynomial size on every string) and builds the frozen
decoder's input. On `inputC k N q t a j z` with `1 ≤ k, N, q` and `t ≤` its length it is
`⟨N, k, q, t, toSamplesC a j, z⟩` (`parseP_inputC`). -/

namespace C3

namespace ParseProof

open QL QL.Common ReaderLat3A

/-- The `m`-th number of `s`. -/
def fld (s : List Bool) (m : ℕ) : ℕ := (nums s).getD m 0

def kP (s : List Bool) : ℕ := max 1 (min (fld s 0) s.length)
def NP (s : List Bool) : ℕ := max 1 (min (fld s 1) s.length)
def qP (s : List Bool) : ℕ := max 1 (fld s 2)
def tP (s : List Bool) : ℕ := min (fld s 3) s.length

/-- The integer of a sign bit and an absolute value. -/
def intOf (sg ab : ℕ) : ℤ := if sg = 0 then (ab : ℤ) else -(ab : ℤ)

def matG (s : List Bool) (N k q : ℕ) : Matrix (Fin N) (Fin k) (ZMod q) :=
  Matrix.of fun i r => ((fld s (4 + i * k + r) : ℕ) : ZMod q)

def vecG (s : List Bool) (N k t : ℕ) : Fin N → ZMod (2 ^ t) := fun i => ((fld s (4 + N * k + i) : ℕ) : ZMod (2 ^ t))

def zG (s : List Bool) (N k : ℕ) : Fin N → RatVector N := fun i l =>
  ((intOf (fld s (4 + N * k + N + i * (N * 2) + (l * 2 + 0))) (fld s (4 + N * k + N + i * (N * 2) + (l * 2 + 1))) :
    ℤ) : ℚ)

def bodyG (s : List Bool) (N k q t : ℕ) :
    Samples (ZMod q) (ZMod (2 ^ t)) N k × (Fin N → RatVector N) :=
  ((matG s N k q, vecG s N k t), zG s N k)

/-- The parser: reader A's string to the frozen decoder's input. -/
def parseP (s : List Bool) : {x : InputC // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1} :=
  ⟨⟨NP s, kP s, qP s, tP s, bodyG s (NP s) (kP s) (qP s) (tP s)⟩, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩

theorem intOf_sgnC (z : ℤ) : intOf (sgnC z) z.natAbs = z := by
  unfold intOf sgnC
  by_cases h : z < 0
  · rw [if_pos h, if_neg one_ne_zero, Int.ofNat_natAbs_of_nonpos h.le, neg_neg]
  · rw [if_neg h, if_pos rfl, Int.natAbs_of_nonneg (not_lt.1 h)]

section
variable {k N q t : ℕ} (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ)

theorem fld_of (m v : ℕ) (h : (natsC k N q t a j z)[m]? = some v) : fld (inputC k N q t a j z) m = v := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [fld, inputC_eq, nums_getD _ _ hm]

theorem parseP_inputC (hk : 1 ≤ k) (hN : 1 ≤ N) (hq : 1 ≤ q) (ht : t ≤ (inputC k N q t a j z).length) :
    (parseP (inputC k N q t a j z)).1 =
      ⟨N, k, q, t, (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ))⟩ := by
  have hlen : 4 + N * k + N + N * (N * 2) ≤ (inputC k N q t a j z).length := by
    rw [inputC_eq, ← length_natsC a j z]; exact length_le_flatMap _
  have hNk : k ≤ N * k := Nat.le_mul_of_pos_left k hN
  have f0 : fld (inputC k N q t a j z) 0 = k := fld_of a j z 0 k rfl
  have f1 : fld (inputC k N q t a j z) 1 = N := fld_of a j z 1 N rfl
  have f2 : fld (inputC k N q t a j z) 2 = q := fld_of a j z 2 q rfl
  have f3 : fld (inputC k N q t a j z) 3 = t := fld_of a j z 3 t rfl
  have hkP : kP (inputC k N q t a j z) = k := by simp only [kP, f0]; omega
  have hNP : NP (inputC k N q t a j z) = N := by simp only [NP, f1]; omega
  have hqP : qP (inputC k N q t a j z) = q := by simp only [qP, f2]; omega
  have htP : tP (inputC k N q t a j z) = t := by simp only [tP, f3]; omega
  have hbody : bodyG (inputC k N q t a j z) N k q t = (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext i r
      simp only [bodyG, matG, Bridge3.toSamplesC, Matrix.of_apply, fld_of a j z _ _ (natsC_a a j z i r)]
    · funext i
      simp only [bodyG, vecG, Bridge3.toSamplesC, fld_of a j z _ _ (natsC_j a j z i)]
    · funext i l
      simp only [bodyG, zG, fld_of a j z _ _ (natsC_z a j z i l 0 (by omega)),
        fld_of a j z _ _ (natsC_z a j z i l 1 (by omega))]
      simp [intOf_sgnC]
  generalize hS : inputC k N q t a j z = S at hNP hkP hqP htP hbody
  show (⟨NP S, kP S, qP S, tP S, bodyG S (NP S) (kP S) (qP S) (tP S)⟩ : InputC) = _
  rw [hNP, hkP, hqP, htP, hbody]

end

end ParseProof

end C3
