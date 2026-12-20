import Mathlib
/-!
# `E(ℚ)_tors` is finite, for every elliptic curve `E` over ℚ (run 2026-12-20T1427Z)

General tool, Mathlib only. It proves the named bridge `BSDClosure.TorsionFinite` of O176
(`runs/2026-12-20T1227Z/O/bsd/closure/ClosureWeak.lean`), which closed the three readers' weak BSD claims
only conditionally.

Proof (a height argument, no formal groups, no reduction modulo primes, no Mordell–Weil):

1. `ht q = max |num q| (den q)` (naive height). Finitely many rationals have `ht ≤ N` (`finite_ht_le`).
2. Duplication: for `P = (x, y)` with `2P ≠ 0`, `x(2P) = φ(x)/ψ(x)` with `φ = x⁴ − b₄x² − 2b₆x − b₈`,
   `ψ = 4x³ + b₂x² + 2b₄x + b₆` (Mathlib: `addX_self_of_Y_ne`).
3. `ht x ^ 4 ≤ K · ht (φ(x)/ψ(x))` for a constant `K` of the curve (`height_double`): clear denominators
   (`x = m/n`, coefficients times a common denominator `D`), and use two explicit resultant identities
   `R·n⁷ = A₁F + C₁G`, `R·m⁷ = A₂F + C₂G` with `R = 4D²·D⁴(−4Δ) ≠ 0` (found with sympy, checked here by
   `linear_combination` against `b_relation`). They bound the common factor of `F, G` by `|R|` and give
   `|R|·max(|m|,n)⁷ ≤ S·max(|m|,n)³·(|F|+|G|)`.
4. A torsion point `P ≠ 0` with `ht x(P) > N := max K (heights of the 2-torsion x-coordinates)` would give
   strictly increasing heights along `P, 2P, 4P, …`, hence infinitely many distinct multiples of `P`:
   impossible. So every torsion point has `ht x ≤ N`, and each `x` carries at most two points.
-/

namespace TorsionFiniteQ

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial

/-- Naive height of a rational number. -/
def ht (q : ℚ) : ℤ := max |q.num| (q.den : ℤ)

lemma one_le_ht (q : ℚ) : 1 ≤ ht q :=
  le_max_of_le_right (by exact_mod_cast q.pos)

lemma finite_ht_le (N : ℤ) : Set.Finite {q : ℚ | ht q ≤ N} := by
  refine (((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).image
    (fun p : ℤ × ℤ => (p.1 : ℚ) / p.2)).subset ?_
  intro q hq
  simp only [Set.mem_setOf_eq, ht, max_le_iff] at hq
  have h0 : (0 : ℤ) ≤ q.den := by positivity
  refine ⟨(q.num, q.den), ⟨abs_le.1 hq.1, by linarith, hq.2⟩, ?_⟩
  simp [Rat.num_div_den]

lemma cubic_bound (a0 a1 a2 a3 m n M : ℤ) (hm : |m| ≤ M) (hn : |n| ≤ M) :
    |a0 * m ^ 3 + a1 * m ^ 2 * n + a2 * m * n ^ 2 + a3 * n ^ 3| ≤ (|a0| + |a1| + |a2| + |a3|) * M ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg m).trans hm
  have hm0 := abs_nonneg m
  have hn0 := abs_nonneg n
  have e0 : |m| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hm0 hm 3
  have e3 : |n| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hn0 hn 3
  have e1 : |m| ^ 2 * |n| ≤ M ^ 3 := by
    calc |m| ^ 2 * |n| ≤ M ^ 2 * M := mul_le_mul (pow_le_pow_left₀ hm0 hm 2) hn hn0 (by positivity)
      _ = M ^ 3 := by ring
  have e2 : |m| * |n| ^ 2 ≤ M ^ 3 := by
    calc |m| * |n| ^ 2 ≤ M * M ^ 2 := mul_le_mul hm (pow_le_pow_left₀ hn0 hn 2) (by positivity) hM0
      _ = M ^ 3 := by ring
  have h0 : |a0 * m ^ 3| ≤ |a0| * M ^ 3 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left e0 (abs_nonneg _)
  have h1 : |a1 * m ^ 2 * n| ≤ |a1| * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
  have h2 : |a2 * m * n ^ 2| ≤ |a2| * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have h3 : |a3 * n ^ 3| ≤ |a3| * M ^ 3 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
  have s1 := abs_add_le (a0 * m ^ 3 + a1 * m ^ 2 * n + a2 * m * n ^ 2) (a3 * n ^ 3)
  have s2 := abs_add_le (a0 * m ^ 3 + a1 * m ^ 2 * n) (a2 * m * n ^ 2)
  have s3 := abs_add_le (a0 * m ^ 3) (a1 * m ^ 2 * n)
  linarith

/-- The height-growth inequality from two resultant identities (all data integers). -/
lemma core (R F G m n p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 s0 s1 s2 s3 : ℤ) (hR : R ≠ 0)
    (hn : 0 < n) (hcop : IsCoprime m n) (hG : G ≠ 0)
    (id1 : R * n ^ 7 = (p0 * m ^ 3 + p1 * m ^ 2 * n + p2 * m * n ^ 2 + p3 * n ^ 3) * F +
      (q0 * m ^ 3 + q1 * m ^ 2 * n + q2 * m * n ^ 2 + q3 * n ^ 3) * G)
    (id2 : R * m ^ 7 = (r0 * m ^ 3 + r1 * m ^ 2 * n + r2 * m * n ^ 2 + r3 * n ^ 3) * F +
      (s0 * m ^ 3 + s1 * m ^ 2 * n + s2 * m * n ^ 2 + s3 * n ^ 3) * G) :
    (max |m| n) ^ 4 ≤ 2 * ((|p0| + |p1| + |p2| + |p3|) + (|q0| + |q1| + |q2| + |q3|) +
      (|r0| + |r1| + |r2| + |r3|) + (|s0| + |s1| + |s2| + |s3|)) * ht ((F : ℚ) / (G : ℚ)) := by
  set u : ℚ := (F : ℚ) / (G : ℚ) with hu
  have hGq : (G : ℚ) ≠ 0 := by exact_mod_cast hG
  have hden : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_nz
  have hcross : u.num * G = F * u.den := by
    have h1 : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
    have : (u.num : ℚ) * G = F * u.den := by
      rw [h1, hu]; field_simp
    exact_mod_cast this
  have hcopu : IsCoprime (u.den : ℤ) u.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact u.reduced
  have hdvdG : (u.den : ℤ) ∣ G := by
    have : (u.den : ℤ) ∣ G * u.num := ⟨F, by linear_combination hcross⟩
    exact hcopu.dvd_of_dvd_mul_right this
  obtain ⟨t, htG⟩ := hdvdG
  have htF : F = u.num * t := by
    have : (u.den : ℤ) * F = u.den * (u.num * t) := by linear_combination -hcross + u.num * htG
    exact mul_left_cancel₀ hden this
  have ht0 : t ≠ 0 := by rintro rfl; exact hG (by simpa using htG)
  have htd1 : t ∣ R * n ^ 7 :=
    ⟨(p0 * m ^ 3 + p1 * m ^ 2 * n + p2 * m * n ^ 2 + p3 * n ^ 3) * u.num +
      (q0 * m ^ 3 + q1 * m ^ 2 * n + q2 * m * n ^ 2 + q3 * n ^ 3) * u.den, by rw [id1, htF, htG]; ring⟩
  have htd2 : t ∣ R * m ^ 7 :=
    ⟨(r0 * m ^ 3 + r1 * m ^ 2 * n + r2 * m * n ^ 2 + r3 * n ^ 3) * u.num +
      (s0 * m ^ 3 + s1 * m ^ 2 * n + s2 * m * n ^ 2 + s3 * n ^ 3) * u.den, by rw [id2, htF, htG]; ring⟩
  have htR : t ∣ R := by
    obtain ⟨a, b, hab⟩ := hcop.pow (m := 7) (n := 7)
    have e : R = a * (R * m ^ 7) + b * (R * n ^ 7) := by linear_combination -R * hab
    rw [e]; exact dvd_add (dvd_mul_of_dvd_right htd2 _) (dvd_mul_of_dvd_right htd1 _)
  have habs : |t| ≤ |R| := Int.le_of_dvd (abs_pos.2 hR) ((abs_dvd_abs _ _).2 htR)
  set M := max |m| n with hMdef
  have hmM : |m| ≤ M := le_max_left _ _
  have hnM : |n| ≤ M := by rw [abs_of_pos hn]; exact le_max_right _ _
  have hM1 : 1 ≤ M := le_trans (by omega) (le_max_right |m| n)
  have hu1 := one_le_ht u
  have hFG : |F| + |G| ≤ 2 * ht u * |R| := by
    rw [htF, htG, abs_mul, abs_mul]
    have h1 : |u.num| ≤ ht u := le_max_left _ _
    have h2 : |(u.den : ℤ)| ≤ ht u := by
      rw [abs_of_nonneg (by positivity)]; exact le_max_right _ _
    calc |u.num| * |t| + |(u.den : ℤ)| * |t| ≤ ht u * |t| + ht u * |t| := by gcongr
      _ = 2 * ht u * |t| := by ring
      _ ≤ 2 * ht u * |R| := mul_le_mul_of_nonneg_left habs (by linarith)
  set SP := |p0| + |p1| + |p2| + |p3|
  set SQ := |q0| + |q1| + |q2| + |q3|
  set SR := |r0| + |r1| + |r2| + |r3|
  set SS := |s0| + |s1| + |s2| + |s3|
  have hSP : 0 ≤ SP := by positivity
  have hSQ : 0 ≤ SQ := by positivity
  have hSR : 0 ≤ SR := by positivity
  have hSS : 0 ≤ SS := by positivity
  have two : ∀ (P Q SA SB : ℤ), 0 ≤ SA → 0 ≤ SB → |P| ≤ SA * M ^ 3 → |Q| ≤ SB * M ^ 3 →
      SA + SB ≤ SP + SQ + SR + SS →
      |P * F + Q * G| ≤ (SP + SQ + SR + SS) * M ^ 3 * (|F| + |G|) := by
    intro P Q SA SB hA hB hP hQ hsum
    have hM3 : 0 ≤ M ^ 3 := by positivity
    have hF0 := abs_nonneg F
    have hG0 := abs_nonneg G
    calc |P * F + Q * G| ≤ |P| * |F| + |Q| * |G| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ SA * M ^ 3 * |F| + SB * M ^ 3 * |G| := by gcongr
      _ ≤ (SA + SB) * M ^ 3 * (|F| + |G|) := by
          have k1 := mul_nonneg hA (mul_nonneg hM3 hG0)
          have k2 := mul_nonneg hB (mul_nonneg hM3 hF0)
          nlinarith
      _ ≤ (SP + SQ + SR + SS) * M ^ 3 * (|F| + |G|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hM3) (by positivity)
  have key : |R| * M ^ 7 ≤ (SP + SQ + SR + SS) * M ^ 3 * (|F| + |G|) := by
    rcases le_total |m| n with h | h
    · have hM : M = n := max_eq_right h
      have e : |R| * M ^ 7 = |R * n ^ 7| := by rw [abs_mul, abs_pow, abs_of_pos hn, hM]
      rw [e, id1]
      exact two _ _ SP SQ hSP hSQ (cubic_bound _ _ _ _ _ _ _ hmM hnM)
        (cubic_bound _ _ _ _ _ _ _ hmM hnM) (by linarith)
    · have hM : M = |m| := max_eq_left h
      have e : |R| * M ^ 7 = |R * m ^ 7| := by rw [abs_mul, abs_pow, hM]
      rw [e, id2]
      exact two _ _ SR SS hSR hSS (cubic_bound _ _ _ _ _ _ _ hmM hnM)
        (cubic_bound _ _ _ _ _ _ _ hmM hnM) (by linarith)
  have hRpos : 0 < |R| := abs_pos.2 hR
  have hM3pos : 0 < |R| * M ^ 3 := by positivity
  have hfin : (|R| * M ^ 3) * M ^ 4 ≤ (|R| * M ^ 3) * (2 * (SP + SQ + SR + SS) * ht u) := by
    have hS0 : 0 ≤ (SP + SQ + SR + SS) * M ^ 3 := by positivity
    calc (|R| * M ^ 3) * M ^ 4 = |R| * M ^ 7 := by ring
      _ ≤ (SP + SQ + SR + SS) * M ^ 3 * (|F| + |G|) := key
      _ ≤ (SP + SQ + SR + SS) * M ^ 3 * (2 * ht u * |R|) := mul_le_mul_of_nonneg_left hFG hS0
      _ = (|R| * M ^ 3) * (2 * (SP + SQ + SR + SS) * ht u) := by ring
  exact le_of_mul_le_mul_left hfin hM3pos

/-- First resultant identity (`n⁷`), checked against `4·D·B₈ = B₂·B₆ − B₄²`. -/
lemma ident1 (D B2 B4 B6 B8 m n : ℤ) (hrel : 4 * D * B8 = B2 * B6 - B4 ^ 2) :
    (4 * D ^ 2 * (B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D +
        108 * B6 ^ 2 * D ^ 2)) * n ^ 7 =
      (0 * m ^ 3 + (768 * D ^ 5) * m ^ 2 * n + (128 * B2 * D ^ 4) * m * n ^ 2 +
          (-16 * D ^ 3 * (B2 ^ 2 - 32 * B4 * D)) * n ^ 3) *
        (D * m ^ 4 - B4 * m ^ 2 * n ^ 2 - 2 * B6 * m * n ^ 3 - B8 * n ^ 4) +
      ((-192 * D ^ 5) * m ^ 3 + (16 * B2 * D ^ 4) * m ^ 2 * n + (160 * B4 * D ^ 4) * m * n ^ 2 +
          (-16 * D ^ 3 * (B2 * B4 - 27 * B6 * D)) * n ^ 3) *
        (4 * D * m ^ 3 * n + B2 * m ^ 2 * n ^ 2 + 2 * B4 * m * n ^ 3 + B6 * n ^ 4) := by
  linear_combination
    (4 * D ^ 2 * n ^ 5 * (-B2 ^ 2 * n ^ 2 + 8 * B2 * D * m * n + 32 * B4 * D * n ^ 2 + 48 * D ^ 2 * m ^ 2)) *
      hrel

/-- Second resultant identity (`m⁷`). -/
lemma ident2 (D B2 B4 B6 B8 m n : ℤ) (hrel : 4 * D * B8 = B2 * B6 - B4 ^ 2) :
    (4 * D ^ 2 * (B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D +
        108 * B6 ^ 2 * D ^ 2)) * m ^ 7 =
      ((4 * D * (B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D +
            108 * B6 ^ 2 * D ^ 2)) * m ^ 3 +
          (-16 * D * (B2 ^ 2 * B4 * B6 - B2 * B4 ^ 3 - 5 * B2 * B6 ^ 2 * D + B4 ^ 2 * B6 * D)) * m ^ 2 * n +
          (4 * D * (B2 ^ 2 * B6 ^ 2 - 13 * B2 * B4 ^ 2 * B6 + 12 * B4 ^ 4 + 44 * B4 * B6 ^ 2 * D)) * m * n ^ 2 +
          (-24 * B6 * D * (B2 * B4 * B6 - B4 ^ 3 - 4 * B6 ^ 2 * D)) * n ^ 3) *
        (D * m ^ 4 - B4 * m ^ 2 * n ^ 2 - 2 * B6 * m * n ^ 3 - B8 * n ^ 4) +
      ((4 * D * (B2 ^ 2 * B4 * B6 - B2 * B4 ^ 3 - 5 * B2 * B6 ^ 2 * D + B4 ^ 2 * B6 * D)) * m ^ 3 +
          (4 * D * (B2 ^ 2 * B6 ^ 2 - 6 * B2 * B4 ^ 2 * B6 + 5 * B4 ^ 4 + 16 * B4 * B6 ^ 2 * D)) * m ^ 2 * n +
          (B2 ^ 3 * B6 ^ 2 - 2 * B2 ^ 2 * B4 ^ 2 * B6 + B2 * B4 ^ 4 - 52 * B2 * B4 * B6 ^ 2 * D +
            52 * B4 ^ 3 * B6 * D + 192 * B6 ^ 3 * D ^ 2) * m * n ^ 2 +
          (-6 * (B2 * B6 - B4 ^ 2) * (B2 * B4 * B6 - B4 ^ 3 - 4 * B6 ^ 2 * D)) * n ^ 3) *
        (4 * D * m ^ 3 * n + B2 * m ^ 2 * n ^ 2 + 2 * B4 * m * n ^ 3 + B6 * n ^ 4) := by
  linear_combination
    (n ^ 4 * (B2 ^ 3 * B6 * m ^ 3 - B2 ^ 2 * B4 ^ 2 * m ^ 3 - 4 * B2 ^ 2 * B4 * B6 * m ^ 2 * n +
      B2 ^ 2 * B6 ^ 2 * m * n ^ 2 + 4 * B2 * B4 ^ 3 * m ^ 2 * n - 13 * B2 * B4 ^ 2 * B6 * m * n ^ 2 -
      6 * B2 * B4 * B6 ^ 2 * n ^ 3 - 36 * B2 * B4 * B6 * D * m ^ 3 + 20 * B2 * B6 ^ 2 * D * m ^ 2 * n +
      12 * B4 ^ 4 * m * n ^ 2 + 6 * B4 ^ 3 * B6 * n ^ 3 + 32 * B4 ^ 3 * D * m ^ 3 -
      4 * B4 ^ 2 * B6 * D * m ^ 2 * n + 44 * B4 * B6 ^ 2 * D * m * n ^ 2 + 24 * B6 ^ 3 * D * n ^ 3 +
      108 * B6 ^ 2 * D ^ 2 * m ^ 3)) * hrel

/-- Height growth under duplication, integer form. -/
theorem height_growth_int (D B2 B4 B6 B8 : ℤ) (hD : D ≠ 0) (hrel : 4 * D * B8 = B2 * B6 - B4 ^ 2)
    (hz : B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D + 108 * B6 ^ 2 * D ^ 2 ≠ 0) :
    ∃ K : ℤ, ∀ m n : ℤ, 0 < n → IsCoprime m n →
      4 * D * m ^ 3 * n + B2 * m ^ 2 * n ^ 2 + 2 * B4 * m * n ^ 3 + B6 * n ^ 4 ≠ 0 →
      (max |m| n) ^ 4 ≤ K * ht (((D * m ^ 4 - B4 * m ^ 2 * n ^ 2 - 2 * B6 * m * n ^ 3 - B8 * n ^ 4 : ℤ) : ℚ) /
        ((4 * D * m ^ 3 * n + B2 * m ^ 2 * n ^ 2 + 2 * B4 * m * n ^ 3 + B6 * n ^ 4 : ℤ) : ℚ)) := by
  have hR : 4 * D ^ 2 * (B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D +
      108 * B6 ^ 2 * D ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 hD)) hz
  exact ⟨_, fun m n hn hcop hG => core _ _ _ m n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hn hcop hG
    (ident1 D B2 B4 B6 B8 m n hrel) (ident2 D B2 B4 B6 B8 m n hrel)⟩

lemma exists_int_mul (q : ℚ) (k : ℤ) (h : (q.den : ℤ) ∣ k) : ∃ Z : ℤ, (Z : ℚ) = k * q := by
  obtain ⟨j, rfl⟩ := h
  refine ⟨j * q.num, ?_⟩
  push_cast
  rw [mul_comm (q.den : ℚ) j, mul_assoc, Rat.den_mul_eq_num]

/-- Height growth under duplication: `ht x ^ 4 ≤ K · ht (x(2P))`. -/
theorem height_double (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ K : ℤ, ∀ x : ℚ,
    4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ ≠ 0 →
    ht x ^ 4 ≤ K * ht ((x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) /
      (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆)) := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = E.b₂.den * E.b₄.den * E.b₆.den * E.b₈.den := ⟨_, rfl⟩
  have hD : D ≠ 0 := by rw [hDdef]; positivity
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  obtain ⟨B2, hB2⟩ := exists_int_mul E.b₂ D ⟨E.b₄.den * E.b₆.den * E.b₈.den, by rw [hDdef]; ring⟩
  obtain ⟨B4, hB4⟩ := exists_int_mul E.b₄ D ⟨E.b₂.den * E.b₆.den * E.b₈.den, by rw [hDdef]; ring⟩
  obtain ⟨B6, hB6⟩ := exists_int_mul E.b₆ D ⟨E.b₂.den * E.b₄.den * E.b₈.den, by rw [hDdef]; ring⟩
  obtain ⟨B8, hB8⟩ := exists_int_mul E.b₈ D ⟨E.b₂.den * E.b₄.den * E.b₆.den, by rw [hDdef]; ring⟩
  have hb := E.b_relation
  have hrel : 4 * D * B8 = B2 * B6 - B4 ^ 2 := by
    have : ((4 * D * B8 : ℤ) : ℚ) = ((B2 * B6 - B4 ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hB2, hB4, hB6, hB8]; linear_combination (D : ℚ) ^ 2 * hb
    exact_mod_cast this
  have hz : B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D + 108 * B6 ^ 2 * D ^ 2 ≠ 0 := by
    have e : ((B2 ^ 3 * B6 - B2 ^ 2 * B4 ^ 2 - 36 * B2 * B4 * B6 * D + 32 * B4 ^ 3 * D +
        108 * B6 ^ 2 * D ^ 2 : ℤ) : ℚ) = -4 * (D : ℚ) ^ 4 * E.Δ := by
      push_cast; rw [hB2, hB4, hB6, WeierstrassCurve.Δ]
      linear_combination (-(D : ℚ) ^ 4 * E.b₂ ^ 2) * hb
    intro h0
    have : -4 * (D : ℚ) ^ 4 * E.Δ = 0 := by rw [← e, h0]; simp
    simp [hDq, hΔ] at this
  obtain ⟨K, hK⟩ := height_growth_int D B2 B4 B6 B8 hD hrel hz
  refine ⟨K, fun x hx => ?_⟩
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
  have hxn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hn0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hF : ((D * x.num ^ 4 - B4 * x.num ^ 2 * (x.den : ℤ) ^ 2 - 2 * B6 * x.num * (x.den : ℤ) ^ 3 -
      B8 * (x.den : ℤ) ^ 4 : ℤ) : ℚ) =
      (D * (x.den : ℚ) ^ 4) * (x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) := by
    push_cast; rw [hxn, hB4, hB6, hB8]; ring
  have hG : ((4 * D * x.num ^ 3 * (x.den : ℤ) + B2 * x.num ^ 2 * (x.den : ℤ) ^ 2 +
      2 * B4 * x.num * (x.den : ℤ) ^ 3 + B6 * (x.den : ℤ) ^ 4 : ℤ) : ℚ) =
      (D * (x.den : ℚ) ^ 4) * (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆) := by
    push_cast; rw [hxn, hB2, hB4, hB6]; ring
  have hDn : (D : ℚ) * (x.den : ℚ) ^ 4 ≠ 0 := mul_ne_zero hDq (pow_ne_zero 4 hn0)
  have hGz : 4 * D * x.num ^ 3 * (x.den : ℤ) + B2 * x.num ^ 2 * (x.den : ℤ) ^ 2 +
      2 * B4 * x.num * (x.den : ℤ) ^ 3 + B6 * (x.den : ℤ) ^ 4 ≠ 0 := by
    intro h0
    have : ((4 * D * x.num ^ 3 * (x.den : ℤ) + B2 * x.num ^ 2 * (x.den : ℤ) ^ 2 +
      2 * B4 * x.num * (x.den : ℤ) ^ 3 + B6 * (x.den : ℤ) ^ 4 : ℤ) : ℚ) = 0 := by rw [h0]; simp
    rw [hG] at this
    exact mul_ne_zero hDn hx this
  have h := hK x.num x.den (by exact_mod_cast x.pos) hcop hGz
  rw [hF, hG, mul_div_mul_left _ _ hDn] at h
  exact h

/-- The `x`-coordinate of a point (`0` at infinity). -/
def xc {W : Affine ℚ} : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- **`E(ℚ)_tors` is finite** for every elliptic curve `E` over ℚ. -/
theorem torsion_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Set.Finite {P : E.toAffine.Point | IsOfFinAddOrder P} := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  obtain ⟨K, hK⟩ := height_double E hΔ
  have hT0 : E.twoTorsionPolynomial.toPoly ≠ 0 :=
    Cubic.ne_zero_of_a_ne_zero (by simp [twoTorsionPolynomial])
  obtain ⟨N2, hN2⟩ := ((E.twoTorsionPolynomial.toPoly.roots.toFinset).image ht).bddAbove
  set N := max K N2 with hNdef
  have step : ∀ Q : E.toAffine.Point, Q ≠ 0 → N < ht (xc Q) →
      Q + Q ≠ 0 ∧ ht (xc Q) < ht (xc (Q + Q)) := by
    rintro (_ | ⟨x, y, h⟩) hQ hN
    · exact absurd rfl hQ
    · have hNx : N < ht x := hN
      have hy : y ≠ E.toAffine.negY x y := by
        intro hy
        have hroot := isRoot_twoTorsionPolynomial_of_add_self h (add_self_of_Y_eq hy)
        have hxT : x ∈ E.twoTorsionPolynomial.toPoly.roots.toFinset := by
          rw [Multiset.mem_toFinset, mem_roots hT0]; exact hroot
        have : ht x ≤ N2 := hN2 (by simpa using Finset.mem_image_of_mem ht hxT)
        linarith [le_max_right K N2]
      rw [add_self_of_Y_ne hy]
      refine ⟨some_ne_zero _, ?_⟩
      show ht x < ht (E.toAffine.addX x x (E.toAffine.slope x x y y))
      rw [addX_self_of_Y_ne h.1 hy]
      have hψ : 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ ≠ 0 :=
        (den_duplication_eq_zero_iff h.1).not.mpr hy
      have h4 := hK x hψ
      set x2 := (x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) /
        (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆)
      have hKx : K < ht x := lt_of_le_of_lt (le_max_left K N2) hNx
      have a := one_le_ht x
      have b := one_le_ht x2
      by_contra hc
      push_neg at hc
      have : K * ht x2 < ht x ^ 4 := by
        rcases le_or_gt K 0 with hK0 | hK0
        · have k1 := mul_le_mul_of_nonneg_right hK0 (by linarith : (0 : ℤ) ≤ ht x2)
          have k2 := pow_pos (by linarith : (0 : ℤ) < ht x) 4
          linarith
        · have hs : 1 ≤ ht x * ht x := one_le_mul_of_one_le_of_one_le a a
          have k3 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℤ) ≤ ht x * ht x)
          calc K * ht x2 ≤ K * ht x := mul_le_mul_of_nonneg_left hc hK0.le
            _ < ht x * ht x := mul_lt_mul_of_pos_right hKx (by linarith)
            _ ≤ ht x ^ 4 := by linarith
      linarith
  have bound : ∀ P : E.toAffine.Point, IsOfFinAddOrder P → P ≠ 0 → ht (xc P) ≤ N := by
    intro P hP hP0
    by_contra hc
    push_neg at hc
    have e : ∀ k : ℕ, (2 ^ (k + 1)) • P = (2 ^ k) • P + (2 ^ k) • P := fun k => by
      rw [pow_succ, mul_two, add_nsmul]
    have inv : ∀ k : ℕ, (2 ^ k) • P ≠ 0 ∧ N < ht (xc ((2 ^ k) • P)) := by
      intro k
      induction k with
      | zero => simpa using ⟨hP0, hc⟩
      | succ k ih =>
        have := step _ ih.1 ih.2
        rw [e k]
        exact ⟨this.1, ih.2.trans this.2⟩
    have mono : StrictMono (fun k : ℕ => ht (xc ((2 ^ k) • P))) := strictMono_nat_of_lt_succ fun k => by
      have := step _ (inv k).1 (inv k).2
      simp only [e k]
      exact this.2
    have inj : Function.Injective (fun k : ℕ => (2 ^ k) • P) := fun i j hij =>
      mono.injective (by simp only at hij ⊢; rw [hij])
    have fin : (Set.range (fun k : ℕ => (2 ^ k) • P)).Finite := by
      refine (Set.finite_range (fun i : Fin (addOrderOf P) => (i : ℕ) • P)).subset ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨(2 ^ k) % addOrderOf P, Nat.mod_lt _ hP.addOrderOf_pos⟩, by simp [mod_addOrderOf_nsmul]⟩
    exact (Set.infinite_range_of_injective inj) fin
  have hsub : {P : E.toAffine.Point | IsOfFinAddOrder P} ⊆
      {0} ∪ ⋃ x ∈ {q : ℚ | ht q ≤ N}, {P : E.toAffine.Point | P ≠ 0 ∧ xc P = x} := by
    intro P hP
    by_cases h0 : P = 0
    · exact Or.inl h0
    · right
      simp only [Set.mem_iUnion]
      exact ⟨xc P, bound P hP h0, h0, rfl⟩
  refine ((Set.finite_singleton 0).union ((finite_ht_le N).biUnion fun x _ => ?_)).subset hsub
  by_cases hne : ∃ P0 : E.toAffine.Point, P0 ≠ 0 ∧ xc P0 = x
  · obtain ⟨P0, hP0, hx0⟩ := hne
    refine (Set.toFinite {P0, -P0}).subset ?_
    rintro P ⟨hP, hx⟩
    rcases P with _ | ⟨x1, y1, h1⟩
    · exact absurd rfl hP
    rcases P0 with _ | ⟨x2, y2, h2⟩
    · exact absurd rfl hP0
    have hx12 : x1 = x2 := hx.trans hx0.symm
    rcases (X_eq_iff (h₁ := h1) (h₂ := h2)).1 hx12 with e | e
    · exact Or.inl e
    · exact Or.inr e
  · push_neg at hne
    refine Set.finite_empty.subset ?_
    rintro P ⟨hP, hx⟩
    exact hne P hP hx

end TorsionFiniteQ
