import Closure.FFBSDCurveIso
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.InertiaInvariants

/-!
# Reader B's inertia and geometric Frobenius ARE OpenAI's

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route piece (d) of `../../../../2026-12-24T0827Z/O/ffbsd/ROUTE.md`.

Reader B (`runs/2026-12-23T0827Z/O/ffbsd/B/reading.lean`) works in `Lx = SeparableClosure (D.Kv x)` and defines
inertia and geometric Frobenius through the residue field of the integral closure `B` of the valuation ring:
`IsInertia g : ∀ y ∈ B, g y - y ∈ 𝔪_B`, `IsGeomFrob g : ∀ y ∈ B, (g y)^{q_v} - y ∈ 𝔪_B`. OpenAI (`LocalPoly.inertia`,
`geomFrob`) works in `AlgebraicClosure v.K` and tests on roots of unity. Here, for any ring map
`ι : Lx →+* AlgebraicClosure v.K` carrying reader B's integral elements to integral elements over `v.Ô` (`iota` below
is one, over `FFBSDCurve.psiEquiv`), and any `g`, `σ` with `σ ∘ ι = ι ∘ g`:

* **`isInertia_iff`**: `IsInertia D x g ↔ inertia σ`;
* **`isGeomFrob_iff`**: `IsGeomFrob D x g ↔ geomFrob v.q σ` (`qv_eq`: reader B's `q_v` is OpenAI's `v.q`).

General tools (any fields): `root_coprime` (in characteristic `p` a root of unity has order prime to `p`),
`root_mem_range` (every root of unity of a field lies in the image of any separably closed subfield),
`root_or_zero` (a difference of roots of unity in characteristic `p` is `0` or a root of unity).
The direction "residue condition ⟹ roots of unity" is proved here; the converse uses OpenAI's own
`StatementComparison.LocalSetup.inertia_iff`/`geometric_iff` (`LocalFactors/InertiaInvariants.lean`, public).
-/

open Polynomial OAI.AlgebraicGeometry.FunctionFieldBSD LocalPoly

noncomputable section

namespace FFBSDResidue

section General

variable {L Ω : Type*} [Field L] [Field Ω]

/-- In characteristic `p` a root of unity has an order prime to `p`. -/
lemma root_coprime (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] {ζ : Ω} (h : Root ζ) :
    ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ζ ^ m = 1 := by
  obtain ⟨n, hn, hζ⟩ := h
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  refine ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at hm), hm, ?_⟩
  apply iterateFrobenius_inj Ω p a
  rw [iterateFrobenius_def, iterateFrobenius_def, one_pow, ← pow_mul, mul_comm]
  exact hζ

lemma Root.pow' {y : L} (h : Root y) (m : ℕ) : Root (y ^ m) := by
  obtain ⟨n, hn, hy⟩ := h
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]⟩

lemma Root.inv {y : L} (h : Root y) : Root y⁻¹ := by
  obtain ⟨n, hn, hy⟩ := h
  exact ⟨n, hn, by rw [inv_pow, hy, inv_one]⟩

/-- Roots of unity are integral over anything. -/
lemma root_isIntegralElem {A : Type*} [CommRing A] (f : A →+* L) {y : L} (h : Root y) :
    f.IsIntegralElem y := by
  obtain ⟨n, hn, hy⟩ := h
  exact ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [hy]⟩

/-- **Every root of unity of `Ω` comes from any separably closed `L ⊂ Ω`** (characteristic `p`). -/
lemma root_mem_range [IsSepClosed L] (ι : L →+* Ω) (p : ℕ) [Fact p.Prime] [CharP Ω p] {ζ : Ω}
    (h : Root ζ) : ∃ r : L, ι r = ζ ∧ Root r := by
  obtain ⟨m, hm, hpm, hζ⟩ := root_coprime p h
  have : CharP L p := ι.charP ι.injective p
  have hsep : (X ^ m - C (1 : L)).Separable := separable_X_pow_sub_C' p m 1 hpm one_ne_zero
  have hspl := IsSepClosed.splits_of_separable _ hsep
  have hne : (X ^ m - C (1 : Ω)) ≠ 0 := X_pow_sub_C_ne_zero hm 1
  have hroot : ζ ∈ ((X ^ m - C (1 : L)).map ι).roots := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, mem_roots hne]
    simp [hζ]
  rw [hspl.roots_map ι, Multiset.mem_map] at hroot
  obtain ⟨r, -, hr⟩ := hroot
  refine ⟨r, hr, m, hm, ι.injective ?_⟩
  rw [map_pow, hr, hζ, map_one]

/-- **In characteristic `p`, a difference of roots of unity is `0` or a root of unity.** -/
lemma root_or_zero (p : ℕ) [Fact p.Prime] [CharP L p] {a b : L} (ha : Root a) (hb : Root b) :
    a - b = 0 ∨ Root (a - b) := by
  let := (ZMod.castHom (dvd_refl p) L).toAlgebra
  let C := algebraicClosure (ZMod p) L
  have mem : ∀ {y : L}, Root y → y ∈ C := fun hy =>
    mem_algebraicClosure_iff.mpr (hy.integral (ZMod p)).isAlgebraic
  rcases eq_or_ne (a - b) 0 with h | h
  · exact Or.inl h
  · right
    have hz : (⟨a - b, C.sub_mem (mem ha) (mem hb)⟩ : C) ≠ 0 := fun h0 => h (congrArg Subtype.val h0)
    exact (root_of_algebraic (ZMod p) hz).map C.val.toRingHom

end General

open ReaderFFBSDB FFBSDCurve

variable {D : CurveData.{0}} (x : D.Place)

/-- reader B's `q_v` is OpenAI's `v.q`. -/
theorem qv_eq : D.qv x = (vOf D x).q := rfl

section Reader

variable {x}

lemma inB_root {y : Lx D x} (h : Root y) : InB D x y := root_isIntegralElem _ h

lemma inB_sub {a b : Lx D x} (ha : InB D x a) (hb : InB D x b) : InB D x (a - b) := by
  let := (intHom D x).toAlgebra
  exact IsIntegral.sub (R := ((D.hv x).adicCompletionIntegers D.K).toSubring) ha hb

lemma inB_pow {a : Lx D x} (ha : InB D x a) (n : ℕ) : InB D x (a ^ n) := by
  let := (intHom D x).toAlgebra
  exact IsIntegral.pow (R := ((D.hv x).adicCompletionIntegers D.K).toSubring) ha n

lemma inB_gal (g : Gx D x) {a : Lx D x} (ha : InB D x a) : InB D x (g a) := by
  have h := ha.map (g : Lx D x →+* Lx D x)
  have e : (g : Lx D x →+* Lx D x).comp (intHom D x) = intHom D x := by
    ext c
    exact congrArg Subtype.val (g.commutes (c : D.Kv x))
  rwa [e] at h

/-- Under reader B's residue condition with exponent `m`, `g` acts on roots of unity by `ζ ↦ ζ^{1/m}`. -/
lemma root_of_residue (p : ℕ) [Fact p.Prime] [CharP (Lx D x) p] (g : Gx D x) (m : ℕ)
    (hg : ∀ y, InB D x y → InMax D x ((g y) ^ m - y)) {r : Lx D x} (hr : Root r) : (g r) ^ m = r := by
  rcases root_or_zero p (Root.pow' (Root.map hr (g : Lx D x →+* Lx D x)) m) hr
    with h | h
  · exact sub_eq_zero.mp h
  · rcases (hg r (inB_root hr)).2 with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd (inB_root (Root.inv h)) h0

end Reader

variable {x}

/-- From reader B's residue condition to OpenAI's roots-of-unity condition. -/
theorem oai_of_reader (ι : Lx D x →+* AlgebraicClosure (vOf D x).K) (g : Gx D x) (σ : Gal (vOf D x).K)
    (hrel : ∀ y, σ (ι y) = ι (g y)) (m : ℕ) (hg : ∀ y, InB D x y → InMax D x ((g y) ^ m - y)) :
    ∀ ζ : AlgebraicClosure (vOf D x).K, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → (σ ζ) ^ m = ζ := by
  have : CharP (Lx D x) (base D).p := ι.charP ι.injective (base D).p
  intro ζ hζ
  obtain ⟨r, rfl, hr⟩ := root_mem_range ι (base D).p hζ
  rw [hrel, ← map_pow, root_of_residue (base D).p g m hg hr]

/-- From OpenAI's residue action (on the integral closure of `v.Ô` in `AlgebraicClosure v.K`) to reader B's. -/
theorem reader_of_residueAction (ι : Lx D x →+* AlgebraicClosure (vOf D x).K)
    (hint : ∀ y, InB D x y → IsIntegral (vOf D x).Ô (ι y)) (g : Gx D x) (σ : Gal (vOf D x).K)
    (hrel : ∀ y, σ (ι y) = ι (g y)) (m : ℕ) (hres : StatementComparison.residueAction (vOf D x) m σ) :
    ∀ y, InB D x y → InMax D x ((g y) ^ m - y) := by
  intro y hy
  have hz : InB D x ((g y) ^ m - y) := inB_sub (inB_pow (inB_gal g hy) m) hy
  refine ⟨hz, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hinv⟩ := hcon
  obtain ⟨y', hy', hnu⟩ := hres ⟨ι y, hint y hy⟩
  apply hnu
  refine isUnit_iff_exists_inv.mpr ⟨⟨ι ((g y) ^ m - y)⁻¹, hint _ hinv⟩, Subtype.ext ?_⟩
  change (y'.val ^ m - ι y) * ι ((g y) ^ m - y)⁻¹ = 1
  rw [hy', hrel, ← map_pow, ← map_sub, ← map_mul, mul_inv_cancel₀ hne, map_one]

/-- **Reader B's inertia is OpenAI's.** -/
theorem isInertia_iff (ι : Lx D x →+* AlgebraicClosure (vOf D x).K) (hint : ∀ y, InB D x y → IsIntegral (vOf D x).Ô (ι y))
    (g : Gx D x) (σ : Gal (vOf D x).K) (hrel : ∀ y, σ (ι y) = ι (g y)) :
    IsInertia D x g ↔ inertia σ := by
  have e1 : IsInertia D x g ↔ ∀ y, InB D x y → InMax D x ((g y) ^ 1 - y) := by
    simp only [pow_one]; rfl
  rw [e1, ← geomFrob_one _ σ]
  constructor
  · exact oai_of_reader ι g σ hrel 1
  · intro h
    exact reader_of_residueAction ι hint g σ hrel 1
      ((StatementComparison.LocalSetup.inertia_iff (vOf D x) σ).mpr ((geomFrob_one _ σ).mp h))

/-- **Reader B's geometric Frobenius is OpenAI's.** -/
theorem isGeomFrob_iff (ι : Lx D x →+* AlgebraicClosure (vOf D x).K) (hint : ∀ y, InB D x y → IsIntegral (vOf D x).Ô (ι y))
    (g : Gx D x) (σ : Gal (vOf D x).K) (hrel : ∀ y, σ (ι y) = ι (g y)) :
    IsGeomFrob D x g ↔ geomFrob (vOf D x).q σ := by
  constructor
  · exact oai_of_reader ι g σ hrel _
  · intro h
    exact reader_of_residueAction ι hint g σ hrel _
      ((StatementComparison.LocalSetup.geometric_iff (vOf D x) σ).mpr h)

end FFBSDResidue
