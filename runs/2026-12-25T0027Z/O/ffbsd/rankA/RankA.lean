import Closure.FFBSDLocalPolyA
import Closure.FFBSDResidueModelA
import Closure.FFBSDEulerB
import Closure.FFBSDRankSplitA
import Closure.FFBSDLocalA
import Closure.FFCurveSepT

/-!
# O176 FunctionFieldBSD: reader A's rank claim from OpenAI's frozen `TheoremA` (piece (a7), global half)

Run 2026-12-25T0027Z, the last piece of `runs/2026-12-24T2227Z/O/ffbsd/rankA/RANK_A_ROUTE.md`.

* `localPolyZ_map` (general): if reader A's `localPolyQl` is `Q ⊗ ℚ_ℓ` for a rational `Q` and SOME integer polynomial
  maps to it, then reader A's `localPolyZ` (a choice) maps to `Q` in `ℂ`.
* `int_iff` (general): an image in `ℚ_ℓ[X]` of a rational polynomial comes from `ℤ[X]` iff the rational one does.
* `localPolyQl_rat` and **`hint_iff`** (over ANY reader-B curve as below): reader A's `localPolyQl` at `w x` is OpenAI's
  `P(q_x X)` over `ℚ_ℓ`, so reader A's integrality hypothesis says exactly that OpenAI's frozen `P(q_x X)` has integer
  coefficients (a statement about OpenAI's objects alone, not about reader A's definitions).
* `factor_eq` (over ANY reader-B curve with reader-A places `w`, completions `c` preserving the unit ball and
  `#k(w x) = q_x`): reader A's Euler factor at `w x` is OpenAI's `BSD.atShift q_x (P x) s`, for every local choice of
  reader A whose `localPolyQl` has integer coefficients (`FFBSDLocalPolyA.localPolyQl_eq`,
  `FFBSDLocalB.reader_localPoly`).
* `lfun_eq_euler`: reader A's `Lfun ℓ A c` IS OpenAI's Euler product `FFBSDLRank.euler (base D) P` at every `s`
  (Lean's `tprod`, reindexed along `places D` and `w`).
* `rank_eq`: reader A's `rank_ℤ A(K)` is OpenAI's `BSD.rank` of the model `G` of `avB e A`.
* **`rank_order_A`** (reader A's setting, universe 0, the model curve of run 1427Z): the order part of reader A's rank
  claim (`FFBSDRankSplitA.rank_iff_A`) from `TheoremA`.
* **`reading_ffbsd_rank_A_of_conv`**: reader A's rank claim at universe 0 from `TheoremA`, given two background facts
  that reader A's definitions rely on and the brief states as known ("a polynomial with integer coefficients,
  independent of ℓ ≠ p"; "absolutely convergent for Re s > 3/2"): the integrality of every local factor (`hint`;
  without it reader A's `localPolyZ` is its junk value `1`) and the convergence part (`hconv`, as for reader B).
  `TheoremA` states neither: OpenAI's `IsLocalPoly` gives `P ∈ ℚ[X]` only.
-/

noncomputable section

namespace FFBSDRankA

open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD ReaderFFBSDB FFBSDCurve
open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory
open Polynomial

attribute [local instance] FFBSDLocalB.locAlg

/-- **Reader A's `localPolyZ` maps to `Q` in `ℂ`** when `localPolyQl = Q ⊗ ℚ_ℓ` and some integer polynomial maps to
`localPolyQl` (general, every universe). -/
theorem localPolyZ_map {K : Type*} [Field K] (ℓ : ℕ) [Fact ℓ.Prime] (A : ReaderFFBSDA.AbelianVariety K)
    {v : ReaderFFBSDA.Place K} (cv : ReaderFFBSDA.LocalChoice v) (Q : Polynomial ℚ)
    (hQ : ReaderFFBSDA.localPolyQl ℓ A cv = Q.map (algebraMap ℚ ℚ_[ℓ]))
    (hint : ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A cv) :
    (ReaderFFBSDA.localPolyZ ℓ A cv).map (Int.castRingHom ℂ) = Q.map (algebraMap ℚ ℂ) := by
  unfold ReaderFFBSDA.localPolyZ
  rw [dif_pos hint]
  have hZ := hint.choose_spec
  have h1 : (hint.choose.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) = Q.map (algebraMap ℚ ℚ_[ℓ]) := by
    rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℚ_[ℓ]).comp (Int.castRingHom ℚ)) (Int.castRingHom ℚ_[ℓ]),
      hZ, hQ]
  have h2 : hint.choose.map (Int.castRingHom ℚ) = Q :=
    Polynomial.map_injective (algebraMap ℚ ℚ_[ℓ]) (algebraMap ℚ ℚ_[ℓ]).injective h1
  rw [← h2, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]

/-- An image in `ℚ_ℓ[X]` of a rational polynomial `Q` comes from `ℤ[X]` iff `Q` does (general). -/
theorem int_iff (ℓ : ℕ) [Fact ℓ.Prime] (Q : Polynomial ℚ) (L : Polynomial ℚ_[ℓ]) (hQ : L = Q.map (algebraMap ℚ ℚ_[ℓ])) :
    (∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = L) ↔ ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ) = Q := by
  have hm : ∀ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = (Z.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) :=
    fun Z => by
      rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℚ_[ℓ]).comp (Int.castRingHom ℚ)) (Int.castRingHom ℚ_[ℓ])]
  subst hQ
  constructor
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, Polynomial.map_injective (algebraMap ℚ ℚ_[ℓ]) (algebraMap ℚ ℚ_[ℓ]).injective ((hm Z).symm.trans hZ)⟩
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, (hm Z).trans (by rw [hZ])⟩

section Curve

variable {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)
  (G : AGp (AlgebraicGeometry.Sp D.K)) (he : G.over = (FFBSDTransA.avB e A).X)
  (hg : (he ▸ G.overGrp : CategoryTheory.GrpObj (FFBSDTransA.avB e A).X) = (FFBSDTransA.avB e A).grp)
  (ℓ : ℕ) [Fact ℓ.Prime]
  (w : D.Place ≃ ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))
  (hv : ∀ x (z : (w x).Kv), Valued.v (c x z) ≤ 1 ↔ Valued.v z ≤ 1)
  (hq : ∀ x, (w x).card = D.qv x)

include he hg hc hv hq in
/-- **Reader A's `localPolyQl` at `w x` is OpenAI's `P(q_x X)`**, base-changed to `ℚ_ℓ`, for every local choice. -/
theorem localPolyQl_rat (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (P : Polynomial ℚ) (x : D.Place)
    (hP : IsLocalPoly G (vOf D x).K (vOf D x).q P) (cA : ReaderFFBSDA.LocalChoice (w x)) :
    ReaderFFBSDA.localPolyQl ℓ A cA = (P.comp (C ((vOf D x).q : ℚ) * X)).map (algebraMap ℚ ℚ_[ℓ]) := by
  obtain ⟨τF, hOver, hGF⟩ := cA.hfrob
  have hF : IsGeomFrob D x (FFBSDShaGen.galvE D w c x τF) :=
    (FFBSDResidueA.frob_iff D w c hv x (hq x) τF).mp hGF
  have hQl := FFBSDLocalPolyA.localPolyQl_eq D e A G he hg ℓ w c hc hv a hℓ x cA τF hOver
  have hR := FFBSDLocalB.reader_localPoly x G (FFBSDTransA.avB e A) he hg ℓ a hℓ P hP
    (FFBSDShaGen.galvE D w c x τF) hF
    (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x))
  have hq0 : 0 < (vOf D x).q := Nat.card_pos
  have hq0' : ((vOf D x).q : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hq0.ne'
  have hL := FFBSDLocalB.comp_inv _ _ hq0' hR
  rw [hQl, hL, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, map_natCast (algebraMap ℚ ℚ_[ℓ])]

include he hg hc hv hq in
/-- **Reader A's integrality hypothesis is a statement about OpenAI's frozen polynomials alone**: some integer
polynomial maps to reader A's `localPolyQl` at `w x` iff OpenAI's `P(q_x X)` has integer coefficients. -/
theorem hint_iff (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (P : Polynomial ℚ) (x : D.Place)
    (hP : IsLocalPoly G (vOf D x).K (vOf D x).q P) (cA : ReaderFFBSDA.LocalChoice (w x)) :
    (∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A cA) ↔
      ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ) = P.comp (C ((vOf D x).q : ℚ) * X) :=
  int_iff ℓ _ _ (localPolyQl_rat D e A G he hg ℓ w c hc hv hq a hℓ P x hP cA)

include he hg hc hv hq in
/-- **Reader A's Euler factor at `w x` is OpenAI's** `BSD.atShift q_x (P x) s`, for every local choice of reader A
whose `localPolyQl` has integer coefficients. -/
theorem factor_eq (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (P : Polynomial ℚ) (x : D.Place)
    (hP : IsLocalPoly G (vOf D x).K (vOf D x).q P) (cA : ReaderFFBSDA.LocalChoice (w x))
    (hint : ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A cA) (s : ℂ) :
    ((ReaderFFBSDA.localPolyZ ℓ A cA).map (Int.castRingHom ℂ)).eval (((w x).card : ℂ) ^ (-s)) =
      BSD.atShift (vOf D x).q P s := by
  have hq0 : 0 < (vOf D x).q := Nat.card_pos
  rw [localPolyZ_map ℓ A cA _ (localPolyQl_rat D e A G he hg ℓ w c hc hv hq a hℓ P x hP cA) hint,
    Polynomial.map_comp, eval_comp, Polynomial.map_mul, map_C, map_X, eval_mul,
    eval_C, eval_X, map_natCast (algebraMap ℚ ℂ), hq x, show D.qv x = (vOf D x).q from rfl, FFBSDLocalB.mul_cpow _ hq0]
  rfl

include he hg hc hv hq in
/-- **Reader A's L-function is OpenAI's Euler product**, at every `s`, for every family of local choices whose
`localPolyQl` have integer coefficients. -/
theorem lfun_eq_euler (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (P : (base D).V → Polynomial ℚ)
    (hP : BSD.LocalPolynomials (base D) G P) (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v)) (s : ℂ) :
    ReaderFFBSDA.Lfun ℓ A cf s = FFBSDLRank.euler (base D) P s := by
  unfold ReaderFFBSDA.Lfun FFBSDLRank.euler
  refine (((places D).trans w).tprod_eq _).symm.trans (tprod_congr fun v => ?_)
  exact congrArg (·⁻¹)
    (factor_eq D e A G he hg ℓ w c hc hv hq a hℓ (P v) (places D v) (hP v) (cf _) (hint _) s)

end Curve

/-- **Reader A's `rank_ℤ A(K)` is OpenAI's `BSD.rank`** of a model `G` of `avB e A`. -/
theorem rank_eq {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)
    (G : AGp (AlgebraicGeometry.Sp D.K)) (he : G.over = (FFBSDTransA.avB e A).X)
    (hg : (he ▸ G.overGrp : CategoryTheory.GrpObj (FFBSDTransA.avB e A).X) = (FFBSDTransA.avB e A).grp) :
    ReaderFFBSDA.rankAK A = BSD.rank (base D) G := by
  have hφ : e.symm.toRingHom.comp e.toRingHom = algebraMap D.K D.K := by
    ext b; simp
  let E : ReaderFFBSDA.PtsAdd A (RingHom.id K) ≃+ G.ratPt :=
    ((FFBSDTransA.pushEquiv A (RingHom.id K) e.symm.toRingHom e.symm (RingHom.comp_id _)).trans
      (FFBSDTransA.ptsEquiv e A e.symm.toRingHom hφ)).trans
      (FFBSDEulerB.ratEquiv G (FFBSDTransA.avB e A) he hg).symm
  rw [show BSD.rank (base D) G = Module.finrank ℤ G.ratPt from rfl]
  exact E.toIntLinearEquiv.finrank_eq

/-- Reader A's `ℓ ≠ char K` makes `ℓ` invertible in the model's function field. -/
theorem cast_ne_zero {K L : Type*} [Field K] [Field L] (e : L ≃+* K) (ℓ : ℕ) [hl : Fact ℓ.Prime]
    (hℓ : ℓ ≠ ringChar K) : (ℓ : L) ≠ 0 := by
  intro h0
  have h1 : (ℓ : K) = 0 := by rw [← map_natCast e, h0, map_zero]
  have hd : ringChar K ∣ ℓ := (ringChar.spec K ℓ).mp h1
  rcases (Nat.dvd_prime hl.out).mp hd with h | h
  · exact CharP.ringChar_ne_one h
  · exact hℓ h.symm

/-- **The order part of reader A's rank claim over ANY reader-B curve** with reader-A places `w`, completions `c`
(preserving the unit ball, extending `e⁻¹`) and `#k(w x) = q_x`, from OpenAI's frozen `TheoremA`. -/
theorem rank_order_of_curve {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K)
    (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]
    (w : D.Place ≃ ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
    (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))
    (hv : ∀ x (z : (w x).Kv), Valued.v (c x z) ≤ 1 ↔ Valued.v z ≤ 1)
    (hq : ∀ x, (w x).card = D.qv x) (hℓ : (ℓ : D.K) ≠ 0)
    (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v)) :
    ∃ (c0 : ℝ) (f : ℂ → ℂ), MeromorphicOn f Set.univ ∧ (∀ s : ℂ, c0 < s.re → f s = ReaderFFBSDA.Lfun ℓ A cf s) ∧
      meromorphicOrderAt f 1 = ((ReaderFFBSDA.rankAK A : ℕ) : ℤ) := by
  have := TheoremA.functionBSD
  set AB := FFBSDTransA.avB e A with hAB
  have := AB.proper
  have := AB.geomInt
  obtain ⟨G, hG, he, hg⟩ := TheoremA.coverage (k := D.K) AB.X
  have hC := TheoremA.bsd (base D) G hG
  obtain ⟨P, hP, -⟩ := hC.polynomials
  obtain ⟨c0, g, hgm, hgE⟩ := FFBSDLRank.exists_continuation (base D) G hG P hP
  refine ⟨c0, g, hgm, fun s hs => (hgE s hs).trans ?_, ?_⟩
  · exact (lfun_eq_euler D e A G he hg ℓ w c hc hv hq hG hℓ P hP cf hint s).symm
  · rw [(FFBSDLRank.order_and_leading (base D) G hG P hP g hgm c0 hgE).1, rank_eq D e A G he hg]

open FFBSDLocalA FFBSDCurveA FFCurveFin IntermediateField in
/-- **The order part of reader A's rank claim, from OpenAI's frozen `TheoremA`** (universe 0, reader A's setting,
through the model curve of run 1427Z): for every family of local choices whose local factors have integer
coefficients, some meromorphic `f` agrees with reader A's `Lfun` on a right half-plane and has order `rank_ℤ A(K)` at
`1`. -/
theorem rank_order_A (Fq K : Type) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v)) :
    ∃ (c0 : ℝ) (f : ℂ → ℂ), MeromorphicOn f Set.univ ∧ (∀ s : ℂ, c0 < s.re → f s = ReaderFFBSDA.Lfun ℓ A cf s) ∧
      meromorphicOrderAt f 1 = ((ReaderFFBSDA.rankAK A : ℕ) : ℤ) := by
  obtain ⟨t, ht, hfd, hsep⟩ := exists_sepT Fq K
  haveI := hfd
  haveI := hsep
  exact rank_order_of_curve (curveData (modelBase t ht hconst)) (modelKB t ht hconst) A ℓ
    (placeEquivK t ht hconst) (complK t ht hconst) (complK_toKv t ht hconst)
    (FFBSDResidueModelA.complK_le_one_iff t ht hconst) (FFBSDResidueModelA.card_eq t ht hconst)
    (cast_ne_zero (modelKB t ht hconst) ℓ hℓ) cf hint

/-- **Reader A's rank claim at universe 0, from OpenAI's frozen `TheoremA`**, given the integrality of reader A's
local factors (`hint`) and reader A's convergence part (`hconv`), both background facts of the brief. -/
theorem reading_ffbsd_rank_A_of_conv (Fq K : Type) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v))
    (hconv : ∃ P Q : Polynomial ℂ, ReaderFFBSDA.IsRatContinuation (ReaderFFBSDA.Lfun ℓ A cf) (Nat.card Fq) P Q) :
    ∃ P Q : Polynomial ℂ, ReaderFFBSDA.IsRatContinuation (ReaderFFBSDA.Lfun ℓ A cf) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ReaderFFBSDA.ratFn (Nat.card Fq) P Q) 1 = ((ReaderFFBSDA.rankAK A : ℕ) : ℤ) :=
  (FFBSDRankSplitA.rank_iff_A _ _ (FFBSDRankSplitA.card_ne_zero Fq) _).mpr
    ⟨rank_order_A Fq K hconst A ℓ hℓ cf hint, hconv⟩

end FFBSDRankA
