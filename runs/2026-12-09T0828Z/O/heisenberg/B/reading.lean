import Mathlib

open scoped ENNReal ComplexOrder
open Filter Topology

namespace ReaderHB

noncomputable section

/-! ## The Hilbert space and elementary operators -/

/-- Lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Local dimension `2S+1 = twoS + 1`; the basis vector `e_m` is indexed by `k : Fin (twoS+1)`
with `m = k - S`. -/
abbrev Loc (twoS : ℕ) := Fin (twoS + 1)

/-- Configurations: finitely many sites differ from the reference `k = 0` (that is `m = -S`). -/
abbrev Cfg (d twoS : ℕ) := Site d →₀ Loc twoS

/-- The Hilbert space `ℓ²(Cfg)`: the incomplete infinite tensor product of `ℂ^{2S+1}` with
reference vector `e_{-S}` at every site. -/
abbrev HS (d twoS : ℕ) := lp (fun _ : Cfg d twoS => ℂ) 2

section PartialIso

variable {α : Type*}

lemma memlp_pc (P : α → Prop) [DecidablePred P] (u : α → α)
    (hu : ∀ a b, P a → P b → u a = u b → a = b) (ψ : lp (fun _ : α => ℂ) 2) :
    Memℓp (fun a => if P a then ψ (u a) else 0) 2 := by
  apply memℓp_gen
  have hs : Summable fun a : α => ‖ψ a‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff (by simp)).1 (lp.memℓp ψ)
  have hinj : Function.Injective (fun a : (↥{a | P a}) => u a.1) := by
    intro a b h
    exact Subtype.ext (hu _ _ a.2 b.2 h)
  have h1 : Summable fun a : (↥{a | P a}) => ‖ψ (u a.1)‖ ^ (2 : ℝ≥0∞).toReal :=
    hs.comp_injective hinj
  have h2 := (summable_subtype_iff_indicator (s := {a | P a})
    (f := fun a => ‖ψ (u a)‖ ^ (2 : ℝ≥0∞).toReal)).1 h1
  refine h2.congr (fun a => ?_)
  by_cases h : P a <;> simp [Set.indicator, h]

/-- The partial isometry `ψ ↦ 1_P · ψ ∘ u` (with `u` injective on `P`). -/
def pc (P : α → Prop) [DecidablePred P] (u : α → α)
    (hu : ∀ a b, P a → P b → u a = u b → a = b) :
    lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun a => if P a then ψ (u a) else 0, memlp_pc P u hu ψ⟩
      map_add' := by
        intro ψ φ; ext a
        show (if P a then (ψ + φ) (u a) else 0) = (if P a then ψ (u a) else 0) + (if P a then φ (u a) else 0)
        by_cases h : P a <;> simp [h]
      map_smul' := by
        intro c ψ; ext a; by_cases h : P a <;> simp [h] }
    1 (by
      intro ψ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      show ‖(⟨fun a => if P a then ψ (u a) else 0, memlp_pc P u hu ψ⟩ : lp (fun _ : α => ℂ) 2)‖ ≤ ‖ψ‖
      refine lp.norm_le_of_tsum_le (by simp) (norm_nonneg _) ?_
      have hs : Summable fun a : α => ‖ψ a‖ ^ (2 : ℝ≥0∞).toReal :=
        (memℓp_gen_iff (by simp)).1 (lp.memℓp ψ)
      have hinj : Function.Injective (fun a : (↥{a | P a}) => u a.1) := by
        intro a b h
        exact Subtype.ext (hu _ _ a.2 b.2 h)
      have h3 := tsum_comp_le_tsum_of_inj hs (fun a => by positivity) hinj
      have h4 : ∑' a : α, ‖(if P a then ψ (u a) else 0)‖ ^ (2 : ℝ≥0∞).toReal
          = ∑' a : (↥{a | P a}), ‖ψ (u a.1)‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [tsum_subtype (s := {a | P a}) (f := fun a => ‖ψ (u a)‖ ^ (2 : ℝ≥0∞).toReal)]
        refine tsum_congr (fun a => ?_)
        by_cases h : P a <;> simp [Set.indicator, h]
      calc ∑' a : α, ‖(if P a then ψ (u a) else 0)‖ ^ (2 : ℝ≥0∞).toReal
          = ∑' a : (↥{a | P a}), ‖ψ (u a.1)‖ ^ (2 : ℝ≥0∞).toReal := h4
        _ ≤ ∑' a, ‖ψ a‖ ^ (2 : ℝ≥0∞).toReal := h3
        _ = ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := (lp.norm_rpow_eq_tsum (by simp) ψ).symm)

end PartialIso

/-! ## Single-site operators on `ℓ²(Cfg)` -/

section Model

variable (d twoS : ℕ)

/-- The matrix unit `|i⟩⟨j|` acting at site `x` (identity elsewhere):
`(E ψ)(τ) = [τ x = i] ψ(τ with τ x := j)`; it maps `δ_σ` (with `σ x = j`) to `δ_{σ[x:=i]}`. -/
def elemOp (x : Site d) (i j : Loc twoS) : HS d twoS →L[ℂ] HS d twoS :=
  pc (fun τ : Cfg d twoS => τ x = i) (fun τ => τ.update x j) (by
    intro a b ha hb h
    refine Finsupp.ext fun y => ?_
    by_cases hy : y = x
    · subst hy; rw [ha, hb]
    · have := congrArg (fun f : Cfg d twoS => f y) h
      simpa [Finsupp.coe_update, Function.update_of_ne hy] using this)

/-- The operator `a` (a matrix in the basis `(e_k)`) acting at site `x`: `∑ a_{ij} |i⟩⟨j|`. -/
def siteCLM (x : Site d) (a : Matrix (Loc twoS) (Loc twoS) ℂ) : HS d twoS →L[ℂ] HS d twoS :=
  ∑ i, ∑ j, a i j • elemOp d twoS x i j

/-- `S = twoS / 2`. -/
def Sval : ℝ := (twoS : ℝ) / 2

/-- The magnetic quantum number `m = k - S` of the basis vector with index `k`. -/
def mval (k : Loc twoS) : ℝ := ((k : ℕ) : ℝ) - Sval twoS

/-- `S^z e_m = m e_m`. -/
def Sz : Matrix (Loc twoS) (Loc twoS) ℂ := Matrix.diagonal fun k => ((mval twoS k : ℝ) : ℂ)

/-- `S^+ e_m = √(S(S+1) - m(m+1)) e_{m+1}`: matrix entry `(i,j)` is nonzero only for `i = j+1`;
`S^+ e_S = 0` because there is no row `j+1` for `j = 2S`. -/
def Sp : Matrix (Loc twoS) (Loc twoS) ℂ := fun i j =>
  if (i : ℕ) = (j : ℕ) + 1 then
    ((Real.sqrt (Sval twoS * (Sval twoS + 1) - mval twoS j * (mval twoS j + 1)) : ℝ) : ℂ)
  else 0

/-- `S^- = (S^+)^*`. -/
def Sm : Matrix (Loc twoS) (Loc twoS) ℂ := (Sp twoS).conjTranspose

/-- `S^x = (S^+ + S^-)/2`. -/
def Sx : Matrix (Loc twoS) (Loc twoS) ℂ := (1 / 2 : ℂ) • (Sp twoS + Sm twoS)

/-- `S^y = (S^+ - S^-)/(2i)`. -/
def Sy : Matrix (Loc twoS) (Loc twoS) ℂ := (1 / (2 * Complex.I)) • (Sp twoS - Sm twoS)

/-- The three spin components, `0 ↦ x`, `1 ↦ y`, `2 ↦ z`. -/
def spinComp (a : Fin 3) : Matrix (Loc twoS) (Loc twoS) ℂ :=
  match a with
  | 0 => Sx twoS
  | 1 => Sy twoS
  | 2 => Sz twoS

/-- Unit vector `e_i` of `ℤ^d`. -/
def ebas (i : Fin d) : Site d := Pi.single i 1

/-- Free-boundary Hamiltonian `H_Λ = -∑_{{x,y}⊂Λ, |x-y|₁=1} ∑_a S^a_x S^a_y`.  Every unordered
nearest-neighbour edge is `{x, x+e_i}` for a unique `x` and a unique `i`, so summing over `x ∈ Λ`,
`i : Fin d` with `x + e_i ∈ Λ` counts each edge exactly once. -/
def ham (Λ : Finset (Site d)) : HS d twoS →L[ℂ] HS d twoS :=
  -∑ x ∈ Λ, ∑ i : Fin d,
    if x + ebas d i ∈ Λ then
      ∑ a : Fin 3, siteCLM d twoS x (spinComp twoS a) * siteCLM d twoS (x + ebas d i) (spinComp twoS a)
    else 0

/-- The box `{x : |x_i| ≤ k for all i}`. -/
def box (k : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(k : ℤ)) k

/-- `τ_t^Λ(A) = e^{itH_Λ} A e^{-itH_Λ}` as an operator on `ℓ²(Cfg)`. -/
def evolveFin (Λ : Finset (Site d)) (t : ℝ) (A : HS d twoS →L[ℂ] HS d twoS) :
    HS d twoS →L[ℂ] HS d twoS :=
  NormedSpace.exp ((Complex.I * t) • ham d twoS Λ) * A *
    NormedSpace.exp (-((Complex.I * t) • ham d twoS Λ))

/-! ## The quasi-local algebra -/

/-- All single-site operators `ι_x(a)`, `x ∈ ℤ^d`, `a ∈ M_{2S+1}(ℂ)`. -/
def siteGens : Set (HS d twoS →L[ℂ] HS d twoS) :=
  Set.range fun p : Site d × Matrix (Loc twoS) (Loc twoS) ℂ => siteCLM d twoS p.1 p.2

/-- The quasi-local algebra: norm closure in `B(ℓ²(Cfg))` of the *-algebra generated by all
single-site operators (= the union of the local algebras `𝒜_F`). -/
def QLAlg : StarSubalgebra ℂ (HS d twoS →L[ℂ] HS d twoS) :=
  (StarAlgebra.adjoin ℂ (siteGens d twoS)).topologicalClosure

/-- The algebra `𝒜` as a type (a C*-algebra, with the operator norm). -/
abbrev QL := ↥(QLAlg d twoS)

/-- The single-site operator `ι_x(a)` as an element of `𝒜`. -/
def siteOp (x : Site d) (a : Matrix (Loc twoS) (Loc twoS) ℂ) : QL d twoS :=
  ⟨siteCLM d twoS x a,
    (StarSubalgebra.le_topologicalClosure _)
      (StarAlgebra.subset_adjoin ℂ _ ⟨(x, a), rfl⟩)⟩

/-- `S_0^z ∈ 𝒜`. -/
def Sz0 : QL d twoS := siteOp d twoS 0 (Sz twoS)

/-! ## Dynamics, translations, states, KMS -/

open scoped Classical in
/-- The dynamics: `τ_t(A)` is the norm limit (in `k`) of `τ_t^{box k}(A)` when that limit exists
in `𝒜`; junk value `0` otherwise (see `reading_dynamics`: the limit always exists). -/
def tau (t : ℝ) (A : QL d twoS) : QL d twoS :=
  if h : ∃ C : QL d twoS,
      Tendsto (fun k : ℕ => evolveFin d twoS (box d k) t (A : HS d twoS →L[ℂ] HS d twoS)) atTop
        (𝓝 (C : HS d twoS →L[ℂ] HS d twoS)) then h.choose else 0

/-- The lattice shift of a configuration: `(shiftCfg x τ)(y) = τ(y - x)`. -/
def shiftCfg (x : Site d) (τ : Cfg d twoS) : Cfg d twoS :=
  Finsupp.equivMapDomain (Equiv.addRight x) τ

lemma shiftCfg_injective (x : Site d) : Function.Injective (shiftCfg d twoS x) := by
  intro a b h
  refine Finsupp.ext fun y => ?_
  have := congrArg (fun f : Cfg d twoS => f (y + x)) h
  simpa [shiftCfg, Finsupp.equivMapDomain_apply] using this

/-- The unitary implementing the translation by `x` on `ℓ²(Cfg)`: `V_x δ_τ = δ_{shift x τ}`. -/
def shiftOp (x : Site d) : HS d twoS →L[ℂ] HS d twoS :=
  pc (fun _ => True) (shiftCfg d twoS (-x)) (fun _ _ _ _ h => shiftCfg_injective d twoS (-x) h)

open scoped Classical in
/-- Translation `T_x(A) = V_x A V_x^{-1}` (`V_x^{-1} = V_{-x}`), an automorphism of `𝒜`;
junk value `0` if the conjugate were not in `𝒜` (see `reading_translation`). -/
def transl (x : Site d) (A : QL d twoS) : QL d twoS :=
  if h : ∃ C : QL d twoS, (C : HS d twoS →L[ℂ] HS d twoS) =
      shiftOp d twoS x * (A : HS d twoS →L[ℂ] HS d twoS) * shiftOp d twoS (-x) then h.choose else 0

/-- A state: positive normalized linear functional on `𝒜`. -/
def IsState (ω : QL d twoS →ₗ[ℂ] ℂ) : Prop :=
  (∀ A : QL d twoS, 0 ≤ ω (star A * A)) ∧ ω 1 = 1

/-- Translation invariance: `ω ∘ T_x = ω` for all `x`. -/
def IsTransInv (ω : QL d twoS →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : Site d) (A : QL d twoS), ω (transl d twoS x A) = ω A

/-- The β-KMS condition (eq:kms-definition), literally. -/
def IsKMS (β : ℝ) (ω : QL d twoS →ₗ[ℂ] ℂ) : Prop :=
  ∀ A B : QL d twoS, ∃ F : ℂ → ℂ,
    (∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ M) ∧
    ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} ∧
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im ∧ z.im < β} ∧
    ∀ t : ℝ, F (t : ℂ) = ω (A * tau d twoS t B) ∧
      F ((t : ℂ) + Complex.I * (β : ℂ)) = ω (tau d twoS t B * A)

/-- The existence of the dynamics, asserted by the source (norm limit along boxes, independent of
the exhausting sequence of finite sets): kept out of `reading_main`. -/
theorem reading_dynamics (t : ℝ) (A : QL d twoS) :
    ∃ C : QL d twoS, ∀ Λ : ℕ → Finset (Site d), Monotone Λ → (∀ x, ∃ k, x ∈ Λ k) →
      Tendsto (fun k : ℕ => evolveFin d twoS (Λ k) t (A : HS d twoS →L[ℂ] HS d twoS)) atTop
        (𝓝 (C : HS d twoS →L[ℂ] HS d twoS)) := sorry

/-- Translations preserve `𝒜` (so `transl` is not junk). -/
theorem reading_translation (x : Site d) (A : QL d twoS) :
    ∃ C : QL d twoS, (C : HS d twoS →L[ℂ] HS d twoS) =
      shiftOp d twoS x * (A : HS d twoS →L[ℂ] HS d twoS) * shiftOp d twoS (-x) := sorry

/-- Theorem `thm:main`. `twoS = 2S ≥ 1`. -/
theorem reading_main : ∀ d : ℕ, 3 ≤ d → ∀ twoS : ℕ, 1 ≤ twoS →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ ω : QL d twoS →ₗ[ℂ] ℂ, IsState d twoS ω ∧ IsKMS d twoS β ω ∧ IsTransInv d twoS ω ∧
        Sval twoS / 4 ≤ (ω (Sz0 d twoS)).re := sorry

end Model

/-!
## Choices and ambiguities (reader B)

* Algebra `𝒜`.  Built concretely: Hilbert space `ℓ²(Cfg)`, `Cfg = ℤ^d →₀ Fin(2S+1)` (configurations
  differing from the all-`e_{-S}` reference at finitely many sites) = incomplete infinite tensor
  product of `ℂ^{2S+1}` with reference vector `e_{-S}`.  The matrix unit `|i⟩⟨j|` at site `x`
  is the partial isometry `elemOp` (bounded, proved via `pc`); `siteCLM x a = ∑ a_ij |i⟩⟨j|`.
  `QLAlg` = norm closure of the *-algebra generated by all `siteCLM x a`.  That *-algebra is
  `⋃_F ⊗_{x∈F} M_{2S+1}` (operators at distinct sites commute, `ι_x(a)ι_x(b) = ι_x(ab)`), embedded by
  adjoining identity factors.  Each `𝒜_F` is a simple finite-dimensional algebra acting nonzero-ly, so its
  representation is faithful and isometric, and compatible with the embeddings; the closure of an
  increasing union of C*-algebras in a faithful representation is its norm completion.  Any other
  realization of `𝒜` (any faithful representation, since `𝒜` is a simple UHF-type algebra) gives an
  isomorphic C*-algebra with the same dynamics, translations, states, so the claim does not change.
  I did not prove these structural facts in Lean (only definitions); only the three `sorry`s below.
* Dynamics.  `tau t A` = `limit` (existence-checked, `dite`, junk `0` if no limit in `𝒜`) of
  `e^{itH_Λk} A e^{-itH_Λk}` along boxes `Λ_k = [-k,k]^d`, for every `A ∈ 𝒜` (the source uses the
  extension to all of `𝒜`).  `reading_dynamics` records the source's assertion that the limit exists in
  `𝒜` and is independent of any increasing exhaustion by finite sets; it is NOT a hypothesis of
  `reading_main`.  Because `reading_dynamics` is unproved here, `tau` is only as good as it; if it were
  false the KMS condition would be about the junk `0`.
* Translations.  `T_x(A) = V_x A V_{-x}`, `V_x δ_τ = δ_{τ shifted by x}`; `T_x(ι_y a) = ι_{y+x} a`.
  `transl` uses `dite` with junk `0`; `reading_translation` says conjugates stay in `𝒜`.
* Spin: `S = twoS/2`, `twoS ≥ 1`; basis `e_m` is index `k : Fin (twoS+1)`, `m = k - S`
  (so `k = 0` is `m = -S`); `S^+` has entries `(k+1,k) = √(S(S+1)-m(m+1))` (nonnegative real), `S^- = (S^+)ᴴ`,
  `S^x = (S^+ + S^-)/2`, `S^y = (S^+ - S^-)/(2i)`, `S^z = diag(m)`.
* Hamiltonian: free boundary, coupling one, sign minus (ferromagnet), each unordered edge once:
  edges are `{x, x+e_i}`, `i : Fin d`, both endpoints in `Λ`; the sum over `a` is over `x,y,z`.
* States: linear functionals `𝒜 →ₗ[ℂ] ℂ` with `0 ≤ ω(A*A)` (complex order, so real and nonnegative) and
  `ω(1)=1`; continuity is automatic for positive functionals on a unital C*-algebra.
* KMS: literally (eq:kms-definition): `F` bounded on the closed strip `0 ≤ Im z ≤ β`, continuous there,
  differentiable (= analytic, open set) on `0 < Im z < β`, `F(t) = ω(A τ_t(B))`, `F(t+iβ) = ω(τ_t(B) A)`.
  `F` may depend on `(A,B)`.  `β` real; the theorem quantifies `β ≥ β₀ > 0`, so `0 < β < ∞`.
* "Sufficiently low temperature": `∃ β₀ > 0 ∀ β ≥ β₀` real, with `β₀` depending on `(d, twoS)`.
* `ω(S_0^z) ≥ S/4`: `S_0^z` is self-adjoint so `ω(S_0^z)` is real for a state; stated as `S/4 ≤ re ω(S_0^z)`.
* Range: `d ≥ 3` natural, `twoS ≥ 1` natural (`S ∈ {1/2, 1, 3/2, …}`).  No `ℕ`-subtraction, no `sSup`.
-/

end

end ReaderHB
