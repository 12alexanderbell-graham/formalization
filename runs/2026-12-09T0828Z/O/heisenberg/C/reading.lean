import Mathlib

/-!
# Blind reading C of target O (quantum Heisenberg ferromagnet, spontaneous magnetization)

Source: `sources/excerpts.tex` (introduction, lines 1-78 of the OpenAI release).
Only the brief and the excerpt were read, plus Mathlib names.

Everything below is written from the excerpt. Comments after the code list the
ambiguities and the choices made.
-/

open Filter Topology Matrix

noncomputable section

namespace ReaderHC

/-- A lattice site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

section OneSite

/-- Spin `S = n/2`, so `n = 2S` and `n ≥ 1` is the range `S ∈ {1/2, 1, 3/2, …}`. -/
def spin (n : ℕ) : ℝ := (n : ℝ) / 2

/-- The label `m` of the basis vector `e_i`, `i = 0, …, n`: `m = i - S`, so `m` runs over `-S, …, S`. -/
def mlab (n : ℕ) (i : Fin (n + 1)) : ℝ := (i.val : ℝ) - spin n

/-- `S^z e_m = m e_m`. -/
def Sz (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun i => ((mlab n i : ℝ) : ℂ)

/-- `S^+ e_m = sqrt(S(S+1) - m(m+1)) e_{m+1}` and `S^+ e_S = 0`.
The matrix entry `(r, c)` is the coefficient of `e_r` in `S^+ e_c`, so it is nonzero only when `r = c + 1`. -/
def Splus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun r c =>
    if c.val + 1 = r.val then
      (((Real.sqrt (spin n * (spin n + 1) - mlab n c * (mlab n c + 1)) : ℝ)) : ℂ)
    else 0

/-- `S^- = (S^+)^*`. -/
def Sminus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.conjTranspose (Splus n)

/-- `S^x = (S^+ + S^-)/2`. -/
def Sx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℂ) • (Splus n + Sminus n)

/-- `S^y = (S^+ - S^-)/(2i)`. -/
def Sy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / (2 * Complex.I)) • (Splus n - Sminus n)

end OneSite

section Local

variable {d n : ℕ}

/-- Local algebra `𝒜_F ≅ ⊗_{x∈F} M_{2S+1}(ℂ)`, realised as matrices on the configuration space
`F → {0, …, n}`. Under `⊗_{x∈F} ℂ^{2S+1} ≅ ℂ^{(2S+1)^{|F|}}` this is the same algebra. -/
abbrev LocalAlg (n : ℕ) (G : Finset (Site d)) : Type :=
  Matrix (↥G → Fin (n + 1)) (↥G → Fin (n + 1)) ℂ

/-- Restriction of a configuration on `G` to the sites of `F`; sites outside `G` get the junk value `0`
(only used when `F ⊄ G`, which never occurs in the claim). -/
def restrictTo (G F : Finset (Site d)) (f : ↥G → Fin (n + 1)) : ↥F → Fin (n + 1) :=
  fun z => if h : z.1 ∈ G then f ⟨z.1, h⟩ else ⟨0, Nat.succ_pos n⟩

/-- The embedding `𝒜_F → 𝒜_G` (for `F ⊆ G`) obtained by adjoining identity factors:
`(A ⊗ 1)(f, g) = A(f|_F, g|_F) · δ(f|_{G∖F} = g|_{G∖F})`. -/
def liftTo (G F : Finset (Site d)) (A : LocalAlg n F) : LocalAlg n G :=
  fun f g =>
    if (∀ z : ↥G, z.1 ∉ F → f z = g z) then A (restrictTo G F f) (restrictTo G F g) else 0

/-- A one-site operator `B` at the site `x`, as an element of `𝒜_{{x}}`. -/
def siteMat (x : Site d) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : LocalAlg n {x} :=
  fun f g => B (f ⟨x, Finset.mem_singleton_self x⟩) (g ⟨x, Finset.mem_singleton_self x⟩)

/-- The tensor product `A_x ⊗ B_y` as an element of `𝒜_{{x,y}}`. -/
def pairMat (x y : Site d) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    LocalAlg n {x, y} :=
  fun f g =>
    A (f ⟨x, by simp⟩) (g ⟨x, by simp⟩) * B (f ⟨y, by simp⟩) (g ⟨y, by simp⟩)

/-- `∑_{a∈{x,y,z}} S_x^a S_y^a` on the edge `{x,y}`. -/
def edgeTerm (x y : Site d) : LocalAlg n {x, y} :=
  pairMat (n := n) x y (Sx n) (Sx n) + pairMat (n := n) x y (Sy n) (Sy n)
    + pairMat (n := n) x y (Sz n) (Sz n)

/-- `ℓ¹` distance on `ℤ^d`. -/
def l1 (x y : Site d) : ℕ := ∑ i, (x i - y i).natAbs

/-- Unordered nearest-neighbour edges inside `Λ`, each listed once as an ordered pair
`(x, y)` with `x < y` in the lexicographic order on `ℤ^d`. -/
def edgeSet (Λ : Finset (Site d)) : Finset (Site d × Site d) :=
  open Classical in
  (Λ ×ˢ Λ).filter fun p => toLex p.1 < toLex p.2 ∧ l1 p.1 p.2 = 1

/-- Finite-volume Hamiltonian `H_Λ = -∑_{edges in Λ} ∑_a S_x^a S_y^a` (coupling 1, free boundary). -/
def hamiltonian (n : ℕ) (Λ : Finset (Site d)) : LocalAlg n Λ :=
  -∑ p ∈ edgeSet (d := d) Λ, liftTo (n := n) Λ {p.1, p.2} (edgeTerm (n := n) p.1 p.2)

/-- Box `[-k, k]^d ∩ ℤ^d`, used as the exhausting sequence. -/
def box (d k : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ : Fin d => -(k : ℤ)) (fun _ : Fin d => (k : ℤ))

/-- Translation of a finite set: `G ↦ G + x`. -/
def shiftSet (x : Site d) (G : Finset (Site d)) : Finset (Site d) :=
  G.map (Equiv.addRight x).toEmbedding

/-- Re-indexing of a local matrix by translation `x`. -/
def shiftMat (x : Site d) (G : Finset (Site d)) (B : LocalAlg n G) : LocalAlg n (shiftSet x G) :=
  let e : ↥G ≃ ↥(shiftSet x G) :=
    Equiv.subtypeEquiv (Equiv.addRight x) (fun a => by
      simp [shiftSet, Finset.mem_map_equiv])
  Matrix.reindex (Equiv.arrowCongr e (Equiv.refl _)) (Equiv.arrowCongr e (Equiv.refl _)) B

end Local

section Algebra

/-- A model of the quasi-local algebra `𝒜` with its local embeddings `ι_G : 𝒜_G → 𝒜` and the
translation automorphisms `T_x`.

Construction used: `𝒜` is an *abstract* C⋆-algebra with the following stated properties:
* `ι G` is an injective unital ⋆-homomorphism `𝒜_G → 𝒜` (so it is isometric);
* `ι G (liftTo G F B) = ι F B` for `F ⊆ G`: the embeddings are compatible;
* the union of the ranges of the `ι G` is dense: `𝒜` is the norm completion of `⋃ 𝒜_G`;
* `T x` is a ⋆-automorphism with `T x (ι G B) = ι (G + x) (shiftMat x G B)`.

Uniqueness: any such `𝒜` is canonically ⋆-isomorphic to the norm completion of the directed union
of the `𝒜_G` (the directed union is a ⋆-algebra; its completion maps isometrically onto `𝒜`).
So the claim does not depend on the realisation of `𝒜`. Existence is *not* proven here; see
`reading_exists`. -/
structure QLA (n d : ℕ) where
  A : Type
  [cstar : CStarAlgebra A]
  ι : (G : Finset (Site d)) → (LocalAlg n G →⋆ₐ[ℂ] A)
  ι_injective : ∀ G, Function.Injective (ι G)
  ι_compat : ∀ (F G : Finset (Site d)) (_h : F ⊆ G) (B : LocalAlg n F), ι G (liftTo G F B) = ι F B
  ι_dense : ∀ a : A, a ∈ closure (⋃ G : Finset (Site d), Set.range (ι G))
  T : Site d → (A ≃⋆ₐ[ℂ] A)
  T_compat : ∀ (x : Site d) (G : Finset (Site d)) (B : LocalAlg n G),
    T x (ι G B) = ι (shiftSet x G) (shiftMat x G B)

attribute [instance] QLA.cstar

/-- Positive normalized linear functional: `ω(1) = 1` and `ω(a*a) ∈ [0, ∞)` for every `a`.
Positive functionals on a C⋆-algebra are automatically bounded; we take `ω` continuous anyway. -/
def IsState {A : Type} [CStarAlgebra A] (ω : A →L[ℂ] ℂ) : Prop :=
  ω 1 = 1 ∧ ∀ a : A, ∃ r : ℝ, ω (star a * a) = (r : ℂ) ∧ 0 ≤ r

/-- The dynamics `τ` is the norm limit, on local observables, of `τ^Λ_t(A) = e^{itH_Λ} A e^{-itH_Λ}`
along the boxes `Λ_k = [-k,k]^d`. -/
def IsDynamics (M : QLA n d) (τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A)) : Prop :=
  ∀ (t : ℝ) (G : Finset (Site d)) (B : LocalAlg n G),
    Tendsto
      (fun k : ℕ =>
        M.ι (box d k)
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • hamiltonian n (box d k))
            * liftTo (box d k) G B
            * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hamiltonian n (box d k))))
      atTop (𝓝 (τ t (M.ι G B)))

/-- `β`-KMS condition, as in the excerpt: for all `A, B` there is a bounded `F` continuous on the closed
strip `0 ≤ Im z ≤ β`, holomorphic inside, with `F(t) = ω(A τ_t B)` and `F(t + iβ) = ω(τ_t(B) A)`. -/
def IsKMS (M : QLA n d) (τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A)) (β : ℝ) (ω : M.A →L[ℂ] ℂ) : Prop :=
  0 < β ∧ IsState ω ∧
  ∀ A B : M.A, ∃ F : ℂ → ℂ,
    Bornology.IsBounded (Set.range F) ∧
    ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} ∧
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im ∧ z.im < β} ∧
    (∀ t : ℝ, F (t : ℂ) = ω (A * τ t B)) ∧
    (∀ t : ℝ, F ((t : ℂ) + (β : ℂ) * Complex.I) = ω (τ t B * A))

/-- The one-site spin-z operator at the origin `0 ∈ ℤ^d`, as an element of `𝒜`. -/
def S0z (M : QLA n d) : M.A :=
  M.ι {(0 : Site d)} (siteMat (n := n) (0 : Site d) (Sz n))

end Algebra

/-- Existence of a model `𝒜` with the stated properties (the Lieb-Robinson / GNS construction in the
source is not formalised here). Sorry, by design. -/
theorem reading_exists (d n : ℕ) : Nonempty (QLA n d) := by
  sorry

/-- Existence and uniqueness of the dynamics as the norm limit along boxes (the source's
`Theorem 2.2` of Nachtergaele-Ogata-Sims). Stated separately, not as a hypothesis of the claim. -/
theorem reading_dynamics (n d : ℕ) (M : QLA n d) : ∃ τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A), IsDynamics M τ := by
  sorry

/-- Main claim (`thm:main`): for `d ≥ 3` and `S ∈ {1/2, 1, …}` there is `β₀(d,S) > 0` such that for all
models `𝒜` and every dynamics `τ` and every `β ≥ β₀`, there is a translation-invariant `β`-KMS state `ω`
with `ω(S_0^z) ≥ S/4`. -/
theorem reading_main :
    ∀ d : ℕ, 3 ≤ d → ∀ n : ℕ, 1 ≤ n →
      ∃ β0 : ℝ, 0 < β0 ∧
        ∀ M : QLA n d, ∀ τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A), IsDynamics M τ →
          ∀ β : ℝ, β0 ≤ β →
            ∃ ω : M.A →L[ℂ] ℂ,
              IsKMS M τ β ω ∧
              (∀ (x : Site d) (a : M.A), ω (M.T x a) = ω a) ∧
              (ω (S0z M)).im = 0 ∧ spin n / 4 ≤ (ω (S0z M)).re := by
  sorry

end ReaderHC

end

/-!
## Comments: ambiguities and choices

* Spin labels: `n = 2S`, `n ≥ 1`, `dim = n + 1`, basis index `i ↦ m = i - S` (so `e_0 = e_{-S}`, `e_n = e_S`).
  `S^+` has entry `sqrt(S(S+1) - m(m+1))` at row `m+1`, column `m` (standard Condon-Shortley-free
  convention with positive entries). `S^- = (S^+)^*`, `S^x, S^y` as in the excerpt. The sign of `S^y`
  follows `(S^+ - S^-)/(2i)`.
* Edge set: unordered edges `{x,y}` with `|x-y|_1 = 1`, both in `Λ`, each counted once via `toLex x < toLex y`.
  The sum is `H = -∑_edges ∑_a S_x^a S_y^a`, coupling one, free boundary (no terms outside `Λ`).
* Local algebras: `𝒜_F` is `Matrix (F → {0..n}) (F → {0..n})`, the matrix algebra of `⊗_{x∈F} ℂ^{n+1}`.
  Embeddings `liftTo` tensor with identity (equal to the standard inclusion `A ↦ A ⊗ 1`).
  `pairMat` is the tensor product of two one-site operators on `{x,y}`.
* Quasi-local algebra: built as an abstract C⋆-algebra `QLA` characterised by injective compatible
  unital ⋆-embeddings with dense union (see the docstring). The claim quantifies over all such models;
  they are all isomorphic, so the claim does not depend on the realisation. It is vacuous only if no
  model exists, which is recorded as `reading_exists` (sorry).
* Dynamics: `τ` is a hypothesis `IsDynamics` in the claim, and its existence is the separate
  `reading_dynamics` (sorry). The source states the norm limit along boxes as a fact; we keep it out of the claim
  body as a stated property of `τ`. Boxes: `Λ_k = [-k,k]^d ∩ ℤ^d` (the excerpt does not fix the boxes).
  The limit is `Tendsto` in the norm topology of `𝒜` (the `CStarAlgebra` norm), and the statement
  is the same for any exhausting sequence by the source's claim of independence of boxes.
* `τ_t` is an automorphism (`≃⋆ₐ`); the excerpt says "dynamics", so automorphism is the natural reading.
* KMS: `F` is taken as `ℂ → ℂ` (values on the whole plane, only the strip matters); `F` is bounded on the
  whole range, continuous on the closed strip, holomorphic inside. `F(t) = ω(A τ_t(B))` on the real axis
  and `F(t + iβ) = ω(τ_t(B) A)` on the upper line, as in `eq:kms-definition`.
  The order of `A` and `τ_t B` is the excerpt's order: `A·τ_t(B)` at `Im z = 0`.
* Positive functional: `ω(star a * a) = r ≥ 0` with `r` real, and `ω(1) = 1`. Continuity is imposed
  (`→L`), harmless since positive functionals on C⋆-algebras are bounded.
* "Sufficiently low temperature": `β ≥ β₀` with `β₀ > 0` depending on `(d,n)` and chosen before `M` and `τ`.
  Because `β` is real and `β0 ≤ β`, the range is `[β₀, ∞)`, matching "every finite β ≥ β₀".
  `β₀` is independent of the model, as the statement's `β₀(d,S)` requires.
* Range of `S`: `n ≥ 1` (so `S ∈ {1/2, 1, 3/2, …}`), `d ≥ 3`.
* Translation invariance: `ω ∘ T_x = ω` for all `x ∈ ℤ^d`, where `T_x` is the automorphism induced by the
  shift of sites (field `T` of `QLA`, pinned by `T_compat`).
* Complex-valued `ω`: `ω(S_0^z)` is compared with `S/4` by requiring `Im = 0` and `S/4 ≤ Re`. For a state,
  `ω(S_0^z)` is real because `S_0^z` is self-adjoint, so the `Im = 0` conjunct is not an extra restriction.
* Junk values: `lim` is never used. The only `ℕ` subtraction is absent (`l1` uses `ℤ` and `natAbs`).
  `Nat.succ_pos n` gives the junk value `0` in `restrictTo`, reached only when `F ⊄ G`.
* Parenthesization: `hamiltonian` writes `-∑ p ∈ …, …` where the body is the single `liftTo` term.
  `edgeTerm` sums three `pairMat` terms with explicit `+`, with no binder followed by `+`.
* Mathlib names used: `NormedSpace.exp`, `Matrix.conjTranspose`, `Matrix.reindex`, `Equiv.arrowCongr`,
  `Equiv.subtypeEquiv`, `Finset.mem_map_equiv`, `Pi.Lex` (`toLex`), `CStarAlgebra`, `Tendsto`, `closure`.
-/
