import Mathlib
/-! Readings of run 2026-12-09T0828Z (Heisenberg family, O157), concatenated verbatim from A/, B/, C/reading.lean (import lines dropped; each file wrapped in its own section so its `open`s stay local). -/
section ReadingFileA

/-!
Blind reading A of `thm:main` (Spontaneous magnetization in the quantum Heisenberg ferromagnet),
from `sources/excerpts.tex` lines 1-78 only.  See the comment block at the end of the file for every
ambiguity and the choice made.
-/

open scoped ENNReal ComplexOrder Topology
open Filter

noncomputable section

namespace ReaderHA

/-! ## Lattice, spin labels, one-site operators -/

/-- A lattice site `x ∈ ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Basis labels of the one-site space `ℂ^{2S+1}`; we parametrize the spin by `twoS = 2S ∈ ℕ`.
The label `j : Fin (2S+1)` stands for the magnetic quantum number `m = j - S`, so `j = 0` is
`m = -S` and `j = 2S` is `m = S`. -/
abbrev Lbl (twoS : ℕ) := Fin (twoS + 1)

/-- The spin `S = (2S)/2`. -/
def spinS (twoS : ℕ) : ℝ := (twoS : ℝ) / 2

/-- The magnetic quantum number `m` carried by the label `j`. -/
def mval (twoS : ℕ) (j : Lbl twoS) : ℝ := (j : ℝ) - spinS twoS

/-- `S^z e_m = m e_m`. -/
def Sz (twoS : ℕ) : Matrix (Lbl twoS) (Lbl twoS) ℂ :=
  Matrix.diagonal fun j => (mval twoS j : ℂ)

/-- `S^+ e_m = √(S(S+1) - m(m+1)) e_{m+1}`, `S^+ e_S = 0`.  Column `j` is the image of `e_j`;
the only nonzero entry of column `j` sits in row `j+1` (absent when `j = 2S`). -/
def Splus (twoS : ℕ) : Matrix (Lbl twoS) (Lbl twoS) ℂ := fun i j =>
  if (i : ℕ) = (j : ℕ) + 1 then
    ((Real.sqrt (spinS twoS * (spinS twoS + 1) - mval twoS j * (mval twoS j + 1)) : ℝ) : ℂ)
  else 0

/-- `S^- = (S^+)^*`. -/
def Sminus (twoS : ℕ) : Matrix (Lbl twoS) (Lbl twoS) ℂ := (Splus twoS).conjTranspose

/-- `S^x = (S^+ + S^-)/2`. -/
def Sx (twoS : ℕ) : Matrix (Lbl twoS) (Lbl twoS) ℂ := (2 : ℂ)⁻¹ • (Splus twoS + Sminus twoS)

/-- `S^y = (S^+ - S^-)/(2i)`. -/
def Sy (twoS : ℕ) : Matrix (Lbl twoS) (Lbl twoS) ℂ :=
  (2 * Complex.I)⁻¹ • (Splus twoS - Sminus twoS)

/-- The three spin components `a ∈ {x, y, z}`. -/
def spinComp (twoS : ℕ) : Fin 3 → Matrix (Lbl twoS) (Lbl twoS) ℂ := ![Sx twoS, Sy twoS, Sz twoS]

/-! ## The Hilbert space carrying all local algebras

`Conf d twoS` = spin configurations on `ℤ^d` equal to the reference label `0` (`m = -S`) at all
but finitely many sites.  `Hil d twoS = ℓ²(Conf d twoS)` is von Neumann's incomplete infinite tensor
product `⊗_x ℂ^{2S+1}` along the reference product vector; its orthonormal basis is
`δ_σ = ⊗_x e_{σ x}`. -/

/-- Finitely-supported configurations (deviations from the reference label `0`). -/
def Conf (d twoS : ℕ) := {σ : Site d → Lbl twoS // Set.Finite {x | σ x ≠ 0}}

/-- `ℓ²(Conf)`. -/
abbrev Hil (d twoS : ℕ) := lp (fun _ : Conf d twoS => ℂ) 2

/-- Bounded operators on `Hil`, a C*-algebra. -/
abbrev BH (d twoS : ℕ) := Hil d twoS →L[ℂ] Hil d twoS

variable {d twoS : ℕ}

lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- The unitary `ψ ↦ ψ ∘ e` induced by a bijection `e` of the configuration set. -/
def permOp (e : Conf d twoS ≃ Conf d twoS) : BH d twoS :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun σ => ψ (e σ), by
        have h := (memℓp_gen_iff two_toReal_pos).1 (lp.memℓp ψ)
        refine (memℓp_gen_iff two_toReal_pos).2 ?_
        exact (e.summable_iff (f := fun τ => ‖ψ τ‖ ^ (2 : ℝ≥0∞).toReal)).2 h⟩
      map_add' := fun ψ φ => lp.ext (funext fun σ => rfl)
      map_smul' := fun c ψ => lp.ext (funext fun σ => rfl) }
    1 (fun ψ => by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le two_toReal_pos (lp.norm_nonneg' ψ) ?_
      rw [lp.norm_rpow_eq_tsum two_toReal_pos ψ]
      exact le_of_eq (e.tsum_eq (fun τ => ‖ψ τ‖ ^ (2 : ℝ≥0∞).toReal)))

/-- The orthogonal projection `ψ ↦ 1_P ψ` onto the configurations satisfying `P`. -/
def diagInd (P : Conf d twoS → Prop) [DecidablePred P] : BH d twoS :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun σ => if P σ then ψ σ else 0, by
        refine Memℓp.mono' (lp.memℓp ψ) (fun σ => ?_)
        split_ifs <;> simp⟩
      map_add' := fun ψ φ => lp.ext (funext fun σ => by
        change (if P σ then ψ σ + φ σ else 0) = (if P σ then ψ σ else 0) + (if P σ then φ σ else 0)
        split_ifs <;> simp)
      map_smul' := fun c ψ => lp.ext (funext fun σ => by
        change (if P σ then c * ψ σ else 0) = c * (if P σ then ψ σ else 0)
        split_ifs <;> simp) }
    1 (fun ψ => by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) (fun σ => ?_)
      change ‖(if P σ then ψ σ else 0)‖ ≤ ‖ψ σ‖
      split_ifs <;> simp)

/-! ## Local algebras `𝒜_F = ⊗_{x∈F} M_{2S+1}(ℂ)` acting on `Hil`

An element of `⊗_{x∈F} M_{2S+1}(ℂ)` is a matrix indexed by configurations `F → Fin (2S+1)` of the
sites of `F` (matrix units `⊗_x |e_{s x}⟩⟨e_{t x}|`).  It acts on `Hil` as `A ⊗ 1_{ℤ^d ∖ F}`:
`(A ψ)(σ) = ∑_t A (σ|_F) t · ψ(σ with σ|_F replaced by t)`. -/

/-- Restriction of a configuration to `F`. -/
def restrict (F : Finset (Site d)) (σ : Conf d twoS) : F → Lbl twoS := fun x => σ.1 x

/-- Replace the values of `σ` on `F` by `t`. -/
def replace (F : Finset (Site d)) (σ : Conf d twoS) (t : F → Lbl twoS) : Conf d twoS :=
  ⟨fun y => if h : y ∈ F then t ⟨y, h⟩ else σ.1 y, by
    refine ((F.finite_toSet).union σ.2).subset (fun y hy => ?_)
    by_cases h : y ∈ F
    · exact Or.inl h
    · right
      simpa [h] using hy⟩

lemma restrict_replace (F : Finset (Site d)) (σ : Conf d twoS) (t : F → Lbl twoS) :
    restrict F (replace F σ t) = t := by
  funext x
  simp [restrict, replace, x.2]

lemma replace_replace (F : Finset (Site d)) (σ : Conf d twoS) (t u : F → Lbl twoS) :
    replace F (replace F σ t) u = replace F σ u := by
  apply Subtype.ext
  funext y
  by_cases h : y ∈ F <;> simp [replace, h]

lemma replace_restrict (F : Finset (Site d)) (σ : Conf d twoS) :
    replace F σ (restrict F σ) = σ := by
  apply Subtype.ext
  funext y
  by_cases h : y ∈ F <;> simp [replace, restrict]

/-- `σ ↦ σ` with its `F`-part `s` exchanged with `t` (an involution of `Conf`). -/
def swapMap (F : Finset (Site d)) (s t : F → Lbl twoS) (σ : Conf d twoS) : Conf d twoS :=
  replace F σ (Equiv.swap s t (restrict F σ))

lemma swapMap_involutive (F : Finset (Site d)) (s t : F → Lbl twoS) :
    Function.Involutive (swapMap F s t) := by
  intro σ
  simp [swapMap, restrict_replace, replace_replace, replace_restrict]

/-- The matrix unit `|s⟩⟨t| ⊗ 1`: `ψ ↦ (σ ↦ [σ|_F = s] ψ(σ[F := t]))`. -/
def matUnit (F : Finset (Site d)) (s t : F → Lbl twoS) : BH d twoS :=
  (diagInd (fun σ => restrict F σ = s)).comp
    (permOp (Function.Involutive.toPerm _ (swapMap_involutive F s t)))

/-- The action of `A ∈ 𝒜_F = ⊗_{x∈F} M_{2S+1}(ℂ)` on `Hil` (the usual embedding `A ↦ A ⊗ 1`). -/
def localOp (F : Finset (Site d)) (A : Matrix (F → Lbl twoS) (F → Lbl twoS) ℂ) : BH d twoS :=
  ∑ s, ∑ t, A s t • matUnit F s t

/-- The one-site operator `M_x` (`M` acting at the site `x`), as an element of `𝒜_{{x}}`. -/
def siteMat (x : Site d) (M : Matrix (Lbl twoS) (Lbl twoS) ℂ) :
    Matrix (({x} : Finset (Site d)) → Lbl twoS) (({x} : Finset (Site d)) → Lbl twoS) ℂ :=
  fun s t => M (s ⟨x, Finset.mem_singleton_self x⟩) (t ⟨x, Finset.mem_singleton_self x⟩)

/-! ## The quasi-local algebra `𝒜` -/

/-- `𝒜`: the norm closure in `B(Hil)` of the (star-algebra generated by the) union of the images of
all local algebras `𝒜_F`, `F` finite.  (The union is already a star subalgebra; `adjoin` changes
nothing.) -/
def QL (d twoS : ℕ) : StarSubalgebra ℂ (BH d twoS) :=
  (StarAlgebra.adjoin ℂ
    (⋃ F : Finset (Site d), Set.range (localOp (twoS := twoS) F))).topologicalClosure

/-- Elements of `𝒜`. -/
abbrev QLT (d twoS : ℕ) := ↥(QL d twoS)

lemma localOp_mem (F : Finset (Site d)) (A : Matrix (F → Lbl twoS) (F → Lbl twoS) ℂ) :
    localOp F A ∈ QL d twoS :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_iUnion.2 ⟨F, A, rfl⟩))

/-- A local observable as an element of `𝒜`. -/
def localQL (F : Finset (Site d)) (A : Matrix (F → Lbl twoS) (F → Lbl twoS) ℂ) : QLT d twoS :=
  ⟨localOp F A, localOp_mem F A⟩

/-- `M_x ∈ 𝒜` (e.g. `S^a_x`). -/
def siteQL (x : Site d) (M : Matrix (Lbl twoS) (Lbl twoS) ℂ) : QLT d twoS :=
  localQL {x} (siteMat x M)

/-- `S_0^z ∈ 𝒜`. -/
def Sz0 (d twoS : ℕ) : QLT d twoS := siteQL 0 (Sz twoS)

/-! ## Hamiltonian and dynamics -/

/-- `|x - y|_1` on unordered pairs. -/
def l1 : Sym2 (Site d) → ℤ :=
  Sym2.lift ⟨fun x y => ∑ i, |x i - y i|, fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)⟩

/-- Unordered nearest-neighbour edges `{x,y} ⊂ Λ`, `|x-y|_1 = 1`, each counted once. -/
def edges (Λ : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  Λ.sym2.filter (fun e => l1 e = 1)

/-- `H_Λ = - ∑_{{x,y} ⊂ Λ, |x-y|_1 = 1} ∑_{a ∈ {x,y,z}} S_x^a S_y^a`.  For each unordered edge we
pick an ordering `(x, y) = Quot.out e`; the summand does not depend on it because operators at
distinct sites commute. -/
def ham (Λ : Finset (Site d)) : QLT d twoS :=
  -∑ e ∈ edges Λ, ∑ a : Fin 3,
    siteQL (Quot.out e).1 (spinComp twoS a) * siteQL (Quot.out e).2 (spinComp twoS a)

/-- `τ_t^Λ(A) = e^{itH_Λ} A e^{-itH_Λ}` (exponentials computed in the Banach algebra `𝒜`, which is
closed in `B(Hil)`, so they agree with the exponentials in `B(Hil)`). -/
def tauLoc (Λ : Finset (Site d)) (t : ℝ) (A : QLT d twoS) : QLT d twoS :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • ham Λ) * A *
    NormedSpace.exp ((-((t : ℂ) * Complex.I)) • ham Λ)

/-- The box `[-n, n]^d`. -/
def box (d : ℕ) (n : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) n

/-- A box `∏_i [a_i, b_i] ⊂ ℤ^d`. -/
def IsBox (Λ : Finset (Site d)) : Prop :=
  ∃ a b : Site d, Λ = Fintype.piFinset fun i => Finset.Icc (a i) (b i)

/-- The infinite-volume dynamics `τ_t(A) = lim_{n→∞} τ_t^{[-n,n]^d}(A)` (norm limit).  `limUnder`
returns an unspecified element of `𝒜` if the limit does not exist; `reading_dynamics` states that it
always exists (and is independent of the increasing boxes). -/
def tau (t : ℝ) (A : QLT d twoS) : QLT d twoS :=
  limUnder atTop fun n : ℕ => tauLoc (box d n) t A

/-! ## Translations -/

/-- `σ ↦ σ(· + x)` on configurations. -/
def shiftConf (x : Site d) : Conf d twoS ≃ Conf d twoS where
  toFun σ := ⟨fun y => σ.1 (y + x), σ.2.preimage (fun _ _ _ _ h => add_right_cancel h)⟩
  invFun σ := ⟨fun y => σ.1 (y + -x), σ.2.preimage (fun _ _ _ _ h => add_right_cancel h)⟩
  left_inv σ := Subtype.ext (funext fun y => by simp)
  right_inv σ := Subtype.ext (funext fun y => by simp)

/-- The translation unitary `U_x ψ = ψ ∘ shiftConf x`, and its inverse. -/
def Uop (x : Site d) : BH d twoS := permOp (shiftConf x)
def Uinv (x : Site d) : BH d twoS := permOp (shiftConf x).symm

/-! ## States, KMS, translation invariance -/

/-- A state: a positive linear functional on `𝒜` with `ω(1) = 1`.  (In a C*-algebra the positive
elements are exactly the `a^* a`.) -/
def IsState (ω : QLT d twoS →ₗ[ℂ] ℂ) : Prop :=
  (∀ a : QLT d twoS, 0 ≤ ω (star a * a)) ∧ ω 1 = 1

/-- The closed strip `0 ≤ Im z ≤ β`. -/
def strip (β : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ β}

/-- The β-KMS condition, exactly as (eq:kms-definition). -/
def IsKMS (β : ℝ) (ω : QLT d twoS →ₗ[ℂ] ℂ) : Prop :=
  ∀ A B : QLT d twoS, ∃ F : ℂ → ℂ,
    (∃ M : ℝ, ∀ z ∈ strip β, ‖F z‖ ≤ M) ∧
    ContinuousOn F (strip β) ∧
    DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β} ∧
    ∀ t : ℝ, F t = ω (A * tau t B) ∧ F (t + β * Complex.I) = ω (tau t B * A)

/-- `ω ∘ T_x = ω` for every `x`, where `T_x(A) = U_x A U_x⁻¹`. -/
def IsTranslInv (ω : QLT d twoS →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : Site d) (A B : QLT d twoS),
    (B : BH d twoS) = Uop x * (A : BH d twoS) * Uinv x → ω B = ω A

/-! ## Claims -/

/-- Setup fact cited from Nachtergaele–Ogata–Sims (Theorem 2.2), not part of `thm:main`: along any
increasing exhausting sequence of boxes, `τ_t^Λ(A)` converges in norm to `τ_t(A)` (so the limit
exists and is box-independent), and `t ↦ τ_t(A)` is norm-continuous, for every `A ∈ 𝒜`. -/
theorem reading_dynamics (d twoS : ℕ) :
    (∀ Λ : ℕ → Finset (Site d), (∀ n, IsBox (Λ n)) → Monotone Λ → (∀ x, ∃ n, x ∈ Λ n) →
      ∀ (t : ℝ) (A : QLT d twoS), Tendsto (fun n => tauLoc (Λ n) t A) atTop (𝓝 (tau t A))) ∧
    ∀ A : QLT d twoS, Continuous fun t : ℝ => tau t A := sorry

/-- `thm:main`. -/
theorem reading_main :
    ∀ d : ℕ, 3 ≤ d → ∀ twoS : ℕ, 1 ≤ twoS →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∃ ω : QLT d twoS →ₗ[ℂ] ℂ,
          IsState ω ∧ IsTranslInv ω ∧ IsKMS β ω ∧
          (((spinS twoS / 4 : ℝ)) : ℂ) ≤ ω (Sz0 d twoS) := sorry

end ReaderHA

end

/-!
## Ambiguities and choices

* Spin range.  `S ∈ {1/2, 1, 3/2, …}` is encoded as `twoS = 2S : ℕ` with `1 ≤ twoS`,
  `S = spinS twoS = twoS / 2`.  The quantifier order `∀ d ≥ 3, ∀ S, ∃ β₀ > 0, ∀ β ≥ β₀` makes β₀
  depend on (d, S) only; β₀ and β are real numbers, hence finite.  "Sufficiently low temperature"
  is exactly "β ≥ β₀"; β ≥ β₀ > 0 gives 0 < β < ∞ as the KMS definition requires.
* Labels and normalization.  Basis `e_m`, `m = -S, …, S`, indexed by `j : Fin (2S+1)` with
  `m = j - S`.  `S^z = diag(m)`, `S^+ e_m = √(S(S+1) - m(m+1)) e_{m+1}` (column `j` has its entry in
  row `j+1`; none for `m = S`, matching `S^+ e_S = 0`), `S^- = (S^+)^*` (conjugate transpose),
  `S^x = (S^+ + S^-)/2`, `S^y = (S^+ - S^-)/(2i)`.  No ħ, no extra factors.
* Edge set and sign.  `H_Λ = -∑_{e} ∑_{a∈{x,y,z}} S^a_x S^a_y` over the unordered pairs
  `e = {x,y} ∈ Λ.sym2` with `|x-y|_1 = 1` (diagonal pairs have `|x-y|_1 = 0`, so are excluded),
  each counted once; coupling one; overall minus sign (ferromagnet).  Free boundary: only edges
  inside Λ.  The ordering `Quot.out e` of an unordered edge is irrelevant since `S^a_x`, `S^a_y`
  commute for `x ≠ y`.
* Local algebras and 𝒜 (Mathlib has no infinite C*-tensor product).  Built concretely: the Hilbert
  space `Hil = ℓ²(Conf)`, `Conf` = configurations `ℤ^d → Fin(2S+1)` differing from the reference
  label `0` at finitely many sites (incomplete infinite tensor product along `⊗ e_{-S}`).
  `A ∈ ⊗_{x∈F} M_{2S+1}(ℂ)` is a matrix over `F → Fin(2S+1)` and acts by `localOp F A`, the
  operator `A ⊗ 1` (a finite combination of the partial isometries `matUnit F s t`, each a
  diagonal projection composed with a permutation unitary, so boundedness is proved, not assumed).
  `localOp F` is an injective unital *-homomorphism, and `localOp F A = localOp G (A ⊗ 1_{G∖F})`
  for `F ⊂ G`, so the images form the algebraic inductive limit with the usual embeddings
  (adjoining identity factors).  Injective *-homs of C*-algebras are isometric, so the norm on the
  union is the unique C*-norm of the inductive limit, and `QL` = norm closure of the union in
  `B(Hil)` is (isometrically *-isomorphic to) the source's quasi-local 𝒜.  `StarAlgebra.adjoin`
  of the union equals the union (it is already a *-subalgebra); it is used only to avoid proving
  that.  A different realization (another reference vector, an abstract inductive limit) gives a
  *-isomorphic algebra by the same uniqueness (the UHF algebra is simple), and the isomorphism
  intertwines local observables, τ and translations, so the claim would not change.
  These facts are standard and not proved in this file.
* S_0^z = `siteQL 0 Sz`: `S^z` placed at the origin, as an element of 𝒜.
* Dynamics.  `τ_t^Λ(A) = e^{itH_Λ} A e^{-itH_Λ}` with `NormedSpace.exp` in the Banach algebra 𝒜
  (closed in `B(Hil)`, so the series converges there and agrees with the one in `B(Hil)`).
  `τ_t(A)` = `limUnder` of `τ_t^{[-n,n]^d}(A)`, `n → ∞`, in the norm topology, for every `A ∈ 𝒜`
  (the source takes the limit on local observables and extends by continuity; since each
  `τ_t^Λ` is isometric, the limit then exists on all of 𝒜 and equals that extension).  When the
  limit does not exist `limUnder` returns an arbitrary element; existence, independence of the
  increasing boxes, and norm-continuity of `t ↦ τ_t(A)` are the cited setup fact
  (Nachtergaele–Ogata–Sims Thm 2.2), stated separately as `reading_dynamics` because the source
  presents it as background asserted before the theorem, not as part of what `thm:main` asserts.
  `reading_main` does not assume it; it only uses `tau`, which `reading_dynamics` shows is the
  genuine limit.
* States.  `ω : 𝒜 →ₗ[ℂ] ℂ` linear (continuity is automatic for positive functionals on a
  C*-algebra), positive (`0 ≤ ω(a^* a)` in `ℂ`'s star order, i.e. real and nonnegative), `ω 1 = 1`.
* KMS.  For every `A, B ∈ 𝒜` there is `F : ℂ → ℂ`, bounded on the closed strip `0 ≤ Im z ≤ β`,
  continuous on it, complex-differentiable (= analytic) on the open strip `0 < Im z < β`, with
  `F(t) = ω(A τ_t(B))` and `F(t + iβ) = ω(τ_t(B) A)` for real `t` — the order exactly as
  (eq:kms-definition): `A·τ_t(B)` on the real axis, `τ_t(B)·A` at `Im z = β`.  Values of `F`
  off the strip are irrelevant.
* Translations.  `T_x(A) = U_x A U_x⁻¹` with `(U_x ψ)(σ) = ψ(σ(· + x))`; it maps 𝒜_F onto
  𝒜_{F+x} and hence 𝒜 onto 𝒜 (not proved here).  Translation invariance is stated as: whenever
  `B = T_x(A)` (both in 𝒜), `ω(B) = ω(A)`, for all `x ∈ ℤ^d`; since `T_x(𝒜) = 𝒜` this is
  `ω ∘ T_x = ω`.  The direction convention of `T_x` is immaterial because all `x` are quantified.
* Magnetization.  `ω(S_0^z) ≥ S/4` is stated in `ℂ`'s partial order (`open scoped ComplexOrder`):
  `(S/4 : ℂ) ≤ ω(S_0^z)` means `ω(S_0^z)` is real and `≥ S/4`.  For a state, `ω(S_0^z)` is
  automatically real (`S_0^z` self-adjoint), so this equals `Re ω(S_0^z) ≥ S/4`.
* No junk: no ℕ subtraction, no division by a possibly-zero quantity (`/2`, `/4`, `(2i)⁻¹` are
  nonzero constants), no sSup/sInf; the only limit is `tau`, addressed above.
-/
end ReadingFileA
section ReadingFileB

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
end ReadingFileB
section ReadingFileC
-- Reader C's file relies on Lean's default `autoImplicit true` (it compiled under this repository's lake env);
-- OpenAI's pin sets autoImplicit false, so it is restored for this section only. No text of the reading is changed.
set_option autoImplicit true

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
end ReadingFileC
