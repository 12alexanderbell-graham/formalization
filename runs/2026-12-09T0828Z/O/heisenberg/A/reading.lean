import Mathlib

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
