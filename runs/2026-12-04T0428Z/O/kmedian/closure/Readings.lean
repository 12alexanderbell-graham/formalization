import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)


/-!
# Blind reading A of O153: metric k-median threshold and recovery

Two papers. The threshold paper gives a deterministic approximation for every fixed positive
epsilon and, under the hypothesis that P and NP differ, identifies the infimum of achievable
approximation factors. The recovery paper gives a refined recovery theorem in a normalized
integer representation and a global randomized approximation below two.

Algorithms are `Turing.FinTM2` machines whose input and output stack alphabets are identified
with `Bool` (deterministic) or `Option Bool` (randomized: instance, a separator, coin bits),
and whose every stack alphabet is finite. All choices are explained in the comment block
after the code.
-/

namespace ReaderA

open Classical

noncomputable section

/-! ## Computation model -/

/-- A Turing machine (Mathlib's bundled multi-stack `FinTM2`) whose input-stack alphabet is
identified with `Γi` and whose output-stack alphabet is identified with `Γo`, and every one of
whose stack alphabets is finite. -/
structure Machine (Γi Γo : Type) where
  tm : Turing.FinTM2
  alphabetsFinite : ∀ k, Finite (tm.Γ k)
  inAlph : tm.Γ tm.k₀ ≃ Γi
  outAlph : tm.Γ tm.k₁ ≃ Γo

/-- `M` started on input `x` halts with output `y` (and all other stacks empty) after at most
`t` steps. -/
def Machine.OutputsWithin {Γi Γo : Type} (M : Machine Γi Γo) (x : List Γi) (y : List Γo)
    (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inAlph.symm) (some (y.map M.outAlph.symm)) t)

/-- Input of a randomized machine: the instance bits, a separator, then the coin bits. -/
def coinInput (x r : List Bool) : List (Option Bool) :=
  x.map some ++ none :: r.map some

/-- Probability of an event under `q` fair coin bits: the fraction of coin strings. -/
noncomputable def coinProb (q : ℕ) (E : (Fin q → Bool) → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ q

/-- Expectation of a real quantity under `q` fair coin bits. -/
noncomputable def coinMean (q : ℕ) (f : (Fin q → Bool) → ℝ) : ℝ :=
  (∑ r, f r) / (2 : ℝ) ^ q

/-! ## Binary encodings over `Bool` -/

/-- Self-delimiting copy of a bit string: every bit `b` becomes `true, b`, then `false`. -/
def selfDelim (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false]

/-- A natural number in binary (`Nat.bits`, least significant bit first), self-delimiting. -/
def encNat (n : ℕ) : List Bool := selfDelim (Nat.bits n)

/-- An integer: sign bit, then its absolute value in binary. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- A rational in lowest terms: numerator, then denominator, both in binary. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- A list of encoded items: each item preceded by `true`, the list closed by `false`. -/
def encList {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  (l.flatMap fun a => true :: f a) ++ [false]

/-- A subset of `Fin n` as its characteristic bit vector of length `n`. -/
def encSet {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  List.ofFn fun i => decide (i ∈ S)

/-! ## The classes P and NP over `Bool` -/

/-- Languages decided by a deterministic machine in polynomial time; the output is one bit. -/
def ClassP : Set (Set (List Bool)) :=
  {L | ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ,
    ∀ x : List Bool, M.OutputsWithin x [decide (x ∈ L)] (p.eval x.length)}

/-- Pair of an instance and a certificate as one bit string (instance self-delimited). -/
def pairEnc (x w : List Bool) : List Bool := selfDelim x ++ w

/-- Languages with a polynomial-time verifier and polynomially bounded certificates. -/
def ClassNP : Set (Set (List Bool)) :=
  {L | ∃ Ver ∈ ClassP, ∃ c : Polynomial ℕ, ∀ x : List Bool,
    x ∈ L ↔ ∃ w : List Bool, w.length ≤ c.eval x.length ∧ pairEnc x w ∈ Ver}

/-! ## Threshold paper: instances, cost, optimum -/

/-- A threshold-paper instance: points `Fin n` with a rational distance table, client set `J`,
candidate facility set `F` (both sets of points, possibly overlapping) and the budget `k`. -/
structure KMInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  J : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ

/-- Admissible instance: `d` is a metric on the points (zero exactly on the diagonal,
symmetric, triangle inequality), every point carries a client or a facility, and
`1 ≤ k ≤ |F|`. -/
structure KMInst.Valid (I : KMInst) : Prop where
  dist_self : ∀ x, I.d x x = 0
  dist_nonneg : ∀ x y, 0 ≤ I.d x y
  dist_comm : ∀ x y, I.d x y = I.d y x
  dist_triangle : ∀ x y z, I.d x z ≤ I.d x y + I.d y z
  eq_of_dist_eq_zero : ∀ x y, I.d x y = 0 → x = y
  carried : I.J ∪ I.F = Finset.univ
  k_pos : 1 ≤ I.k
  k_le : I.k ≤ I.F.card

/-- `d(j,S) = min_{i ∈ S} d(j,i)` for nonempty `S`. -/
def KMInst.distSet (I : KMInst) (j : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  S.inf' hS (I.d j)

/-- `cost(S) = Σ_{j ∈ J} d(j,S)` for nonempty `S`. -/
def KMInst.cost (I : KMInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  ∑ j ∈ I.J, I.distSet j S hS

/-- Sets over which `OPT_k` minimizes: `S ⊆ F`, `1 ≤ |S| ≤ k`. -/
def KMInst.feas (I : KMInst) : Finset (Finset (Fin I.n)) :=
  I.F.powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ I.k)

theorem KMInst.nonempty_of_mem_feas {I : KMInst} {S : Finset (Fin I.n)} (h : S ∈ I.feas) :
    S.Nonempty := by
  simp only [KMInst.feas, Finset.mem_filter] at h
  exact Finset.card_pos.mp (by omega)

theorem KMInst.feas_nonempty (I : KMInst) (h1 : 1 ≤ I.k) (h2 : I.k ≤ I.F.card) :
    I.feas.Nonempty := by
  obtain ⟨i, hi⟩ : I.F.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨{i}, by simp [KMInst.feas, hi, h1]⟩

/-- `OPT_k`, the minimum of `cost` over the feasible family (nonempty as `1 ≤ k ≤ |F|`). -/
def KMInst.OPT (I : KMInst) (h1 : 1 ≤ I.k) (h2 : I.k ≤ I.F.card) : ℚ :=
  I.feas.attach.inf' (Finset.attach_nonempty_iff.mpr (I.feas_nonempty h1 h2))
    (fun S => I.cost S.1 (KMInst.nonempty_of_mem_feas S.2))

/-- Binary encoding of an instance: `n`, `k`, the bit vectors of `J` and of `F`, and the
`n × n` table of distances (each a rational in binary). -/
def KMInst.enc (I : KMInst) : List Bool :=
  encNat I.n ++ encNat I.k ++ selfDelim (encSet I.J) ++ selfDelim (encSet I.F) ++
    encList (encList encRat) (List.ofFn fun i => List.ofFn fun j => I.d i j)

/-- One deterministic polynomial-time machine `M` (time polynomial `p`) returns, on every
admissible instance, a nonempty `S ⊆ F` with `|S| ≤ k` and `cost(S) ≤ α · OPT_k`. -/
def AchievedBy (α : ℝ) (M : Machine Bool Bool) (p : Polynomial ℕ) : Prop :=
  ∀ I : KMInst, ∀ hI : I.Valid,
    ∃ S : Finset (Fin I.n), ∃ hS : S.Nonempty, S ⊆ I.F ∧ S.card ≤ I.k ∧
      M.OutputsWithin I.enc (encSet S) (p.eval I.enc.length) ∧
      ((I.cost S hS : ℚ) : ℝ) ≤ α * ((I.OPT hI.k_pos hI.k_le : ℚ) : ℝ)

/-- The set of deterministic polynomial-time approximation factors. -/
def achievableFactors : Set ℝ :=
  {α | ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ, AchievedBy α M p}

/-- Theorem thm:main of the threshold paper. -/
theorem reading_threshold_main :
    ∀ ε : ℝ, 0 < ε → ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ,
      AchievedBy (1 + 2 / Real.exp 1 + ε) M p := sorry

/-- Corollary cor:threshold: if `P ≠ NP`, `1 + 2/e` is the greatest lower bound of the
achievable factors (no attainment claimed). -/
theorem reading_threshold_cor (hPNP : ClassP ≠ ClassNP) :
    IsGLB achievableFactors (1 + 2 / Real.exp 1) := sorry

/-! ## Recovery paper: general rational instances -/

/-- A recovery-paper instance: clients `Fin nc`, facilities `Fin nf` (separate index sets),
a rational distance on the disjoint union of the indices, and the budget `k`. -/
structure RInst where
  nc : ℕ
  nf : ℕ
  d : Fin nc ⊕ Fin nf → Fin nc ⊕ Fin nf → ℚ
  k : ℕ

/-- Admissible: `d` is a finite metric on locations, i.e. a pseudometric on the indices
(distinct indices may share a location, distance zero), `k ≥ 1` and `F ≠ ∅`. -/
structure RInst.Valid (I : RInst) : Prop where
  dist_self : ∀ x, I.d x x = 0
  dist_nonneg : ∀ x y, 0 ≤ I.d x y
  dist_comm : ∀ x y, I.d x y = I.d y x
  dist_triangle : ∀ x y z, I.d x z ≤ I.d x y + I.d y z
  k_pos : 1 ≤ I.k
  nf_pos : 1 ≤ I.nf

/-- `cost(S) = Σ_{p ∈ D} min_{s ∈ S} d(p,s)` for nonempty `S ⊆ F`. -/
def RInst.cost (I : RInst) (S : Finset (Fin I.nf)) (hS : S.Nonempty) : ℚ :=
  ∑ p : Fin I.nc, S.inf' hS (fun s => I.d (Sum.inl p) (Sum.inr s))

/-- Sets over which `opt_k` minimizes: `1 ≤ |S| ≤ k`. -/
def RInst.feas (I : RInst) : Finset (Finset (Fin I.nf)) :=
  (Finset.univ : Finset (Fin I.nf)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ I.k)

theorem RInst.nonempty_of_mem_feas {I : RInst} {S : Finset (Fin I.nf)} (h : S ∈ I.feas) :
    S.Nonempty := by
  simp only [RInst.feas, Finset.mem_filter] at h
  exact Finset.card_pos.mp (by omega)

theorem RInst.feas_nonempty (I : RInst) (h1 : 1 ≤ I.k) (h2 : 1 ≤ I.nf) : I.feas.Nonempty :=
  ⟨{⟨0, h2⟩}, by simp [RInst.feas, h1]⟩

/-- `opt_k` (the feasible family is nonempty since `k ≥ 1` and `F ≠ ∅`). -/
def RInst.opt (I : RInst) (h1 : 1 ≤ I.k) (h2 : 1 ≤ I.nf) : ℚ :=
  I.feas.attach.inf' (Finset.attach_nonempty_iff.mpr (I.feas_nonempty h1 h2))
    (fun S => I.cost S.1 (RInst.nonempty_of_mem_feas S.2))

/-- Binary encoding: `|D|`, `|F|`, `k`, and the `(|D|+|F|)`-square table of rational
distances, clients indexed first. -/
def RInst.enc (I : RInst) : List Bool :=
  encNat I.nc ++ encNat I.nf ++ encNat I.k ++
    encList (encList encRat) (List.ofFn fun i : Fin (I.nc + I.nf) => List.ofFn
      fun j : Fin (I.nc + I.nf) => I.d (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))

/-- Theorem main:theorem (global application), probability and expectation bounds for one and
the same algorithm. The polynomial `p` bounds both the running time on every coin string and
the number of coin bits. -/
theorem reading_recovery_global :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℝ, 0 < a →
      ∃ M : Machine (Option Bool) Bool, ∃ p : Polynomial ℕ,
        ∀ I : RInst, ∀ hI : I.Valid,
          ∃ out : (Fin (p.eval I.enc.length) → Bool) → Finset (Fin I.nf),
          ∃ hne : ∀ r, (out r).Nonempty,
            (∀ r, (out r).card ≤ I.k ∧
              M.OutputsWithin (coinInput I.enc (List.ofFn r)) (encSet (out r))
                (p.eval I.enc.length)) ∧
            1 - ((I.nc + I.nf + 2 : ℕ) : ℝ) ^ (-a) ≤
              coinProb (p.eval I.enc.length) (fun r =>
                ((I.cost (out r) (hne r) : ℚ) : ℝ) ≤
                  (2 - σ) * ((I.opt hI.k_pos hI.nf_pos : ℚ) : ℝ)) ∧
            coinMean (p.eval I.enc.length) (fun r => ((I.cost (out r) (hne r) : ℚ) : ℝ)) ≤
              (2 - σ) * ((I.opt hI.k_pos hI.nf_pos : ℚ) : ℝ) := sorry

/-! ## Recovery paper: normalized instances and refined recovery -/

/-- A normalized instance: clients `Fin nc`, facilities `Fin nf` (disjoint indices) and
natural-number distances. -/
structure NInst where
  nc : ℕ
  nf : ℕ
  d : Fin nc ⊕ Fin nf → Fin nc ⊕ Fin nf → ℕ

/-- Normalized: a metric on the indices whose distances between distinct indices are positive
integers at most `Q(N)`, `N = |D| + |F|`. -/
structure NInst.Valid (Q : Polynomial ℕ) (I : NInst) : Prop where
  dist_self : ∀ x, I.d x x = 0
  dist_comm : ∀ x y, I.d x y = I.d y x
  dist_triangle : ∀ x y z, I.d x z ≤ I.d x y + I.d y z
  dist_pos : ∀ x y, x ≠ y → 1 ≤ I.d x y
  dist_le : ∀ x y, I.d x y ≤ Q.eval (I.nc + I.nf)

/-- `cost(S)` for nonempty `S`. -/
def NInst.cost (I : NInst) (S : Finset (Fin I.nf)) (hS : S.Nonempty) : ℕ :=
  ∑ p : Fin I.nc, S.inf' hS (fun s => I.d (Sum.inl p) (Sum.inr s))

/-- Client `p` is assigned to `i ∈ O`: `i` is a nearest member of `O`, and the
smallest-index one among the nearest (fixed priorities = facility index order). -/
def NInst.Assigned (I : NInst) (O : Finset (Fin I.nf)) (i : Fin I.nf) (p : Fin I.nc) : Prop :=
  i ∈ O ∧ (∀ i' ∈ O, I.d (Sum.inl p) (Sum.inr i) ≤ I.d (Sum.inl p) (Sum.inr i')) ∧
    (∀ i' ∈ O, I.d (Sum.inl p) (Sum.inr i') = I.d (Sum.inl p) (Sum.inr i) → i ≤ i')

/-- The cluster `C_i`. -/
def NInst.cluster (I : NInst) (O : Finset (Fin I.nf)) (i : Fin I.nf) : Finset (Fin I.nc) :=
  Finset.univ.filter (I.Assigned O i)

/-- `P_i = Σ_{p ∈ C_i} d(p,i)`. -/
def NInst.Pclust (I : NInst) (O : Finset (Fin I.nf)) (i : Fin I.nf) : ℕ :=
  ∑ p ∈ I.cluster O i, I.d (Sum.inl p) (Sum.inr i)

/-- The recovery promise for the anchor `S`, certified by a comparison solution `O`, its
good centers `good` (bad centers are `O \ good`) and the proxy map `φ` on good centers. -/
structure NInst.Promise (I : NInst) (μ L₀ : ℝ) (S O good : Finset (Fin I.nf))
    (φ : Fin I.nf → Fin I.nf) (hO : O.Nonempty) : Prop where
  card_eq : O.card = S.card
  cost_pos : 0 < I.cost O hO
  good_sub : good ⊆ O
  proxy_mem : ∀ i ∈ good, φ i ∈ S
  proxy_inj : Set.InjOn φ good
  proxy_cost : ((∑ i ∈ good, ∑ p ∈ I.cluster O i, I.d (Sum.inl p) (Sum.inr (φ i)) : ℕ) : ℝ) ≤
    ((∑ i ∈ good, I.Pclust O i : ℕ) : ℝ) + μ * (I.cost O hO : ℝ)
  bad_few : ((O \ good).card : ℝ) ≤ L₀ * Real.log ((I.nc + I.nf : ℕ) : ℝ)

/-- Input of the recovery algorithm: the normalized instance, the anchor `S`, and `ζ`. -/
def NInst.recInput (I : NInst) (S : Finset (Fin I.nf)) (ζ : ℚ) : List Bool :=
  encNat I.nc ++ encNat I.nf ++
    encList (encList encNat) (List.ofFn fun i : Fin (I.nc + I.nf) => List.ofFn
      fun j : Fin (I.nc + I.nf) => I.d (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) ++
    selfDelim (encSet S) ++ encRat ζ

/-- Theorem ref:recovery (refined recovery). The fixed polynomial `Q`, `ε`, `L₀`, `μ` are
quantified first; the machine (and its time constants and coin count) is chosen next, before
the instance, the anchor `S`, `ζ`, and the certificate `O`, partition, proxies. -/
theorem reading_recovery_refined :
    ∀ Q : Polynomial ℕ, ∀ ε : ℝ, 0 < ε → ∀ L₀ : ℝ, 0 < L₀ →
    ∀ μ : ℚ, 0 < μ → (μ : ℝ) ≤ min (1 / 4) (ε / 12) →
      ∃ M : Machine (Option Bool) Bool, ∃ c e : ℕ, ∃ ρ : List Bool → ℕ,
        ∀ I : NInst, I.Valid Q →
        ∀ S : Finset (Fin I.nf), 1 ≤ S.card →
        ∀ ζ : ℚ, 0 < ζ → ζ < 1 →
        ∀ (O good : Finset (Fin I.nf)) (φ : Fin I.nf → Fin I.nf) (hO : O.Nonempty),
          I.Promise μ L₀ S O good φ hO →
          ∃ out : (Fin (ρ (I.recInput S ζ)) → Bool) → Finset (Fin I.nf),
          ∃ hne : ∀ r, (out r).Nonempty,
          ∃ t : ℕ,
            (t : ℝ) ≤ c * (((I.nc + I.nf : ℕ) : ℝ) + Real.log (1 / (ζ : ℝ)) + 1) ^ e +
              c * (encRat ζ).length ∧
            ρ (I.recInput S ζ) ≤ t ∧
            (∀ r, (out r).card ≤ S.card ∧
              M.OutputsWithin (coinInput (I.recInput S ζ) (List.ofFn r)) (encSet (out r)) t) ∧
            1 - (ζ : ℝ) ≤ coinProb (ρ (I.recInput S ζ)) (fun r =>
              ((I.cost (out r) (hne r) : ℕ) : ℝ) ≤
                (1 + 2 / Real.exp 1 + ε) * ((I.cost O hO : ℕ) : ℝ)) := sorry

end

end ReaderA

/-
Ambiguities and choices (reader A).

Computation model (both papers).
* An algorithm is a `Turing.FinTM2` (finitely many stacks, labels and internal states) whose
  input-stack alphabet is identified (`≃`) with `Bool` and output-stack alphabet with `Bool`;
  a randomized algorithm has input alphabet `Option Bool`. I additionally require EVERY stack
  alphabet to be finite (`alphabetsFinite`); Mathlib only asks this of the input stack. A
  machine of the text has a finite tape alphabet; with finite internal states only finitely
  many symbols can ever be pushed anyway, so the extra condition loses nothing and rules out
  reading the model as permitting arbitrary objects per cell.
* "Outputs y within t steps" is `Nonempty (Turing.TM2OutputsInTime ...)` (the Mathlib notion
  is data, a `Type`). It is exact-output: halt with exactly the encoding of `y` on the output
  stack. Since the machine is deterministic, existence of the witnessing output object is
  the same as "the" output.
* Polynomial time: `p : Polynomial ℕ` evaluated at the input length (Mathlib's convention in
  `TM2ComputableInPolyTime`), or for the recovery theorem an explicit bound
  `c·(N + log(1/ζ) + 1)^e + c·|enc ζ|` (see below).
* Randomized algorithms: a deterministic machine reading `x`, a separator `none`, and a coin
  string `r` (bits as `some b`). The number of coin bits is a function of the input only
  (`p.eval |x|` in main:theorem; `ρ x ≤ t` in ref:recovery), so the probability space is fixed
  per input. Probability = fraction of coin strings (`coinProb`), expectation = average
  (`coinMean`). The output as a function of the coins is `out`; "always" properties and the
  running-time bound are required for EVERY coin string (worst case on every execution).
* Encodings: naturals by `Nat.bits` made self-delimiting (each bit doubled with a marker,
  then a terminator, length linear in the bit length), integers by sign bit plus absolute
  value, rationals by numerator and denominator in lowest terms, lists self-delimited, sets of
  indices by characteristic bit vectors (length `n`, polynomial in the encoding since the
  `n × n` distance table is part of the input anyway). All lengths are within constant
  factors of the usual binary encoding, so "polynomial in the binary encoding length" is the
  same class of bounds.
* P and NP: languages `Set (List Bool)`; P = decided (one output bit) by a machine of the
  model in time `p(|x|)`; NP = there is a P-language verifier `Ver` and a polynomial `c`
  with `x ∈ L ↔ ∃ w, |w| ≤ c(|x|) ∧ ⟨x,w⟩ ∈ Ver`, where `⟨x,w⟩` self-delimits `x`. These
  are the textbook definitions (deterministic multi-tape TM time is polynomially equivalent
  to the multi-stack model). The hypothesis is `ClassP ≠ ClassNP`.

Threshold paper.
* Instance: points `Fin n`, a rational distance table `d` which is a METRIC (zero exactly on
  the diagonal, so distinct points have positive distance), clients `J` and facilities `F` as
  sets of points; a point in `J ∩ F` is both a client and a facility ("a common metric space";
  "we do not require F = J"). The metric is "on the points carrying J and F": I require
  `J ∪ F = univ` (extra points would not change cost). With a metric and `J` a set, two clients
  never share a location; this is the literal meaning of "metric". `k` is part of the input
  with `1 ≤ k ≤ |F|` (hypothesis of thm:main, built into `Valid`).
* `d(j,S)` and `cost(S)` are defined only for nonempty `S` (`Finset.inf'` with a nonemptiness
  proof, no junk). `OPT_k` is `inf'` over the feasible family `S ⊆ F, 1 ≤ |S| ≤ k`, nonempty
  because `F` is nonempty (`1 ≤ k ≤ |F|`): a singleton is feasible. The empty-client instance
  has cost zero automatically (empty sum).
* Output `S`: the text's `S` has `|S| ≤ k` and its cost uses `d(j,S)`, defined only for
  nonempty `S`; I require the output `S` to be nonempty (when `J = ∅` any nonempty set is
  optimal, so nothing is lost). It is output as its characteristic bit vector of length `n`.
* `ε` is a real number `> 0`; the machine and its polynomial are chosen after `ε` ("the
  polynomial may depend on ε"), and before the instance (one algorithm). `e = Real.exp 1`.
* Corollary: the set of all real `α` admitting a deterministic polynomial-time algorithm with
  cost `≤ α·OPT_k` on every admissible instance. I take all real `α`, not only `α ≥ 1`: since
  instances with `OPT_k > 0` exist, every achievable `α` is `≥ 1`, so the set is the same.
  Stated as `IsGLB achievableFactors (1 + 2/e)` (lower bound, and every larger real exceeds
  some member is the content of greatest-lower-bound), so no `sInf` junk and no attainment.
  The Max-k-Coverage/Feige sentences are not stated.

Recovery paper.
* Instance model kept separate: clients `Fin nc`, facilities `Fin nf`, distances on the
  disjoint union of indices. "May share locations": I allow a pseudometric (distinct indices
  at distance zero), which is a metric on the locations. `k ≥ 1` and `F ≠ ∅` (needed for
  `opt_k` to exist; `k > |F|` allowed). `N = nc + nf`.
* main:theorem: `σ` first, then for every real `a > 0` one machine and one polynomial `p`
  (degree may depend on `a`); `p` bounds the running time on every coin string and is also
  the coin count. Output `S` is nonempty (cost needs it), `S ⊆ F` by type, `|S| ≤ k` on every
  coin string. `(N+2)^(-a)` is `Real.rpow` of a positive base. The expectation sentence is
  put INSIDE the same existential (same `σ`, same machine for each `a`): "the same algorithm
  can be chosen to satisfy" says one algorithm meets both; a separate theorem would allow
  different algorithms.
* ref:recovery: normalized instance with natural-number distances, a metric, `≥ 1` between
  distinct indices and `≤ Q(N)` for a polynomial `Q` fixed first. `ε > 0` and `L₀ > 0` real,
  `μ` rational with `0 < μ ≤ min(1/4, ε/12)`. These fixed parameters are quantified before the
  machine, so the machine may depend on them; this is how "given μ, L₀" is modelled (they are
  hard-wired rather than read from the tape; `L₀` is real and need not be encodable). The
  machine reads the instance, `S` (bit vector) and `ζ ∈ (0,1)` (rational in binary), never
  `O`, `P`, the partition or the proxies.
* Hypothesis: `O ⊆ F` (by type), `|O| = h = |S| ≥ 1`, `cost(O) = P > 0`; good centers `good ⊆ O`,
  bad `O \ good`; proxies `φ i ∈ S` for good `i`, injective on good centers; the clusters
  `C_i` use nearest-member assignment with ties broken by smallest facility index (my choice
  of the "fixed priorities"); proxy inequality and `m = |bad| ≤ L₀ log N` with natural log
  (`N ≥ 1` since `S ≠ ∅`, so `Real.log` is of a positive number). The existential hypothesis
  is written as a universally quantified certificate implying the conclusion, equivalent
  since the output does not depend on the certificate; `P` in the conclusion is that
  certificate's cost.
* Conclusions, under the hypothesis: on every coin string, `Ŝ ⊆ F` (type), `1 ≤ |Ŝ| ≤ h`
  (nonempty needed for cost), halting within `t`; with probability `≥ 1 - ζ`,
  `cost(Ŝ) ≤ (1 + 2/e + ε)·P`.
* Running time "polynomial in N and log(1/ζ)": `t ≤ c·(N + log(1/ζ) + 1)^e + c·|enc ζ|`. The
  additive linear term in the length of `ζ`'s encoding lets the machine read `ζ`; without it
  a pathological encoding of a `ζ` close to 1 (huge numerator and denominator, tiny
  `log(1/ζ)`) could not even be read. The coin count `ρ(x)` is at most `t`.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)


open Turing Classical

namespace ReaderB

/-! ## Computation model (shared prelude)

Words are lists over a five-letter alphabet `Sym`: binary digits, a separator, and two coin symbols.
A `Machine` is a Mathlib `FinTM2` together with equivalences of its input and output stack alphabets
with `Sym`, and with every stack alphabet finite. `Machine.Outputs M w o t` says: started on input
stack `w`, the machine halts after at most `t` steps with output stack `o` and all other stacks empty.
-/

inductive Sym
  | b0 | b1 | sep | c0 | c1
  deriving DecidableEq

instance : Fintype Sym :=
  ⟨⟨{Sym.b0, Sym.b1, Sym.sep, Sym.c0, Sym.c1}, by decide⟩, by intro x; cases x <;> decide⟩

structure Machine where
  tm : FinTM2
  finStacks : ∀ k, Finite (tm.Γ k)
  ia : tm.Γ tm.k₀ ≃ Sym
  oa : tm.Γ tm.k₁ ≃ Sym

def Machine.Outputs (M : Machine) (w o : List Sym) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (w.map M.ia.symm) (some (o.map M.oa.symm)) t)

/-- A natural number in binary (little-endian, no leading zeros; zero is the single digit `b0`). -/
def encN (n : ℕ) : List Sym :=
  if n = 0 then [Sym.b0] else (Nat.bits n).map (fun b => if b then Sym.b1 else Sym.b0)

/-- A nonnegative rational: reduced numerator, separator, denominator, separator. -/
def encQ (q : ℚ) : List Sym := encN q.num.natAbs ++ [Sym.sep] ++ encN q.den ++ [Sym.sep]

def bitsSym (w : List Bool) : List Sym := w.map (fun b => if b then Sym.b1 else Sym.b0)

def coinSym (c : List Bool) : List Sym := c.map (fun b => if b then Sym.c1 else Sym.c0)

/-- A subset of `Fin n` as its indicator word of length `n`. -/
def encSet {n : ℕ} (S : Finset (Fin n)) : List Sym :=
  (List.finRange n).map (fun i => if i ∈ S then Sym.b1 else Sym.b0)

/-! ## Complexity classes in the same model -/

def InP (L : Set (List Bool)) : Prop :=
  ∃ (M : Machine) (p : Polynomial ℕ), ∀ w : List Bool,
    (w ∈ L → M.Outputs (bitsSym w) [Sym.b1] (p.eval w.length)) ∧
    (w ∉ L → M.Outputs (bitsSym w) [Sym.b0] (p.eval w.length))

def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Machine) (p q : Polynomial ℕ),
    (∀ w c : List Bool, c.length ≤ p.eval w.length →
      (V.Outputs (bitsSym w ++ [Sym.sep] ++ bitsSym c) [Sym.b1] (q.eval (w.length + c.length + 1)) ∨
       V.Outputs (bitsSym w ++ [Sym.sep] ++ bitsSym c) [Sym.b0] (q.eval (w.length + c.length + 1)))) ∧
    ∀ w : List Bool, w ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval w.length ∧
      V.Outputs (bitsSym w ++ [Sym.sep] ++ bitsSym c) [Sym.b1] (q.eval (w.length + c.length + 1))

def PneNP : Prop := {L | InP L} ≠ {L | InNP L}

/-! ## Threshold paper: instances -/

/-- Points `Fin n`, a rational metric (zero only on the diagonal), clients `J`, candidate facilities
`F` (subsets of the points, possibly overlapping), and `1 ≤ k ≤ |F|`. -/
structure KMInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  J : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ
  d_self : ∀ x, d x x = 0
  d_pos : ∀ x y, x ≠ y → 0 < d x y
  d_symm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  k_pos : 1 ≤ k
  k_le : k ≤ F.card

namespace KMInst

/-- `d(j,S)` for nonempty `S`. -/
def dS (I : KMInst) (j : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  S.inf' hS (I.d j)

def cost (I : KMInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  ∑ j ∈ I.J, I.dS j S hS

/-- Costs of all `S ⊆ F` with `1 ≤ |S| ≤ k`. -/
def costs (I : KMInst) : Set ℝ :=
  {v | ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty), S ⊆ I.F ∧ S.card ≤ I.k ∧ (I.cost S hS : ℝ) = v}

noncomputable def OPT (I : KMInst) : ℝ := sInf I.costs

/-- The minimum exists (the family is finite and nonempty since `1 ≤ k ≤ |F|`). -/
theorem reading_OPT_isLeast (I : KMInst) : IsLeast I.costs I.OPT := sorry

end KMInst

def encKM (I : KMInst) : List Sym :=
  encN I.n ++ [Sym.sep] ++ encN I.k ++ [Sym.sep] ++
  (List.finRange I.n).flatMap (fun i => (List.finRange I.n).flatMap (fun j => encQ (I.d i j))) ++
  encSet I.J ++ [Sym.sep] ++ encSet I.F ++ [Sym.sep]

/-! ## O153, threshold paper, Theorem thm:main -/

theorem reading_threshold_main (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : Machine) (P : Polynomial ℕ), ∀ I : KMInst,
      ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty),
        M.Outputs (encKM I) (encSet S) (P.eval (encKM I).length) ∧
        S ⊆ I.F ∧ S.card ≤ I.k ∧
        (I.cost S hS : ℝ) ≤ (1 + 2 / Real.exp 1 + ε) * I.OPT := sorry

/-! ## Corollary cor:threshold -/

/-- Factors `α ≥ 1` achieved by one deterministic polynomial-time algorithm on every instance. -/
def Factors : Set ℝ :=
  {α | 1 ≤ α ∧ ∃ (M : Machine) (P : Polynomial ℕ), ∀ I : KMInst,
      ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty),
        M.Outputs (encKM I) (encSet S) (P.eval (encKM I).length) ∧
        S ⊆ I.F ∧ S.card ≤ I.k ∧ (I.cost S hS : ℝ) ≤ α * I.OPT}

theorem reading_threshold_cor_glb (h : PneNP) : IsGLB Factors (1 + 2 / Real.exp 1) := sorry

theorem reading_threshold_cor_sInf (h : PneNP) :
    Factors.Nonempty ∧ BddBelow Factors ∧ sInf Factors = 1 + 2 / Real.exp 1 := sorry

/-! ## O153, recovery paper: instances (clients and facilities separately, shared locations allowed) -/

/-- Client indices `Fin nD`, facility indices `Fin nF`, a rational pseudometric on `Fin nD ⊕ Fin nF`
(distance zero between distinct indices = shared location). -/
structure RInst where
  nD : ℕ
  nF : ℕ
  d : (Fin nD ⊕ Fin nF) → (Fin nD ⊕ Fin nF) → ℚ
  d_self : ∀ x, d x x = 0
  d_nonneg : ∀ x y, 0 ≤ d x y
  d_symm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z

namespace RInst

def N (I : RInst) : ℕ := I.nD + I.nF

def costR (I : RInst) (S : Finset (Fin I.nF)) (hS : S.Nonempty) : ℚ :=
  ∑ p : Fin I.nD, S.inf' hS (fun i => I.d (Sum.inl p) (Sum.inr i))

/-- Normalized representation: distinct indices at positive integer distance at most `Q(N)`. -/
def Normalized (Q : Polynomial ℕ) (I : RInst) : Prop :=
  ∀ x y, x ≠ y → ∃ z : ℕ, 1 ≤ z ∧ I.d x y = z ∧ z ≤ Q.eval I.N

noncomputable def OPTR (I : RInst) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ (S : Finset (Fin I.nF)) (hS : S.Nonempty), S.card ≤ k ∧ (I.costR S hS : ℝ) = v}

end RInst

def enumIdx (nD nF : ℕ) : List (Fin nD ⊕ Fin nF) :=
  (List.finRange nD).map Sum.inl ++ (List.finRange nF).map Sum.inr

def encMatrix (I : RInst) : List Sym :=
  (enumIdx I.nD I.nF).flatMap (fun x => (enumIdx I.nD I.nF).flatMap (fun y => encQ (I.d x y)))

/-- Input of the recovery algorithm: instance, anchor `S`, `μ`, `L₀`, `ζ`. -/
def encRec (I : RInst) (S : Finset (Fin I.nF)) (μ L₀ ζ : ℚ) : List Sym :=
  encN I.nD ++ [Sym.sep] ++ encN I.nF ++ [Sym.sep] ++ encMatrix I ++ encSet S ++ [Sym.sep] ++
  encQ μ ++ encQ L₀ ++ encQ ζ

/-- Input of the global algorithm: instance and `k`. -/
def encGlobal (I : RInst) (k : ℕ) : List Sym :=
  encN I.nD ++ [Sym.sep] ++ encN I.nF ++ [Sym.sep] ++ encN k ++ [Sym.sep] ++ encMatrix I

/-- The certificate of the recovery hypothesis: comparison solution `O`, a priority map `π` for ties,
the nearest-center assignment `a`, good/bad partition, proxies `φ`. -/
structure Cert (I : RInst) (S : Finset (Fin I.nF)) (μ L₀ : ℚ) where
  O : Finset (Fin I.nF)
  π : Fin I.nF → ℕ
  a : Fin I.nD → Fin I.nF
  good : Finset (Fin I.nF)
  bad : Finset (Fin I.nF)
  φ : Fin I.nF → Fin I.nF
  card_O : O.card = S.card
  π_inj : Set.InjOn π O
  a_mem : ∀ p, a p ∈ O
  a_near : ∀ p, ∀ i ∈ O, I.d (Sum.inl p) (Sum.inr (a p)) ≤ I.d (Sum.inl p) (Sum.inr i)
  a_tie : ∀ p, ∀ i ∈ O, I.d (Sum.inl p) (Sum.inr i) = I.d (Sum.inl p) (Sum.inr (a p)) → π (a p) ≤ π i
  disj : Disjoint good bad
  union : good ∪ bad = O
  φ_inj : Set.InjOn φ good
  φ_mem : ∀ i ∈ good, φ i ∈ S
  P_pos : 0 < ∑ p : Fin I.nD, I.d (Sum.inl p) (Sum.inr (a p))
  proxy : ∑ i ∈ good, ∑ p ∈ Finset.univ.filter (fun p => a p = i), I.d (Sum.inl p) (Sum.inr (φ i)) ≤
    (∑ i ∈ good, ∑ p ∈ Finset.univ.filter (fun p => a p = i), I.d (Sum.inl p) (Sum.inr i)) +
      μ * ∑ p : Fin I.nD, I.d (Sum.inl p) (Sum.inr (a p))
  bad_small : (bad.card : ℝ) ≤ (L₀ : ℝ) * Real.log (I.nD + I.nF : ℕ)

/-- `P`: the cost of the comparison solution. -/
def Cert.P {I : RInst} {S : Finset (Fin I.nF)} {μ L₀ : ℚ} (C : Cert I S μ L₀) : ℚ :=
  ∑ p : Fin I.nD, I.d (Sum.inl p) (Sum.inr (C.a p))

/-- Theorem ref:recovery. Order: `ε, L₀, Q, μ`, then the algorithm and its polynomial, then the
instance, anchor, `ζ` and certificate. -/
theorem reading_recovery (ε : ℝ) (hε : 0 < ε) (L₀ : ℚ) (hL : 0 < L₀) (Q : Polynomial ℕ)
    (μ : ℚ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 4) (hμ2 : (μ : ℝ) ≤ ε / 12) :
    ∃ (M : Machine) (P : MvPolynomial (Fin 2) ℕ),
      ∀ (I : RInst) (_ : I.Normalized Q) (S : Finset (Fin I.nF)) (_ : 1 ≤ S.card)
        (ζ : ℚ) (_ : 0 < ζ) (_ : ζ < 1) (C : Cert I S μ L₀),
        ∃ (Sh : (Fin (MvPolynomial.eval ![I.N, Nat.clog 2 ⌈ζ⁻¹⌉₊] P) → Bool) → Finset (Fin I.nF))
          (hne : ∀ c, (Sh c).Nonempty),
          (∀ c, M.Outputs (encRec I S μ L₀ ζ ++ coinSym (List.ofFn c)) (encSet (Sh c))
                  (MvPolynomial.eval ![I.N, Nat.clog 2 ⌈ζ⁻¹⌉₊] P) ∧
                (Sh c).card ≤ S.card) ∧
          (1 - (ζ : ℝ)) ≤
            ((Finset.univ.filter (fun c => (I.costR (Sh c) (hne c) : ℝ) ≤
                (1 + 2 / Real.exp 1 + ε) * (C.P : ℝ))).card : ℝ) /
              2 ^ (MvPolynomial.eval ![I.N, Nat.clog 2 ⌈ζ⁻¹⌉₊] P) := sorry

/-- Theorem main:theorem (probability and expectation for the same algorithm). -/
theorem reading_global : ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℝ, 0 < a →
    ∃ (M : Machine) (P : Polynomial ℕ),
      ∀ (I : RInst) (k : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ I.nF),
        ∃ (Sc : (Fin (P.eval (encGlobal I k).length) → Bool) → Finset (Fin I.nF))
          (hne : ∀ c, (Sc c).Nonempty),
          (∀ c, M.Outputs (encGlobal I k ++ coinSym (List.ofFn c)) (encSet (Sc c))
                  (P.eval (encGlobal I k).length) ∧ (Sc c).card ≤ k) ∧
          (1 - ((I.nD + I.nF + 2 : ℕ) : ℝ) ^ (-a) ≤
            ((Finset.univ.filter (fun c => (I.costR (Sc c) (hne c) : ℝ) ≤
                (2 - σ) * I.OPTR k)).card : ℝ) / 2 ^ (P.eval (encGlobal I k).length)) ∧
          ((∑ c, (I.costR (Sc c) (hne c) : ℝ)) / 2 ^ (P.eval (encGlobal I k).length) ≤
            (2 - σ) * I.OPTR k) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B, kmedian)

Machine model. `Machine` = Mathlib `FinTM2` + equivalences of the input and output stack alphabets with the
five-letter `Sym` + finiteness of EVERY stack alphabet (`finStacks`). Mathlib's `FinTM2` demands only that the
input stack alphabet is a `Fintype`; but a TM2 statement can push the value of an arbitrary function
`σ → Γ k`, so an infinite work-stack alphabet would let a machine store and compute with unboundedly rich
cells, which is not "an algorithm". `Outputs M w o t` is Mathlib's `TM2OutputsInTime`: halting within at most t
steps with the output stack exactly `o` and every other stack empty (Mathlib's `haltList`). "Polynomial running
time" = a `Polynomial ℕ` evaluated at the input length (the length of the Sym word), chosen after the machine.

Encodings. Natural numbers: binary, little-endian, zero as one digit (so no field is empty). Rationals (only
nonnegative ones occur): reduced numerator, `sep`, denominator, `sep`; this is binary rational encoding, and a
non-reduced pair would change lengths only polynomially. A threshold instance: n and k in binary, the full n×n
distance table of encoded rationals, then indicator words of J and F; every field is delimited so the word is
parsed uniquely (n is known, so the table has n^2 entries). The input length is at least n^2 so a unary versus
binary point count makes no difference. The output set S is the indicator word of length n (n known from the
input), a canonical encoding of a subset of the points.

Threshold instance model. The points are `Fin n` with a PROPER metric (distance zero only on the diagonal);
J and F are arbitrary subsets, so a point can be both client and facility (co-located client and facility, d=0
between them as the same point). Because J and F are sets, two clients cannot share a location; that matches
"a finite set J of clients lying in a common metric space". A pseudometric reading would add multiplicities and
is the recovery paper's model, which I keep separate (`RInst`). Rational distances (type ℚ), nonnegativity follows
from positivity and symmetry/diagonal. `1 ≤ k ≤ |F|` is a field.

d(j,S), cost, OPT. `dS` is defined only for nonempty S via `Finset.inf'` (proof argument, no default).
`OPT` is `sInf` of the set of real costs of nonempty S ⊆ F with |S| ≤ k; the set is nonempty (F has at least
k ≥ 1 elements) and finite (images of finite sets), hence bounded below, so sInf is the minimum; I state this
as `reading_OPT_isLeast`. The empty-client instance is covered: J = ∅ gives cost 0 for every S and OPT = 0, and
the claim reads 0 ≤ 0; nothing special needed. I require the output S to be nonempty and in F: the text's
cost is defined only for nonempty S, and requiring nonemptiness is harmless (F is nonempty), though when J = ∅ it
is slightly stronger than the text.

Theorem thm:main. Quantifier order as printed: ε first (real, fixed), then one machine and one polynomial
(depending on ε), then every instance. Determinism: a single machine run, no coins. "S output" = indicator word.
The existential `∃ S` is harmless: the output word determines S, and the machine's output is a function of the
input; I assert that this function's value satisfies the conditions. cost(S) ≤ (1+2/e+ε)·OPT_k compared in ℝ
with e = Real.exp 1.

Corollary cor:threshold. `Factors` is the set of reals α ≥ 1 for which ONE deterministic polynomial-time machine
returns feasible sets of cost ≤ α·OPT_k on every instance. I restrict to α ≥ 1 (approximation factors); allowing
all reals changes nothing, since an instance with OPT > 0 (two points, one client at distance one from the only
facility) rules out α < 1. Nonempty by Theorem thm:main (1 + 2/e + ε ∈ Factors) and bounded below by 1 by
definition; I state `IsGLB` (the infimum without any junk) and, separately, nonempty ∧ bddBelow ∧ sInf = 1+2/e.
P ≠ NP is `PneNP : {L | InP L} ≠ {L | InNP L}` over languages `Set (List Bool)`. `InP`: a machine and a
polynomial deciding membership, output `[b1]` or `[b0]`; `InNP`: a polytime verifier machine that halts with
`[b1]` or `[b0]` on every (w, c) with |c| ≤ p(|w|), and w ∈ L iff some such certificate is accepted; the verifier
time is q(|w|+|c|+1) which is polynomial in |w| since |c| ≤ p(|w|). These are the standard classes: multi-stack
machines with finite alphabets and polynomial step bounds are polynomially equivalent to single-tape machines
(each TM2 step is a finite statement, constant work), the alphabet Sym ⊃ {b0,b1} with a separator is a
standard pairing. Attainment of the infimum is not stated.

Recovery paper. Instance: client indices Fin nD, facility indices Fin nF, a rational pseudometric on the sum
(zero distance between distinct indices means a shared location, which is the same as a metric on locations plus
maps of D and F into them). N = nD + nF. Normalized: all distinct indices at integer distance in [1, Q(N)] for a
fixed polynomial Q (so no shared locations in the normalized model, as printed). Q is fixed before the algorithm.
Parameters: ε real; L₀ taken RATIONAL because the algorithm is given it (a real L₀ can be replaced by a rational
at least L₀, which only weakens m ≤ L₀ log N to a larger bound but keeps the theorem, with a degree depending on
the fixed constants); μ rational with 0 < μ ≤ min{1/4, ε/12} (the min is written as two hypotheses); ζ ∈ (0,1)
rational. Hypothesis: an existential over the comparison solution is expressed by quantifying universally over a
certificate `C : Cert I S μ L₀` and concluding about the cost P = `C.P` of that certificate's O; this is
logically the printed reading, since the conclusion is about the P of the O whose existence is assumed (the
algorithm is chosen before S and O and does not depend on C). Fixed tie-breaking: an injective-on-O priority
`π` is part of the certificate, and the assignment `a` picks a nearest center with smallest priority; the text's
"fixed priorities" is unspecified, so I allow any, which makes the theorem (weakly) stronger. |O| = h = |S|.
Good/bad partition: disjoint with union O. Proxies: φ injective on good, values in S. P_i, P_g and the proxy
inequality are written with rational sums over clusters C_i = {p | a p = i}; P > 0 is a field. `m ≤ L₀ log N`
with the natural logarithm `Real.log` of the natural number N = nD + nF; N ≥ 1 because |S| ≥ 1 forces a
facility, so `Real.log` is not applied to a nonpositive number (the certificate has O.card = S.card ≥ 1). The
algorithm is given S (indicator), μ, L₀, ζ as binary rationals, not O. Randomness: input word followed by the
coin symbols `c0/c1` of a string of length r = P(N, ⌈log₂-ish⌉) where the second argument is
`Nat.clog 2 ⌈ζ⁻¹⌉₊` (at least 1 since ζ < 1, so ζ⁻¹ > 1 and no junk), polynomial `P : MvPolynomial (Fin 2) ℕ`
in N and that integer logarithm of 1/ζ. The same r bounds the step count (reading a coin takes a step, so coin
string length = time bound is without loss: ignore extra coins). "always" (|Ŝ| ≤ h and Ŝ ⊆ F, F being the
index type): for EVERY coin string the machine halts within r steps with an output word that is the indicator
of a nonempty Ŝ with |Ŝ| ≤ h. The cost bound holds for a fraction ≥ 1 − ζ of coin strings (probability = fraction
of the 2^r strings). Ŝ is required nonempty because the cost is defined only for nonempty sets. The running
time bound is polynomial in N and log(1/ζ) with the polynomial depending on ε, L₀, Q, μ (all fixed before M).
The time of the model counts reading the whole input, whose length is polynomially bounded in N by normalization.

Theorem main:theorem. σ first, absolute; then a > 0 real; then machine and polynomial (depending on a); instance
(general rational pseudometric, any k ≥ 1, at least one facility so a nonempty feasible set exists). `OPTR` is
`sInf` of a nonempty finite set of reals bounded below by 0. Coin string length = time bound = polynomial in the
encoding bit length (polynomial in the bit length of the rational metric input; the polynomial's degree
depends on `a`). Probability bound `1 − (nD+nF+2)^(−a)` with `Real.rpow` of a positive base. The expectation
statement is placed in the SAME existential (same machine, same outputs `Sc c`), which is the text's "the same
algorithm can be chosen"; expectation = average over the 2^r coin strings of the cost of the output.
-/

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)


/-!
Reader C, family kmedian: reading of `threshold.tex` and `recovery.tex`.
Computation model: Mathlib's `Turing.TM2ComputableAux Bool Bool` (a `FinTM2` whose input and
output stacks have alphabets equivalent to `Bool`), run with `Turing.TM2OutputsInTime`.
Mathlib's `FinTM2` requires `Fintype` only for the input stack alphabet `Γ k₀`, the stack index
type `K`, the labels `Λ` and the states `σ`. We do not add a finiteness requirement on the other
stack alphabets, following Mathlib: the text's algorithms use finitely many symbols per stack.
`TM2OutputsInTime` is data (a proof-carrying structure), so each run is stated as `Nonempty`.
-/

open Real Finset

namespace ReaderC

/-! ## Threshold paper: instances

A point set is `Fin n`. A finite rational metric is `d : Fin n → Fin n → ℚ` with symmetry,
`d x y = 0 ↔ x = y` (so distinct points are at positive distance, as a metric space requires),
and the triangle inequality. Nonnegativity follows from these axioms.
Clients `J` and facilities `F` are subsets of the same point set, so a point may be both a client
and a facility, and `J` and `F` may overlap or be disjoint.
`k` is part of the input. The instance is valid when `1 ≤ k ≤ |F|`.
-/

structure KInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  J : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ

def IsRatMetric (I : KInst) : Prop :=
  (∀ x y, I.d x y = I.d y x) ∧ (∀ x y, I.d x y = 0 ↔ x = y) ∧
    (∀ x y z, I.d x z ≤ I.d x y + I.d y z)

def KValid (I : KInst) : Prop :=
  IsRatMetric I ∧ 1 ≤ I.k ∧ I.k ≤ I.F.card

/-- `d(j,S)` for a nonempty `S`. The proof `hS` makes `inf'` total. -/
def dS (I : KInst) (j : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  S.inf' hS (fun i => I.d j i)

/-- `cost(S)` for a nonempty `S`, as a real number (sum over clients in `J`). An empty client
set gives cost zero. -/
def kcost (I : KInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℝ :=
  ∑ j ∈ I.J, ((dS I j S hS : ℚ) : ℝ)

/-- `OPT_k` as `sInf` of the costs of sets `S ⊆ F` with `1 ≤ |S| ≤ k`.
The set is nonempty for a valid instance (take any singleton of `F`, since `1 ≤ |F|`), and it is
bounded below by `0` (`dS` is a minimum of nonnegative distances), so `sInf` is the minimum.
-/
noncomputable def kOPT (I : KInst) : ℝ :=
  sInf {q : ℝ | ∃ S : Finset (Fin I.n), S ⊆ I.F ∧ ∃ hS : S.Nonempty,
    S.card ≤ I.k ∧ q = kcost I S hS}

/-! ## Encodings and the algorithm model

Encoding of an instance: a parameter `encI : KInst → List Bool`. The text says "binary encoding";
we keep the encoding abstract, so the statements hold for each fixed binary encoding, and running
time is measured in `(encI I).length`. (Comment: any reasonable binary encoding has length
polynomially related to the text's, so the reading is faithful for every such encoding.)
Output encoding: the indicator vector of `S` over the `n` points, `encS`. Since it is injective
in `S`, a machine output determines `S`.
-/

def encS (I : KInst) (S : Finset (Fin I.n)) : List Bool :=
  List.ofFn (fun i : Fin I.n => decide (i ∈ S))

/-- A deterministic polynomial-time algorithm (a `TM2ComputableAux Bool Bool` with a polynomial
time bound `p`), which on every valid instance halts with the indicator vector of a set `S` that
is feasible (`S ⊆ F`, `1 ≤ |S| ≤ k`) and has cost at most `α · OPT_k`.
The quantifier order is: the machine and `p` are chosen first, then the instance. -/
def KAlg (encI : KInst → List Bool) (α : ℝ) : Prop :=
  ∃ (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ I : KInst, KValid I →
    ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty), S ⊆ I.F ∧ S.card ≤ I.k ∧
      kcost I S hS ≤ α * kOPT I ∧
      Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (encI I))
        (some (List.map A.outputAlphabet.invFun (encS I S))) (p.eval (encI I).length))

/-- Classes P and NP over `Bool`-languages, in the same machine model. -/
def DecidesIn (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (L : Set (List Bool)) : Prop :=
  ∀ w : List Bool, ∃ b : Bool,
    (Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun w)
      (some (List.map A.outputAlphabet.invFun [b])) (p.eval w.length))) ∧ (b = true ↔ w ∈ L)

def InP (L : Set (List Bool)) : Prop :=
  ∃ (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), DecidesIn A p L

/-- Pair `(w, c)` with a unary length prefix for `w`, so that the verifier can split it. -/
def encPair (w c : List Bool) : List Bool :=
  List.replicate w.length false ++ true :: (w ++ c)

/-- NP: a polynomial-time verifier `V` and a polynomial bound `q` on certificates. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ), ∀ w : List Bool,
    (w ∈ L ↔ ∃ c : List Bool, c.length ≤ q.eval w.length ∧
      Nonempty (Turing.TM2OutputsInTime V.tm (List.map V.inputAlphabet.invFun (encPair w c))
        (some (List.map V.outputAlphabet.invFun [true])) (p.eval (encPair w c).length)))

/-! ## Theorem thm:main (threshold paper)

For every fixed `ε > 0` there is one deterministic algorithm, as stated in `KAlg`.
The statement is `KAlg encI (1 + 2/e + ε)`. -/

theorem reading_threshold_main (encI : KInst → List Bool) :
    ∀ ε : ℝ, 0 < ε → KAlg encI (1 + 2 / Real.exp 1 + ε) := by
  sorry

/-! ## Corollary cor:threshold

Under `P ≠ NP`: every real `α < 1 + 2/e` is not achieved by a deterministic polynomial-time
algorithm, and every real `α > 1 + 2/e` is achieved. Together these say the infimum of achieved
factors is `1 + 2/e`, with the infimum not asserted to be attained.
The second conjunct is the theorem applied with `ε = α - (1 + 2/e)`. -/

theorem reading_threshold_corollary (encI : KInst → List Bool)
    (hPNP : ¬ ∀ L : Set (List Bool), InNP L → InP L) :
    (∀ α : ℝ, α < 1 + 2 / Real.exp 1 → ¬ KAlg encI α) ∧
      (∀ α : ℝ, 1 + 2 / Real.exp 1 < α → KAlg encI α) := by
  sorry

/-! ## Recovery paper: instances and witnesses

Instance: disjoint index sets `D` (clients) and `F` (facilities) in one point set `Fin n`
(sharing locations is allowed, so the metric is on indices). `N = |D| + |F|`.
Normalized representation (Theorem ref:recovery): distances between distinct indices are
positive integers, bounded by `Q.eval N` for a fixed polynomial `Q`.
`k` is part of the instance (used by the global theorem only).
-/

structure RInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  D : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ

def RN (I : RInst) : ℕ := I.D.card + I.F.card

def NormRec (Q : Polynomial ℕ) (I : RInst) : Prop :=
  Disjoint I.D I.F ∧
    (∀ x y, I.d x y = I.d y x) ∧ (∀ x y, I.d x y = 0 ↔ x = y) ∧
    (∀ x y z, I.d x z ≤ I.d x y + I.d y z) ∧
    (∀ x y, x ≠ y → ∃ z : ℕ, 0 < z ∧ I.d x y = z ∧ z ≤ Q.eval (RN I))

def rd (I : RInst) (p i : Fin I.n) : ℝ := ((I.d p i : ℚ) : ℝ)

/-- `d(p,S)` for nonempty `S`, as a real. -/
def rdist (I : RInst) (p : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℝ :=
  ((S.inf' hS (fun s => I.d p s) : ℚ) : ℝ)

/-- `cost(S) = Σ_{p∈D} d(p,S)` for nonempty `S`. -/
def rcost (I : RInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℝ :=
  ∑ p ∈ I.D, rdist I p S hS

/-- `asg` is a nearest-center assignment of clients to `O`, ties broken by the fixed index order
(the smallest index wins). The algorithm never sees `asg`. -/
def IsAsg (I : RInst) (O : Finset (Fin I.n)) (asg : Fin I.n → Fin I.n) : Prop :=
  ∀ p ∈ I.D, asg p ∈ O ∧ (∀ i ∈ O, I.d p (asg p) ≤ I.d p i) ∧
    (∀ i ∈ O, I.d p (asg p) = I.d p i → asg p ≤ i)

/-- The cluster `C_i` of center `i`. -/
def Cl (I : RInst) (asg : Fin I.n → Fin I.n) (i : Fin I.n) : Finset (Fin I.n) :=
  I.D.filter (fun p => asg p = i)

/-- `Σ_{i ∈ T} Σ_{p ∈ C_i} d(p,i)` (the `P_T` of the text, for a set of centers `T`). -/
def Pc (I : RInst) (asg : Fin I.n → Fin I.n) (T : Finset (Fin I.n)) : ℝ :=
  ∑ i ∈ T, ∑ p ∈ Cl I asg i, rd I p i

/-- The hypothesis of Theorem ref:recovery for a given witness: a comparison solution `O ⊆ F`
of size `|S|` with cost `P = Pc O > 0`, a nearest-center assignment, good centers `good ⊆ O`
(bad = `O \ good`), and distinct proxies `φ i ∈ S` for good centers with the promise
`Σ_{good} Σ_{p ∈ C_i} d(p, φ_i) ≤ P_g + μ P` and `|bad| ≤ L₀ log N` (natural log).
-/
def RecWitness (I : RInst) (S O : Finset (Fin I.n)) (asg : Fin I.n → Fin I.n)
    (good : Finset (Fin I.n)) (φ : Fin I.n → Fin I.n) (μ L0 : ℝ) : Prop :=
  O ⊆ I.F ∧ O.card = S.card ∧ IsAsg I O asg ∧ good ⊆ O ∧ 0 < Pc I asg O ∧
    (∀ i ∈ good, φ i ∈ S) ∧ Set.InjOn φ good ∧
    (∑ i ∈ good, ∑ p ∈ Cl I asg i, rd I p (φ i)) ≤ Pc I asg good + μ * Pc I asg O ∧
    ((O \ good).card : ℝ) ≤ L0 * Real.log (RN I)

/-! ## Randomized model

A randomized algorithm is a deterministic machine `A` reading `x ++ coins`, where the coin string
has length `L = coinLen q I ζ` (a fixed polynomial of the input size and `log(1/ζ)`). The
probability of an event is `Set.ncard {c | …} / 2^L` over all coin strings. Outputs and times are
those of the machine on each coin string: `RunsIn A t x c y` says the run on input `x ++ c`
halts within `t` steps with output `y`. "Always" means for every coin string.
`x` is the encoding `encIn I S ζ` of the instance, the anchor `S`, and `ζ` (given as input).
The algorithm's time is stated as `p.eval (RN I + Nat.size ⌈1/ζ⌉₊)`, polynomial in `N` and in the
bit length of `ζ⁻¹`.
-/

def RunsIn (A : Turing.TM2ComputableAux Bool Bool) (t : ℕ) (x c y : List Bool) : Prop :=
  Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (x ++ c))
    (some (List.map A.outputAlphabet.invFun y)) t)

def coinLen (q : Polynomial ℕ) (I : RInst) (ζ : ℚ) : ℕ :=
  q.eval (RN I + Nat.size ⌈(1 / ζ : ℚ)⌉₊)

/-- Encoding of the recovery input `(I, S, ζ)`; a parameter (any fixed binary encoding). -/
def encS' (I : RInst) (S : Finset (Fin I.n)) : List Bool :=
  List.ofFn (fun i : Fin I.n => decide (i ∈ S))

/-- Theorem ref:recovery. The algorithm (`A`, `p`, `q`) is chosen before `S`, `O`, the partition
and proxies, which are universally quantified after it. `μ` is a fixed rational with
`0 < μ ≤ min{1/4, ε/12}`. The output is `Ŝ ⊆ F` with `|Ŝ| ≤ h` for every coin string, and
`cost(Ŝ) ≤ (1+2/e+ε)·P` with probability at least `1 − ζ` (the event counts coin strings with a
nonempty output of that cost). `encIn` is a parameter for the encoding of `(I, S, ζ)`. -/
theorem reading_refined_recovery (encIn : (I : RInst) → Finset (Fin I.n) → ℚ → List Bool)
    (Q : Polynomial ℕ) (ε L0 : ℝ) (μ : ℚ) (hε : 0 < ε) (hL0 : 0 < L0) (hμ0 : 0 < μ)
    (hμ : (μ : ℝ) ≤ min (1 / 4) (ε / 12)) :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
      ∀ (I : RInst), NormRec Q I → ∀ (S : Finset (Fin I.n)), S.Nonempty → S ⊆ I.F →
      ∀ (O : Finset (Fin I.n)) (asg : Fin I.n → Fin I.n) (good : Finset (Fin I.n))
        (φ : Fin I.n → Fin I.n), RecWitness I S O asg good φ (μ : ℝ) L0 →
      ∀ ζ : ℚ, 0 < ζ → ζ < 1 →
        (∀ c : Fin (coinLen q I ζ) → Bool, ∃ Ŝ : Finset (Fin I.n), Ŝ ⊆ I.F ∧ Ŝ.card ≤ S.card ∧
          RunsIn A (p.eval (RN I + Nat.size ⌈(1 / ζ : ℚ)⌉₊)) (encIn I S ζ) (List.ofFn c)
            (encS' I Ŝ)) ∧
        (1 - (ζ : ℝ) ≤
          (Set.ncard {c : Fin (coinLen q I ζ) → Bool | ∃ (Ŝ : Finset (Fin I.n)) (hŜ : Ŝ.Nonempty),
              Ŝ ⊆ I.F ∧ Ŝ.card ≤ S.card ∧
              rcost I Ŝ hŜ ≤ (1 + 2 / Real.exp 1 + ε) * Pc I asg O ∧
              RunsIn A (p.eval (RN I + Nat.size ⌈(1 / ζ : ℚ)⌉₊)) (encIn I S ζ) (List.ofFn c)
                (encS' I Ŝ)} : ℝ) / 2 ^ coinLen q I ζ) := by
  sorry

/-! ## Global application (Theorem main:theorem)

Input: a finite rational metric `k`-median instance `(D, F, d, k)` with no normalization.
`ropt I` is `opt_k`, the `sInf` of `rcost` over `S ⊆ F` with `1 ≤ |S| ≤ k` (nonempty and bounded
below by `0` when `1 ≤ k ≤ |F|`). The randomized algorithm's time is `p.eval (bit length of the
encoding)`. "Always" is for every coin string. The expectation clause is part of the same
existential, with the output chosen as a function `f` of the coin string. -/

def RMetric (I : RInst) : Prop :=
  (∀ x y, I.d x y = I.d y x) ∧ (∀ x y, I.d x y = 0 ↔ x = y) ∧ (∀ x y z, I.d x z ≤ I.d x y + I.d y z)

noncomputable def ropt (I : RInst) : ℝ :=
  sInf {q : ℝ | ∃ S : Finset (Fin I.n), S ⊆ I.F ∧ ∃ hS : S.Nonempty,
    S.card ≤ I.k ∧ q = rcost I S hS}

theorem reading_global_application (encR : RInst → List Bool) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℝ, 0 < a →
      ∃ (A : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
        ∀ I : RInst, RMetric I → 1 ≤ I.k → I.k ≤ I.F.card →
          (∀ c : Fin (q.eval (encR I).length) → Bool, ∃ Ŝ : Finset (Fin I.n),
            Ŝ ⊆ I.F ∧ Ŝ.card ≤ I.k ∧
            RunsIn A (p.eval (encR I).length) (encR I) (List.ofFn c) (encS' I Ŝ)) ∧
          (∃ f : (Fin (q.eval (encR I).length) → Bool) → Finset (Fin I.n),
            (∀ c, f c ⊆ I.F ∧ (f c).Nonempty ∧ (f c).card ≤ I.k ∧
              RunsIn A (p.eval (encR I).length) (encR I) (List.ofFn c) (encS' I (f c))) ∧
            (∑ c : Fin (q.eval (encR I).length) → Bool,
                (if h : (f c).Nonempty then rcost I (f c) h else 0)) /
              2 ^ q.eval (encR I).length ≤ (2 - σ) * ropt I) ∧
          (1 - ((RN I : ℝ) + 2) ^ (-a) ≤
            (Set.ncard {c : Fin (q.eval (encR I).length) → Bool |
                ∃ (Ŝ : Finset (Fin I.n)) (hŜ : Ŝ.Nonempty), Ŝ ⊆ I.F ∧ Ŝ.card ≤ I.k ∧
                  rcost I Ŝ hŜ ≤ (2 - σ) * ropt I ∧
                  RunsIn A (p.eval (encR I).length) (encR I) (List.ofFn c) (encS' I Ŝ)} : ℝ) /
              2 ^ q.eval (encR I).length) := by
  sorry

/-
Ambiguities and choices (kmedian, reader C).
1. Instance: points `Fin n`; `d` rational, symmetric, `d x y = 0 ↔ x = y`, triangle inequality.
   Clients J and facilities F may overlap (a point can be both). Distinct points are at positive
   distance, as a metric requires. Nonnegativity of `d` follows from the axioms.
2. Input encoding: an abstract binary encoding `encI` (parameter). Output encoding: the indicator
   vector `encS` of `S` over the points. Run time is measured in `(encI I).length`.
3. Machine model: `Turing.TM2ComputableAux Bool Bool` (Mathlib's `FinTM2`). Mathlib requires
   `Fintype` only for the input stack alphabet, the stack index type, labels and states; no extra
   finiteness is imposed on the other stacks.
4. `d(j,S)` and `cost(S)` are defined for nonempty S (`dS`, `kcost` take a proof). Feasible outputs
   are nonempty with `|S| ≤ k` and `S ⊆ F`, since the text's `d(j,S)` needs S nonempty.
5. `OPT_k` is `sInf` over the costs of nonempty `S ⊆ F` with `|S| ≤ k` (real numbers). The set is
   nonempty for `1 ≤ k ≤ |F|` and bounded below by 0, so `sInf` is the minimum.
6. Empty client set: cost is the empty sum, zero (no special case needed).
7. Threshold theorem: `KAlg encI α` quantifies the machine and the polynomial before the instance.
   For each fixed ε the machine depends on ε (the `∀ ε` is outside `KAlg`).
8. P and NP over `Bool`: a decider is a deterministic machine with a polynomial time bound on every
   input. NP: a verifier on the pair `encPair w c` (unary length prefix for w) with certificates of
   length at most a polynomial in `|w|`. `P ≠ NP` is `¬ ∀ L, InNP L → InP L`.
9. Corollary: the set of achieved factors `{α | KAlg encI α}` has lower bound `1 + 2/e` under
   P ≠ NP and every larger real lies in it. The infimum is not claimed as attained. The `sInf` form
   is not stated; the lower-and-upper form is equivalent for this set. Factors below 1 are excluded
   by the first conjunct.
10. Recovery normalized class (`NormRec Q`): `D` and `F` are disjoint index sets; distances between
    distinct indices are positive integers at most `Q(N)`; N = |D| + |F|.
11. Recovery: the algorithm is chosen (`∃ A p q`) before `S`, the comparison solution `O`, the
    assignment, the good centers, and the proxies, which are universally quantified after it.
    `μ` is a fixed rational with `0 < μ ≤ min(1/4, ε/12)`; `L₀` and `ε` are fixed reals.
12. Nearest-center assignment with fixed tie-breaking: `IsAsg` picks a nearest center in `O`, and
    among nearest centers the smallest index (Fin order). Clusters `C_i` come from that map.
    `P = Pc O` is the comparison cost; `P_g = Pc good`. `m` is `|O \ good|`, with natural log.
13. "Always |Ŝ| ≤ h" holds for every coin string; the cost event requires a nonempty Ŝ (cost is
    defined only then). Ŝ ⊆ F, cardinality at most `|S| = h`.
14. Randomized model: coins are `Fin L → Bool` with `L = q(N + bitlen⌈1/ζ⌉)`, so `L` is a fixed
    polynomial in N and log(1/ζ). Probability is `Set.ncard(event) / 2^L`. The time bound is
    `p(N + bitlen⌈1/ζ⌉)` on every run. The input encoding of (I, S, ζ) is a parameter `encIn`.
15. Global application (`main:theorem`): the sigma is quantified before a (absolute). The
    randomized algorithm is for general finite rational metrics (no normalization); time is
    `p(bit length of the encoding)`. The expectation clause is part of the same existential:
    an output selector `f` on coin strings with nonempty outputs in F, card at most k, and
    `Σ_c cost(f c) / 2^L ≤ (2 - σ) opt_k`. The defaults in the dite branch (`0`) are never used
    because nonemptiness is asserted for each c.
16. The ratio `(N+2)^(-a)` is a real power of a positive base.
-/

end ReaderC

end WrapC
