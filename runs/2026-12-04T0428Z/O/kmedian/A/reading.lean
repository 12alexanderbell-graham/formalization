import Mathlib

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
