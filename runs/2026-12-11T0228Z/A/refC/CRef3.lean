import Readings.Lat3C

/-! Referee check (run 2026-12-11T0228Z, paper 3, reader C).

The target was to prove a headline reading of reader C outright by a zero-work witness (a machine that does
nothing and a decoder chosen by classical choice). That cannot be done: reader C's readings are not vacuous. They
are FALSE, and for a reason that has nothing to do with the paper.

Reader C's algorithm type is
`structure QAlg where step : List Bool → Action; eb : Action → List Bool; eb_inj : Injective eb; tm : ...`.
The type `Action` has a `circ` constructor whose items carry gates `GateK = Σ k, Matrix (Fin (2^k)) (Fin (2^k)) ℂ`,
so `Action` holds a copy of `ℂ` and is uncountable. `eb_inj` asks for an injection of `Action` into the countable
type `List Bool`. No such injection exists, so `QAlg` is empty (`isEmpty_QAlg` below). The "decoder" freedom the
reader worried about (its declared gap) never comes into play: there is no `QAlg` at all, cheating or not.

So every claim of the form `... ∃ A : QAlg, ...` is false as soon as its hypotheses before `∃ A` can be met.
For Theorem C these are `C > 0` and a standard encoding `encC` of `InstC`; we build one (`encC`, a self-delimiting
binary code with length cubic in `InstC.size`) and refute `reading_thm_C` outright. Theorems A and B also need an
`AdmissibleGates` (a finite universal gate set, with universality as a Lean statement); such a set exists
mathematically (Solovay-Kitaev / standard universality of {H, T, T†, CNOT, ...}), but formalizing universality is out
of scope, so for A and B we only prove that they imply `IsEmpty AdmissibleGates` (given a standard encoding), i.e.
they say nothing about algorithms either way.
-/

namespace CRef3
open ReaderLat3C

/-! ## 1. `QAlg` is empty -/

/-- `ℂ` inside `Action`: a one-qubit circuit with a single 0-ary gate whose 1×1 matrix is `c`. -/
noncomputable def embC (c : ℂ) : Action :=
  .circ 1 0 Fin.elim0 [Item.ins (Instr.gate ⟨0, fun _ _ => c⟩ Fin.elim0)]

/-- A left inverse of `embC`. -/
noncomputable def getC : Action → ℂ
  | .circ _ _ _ (Item.ins (Instr.gate g _) :: _) =>
      if h : 0 < 2 ^ g.1 then g.2 ⟨0, h⟩ ⟨0, h⟩ else 0
  | _ => 0

lemma getC_embC (c : ℂ) : getC (embC c) = c := by
  simp [getC, embC]

lemma embC_injective : Function.Injective embC :=
  Function.LeftInverse.injective getC_embC

/-- Reader C's algorithm type is empty: `Action` is uncountable, so it has no injective encoding `eb` into
`List Bool`. -/
theorem isEmpty_QAlg : IsEmpty QAlg := by
  refine ⟨fun A => ?_⟩
  have hinj : Function.Injective (A.eb ∘ embC) := A.eb_inj.comp embC_injective
  have : Countable ℂ := hinj.countable
  exact not_countable_complex Set.countable_univ

/-! ## 2. A standard encoding of `InstC` -/

/-- Self-delimiting code of a bit string: each bit `b` becomes `true, b`; the end is marked by `false`. -/
def pairUp : List Bool → List Bool
  | [] => [false]
  | b :: w => true :: b :: pairUp w

lemma length_pairUp (w : List Bool) : (pairUp w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairUp, ih]; ring

/-- Decoder of a concatenation of `pairUp` codes. -/
def dec (acc : List Bool) : List Bool → List (List Bool)
  | [] => []
  | false :: r => acc.reverse :: dec [] r
  | [true] => []
  | true :: b :: r => dec (b :: acc) r

lemma dec_pairUp (w : List Bool) : ∀ (acc rest : List Bool),
    dec acc (pairUp w ++ rest) = (acc.reverse ++ w) :: dec [] rest := by
  induction w with
  | nil => intro acc rest; simp [pairUp, dec]
  | cons b w ih => intro acc rest; simp [pairUp, dec, ih]

lemma dec_flatMap (l : List (List Bool)) : dec [] (l.flatMap pairUp) = l := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [List.flatMap_cons, dec_pairUp, ih]

lemma bits_injective : Function.Injective Nat.bits := by
  intro m n h
  have : Nat.digits 2 m = Nat.digits 2 n := by
    rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h]
  rw [← Nat.ofDigits_digits 2 m, ← Nat.ofDigits_digits 2 n, this]

/-- Code of a list of naturals. -/
def codeNats (l : List ℕ) : List Bool := (l.map Nat.bits).flatMap pairUp

lemma codeNats_injective : Function.Injective codeNats := by
  intro l l' h
  have h2 := congrArg (dec []) h
  simp only [codeNats, dec_flatMap] at h2
  exact List.map_injective_iff.mpr bits_injective h2

/-- Zigzag code of an integer. -/
def zig : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

lemma zig_injective : Function.Injective zig := by
  intro a b h
  cases a <;> cases b <;> simp [zig] at h <;> first | (subst h; rfl) | omega

lemma zig_le (z : ℤ) : zig z ≤ 2 * z.natAbs + 1 := by
  cases z <;> simp [zig]

lemma size_two_mul_add_one (a : ℕ) : Nat.size (2 * a + 1) ≤ Nat.size a + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self a
  omega

lemma size_zig (z : ℤ) : Nat.size (zig z) ≤ Nat.size z.natAbs + 1 :=
  (Nat.size_le_size (zig_le z)).trans (size_two_mul_add_one _)

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr n.lt_two_pow_self

/-- The token list of an instance: `N, k, q, r`, then the entries of `A`, `b`, `z`. -/
def tokens (x : InstC) : List ℕ :=
  [x.N, x.k, x.q, x.r] ++
    List.ofFn (fun t : Fin (x.k * x.N) =>
      x.A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++
    List.ofFn x.b ++
    List.ofFn (fun t : Fin (x.N * x.N) =>
      zig (x.z (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2))

lemma tokens_injective : Function.Injective tokens := by
  rintro ⟨N, k, q, r, A, b, z⟩ ⟨N', k', q', r', A', b', z'⟩ h
  simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
  obtain ⟨h, hz⟩ := List.append_inj h (by simp)
  obtain ⟨hA, hb⟩ := List.append_inj h (by simp)
  rw [List.ofFn_inj] at hA hb hz
  subst hb
  have eA : A = A' := by
    funext j i
    simpa using congrFun hA (finProdFinEquiv (j, i))
  have ez : z = z' := by
    funext j i
    exact zig_injective (by simpa using congrFun hz (finProdFinEquiv (j, i)))
  subst eA ez
  rfl

/-- The encoding. -/
def encC (x : InstC) : List Bool := codeNats (tokens x)

lemma size_parts (x : InstC) :
    x.N + x.k + x.q + x.r + (∑ j, ∑ i, Nat.size (x.A j i)) + (∑ i, Nat.size (x.b i)) +
      (∑ j, ∑ i, Nat.size (x.z j i).natAbs) < x.size + 1 := by
  unfold InstC.size; omega

lemma tokens_size_le (x : InstC) : ∀ t ∈ tokens x, Nat.size t ≤ x.size + 1 := by
  have hs := size_parts x
  intro t ht
  simp only [tokens, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false]
    at ht
  rcases ht with ((((h | h | h | h) | ⟨u, h⟩) | ⟨u, h⟩) | ⟨u, h⟩) <;> subst h
  · have := size_le_self x.N; omega
  · have := size_le_self x.k; omega
  · have := size_le_self x.q; omega
  · have := size_le_self x.r; omega
  · set j := (finProdFinEquiv.symm u).1
    set i := (finProdFinEquiv.symm u).2
    have h1 : Nat.size (x.A j i) ≤ ∑ i, Nat.size (x.A j i) :=
      Finset.single_le_sum (f := fun i => Nat.size (x.A j i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, Nat.size (x.A j i) ≤ ∑ j, ∑ i, Nat.size (x.A j i) :=
      Finset.single_le_sum (f := fun j => ∑ i, Nat.size (x.A j i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  · have h1 : Nat.size (x.b u) ≤ ∑ i, Nat.size (x.b i) :=
      Finset.single_le_sum (f := fun i => Nat.size (x.b i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u)
    omega
  · set j := (finProdFinEquiv.symm u).1
    set i := (finProdFinEquiv.symm u).2
    have h0 := size_zig (x.z j i)
    have h1 : Nat.size (x.z j i).natAbs ≤ ∑ i, Nat.size (x.z j i).natAbs :=
      Finset.single_le_sum (f := fun i => Nat.size (x.z j i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ i, Nat.size (x.z j i).natAbs ≤ ∑ j, ∑ i, Nat.size (x.z j i).natAbs :=
      Finset.single_le_sum (f := fun j => ∑ i, Nat.size (x.z j i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma tokens_length_le (x : InstC) : (tokens x).length ≤ 4 + x.size * x.size + x.size + x.size * x.size := by
  have hN : x.N ≤ x.size := by have := size_parts x; omega
  have hk : x.k ≤ x.size := by have := size_parts x; omega
  simp only [tokens, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  have := Nat.mul_le_mul hk hN
  have := Nat.mul_le_mul hN hN
  omega

lemma encC_length_le (x : InstC) :
    (encC x).length ≤ (4 + x.size * x.size + x.size + x.size * x.size) * (2 * x.size + 3) := by
  simp only [encC, codeNats, List.flatMap_map, List.length_flatMap]
  have hle : ∀ t ∈ (tokens x).map (fun a => (pairUp a.bits).length), t ≤ 2 * x.size + 3 := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    rw [length_pairUp, Nat.size_eq_bits_len]
    have := tokens_size_le x a ha
    omega
  calc ((tokens x).map (fun a => (pairUp a.bits).length)).sum
      ≤ ((tokens x).map (fun a => (pairUp a.bits).length)).length • (2 * x.size + 3) :=
        List.sum_le_card_nsmul _ _ hle
    _ ≤ (4 + x.size * x.size + x.size + x.size * x.size) * (2 * x.size + 3) := by
        rw [List.length_map, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (tokens_length_le x)

theorem stdEnc_encC : StdEnc InstC.size encC := by
  refine ⟨codeNats_injective.comp tokens_injective, ?_⟩
  refine ⟨(4 + Polynomial.X * Polynomial.X + Polynomial.X + Polynomial.X * Polynomial.X) *
    (2 * Polynomial.X + 3), fun x => ?_⟩
  simpa using encC_length_le x

/-! ## 3. The readings -/

/-- Reader C's Theorem C is false: it asks for a `QAlg`, and there is none. -/
theorem readerC3_refuted : ¬ type_of% @ReaderLat3C.reading_thm_C := by
  rintro ⟨C, _, h⟩
  obtain ⟨A, _⟩ := h encC stdEnc_encC
  exact isEmpty_QAlg.false A

/-- Reader C's Theorem A holds only if there is no admissible gate set (for any standard encoding). -/
theorem readerC3_A_forces_no_gates (hA : type_of% @ReaderLat3C.reading_thm_A)
    (encA : InstA → List Bool) (he : StdEnc InstA.size encA) : IsEmpty AdmissibleGates := by
  obtain ⟨C, _, h⟩ := hA
  refine ⟨fun G => ?_⟩
  obtain ⟨A, _⟩ := h encA he G
  exact isEmpty_QAlg.false A

/-- Reader C's Theorem B holds only if there is no admissible gate set (for any standard encoding). -/
theorem readerC3_B_forces_no_gates (hB : type_of% @ReaderLat3C.reading_thm_B)
    (encB : InstB → List Bool) (he : StdEnc InstB.size encB) : IsEmpty AdmissibleGates := by
  refine ⟨fun G => ?_⟩
  obtain ⟨C, _, h⟩ := hB 1 le_rfl (by norm_num)
  obtain ⟨A, _⟩ := h encB he G
  exact isEmpty_QAlg.false A

end CRef3

#print axioms CRef3.isEmpty_QAlg
#print axioms CRef3.readerC3_refuted
#print axioms CRef3.readerC3_A_forces_no_gates
#print axioms CRef3.readerC3_B_forces_no_gates
