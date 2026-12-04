import Closure.CookLevinFrozen
import Closure.PairCodeBin
import Closure.TM2Transducer
import Readings.ugames

/-!
# O155: Cook–Levin in reader C's model, to the frozen Unique Games 3SAT

Reader C writes NP with verifiers on `encPair (x, w) = encNum |x| ++ x ++ w`, where `encNum n` is the length of
`binDigits n` in unary, a separator, then the big-endian binary digits of `n` (an Elias-gamma-like header). Run
2026-12-04T0828Z left this reader open ("needs a binary-header pair code"). `PairCodeBin.msbF` (this run) turns
OpenAI's verifier pair code `1^|x| 0 x w` into reader C's in polynomial time (`binDigits_eq`:
`binDigits n = (Nat.bits n).reverse`), so reader C's NP lies inside OpenAI's `CookLevin.InNP` (`inNP_C`) and
`CookLevinFrozen.cookLevin_ugt` gives the reduction to the frozen 3SAT (`cookLevin_C`). With `UGamesNP.cookLevin_A`,
`cookLevin_B`, all three readers of O155 now have Cook–Levin in their own models.
-/

open OAI OAI.BinPackingGames.Foundations Turing TM2Compose

namespace UGamesNPC

theorem bits_ne (n : ℕ) (h : n ≠ 0) : Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  have e : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
  have := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun h0 => by
    have : n = 1 := by omega
    subst this; rfl)
  rw [e] at this; exact this

/-- Reader C's big-endian digits are `Nat.bits` reversed. -/
theorem binDigits_eq : ∀ n : ℕ, ReaderC.binDigits n = (Nat.bits n).reverse
  | n => by
    rw [ReaderC.binDigits]
    split_ifs with h
    · subst h; simp
    · rw [bits_ne n h, List.reverse_cons, binDigits_eq (n / 2)]
termination_by n => n
decreasing_by omega

theorem pairBits_eq (x w : List Bool) :
    Complexity.CookLevin.pairBits (x, w) = List.replicate x.length true ++ false :: (x ++ w) := by
  simp [Complexity.CookLevin.pairBits, Complexity.encodeWord]

theorem msb_pair (p : List Bool × List Bool) :
    PairCodeBin.msbF (Complexity.CookLevin.pairBits p) = ReaderC.encPair p := by
  obtain ⟨x, w⟩ := p
  rw [pairBits_eq, PairCodeBin.msb_code]
  simp [ReaderC.encPair, ReaderC.encNum, binDigits_eq]

/-- OpenAI's verifier pair code to reader C's `encPair`, in polynomial time. -/
noncomputable def pairC : TM2ComputableInPolyTime Complexity.CookLevin.pairBits ReaderC.encPair
    (id : List Bool × List Bool → List Bool × List Bool) :=
  TM2Transducer.ofWord PairCodeBin.msb_computable fun p => by simpa using msb_pair p

theorem pairC_finite : ∀ k, Finite (pairC.tm.Γ k) := fun k => PairCodeBin.msb_finite k

/-- **Reader C's NP is contained in OpenAI's NP.** -/
theorem inNP_C (L : Set (List Bool)) (h : ReaderC.InNP L) : Complexity.CookLevin.InNP (fun x => x ∈ L) := by
  obtain ⟨V, q, hq, M, hM⟩ := h
  have hC := CookLevinFrozen.compPoly_finite pairC M pairC_finite hM
  refine ⟨{ witnessBound := q
            verify := V
            computation := Poly'.compPoly pairC M
            finiteAlphabet := fun k => @Fintype.ofFinite _ (hC k) }, fun x => ?_⟩
  exact hq x

/-- **Cook–Levin in reader C's model, to the frozen Unique Games 3SAT.** -/
theorem cookLevin_C (L : Set (List Bool)) (h : ReaderC.InNP L) :
    ∃ (r : List Bool → List Bool)
      (c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
      (∀ k, Finite (c.tm.Γ k)) ∧ ∀ x, x ∈ L ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x) :=
  CookLevinFrozen.cookLevin_ugt _ (inNP_C L h)

end UGamesNPC

#print axioms UGamesNPC.binDigits_eq
#print axioms UGamesNPC.inNP_C
#print axioms UGamesNPC.cookLevin_C
