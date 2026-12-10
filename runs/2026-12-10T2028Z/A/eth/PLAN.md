# A3 readers A and B: front ends composed with reader C's closures (run 2026-12-10T2028Z)

Reader C's three readings are closed (runs 1628Z, 1828Z): for each, a machine on C's Bool word
`ReaderETHC.encInst I` exists, derived from Anthropic's frozen statements. Readers A and B chose other
encodings: a 6-symbol (A) or 4-symbol (B) alphabet, `n` in binary, variable indices in binary of variable
length (`Nat.bits`), clauses as `Finset`s given by any listing, and outputs as `Nat.bits` (no fixed width).

Plan: each A/B reading's machine is `idTM Sym ; front ; (C's machine) [; strip]`:

1. `StackMachineG` (this run, done): stack machines over any finite alphabet, compiled to `FinTM2`
   (the old `StackMachine` is Bool-only); `idTM α` gives a composite whose input stack alphabet is exactly
   the reader's `Sym`.
2. `ETHAFront.tmA`: `(encode n L).map Sum.inl` ↦ `(encInst (toC n L)).map Sum.inr` over `Sym_A ⊕ Bool`.
3. `ETHBFront.tmB`: the same for reader B's word `wB n cs`.
4. `ETHStrip.stripTM` (Bool): `bitsFixed w c` ↦ `Nat.bits c` for `c < 2^w` (C's counts are `bitsFixed (n+1)`;
   C's decision bit `[decide p]` is `bitsFixed 1 (if p then 1 else 0)`, so B's `Nat.bits (satBit F)` too).
5. Assemblies (six readings): the reader's `Finset` formula and listing ↦ C's `Inst` (IsKCNF, AllOccur,
   count), the three compositions (`TM2Compose.comp`), the time bounds (front and strip are polynomial in
   `n` and the input length; for 3-CNFs the input length is polynomial in `n`; for Theorem 1 polynomial in
   `n, m, k` and absorbed by `2^{C (E+1)}` where `E ≥ Eref`).

Interfaces (writers copy them character for character; checked to elaborate at 4.35.0):

```lean
-- Closure.ETHAFront  (imports Closure.StackMachineG Closure.ETHABBits Readings.ETHA Readings.ETHC)
namespace ETHAFront
instance : Fintype ReaderETHA.Sym :=
  ⟨{.b0, .b1, .posLit, .negLit, .endLit, .endClause}, by intro x; cases x <;> simp⟩
abbrev G := ReaderETHA.Sym ⊕ Bool
def toLit {n : ℕ} (l : ReaderETHA.Literal n) : ReaderETHC.Lit n := ⟨l.1, l.2⟩
def toC (n : ℕ) (L : List (List (ReaderETHA.Literal n))) : ReaderETHC.Inst :=
  ⟨n, L.map (List.map toLit)⟩
noncomputable abbrev tmA : FinTM2 := StackMachineG.tm spec <q₀> <k₀> <k₁>
theorem tmA_outputs (n : ℕ) (L : List (List (ReaderETHA.Literal n))) :
    ∃ t ≤ 100 * (n + (ReaderETHA.encode n L).length + 1) ^ 2,
      Nonempty (TM2OutputsInTime tmA ((ReaderETHA.encode n L).map Sum.inl)
        (some ((ReaderETHC.encInst (toC n L)).map Sum.inr)) t)

-- Closure.ETHBFront  (imports Closure.StackMachineG Closure.ETHABBits Readings.ETHB Readings.ETHC)
namespace ETHBFront
abbrev G := ReaderETHB.Sym ⊕ Bool
def toLit {n : ℕ} (l : ReaderETHB.Lit n) : ReaderETHC.Lit n := ⟨l.1, l.2⟩
def toC (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) : ReaderETHC.Inst :=
  ⟨n, cs.map (List.map toLit)⟩
def wB (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) : List ReaderETHB.Sym :=
  ReaderETHB.encNat n ++ [ReaderETHB.Sym.stop] ++
    (cs.map (fun c => c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop])).flatten
noncomputable abbrev tmB : FinTM2 := StackMachineG.tm spec <q₀> <k₀> <k₁>
theorem tmB_outputs (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) :
    ∃ t ≤ 100 * (n + (wB n cs).length + 1) ^ 2,
      Nonempty (TM2OutputsInTime tmB ((wB n cs).map Sum.inl)
        (some ((ReaderETHC.encInst (toC n cs)).map Sum.inr)) t)

-- Closure.ETHStrip  (imports Closure.StackMachine Closure.StackMachines Closure.ETHABBits)
namespace ETHStrip
noncomputable abbrev stripTM : FinTM2 := StackMachine.tm spec <q₀> <k₀> <k₁>
theorem stripTM_outputs (w c : ℕ) (hc : c < 2 ^ w) :
    ∃ t ≤ 3 * w + 5,
      Nonempty (TM2OutputsInTime stripTM (ReaderETHC.bitsFixed w c) (some (Nat.bits c)) t)
```
