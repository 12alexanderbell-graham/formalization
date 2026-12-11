import Cor83.SimOutPhases

/-! # Writer S: `Cor83.sim_out` (run 2026-12-11T1628Z)

The stack machine `SimW.spec M` (files `SimOutMachine.lean`, `SimOutStep.lean`, `SimOutPhases.lean`) computes
`runOut M P`: on input `w` it counts the `true`s of `w` (`n`) on a binary counter, lays out `encNat n` as reader A's
input tape, simulates `M` along the path `detCfg` follows (flips read `false`, queries are answered `false`) for at most
`P(n)` steps (the run halts within `P(n)` steps on every path, by `hP`), and writes `true :: code (tapeContent work)`.
Time: `O(|w|²)` for the counter, `7` machine steps per simulated step, and a back end linear in the stack sizes, which
grow by at most `4` per machine step: at most `300 (|w|+1)(|w|+2) + 500 P(|w|) + 1000` steps (`P(n) ≤ P(|w|)` as
`n ≤ |w|` and `P` has natural coefficients). `StackMachine.computable` turns this into a `TM2` machine. -/

namespace Cor83

open ReaderLat4A StackMachine

namespace SimW

theorem eval_mono_nat (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

theorem selfDelim_len : ∀ l : List Bool, (selfDelim l).length = 2 * l.length + 2
  | [] => rfl
  | b :: l => by
    have := selfDelim_len l
    simp only [selfDelim, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

theorem main_runs (M : POTM) (P : Polynomial ℕ)
    (hP : ∀ n : ℕ, haltsWithin M (encNat n) (P.eval n) (initCfg M)) (w : List Bool) :
    ∃ t ≤ 300 * ((w.length + 1) * (w.length + 2)) + 500 * P.eval w.length + 1000,
      Runs (spec M) (.run .cnt (Function.update (fun _ => []) .inp w))
        (.done (Function.update (fun _ => []) .out (runOut M P w))) t := by
  rw [stk5_init]
  obtain ⟨t1, ht1, h1⟩ := cnt_runs M w []
  rw [bits_iter] at h1
  have h2 := lay_runs M (Nat.bits (w.count true)) []
  rw [List.append_nil] at h2
  have h3 := tr_runs M (((selfDelim (Nat.bits (w.count true))).map some).reverse) []
  rw [List.reverse_reverse, List.append_nil] at h3
  obtain ⟨t4, ht4, h4⟩ := ld_runs M (encNat (w.count true))
  obtain ⟨t5, ht5, S', s', h5, hR', hh⟩ := sim_loop M (encNat (w.count true)) (P.eval (w.count true))
    (initCfg M) _ _ (hP _) (rep_init M _)
  obtain ⟨t6, ht6, S'', h6, hout⟩ := back_runs M (encNat (w.count true)) _ S' s' hR' hh
  have hpre := (((h1.trans h2).trans h3).trans h4).trans h5
  have hsz1 := spec_size M _ _ _ hpre
  rw [csize_init] at hsz1
  have h12 := len2_le_csize (SQ.run (detCfg M (encNat (w.count true)) (P.eval (w.count true)) (initCfg M)).q s')
    S' (.L 1) (.R 1) (by decide)
  have hall := hpre.trans h6
  have hsz2 := spec_size M _ _ _ hall
  rw [csize_init] at hsz2
  obtain ⟨t7, ht7, h7⟩ := cleanup M S''
  have hres : runOut M P w = S'' .out := by rw [hout]; rfl
  rw [hres]
  refine ⟨_, ?_, hall.trans h7⟩
  -- the time bound
  have hk : w.count true ≤ w.length := List.count_le_length
  have hb : (Nat.bits (w.count true)).length ≤ w.length := by
    have := iter_len (w.count true); rw [bits_iter] at this; omega
  have hPk := eval_mono_nat P hk
  have hl3 : (((selfDelim (Nat.bits (w.count true))).map some).reverse).length =
      2 * (Nat.bits (w.count true)).length + 2 := by simp [selfDelim_len]
  rw [hl3] at hsz1 hsz2 ⊢
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at ht1
  generalize csize (StackMachine.Cfg.run (SQ.run (detCfg M (encNat (w.count true)) (P.eval (w.count true))
    (initCfg M)).q s') S') = C1 at hsz1 h12
  generalize csize (StackMachine.Cfg.run (SQ.cl (Q := M.Q) Stk.inp) S'') = C2 at hsz2 ht7
  generalize (Nat.bits (w.count true)).length = B at hb hsz1 hsz2 ⊢
  generalize P.eval (w.count true) = Pk at hPk ht5
  generalize P.eval w.length = PW at hPk ⊢
  generalize w.length = W at ht1 hk hb hPk hsz1 hsz2 ⊢
  nlinarith

end SimW

/-- Writer S. -/
theorem sim_out (M : POTM) (P : Polynomial ℕ) (hP : ∀ n : ℕ, haltsWithin M (encNat n) (P.eval n) (initCfg M)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (runOut M P)) := by
  have := M.fintypeQ
  refine ⟨StackMachine.computable (SimW.spec M) .cnt .inp .out (runOut M P)
    (Polynomial.C 300 * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2)) +
      Polynomial.C 500 * P + Polynomial.C 1000) fun w => ?_⟩
  obtain ⟨t, ht, h⟩ := SimW.main_runs M P hP w
  refine ⟨t, ?_, h⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact ht

end Cor83

#print axioms Cor83.sim_out
