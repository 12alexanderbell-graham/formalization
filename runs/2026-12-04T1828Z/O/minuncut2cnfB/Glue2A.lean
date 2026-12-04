import Closure.MinUncutB2AIface
import Closure.MinUncutBCGlue
import Closure.MinUncut2CNFGlue

/-!
# O155 reader B's `reading_minuncut_2cnf_approx`: the glue (run 2026-12-04T1828Z)

From `MinUncutBC.InT`, `MinUncutBC.ConvG` (built for `reading_minuncut_c_approx`), the two interfaces of
`Iface2A.lean` (`Conv2G`, `PopChk`), the frozen `MinUncut.Reduction` and reader B's `C`-approximation `f` for
Min-2CNF-Deletion, binary 3SAT is in reader B's P (`inP_of_approx`); with `BridgeB_cookLevin`, reader B's
`reading_minuncut_2cnf_approx` follows (`closure_B_minuncut_2cnf_approx`).

Decider on `w`: `G = R.reduce K ψ` (`K = max 2 ⌈C⌉₊`, `ψ` the translator's formula), then
`pop (kf (f ∘ conv2G ∘ convG) (enc G.bits ++ [false, false] ++ G.bits)) = decide (|D| ≤ K · threshold)`, `D` the
deletion set `f` returns on `cnfOf (toB G)`. Since `D` is feasible, `opt = optDel (cnfOf (toB G)) ≤ |D|`
(`optDel_cnfOf`, `optUncut_toB`), and `|D| ≤ C · opt`: satisfiable gives `|D| ≤ C · k ≤ K · k`; unsatisfiable gives
`K · k < opt ≤ |D|`.
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryFormula

namespace MinUncutB2A

theorem count_ofFn_mem {m : ℕ} (D : Finset (Fin m)) :
    (List.ofFn (fun i => decide (i ∈ D))).count true = D.card := by
  classical
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_eq_length_filter, List.filter_map]
  simp only [List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext i; simp

theorem optDel_le_card (F : List ReaderB.Clause2) (D : Finset (Fin F.length)) (h : ReaderB.IsDeletion F D) :
    ReaderB.optDel F ≤ D.card :=
  Nat.sInf_le ⟨D, h, rfl⟩

/-- **Binary 3SAT is in reader B's P, given reader B's `C`-approximation algorithm for Min-2CNF-Deletion, the
frozen Min-UnCut reduction and the four machines.** -/
theorem inP_of_approx (R : Reduction) {C : ℝ} (hC : 1 < C) (T : MinUncutBC.InT (max 2 ⌈C⌉₊))
    (cg : MinUncutBC.ConvG) (c2 : Conv2G) (pop : PopChk (max 2 ⌈C⌉₊)) (f : List Bool → List Bool)
    (hf : ReaderB.PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hA : ∀ F : List ReaderB.Clause2, ∃ D : Finset (Fin F.length),
      f (ReaderB.encCNF2 F) = List.ofFn (fun i => decide (i ∈ D)) ∧ ReaderB.IsDeletion F D ∧
      (D.card : ℝ) ≤ C * (ReaderB.optDel F : ℝ)) :
    ReaderB.InP OptimalMaxCut.binary3SAT := by
  obtain ⟨hfc, hffin⟩ := hf
  set K := max 2 ⌈C⌉₊ with hK
  have hK2 : 2 ≤ K := le_max_left _ _
  have hCK : C ≤ (K : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 2 ⌈C⌉₊)
  -- the word machine after the frozen reduction
  let Mc := TM2Compose.Poly'.compPoly cg.comp c2.comp
  let M1 := TM2Compose.Poly'.compPoly TM2Dup.dup (TM2Keep.keep (TM2Compose.Poly'.compPoly Mc hfc))
  let M2 := TM2Compose.Poly'.compPoly M1 pop.comp
  have hM2fin : ∀ k, Finite (M2.tm.Γ k) := by
    refine UGamesBridgeCL.compPoly_finite M1 pop.comp ?_ pop.fin
    refine UGamesBridgeCL.compPoly_finite TM2Dup.dup _ (fun _ => by change Finite Bool; infer_instance) ?_
    exact TM2Keep.keep_finite _ (UGamesBridgeCL.compPoly_finite Mc hfc
      (UGamesBridgeCL.compPoly_finite cg.comp c2.comp cg.fin c2.fin) hffin)
  let g : Output → Bool := fun G =>
    pop.F (TM2Keep.kf (f ∘ (c2.F ∘ cg.F)) (TM2Keep.enc G.bits ++ [false, false] ++ G.bits))
  let M3 : TM2ComputableInPolyTime Output.bits (fun b : Bool => [b]) g :=
    TM2Transducer.ofWord M2 (fun G => rfl)
  -- the translator and the frozen machine at `K`
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun ψ : Formula => inputBits (K, ψ)) (MinUncutBC.F1 T) :=
    TM2Transducer.ofWord T.comp (MinUncutBC.F1_spec T)
  let h12 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  refine ⟨g ∘ (R.reduce K ∘ MinUncutBC.F1 T), ⟨TM2Compose.Poly'.compPoly h12 M3,
    MinUncutB.compPoly_fin h12 M3
      (MinUncutB.compPoly_fin h1 (MinUncutB.frozenAt R K) T.fin R.finiteAlphabet) hM2fin⟩, fun w => ?_⟩
  -- correctness
  set G := R.reduce K (MinUncutBC.F1 T w) with hG
  set F := MinUncut2CNF.cnfOf (MinUncutB.toB G) with hF
  obtain ⟨D, hD, hDel, hCD⟩ := hA F
  have hval : (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = decide (D.card ≤ K * G.threshold) := by
    show pop.F (TM2Keep.kf (f ∘ (c2.F ∘ cg.F)) (TM2Keep.enc G.bits ++ [false, false] ++ G.bits)) = _
    rw [TM2Keep.kf_enc, Function.comp_apply, Function.comp_apply, cg.spec, c2.spec, hD, pop.spec,
      count_ofFn_mem]
  rw [hval, decide_eq_true_iff, ← MinUncutBC.F1_sat T w]
  have hopt : ReaderB.optDel F = G.opt := by
    rw [hF, MinUncut2CNF.optDel_cnfOf, MinUncutB.optUncut_toB]
  have hlo : G.opt ≤ D.card := hopt ▸ optDel_le_card F D hDel
  rw [hopt] at hCD
  constructor
  · intro hs
    have hy : G.opt ≤ G.threshold := R.yes K hK2 _ hs
    have h1' : (D.card : ℝ) ≤ C * (G.threshold : ℝ) :=
      hCD.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by linarith))
    have h2' : C * (G.threshold : ℝ) ≤ (K : ℝ) * (G.threshold : ℝ) :=
      mul_le_mul_of_nonneg_right hCK (by positivity)
    have : (D.card : ℝ) ≤ ((K * G.threshold : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro hle
    by_contra hs
    have hn := R.no K hK2 _ hs
    exact absurd (hn.trans_le hlo) (not_lt.mpr hle)

/-- **Reader B's `reading_minuncut_2cnf_approx`**, from the frozen reduction, `BridgeB_cookLevin` and the four
machines. -/
theorem closure_B_minuncut_2cnf_approx (R : Reduction) (hCL : ClosureMaxCut.BridgeB_cookLevin)
    (T : ∀ K, MinUncutBC.InT K) (cg : MinUncutBC.ConvG) (c2 : Conv2G) (pop : ∀ K, PopChk K) :
    type_of% @ReaderB.reading_minuncut_2cnf_approx := by
  intro C hC f hf hA
  exact hCL (inP_of_approx R hC (T _) cg c2 (pop _) f hf hA)

end MinUncutB2A

#print axioms MinUncutB2A.inP_of_approx
#print axioms MinUncutB2A.closure_B_minuncut_2cnf_approx
