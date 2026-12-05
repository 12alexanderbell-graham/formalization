import Closure.MU2CnfC
import Closure.MUXGlueC
import Closure.MinUncutB2APop

/-!
# O155 reader C's `reading_minuncut_2cnf`: the glue, modulo one converter (run 2026-12-05T0228Z)

Reader C's cor:min-2cnf-deletion ("a polynomial-time `C`-approximation for Min-2CNF-Deletion implies P = NP"; the
release has no Lean statement of the corollary). Decider on a frozen binary-3SAT word `w` (`K = max 2 ⌈C⌉₊`,
`G = R.reduce K ψ`, `ψ` reader B's total translator's formula, `F = cnfC (toC G)`, `l = A F`):

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (dup)
  `↦ enc (ind l N) ++ [ff,ff] ++ G.bits` (keepT of: `hdr ; dup ; keepT (skip ; conv2 ; A ; convList) ; IndM.indComp`,
     `N = |G.bits|`, `hdr u = frm |u| ++ u` written by `countHeader` after a transducer)
  `↦ decide (#true ≤ K · threshold)` (reader B's `popChk K`).

`#true (ind l N) = |l.toFinset|` (every clause index is below `|F| = 2E ≤ n² ≤ N`); `OPTdel F ≤ opt` (`OPTdel_le`)
and `opt ≤ |D|` for every feasible `D` (`optUncut_le_card`) give the decision (`approx_decides`); `bridgeC_cookLevin`
gives `P = NP`. **Open link:** the converter `Conv2C` (frozen Min-UnCut output word to reader C's word of `cnfC`).
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryFormula

namespace MU2C

/-- **Converter interface** (the one open link): the frozen output word to reader C's word of its 2CNF. -/
structure Conv2C where
  comp : TM2ComputableInPolyTime Output.bits ReaderC.encTwoCNF (fun G => cnfC (MUC.toC G))
  fin : ∀ k, Finite (comp.tm.Γ k)

/-! ## Two small machines -/

/-- Every bit `b` as a tick and a payload bit. -/
def d4 : Unit → Bool → Unit × List Bool := fun _ b => ((), [true, b, false, b])

theorem runT_d4 : ∀ x : List Bool, StackMachines.runT d4 (fun _ => []) () x = x.flatMap fun b => [true, b, false, b]
  | [] => rfl
  | b :: x => by simp [StackMachines.runT, d4, runT_d4 x]

theorem ticks_d4 : ∀ x : List Bool, StackMachines.ticks (x.flatMap fun b => [true, b, false, b]) = x.length
  | [] => rfl
  | b :: x => by simp [StackMachines.ticks, ticks_d4 x]

theorem payload_d4 : ∀ x : List Bool, StackMachines.payload (x.flatMap fun b => [true, b, false, b]) = x
  | [] => rfl
  | b :: x => by simp [StackMachines.payload, payload_d4 x]

theorem frameL_eq : ∀ l : List Bool, StackMachines.frameL l = IndM.frm l
  | [] => rfl
  | b :: l => by simp [StackMachines.frameL, IndM.frm, frameL_eq l]

/-- `u ↦ frm |u| ++ u`. -/
noncomputable def hdrW : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (StackMachines.chFun ∘ StackMachines.runT d4 (fun _ => []) ()) :=
  TM2Compose.Poly'.compPoly (StackMachines.transducer d4 (fun _ => []) () 4 (by intro q b; simp [d4]) (by simp))
    StackMachines.countHeader

theorem hdr_spec (u : List Bool) :
    (StackMachines.chFun ∘ StackMachines.runT d4 (fun _ => []) ()) u = IndM.frm u.length.bits ++ u := by
  simp [StackMachines.chFun, runT_d4, ticks_d4, payload_d4, frameL_eq]

/-- Skip one frame. -/
def ds : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, _ => (0, [])
  | _, b => (2, [b])

theorem runT_ds2 : ∀ r : List Bool, StackMachines.runT ds (fun _ => []) 2 r = r
  | [] => rfl
  | b :: r => by simp [StackMachines.runT, ds, runT_ds2 r]

theorem runT_ds_frm : ∀ (l r : List Bool), StackMachines.runT ds (fun _ => []) 0 (IndM.frm l ++ r) = r
  | [], r => by simp [IndM.frm, StackMachines.runT, ds, runT_ds2]
  | b :: l, r => by simp [IndM.frm, StackMachines.runT, ds, runT_ds_frm l r]

noncomputable def skipW : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (StackMachines.runT ds (fun _ => []) 0) :=
  StackMachines.transducer ds (fun _ => []) 0 1 (by intro q b; fin_cases q <;> cases b <;> simp [ds]) (by simp)

/-! ## Sizes -/

theorem edgesOf_length_le (n : ℕ) (tbl : List Bool) : 2 * (MCB.edgesOf n tbl).length ≤ n * n := by
  classical
  set P := (MCB.edgesOf n tbl).toFinset
  have hP : P.card = (MCB.edgesOf n tbl).length := List.toFinset_card_of_nodup (MUC.edgesOf_nodup n tbl)
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
    have h1 := MUC.mem_edgesOf (List.mem_toFinset.1 he)
    have h2 := MUC.mem_edgesOf (List.mem_toFinset.1 hf)
    simp at h1; omega
  have hsub : P ∪ P.image Prod.swap ⊆ Finset.range n ×ˢ Finset.range n := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · have h1 := MUC.mem_edgesOf (List.mem_toFinset.1 he)
      simp; omega
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      have h1 := MUC.mem_edgesOf (List.mem_toFinset.1 hf)
      simp; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.card_product, Finset.card_range] at this
  omega

theorem cnf_length_le (G : Output) : (cnfC (MUC.toC G)).length ≤ G.bits.length := by
  rw [cnfC_length, MUX.bits_eq]
  have h1 := edgesOf_length_le G.vertices (MUC.tblOf G)
  have h2 : (MUC.tblOf G).length ≤ (MUX.restOf G).length := by simp [MUX.restOf]
  simp only [MUC.toC, List.length_append]
  rw [MUC.tblOf_length] at h2
  omega

/-! ## The decider -/

/-- The header word: `frm |G.bits| ++ G.bits`. -/
def ea0 (G : Output) : List Bool := IndM.frm G.bits.length.bits ++ G.bits

/-- **Binary 3SAT is in reader C's P, given reader C's `C`-approximation for Min-2CNF-Deletion and the converter.** -/
theorem inP_of_approx (R : Reduction) (cv : Conv2C) {C : ℝ} (hC : 1 < C)
    (hA : ∃ A : ReaderC.TwoCNF → List ℕ, ReaderC.PolyTimeFinite ReaderC.encTwoCNF ReaderC.encList A ∧
      ∀ F : ReaderC.TwoCNF, (∀ i ∈ A F, i < F.length) ∧ ReaderC.delFeasible F (A F).toFinset ∧
        ((A F).toFinset.card : ℝ) ≤ C * (ReaderC.OPTdel F : ℝ)) :
    ReaderC.InP {w | OptimalMaxCut.binary3SAT w} := by
  obtain ⟨A, ⟨hAc, hAfin⟩, hAq⟩ := hA
  set K := max 2 ⌈C⌉₊ with hK
  let T := MinUncutBC.inT K
  let pop := MinUncutB2A.popChk K
  -- the indicator of the algorithm's deletion set, from the frozen output word
  let Mh : TM2ComputableInPolyTime Output.bits ea0 (id : Output → Output) :=
    TM2Transducer.ofWord hdrW (fun G => hdr_spec G.bits)
  let Dt : TM2ComputableInPolyTime ea0 (TM2Keep.encK ea0) (fun G => (G, ea0 G)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let Sk : TM2ComputableInPolyTime ea0 Output.bits (id : Output → Output) :=
    TM2Transducer.ofWord skipW (fun G => runT_ds_frm _ _)
  let Y := TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly Sk cv.comp) hAc)
    VCHC.convList
  let Kp := TM2Keep.keepT Y
  let X1 := TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly Mh Dt) Kp
  let inOf : Output → IndM.In := fun G =>
    ⟨A (cnfC (MUC.toC G)), G.bits.length, G.bits,
      fun a ha => lt_of_lt_of_le ((hAq _).1 a ha) (cnf_length_le G), le_refl _⟩
  let X1r : TM2ComputableInPolyTime Output.bits IndM.In.enc inOf := VCHA.retypeOut X1 (by
    intro G
    simp [IndM.In.enc, inOf, VCHA.Lw_eq, ea0])
  let I := TM2Compose.Poly'.compPoly X1r IndM.indComp
  let KI := TM2Keep.keepT I
  let D : TM2ComputableInPolyTime Output.bits (TM2Keep.encK Output.bits) (fun G => (G, G.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let D2 := TM2Compose.Poly'.compPoly D KI
  let P := TM2Compose.Poly'.compPoly D2 pop.comp
  let g : Output → Bool := fun G =>
    pop.F (TM2Keep.enc (IndM.ind (A (cnfC (MUC.toC G))) G.bits.length) ++ [false, false] ++ G.bits)
  let P' : TM2ComputableInPolyTime Output.bits (fun b : Bool => [b]) g := VCHA.retypeOut P (fun G => rfl)
  have fMh : ∀ k, Finite (Mh.tm.Γ k) := VCHA.compPoly_finite' _ _
    (fun _ => by change Finite Bool; infer_instance) (fun _ => by change Finite Bool; infer_instance)
  have fDt : ∀ k, Finite (Dt.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fSk : ∀ k, Finite (Sk.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fY : ∀ k, Finite (Y.tm.Γ k) := VCHA.compPoly_finite' _ _
    (VCHA.compPoly_finite' _ _ (VCHA.compPoly_finite' _ _ fSk cv.fin) hAfin) VCHC.convList_fin
  have fKp : ∀ k, Finite (Kp.tm.Γ k) := TM2Keep.keepT_finite Y fY
  have fX1 : ∀ k, Finite (X1.tm.Γ k) := VCHA.compPoly_finite' _ _ (VCHA.compPoly_finite' _ _ fMh fDt) fKp
  have fI : ∀ k, Finite (I.tm.Γ k) := VCHA.compPoly_finite' _ _ fX1 IndM.indComp_fin
  have fKI : ∀ k, Finite (KI.tm.Γ k) := TM2Keep.keepT_finite I fI
  have fD : ∀ k, Finite (D.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fD2 : ∀ k, Finite (D2.tm.Γ k) := VCHA.compPoly_finite' _ _ fD fKI
  have fP : ∀ k, Finite (P.tm.Γ k) := VCHA.compPoly_finite' _ _ fD2 pop.fin
  -- the translator and the frozen machine at `K`
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun ψ : Formula => inputBits (K, ψ)) (MinUncutBC.F1 T) :=
    TM2Transducer.ofWord T.comp (MinUncutBC.F1_spec T)
  let h12 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  have f12 : ∀ k, Finite (h12.tm.Γ k) :=
    MinUncutB.compPoly_fin h1 (MinUncutB.frozenAt R K) T.fin R.finiteAlphabet
  refine ⟨g ∘ (R.reduce K ∘ MinUncutBC.F1 T), fun w => ?_,
    ⟨TM2Compose.Poly'.compPoly h12 P', VCHA.compPoly_finite' _ _ f12 fP⟩⟩
  -- correctness
  set G := R.reduce K (MinUncutBC.F1 T w) with hG
  set F := cnfC (MUC.toC G) with hF
  obtain ⟨hlt, hfeas, hCD⟩ := hAq F
  have hval : (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = decide ((A F).toFinset.card ≤ K * G.threshold) := by
    show pop.F (TM2Keep.enc (IndM.ind (A F) G.bits.length) ++ [false, false] ++ G.bits) = _
    rw [pop.spec, VCHA.count_ind _ _ (fun a ha => lt_of_lt_of_le (hlt a ha) (cnf_length_le G))]
  show (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = true ↔ OptimalMaxCut.binary3SAT w
  rw [hval, decide_eq_true_iff, ← MinUncutBC.F1_sat T w]
  have hrange : ∀ e ∈ (MUC.toC G).edges, e.1 < (MUC.toC G).n ∧ e.2 < (MUC.toC G).n :=
    fun e he => ⟨((MUC.toC_WF G).1 e he).1, ((MUC.toC_WF G).1 e he).2.1⟩
  have hlo : G.opt ≤ (A F).toFinset.card := by
    rw [← MUC.optUncut_toC]; exact optUncut_le_card _ hrange _ hfeas
  have hhi : ((A F).toFinset.card : ℝ) ≤ C * G.opt := by
    refine hCD.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [← MUC.optUncut_toC]; exact_mod_cast OPTdel_le _
  exact (ClosureMinUncut.approx_decides R hC.le (MinUncutBC.F1 T w) _ hlo hhi).symm

/-- **Reader C's `reading_minuncut_2cnf`**, from the frozen Min-UnCut reduction, the converter and Cook–Levin in
reader C's model. -/
theorem closure_C_minuncut_2cnf (hmain : Nonempty Reduction) (cv : Conv2C) :
    type_of% @ReaderC.reading_minuncut_2cnf := by
  intro C hC hA
  obtain ⟨R⟩ := hmain
  exact UGamesBridgeCLCB.bridgeC_cookLevin (inP_of_approx R cv hC hA)

end MU2C

#print axioms MU2C.inP_of_approx
#print axioms MU2C.closure_C_minuncut_2cnf
