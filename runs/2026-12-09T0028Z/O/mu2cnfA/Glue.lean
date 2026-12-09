import Closure.MU2AConv
import Closure.MinUncutBCGlue
import Closure.MinUncutBCInT
import Closure.MinUncutB2APop
import Closure.VCHAInd
import Closure.VCHAKeep

/-!
# O155 reader A's `reading_minuncut_2cnf`: the decider (run 2026-12-09T0028Z)

Reader A's cor:min-2cnf-deletion. As reader C's glue (`runs/2026-12-05T0228Z/O/mu2cnf/GlueC2.lean`), with reader A's
algorithm (output `encList encNat`, which is the indicator machine's list code `IndM.Lw` already) and reader A's
converter `MU2AC.convA`. Decider on a frozen binary-3SAT word `w` (`K = max 2 ⌈C⌉₊`, `ψ` the formula of reader B's
total translator `inT K`, `G = R.reduce K ψ`, `F = cnfA (toSAU G)`, `l = A F`):

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (`TM2Dup.dup`)
  `↦ enc (ind l N) ++ [ff,ff] ++ G.bits` (`keepT` of: `hdr ; dup ; keepT (skip ; convA ; A) ; IndM.indComp`,
     `N = |G.bits|`, `hdr u = frm |u| ++ u`)
  `↦ decide (#true ≤ K · threshold)` (reader B's `popChk K`).

`#true (ind l N) = |l.toFinset|` (every index is below `|F| = 2E ≤ n² ≤ N`); `optDel F ≤ opt` (`optDel_le`) and
`opt ≤ |D|` for every feasible `D` (`optUncut_le_card`) give the decision (`ClosureMinUncut.approx_decides`).
Nothing here imports OpenAI's library: Cook–Levin enters in `Close.lean`.
-/

open Turing OAI OAI.MinUncut OAI.MinUncutGames.BinaryFormula

set_option linter.unusedSimpArgs false

namespace MU2A

/-! ## Generic helpers (as `VCHA`'s, which live in a module importing OpenAI's library) -/

/-- Change the output encoding of a machine when the words agree. -/
noncomputable def retypeOut {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {g : α → List Bool}
    {h : α → β} (c : TM2ComputableInPolyTime ea (id : List Bool → List Bool) g) (e : ∀ a, g a = eb (h a)) :
    TM2ComputableInPolyTime ea eb h where
  toTM2ComputableAux := c.toTM2ComputableAux
  time := c.time
  outputsFun a := by
    have := c.outputsFun a
    simp only [id] at this
    rw [e] at this
    exact this

theorem frm_eq_encNat (n : ℕ) : IndM.frm n.bits = ReaderA.encNat n := by
  unfold ReaderA.encNat
  generalize n.bits = l
  induction l with
  | nil => rfl
  | cons b l ih => simp [IndM.frm, ih]

theorem Lw_eq (l : List ℕ) : IndM.Lw l = ReaderA.encList ReaderA.encNat l := by
  simp [IndM.Lw, ReaderA.encList, frm_eq_encNat]

theorem count_ind (l : List ℕ) (n : ℕ) (h : ∀ a ∈ l, a < n) :
    (IndM.ind l n).count true = l.toFinset.card := by
  unfold IndM.ind
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.range n).filter ((fun x => x == true) ∘ fun i => decide (i ∈ l))).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp, beq_iff_eq,
    decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hi => ⟨h i hi, hi⟩⟩

/-! ## Two small machines (as reader C's) -/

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
  have hP : P.card = (MCB.edgesOf n tbl).length := List.toFinset_card_of_nodup (MUA.edgesOf_nodup n tbl)
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
    have h1 := MUA.mem_edgesOf (List.mem_toFinset.1 he)
    have h2 := MUA.mem_edgesOf (List.mem_toFinset.1 hf)
    simp at h1; omega
  have hsub : P ∪ P.image Prod.swap ⊆ Finset.range n ×ˢ Finset.range n := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · have h1 := MUA.mem_edgesOf (List.mem_toFinset.1 he)
      simp; omega
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      have h1 := MUA.mem_edgesOf (List.mem_toFinset.1 hf)
      simp; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.card_product, Finset.card_range] at this
  omega

theorem cnf_length_le (G : Output) : (cnfA (MUA.toSAU G)).length ≤ G.bits.length := by
  have h0 : (MUA.toSAU G).edges = MCB.edgesOf G.vertices (MUA.tableU G) := rfl
  have h1 := edgesOf_length_le G.vertices (MUA.tableU G)
  have h2 := MUA.tableU_length G
  have h3 : (MUA.tableU G).length ≤ G.bits.length := by
    rw [← MUA.enc_rawOfU]
    simp only [MUA.RawU.enc, MUA.rawOfU, List.length_append]
    omega
  rw [cnfA_length, h0]
  omega

/-! ## The decider -/

/-- The header word: `frm |G.bits| ++ G.bits`. -/
def ea0 (G : Output) : List Bool := IndM.frm G.bits.length.bits ++ G.bits

/-- **Binary 3SAT is in reader A's P, given reader A's `C`-approximation for Min-2CNF-Deletion.** -/
theorem inP_of_approx (R : Reduction) {C : ℝ} (hC : 1 < C) (hA : ReaderA.DelApprox C) :
    ReaderA.InP {w | OptimalMaxCut.binary3SAT w} := by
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
  let Y := TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly Sk MU2AC.convA) hAc
  let Kp := TM2Keep.keepT Y
  let X1 := TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly Mh Dt) Kp
  let inOf : Output → IndM.In := fun G =>
    ⟨A (cnfA (MUA.toSAU G)), G.bits.length, G.bits,
      fun a ha => lt_of_lt_of_le ((hAq _).1 a ha) (cnf_length_le G), le_refl _⟩
  let X1r : TM2ComputableInPolyTime Output.bits IndM.In.enc inOf := retypeOut X1 (by
    intro G
    simp [IndM.In.enc, inOf, Lw_eq, ea0])
  let I := TM2Compose.Poly'.compPoly X1r IndM.indComp
  let KI := TM2Keep.keepT I
  let D : TM2ComputableInPolyTime Output.bits (TM2Keep.encK Output.bits) (fun G => (G, G.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let D2 := TM2Compose.Poly'.compPoly D KI
  let P := TM2Compose.Poly'.compPoly D2 pop.comp
  let g : Output → Bool := fun G =>
    pop.F (TM2Keep.enc (IndM.ind (A (cnfA (MUA.toSAU G))) G.bits.length) ++ [false, false] ++ G.bits)
  let P' : TM2ComputableInPolyTime Output.bits ReaderA.encBool g := retypeOut P (fun G => rfl)
  have fMh : ∀ k, Finite (Mh.tm.Γ k) := MUA.compPoly_fin _ _
    (fun _ => by change Finite Bool; infer_instance) (fun _ => by change Finite Bool; infer_instance)
  have fDt : ∀ k, Finite (Dt.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fSk : ∀ k, Finite (Sk.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fY : ∀ k, Finite (Y.tm.Γ k) :=
    MUA.compPoly_fin _ _ (MUA.compPoly_fin _ _ fSk MU2AC.convA_fin) hAfin
  have fKp : ∀ k, Finite (Kp.tm.Γ k) := TM2Keep.keepT_finite Y fY
  have fX1 : ∀ k, Finite (X1.tm.Γ k) := MUA.compPoly_fin _ _ (MUA.compPoly_fin _ _ fMh fDt) fKp
  have fI : ∀ k, Finite (I.tm.Γ k) := MUA.compPoly_fin _ _ fX1 IndM.indComp_fin
  have fKI : ∀ k, Finite (KI.tm.Γ k) := TM2Keep.keepT_finite I fI
  have fD : ∀ k, Finite (D.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fD2 : ∀ k, Finite (D2.tm.Γ k) := MUA.compPoly_fin _ _ fD fKI
  have fP : ∀ k, Finite (P.tm.Γ k) := MUA.compPoly_fin _ _ fD2 pop.fin
  -- the translator and the frozen machine at `K`
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun ψ : Formula => inputBits (K, ψ)) (MinUncutBC.F1 T) :=
    TM2Transducer.ofWord T.comp (MinUncutBC.F1_spec T)
  let h12 := TM2Compose.Poly'.compPoly h1 (MinUncutB.frozenAt R K)
  have f12 : ∀ k, Finite (h12.tm.Γ k) :=
    MinUncutB.compPoly_fin h1 (MinUncutB.frozenAt R K) T.fin R.finiteAlphabet
  refine ⟨g ∘ (R.reduce K ∘ MinUncutBC.F1 T),
    ⟨TM2Compose.Poly'.compPoly h12 P', MUA.compPoly_fin _ _ f12 fP⟩, fun w => ?_⟩
  -- correctness
  set G := R.reduce K (MinUncutBC.F1 T w) with hG
  set F := cnfA (MUA.toSAU G) with hF
  obtain ⟨hlt, hfeas, hCD⟩ := hAq F
  have hval : (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = decide ((A F).toFinset.card ≤ K * G.threshold) := by
    show pop.F (TM2Keep.enc (IndM.ind (A F) G.bits.length) ++ [false, false] ++ G.bits) = _
    rw [pop.spec, count_ind _ _ (fun a ha => lt_of_lt_of_le (hlt a ha) (cnf_length_le G))]
  show OptimalMaxCut.binary3SAT w ↔ (g ∘ (R.reduce K ∘ MinUncutBC.F1 T)) w = true
  rw [hval, decide_eq_true_iff, ← MinUncutBC.F1_sat T w]
  have hlo : G.opt ≤ (A F).toFinset.card := by
    rw [← MUA.optUncut_toSAU]; exact optUncut_le_card _ _ hfeas
  have hhi : ((A F).toFinset.card : ℝ) ≤ C * G.opt := by
    refine hCD.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [← MUA.optUncut_toSAU]; exact_mod_cast optDel_le _
  exact ClosureMinUncut.approx_decides R hC.le (MinUncutBC.F1 T w) _ hlo hhi

end MU2A

#print axioms MU2A.inP_of_approx
