import Closure.VCHAInd
import Closure.VCHAKeep
import Closure.TM2Dup
import Closure.VCAConv
import Closure.VCAGlue
import Closure.VCHPop
import Closure.VCHSameSAT
import Closure.UGamesBridgeCLA

/-!
# O155 reader A's `reading_vc_hardness_unless`: the glue (run 2026-12-05T0228Z)

Reader A's corollary thm:hardness, second sentence: a deterministic polynomial-time `(2 - ε)`-approximation for vertex
cover (on every graph a list of vertices, possibly with repeats, whose set is a cover of size at most `(2 - ε) τ`)
gives `P = NP`. As reader B's (`runs/2026-12-04T2028Z/O/vcH/GlueH.lean`), on any word `w`, with `m = mOf α` and
`G = R.construct w` for a frozen `GapReduction m`:

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (`TM2Dup.dup`) `↦ enc (encList encNat (A (toSA G))) ++ [ff,ff] ++ G.bits`
  (`TM2Keep.keepT` of `convVCA ; A`) `↦ ind (A (toSA G)) G.n` (`IndM.indComp`) `↦ hb (m-1)` (`VCHPop.popCmp`).

`hb (m-1)` accepts iff `m |S| ≤ (m-1) n` for `S = (A (toSA G)).toFinset`; then as reader B, and
`UGamesBridgeCLA.bridgeA_cookLevin` gives reader A's `P = NP`.
-/

open Turing OAI OAI.VertexCover

namespace VCHA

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

theorem retypeOut_fin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {g : α → List Bool}
    {h : α → β} (c : TM2ComputableInPolyTime ea (id : List Bool → List Bool) g) (e : ∀ a, g a = eb (h a))
    (hc : ∀ k, Finite (c.tm.Γ k)) : ∀ k, Finite ((retypeOut c e).tm.Γ k) := hc

theorem compPoly_finite' {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

theorem frm_eq_nameBits (n : ℕ) : IndM.frm n.bits = UniqueGames.BinaryEncoding.nameBits n := by
  unfold UniqueGames.BinaryEncoding.nameBits
  generalize n.bits = l
  induction l with
  | nil => rfl
  | cons b l ih => simp [IndM.frm, UniqueGames.BinaryEncoding.frame, ih]

theorem frm_eq_encNat (n : ℕ) : IndM.frm n.bits = ReaderA.encNat n := by
  unfold ReaderA.encNat
  generalize n.bits = l
  induction l with
  | nil => rfl
  | cons b l ih => simp [IndM.frm, ih]

theorem Lw_eq (l : List ℕ) : IndM.Lw l = ReaderA.encList ReaderA.encNat l := by
  simp [IndM.Lw, ReaderA.encList, frm_eq_encNat]

/-- The rest of a frozen graph word after its first name. -/
def restOf (G : ExplicitGraph) : List Bool :=
  (List.range G.n ++ [G.edges.length] ++ G.edges.flatMap (fun e => [e.1.val, e.2.val])).flatMap
    UniqueGames.BinaryEncoding.nameBits

theorem bits_eq (G : ExplicitGraph) : G.bits = IndM.frm G.n.bits ++ restOf G := by
  simp [ExplicitGraph.bits, restOf, frm_eq_nameBits]

theorem restOf_big (G : ExplicitGraph) : G.n ≤ (restOf G).length := by
  have h : ∀ L : List ℕ, L.length ≤ (L.flatMap UniqueGames.BinaryEncoding.nameBits).length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ (UniqueGames.BinaryEncoding.nameBits a).length := by
        unfold UniqueGames.BinaryEncoding.nameBits
        cases a.bits <;> simp [UniqueGames.BinaryEncoding.frame]
      omega
  have := h (List.range G.n ++ [G.edges.length] ++ G.edges.flatMap (fun e => [e.1.val, e.2.val]))
  simp only [List.length_append, List.length_range] at this
  unfold restOf; omega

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

theorem count_false_ind (l : List ℕ) (n : ℕ) (h : ∀ a ∈ l, a < n) :
    (IndM.ind l n).count false = n - l.toFinset.card := by
  have h2 := List.count_true_add_count_false (IndM.ind l n)
  have hlen : (IndM.ind l n).length = n := by simp [IndM.ind]
  rw [count_ind l n h, hlen] at h2
  omega

theorem tau_le_card (G : ReaderA.SGraph) (S : Finset ℕ) (hS : S ⊆ Finset.range G.n) (h : G.IsCover S) :
    G.tau ≤ S.card := by
  classical
  unfold ReaderA.SGraph.tau
  exact Nat.find_min' _ ⟨S, hS, le_rfl, h⟩

/-- The gap parameter for `α` (as reader B's `VCH.mOf`). -/
noncomputable def mOf (α : ℝ) : ℕ := max 4 ⌈(2 + 2 * α) / (2 - α)⌉₊

theorem mOf_spec (α : ℝ) (h2 : α < 2) :
    4 ≤ mOf α ∧ α * (1 / 2 + 1 / (mOf α : ℝ)) ≤ 1 - 1 / (mOf α : ℝ) := by
  refine ⟨le_max_left _ _, ?_⟩
  have hm4 : (4 : ℝ) ≤ mOf α := by exact_mod_cast le_max_left 4 _
  have hmc : (2 + 2 * α) / (2 - α) ≤ (mOf α : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  have hpos : (0 : ℝ) < 2 - α := by linarith
  have key : 2 + 2 * α ≤ (mOf α : ℝ) * (2 - α) := (div_le_iff₀ hpos).1 hmc
  set M := (mOf α : ℝ)
  have hM : 0 < M := by linarith
  have e : 1 - 1 / M - α * (1 / 2 + 1 / M) = (M * (2 - α) - (2 + 2 * α)) / (2 * M) := by
    field_simp; ring
  have : 0 ≤ (M * (2 - α) - (2 + 2 * α)) / (2 * M) := div_nonneg (by linarith) (by linarith)
  linarith

/-- **Binary 3SAT is in reader A's P, given reader A's `α`-approximation for vertex cover**, OpenAI's frozen gap
reductions, the converter `convVCA`, typed keep, the indicator machine and the counting checker. -/
theorem inP_of_approx (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) (conv : VCA.ConvVCA)
    {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) (hA : ReaderA.VCApprox α) :
    ReaderA.InP {w | OptimalMaxCut.binary3SAT w} := by
  obtain ⟨A, ⟨hAc, hAfin⟩, hAq⟩ := hA
  obtain ⟨hm4, hmα⟩ := mOf_spec α h2
  set m := mOf α with hmdef
  obtain ⟨R⟩ := hgap m hm4
  -- the algorithm on frozen graph words
  let C0 : TM2ComputableInPolyTime ExplicitGraph.bits ReaderA.encSGraph VCA.toSA :=
    TM2Transducer.ofWord conv.comp conv.spec
  let AG := TM2Compose.Poly'.compPoly C0 hAc
  let K := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime ExplicitGraph.bits (TM2Keep.encK ExplicitGraph.bits)
      (fun G => (G, G.bits)) := TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let DK := TM2Compose.Poly'.compPoly D K
  let inOf : ExplicitGraph → IndM.In := fun G =>
    ⟨A (VCA.toSA G), G.n, restOf G, fun a ha => (hAq (VCA.toSA G)).1 a ha, restOf_big G⟩
  let DKr : TM2ComputableInPolyTime ExplicitGraph.bits IndM.In.enc inOf := retypeOut DK (by
    intro G
    simp [IndM.In.enc, inOf, Lw_eq, bits_eq])
  let I := TM2Compose.Poly'.compPoly DKr IndM.indComp
  let P := TM2Compose.Poly'.compPoly I (VCHPop.popCmp (m - 1))
  let g : ExplicitGraph → Bool := fun G => VCHPop.hb (m - 1) (IndM.ind (A (VCA.toSA G)) G.n)
  let P' : TM2ComputableInPolyTime ExplicitGraph.bits (fun b : Bool => [b]) g := retypeOut P (fun G => rfl)
  have fAG : ∀ k, Finite (AG.tm.Γ k) := compPoly_finite' _ _ conv.fin hAfin
  have fK : ∀ k, Finite (K.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fDK : ∀ k, Finite (DK.tm.Γ k) :=
    compPoly_finite' _ _ (fun _ => by change Finite Bool; infer_instance) fK
  have fI : ∀ k, Finite (I.tm.Γ k) := compPoly_finite' _ _ fDK IndM.indComp_fin
  have fP : ∀ k, Finite (P.tm.Γ k) := compPoly_finite' _ _ fI (VCHPop.popCmp_finite _)
  refine ⟨g ∘ R.construct, ⟨TM2Compose.Poly'.compPoly R.computation P',
    compPoly_finite' _ _ R.finiteAlphabet fP⟩, fun w => ?_⟩
  set G := R.construct w with hG
  obtain ⟨hlt, hcov, hq⟩ := hAq (VCA.toSA G)
  set S := (A (VCA.toSA G)).toFinset with hSdef
  have hn : (VCA.toSA G).n = G.n := rfl
  have hlt' : ∀ v ∈ A (VCA.toSA G), v < G.n := hlt
  have hSsub : S ⊆ Finset.range G.n := by
    intro v hv; simp only [hSdef, List.mem_toFinset] at hv; exact Finset.mem_range.2 (hlt' v hv)
  have hsn : S.card ≤ G.n := by simpa using Finset.card_le_card hSsub
  have htc : ((VCA.toSA G).tau : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast tau_le_card _ S hSsub hcov
  have hτ : ((VCA.toSA G).tau : ℝ) = (G.coverNumber : ℝ) := by rw [VCA.tau_toSA]
  have hval : (g ∘ R.construct) w = decide (S.card ≤ (m - 1) * (G.n - S.card)) := by
    show VCHPop.hb (m - 1) (IndM.ind (A (VCA.toSA G)) G.n) = _
    rw [VCHPop.hb, count_ind _ _ hlt', count_false_ind _ _ hlt']
  show w ∈ {w | OptimalMaxCut.binary3SAT w} ↔ (g ∘ R.construct) w = true
  rw [hval, Set.mem_setOf_eq, SameSATVC.binary3SAT_iff_vc, decide_eq_true_eq]
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hacc : S.card ≤ (m - 1) * (G.n - S.card) ↔ m * S.card ≤ (m - 1) * G.n := by
    constructor
    · intro h
      zify [hsn, hm1] at h ⊢
      linarith
    · intro h
      zify [hsn, hm1] at h ⊢
      linarith
  rw [hacc]
  constructor
  · intro hsat
    have hc := R.completeness w hsat
    rw [← hG] at hc
    have e1 : α * ((VCA.toSA G).tau : ℝ) < α * ((1 / 2 + 1 / (m : ℝ)) * G.n) :=
      mul_lt_mul_of_pos_left (hτ ▸ hc) (by linarith)
    have e2 : α * ((1 / 2 + 1 / (m : ℝ)) * G.n) ≤ (1 - 1 / (m : ℝ)) * G.n := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmα (Nat.cast_nonneg _)
    have hs : (S.card : ℝ) < (1 - 1 / (m : ℝ)) * G.n := by linarith
    have hs' : (m : ℝ) * S.card < ((m : ℝ) - 1) * G.n := by
      have := mul_lt_mul_of_pos_left hs hmpos
      have e : (m : ℝ) * ((1 - 1 / (m : ℝ)) * G.n) = ((m : ℝ) - 1) * G.n := by
        field_simp
      linarith
    have : ((m * S.card : ℕ) : ℝ) < (((m - 1) * G.n : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hm1]; linarith
    exact (by exact_mod_cast this : m * S.card < (m - 1) * G.n).le
  · intro hle
    by_contra hns
    have hc := R.soundness w hns
    rw [← hG] at hc
    have hs : (1 - 1 / (m : ℝ)) * G.n < (S.card : ℝ) := by linarith
    have hs' : ((m : ℝ) - 1) * G.n < (m : ℝ) * S.card := by
      have := mul_lt_mul_of_pos_left hs hmpos
      have e : (m : ℝ) * ((1 - 1 / (m : ℝ)) * G.n) = ((m : ℝ) - 1) * G.n := by
        field_simp
      linarith
    have : (((m - 1) * G.n : ℕ) : ℝ) < ((m * S.card : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hm1]; linarith
    have := (by exact_mod_cast this : (m - 1) * G.n < m * S.card)
    omega

/-- **Reader A's `reading_vc_hardness_unless`**, from OpenAI's frozen gap reductions, Cook–Levin
(`bridgeA_cookLevin`), the converter, typed keep, the indicator machine and the counting checker. -/
theorem closure_A_vc_hardness_unless (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) (conv : VCA.ConvVCA) :
    type_of% @ReaderA.reading_vc_hardness_unless := by
  intro ε hε hε1 hA
  exact UGamesBridgeCLA.bridgeA_cookLevin (inP_of_approx hgap conv (by linarith) (by linarith) hA)

end VCHA

#print axioms VCHA.inP_of_approx
#print axioms VCHA.closure_A_vc_hardness_unless
