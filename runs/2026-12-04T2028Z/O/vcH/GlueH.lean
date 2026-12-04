import Closure.VCBGlue
import Closure.VCHPop
import Closure.VCHSameSAT
import Closure.MaxCutOpt

/-!
# O155 reader B's `reading_vc_hardness`: the glue (run 2026-12-04T2028Z)

Reader B's corollary thm:hardness of the vertex-cover paper: a deterministic polynomial-time `α`-approximation
(`1 ≤ α < 2`; on every graph an actual cover of size at most `α τ(G)`, written as its indicator word) gives `P = NP`.

Decider on any word `w` (OpenAI's frozen gap reduction runs on every word, so no translator is needed): with
`m = mOf α` (`4 ≤ m`, `α (1/2 + 1/m) ≤ 1 − 1/m`) and `G = R.construct w` for a frozen `GapReduction m`,

  `w ↦ hb (m − 1) (f (conv.F G.bits))`,  `hb c u = decide (#true(u) ≤ c · #false(u))`.

`conv.F G.bits` is reader B's `encGraph (toG G)` (`VCBConv.conv`); `f` returns the indicator word of a cover `S` with
`|S| ≤ α τ`, so `#true = |S|`, `#false = n − |S|`, and the decider accepts iff `m |S| ≤ (m − 1) n`. Satisfiable:
`|S| ≤ α τ < α (1/2 + 1/m) n ≤ (1 − 1/m) n`, accept. Unsatisfiable: `(1 − 1/m) n < τ ≤ |S|`, reject. The frozen
`ThreeSAT` is the Max-Cut challenge's `binary3SAT` (`SameSATVC.binary3SAT_iff_vc`), so `ClosureMaxCut.BridgeB_cookLevin`
(proved: `UGamesBridgeCLBB.bridgeB_cookLevin`) gives `P = NP`.
-/

open Turing OAI OAI.VertexCover

namespace VCH

theorem count_ofFn (n : ℕ) (S : Finset (Fin n)) :
    (List.ofFn fun i : Fin n => decide (i ∈ S)).count true = S.card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter ((fun x => x == true) ∘ fun i : Fin n => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i; simp

theorem count_false_ofFn (n : ℕ) (S : Finset (Fin n)) :
    (List.ofFn fun i : Fin n => decide (i ∈ S)).count false = n - S.card := by
  have h := List.count_true_add_count_false (List.ofFn fun i : Fin n => decide (i ∈ S))
  rw [List.length_ofFn, count_ofFn] at h
  omega

theorem tau_le_card (G : ReaderB.Graph) (S : Finset (Fin G.n)) (h : ReaderB.IsCover G S) :
    G.tau ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

/-- The gap parameter for `α`. -/
noncomputable def mOf (α : ℝ) : ℕ := max 4 ⌈(2 + 2 * α) / (2 - α)⌉₊

theorem mOf_spec (α : ℝ) (_h1 : 1 ≤ α) (h2 : α < 2) :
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

/-- **Binary 3SAT is in reader B's P, given reader B's `α`-approximation for vertex cover, OpenAI's frozen gap
reductions, the converter and the count-and-compare machine.** -/
theorem inP_of_approx (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m)) (conv : VCB.ConvVC)
    {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) (f : List Bool → List Bool)
    (hf : ReaderB.PolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hA : ∀ G : ReaderB.Graph, ∃ S : Finset (Fin G.n),
      f (ReaderB.encGraph G) = List.ofFn (fun i => decide (i ∈ S)) ∧ ReaderB.IsCover G S ∧
      (S.card : ℝ) ≤ α * (G.tau : ℝ)) :
    ReaderB.InP OptimalMaxCut.binary3SAT := by
  obtain ⟨hm4, hmα⟩ := mOf_spec α h1 h2
  set m := mOf α with hmdef
  obtain ⟨R⟩ := hgap m hm4
  obtain ⟨hfc, hffin⟩ := hf
  let M1 := TM2Compose.Poly'.compPoly conv.comp hfc
  let M2 := TM2Compose.Poly'.compPoly M1 (VCHPop.popCmp (m - 1))
  let g : ExplicitGraph → Bool := fun G => VCHPop.hb (m - 1) (f (conv.F G.bits))
  let M3 : TM2ComputableInPolyTime ExplicitGraph.bits (fun b : Bool => [b]) g :=
    TM2Transducer.ofWord M2 (fun G => rfl)
  refine ⟨g ∘ R.construct, ⟨TM2Compose.Poly'.compPoly R.computation M3,
    UGamesBridgeCL.compPoly_finite R.computation M3 R.finiteAlphabet
      (UGamesBridgeCL.compPoly_finite M1 (VCHPop.popCmp (m - 1))
        (UGamesBridgeCL.compPoly_finite conv.comp hfc conv.fin hffin) (VCHPop.popCmp_finite _))⟩,
    fun w => ?_⟩
  set G := R.construct w with hG
  obtain ⟨S, hS, hcov, hq⟩ := hA (VCB.toG G)
  have hval : (g ∘ R.construct) w = VCHPop.hb (m - 1) (List.ofFn fun i => decide (i ∈ S)) := by
    show VCHPop.hb (m - 1) (f (conv.F G.bits)) = _
    rw [conv.spec, hS]
  rw [hval, SameSATVC.binary3SAT_iff_vc]
  simp only [VCHPop.hb, decide_eq_true_eq, count_ofFn, count_false_ofFn]
  have hn : (VCB.toG G).n = G.n := rfl
  have hsn : S.card ≤ G.n := (by simpa using Finset.card_le_univ S : S.card ≤ (VCB.toG G).n)
  have hτ : ((VCB.toG G).tau : ℝ) = (G.coverNumber : ℝ) := by rw [VCB.tau_toG]
  have htc : ((VCB.toG G).tau : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast tau_le_card _ S hcov
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- the decider's inequality, in the integers
  have hacc : S.card ≤ (m - 1) * ((VCB.toG G).n - S.card) ↔ m * S.card ≤ (m - 1) * G.n := by
    show S.card ≤ (m - 1) * (G.n - S.card) ↔ _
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
    have e1 : α * ((VCB.toG G).tau : ℝ) < α * ((1 / 2 + 1 / (m : ℝ)) * G.n) :=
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

/-- **Reader B's `reading_vc_hardness`**, from OpenAI's frozen gap reductions, `BridgeB_cookLevin`, the converter and
the count-and-compare machine. -/
theorem closure_B_vc_hardness (hgap : ∀ m : ℕ, 4 ≤ m → Nonempty (GapReduction m))
    (hCL : ClosureMaxCut.BridgeB_cookLevin) (conv : VCB.ConvVC) : type_of% @ReaderB.reading_vc_hardness := by
  intro α h1 h2 f hf hA
  exact hCL (inP_of_approx hgap conv h1 h2 f hf hA)

end VCH

#print axioms VCH.mOf_spec
#print axioms VCH.inP_of_approx
#print axioms VCH.closure_B_vc_hardness
