import Cor83.SimOut
import Cor83.Params
import QL.Consistency.Turing.Basic

/-! Run 2026-12-11T1628Z (auditor): writers S (`sim_out`) and D (`params_fp_of`) give `FP unary` of the parameters
from reader A's `PolyTimeComputable` (an independent second proof of the step run 1428Z closed with `Fwd4.fp_nat_of_ptc`,
`fp_rat_of_ptc`). -/

namespace Cor83

open ReaderLat4A

theorem halts_of_outputs (M : POTM) (x y : List Bool) :
    ∀ (N : ℕ) (c : Cfg M), outputsWithin M x y N c → haltsWithin M x N c := by
  intro N
  induction N with
  | zero =>
    intro c h
    simp only [outputsWithin, haltsWithin] at h ⊢
    cases hk : M.kind c.q <;> simp_all
  | succ N ih =>
    intro c h
    simp only [outputsWithin, haltsWithin] at h ⊢
    cases hk : M.kind c.q <;> simp only [hk] at h ⊢
    · exact ih _ h
    · exact fun b => ih _ (h b)
    · exact fun b => ih _ (h b)

theorem detCfg_out (M : POTM) (x y : List Bool) :
    ∀ (N : ℕ) (c : Cfg M), outputsWithin M x y N c → tapeContent (detCfg M x N c).work = y := by
  intro N
  induction N with
  | zero =>
    intro c h
    simp only [outputsWithin, detCfg] at h ⊢
    cases hk : M.kind c.q <;> simp_all
  | succ N ih =>
    intro c h
    simp only [outputsWithin] at h
    cases hk : M.kind c.q <;> simp only [hk] at h <;> simp only [detCfg, hk]
    · exact ih _ h
    · exact ih _ (h false)
    · exact ih _ (h false)
    · exact h
    · exact h

theorem bitsOf_list (l : List Bool) : QL.bitsOf l = Rev4.TauM.code l := Rev4.TauM.prefixCode_enc_list l

theorem count_unary (n : ℕ) : (QL.bitsOf (QL.unary n)).count true = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : QL.bitsOf (QL.unary (n + 1)) = true :: false :: QL.bitsOf (QL.unary n) := by
      simp [QL.unary, List.replicate_succ, QL.bitsOf, QL.enc, QL.BinaryTree.list, QL.BinaryTree.prefixCode]
    rw [h, List.count_cons, List.count_cons, ih]; simp

theorem fp_of_ptc (f : ℕ → List Bool) (h : PolyTimeComputable f) : QL.FP QL.unary f := by
  obtain ⟨M, P, hM⟩ := h
  obtain ⟨tm⟩ := sim_out M P fun n => halts_of_outputs M _ _ _ _ (hM n)
  refine QL.fp_iff_turing.2 ⟨runOut M P, ⟨tm⟩, fun n => ?_⟩
  unfold runOut
  rw [count_unary, detCfg_out M _ _ _ _ (hM n), bitsOf_list]

theorem params_fp (q' m' : ℕ → ℕ) (β2 : ℕ → ℚ)
    (hq : PolyTimeComputable fun n => encNat (q' n))
    (hm : PolyTimeComputable fun n => encNat (m' n))
    (hb : PolyTimeComputable fun n => encRat (β2 n)) :
    QL.FP QL.unary fun n => (if q' n = 0 then 1 else q' n, m' n, β2 n) :=
  params_fp_of q' m' β2 (fp_of_ptc _ hq) (fp_of_ptc _ hm) (fp_of_ptc _ hb)

end Cor83

#print axioms Cor83.params_fp
