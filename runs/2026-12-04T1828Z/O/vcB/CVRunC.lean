import Closure.VCBConvRunB

/-!
# O155 reader B, `reading_vc_gap` converter: the run on valid words, part C (the edge scan)

`ph_scan`: with the key `frm a ++ frm b` on `K` and the edge records `frm x ++ frm y` on `E`, the scan ends with
the flag `fd || decide ((a, b) ∈ es)` (digit lists), `E` moved to `E2`, and `K` restored.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

theorem sc_frame : ∀ (ds : List Bool) (fi eq fd : Bool) (X Kl : List Bool) (S : Fin 15 → List Bool),
    S 11 = frm ds ++ X → S 9 = Kl →
    Reach (.run (.sc fi false eq fd) S) (.run (nxt fi false (eq && pre (frm ds) Kl) fd false)
      (Function.update (Function.update (Function.update (Function.update S 11 X) 12 ((frm ds).reverse ++ S 12))
        9 (Kl.drop (frm ds).length)) 10 ((Kl.take (frm ds).length).reverse ++ S 10)))
  | [], fi, eq, fd, X, Kl, S, h11, h9 => by
    refine (one (k := 11) (b := false) (l := X) rfl (by simpa [frm] using h11) rfl).trans ?_
    cases Kl with
    | nil =>
      refine (one0 (k := 9) rfl (by simp [P, h9]) rfl).trans (Reach.of_eq ?_)
      congr 1
      · simp [pre, frm]
      · fe; all_goals simp [h9]
    | cons k Kl =>
      refine (one (k := 9) (b := k) (l := Kl) rfl (by simp [P, h9]) rfl).trans (Reach.of_eq ?_)
      congr 1
      · simp [pre, frm]
      · fe; all_goals simp [h9]
  | d :: ds, fi, eq, fd, X, Kl, S, h11, h9 => by
    refine (one (k := 11) (b := true) (l := d :: (frm ds ++ X)) rfl (by simpa [frm] using h11) rfl).trans ?_
    match Kl with
    | [] =>
      refine (one0 (k := 9) rfl (by simp [P, h9]) rfl).trans ?_
      refine (one (k := 11) (b := d) (l := frm ds ++ X) rfl (by simp [P0, P]) rfl).trans ?_
      refine (one0 (k := 9) rfl (by simp [P, P0, h9]) rfl).trans ?_
      refine (sc_frame ds fi false fd X [] _ (by simp [P0, P]) (by simp [P0, P, h9])).trans (Reach.of_eq ?_)
      congr 1
      · simp [pre, frm, nxt]
      · fe; all_goals simp [h9]
    | [k] =>
      refine (one (k := 9) (b := k) (l := []) rfl (by simp [P, h9]) rfl).trans ?_
      refine (one (k := 11) (b := d) (l := frm ds ++ X) rfl (by simp [P0, P]) rfl).trans ?_
      refine (one0 (k := 9) rfl (by simp [P, P0]) rfl).trans ?_
      refine (sc_frame ds fi false fd X [] _ (by simp [P0, P]) (by simp [P0, P])).trans (Reach.of_eq ?_)
      congr 1
      · simp [pre, frm, nxt]
      · fe; all_goals simp [h9]
    | k :: k' :: Kl =>
      refine (one (k := 9) (b := k) (l := k' :: Kl) rfl (by simp [P, h9]) rfl).trans ?_
      refine (one (k := 11) (b := d) (l := frm ds ++ X) rfl (by simp [P0, P]) rfl).trans ?_
      refine (one (k := 9) (b := k') (l := Kl) rfl (by simp [P, P0]) rfl).trans ?_
      refine (sc_frame ds fi _ fd X Kl _ (by simp [P0, P]) (by simp [P0, P])).trans (Reach.of_eq ?_)
      congr 1
      · simp [pre, frm, nxt, Bool.and_assoc]
      · fe; all_goals simp [h9]

theorem pre_frm : ∀ (u v w : List Bool), pre (frm u) (frm v ++ w) = decide (u = v)
  | [], [], w => by simp [frm, pre]
  | [], _ :: _, w => by simp [frm, pre]
  | _ :: _, [], w => by simp [frm, pre]
  | d :: u, c :: v, w => by
    simp only [frm, List.cons_append, pre, beq_self_eq_true, Bool.true_and, pre_frm u v w, List.cons.injEq]
    cases c <;> cases d <;> simp

/-- One edge record against the key. -/
theorem sc_rec (x y a b : List Bool) (fd : Bool) (X : List Bool) (S : Fin 15 → List Bool)
    (h11 : S 11 = frm x ++ frm y ++ X) (h9 : S 9 = frm a ++ frm b) (h10 : S 10 = []) :
    Reach (.run (.sc false false true fd) S) (.run (.sc false false true (fd || decide (x = a ∧ y = b)))
      (Function.update (Function.update S 11 X) 12 ((frm x ++ frm y).reverse ++ S 12))) := by
  set key := frm a ++ frm b with hkey
  refine (sc_frame x false true fd (frm y ++ X) key S (by simp [h11]) h9).trans ?_
  rw [show nxt false false (true && pre (frm x) key) fd false = .sc true false (pre (frm x) key) fd by
    simp [nxt]]
  refine (sc_frame y true _ fd X (key.drop (frm x).length) _ (by simp) (by simp)).trans ?_
  rw [show nxt true false (pre (frm x) key && pre (frm y) (key.drop (frm x).length)) fd false =
    .rk (fd || (pre (frm x) key && pre (frm y) (key.drop (frm x).length))) by simp [nxt]]
  refine (mv (q := .rk _) (src := 10) (dst := 9) (by decide) rfl (fun _ => rfl) rfl _ _ rfl).trans
    (Reach.of_eq ?_)
  have e : (pre (frm x) key && pre (frm y) (key.drop (frm x).length)) = decide (x = a ∧ y = b) := by
    rw [hkey, pre_frm]
    by_cases hxa : x = a
    · subst hxa
      have := pre_frm y b []
      simp only [List.append_nil] at this
      simp [this]
    · simp [hxa]
  rw [e]
  congr 1
  funext j; fin_cases j <;> simp [Function.update_apply, h10, h9, List.take_append_drop]

/-- Edge records of a list of edges (digit lists). -/
def recs (es : List (List Bool × List Bool)) : List Bool := es.flatMap fun e => frm e.1 ++ frm e.2

/-- **The scan**: the flag records whether `(a, b)` is one of the edges. -/
theorem ph_scan (a b : List Bool) : ∀ (es : List (List Bool × List Bool)) (fd : Bool) (S : Fin 15 → List Bool),
    S 11 = recs es → S 9 = frm a ++ frm b → S 10 = [] →
    Reach (.run (.sc false false true fd) S) (.run (.scE (fd || decide ((a, b) ∈ es)))
      (Function.update (Function.update S 11 []) 12 ((recs es).reverse ++ S 12)))
  | [], fd, S, h11, h9, h10 => by
    refine (one0 (k := 11) rfl (by simpa [recs] using h11) rfl).trans (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, P0, recs, h11]
  | (x, y) :: es, fd, S, h11, h9, h10 => by
    refine (sc_rec x y a b fd (recs es) S (by simp [h11, recs]) h9 h10).trans ?_
    refine (ph_scan a b es _ _ (by simp) (by simp [h9]) (by simp [h10])).trans (Reach.of_eq ?_)
    congr 1
    · simp only [List.mem_cons, Prod.mk.injEq]
      by_cases h1 : x = a
      · subst h1
        by_cases h2 : y = b
        · subst h2; simp
        · have : b ≠ y := Ne.symm h2
          simp [h2, this]
      · have : a ≠ x := Ne.symm h1
        simp [h1, this]
    · funext j; fin_cases j <;> simp [Function.update_apply, recs]

end VCBConv
