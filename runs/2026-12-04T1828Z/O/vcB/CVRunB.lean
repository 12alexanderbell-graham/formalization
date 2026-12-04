import Closure.VCBConvRunA

/-!
# O155 reader B, `reading_vc_gap` converter: the run on valid words, part B (single steps, header, names)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

theorem one {q q' : VQ} {k : Fin 15} {S : Fin 15 → List Bool} {b : Bool} {l : List Bool}
    {pu : Fin 15 → List Bool} (hrd : spec.rd q = some k) (h : S k = b :: l)
    (hδ : spec.δ q (some b) = some (q', pu)) :
    Reach (.run q S) (.run q' (fun j => pu j ++ Function.update S k l j)) := by
  apply Reach.single
  simp [step, popS, hrd, h, hδ]

theorem one0 {q q' : VQ} {k : Fin 15} {S : Fin 15 → List Bool} {pu : Fin 15 → List Bool}
    (hrd : spec.rd q = some k) (h : S k = []) (hδ : spec.δ q none = some (q', pu)) :
    Reach (.run q S) (.run q' (fun j => pu j ++ S j)) := by
  apply Reach.single
  simp only [step, popS, hrd, h, List.head?_nil, hδ, Option.some.injEq, Cfg.run.injEq, true_and]
  funext j; by_cases hj : j = k
  · subst hj; simp [h]
  · simp [hj]

/-- Reader B's `encNat` on a digit list. -/
def encB (bs : List Bool) : List Bool := (bs.flatMap fun b => [b, b]) ++ [true, false]

macro "fe" : tactic => `(tactic| (funext j; fin_cases j <;>
  simp [VCBConv.P, VCBConv.P2, VCBConv.P0, Function.update_apply, VCBConv.encB, VCBConv.frm]))

/-! ## Header -/

theorem ph_h : ∀ (ds rest : List Bool) (S : Fin 15 → List Bool), S 0 = frm ds ++ rest →
    Reach (.run .hM S) (.run .nMv (Function.update (Function.update (Function.update S 0 rest)
      2 (ds.reverse ++ S 2)) 13 ((encB ds).reverse ++ S 13)))
  | [], rest, S, h => by
    refine (one (b := false) rfl (by simpa [frm] using h) rfl).trans (Reach.of_eq ?_)
    congr 1; fe
  | d :: ds, rest, S, h => by
    refine (one (b := true) (l := d :: (frm ds ++ rest)) rfl (by simpa [frm] using h) rfl).trans ?_
    refine (one (b := d) (l := frm ds ++ rest) rfl (by simp [P0]) rfl).trans ?_
    refine (ph_h ds rest _ (by simp [P2, P0])).trans (Reach.of_eq ?_)
    congr 1; fe; all_goals simp [encB]

/-! ## The names `0 … n-1` -/

def inc : Bool → List Bool → List Bool
  | c, [] => if c then [true] else []
  | c, d :: ds => xor d c :: inc (d && c) ds

def pre : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => (b == a) && pre l m

theorem ph_fwd : ∀ (ds : List Bool) (c eq : Bool) (rest Nl : List Bool) (S : Fin 15 → List Bool),
    S 0 = frm ds ++ rest → S 1 = Nl →
    Reach (.run (.rM c eq) S) (.run (.rE (eq && pre (inc c ds) Nl))
      (Function.update (Function.update (Function.update (Function.update S 0 rest) 1 (Nl.drop (inc c ds).length))
        2 ((Nl.take (inc c ds).length).reverse ++ S 2)) 3 ((frm ds).reverse ++ S 3)))
  | [], c, eq, rest, Nl, S, h0, h1 => by
    refine (one (b := false) rfl (by simpa [frm] using h0) rfl).trans ?_
    cases c with
    | false =>
      refine Reach.of_eq ?_
      simp only [inc, pre, Bool.and_true, Bool.false_eq_true, if_false]
      congr 1; fe; all_goals simp [h1, frm]
    | true =>
      cases Nl with
      | nil =>
        refine (one0 (k := 1) rfl (by simp [P, h1]) rfl).trans (Reach.of_eq ?_)
        simp only [inc, pre, if_true, Bool.and_false]
        congr 1; fe; all_goals simp [h1, frm]
      | cons nb Nl =>
        refine (one (k := 1) (b := nb) (l := Nl) rfl (by simp [P, h1]) rfl).trans (Reach.of_eq ?_)
        simp only [inc, pre, if_true]
        congr 1
        · cases nb <;> simp
        · fe; all_goals simp [h1, frm]
  | d :: ds, c, eq, rest, Nl, S, h0, h1 => by
    refine (one (b := true) (l := d :: (frm ds ++ rest)) rfl (by simpa [frm] using h0) rfl).trans ?_
    refine (one (b := d) (l := frm ds ++ rest) rfl (by simp [P]) rfl).trans ?_
    cases Nl with
    | nil =>
      refine (one0 (k := 1) rfl (by simp [P, h1]) rfl).trans ?_
      refine (ph_fwd ds (d && c) false rest [] _ (by simp [P, P0]) (by simp [P0, P, h1])).trans (Reach.of_eq ?_)
      simp only [inc, pre, Bool.and_false, Bool.false_and]
      congr 1; fe; all_goals simp [h1, frm]
    | cons nb Nl =>
      refine (one (k := 1) (b := nb) (l := Nl) rfl (by simp [P, h1]) rfl).trans ?_
      refine (ph_fwd ds (d && c) _ rest Nl _ (by simp [P, P0]) (by simp [P])).trans (Reach.of_eq ?_)
      simp only [inc, pre]
      congr 1
      · simp [Bool.and_assoc]
      · fe; all_goals simp [h1, frm]

theorem ph_rE (eq : Bool) (L : List Bool) (S : Fin 15 → List Bool) (h1 : S 1 = L) :
    Reach (.run (.rE eq) S) (.run (.rR (eq && L.isEmpty)) S) := by
  cases L with
  | nil =>
    refine (one0 (k := 1) rfl h1 rfl).trans (Reach.of_eq ?_)
    simp only [List.isEmpty_nil, Bool.and_true]
    congr 1; try (funext j; simp [P0])
  | cons nb L =>
    refine (one (k := 1) (b := nb) (l := L) rfl h1 rfl).trans (Reach.of_eq ?_)
    simp only [List.isEmpty_cons, Bool.and_false]
    congr 1; funext j; by_cases hj : j = 1
    · subst hj; simp [P, h1]
    · simp [P, hj]

theorem reach_step_eq {a b c : Cfg (Fin 15) VQ} (hs : step spec a = step spec b) (hbc : b ≠ c)
    (h : Reach b c) : Reach a c := by
  obtain ⟨t, h⟩ := h
  cases t with
  | zero => exact absurd h (by intro e; cases e; exact hbc rfl)
  | succ t =>
    refine ⟨t + 1, ?_⟩
    unfold Runs at h ⊢
    rw [Function.iterate_succ_apply] at h ⊢
    have e1 : flip bind (step spec) (some a) = step spec a := rfl
    have e2 : flip bind (step spec) (some b) = step spec b := rfl
    rw [e1, hs, ← e2]; exact h

theorem rN_step (S : Fin 15 → List Bool) (b : Bool) (l : List Bool) (h : S 0 = b :: l) :
    step spec (.run .rN S) = step spec (.run (.rM true true) S) := by
  cases b <;> simp [step, popS, spec, h]

def bv : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bv l)

theorem bv_bits (n : ℕ) : bv n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bv]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bv, ih]

theorem bits_inj {a b : ℕ} (h : a.bits = b.bits) : a = b := by
  rw [← bv_bits a, ← bv_bits b, h]

theorem inc_bits : ∀ (c : Bool) (r : ℕ), inc c r.bits = (r + c.toNat).bits := by
  intro c r
  induction r using Nat.binaryRec' generalizing c with
  | zero => cases c <;> simp [inc]
  | bit b r h ih =>
    rw [Nat.bits_append_bit _ _ h]
    simp only [inc]
    rw [ih]
    have e : Nat.bit b r + c.toNat = Nat.bit (xor b c) (r + (b && c).toNat) := by
      cases b <;> cases c <;> simp [Nat.bit] <;> omega
    rw [e, Nat.bits_append_bit]
    intro h0
    have hr : r = 0 := by omega
    have hb := h hr
    subst hb; cases c <;> simp_all

theorem pre_eq : ∀ (u v : List Bool), (pre u v && (v.drop u.length).isEmpty) = decide (u = v)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    simp only [pre, List.length_cons, List.drop_succ_cons, List.cons.injEq]
    rw [Bool.and_assoc, pre_eq u v]
    cases a <;> cases b <;> simp

/-- One name `r` of the list `0 … n-1`: the machine copies its frame to `R` and ends the list iff `r + 1 = n`. -/
theorem ph_name (n r : ℕ) (rest : List Bool) (S : Fin 15 → List Bool) (h0 : S 0 = frm r.bits ++ rest)
    (h1 : S 1 = n.bits) (h2 : S 2 = []) :
    Reach (.run .rN S) (.run (if r + 1 = n then .sM else .rN)
      (Function.update (Function.update S 0 rest) 3 ((frm r.bits).reverse ++ S 3))) := by
  have hne : ∃ b l, S 0 = b :: l := by
    cases hr : r.bits with
    | nil => exact ⟨false, rest, by simp [h0, hr, frm]⟩
    | cons d ds => exact ⟨true, d :: (frm ds ++ rest), by simp [h0, hr, frm]⟩
  obtain ⟨b, l, hb⟩ := hne
  refine reach_step_eq (rN_step S b l hb) (by intro e; injection e with e1; split_ifs at e1 <;> cases e1) ?_
  refine (ph_fwd r.bits true true rest n.bits S h0 h1).trans ?_
  refine (ph_rE _ (List.drop (inc true r.bits).length n.bits) _ (by simp)).trans ?_
  refine (mv (q := .rR _) (src := 2) (dst := 1) (by decide) rfl (fun _ => rfl) rfl
    (List.take (inc true r.bits).length n.bits).reverse _ (by simp [h2])).trans
    (Reach.of_eq ?_)
  have e : (true && pre (inc true r.bits) n.bits && (List.drop (inc true r.bits).length n.bits).isEmpty) =
      decide (r + 1 = n) := by
    rw [Bool.true_and, pre_eq, inc_bits]
    simp only [Bool.toNat_true, decide_eq_decide]
    exact ⟨bits_inj, fun h => by rw [h]⟩
  rw [e]
  congr 1
  · simp
  · funext j; fin_cases j <;> simp [Function.update_apply, h1, h2]

/-- The names `k, …, n-1`. -/
theorem ph_names (n : ℕ) : ∀ (d k : ℕ), k + d + 1 = n → ∀ (rest : List Bool) (S : Fin 15 → List Bool),
    S 0 = ((List.range' k (d + 1)).flatMap fun r => frm r.bits) ++ rest → S 1 = n.bits → S 2 = [] →
    Reach (.run .rN S) (.run .sM (Function.update (Function.update S 0 rest) 3
      (((List.range' k (d + 1)).flatMap fun r => frm r.bits).reverse ++ S 3)))
  | 0, k, hk, rest, S, h0, h1, h2 => by
    have := ph_name n k rest S (by simpa using h0) h1 h2
    rw [if_pos (by omega)] at this
    simpa using this
  | d + 1, k, hk, rest, S, h0, h1, h2 => by
    have e : List.range' k (d + 1 + 1) = k :: List.range' (k + 1) (d + 1) := by
      simp [List.range'_succ]
    rw [e] at h0 ⊢
    refine (ph_name n k _ S (by simpa [List.append_assoc] using h0) h1 h2).trans ?_
    rw [if_neg (by omega)]
    refine (ph_names n d (k + 1) (by omega) rest _ (by simp) (by simp [h1]) (by simp [h2])).trans
      (Reach.of_eq ?_)
    congr 1; funext j; fin_cases j <;> simp [Function.update_apply]

/-- All names `0 … n-1`, from `rS`. -/
theorem ph_range (n : ℕ) (rest : List Bool) (S : Fin 15 → List Bool)
    (h0 : S 0 = ((List.range n).flatMap fun r => frm r.bits) ++ rest) (h1 : S 1 = n.bits) (h2 : S 2 = []) :
    Reach (.run .rS S) (.run .sM (Function.update (Function.update S 0 rest) 3
      (((List.range n).flatMap fun r => frm r.bits).reverse ++ S 3))) := by
  cases n with
  | zero =>
    refine (one0 (k := 1) rfl (by simp [h1]) rfl).trans (Reach.of_eq ?_)
    congr 1; funext j; fin_cases j <;> simp [Function.update_apply, P0, h0]
  | succ m =>
    obtain ⟨b, l, hb⟩ : ∃ b l, (m + 1).bits = b :: l := by
      cases h : (m + 1).bits with
      | nil => have := bv_bits (m + 1); rw [h] at this; simp [bv] at this
      | cons b l => exact ⟨b, l, rfl⟩
    refine (one (k := 1) (b := b) (l := l) rfl (by simp [h1, hb]) rfl).trans ?_
    have e : List.range (m + 1) = List.range' 0 (m + 1) := by simp [List.range_eq_range']
    rw [e] at h0 ⊢
    refine (ph_names (m + 1) m 0 (by omega) rest _ (by simpa [P] using h0) (by simp [P, hb, h1])
      (by simp [P, h2])).trans (Reach.of_eq ?_)
    congr 1; funext j; fin_cases j <;> simp [Function.update_apply, P, h1, hb]

/-- Skip the frame of `m`. -/
theorem ph_skip : ∀ (ds rest : List Bool) (S : Fin 15 → List Bool), S 0 = frm ds ++ rest →
    Reach (.run .sM S) (.run .eMv (Function.update S 0 rest))
  | [], rest, S, h => by
    refine (one (b := false) (l := rest) rfl (by simpa [frm] using h) rfl).trans (Reach.of_eq ?_)
    congr 1; try (funext j; simp [P0])
  | d :: ds, rest, S, h => by
    refine (one (b := true) (l := d :: (frm ds ++ rest)) rfl (by simpa [frm] using h) rfl).trans ?_
    refine (one (b := d) (l := frm ds ++ rest) rfl (by simp [P0]) rfl).trans ?_
    refine (ph_skip ds rest _ (by simp [P0])).trans (Reach.of_eq ?_)
    congr 1; funext j; simp [P0]

end VCBConv
