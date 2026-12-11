import Machine4.InpB

/-!
# Writer IB, part 2: helpers, decoding, numbers, rationals, flushes (run 2026-12-11T0828Z)
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

/-! ## Helpers -/

/-- The stacks outside `ks` are unchanged. -/
def Fr (ks : List Stk) (S S' : Stk → List Sym) : Prop := ∀ k, k ∉ ks → S' k = S k

theorem Fr.trans {ks : List Stk} {S S1 S2 : Stk → List Sym} (h1 : Fr ks S S1) (h2 : Fr ks S1 S2) :
    Fr ks S S2 := fun k hk => (h2 k hk).trans (h1 k hk)

theorem Fr.mono {ks ks' : List Stk} {S S' : Stk → List Sym} (h : Fr ks S S') (hs : ks ⊆ ks') :
    Fr ks' S S' := fun k hk => h k (fun m => hk (hs m))

theorem Fr.refl (ks : List Stk) (S : Stk → List Sym) : Fr ks S S := fun _ _ => rfl

theorem Runs.ex {c : Cfg Stk St Sym} {q : St} {S : Stk → List Sym} {t : ℕ} (h : R.Runs c (.run q S) t) :
    ∃ S', R.Runs c (.run q S') t ∧ S' = S := ⟨S, h, rfl⟩

theorem sp {q q' : St} {k : Stk} {S : Stk → List Sym} {x : Sym} {rest : List Sym}
    {L : List (Stk × List Sym)} (hr : R.rd q = some k) (hS : S k = x :: rest)
    (hd : R.δ q (some x) = some (q', pp L)) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' = pushAll L (Function.update S k rest) :=
  ⟨_, step_pop hr hS hd, rfl⟩

theorem se {q q' : St} {k : Stk} {S : Stk → List Sym} {L : List (Stk × List Sym)}
    (hr : R.rd q = some k) (hS : S k = []) (hd : R.δ q none = some (q', pp L)) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' = pushAll L S :=
  ⟨_, step_empty hr hS hd, rfl⟩

theorem sn {q q' : St} {S : Stk → List Sym} {L : List (Stk × List Sym)}
    (hr : R.rd q = none) (hd : R.δ q none = some (q', pp L)) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' = pushAll L S :=
  ⟨_, step_nord hr hd, rfl⟩

abbrev rep (n : ℕ) : List Sym := List.replicate n Sym.t

theorem flatMap_single (l : List Sym) : l.flatMap (fun y => [y]) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem mem_rep {y : Sym} {n : ℕ} (h : y ∈ rep n) : y = .t := List.eq_of_mem_replicate h

/-- Evaluate a tower of stack updates at a named stack. -/
macro "ev" : tactic => `(tactic| (try simp only [Spec.pushAll_cons, Spec.pushAll_nil, Function.update_apply,
  reduceCtorEq, ↓reduceIte, List.nil_append]))

/-! ## Decoding -/

theorem cB_d3 (s : ReaderLat4B.Sym) : ∃ a b c, cB s = [a, b, c] ∧ d3 a b c = sOf s := by
  cases s <;> exact ⟨_, _, _, rfl, rfl⟩

theorem dec_loop : ∀ (w : List ReaderLat4B.Sym) (S : Stk → List Sym) (rest : List Sym),
    S .inp = bs (bEnc w) ++ rest →
    ∃ S', R.Runs (.run .dA S) (.run .dA S') (3 * w.length) ∧ S' .inp = rest ∧
      S' .W = (w.map sOf).reverse ++ S .W ∧ Fr [.inp, .W] S S'
  | [], S, rest, h => ⟨S, Runs.refl _ _, by simpa [bEnc] using h, by simp, Fr.refl _ _⟩
  | s :: w, S, rest, h => by
    obtain ⟨a, b, c, hc, hd⟩ := cB_d3 s
    have h0 : S .inp = Sym.b a :: Sym.b b :: Sym.b c :: (bs (bEnc w) ++ rest) := by
      rw [h]; simp [bEnc, List.flatMap_cons, hc]
    obtain ⟨S1, h1, e1⟩ := sp (q := .dA) rfl h0 rfl
    obtain ⟨S2, h2, e2⟩ := sp (q := .dB a) (S := S1) (x := .b b) (rest := Sym.b c :: (bs (bEnc w) ++ rest))
      rfl (by rw [e1]; simp) rfl
    obtain ⟨S3, h3, e3⟩ := sp (q := .dC a b) (S := S2) (x := .b c) (rest := bs (bEnc w) ++ rest)
      rfl (by rw [e2, e1]; simp) rfl
    obtain ⟨S4, h4, f1, f2, f3⟩ := dec_loop w S3 rest (by rw [e3, e2, e1]; simp)
    refine ⟨S4, (h1.trans (h2.trans (h3.trans h4))).cast (by simp; ring), f1, ?_, ?_⟩
    · rw [f2, e3, e2, e1]; simp [hd]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [f3 k (by simp [hk.1, hk.2]), e3, e2, e1]
      simp [Function.update_apply, hk.1, hk.2]

theorem decode_run (w : List ReaderLat4B.Sym) (S : Stk → List Sym) (h : S .inp = bs (bEnc w))
    (hW : S .W = []) :
    ∃ S', R.Runs (.run .dA S) (.run (.nb .nN) S') (4 * w.length + 2) ∧ S' .inp = w.map sOf ∧
      S' .W = [] ∧ Fr [.inp, .W] S S' := by
  obtain ⟨S1, h1, a1, a2, a3⟩ := dec_loop w S [] (by simpa using h)
  obtain ⟨S2, h2, e2⟩ := se (q := .dA) (S := S1) rfl a1 rfl
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .mv) (k := .W) (k2 := .inp) rfl (by decide)
    (fun y => [y]) (w.map sOf).reverse (fun _ _ => rfl) S2 [] (by rw [e2]; simp [a2, hW]))
  obtain ⟨S4, h4, e4⟩ := se (q := .mv) (S := S3) rfl (by rw [e3]; simp) rfl
  refine ⟨S4, (h1.trans (h2.trans (h3.trans h4))).cast (by simp; ring), ?_, ?_, ?_⟩
  · rw [e4, e3]; simp [flatMap_single, e2, a1]
  · rw [e4, e3]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e4, e3, e2]
    simp [Function.update_apply, hk.1, hk.2, a3 k (by simp [hk.1, hk.2])]

/-! ## Natural numbers -/

/-- A digit. -/
def dg (x : Bool) : Sym := if x then .o else .z

theorem encNat_map (v : ℕ) :
    (ReaderLat4B.encNat v).map sOf = if v = 0 then [Sym.z] else v.bits.reverse.map dg := by
  unfold ReaderLat4B.encNat
  split_ifs with h
  · rfl
  · rw [List.map_map]
    congr 1
    funext x
    cases x <;> rfl

theorem encNat_length (v : ℕ) : (ReaderLat4B.encNat v).length = if v = 0 then 1 else v.bits.length := by
  unfold ReaderLat4B.encNat
  split_ifs <;> simp

theorem bits_snoc : ∀ v : ℕ, v ≠ 0 → ∃ l, v.bits = l ++ [true]
  | v, hv => by
    rcases bits_cases v with rfl | ⟨m, hm, rfl⟩ | ⟨m, rfl⟩
    · exact absurd rfl hv
    · obtain ⟨l, hl⟩ := bits_snoc m hm
      exact ⟨false :: l, by rw [Nat.bit0_bits m hm, hl]; rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨[], by simp [Nat.one_bits]⟩
      · obtain ⟨l, hl⟩ := bits_snoc m (by omega)
        exact ⟨true :: l, by rw [Nat.bit1_bits m, hl]; rfl⟩
  decreasing_by all_goals omega

@[simp] theorem tgt_ne_inp (c : NC) : tgt c ≠ .inp := by
  cases c with
  | num r s => cases r <;> intro h <;> cases h
  | den r => cases r <;> decide
  | _ => decide
@[simp] theorem inp_ne_tgt (c : NC) : Stk.inp ≠ tgt c := fun h => tgt_ne_inp c h.symm
@[simp] theorem tgt_ne_NB (c : NC) : tgt c ≠ .NB := by
  cases c with
  | num r s => cases r <;> intro h <;> cases h
  | den r => cases r <;> decide
  | _ => decide
@[simp] theorem NB_ne_tgt (c : NC) : Stk.NB ≠ tgt c := fun h => tgt_ne_NB c h.symm

theorem z1_run (c : NC) : ∀ (L : List Bool) (S : Stk → List Sym) (rest : List Sym),
    S .inp = L.map dg ++ Sym.sp :: rest →
    ∃ S', R.Runs (.run (.z1 c) S) (.run (natNext c) S') (L.length + 1) ∧ S' .inp = rest ∧
      S' (tgt c) = pre c ++ L.reverse.flatMap blk ++ S (tgt c) ∧
      S' .NB = L.reverse.flatMap (nbP c) ++ S .NB ∧ Fr [.inp, tgt c, .NB] S S'
  | [], S, rest, h => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .z1 c) (S := S) rfl (by simpa using h) rfl
    refine ⟨S1, h1, by rw [e1]; simp, by rw [e1]; simp, by rw [e1]; simp, ?_⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e1]; simp [Function.update_apply, hk.1, hk.2.1]
  | x :: L, S, rest, h => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .z1 c) (S := S) (x := dg x) (rest := L.map dg ++ Sym.sp :: rest)
      (L := [(tgt c, blk x), (.NB, nbP c x)]) rfl (by simpa using h) (by cases x <;> rfl)
    obtain ⟨S2, h2, a1, a2, a3, a4⟩ := z1_run c L S1 rest (by rw [e1]; simp)
    refine ⟨S2, (h1.trans h2).cast (by simp; ring), a1, ?_, ?_, ?_⟩
    · rw [a2, e1]; simp [Function.update_apply]
    · rw [a3, e1]; simp [Function.update_apply]
    · intro k hk
      rw [a4 k hk]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e1]; simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]

theorem flatMap_blk (l : List Bool) : l.flatMap blk = bs (l.flatMap (fun x => true :: bitC x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih, blk]

/-- A natural number followed by `sep`, parsed into `pre c ++ natC bits` (in order) on `tgt c`. -/
theorem nat_run (c : NC) (v : ℕ) (S : Stk → List Sym) (rest : List Sym)
    (h : S .inp = (ReaderLat4B.encNatS v).map sOf ++ rest) :
    ∃ S', R.Runs (.run (.nb c) S) (.run (natNext c) S') ((ReaderLat4B.encNat v).length + 2) ∧
      S' .inp = rest ∧ S' (tgt c) = pre c ++ bs (natC v.bits) ++ S (tgt c) ∧
      S' .NB = v.bits.flatMap (nbP c) ++ S .NB ∧ Fr [.inp, tgt c, .NB] S S' := by
  have h' : S .inp = (ReaderLat4B.encNat v).map sOf ++ Sym.sp :: rest := by
    rw [h]; simp [ReaderLat4B.encNatS, sOf]
  rw [encNat_map] at h'
  rw [encNat_length]
  obtain ⟨S0, h0, e0⟩ := sn (q := .nb c) (S := S) rfl rfl
  split_ifs at h' ⊢ with hv
  · subst hv
    obtain ⟨S1, h1, e1⟩ := sp (q := .z0 c) (S := S0) (L := []) rfl (by rw [e0]; simpa using h') rfl
    obtain ⟨S2, h2, e2⟩ := sp (q := .z0 c) (S := S1) (x := .sp) (rest := rest) rfl
      (by rw [e1, e0]; simp) rfl
    refine ⟨S2, (h0.trans (h1.trans h2)).cast rfl, ?_, ?_, ?_, ?_⟩
    · rw [e2, e1, e0]; simp [h']
    · rw [e2, e1, e0]; simp [natC, Nat.zero_bits]
    · rw [e2, e1, e0]; simp [Nat.zero_bits]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e2, e1, e0]; simp [Function.update_apply, hk.1, hk.2.1]
  · obtain ⟨l, hl⟩ := bits_snoc v hv
    rw [hl] at h' ⊢
    obtain ⟨S1, h1, e1⟩ := sp (q := .z0 c) (S := S0) (x := .o)
      (rest := (l.reverse).map dg ++ Sym.sp :: rest) (L := [(tgt c, blk true), (.NB, nbP c true)]) rfl
      (by rw [e0]; simpa [dg] using h') rfl
    obtain ⟨S2, h2, a1, a2, a3, a4⟩ := z1_run c l.reverse S1 rest (by rw [e1]; simp)
    refine ⟨S2, (h0.trans (h1.trans h2)).cast (by simp; ring), a1, ?_, ?_, ?_⟩
    · rw [a2, e1, e0]; simp [Function.update_apply, natC, flatMap_blk, blk]
    · rw [a3, e1, e0]; simp [Function.update_apply]
    · intro k hk
      rw [a4 k hk]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e1, e0]; simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]

theorem nat_run' (c : NC) (hc : c ≠ .nN) (v : ℕ) (S : Stk → List Sym) (rest : List Sym)
    (h : S .inp = (ReaderLat4B.encNatS v).map sOf ++ rest) :
    ∃ S', R.Runs (.run (.nb c) S) (.run (natNext c) S') ((ReaderLat4B.encNat v).length + 2) ∧
      S' .inp = rest ∧ S' (tgt c) = pre c ++ bs (natC v.bits) ++ S (tgt c) ∧ Fr [.inp, tgt c] S S' := by
  obtain ⟨S', h1, e1, e2, e3, e4⟩ := nat_run c v S rest h
  refine ⟨S', h1, e1, e2, ?_⟩
  intro k hk
  by_cases hN : k = .NB
  · subst hN; rw [e3]; simp [nbP, hc]
  · exact e4 k (by simp at hk ⊢; tauto)

/-! ## Rationals -/

/-- Sign and numerator of a rational (as Anthropic writes them, with the two leading `true`s). -/
def ratF (x : ℚ) : List Bool := true :: true :: (bitC (decide (x.num < 0)) ++ natC x.num.natAbs.bits)

/-- Denominator. -/
def ratG (x : ℚ) : List Bool := natC x.den.bits

theorem ratC_FG (x : ℚ) : ratC x = ratF x ++ ratG x := by
  simp [ratC, intC, ratF, ratG]

theorem encNat_cons (v : ℕ) : ∃ d l, (ReaderLat4B.encNat v).map sOf = d :: l ∧ (d = .z ∨ d = .o) := by
  rw [encNat_map]
  split_ifs with hv
  · exact ⟨_, _, rfl, Or.inl rfl⟩
  · obtain ⟨l, hl⟩ := bits_snoc v hv
    rw [hl]
    exact ⟨.o, l.reverse.map dg, by simp [dg], Or.inr rfl⟩

def tF (r : RC) : Stk := tgt (.num r false)
def tG (r : RC) : Stk := tgt (.den r)

@[simp] theorem tgt_num (r : RC) (s : Bool) : tgt (.num r s) = tF r := by cases r <;> rfl
@[simp] theorem tgt_den (r : RC) : tgt (.den r) = tG r := rfl
@[simp] theorem tF_ne_inp (r : RC) : tF r ≠ .inp := by cases r <;> decide
@[simp] theorem tG_ne_inp (r : RC) : tG r ≠ .inp := by cases r <;> decide
@[simp] theorem inp_ne_tF (r : RC) : Stk.inp ≠ tF r := by cases r <;> decide
@[simp] theorem inp_ne_tG (r : RC) : Stk.inp ≠ tG r := by cases r <;> decide
@[simp] theorem tF_ne_tG (r : RC) : tF r ≠ tG r := by cases r <;> decide
@[simp] theorem tG_ne_tF (r : RC) : tG r ≠ tF r := by cases r <;> decide

theorem encRat_map (x : ℚ) : (ReaderLat4B.encRat x).map sOf =
    (if x.num < 0 then [Sym.ng] else []) ++ (ReaderLat4B.encNatS x.num.natAbs).map sOf ++
      (ReaderLat4B.encNatS x.den).map sOf := by
  simp only [ReaderLat4B.encRat, ReaderLat4B.encInt, ReaderLat4B.encNatS, List.map_append]
  split_ifs <;> simp [sOf]

theorem encRat_length (x : ℚ) : (ReaderLat4B.encRat x).length =
    (if x.num < 0 then 1 else 0) + (ReaderLat4B.encNat x.num.natAbs).length + (ReaderLat4B.encNat x.den).length
      + 2 := by
  simp only [ReaderLat4B.encRat, ReaderLat4B.encInt, ReaderLat4B.encNatS, List.length_append]
  split_ifs <;> simp <;> ring

/-- A rational, parsed into `ratF` on `tF r` and `ratG` on `tG r` (in order). -/
theorem rat_run (r : RC) (x : ℚ) (S : Stk → List Sym) (rest : List Sym)
    (h : S .inp = (ReaderLat4B.encRat x).map sOf ++ rest) :
    ∃ t ≤ (ReaderLat4B.encRat x).length + 3, ∃ S', R.Runs (.run (.ri r) S) (.run (natNext (.den r)) S') t ∧
      S' .inp = rest ∧ S' (tF r) = bs (ratF x) ++ S (tF r) ∧ S' (tG r) = bs (ratG x) ++ S (tG r) ∧
      Fr [.inp, tF r, tG r] S S' := by
  rw [encRat_map] at h
  -- the first step: the sign
  obtain ⟨S1, h1, e1⟩ : ∃ S1, R.Runs (.run (.ri r) S) (.run (.nb (.num r (decide (x.num < 0)))) S1) 1 ∧
      S1 .inp = (ReaderLat4B.encNatS x.num.natAbs).map sOf ++ ((ReaderLat4B.encNatS x.den).map sOf ++ rest) ∧
      Fr [.inp] S S1 := by
    by_cases hs : x.num < 0
    · simp only [hs, ↓reduceIte, List.singleton_append, List.append_assoc, List.cons_append] at h
      obtain ⟨S1, h1, e1⟩ := sp (q := .ri r) (S := S) (L := []) rfl h rfl
      refine ⟨S1, by simpa [hs] using h1, by rw [e1]; simp, ?_⟩
      intro k hk; simp at hk; rw [e1]; simp [Function.update_apply, hk]
    · simp only [hs, ↓reduceIte, List.nil_append, List.append_assoc] at h
      obtain ⟨d, l, hdl, hd⟩ := encNat_cons x.num.natAbs
      have h' : S .inp = d :: (l ++ (Sym.sp :: ((ReaderLat4B.encNatS x.den).map sOf ++ rest))) := by
        rw [h]; simp [ReaderLat4B.encNatS, hdl, sOf]
      obtain ⟨S1, h1, e1⟩ := sp (q := .ri r) (q' := .nb (.num r false)) (S := S) (L := [(.inp, [d])]) rfl h'
        (by rcases hd with rfl | rfl <;> rfl)
      refine ⟨S1, by simpa [hs] using h1, ?_, ?_⟩
      · rw [e1]; simp [ReaderLat4B.encNatS, hdl, sOf]
      · intro k hk; simp at hk; rw [e1]; simp [Function.update_apply, hk]
  obtain ⟨S2, h2, a1, a2, a3⟩ := nat_run' (.num r (decide (x.num < 0))) (by simp) x.num.natAbs S1 _ e1.1
  obtain ⟨S3, h3, b1, b2, b3⟩ := nat_run' (.den r) (by simp) x.den S2 rest a1
  simp only [tgt_num, tgt_den, pre, List.nil_append] at a2 a3 b2 b3
  refine ⟨_, ?_, S3, h1.trans (h2.trans h3), b1, ?_, ?_, ?_⟩
  · rw [encRat_length]; split_ifs <;> omega
  · rw [b3 (tF r) (by simp), a2]
    rw [e1.2 (tF r) (by simp)]
    simp [ratF]
  · rw [b2, a3 (tG r) (by simp)]
    rw [e1.2 (tG r) (by simp)]
    simp [ratG]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [b3 k (by simp [hk.1, hk.2.2]), a3 k (by simp [hk.1, hk.2.1]), e1.2 k (by simp [hk.1])]

/-! ## Flushes -/

@[simp] theorem src_ne_O (j : FJ) : src j ≠ .O := by cases j <;> decide

theorem fl_run (j : FJ) (S : Stk → List Sym) :
    ∃ S', R.Runs (.run (.fl j) S) (.run (flNext j) S') ((S (src j)).length + 1) ∧ S' (src j) = [] ∧
      S' .O = (S (src j)).reverse ++ S .O ∧ Fr [src j, .O] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop1 (M := R) (q := .fl j) (k := src j) (k2 := .O) rfl (by simp)
    (fun y => [y]) (S (src j)) (fun _ _ => rfl) S [] (by simp))
  obtain ⟨S2, h2, e2⟩ := se (q := .fl j) (S := S1) rfl (by rw [e1]; simp [Function.update_apply]) rfl
  refine ⟨S2, h1.trans h2, ?_, ?_, ?_⟩
  · rw [e2, e1]; simp [Function.update_apply]
  · rw [e2, e1]; simp [flatMap_single]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e2, e1]; simp [Function.update_apply, hk.1, hk.2]

end InpB
end Machine4
