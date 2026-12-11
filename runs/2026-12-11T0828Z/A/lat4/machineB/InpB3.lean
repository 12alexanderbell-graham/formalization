import Machine4.InpB2

/-!
# Writer IB, part 3: the header, `a2`, `d0`, `n` in unary, the counters (run 2026-12-11T0828Z)
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

/-! ## The header -/

/-- Anthropic's header `(n, q, k, m, p, ·)` without `a2`, in order. -/
def hdrB (n q k m p : ℕ) : List Bool :=
  [true, true] ++ natC n.bits ++ true :: natC q.bits ++ true :: natC k.bits ++ true :: natC m.bits ++
    true :: natC p.bits

theorem flatMap_nbP (l : List Bool) : l.flatMap (nbP .nN) = bs l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [nbP, ih]

theorem hdr_parse (n k m p q : ℕ) (S : Stk → List Sym) (rest : List Sym)
    (h : S .inp = (ReaderLat4B.encNatS n ++ ReaderLat4B.encNatS k ++ ReaderLat4B.encNatS m ++
      ReaderLat4B.encNatS p ++ ReaderLat4B.encNatS q).map sOf ++ rest)
    (hNB : S .NB = []) (hn : S .Hn = []) (hk : S .Hk = []) (hm : S .Hm = []) (hp : S .Hp = [])
    (hq : S .Hq = []) :
    ∃ S', R.Runs (.run (.nb .nN) S) (.run (.fl .hN) S')
        ((ReaderLat4B.encNat n).length + (ReaderLat4B.encNat k).length + (ReaderLat4B.encNat m).length +
          (ReaderLat4B.encNat p).length + (ReaderLat4B.encNat q).length + 10) ∧
      S' .inp = rest ∧ S' .NB = bs n.bits ∧ S' .Hn = bs ([true, true] ++ natC n.bits) ∧
      S' .Hk = bs (true :: natC k.bits) ∧ S' .Hm = bs (true :: natC m.bits) ∧
      S' .Hp = bs (true :: natC p.bits) ∧ S' .Hq = bs (true :: natC q.bits) ∧
      Fr [.inp, .NB, .Hn, .Hk, .Hm, .Hp, .Hq] S S' := by
  obtain ⟨S1, h1, a1, a2, a3, a4⟩ := nat_run .nN n S
    ((ReaderLat4B.encNatS k ++ ReaderLat4B.encNatS m ++ ReaderLat4B.encNatS p ++ ReaderLat4B.encNatS q).map sOf
      ++ rest) (by rw [h]; simp)
  obtain ⟨S2, h2, b1, b2, b3⟩ := nat_run' .nK (by decide) k S1
    ((ReaderLat4B.encNatS m ++ ReaderLat4B.encNatS p ++ ReaderLat4B.encNatS q).map sOf ++ rest)
    (by rw [a1]; simp)
  obtain ⟨S3, h3, c1, c2, c3⟩ := nat_run' .nM (by decide) m S2
    ((ReaderLat4B.encNatS p ++ ReaderLat4B.encNatS q).map sOf ++ rest) (by rw [b1]; simp)
  obtain ⟨S4, h4, d1, d2, d3⟩ := nat_run' .nP (by decide) p S3
    ((ReaderLat4B.encNatS q).map sOf ++ rest) (by rw [c1]; simp)
  obtain ⟨S5, h5, f1, f2, f3⟩ := nat_run' .nQ (by decide) q S4 rest d1
  simp only [tgt, pre] at a2 a3 a4 b2 b3 c2 c3 d2 d3 f2 f3
  refine ⟨S5, (h1.trans (h2.trans (h3.trans (h4.trans h5)))).cast (by ring), f1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f3 _ (by simp), d3 _ (by simp), c3 _ (by simp), b3 _ (by simp), a3, flatMap_nbP, hNB]; simp
  · rw [f3 _ (by simp), d3 _ (by simp), c3 _ (by simp), b3 _ (by simp), a2, hn]; simp
  · rw [f3 _ (by simp), d3 _ (by simp), c3 _ (by simp), b2, a4 _ (by simp), hk]; simp
  · rw [f3 _ (by simp), d3 _ (by simp), c2, b3 _ (by simp), a4 _ (by simp), hm]; simp
  · rw [f3 _ (by simp), d2, c3 _ (by simp), b3 _ (by simp), a4 _ (by simp), hp]; simp
  · rw [f2, d3 _ (by simp), c3 _ (by simp), b3 _ (by simp), a4 _ (by simp), hq]; simp
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hj
    rw [f3 j (by simp [j1, j7]), d3 j (by simp [j1, j6]), c3 j (by simp [j1, j5]), b3 j (by simp [j1, j4]),
      a4 j (by simp [j1, j2, j3])]

theorem hdr_flush (S : Stk → List Sym) :
    ∃ S', R.Runs (.run (.fl .hN) S) (.run (.ri .ra) S')
        ((S .Hn).length + (S .Hq).length + (S .Hk).length + (S .Hm).length + (S .Hp).length + 5) ∧
      S' .O = (S .Hn ++ S .Hq ++ S .Hk ++ S .Hm ++ S .Hp).reverse ++ S .O ∧
      S' .Hn = [] ∧ S' .Hk = [] ∧ S' .Hm = [] ∧ S' .Hp = [] ∧ S' .Hq = [] ∧
      Fr [.O, .Hn, .Hk, .Hm, .Hp, .Hq] S S' := by
  obtain ⟨S1, h1, a1, a2, a3⟩ := fl_run .hN S
  obtain ⟨S2, h2, b1, b2, b3⟩ := fl_run .hQ S1
  obtain ⟨S3, h3, c1, c2, c3⟩ := fl_run .hK S2
  obtain ⟨S4, h4, d1, d2, d3⟩ := fl_run .hM S3
  obtain ⟨S5, h5, f1, f2, f3⟩ := fl_run .hP S4
  simp only [src] at a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 f1 f2 f3 h1 h2 h3 h4 h5
  have q1 : S1 .Hq = S .Hq := a3 _ (by simp)
  have k2 : S2 .Hk = S .Hk := by rw [b3 _ (by simp), a3 _ (by simp)]
  have m3 : S3 .Hm = S .Hm := by rw [c3 _ (by simp), b3 _ (by simp), a3 _ (by simp)]
  have p4 : S4 .Hp = S .Hp := by rw [d3 _ (by simp), c3 _ (by simp), b3 _ (by simp), a3 _ (by simp)]
  refine ⟨S5, (h1.trans (h2.trans (h3.trans (h4.trans h5)))).cast ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q1, k2, m3, p4]; ring
  · rw [f2, d2, c2, b2, a2, q1, k2, m3, p4]; simp
  · rw [f3 _ (by simp), d3 _ (by simp), c3 _ (by simp), b3 _ (by simp), a1]
  · rw [f3 _ (by simp), d3 _ (by simp), c1]
  · rw [f3 _ (by simp), d1]
  · rw [f1]
  · rw [f3 _ (by simp), d3 _ (by simp), c3 _ (by simp), b1]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hj
    rw [f3 j (by simp [j1, j5]), d3 j (by simp [j1, j4]), c3 j (by simp [j1, j3]), b3 j (by simp [j1, j6]),
      a3 j (by simp [j1, j2])]

/-! ## A rational onto `O` -/

theorem rat_out (r : RC) (j1 j2 : FJ) (e1 : natNext (.den r) = .fl j1) (e2 : flNext j1 = .fl j2)
    (s1 : src j1 = tF r) (s2 : src j2 = tG r) (x : ℚ) (S : Stk → List Sym) (rest : List Sym)
    (h : S .inp = (ReaderLat4B.encRat x).map sOf ++ rest) (hF : S (tF r) = []) (hG : S (tG r) = []) :
    ∃ t ≤ (ReaderLat4B.encRat x).length + (ratC x).length + 5, ∃ S',
      R.Runs (.run (.ri r) S) (.run (flNext j2) S') t ∧ S' .inp = rest ∧ S' (tF r) = [] ∧ S' (tG r) = [] ∧
      S' .O = (bs (ratC x)).reverse ++ S .O ∧ Fr [.inp, tF r, tG r, .O] S S' := by
  have hO1 : tF r ≠ .O := by rw [← s1]; exact src_ne_O j1
  have hO2 : tG r ≠ .O := by rw [← s2]; exact src_ne_O j2
  obtain ⟨t1, ht1, S1, h1, a1, a2, a3, a4⟩ := rat_run r x S rest h
  rw [e1] at h1
  obtain ⟨S2, h2, b1, b2, b3⟩ := fl_run j1 S1
  rw [e2] at h2
  obtain ⟨S3, h3, c1, c2, c3⟩ := fl_run j2 S2
  rw [s1] at b1 b2 b3 h2
  rw [s2] at c1 c2 c3 h3
  have g2 : S2 (tG r) = bs (ratG x) := by rw [b3 _ (by simp [hO2]), a3, hG]; simp
  refine ⟨_, ?_, S3, h1.trans (h2.trans h3), ?_, ?_, c1, ?_, ?_⟩
  · rw [a2, g2, hF, ratC_FG]; simp; omega
  · rw [c3 _ (by simp), b3 _ (by simp), a1]
  · rw [c3 _ (by simp [hO1]), b1]
  · rw [c2, g2, b2, a2, a4 _ (by simp [Ne.symm hO1, Ne.symm hO2]), hF, ratC_FG]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨k1, k2, k3, k4⟩ := hk
    rw [c3 k (by simp [k3, k4]), b3 k (by simp [k2, k4]), a4 k (by simp [k1, k2, k3])]

/-! ## Binary to unary -/

/-- The value of an MSB-first bit list read onto `v`. -/
def fv (v : ℕ) (l : List Bool) : ℕ := l.foldl (fun v x => 2 * v + x.toNat) v

theorem fv_ge : ∀ (l : List Bool) (v : ℕ), v ≤ fv v l
  | [], v => le_rfl
  | x :: l, v => by
    have := fv_ge l (2 * v + x.toNat)
    show v ≤ fv (2 * v + x.toNat) l
    omega

theorem fv_rev : ∀ l : List Bool, fv 0 l.reverse = val l
  | [] => rfl
  | x :: l => by
    have ih := fv_rev l
    unfold fv at ih ⊢
    rw [List.reverse_cons, List.foldl_append, ih]
    simp [val]; ring

theorem rep_bool (v : ℕ) (x : Bool) :
    List.replicate (2 * v) Sym.t ++ (if x = true then [Sym.t] else []) = rep (2 * v + x.toNat) := by
  cases x
  · simp
  · simp [List.replicate_succ']

theorem rep_flatMap2 (v : ℕ) :
    (List.replicate v Sym.t).flatMap (fun _ => [Sym.t, Sym.t]) = List.replicate (2 * v) Sym.t := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (v + 1) = 2 + 2 * v by ring,
      List.replicate_add]
    rfl

theorem conv_bit (x : Bool) (v : ℕ) (S : Stk → List Sym) (R' : List Sym) (hNB : S .NB2 = Sym.b x :: R')
    (hU : S .U = rep v) (hU2 : S .U2 = []) :
    ∃ S', R.Runs (.run .cv S) (.run .cv S') (3 * v + x.toNat + 3) ∧ S' .NB2 = R' ∧
      S' .U = rep (2 * v + x.toNat) ∧ S' .U2 = [] ∧ Fr [.NB2, .U, .U2] S S' := by
  obtain ⟨S1, h1, e1⟩ := sp (q := .cv) rfl hNB rfl
  obtain ⟨S2, h2, e2⟩ := Runs.ex (loop1 (M := R) (q := .dbl) (k := .U) (k2 := .U2) rfl (by decide)
    (fun _ => [Sym.t, Sym.t]) (rep v) (fun y hy => by rw [mem_rep hy]; rfl) S1 []
    (by rw [e1]; simp [hU]))
  obtain ⟨S3, h3, e3⟩ := se (q := .dbl) (S := S2) rfl (by rw [e2]; simp) rfl
  obtain ⟨S4, h4, e4⟩ := Runs.ex (loop1 (M := R) (q := .bk) (k := .U2) (k2 := .U) rfl (by decide)
    (fun y => [y]) (rep (2 * v + x.toNat)) (fun y hy => by rw [mem_rep hy]; rfl) S3 []
    (by rw [e3, e2, e1]; simp [hU2, rep_flatMap2, rep_bool]))
  obtain ⟨S5, h5, e5⟩ := se (q := .bk) (S := S4) rfl (by rw [e4]; simp) rfl
  refine ⟨S5, (h1.trans (h2.trans (h3.trans (h4.trans h5)))).cast (by simp; ring), ?_, ?_, ?_, ?_⟩
  · rw [e5, e4, e3, e2, e1]; simp
  · rw [e5, e4, e3, e2, e1]; simp [flatMap_single]
  · rw [e5, e4]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e5, e4, e3, e2, e1]
    simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]

theorem conv_loop : ∀ (L : List Bool) (v : ℕ) (S : Stk → List Sym) (R' : List Sym),
    S .NB2 = bs L ++ R' → S .U = rep v → S .U2 = [] →
    ∃ t ≤ L.length * (3 * fv v L + 4), ∃ S', R.Runs (.run .cv S) (.run .cv S') t ∧ S' .NB2 = R' ∧
      S' .U = rep (fv v L) ∧ S' .U2 = [] ∧ Fr [.NB2, .U, .U2] S S'
  | [], v, S, R', hNB, hU, hU2 => ⟨0, by simp, S, Runs.refl _ _, by simpa using hNB, hU, hU2, Fr.refl _ _⟩
  | x :: L, v, S, R', hNB, hU, hU2 => by
    obtain ⟨S1, h1, a1, a2, a3, a4⟩ := conv_bit x v S (bs L ++ R') (by simpa using hNB) hU hU2
    obtain ⟨t, ht, S2, h2, b1, b2, b3, b4⟩ := conv_loop L (2 * v + x.toNat) S1 R' a1 a2 a3
    refine ⟨_, ?_, S2, h1.trans h2, b1, b2, b3, a4.trans b4⟩
    have hf : fv v (x :: L) = fv (2 * v + x.toNat) L := rfl
    have hg := fv_ge L (2 * v + x.toNat)
    have hx : x.toNat ≤ 1 := Bool.toNat_le x
    rw [hf, List.length_cons]
    nlinarith

/-- Reverse the bits of `n` onto `NB2`, then `n` in unary on `U`; then the `true` before the matrix. -/
theorem unary_run (n : ℕ) (S : Stk → List Sym) (hNB : S .NB = bs n.bits) (hNB2 : S .NB2 = [])
    (hU : S .U = []) (hU2 : S .U2 = []) :
    ∃ t ≤ n.bits.length * (3 * n + 5) + 2, ∃ S', R.Runs (.run .rv S) (.run .row S') t ∧
      S' .U = rep n ∧ S' .U2 = [] ∧ S' .O = Sym.b true :: S .O ∧ Fr [.NB, .NB2, .U, .U2, .O] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop1 (M := R) (q := .rv) (k := .NB) (k2 := .NB2) rfl (by decide)
    (fun y => [y]) (bs n.bits) (fun _ _ => rfl) S [] (by simp [hNB]))
  obtain ⟨S2, h2, e2⟩ := se (q := .rv) (S := S1) rfl (by rw [e1]; simp) rfl
  obtain ⟨t, ht, S3, h3, a1, a2, a3, a4⟩ := conv_loop n.bits.reverse 0 S2 []
    (by rw [e2, e1]; simp [hNB2, flatMap_single]) (by rw [e2, e1]; simp [hU]) (by rw [e2, e1]; simp [hU2])
  obtain ⟨S4, h4, e4⟩ := se (q := .cv) (S := S3) rfl a1 rfl
  rw [fv_rev, val_bits] at ht a2
  refine ⟨_, ?_, S4, h1.trans (h2.trans (h3.trans h4)), ?_, ?_, ?_, ?_⟩
  · simp only [List.length_reverse, List.length_map] at ht ⊢
    have : n.bits.length * (3 * n + 4) + n.bits.length = n.bits.length * (3 * n + 5) := by ring
    omega
  · rw [e4]; simpa using a2
  · rw [e4]; simpa using a3
  · rw [e4]; simp; rw [a4 _ (by simp), e2, e1]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e4]; simp only [pushAll_cons, pushAll_nil, Function.update_apply, hk.2.2.2.2, ite_false]
    rw [a4 k (by simp [hk.2.1, hk.2.2.1, hk.2.2.2.1]), e2, e1]
    simp [Function.update_apply, hk.1, hk.2.1]

/-! ## Counters -/

def afterRs : Bool → St
  | true => .ri .re
  | false => .ent

def afterInc : Bool → St
  | true => .ent
  | false => .row

@[simp] theorem cnt_ne_O (w : Bool) : cnt w ≠ .O := by cases w <;> decide
@[simp] theorem O_ne_cnt (w : Bool) : Stk.O ≠ cnt w := by cases w <;> decide
@[simp] theorem cnt_ne_T (w : Bool) : cnt w ≠ .T := by cases w <;> decide
@[simp] theorem T_ne_cnt (w : Bool) : Stk.T ≠ cnt w := by cases w <;> decide

theorem fW_flat (l : List Bool) :
    (bs l).reverse.flatMap fW = (bs (l.flatMap (fun x => true :: bitC x))).reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.reverse_cons, List.flatMap_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.reverse_append]
    simp [fW, blk]

/-- Write the code of the counter `cnt w` on `O` (the counter is restored). -/
theorem wr_run (w : Bool) (j : ℕ) (S : Stk → List Sym) (hC : S (cnt w) = bs j.bits) (hT : S .T = []) :
    ∃ S', R.Runs (.run (.wr w) S) (.run (afterRs w) S') (2 * j.bits.length + 2) ∧
      S' (cnt w) = bs j.bits ∧ S' .T = [] ∧ S' .O = (bs (natC j.bits)).reverse ++ S .O ∧
      Fr [cnt w, .T, .O] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop2 (M := R) (q := .wr w) (k := cnt w) (k2 := .O) (k3 := .T) rfl
    (by simp) (by simp) (by decide) fW (fun y => [y]) (bs j.bits) (fun y _ => rfl) S [] (by simp [hC]))
  obtain ⟨S2, h2, e2⟩ := se (q := .wr w) (S := S1) rfl (by rw [e1]; simp) rfl
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .rs w) (k := .T) (k2 := cnt w) rfl (by simp)
    (fun y => [y]) (bs j.bits).reverse (fun y _ => rfl) S2 [] (by rw [e2, e1]; simp [hT, flatMap_single]))
  obtain ⟨S4, h4, e4⟩ := se (q := .rs w) (q' := afterRs w) (S := S3) (L := []) rfl (by rw [e3]; simp)
    (by cases w <;> rfl)
  refine ⟨S4, (h1.trans (h2.trans (h3.trans h4))).cast (by simp; ring), ?_, ?_, ?_, ?_⟩
  · rw [e4, e3, e2, e1]; simp [flatMap_single]
  · rw [e4, e3]; simp
  · rw [e4, e3, e2, e1]; simp [fW_flat, natC]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e4, e3, e2, e1]
    simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]

theorem inc2_run (w : Bool) (a : ℕ) (S : Stk → List Sym) (hT : S .T = bs (List.replicate a false)) :
    ∃ S', R.Runs (.run (.inc2 w) S) (.run (afterInc w) S') (a + 1) ∧
      S' (cnt w) = bs (List.replicate a false) ++ S (cnt w) ∧ S' .T = [] ∧ Fr [cnt w, .T] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop1 (M := R) (q := .inc2 w) (k := .T) (k2 := cnt w) rfl (by simp)
    (fun y => [y]) (bs (List.replicate a false)) (fun y _ => rfl) S [] (by simp [hT]))
  obtain ⟨S2, h2, e2⟩ := se (q := .inc2 w) (q' := afterInc w) (S := S1) (L := []) rfl (by rw [e1]; simp)
    (by cases w <;> rfl)
  refine ⟨S2, (h1.trans h2).cast (by simp), ?_, ?_, ?_⟩
  · rw [e2, e1]; simp [flatMap_single, List.reverse_replicate]
  · rw [e2, e1]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e2, e1]
    simp [Function.update_apply, hk.1, hk.2]

/-- Increment the counter `cnt w`. -/
theorem inc_run (w : Bool) : ∀ (l : List Bool) (a : ℕ) (S : Stk → List Sym),
    S (cnt w) = bs l → S .T = bs (List.replicate a false) →
    ∃ t ≤ 2 * l.length + a + 2, ∃ S', R.Runs (.run (.inc w) S) (.run (afterInc w) S') t ∧
      S' (cnt w) = bs (List.replicate a false ++ incL l) ∧ S' .T = [] ∧ Fr [cnt w, .T] S S'
  | [], a, S, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := se (q := .inc w) (S := S) rfl hC rfl
    obtain ⟨S2, h2, f1, f2, f3⟩ := inc2_run w a S1 (by rw [e1]; simp [hT])
    refine ⟨_, by simp; omega, S2, h1.trans h2, ?_, f2, ?_⟩
    · rw [f1, e1]; simp [hC, incL]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [f3 k (by simp [hk.1, hk.2]), e1]
      simp [Function.update_apply, hk.1]
  | false :: l, a, S, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .inc w) (S := S) rfl (by simpa using hC) rfl
    obtain ⟨S2, h2, f1, f2, f3⟩ := inc2_run w a S1 (by rw [e1]; simp [hT])
    refine ⟨_, by simp; omega, S2, h1.trans h2, ?_, f2, ?_⟩
    · rw [f1, e1]; simp [incL]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [f3 k (by simp [hk.1, hk.2]), e1]
      simp [Function.update_apply, hk.1]
  | true :: l, a, S, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .inc w) (S := S) rfl (by simpa using hC) rfl
    obtain ⟨t, ht, S2, h2, f1, f2, f3⟩ := inc_run w l (a + 1) S1 (by rw [e1]; simp)
      (by rw [e1]; simp [hT, List.replicate_succ])
    refine ⟨_, by simp; omega, S2, h1.trans h2, ?_, f2, ?_⟩
    · rw [f1]; simp [incL, List.replicate_succ']
    · intro k hk
      rw [f3 k hk, e1]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [Function.update_apply, hk.1, hk.2]

/-- Increment a counter holding `j`. -/
theorem inc_run' (w : Bool) (j : ℕ) (S : Stk → List Sym) (hC : S (cnt w) = bs j.bits) (hT : S .T = []) :
    ∃ t ≤ 2 * j + 2, ∃ S', R.Runs (.run (.inc w) S) (.run (afterInc w) S') t ∧
      S' (cnt w) = bs (j + 1).bits ∧ S' .T = [] ∧ Fr [cnt w, .T] S S' := by
  obtain ⟨t, ht, S', h, e1, e2, e3⟩ := inc_run w j.bits 0 S hC (by simpa using hT)
  have := bits_length_le j
  exact ⟨t, by omega, S', h, by rw [e1]; simp [incL_bits], e2, e3⟩

end InpB
end Machine4
