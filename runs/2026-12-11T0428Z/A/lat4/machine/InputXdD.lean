import Machine4.InputXdC

/-!
# Writer G, part D: `n` in unary, the basis rows, `d`, and the whole parsing phase (run 2026-12-11T0428Z)
-/

noncomputable section

namespace Machine4
namespace InXd

open ReaderLat4A Spec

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

theorem conv_bit (x : Bool) (v : ℕ) (S : Stk → List Sym) (R' : List Sym) (hNB : S .NB = Sym.b x :: R')
    (hU : S .U = rep v) (hU2 : S .U2 = []) :
    ∃ S', R.Runs (.run .cv S) (.run .cv S') (3 * v + x.toNat + 3) ∧ S' .NB = R' ∧
      S' .U = rep (2 * v + x.toNat) ∧ S' .U2 = [] ∧ Fr [.NB, .U, .U2] S S' := by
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
    S .NB = bs L ++ R' → S .U = rep v → S .U2 = [] →
    ∃ t ≤ L.length * (3 * fv v L + 4), ∃ S', R.Runs (.run .cv S) (.run .cv S') t ∧ S' .NB = R' ∧
      S' .U = rep (fv v L) ∧ S' .U2 = [] ∧ Fr [.NB, .U, .U2] S S'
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

theorem conv_all (n : ℕ) (S : Stk → List Sym) (hNB : S .NB = (bs n.bits).reverse) (hU : S .U = [])
    (hU2 : S .U2 = []) :
    ∃ t ≤ n.bits.length * (3 * n + 4) + 1, ∃ S', R.Runs (.run .cv S) (.run .cpA S') t ∧
      S' .U = rep n ∧ S' .U2 = [] ∧ Fr [.NB, .U, .U2] S S' := by
  obtain ⟨t, ht, S1, h1, a1, a2, a3, a4⟩ := conv_loop n.bits.reverse 0 S [] (by simp [hNB]) (by simp [hU]) hU2
  obtain ⟨S2, h2, e2⟩ := se (q := .cv) (S := S1) rfl a1 rfl
  rw [fv_rev, val_bits] at ht a2
  refine ⟨t + 1, by simpa using ht, S2, h1.trans h2, by rw [e2]; simpa using a2, by rw [e2]; simpa using a3, ?_⟩
  intro k hk; rw [e2]; simpa using a4 k hk

/-! ## Copy `n` to `V` -/

theorem cp_run (n : ℕ) (S : Stk → List Sym) (hU : S .U = rep n) (hU2 : S .U2 = []) (hV : S .V = []) :
    ∃ S', R.Runs (.run .cpA S) (.run .row S') (2 * n + 2) ∧ S' .U = rep n ∧ S' .U2 = [] ∧
      S' .V = rep n ∧ Fr [.U, .U2, .V] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop2 (M := R) (q := .cpA) (k := .U) (k2 := .U2) (k3 := .V) rfl
    (by decide) (by decide) (by decide) (fun y => [y]) (fun y => [y]) (rep n)
    (fun y hy => by rw [mem_rep hy]; rfl) S [] (by simp [hU]))
  obtain ⟨S2, h2, e2⟩ := se (q := .cpA) (S := S1) rfl (by rw [e1]; simp) rfl
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .cpB) (k := .U2) (k2 := .U) rfl (by decide)
    (fun y => [y]) (rep n) (fun y hy => by rw [mem_rep hy]; rfl) S2 []
    (by rw [e2, e1]; simp [hU2, flatMap_single]))
  obtain ⟨S4, h4, e4⟩ := se (q := .cpB) (S := S3) rfl (by rw [e3]; simp) rfl
  refine ⟨S4, (h1.trans (h2.trans (h3.trans h4))).cast (by simp; ring), ?_, ?_, ?_, ?_⟩
  · rw [e4, e3, e2, e1]; simp [flatMap_single]
  · rw [e4, e3]; simp
  · rw [e4, e3, e2, e1]; simp [flatMap_single, hV]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e4, e3, e2, e1]
    simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]

/-! ## The basis -/

/-- An entry as written on `X`/`Y`. -/
def entQ (e : ℚ) : List Sym := bs (ratC e) ++ [Sym.eE]

theorem ent_loop : ∀ (es : List ℚ) (S : Stk → List Sym) (c : ℕ) (rest : List Sym),
    S .U = rep es.length → S .U2 = rep c → S .inp = bs (es.flatMap encRat) ++ rest →
    ∃ S', R.Runs (.run .ent S) (.run .row S') ((es.flatMap encRat).length + 2 * es.length + c + 2) ∧
      S' .inp = rest ∧ S' .U = rep (es.length + c) ∧ S' .U2 = [] ∧
      S' .X = (es.flatMap entQ ++ [Sym.eR]).reverse ++ S .X ∧ Fr [.inp, .U, .U2, .X] S S'
  | [], S, c, rest, hU, hU2, hinp => by
    obtain ⟨S1, h1, e1⟩ := se (q := .ent) (S := S) rfl (by simpa using hU) rfl
    obtain ⟨S2, h2, e2⟩ := Runs.ex (loop1 (M := R) (q := .rst) (k := .U2) (k2 := .U) rfl (by decide)
      (fun y => [y]) (rep c) (fun y hy => by rw [mem_rep hy]; rfl) S1 [] (by rw [e1]; simp [hU2]))
    obtain ⟨S3, h3, e3⟩ := se (q := .rst) (S := S2) rfl (by rw [e2]; simp) rfl
    refine ⟨S3, (h1.trans (h2.trans h3)).cast (by simp; ring), ?_, ?_, ?_, ?_, ?_⟩
    · rw [e3, e2, e1]; simpa using hinp
    · rw [e3, e2, e1]; simp [flatMap_single, hU]
    · rw [e3, e2]; simp
    · rw [e3, e2, e1]; simp
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e3, e2, e1]
      simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]
  | e :: es, S, c, rest, hU, hU2, hinp => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .ent) (S := S) rfl (by simpa [List.replicate_succ] using hU) rfl
    obtain ⟨S2, h2, a1, a2, a3⟩ := rat_run .re e S1 (bs (es.flatMap encRat) ++ rest)
      (by rw [e1]; simpa using hinp)
    obtain ⟨S3, h3, b1, b2, b3, b4, b5⟩ := ent_loop es S2 (c + 1) rest
      (by rw [a3 _ (by simp [rtgt]), e1]; simp)
      (by rw [a3 _ (by simp [rtgt]), e1]; simp [hU2, List.replicate_succ]) a1
    refine ⟨S3, (h1.trans (h2.trans h3)).cast ?_, b1, ?_, b3, ?_, ?_⟩
    · simp; ring
    · rw [b2]; simp; ring
    · rw [b4]; simp only [rtgt] at a2; rw [a2, e1]; simp [entQ, den, endL]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [b5 k (by simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]), a3 k (by simp [rtgt, hk.1, hk.2.2.2]), e1]
      simp [Function.update_apply, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

theorem row_loop (n : ℕ) : ∀ (rows : List (List ℚ)), (∀ r ∈ rows, r.length = n) →
    ∀ (S : Stk → List Sym) (rest : List Sym),
    S .V = rep rows.length → S .U = rep n → S .U2 = [] →
    S .inp = bs (rows.flatMap (fun r => r.flatMap encRat)) ++ rest →
    ∃ S', R.Runs (.run .row S) (.run (.ia .rd) S')
        ((rows.flatMap (fun r => r.flatMap encRat)).length + rows.length * (2 * n + 3) + 1) ∧
      S' .inp = rest ∧ S' .U = rep n ∧ S' .U2 = [] ∧
      S' .X = (rows.flatMap (fun r => r.flatMap entQ ++ [Sym.eR])).reverse ++ S .X ∧
      Fr [.inp, .V, .U, .U2, .X] S S'
  | [], _, S, rest, hV, hU, hU2, hinp => by
    obtain ⟨S1, h1, e1⟩ := se (q := .row) (S := S) rfl (by simpa using hV) rfl
    refine ⟨S1, h1.cast (by simp), ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; simpa using hinp
    · rw [e1]; simpa using hU
    · rw [e1]; simpa using hU2
    · rw [e1]; simp
    · intro k _; rw [e1]; simp
  | r :: rows, hr, S, rest, hV, hU, hU2, hinp => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .row) (S := S) rfl (by simpa [List.replicate_succ] using hV) rfl
    have hrn : r.length = n := hr r (by simp)
    obtain ⟨S2, h2, a1, a2, a3, a4, a5⟩ := ent_loop r S1 0 (bs (rows.flatMap (fun r => r.flatMap encRat)) ++ rest)
      (by rw [e1]; simp [hU, hrn]) (by rw [e1]; simp [hU2]) (by rw [e1]; simpa using hinp)
    obtain ⟨S3, h3, b1, b2, b3, b4, b5⟩ := row_loop n rows (fun r' h => hr r' (by simp [h])) S2 rest
      (by rw [a5 _ (by simp), e1]; simp) (by rw [a2, hrn]; simp) a3 a1
    refine ⟨S3, (h1.trans (h2.trans h3)).cast ?_, b1, b2, b3, ?_, ?_⟩
    · simp [hrn]; ring
    · rw [b4, a4, e1]; simp
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [b5 k (by simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2]),
        a5 k (by simp [hk.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2]), e1]
      simp [Function.update_apply, hk.2.1]

/-! ## Move `X` to `Y` -/

theorem rev_run (S : Stk → List Sym) :
    ∃ S', R.Runs (.run .revX S) (.run .colS S') ((S .X).length + 1) ∧ S' .Y = (S .X).reverse ++ S .Y ∧
      Fr [.X, .Y] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop1 (M := R) (q := .revX) (k := .X) (k2 := .Y) rfl (by decide)
    (fun y => [y]) (S .X) (fun y _ => rfl) S [] (by simp))
  obtain ⟨S2, h2, e2⟩ := se (q := .revX) (S := S1) rfl (by rw [e1]; simp) rfl
  refine ⟨S2, h1.trans h2, ?_, ?_⟩
  · rw [e2, e1]; simp [flatMap_single]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e2, e1]
    simp [Function.update_apply, hk.1, hk.2]

/-! ## The whole parsing phase -/

/-- The rows of reader A's basis. -/
def rowsQ {n : ℕ} (B : Fin n → Fin n → ℚ) : List (List ℚ) := List.ofFn fun j => List.ofFn fun i => B j i

/-- The codes of the entries, row by row. -/
def rowsC {n : ℕ} (B : Fin n → Fin n → ℚ) : List (List (List Bool)) := (rowsQ B).map (List.map ratC)

/-- Rows on a stack: each entry is its code then `eE`, each row ends with `eR`. -/
def encY (rows : List (List (List Bool))) : List Sym :=
  rows.flatMap (fun r => r.flatMap (fun e => bs e ++ [Sym.eE]) ++ [Sym.eR])

theorem encBasis_eq {n : ℕ} (B : Fin n → Fin n → ℚ) :
    encBasis B = (rowsQ B).flatMap (fun r => r.flatMap encRat) := by
  simp [encBasis, encVec, rowsQ, List.flatMap_def, List.map_ofFn, Function.comp_def]

theorem rowsQ_len {n : ℕ} (B : Fin n → Fin n → ℚ) : ∀ r ∈ rowsQ B, r.length = n := by
  intro r hr
  simp only [rowsQ, List.mem_ofFn] at hr
  obtain ⟨j, rfl⟩ := hr
  simp

theorem rowsQ_length {n : ℕ} (B : Fin n → Fin n → ℚ) : (rowsQ B).length = n := by simp [rowsQ]

theorem encY_rowsC {n : ℕ} (B : Fin n → Fin n → ℚ) :
    encY (rowsC B) = (rowsQ B).flatMap (fun r => r.flatMap entQ ++ [Sym.eR]) := by
  simp [encY, rowsC, List.flatMap_map]; rfl

theorem thmInput_eq (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ) :
    thmInput n q k m p a2 B d0 =
      (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2) ++ (encBasis B ++ encRat d0) := by
  simp [thmInput]

theorem parse_run (n q k m p : ℕ) (a2 : ℚ) (B : Fin n → Fin n → ℚ) (d0 : ℚ) (S : Stk → List Sym)
    (hS : S .inp = bs (thmInput n q k m p a2 B d0)) (hO : S .O = []) (hNB : S .NB = []) (hU : S .U = [])
    (hU2 : S .U2 = []) (hV : S .V = []) (hX : S .X = []) (hY : S .Y = []) (hD : S .D = []) :
    ∃ t ≤ (thmInput n q k m p a2 B d0).length + n.bits.length * (3 * n + 4) + 2 * n + n * (2 * n + 3) +
        (encY (rowsC B)).length + 6,
      ∃ S', R.Runs (.run .st0 S) (.run .colS S') t ∧ S' .Y = encY (rowsC B) ∧
        S' .O = (bs (hdrL n q k m p a2)).reverse ∧ S' .D = (bs (ratC d0)).reverse ∧
        Fr [.inp, .O, .NB, .U, .U2, .V, .X, .Y, .D] S S' := by
  rw [thmInput_eq] at hS
  obtain ⟨S1, h1, a1, a2', a3, a4⟩ := hdr_run n q k m p a2 S (bs (encBasis B ++ encRat d0))
    (by rw [hS]; simp)
  obtain ⟨t2, ht2, S2, h2, b1, b2, b3⟩ := conv_all n S1 (by rw [a3, hNB]; simp)
    (by rw [a4 _ (by simp), hU]) (by rw [a4 _ (by simp), hU2])
  obtain ⟨S3, h3, c1, c2, c3, c4⟩ := cp_run n S2 b1 b2 (by rw [b3 _ (by simp), a4 _ (by simp), hV])
  obtain ⟨S4, h4, d1, d2, d3, d4, d5⟩ := row_loop n (rowsQ B) (rowsQ_len B) S3 (bs (encRat d0))
    (by rw [c3, rowsQ_length]) c1 c2
    (by rw [c4 _ (by simp), b3 _ (by simp), a1, encBasis_eq]; simp)
  obtain ⟨S5, h5, f1, f2, f3⟩ := rat_run .rd d0 S4 [] (by rw [d1]; simp)
  obtain ⟨S6, h6, g1, g2⟩ := rev_run S5
  have hX4 : S4 .X = (encY (rowsC B)).reverse := by
    rw [d4, c4 _ (by simp), b3 _ (by simp), a4 _ (by simp), hX, encY_rowsC]; simp
  have hX5 : S5 .X = (encY (rowsC B)).reverse := by rw [f3 _ (by simp [rtgt]), hX4]
  refine ⟨_, ?_, S6, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))), ?_, ?_, ?_, ?_⟩
  · rw [hX5]
    have e1 : (thmInput n q k m p a2 B d0).length =
        (encNat n ++ encNat q ++ encNat k ++ encNat m ++ encNat p ++ encRat a2).length +
        ((rowsQ B).flatMap (fun r => r.flatMap encRat)).length + (encRat d0).length := by
      rw [thmInput_eq, encBasis_eq]; simp; ring
    rw [e1, rowsQ_length, List.length_reverse]
    omega
  · rw [g1, hX5, f3 _ (by simp [rtgt]), d5 _ (by simp), c4 _ (by simp), b3 _ (by simp),
      a4 _ (by simp), hY]
    simp
  · rw [g2 _ (by simp), f3 _ (by simp [rtgt]), d5 _ (by simp), c4 _ (by simp), b3 _ (by simp), a2', hO]
    simp
  · rw [g2 _ (by simp)]
    simp only [rtgt] at f2
    rw [f2, d5 _ (by simp), c4 _ (by simp), b3 _ (by simp), a4 _ (by simp), hD]
    simp [endL, den]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hk
    rw [g2 k (by simp [k7, k8]), f3 k (by simp [rtgt, k1, k9]), d5 k (by simp [k1, k6, k4, k5, k7]),
      c4 k (by simp [k4, k5, k6]), b3 k (by simp [k3, k4, k5]), a4 k (by simp [k1, k2, k3])]

end InXd
end Machine4
