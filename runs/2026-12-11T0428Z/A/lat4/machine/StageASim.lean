import Machine4.StageAMachine

/-!
# Writer A, stage A: Anthropic's configurations seen from the `ZTM` (run 2026-12-11T0428Z)

`anth W R rest`: Anthropic's tapes when the `ZTM` has the work tapes `W`; on tape 1 the cells the `ZTM` has not
visited and that lie right of `R` hold the coins `rest` (the cell `R + 1 + i` holds `rest[i]`), the others are blank.
`Val … n σ W R m`: the law of Anthropic's verdict after at most `n` steps from `(σ, anth W R rest)`, averaged over
`m` uniform coins `rest`.
-/

noncomputable section

open QL QL.Cryptography ReaderLat4A

namespace Machine4
namespace SA

variable {k : ℕ} {Q : Type}

/-- Anthropic's tape 1. -/
def fill (U : ℤ → C) (R : ℤ) (rest : List Bool) : ℤ → Option Bool := fun z =>
  match U z with
  | some s => s
  | none => if R < z then rest[(z - R - 1).toNat]? else none

/-- Anthropic's tapes. -/
def anth (W : Fin (k + 3) → ℤ → C) (R : ℤ) (rest : List Bool) : Fin (k + 3) → ℤ → Option Bool :=
  fun i => if i = 1 then fill (W 1) R rest else fun z => jn (W i z)

/-- Tape 1: fresh coins right of `R`, visited cells between the head and `R`; `d` says whether an unvisited cell
under the head is a fresh coin. -/
structure Inv1 (U : ℤ → C) (R : ℤ) (d : Bool) : Prop where
  ge : -1 ≤ R
  right : ∀ z, R < z → U z = none
  mid : ∀ z, 0 < z → z ≤ R → U z ≠ none
  here : U 0 = none → (d = true → R = -1) ∧ (d = false → 0 ≤ R)

/-- Tape 2: the visited cells are `[L, R]`, the head is in it or next to it, at most `S` cells. -/
structure Inv2 (V : ℤ → C) (L R : ℤ) (S : ℕ) : Prop where
  iff : ∀ z, V z ≠ none ↔ L ≤ z ∧ z ≤ R
  hL : L ≤ 1
  hR : -1 ≤ R
  hLR : L ≤ R + 1
  size : R + 1 - L ≤ S

/-- The verdict of the `ZTM` on Anthropic's output. -/
def dec : Option (List Bool) → Option Bool := Option.map fun s => decide (s = [true, false, false])

/-- The law of the verdict. -/
def VP (M : OracleTuring k Q) (O : StatelessOracle) (n : ℕ) (σ : Q ⊕ Bool) (W : Fin (k + 3) → ℤ → C) (R : ℤ)
    (m : ℕ) : PMF (Option Bool) :=
  ((coins m).bind fun rest => (M.play n (σ, anth W R rest)).call (K0 O)).map dec

/-- Anthropic's machine cannot fail to halt. -/
def Hn (M : OracleTuring k Q) (n : ℕ) (c : Turing.Configuration (k + 3) Q Bool) : Prop :=
  ¬ (M.play n c).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none

theorem fval0 : ((0 : Fin (k + 3)) : ℕ) = 0 := by simp
theorem fval1 : ((1 : Fin (k + 3)) : ℕ) = 1 := by simp
theorem fval2 : ((2 : Fin (k + 3)) : ℕ) = 2 := by simp
theorem fin01 : (0 : Fin (k + 3)) ≠ 1 := fun h => by
  have := congrArg Fin.val h; rw [fval0, fval1] at this; omega
theorem fin21 : (2 : Fin (k + 3)) ≠ 1 := fun h => by
  have := congrArg Fin.val h; rw [fval2, fval1] at this; omega
theorem fin02 : (0 : Fin (k + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [fval0, fval2] at this; omega

theorem anth_ne (W : Fin (k + 3) → ℤ → C) (R : ℤ) (rest : List Bool) {i : Fin (k + 3)} (hi : i ≠ 1) :
    anth W R rest i = fun z => jn (W i z) := by
  simp [anth, hi]

theorem anth_one (W : Fin (k + 3) → ℤ → C) (R : ℤ) (rest : List Bool) :
    anth W R rest 1 = fill (W 1) R rest := by
  simp [anth]

/-! ## One step -/

theorem inv1_R {U : ℤ → C} {R : ℤ} {d : Bool} (hI : Inv1 U R d) (hn : ¬ (U 0 = none ∧ d = true)) : 0 ≤ R := by
  by_cases h0 : U 0 = none
  · have hd : d = false := by cases d <;> simp_all
    exact (hI.here h0).2 hd
  · by_contra h; exact h0 (hI.right 0 (by omega))

theorem anth_read {W : Fin (k + 3) → ℤ → C} {R : ℤ} {d : Bool} (hI : Inv1 (W 1) R d)
    (hn : ¬ (W 1 0 = none ∧ d = true)) (rest : List Bool) :
    (fun i => anth W R rest i 0) = fun i => jn (W i 0) := by
  funext i
  by_cases hi : i = 1
  · subst hi
    rw [anth_one]
    have hR := inv1_R hI hn
    unfold fill
    cases h : W 1 0 with
    | none => simp; omega
    | some s => rfl
  · rw [anth_ne W R rest hi]

theorem anth_step (M : OracleTuring k Q) {W : Fin (k + 3) → ℤ → C} {R : ℤ} {d : Bool} (hI : Inv1 (W 1) R d)
    (hn : ¬ (W 1 0 = none ∧ d = true)) (q : Q) (rest : List Bool) :
    M.step (.inl q, anth W R rest) =
      ((M.next q fun i => jn (W i 0)).1,
        anth (fun i => mv (W i) (some ((M.next q fun i => jn (W i 0)).2 i).1) ((M.next q fun i => jn (W i 0)).2 i).2)
          (R - ((M.next q fun i => jn (W i 0)).2 1).2) rest) := by
  have e : M.step (.inl q, anth W R rest) = ((M.next q fun i => anth W R rest i 0).1, fun i z =>
      Function.update (anth W R rest i) 0 ((M.next q fun i => anth W R rest i 0).2 i).1
        (z + ((M.next q fun i => anth W R rest i 0).2 i).2)) := rfl
  rw [e, anth_read hI hn rest]
  congr 1
  funext i z
  set o := M.next q fun i => jn (W i 0)
  by_cases hi : i = 1
  · subst hi
    rw [anth_one, anth_one]
    simp only [fill, mv, Function.update_apply]
    by_cases hz : z + (o.2 1).2 = 0
    · rw [if_pos hz, if_pos hz]
    · rw [if_neg hz, if_neg hz]
      cases W 1 (z + (o.2 1).2) with
      | some s => rfl
      | none =>
        simp only
        have e1 : (R - ((o.2 1).2 : ℤ) < z) ↔ (R < z + (o.2 1).2) := by omega
        have e2 : z - (R - ((o.2 1).2 : ℤ)) - 1 = z + (o.2 1).2 - R - 1 := by ring
        rw [e2]
        by_cases h3 : R < z + (o.2 1).2
        · rw [if_pos h3, if_pos (e1.mpr h3)]
        · rw [if_neg h3, if_neg (fun h => h3 (e1.mp h))]
  · rw [anth_ne _ _ _ hi, anth_ne _ _ _ hi]
    simp only [mv, Function.update_apply]
    split_ifs <;> rfl

theorem signType_cases (m : SignType) : m = 0 ∨ m = 1 ∨ m = -1 := by
  cases m <;> simp

theorem inv1_step {U : ℤ → C} {R : ℤ} {d : Bool} (hI : Inv1 U R d) (hn : ¬ (U 0 = none ∧ d = true))
    (w : Option Bool) (m : SignType) : Inv1 (mv U (some w) m) (R - m) (decide (m = 1)) := by
  have hR := inv1_R hI hn
  have hm : -1 ≤ (m : ℤ) ∧ (m : ℤ) ≤ 1 := by
    rcases signType_cases m with h | h | h <;> subst h <;> simp
  constructor
  · omega
  · intro z hz
    simp only [mv, Function.update_apply]
    rw [if_neg (by omega)]
    exact hI.right _ (by omega)
  · intro z hz1 hz2
    simp only [mv, Function.update_apply]
    split_ifs with h
    · simp
    · exact hI.mid _ (by omega) (by omega)
  · intro h0
    simp only [mv, Function.update_apply, zero_add] at h0
    split_ifs at h0 with h
    rcases signType_cases m with hm' | hm' | hm'
    · subst hm'; simp at h
    · subst hm'
      simp only [SignType.coe_one] at h0 ⊢
      have : ¬ (0 < (1 : ℤ) ∧ (1 : ℤ) ≤ R) := fun h' => hI.mid 1 h'.1 h'.2 h0
      constructor
      · intro _; omega
      · intro h'; simp at h'
    · subst hm'
      simp only [SignType.coe_neg_one]
      constructor
      · intro h'; simp at h'
      · intro _; omega

theorem inv2_step {V : ℤ → C} {L R : ℤ} {S : ℕ} (hI : Inv2 V L R S) (w : Option Bool) (m : SignType) :
    Inv2 (mv V (some w) m) (min L 0 - m) (max R 0 - m) (S + 1) := by
  have hm : -1 ≤ (m : ℤ) ∧ (m : ℤ) ≤ 1 := by
    rcases signType_cases m with h | h | h <;> subst h <;> simp
  have l1 := min_le_left L 0
  have l2 := min_le_right L 0
  have l3 := min_choice L 0
  have r1 := le_max_left R 0
  have r2 := le_max_right R 0
  have r3 := max_choice R 0
  have := hI.hL
  have := hI.hR
  have := hI.hLR
  have := hI.size
  generalize min L 0 = L' at *
  generalize max R 0 = R' at *
  constructor
  · intro z
    simp only [mv, Function.update_apply]
    split_ifs with h
    · simp; omega
    · rw [hI.iff]; omega
  · omega
  · omega
  · omega
  · push_cast; omega

/-! ## A fresh coin -/

theorem anth_reveal {W : Fin (k + 3) → ℤ → C} (hr : ∀ z, -1 < z → W 1 z = none) (b : Bool)
    (rest : List Bool) :
    anth W (-1) (b :: rest) =
      anth (Function.update W 1 (Function.update (W 1) 0 (some (some b)))) 0 rest := by
  funext i z
  by_cases hi : i = 1
  · subst hi
    rw [anth_one, anth_one, Function.update_self]
    simp only [fill, Function.update_apply]
    by_cases hz : z = 0
    · subst hz; rw [hr 0 (by omega)]; simp
    · rw [if_neg hz]
      cases h : W 1 z with
      | some s => rfl
      | none =>
        simp only
        by_cases hz' : 0 < z
        · rw [if_pos (by omega), if_pos hz']
          rw [show (z - -1 - 1).toNat = (z - 0 - 1).toNat + 1 by omega, List.getElem?_cons_succ]
        · rw [if_neg (by omega), if_neg hz']
  · rw [anth_ne _ _ _ hi, anth_ne _ _ _ hi, Function.update_of_ne hi]

theorem inv1_reveal {U : ℤ → C} (hI : Inv1 U (-1) true) (b : Bool) :
    Inv1 (Function.update U 0 (some (some b))) 0 true := by
  constructor
  · omega
  · intro z hz
    rw [Function.update_of_ne (by omega)]
    exact hI.right z (by omega)
  · intro z h1 h2; omega
  · intro h; simp at h

/-! ## A call -/

theorem anth_call (W : Fin (k + 3) → ℤ → C) (R : ℤ) (rest a : List Bool) :
    Function.update (anth W R rest) 2 (Turing.tape a) = anth (Function.update W 2 (tw a)) R rest := by
  funext i z
  by_cases hi : i = 2
  · subst hi
    rw [Function.update_self, anth_ne _ _ _ fin21, Function.update_self]; simp only [jn_tw]
  · rw [Function.update_of_ne hi]
    by_cases h1 : i = 1
    · subst h1; rw [anth_one, anth_one, Function.update_of_ne (Ne.symm fin21)]
    · rw [anth_ne _ _ _ h1, anth_ne _ _ _ h1, Function.update_of_ne hi]

theorem inv2_tw (a : List Bool) (ha1 : 1 ≤ a.length) (ha3 : a.length ≤ 3) :
    Inv2 (tw a) 0 (a.length - 1) 4 := by
  constructor
  · intro z
    unfold tw Turing.tape
    by_cases h : 0 ≤ z
    · rw [if_pos h]
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp only [Int.toNat_natCast, ne_eq, Option.map_eq_none_iff, List.getElem?_eq_none_iff, not_le]
      omega
    · rw [if_neg h]; simp; omega
  · omega
  · omega
  · omega
  · push_cast; omega

/-! ## The start -/

theorem anth_init (xs rest : List Bool) :
    anth (Function.update (fun _ _ => none) 0 (tw xs)) (-1) rest =
      fun i => Turing.tape (Turing.tapes (k := k + 1) xs rest i) := by
  funext i z
  induction i using Fin.cases with
  | zero =>
    rw [anth_ne _ _ _ fin01, Function.update_self]; simp only [jn_tw]; rfl
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      have e : (Fin.succ (0 : Fin (k + 2))) = (1 : Fin (k + 3)) := rfl
      rw [e, anth_one, Function.update_of_ne (Ne.symm fin01)]
      simp only [fill, Turing.tapes, Turing.tape]
      show _ = (if 0 ≤ z then rest[z.toNat]? else none)
      by_cases h : 0 ≤ z
      · rw [if_pos (by omega), if_pos h, show z - -1 - 1 = z by ring]
      · rw [if_neg (by omega), if_neg h]
    | succ j =>
      have h1 : (Fin.succ (Fin.succ j) : Fin (k + 3)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h0 : (Fin.succ (Fin.succ j) : Fin (k + 3)) ≠ 0 := Fin.succ_ne_zero _
      rw [anth_ne _ _ _ h1, Function.update_of_ne h0]
      simp [Turing.tapes, Turing.tape]

/-! ## The laws -/

variable (M : OracleTuring k Q) (O : StatelessOracle)

theorem VP_halt (n : ℕ) (W : Fin (k + 3) → ℤ → C) (R : ℤ) (m : ℕ) (out : Bool) :
    VP M O n (.inr true) W R m (some out) =
      if Turing.string (fun z => jn (W 0 z)) = [true, false, false] then (if out then 1 else 0)
      else (if out then 0 else 1) := by
  have e : ∀ rest, M.play n (.inr true, anth W R rest) =
      .ret (some (Turing.string (fun z => jn (W 0 z)))) := by
    intro rest
    rw [show M.play n (.inr true, anth W R rest) = .ret (some (Turing.string (anth W R rest 0))) by
      cases n <;> rfl, anth_ne _ _ _ fin01]
  unfold VP
  rw [show (fun rest => (M.play n (.inr true, anth W R rest)).call (K0 O)) =
    fun _ => PMF.pure (some (Turing.string (fun z => jn (W 0 z)))) from funext fun rest => by rw [e]; rfl]
  rw [PMF.bind_const, PMF.pure_map, PMF.pure_apply]
  by_cases h : Turing.string (fun z => jn (W 0 z)) = [true, false, false]
  · rw [if_pos h]; cases out <;> simp [dec, h]
  · rw [if_neg h]; cases out <;> simp [dec, h]

theorem VP_step (n : ℕ) (q : Q) (W W' : Fin (k + 3) → ℤ → C) (R R' : ℤ) (σ' : Q ⊕ Bool) (m : ℕ)
    (h : ∀ rest, M.step (.inl q, anth W R rest) = (σ', anth W' R' rest)) :
    VP M O (n + 1) (.inl q) W R m = VP M O n σ' W' R' m := by
  unfold VP
  congr 2
  funext rest
  rw [show M.play (n + 1) (.inl q, anth W R rest) = M.play n (M.step (.inl q, anth W R rest)) from rfl, h]

theorem VP_reveal (n : ℕ) (σ : Q ⊕ Bool) (W : Fin (k + 3) → ℤ → C) (hr : ∀ z, -1 < z → W 1 z = none)
    (m : ℕ) (out : Bool) :
    VP M O n σ W (-1) (m + 1) (some out) =
      2⁻¹ * VP M O n σ (Function.update W 1 (Function.update (W 1) 0 (some (some false)))) 0 m (some out) +
      2⁻¹ * VP M O n σ (Function.update W 1 (Function.update (W 1) 0 (some (some true)))) 0 m (some out) := by
  unfold VP
  rw [show coins (m + 1) = fair.bind fun b => (coins m).map (b :: ·) from rfl, PMF.bind_bind, PMF.map_bind,
    fair_bind_apply]
  simp only [PMF.bind_map, Function.comp_def, anth_reveal hr]

theorem VP_call (n : ℕ) (W : Fin (k + 3) → ℤ → C) (R : ℤ) (m : ℕ) (out : Bool) :
    VP M O (n + 1) (.inr false) W R m (some out) =
      (clampP (O.prob (Turing.string fun z => jn (W 2 z))) : ENNReal) *
        VP M O n (.inl M.resume) (Function.update W 2 (tw (bitsOf true))) R m (some out) +
      ((1 - clampP (O.prob (Turing.string fun z => jn (W 2 z))) : NNReal) : ENNReal) *
        VP M O n (.inl M.resume) (Function.update W 2 (tw (bitsOf false))) R m (some out) := by
  have e : ∀ rest, (M.play (n + 1) (.inr false, anth W R rest)).call (K0 O) =
      (PMF.bernoulli (clampP (O.prob (Turing.string fun z => jn (W 2 z)))) (clampP_le_one _)).bind fun b =>
        (M.play n (.inl M.resume, anth (Function.update W 2 (tw (bitsOf b))) R rest)).call (K0 O) := by
    intro rest
    rw [show M.play (n + 1) (.inr false, anth W R rest) = .ask (Turing.string (anth W R rest 2)) fun a =>
      M.play n (.inl M.resume, Function.update (anth W R rest) 2 (Turing.tape a)) from rfl]
    show ((K0 O) (Turing.string (anth W R rest 2))).bind
      (fun a => (M.play n (.inl M.resume, Function.update (anth W R rest) 2 (Turing.tape a))).call (K0 O)) = _
    rw [anth_ne _ _ _ fin21]
    unfold K0 Kof
    rw [PMF.bind_map]
    congr 1
    funext b
    rw [Function.comp_apply, anth_call]
  unfold VP
  simp only [e]
  rw [PMF.bind_comm, PMF.map_bind, bernoulli_bind_apply]

theorem VP_ne_top (n : ℕ) (σ : Q ⊕ Bool) (W : Fin (k + 3) → ℤ → C) (R : ℤ) (m : ℕ) (o : Option Bool) :
    VP M O n σ W R m o ≠ ⊤ := PMF.apply_ne_top _ _

end SA
end Machine4
