import Machine4.BtmOtmE

/-!
# Writer O: `btm_to_otm'` (run 2026-12-11T0828Z)

`K` one-way work tapes over `Option Γ` (a `BTM Γ`) onto reader B's ONE two-way work tape over `Sym`, quadratic time;
reader B's input tape, query tape, `flip`, `ask`, `halt` passed through.

* `Machine4.BtmOtmA`: generic lemmas (`rd`/`wr`; reader B's machine: runs of deterministic steps, monotonicity of
  `haltsBy` and stability of `pOut` in the fuel), and the 1:1 reduction `toBoolB` of a `BTM Γ` to a `BTM Bool`
  (one-hot; `haltsBy`, `pOut` equal at every fuel);
* `Machine4.BtmOtmB`: the one-tape machine `toOTM` for a `BTM Bool` (layout in that file; cells `n ≥ 0` only, seen
  through `dec`/`enc` as `Option Bool`);
* `Machine4.BtmOtmC`, `Machine4.BtmOtmD`, `Machine4.BtmOtmE`: the right sweep, the left sweep, and the macro step
  (`macroStep`: at most `2 (3K+1) Jc + 1` deterministic steps of `toOTM`, then a successor corresponding to the
  `BTM`'s successor: same output, represented successor(s), same query word);
* here: by induction on the `BTM`'s fuel `N`, for every fuel `T ≥ G K N B` (`B` a bound on the heads) `toOTM` halts
  on every branch within `T` and its `pOut` at `T` equals the `BTM`'s `pOut` at `N` (no probability facts used: the
  two trees agree up to deterministic steps); `G K N 0 ≤ (4 (3K+1) + 2) (N+1)²`.
-/

noncomputable section

namespace Machine4
namespace BO

open ReaderLat4A (Move)

/-- The fuel bound: `N + 1` simulated steps, each at most `2 (3K+1) (B + N + 2) + 2` steps. -/
def G (K N B : ℕ) : ℕ := (N + 1) * (2 * ((3 * K + 1) * (B + N + 2)) + 2)

theorem G_succ (K N B : ℕ) : G K (N + 1) B = G K N (B + 1) + (2 * ((3 * K + 1) * (B + N + 3)) + 2) := by
  unfold G; ring

theorem G_ge (K N B : ℕ) : 2 * ((3 * K + 1) * (B + 2)) + 2 ≤ G K N B := by
  unfold G
  have h1 : (3 * K + 1) * (B + 2) ≤ (3 * K + 1) * (B + N + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 * ((3 * K + 1) * (B + N + 2)) + 2 ≤ (N + 1) * (2 * ((3 * K + 1) * (B + N + 2)) + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

variable {M : BTM Bool} {w : List BSym}

theorem next_wh_det {c c2 : M.Cfg} (h : M.next w c = .det c2) (i : Fin M.K) : c2.wh i ≤ c.wh i + 1 := by
  rw [btm_next_eq] at h
  cases hda : dact w c with
  | step q' wv b mi mq =>
    rw [hda] at h
    cases h
    show (wv i).2.apply (c.wh i) ≤ c.wh i + 1
    cases (wv i).2 <;> simp only [Move.apply] <;> omega
  | halt b => rw [hda] at h; cases h
  | flip k => rw [hda] at h; cases h
  | ask k => rw [hda] at h; cases h

theorem next_wh_coin {c : M.Cfg} {g : Bool → M.Cfg} (h : M.next w c = .coin g) (b : Bool) : (g b).wh = c.wh := by
  rw [btm_next_eq] at h
  cases hda : dact w c with
  | flip k => rw [hda] at h; cases h; rfl
  | halt b => rw [hda] at h; cases h
  | step q' wv b mi mq => rw [hda] at h; cases h
  | ask k => rw [hda] at h; cases h

theorem next_wh_ask {c : M.Cfg} {u : List BSym} {g : Bool → M.Cfg} (h : M.next w c = .ask u g) (b : Bool) :
    (g b).wh = c.wh := by
  rw [btm_next_eq] at h
  cases hda : dact w c with
  | ask k => rw [hda] at h; cases h; rfl
  | halt b => rw [hda] at h; cases h
  | step q' wv b mi mq => rw [hda] at h; cases h
  | flip k => rw [hda] at h; cases h

/-- A halted target after a deterministic run. -/
theorem halted_tgt {n : ℕ} {c' d : OCfg M} (hrun : CRun (toOTM M) w n c' d) {b : Bool}
    (h2 : ReaderLat4B.next (toOTM M) w d = .halted b) (m : ℕ) :
    ReaderLat4B.haltsBy (toOTM M) w (n + m) c' ∧
    ∀ (O : List BSym → ℝ) (out : Bool), ReaderLat4B.pOut (toOTM M) w O out (n + m) c' = if b = out then 1 else 0 := by
  rw [CRun.hb n hrun m]
  refine ⟨?_, fun O out => ?_⟩
  · cases m <;> simp [ReaderLat4B.haltsBy, h2]
  · rw [CRun.po O out n hrun m]
    cases m <;> simp [ReaderLat4B.pOut, h2]

theorem halted_src {c : M.Cfg} {b : Bool} (h1 : M.next w c = .halted b) (O : List BSym → ℝ) (out : Bool) (N : ℕ) :
    M.pOut w O out N c = if b = out then 1 else 0 := by
  cases N <;> simp [BTM.pOut, h1]

/-- The simulation: within any fuel `T ≥ G K N B`, `toOTM` halts on every branch, with `M`'s output law at `N`. -/
theorem main_sim : ∀ (N B : ℕ) (c : M.Cfg) (c' : OCfg M), Rep c c' → (∀ i, c.wh i ≤ B) →
    M.haltsBy w N c → ∀ T, G M.K N B ≤ T →
      ReaderLat4B.haltsBy (toOTM M) w T c' ∧
      ∀ (O : List BSym → ℝ) (out : Bool), ReaderLat4B.pOut (toOTM M) w O out T c' = M.pOut w O out N c := by
  intro N
  induction N with
  | zero =>
    intro B c c' hR hB hH T hT
    obtain ⟨n, d, hn, hrun, hrel⟩ := macroStep (w := w) hR
    have hJ := Nat.mul_le_mul_left (3 * M.K + 1) (Jc_le c hB)
    have hG := G_ge M.K 0 B
    obtain ⟨m, rfl⟩ : ∃ m, T = n + m := ⟨T - n, by omega⟩
    simp only [BTM.haltsBy] at hH
    cases h1 : M.next w c with
    | halted b =>
      rw [h1] at hrel
      cases h2 : ReaderLat4B.next (toOTM M) w d with
      | halted b' =>
        rw [h2] at hrel
        simp only [NRel2] at hrel
        subst hrel
        obtain ⟨hh, hp⟩ := halted_tgt hrun h2 m
        exact ⟨hh, fun O out => by rw [hp, halted_src h1]⟩
      | det _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | coin _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | ask _ _ => rw [h2] at hrel; simp only [NRel2] at hrel
    | det _ => rw [h1] at hH; exact hH.elim
    | coin _ => rw [h1] at hH; exact hH.elim
    | ask _ _ => rw [h1] at hH; exact hH.elim
  | succ N ih =>
    intro B c c' hR hB hH T hT
    obtain ⟨n, d, hn, hrun, hrel⟩ := macroStep (w := w) hR
    have hJ := Nat.mul_le_mul_left (3 * M.K + 1) (Jc_le c hB)
    have hY : (3 * M.K + 1) * (B + 2) ≤ (3 * M.K + 1) * (B + N + 3) := Nat.mul_le_mul_left _ (by omega)
    have hGs := G_succ M.K N B
    obtain ⟨m, rfl⟩ : ∃ m, T = n + (m + 1) := ⟨T - n - 1, by omega⟩
    have hm : G M.K N (B + 1) ≤ m := by omega
    rw [CRun.hb n hrun (m + 1)]
    simp only [CRun.po _ _ n hrun (m + 1)]
    rw [BTM.haltsBy] at hH
    cases h1 : M.next w c with
    | halted b =>
      rw [h1] at hrel
      cases h2 : ReaderLat4B.next (toOTM M) w d with
      | halted b' =>
        rw [h2] at hrel
        simp only [NRel2] at hrel
        subst hrel
        refine ⟨by simp [ReaderLat4B.haltsBy, h2], fun O out => ?_⟩
        rw [halted_src h1]
        simp [ReaderLat4B.pOut, h2]
      | det _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | coin _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | ask _ _ => rw [h2] at hrel; simp only [NRel2] at hrel
    | det c2 =>
      rw [h1] at hrel hH
      cases h2 : ReaderLat4B.next (toOTM M) w d with
      | det d2 =>
        rw [h2] at hrel
        simp only [NRel2] at hrel
        have hB2 : ∀ i, c2.wh i ≤ B + 1 := fun i => (next_wh_det h1 i).trans (by have := hB i; omega)
        obtain ⟨hh, hp⟩ := ih (B + 1) c2 d2 hrel hB2 hH m hm
        refine ⟨by simp only [ReaderLat4B.haltsBy, h2]; exact hh, fun O out => ?_⟩
        simp only [ReaderLat4B.pOut, BTM.pOut, h1, h2]
        exact hp O out
      | halted _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | coin _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | ask _ _ => rw [h2] at hrel; simp only [NRel2] at hrel
    | coin f =>
      rw [h1] at hrel hH
      cases h2 : ReaderLat4B.next (toOTM M) w d with
      | coin g =>
        rw [h2] at hrel
        simp only [NRel2] at hrel
        have hB2 : ∀ b i, (f b).wh i ≤ B + 1 := fun b i => by
          rw [next_wh_coin h1 b]; have := hB i; omega
        obtain ⟨hh0, hp0⟩ := ih (B + 1) _ _ (hrel true) (hB2 true) hH.1 m hm
        obtain ⟨hh1, hp1⟩ := ih (B + 1) _ _ (hrel false) (hB2 false) hH.2 m hm
        refine ⟨by simp only [ReaderLat4B.haltsBy, h2]; exact ⟨hh0, hh1⟩, fun O out => ?_⟩
        simp only [ReaderLat4B.pOut, BTM.pOut, h1, h2]
        rw [hp0 O out, hp1 O out]
      | halted _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | det _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | ask _ _ => rw [h2] at hrel; simp only [NRel2] at hrel
    | ask u f =>
      rw [h1] at hrel hH
      cases h2 : ReaderLat4B.next (toOTM M) w d with
      | ask u' g =>
        rw [h2] at hrel
        simp only [NRel2] at hrel
        obtain ⟨rfl, hrel⟩ := hrel
        have hB2 : ∀ b i, (f b).wh i ≤ B + 1 := fun b i => by
          rw [next_wh_ask h1 b]; have := hB i; omega
        obtain ⟨hh0, hp0⟩ := ih (B + 1) _ _ (hrel true) (hB2 true) hH.1 m hm
        obtain ⟨hh1, hp1⟩ := ih (B + 1) _ _ (hrel false) (hB2 false) hH.2 m hm
        refine ⟨by simp only [ReaderLat4B.haltsBy, h2]; exact ⟨hh0, hh1⟩, fun O out => ?_⟩
        simp only [ReaderLat4B.pOut, BTM.pOut, h1, h2]
        rw [hp0 O out, hp1 O out]
      | halted _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | det _ => rw [h2] at hrel; simp only [NRel2] at hrel
      | coin _ => rw [h2] at hrel; simp only [NRel2] at hrel

theorem G_le (K N : ℕ) : G K N 0 ≤ (4 * (3 * K + 1) + 2) * (N + 1) ^ 2 := by
  unfold G
  have e1 : (3 * K + 1) * (0 + N + 2) ≤ (3 * K + 1) * (2 * (N + 1)) := Nat.mul_le_mul_left _ (by omega)
  have e2 : 2 * ((3 * K + 1) * (0 + N + 2)) + 2 ≤ (4 * (3 * K + 1) + 2) * (N + 1) := by nlinarith [e1]
  calc (N + 1) * (2 * ((3 * K + 1) * (0 + N + 2)) + 2) ≤ (N + 1) * ((4 * (3 * K + 1) + 2) * (N + 1)) :=
        Nat.mul_le_mul_left _ e2
    _ = (4 * (3 * K + 1) + 2) * (N + 1) ^ 2 := by ring

end BO

/-- Writer O. -/
theorem btm_to_otm' {Γ : Type} [Fintype Γ] (M : BTM Γ) :
    ∃ (M' : ReaderLat4B.OracleTM) (a : ℕ), ∀ (w : List ReaderLat4B.Sym) (N : ℕ), M.haltsBy w N M.initCfg →
      ∀ T : ℕ, a * (N + 1) ^ 2 ≤ T →
        ReaderLat4B.RunsWithin M' w T ∧
        ∀ (O : List ReaderLat4B.Sym → ℝ) (out : Bool), ReaderLat4B.pAcc M' w O T out = M.pOut w O out N M.initCfg := by
  refine ⟨BO.toOTM (BO.toBoolB M), 4 * (3 * (BO.toBoolB M).K + 1) + 2, fun w N hN T hT => ?_⟩
  have h1 := BO.toBoolB_transfer M w N
  have hG := (BO.G_le (BO.toBoolB M).K N).trans hT
  obtain ⟨hh, hp⟩ := BO.main_sim N 0 _ _ BO.rep_init (fun _ => le_rfl) (h1.1.2 hN) T hG
  refine ⟨hh, fun O out => ?_⟩
  rw [← h1.2 O out]
  exact hp O out

-- the stub check `type_of% @btm_to_otm = type_of% @btm_to_otm` lives in `BtmOtmChk.lean` (local only)

#print axioms btm_to_otm'

end Machine4
