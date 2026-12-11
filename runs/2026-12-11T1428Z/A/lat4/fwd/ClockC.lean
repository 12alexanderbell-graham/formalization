import Fwd4.ClockB

/-! Writer W1, part C: phase 1 loops. -/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

section Loops

variable {Γ : Type} {M : NTM Γ} {E : ℕ} (x : List Bool)

theorem G1.kind_inc {c : (clocked M E).Cfg} {j ih cl ch dg dh}
    (h : G1 M E c (.inc j) ih cl ch dg dh) : (clocked M E).kind c.q = .compute := by
  show kind' M E c.q = .compute; rw [h.1]; rfl

theorem G1.kind_of {c : (clocked M E).Cfg} {st ih cl ch dg dh}
    (h : G1 M E c st ih cl ch dg dh) (hs : kind' M E st = .compute) :
    (clocked M E).kind c.q = .compute := by
  show kind' M E c.q = .compute; rw [h.1]; exact hs

theorem scan_loop : ∀ k i (c : (clocked M E).Cfg), i + k = x.length →
    G1 M E c .scan i (pat 0) 1 (fun _ => pat i) (fun _ => i + 1) →
    ∃ c', Reach (clocked M E) x k c c' ∧
      G1 M E c' .scan x.length (pat 0) 1 (fun _ => pat x.length) (fun _ => x.length + 1) := by
  intro k
  induction k with
  | zero => intro i c hi h; simp only [Nat.add_zero] at hi; subst hi; exact ⟨c, rfl, h⟩
  | succ k ih =>
    intro i c hi h
    have h1 := t_scan x c i (by omega) h
    obtain ⟨c', r, h'⟩ := ih (i + 1) _ (by omega) h1
    exact ⟨c', ⟨h.kind_of rfl, r⟩, h'⟩

theorem rew_loop (L : ℕ) (hE : 0 < E) : ∀ k (c : (clocked M E).Cfg), k ≤ L →
    G1 M E c .rew k (pat 0) 1 (fun _ => pat L) (fun _ => k) →
    ∃ c', Reach (clocked M E) x (k + 1) c c' ∧
      G1 M E c' (.inc 0) 0 (pat 0) 1 (fun _ => pat L) (fun _ => 1) := by
  intro k
  induction k with
  | zero => intro c _ h; exact ⟨_, ⟨h.kind_of rfl, rfl⟩, t_rewEnd x c L hE h⟩
  | succ k ih =>
    intro c hk h
    have h1 := t_rew x c L k hk hE h
    obtain ⟨c', r, h'⟩ := ih _ (by omega) h1
    exact ⟨c', ⟨h.kind_of rfl, r⟩, h'⟩

theorem reset_loop (L w j : ℕ) (hj : j < E) : ∀ k (dh : ℕ → ℕ) (c : (clocked M E).Cfg), k ≤ L →
    dh j = k → G1 M E c (.reset ⟨j, hj⟩) 0 (pat w) (w + 1) (fun _ => pat L) dh →
    ∃ c', Reach (clocked M E) x (k + 1) c c' ∧
      G1 M E c' (.inc ⟨j + 1, by omega⟩) 0 (pat w) (w + 1) (fun _ => pat L) (Function.update dh j 1) := by
  intro k
  induction k with
  | zero => intro dh c _ hd h; exact ⟨_, ⟨h.kind_of rfl, rfl⟩, t_resetBlank x c L w j hj dh hd h⟩
  | succ k ih =>
    intro dh c hk hd h
    have h1 := t_resetMark x c L w j hj dh (by omega) h
    obtain ⟨c', r, h'⟩ := ih _ _ (by omega) (by simp [hd]) h1
    refine ⟨c', ⟨h.kind_of rfl, r⟩, ?_⟩
    simpa [Function.update_idem] using h'

/-- Marks written by the odometer over digits `< j`. -/
def Wf (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (L + 1) * Wf L j + L

theorem Wf_succ (L j : ℕ) : Wf L j + 1 = (L + 1) ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Wf, pow_succ]; rw [← ih]; ring

theorem odo (L : ℕ) : ∀ j (hj : j ≤ E) (w : ℕ) (dh : ℕ → ℕ) (c : (clocked M E).Cfg),
    (∀ i, i < j → dh i = 1) →
    G1 M E c (.inc 0) 0 (pat w) (w + 1) (fun _ => pat L) dh →
    ∃ c' s, s ≤ (L + 3) ^ (j + 1) ∧ Reach (clocked M E) x s c c' ∧
      G1 M E c' (.inc ⟨j, by omega⟩) 0 (pat (w + Wf L j)) (w + Wf L j + 1) (fun _ => pat L) dh := by
  intro j
  induction j with
  | zero =>
    intro hj w dh c _ h
    exact ⟨c, 0, Nat.zero_le _, rfl, by simpa [Wf] using h⟩
  | succ j ihj =>
    intro hj w dh c hlow h
    have hjE : j < E := by omega
    -- the inner claim, by induction on the remaining increments `r` of digit `j`
    have claim : ∀ r, r ≤ L → ∀ (w : ℕ) (dh : ℕ → ℕ) (c : (clocked M E).Cfg),
        (∀ i, i < j → dh i = 1) → dh j = L + 1 - r →
        G1 M E c (.inc 0) 0 (pat w) (w + 1) (fun _ => pat L) dh →
        ∃ c' s, s ≤ (r + 1) * (L + 3) ^ (j + 1) + r + L + 2 ∧ Reach (clocked M E) x s c c' ∧
          G1 M E c' (.inc ⟨j + 1, by omega⟩) 0 (pat (w + ((r + 1) * Wf L j + r)))
            (w + ((r + 1) * Wf L j + r) + 1) (fun _ => pat L) (Function.update dh j 1) := by
      intro r
      induction r with
      | zero =>
        intro _ w dh c hl hd h
        obtain ⟨c1, s1, hs1, r1, h1⟩ := ihj (by omega) w dh c hl h
        have h2 := t_incBlank x c1 L (w + Wf L j) j hjE dh (by omega) h1
        obtain ⟨c3, r3, h3⟩ := reset_loop x L (w + Wf L j) j hjE L _ _ le_rfl (by simp) h2
        refine ⟨c3, s1 + (1 + (L + 1)), by nlinarith, reach_trans _ x _ _ _ _ _ r1
          (reach_trans _ x _ _ _ _ _ ⟨h1.kind_inc, rfl⟩ r3), ?_⟩
        have e : w + ((0 + 1) * Wf L j + 0) = w + Wf L j := by ring
        rw [e]; simpa [Function.update_idem] using h3
      | succ r ihr =>
        intro hr w dh c hl hd h
        obtain ⟨c1, s1, hs1, r1, h1⟩ := ihj (by omega) w dh c hl h
        have h2 := t_incMark x c1 L (w + Wf L j) j hjE dh (by omega) h1
        obtain ⟨c3, s3, hs3, r3, h3⟩ := ihr (by omega) (w + Wf L j + 1) _ _
          (fun i hi => by simp [Function.update, show i ≠ j by omega, hl i hi])
          (by simp; omega) h2
        refine ⟨c3, s1 + (1 + s3), by nlinarith, reach_trans _ x _ _ _ _ _ r1
          (reach_trans _ x _ _ _ _ _ ⟨h1.kind_inc, rfl⟩ r3), ?_⟩
        have e : w + Wf L j + 1 + ((r + 1) * Wf L j + r) = w + ((r + 1 + 1) * Wf L j + (r + 1)) := by
          ring
        rw [← e]; simpa [Function.update_idem] using h3
    obtain ⟨c', s, hs, r, h'⟩ := claim L le_rfl w dh c (fun i hi => hlow i (by omega))
      (by rw [hlow j (by omega)]; omega) h
    have hdh : Function.update dh j 1 = dh := by
      rw [Function.update_eq_self_iff]; exact (hlow j (by omega)).symm
    rw [hdh] at h'
    refine ⟨c', s, ?_, r, ?_⟩
    · have hp : L + 3 ≤ (L + 3) ^ (j + 1) := Nat.le_self_pow (by omega) _
      calc s ≤ (L + 1) * (L + 3) ^ (j + 1) + L + L + 2 := by nlinarith
        _ ≤ (L + 3) ^ (j + 1 + 1) := by
          rw [show (L + 3) ^ (j + 1 + 1) = (L + 3) ^ (j + 1) * (L + 3) from pow_succ _ _]; nlinarith
    · have e : (L + 1) * Wf L j + L = Wf L (j + 1) := rfl
      rw [← e]; exact h'

end Loops

end Fwd4
