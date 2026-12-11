import Machine4.QueryXdRun

/-!
# Writer F, part 4: the run of the machine on the string of the samples (run 2026-12-11T0428Z)
-/

namespace Machine4
namespace QXd

open ReaderLat4A

theorem runs_of_eq {c c1 c2 : Spec.Cfg (Fin 5) St Bool} {t : ℕ} (h : T.Runs c c1 t) (e : c1 = c2) :
    T.Runs c c2 t := e ▸ h

theorem runs_cast {c c1 : Spec.Cfg (Fin 5) St Bool} {t t' : ℕ} (h : T.Runs c c1 t) (e : t = t') :
    T.Runs c c1 t' := e ▸ h

theorem step_some (q : St) (k : Fin 5) (b : Bool) (r : List Bool) (S : Fin 5 → List Bool) (q' : St)
    (pu : Fin 5 → List Bool) (hrd : T.rd q = some k) (hS : S k = b :: r) (hδ : T.δ q (some b) = some (q', pu)) :
    T.step (.run q S) = some (.run q' (fun j => pu j ++ Function.update S k r j)) := by
  have hp : T.popS q S = (some b, Function.update S k r) := by simp [Spec.popS, hrd, hS]
  simp only [Spec.step, hp, hδ]

theorem step_none_run (q : St) (k : Fin 5) (S : Fin 5 → List Bool) (q' : St) (pu : Fin 5 → List Bool)
    (hrd : T.rd q = some k) (hS : S k = []) (hδ : T.δ q none = some (q', pu)) :
    T.step (.run q S) = some (.run q' (fun j => pu j ++ S j)) := by
  have hp : T.popS q S = (none, S) := by
    simp [Spec.popS, hrd, hS, Function.update_eq_self_iff]
  simp only [Spec.step, hp, hδ]

theorem step_none_done (q : St) (k : Fin 5) (S : Fin 5 → List Bool)
    (hrd : T.rd q = some k) (hS : S k = []) (hδ : T.δ q none = none) :
    T.step (.run q S) = some (.done S) := by
  have hp : T.popS q S = (none, S) := by
    simp [Spec.popS, hrd, hS, Function.update_eq_self_iff]
  simp only [Spec.step, hp, hδ]

theorem rdk_ne_dst (cp : Bool) (p : Pos) : rdk cp p ≠ dst cp := by
  unfold rdk dst
  generalize p.onB = x
  cases cp <;> cases x <;> decide

theorem δ_par (cp : Bool) (p : Pos) (b : Bool) : T.δ (.par cp p) (some b) = match gram cp p b with
      | none => none
      | some (some p', o) => some (.par cp p', push (dst cp) (if cp then [b] else o).reverse)
      | some (none, o) => some (if cp then .mv else .fl, push (dst cp) (if cp then [b] else o).reverse) := rfl

/-- A segment read by the parser from one stack. -/
theorem seg (cp : Bool) (k : Fin 5) (hk : k ≠ dst cp) : ∀ (w : List Bool) (p p' : Pos) (o : List Bool),
    readG cp k p w = some (p', o) → ∀ (S : Fin 5 → List Bool) (r : List Bool), S k = w ++ r →
    T.Runs (.run (.par cp p) S)
      (.run (.par cp p') (Function.update (Function.update S k r) (dst cp) (o.reverse ++ S (dst cp)))) w.length
  | [], p, p', o, h, S, r, hS => by
    simp only [readG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.nil_append] at hS
    have : Function.update (Function.update S k r) (dst cp) (([] : List Bool).reverse ++ S (dst cp)) = S := by
      funext j
      simp only [Function.update_apply, List.reverse_nil, List.nil_append]
      split_ifs <;> simp_all
    rw [this]; exact runs_refl _
  | b :: w, p, p', o, h, S, r, hS => by
    simp only [readG] at h
    by_cases hkp : rdk cp p = k
    · rw [if_pos hkp] at h
      rcases hg : gram cp p b with _ | ⟨_ | p1, o1⟩ <;> rw [hg] at h
      · simp at h
      · simp at h
      · simp only at h
        rcases hr : readG cp k p1 w with _ | ⟨p2, o2⟩ <;> rw [hr] at h
        · simp at h
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hst : T.step (.run (.par cp p) S) = some (.run (.par cp p1)
              (Function.update (Function.update S k (w ++ r)) (dst cp)
                ((if cp then [b] else o1).reverse ++ S (dst cp)))) := by
            rw [step_some (.par cp p) k b (w ++ r) S (.par cp p1) (push (dst cp) (if cp then [b] else o1).reverse)
              (by rw [← hkp]; rfl) hS (by rw [δ_par, hg])]
            congr 2
            funext j
            simp only [push, Function.update_apply]
            split_ifs <;> simp_all
          have ih := seg cp k hk w p1 _ o2 hr
            (Function.update (Function.update S k (w ++ r)) (dst cp) ((if cp then [b] else o1).reverse ++ S (dst cp)))
            r (by simp [Function.update_apply, hk])
          refine runs_cast (runs_trans (runs_single hst) (runs_of_eq ih ?_)) (by simp; omega)
          congr 1
          funext j
          simp only [Function.update_apply, List.reverse_append, List.append_assoc]
          split_ifs <;> simp_all
    · rw [if_neg hkp] at h; simp at h

/-- `mv` moves stack 1 onto stack 2. -/
theorem mv_loop : ∀ (l In Y R O : List Bool),
    T.Runs (.run .mv ![In, l, Y, R, O]) (.run .mv ![In, [], l.reverse ++ Y, R, O]) l.length
  | [], In, Y, R, O => by simpa using runs_refl (M := T) _
  | b :: l, In, Y, R, O => by
    have h1 : T.step (.run .mv ![In, b :: l, Y, R, O]) = some (.run .mv ![In, l, b :: Y, R, O]) := by
      rw [step_some .mv 1 b l _ .mv (push 2 [b]) rfl rfl rfl]
      congr 2; funext j; fin_cases j <;> rfl
    have h2 := mv_loop l In (b :: Y) R O
    refine runs_cast (runs_trans (runs_single h1) (runs_of_eq h2 ?_)) ?_
    · simp
    · simp; omega

/-- `fl` moves stack 3 onto stack 4. -/
theorem fl_loop : ∀ (l In X Y O : List Bool),
    T.Runs (.run .fl ![In, X, Y, l, O]) (.run .fl ![In, X, Y, [], l.reverse ++ O]) l.length
  | [], In, X, Y, O => by simpa using runs_refl (M := T) _
  | b :: l, In, X, Y, O => by
    have h1 : T.step (.run .fl ![In, X, Y, b :: l, O]) = some (.run .fl ![In, X, Y, l, b :: O]) := by
      rw [step_some .fl 3 b l _ .fl (push 4 [b]) rfl rfl rfl]
      congr 2; funext j; fin_cases j <;> rfl
    have h2 := fl_loop l In X Y (b :: O)
    refine runs_cast (runs_trans (runs_single h1) (runs_of_eq h2 ?_)) ?_
    · simp
    · simp; omega

/-- The main loop: a row from stack 2, then an entry of `b` from stack 0. -/
theorem rows_loop {ι : Type} (rc bc ro bo : ι → List Bool)
    (hr : ∀ i, readG false 2 .RL (rc i) = some (.BL, ro i)) (hb : ∀ i, readG false 0 .BL (bc i) = some (.RL, bo i)) :
    ∀ (L : List ι) (In X Y R O : List Bool), ∃ t,
      T.Runs (.run (.par false .RL) ![L.flatMap bc ++ In, X, L.flatMap rc ++ Y, R, O])
        (.run (.par false .RL) ![In, X, Y, (L.flatMap fun i => ro i ++ bo i).reverse ++ R, O]) t
  | [], In, X, Y, R, O => ⟨0, by simpa using runs_refl (M := T) _⟩
  | i :: L, In, X, Y, R, O => by
    have h1 := seg false 2 (by decide) (rc i) .RL .BL (ro i) (hr i)
      ![(i :: L).flatMap bc ++ In, X, (i :: L).flatMap rc ++ Y, R, O] (L.flatMap rc ++ Y) (by simp)
    have h2 := seg false 0 (by decide) (bc i) .BL .RL (bo i) (hb i)
      ![(i :: L).flatMap bc ++ In, X, L.flatMap rc ++ Y, (ro i).reverse ++ R, O] (L.flatMap bc ++ In) (by simp)
    obtain ⟨t, h3⟩ := rows_loop rc bc ro bo hr hb L In X Y ((bo i).reverse ++ (ro i).reverse ++ R) O
    refine ⟨_, runs_trans (runs_of_eq h1 ?_) (runs_trans (runs_of_eq h2 ?_) (runs_of_eq h3 ?_))⟩
    · congr 1; funext j; fin_cases j <;> simp [dst]
    · congr 1; funext j; fin_cases j <;> simp [dst]
    · simp

/-- The rows and the entries of `b`. -/
def rcode {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (i : Fin m) : List Bool :=
  true :: true :: (natcode i.1 ++ (((List.finRange n').flatMap fun j => cellc q j.1 (A i j)) ++ [false]))

def bcode {m : ℕ} (q : ℕ) (b : Fin m → ℕ) (i : Fin m) : List Bool :=
  true :: true :: (natcode i.1 ++ zcode q (b i))

theorem scode_eq {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) :
    scode q A b = true :: ((((List.finRange m).flatMap (rcode q A)) ++ [false]) ++
      (((List.finRange m).flatMap (bcode q b)) ++ [false])) := rfl

theorem run_gen {ι : Type} (rc bc ro bo : ι → List Bool) (L : List ι)
    (hc : ∀ i, readG true 0 .RL (rc i) = some (.RL, rc i))
    (hr : ∀ i, readG false 2 .RL (rc i) = some (.BL, ro i)) (hb : ∀ i, readG false 0 .BL (bc i) = some (.RL, bo i)) :
    ∃ t S, T.Runs (init (true :: ((L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false])))) (.done S) t ∧
      S 4 = L.flatMap fun i => ro i ++ bo i := by
  have h0 : T.step (init (true :: ((L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false])))) =
      some (.run (.par true .RL) ![(L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false]), [], [], [], []]) := by
    unfold init
    rw [step_some .start 0 true ((L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false])) _ (.par true .RL)
      (fun _ => []) rfl (by simp) rfl]
    congr 2; funext j; fin_cases j <;> simp [Function.update_apply]
  have hcopy : readG true 0 .RL (L.flatMap rc) = some (.RL, L.flatMap rc) :=
    readG_loop (cp := true) (k := 0) (p := .RL) rc rc _ fun i _ => hc i
  have h1 := seg true 0 (by decide) (L.flatMap rc) .RL .RL (L.flatMap rc) hcopy
    ![(L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false]), [], [], [], []]
    (false :: (L.flatMap bc ++ [false])) (by simp)
  have h2 : T.step (.run (.par true .RL) ![false :: (L.flatMap bc ++ [false]), (L.flatMap rc).reverse, [], [], []]) =
      some (.run .mv ![L.flatMap bc ++ [false], false :: (L.flatMap rc).reverse, [], [], []]) := by
    rw [step_some (.par true .RL) 0 false _ _ .mv (push 1 [false]) rfl rfl rfl]
    congr 2; funext j; fin_cases j <;> rfl
  have h3 := mv_loop (false :: (L.flatMap rc).reverse) (L.flatMap bc ++ [false]) [] [] []
  have h4 : T.step (.run .mv ![L.flatMap bc ++ [false], [], (false :: (L.flatMap rc).reverse).reverse ++ [], [], []]) =
      some (.run (.par false .RL) ![L.flatMap bc ++ [false], [], L.flatMap rc ++ [false], [], []]) := by
    rw [step_none_run .mv 1 _ (.par false .RL) (fun _ => []) rfl rfl rfl]
    congr 2; funext j; fin_cases j <;> simp
  obtain ⟨t5, h5⟩ := rows_loop rc bc ro bo hr hb L [false] [] [false] [] []
  have h6 : T.step (.run (.par false .RL) ![[false], [], [false], (L.flatMap fun i => ro i ++ bo i).reverse ++ [], []]) =
      some (.run .fl ![[false], [], [], (L.flatMap fun i => ro i ++ bo i).reverse, []]) := by
    rw [step_some (.par false .RL) 2 false [] _ .fl (push 3 []) rfl rfl rfl]
    congr 2; funext j; fin_cases j <;> simp [Function.update_apply, push]
  have h7 := fl_loop (L.flatMap fun i => ro i ++ bo i).reverse [false] [] [] []
  have h8 : T.step (.run .fl ![[false], [], [], [], (L.flatMap fun i => ro i ++ bo i).reverse.reverse ++ []]) =
      some (.done ![[false], [], [], [], (L.flatMap fun i => ro i ++ bo i).reverse.reverse ++ []]) :=
    step_none_done .fl 3 _ rfl rfl rfl
  refine ⟨_, _, runs_trans (runs_single h0) (runs_trans (runs_of_eq h1 ?_) (runs_trans (runs_single h2)
    (runs_trans h3 (runs_trans (runs_single h4) (runs_trans h5 (runs_trans (runs_single h6)
      (runs_trans h7 (runs_single h8)))))))), ?_⟩
  · congr 1; funext j; fin_cases j <;> simp [dst]
  · simp

theorem run_scode {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) :
    ∃ t S, T.Runs (init (scode q A b)) (.done S) t ∧
      S 4 = encSamples (fun i => ((fun j => A i j), b i)) := by
  obtain ⟨t, S, h, h4⟩ := run_gen (rcode q A) (bcode q b)
    (fun i => (List.finRange n').flatMap fun j => encNat (A i j)) (fun i => encNat (b i)) (List.finRange m)
    (fun i => by
      have := readG_row true q i.1 Fin.val (A i) (List.finRange n')
      simpa [rcode, rdk, Pos.onB] using this)
    (fun i => by
      have := readG_row false q i.1 Fin.val (A i) (List.finRange n')
      simpa [rcode, rdk, Pos.onB] using this)
    (fun i => readG_b q i.1 (b i))
  refine ⟨t, S, h, ?_⟩
  rw [h4]
  simp only [encSamples, encSample, List.ofFn_eq_map, List.flatMap_def]

end QXd
end Machine4
