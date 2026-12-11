import Machine4.QueryXdBM

/-!
# Writer QB, part 3: the parser on the codes of numbers, and the segments of a run (run 2026-12-11T0828Z)

Adapted from run 2026-12-11T0428Z's `QueryXdRun.lean` / `QueryXdRuns.lean` (writer F).
* `readG`: the parser as a function (the bits it pushes on `dst cp`); `seg`: the run of the machine on such a segment.
* `ESeg`: a segment of an emit-mode run (stack 5 empty at both ends, the output appended to stack 3); the values go
  through stack 5 and the flush loop (`fsh_loop`, `eseg_val`).
-/

namespace Machine4
namespace QXdB

/-! ## The parser as a function -/

/-- Read `w` from stack `k` starting at position `p`: the final position and the bits pushed. -/
def readG (cp : Bool) (k : Fin 6) : Pos → List Bool → Option (Pos × List Bool)
  | p, [] => some (p, [])
  | p, b :: w => if rdk cp p = k then
      match gram cp p b with
      | some (.go p1, o1) => (readG cp k p1 w).map fun r => (r.1, (if cp then [b] else o1) ++ r.2)
      | _ => none
    else none

theorem readG_seq {cp : Bool} {k : Fin 6} : ∀ {w1 w2 : List Bool} {p p1 p2 : Pos} {o1 o2 : List Bool},
    readG cp k p w1 = some (p1, o1) → readG cp k p1 w2 = some (p2, o2) →
    readG cp k p (w1 ++ w2) = some (p2, o1 ++ o2)
  | [], w2, p, p1, p2, o1, o2, h1, h2 => by
    simp only [readG, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | b :: w1, w2, p, p1, p2, o1, o2, h1, h2 => by
    simp only [readG] at h1
    by_cases hk : rdk cp p = k
    · rw [if_pos hk] at h1
      rcases hg : gram cp p b with _ | ⟨_ | _ | _, u1⟩ <;> rw [hg] at h1
      · simp at h1
      · simp only at h1
        rename_i q1
        rcases hr : readG cp k q1 w1 with _ | ⟨q2, u2⟩ <;> rw [hr] at h1
        · simp at h1
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have := readG_seq hr h2
          simp only [List.cons_append, readG, if_pos hk, hg, this, Option.map_some, List.append_assoc]
      · simp at h1
      · simp at h1
    · rw [if_neg hk] at h1; simp at h1

theorem readG_loop {α : Type} {cp : Bool} {k : Fin 6} {p : Pos} (g h : α → List Bool) :
    ∀ L : List α, (∀ x ∈ L, readG cp k p (g x) = some (p, h x)) →
      readG cp k p (L.flatMap g) = some (p, L.flatMap h)
  | [], _ => rfl
  | x :: L, hL => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact readG_seq (hL x List.mem_cons_self) (readG_loop g h L fun y hy => hL y (List.mem_cons_of_mem _ hy))

@[simp] theorem rdk_NB (cp : Bool) (c : Ctx) : rdk cp (.NB c) = rdk cp (.NS c) := rfl
@[simp] theorem rdk_NB1 (cp : Bool) (c : Ctx) : rdk cp (.NB1 c) = rdk cp (.NS c) := rfl
@[simp] theorem rdk_NB2 (cp : Bool) (c : Ctx) : rdk cp (.NB2 c) = rdk cp (.NS c) := rfl

/-- The digits of a number, as Anthropic writes them. -/
def dcode (l : List Bool) : List Bool := l.flatMap fun b => true :: bitcode b

theorem lcode_eq (l : List Bool) : lcode l = dcode l ++ [false] := rfl

theorem readG_dcode (cp : Bool) (k : Fin 6) (c : Ctx) (hk : rdk cp (.NS c) = k) :
    ∀ l : List Bool, readG cp k (.NS c) (dcode l) = some (.NS c, if cp then dcode l else emitIf c l)
  | [] => by
    cases cp <;> simp [dcode, readG, emitIf]
  | b :: l => by
    have ih := readG_dcode cp k c hk l
    have e : dcode (b :: l) = (true :: bitcode b) ++ dcode l := by simp [dcode]
    have hs : emitIf c (b :: l) = emitIf c [b] ++ emitIf c l := by unfold emitIf; split <;> simp
    rw [e, hs]
    cases b
    · have h1 : readG cp k (.NS c) (true :: bitcode false) =
          some (.NS c, if cp then true :: bitcode false else emitIf c [false]) := by
        cases cp <;> simp [bitcode, readG, gram, hk]
      rw [readG_seq h1 ih]
      cases cp <;> simp
    · have h1 : readG cp k (.NS c) (true :: bitcode true) =
          some (.NS c, if cp then true :: bitcode true else emitIf c [true]) := by
        cases cp <;> simp [bitcode, readG, gram, hk]
      rw [readG_seq h1 ih]
      cases cp <;> simp

/-- A number that is not flushed (copy mode, or not a value). -/
theorem readG_natcode (cp : Bool) (k : Fin 6) (c : Ctx) (hk : rdk cp (.NS c) = k)
    (hc : nsEnd cp c = .go (after c)) (n : ℕ) :
    readG cp k (.NS c) (natcode n) = some (after c, if cp then natcode n else emitIf c n.bits) := by
  have h2 : readG cp k (.NS c) [false] = some (after c, if cp then [false] else []) := by
    cases cp <;> simp [readG, gram, hk, hc]
  rw [natcode, lcode_eq, readG_seq (readG_dcode cp k c hk n.bits) h2]
  cases cp <;> simp

/-! ## Runs on segments -/

theorem runs_of_eq {c c1 c2 : Spec.Cfg (Fin 6) St Bool} {t : ℕ} (h : T.Runs c c1 t) (e : c1 = c2) :
    T.Runs c c2 t := e ▸ h

theorem runs_cast {c c1 : Spec.Cfg (Fin 6) St Bool} {t t' : ℕ} (h : T.Runs c c1 t) (e : t = t') :
    T.Runs c c1 t' := e ▸ h

theorem step_some (q : St) (k : Fin 6) (b : Bool) (r : List Bool) (S : Fin 6 → List Bool) (q' : St)
    (pu : Fin 6 → List Bool) (hrd : T.rd q = some k) (hS : S k = b :: r) (hδ : T.δ q (some b) = some (q', pu)) :
    T.step (.run q S) = some (.run q' (fun j => pu j ++ Function.update S k r j)) := by
  have hp : T.popS q S = (some b, Function.update S k r) := by simp [Spec.popS, hrd, hS]
  simp only [Spec.step, hp, hδ]

theorem step_none_run (q : St) (k : Fin 6) (S : Fin 6 → List Bool) (q' : St) (pu : Fin 6 → List Bool)
    (hrd : T.rd q = some k) (hS : S k = []) (hδ : T.δ q none = some (q', pu)) :
    T.step (.run q S) = some (.run q' (fun j => pu j ++ S j)) := by
  have hp : T.popS q S = (none, S) := by
    simp [Spec.popS, hrd, hS, Function.update_eq_self_iff]
  simp only [Spec.step, hp, hδ]

theorem step_none_done (q : St) (k : Fin 6) (S : Fin 6 → List Bool)
    (hrd : T.rd q = some k) (hS : S k = []) (hδ : T.δ q none = none) :
    T.step (.run q S) = some (.done S) := by
  have hp : T.popS q S = (none, S) := by
    simp [Spec.popS, hrd, hS, Function.update_eq_self_iff]
  simp only [Spec.step, hp, hδ]

theorem δ_par (cp : Bool) (p : Pos) (b : Bool) : T.δ (.par cp p) (some b) = match gram cp p b with
      | none => none
      | some (.go p', o) => some (.par cp p', push (dst cp) (if cp then [b] else o).reverse)
      | some (.stop, o) => some (if cp then .mv else .fl, push (dst cp) (if cp then [b] else o).reverse)
      | some (.flush s, _) => some (.fsh s true, fun _ => []) := rfl

/-- A segment read by the parser from one stack. -/
theorem seg (cp : Bool) (k : Fin 6) (hk : k ≠ dst cp) : ∀ (w : List Bool) (p p' : Pos) (o : List Bool),
    readG cp k p w = some (p', o) → ∀ (S : Fin 6 → List Bool) (r : List Bool), S k = w ++ r →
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
      rcases hg : gram cp p b with _ | ⟨_ | _ | _, o1⟩ <;> rw [hg] at h
      · simp at h
      · rename_i p1
        simp only at h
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
            r (by simp [hk])
          refine runs_cast (runs_trans (runs_single hst) (runs_of_eq ih ?_)) (by simp; omega)
          congr 1
          funext j
          simp only [Function.update_apply, List.reverse_append, List.append_assoc]
          split_ifs <;> simp_all
      · simp at h
      · simp at h
    · rw [if_neg hkp] at h; simp at h

/-! ## The flush loop -/

theorem fsh_loop (s : Bool) : ∀ (l : List Bool) (first : Bool) (S : Fin 6 → List Bool), S 5 = l →
    T.Runs (.run (.fsh s first) S)
      (.run (.par false (after (.v s))) (Function.update (Function.update S 5 []) 3 ((flushOut first l).reverse ++ S 3)))
      (l.length + 1)
  | [], first, S, hS => by
    have h1 := step_none_run (.fsh s first) 5 S (.par false (after (.v s))) (push 3 (flushOut first []).reverse)
      rfl hS rfl
    refine runs_of_eq (runs_single h1) ?_
    congr 1
    funext j
    simp only [push, Function.update_apply]
    split_ifs <;> simp_all
  | b :: l, first, S, hS => by
    have h1 := step_some (.fsh s first) 5 b l S (.fsh s false) (push 3 (cB (bsym b)).reverse) rfl hS rfl
    have ih := fsh_loop s l false (fun j => push 3 (cB (bsym b)).reverse j ++ Function.update S 5 l j)
      (by simp [push])
    refine runs_cast (runs_trans (runs_single h1) (runs_of_eq ih ?_)) (by simp; omega)
    congr 1
    funext j
    have e : flushOut first (b :: l) = cB (bsym b) ++ flushOut false l := by cases first <;> rfl
    simp only [push, Function.update_apply, e, List.reverse_append, List.append_assoc]
    split_ifs <;> simp_all

/-! ## Segments of an emit-mode run -/

/-- An emit-mode segment: `w` read from stack `k` from `p` to `p'`, the output `o` appended (stack 3 holds the output
reversed), stack 5 empty at both ends. -/
def ESeg (k : Fin 6) (p : Pos) (w : List Bool) (p' : Pos) (o : List Bool) : Prop :=
  ∀ (S : Fin 6 → List Bool) (r : List Bool), S k = w ++ r → S 5 = [] → ∃ t,
    T.Runs (.run (.par false p) S)
      (.run (.par false p') (Function.update (Function.update S k r) 3 (o.reverse ++ S 3))) t

theorem eseg_seq {k : Fin 6} (hk3 : k ≠ 3) (hk5 : k ≠ 5) {p p1 p2 : Pos} {w1 w2 o1 o2 : List Bool}
    (h1 : ESeg k p w1 p1 o1) (h2 : ESeg k p1 w2 p2 o2) : ESeg k p (w1 ++ w2) p2 (o1 ++ o2) := by
  intro S r hS h5
  obtain ⟨t1, r1⟩ := h1 S (w2 ++ r) (by simp [hS]) h5
  obtain ⟨t2, r2⟩ := h2 (Function.update (Function.update S k (w2 ++ r)) 3 (o1.reverse ++ S 3)) r
    (by simp [hk3]) (by simp [h5, Ne.symm hk5])
  refine ⟨_, runs_trans r1 (runs_of_eq r2 ?_)⟩
  congr 1
  funext j
  simp only [Function.update_apply, List.reverse_append, List.append_assoc]
  split_ifs <;> simp_all

theorem eseg_nil (k : Fin 6) (p : Pos) : ESeg k p [] p [] := by
  intro S r hS _
  refine ⟨0, runs_of_eq (runs_refl _) ?_⟩
  congr 1
  funext j
  simp only [List.nil_append] at hS
  simp only [Function.update_apply, List.reverse_nil, List.nil_append]
  split_ifs <;> simp_all

theorem eseg_loop {α : Type} {k : Fin 6} (hk3 : k ≠ 3) (hk5 : k ≠ 5) {p : Pos} (g h : α → List Bool) :
    ∀ L : List α, (∀ x ∈ L, ESeg k p (g x) p (h x)) → ESeg k p (L.flatMap g) p (L.flatMap h)
  | [], _ => eseg_nil k p
  | x :: L, hL => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact eseg_seq hk3 hk5 (hL x List.mem_cons_self) (eseg_loop hk3 hk5 g h L fun y hy => hL y (List.mem_cons_of_mem _ hy))

theorem eseg_readG {k : Fin 6} (hk3 : k ≠ 3) (hk5 : k ≠ 5) {p p' : Pos} {w : List Bool} (h : readG false k p w = some (p', [])) :
    ESeg k p w p' [] := by
  intro S r hS h5
  refine ⟨_, runs_of_eq (seg false k (by simpa [dst] using hk5) w p p' [] h S r hS) ?_⟩
  congr 1
  funext j
  simp only [dst, Function.update_apply, List.reverse_nil, List.nil_append]
  split_ifs <;> simp_all

/-- A value: its digits go to stack 5, then the flush loop writes reader B's code. -/
theorem eseg_val {k : Fin 6} (hk3 : k ≠ 3) (hk5 : k ≠ 5) (s : Bool) (hk : rdk false (.NS (.v s)) = k) (n : ℕ) :
    ESeg k (.NS (.v s)) (natcode n) (after (.v s)) (flushOut true n.bits.reverse) := by
  intro S r hS h5
  have hd := readG_dcode false k (.v s) hk n.bits
  simp only [emitIf, Ctx.isVal, if_true, Bool.false_eq_true, if_false] at hd
  rw [natcode, lcode_eq, List.append_assoc] at hS
  have r1 := seg false k (by simpa [dst] using hk5) _ _ _ _ hd S ([false] ++ r) hS
  set S1 := Function.update (Function.update S k ([false] ++ r)) (dst false) (n.bits.reverse ++ S (dst false))
  have hk5' : (5 : Fin 6) ≠ k := Ne.symm hk5
  have hS1 : S1 k = false :: r := by simp [S1, dst, hk5]
  have h2 := step_some (.par false (.NS (.v s))) k false r S1 (.fsh s true) (fun _ => []) (by rw [← hk]; rfl) hS1
    (by rw [δ_par]; simp [gram, nsEnd])
  have r3 := fsh_loop s n.bits.reverse true (fun j => ([] : List Bool) ++ Function.update S1 k r j)
    (by simp [S1, dst, hk5', h5])
  refine ⟨_, runs_trans r1 (runs_trans (runs_single h2) (runs_of_eq r3 ?_))⟩
  congr 1
  funext j
  simp only [S1, dst, Function.update_apply, List.nil_append]
  split_ifs <;> simp_all

end QXdB
end Machine4
