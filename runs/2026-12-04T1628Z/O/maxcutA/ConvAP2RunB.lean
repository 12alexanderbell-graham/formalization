import Closure.MaxCutAP2RunA
import Closure.MaxCutAP1
import Closure.MaxCutAConvGraph

/-!
# O155 reader A, pass 2: header, tokens, rows, drain (valid inputs)
-/

open StackMachine OAI OAI.OptimalMaxCut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutAP2

macro "cz" : tactic => `(tactic| (
  apply MaxCutAP2.Reach.single
  simp [step, popS, MaxCutAP2.spec, MaxCutAP2.P, MaxCutAP2.P2, MaxCutAP2.P0, MaxCutAP2.nextDr, MaxCutAP2.go,
    MaxCutAP2.fuel, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [MaxCutAP2.P, MaxCutAP2.P2, MaxCutAP2.P0])))

theorem bits_len_le {a n : ℕ} (h : a ≤ n) : a.bits.length ≤ n.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

/-! ## Header -/

theorem encB_cons (b : Bool) (bs : List Bool) :
    MaxCutAP1.encB (b :: bs) = true :: b :: MaxCutAP1.encB bs := by simp [MaxCutAP1.encB]

theorem header_run (s4 s5 s6 s8 : List Bool) : ∀ (bs rest B o : List Bool) (f : ℕ),
    ∃ f', Reach (.run .h ![MaxCutAP1.encB bs ++ rest, B, [], rep f, s4, s5, s6, o, s8])
      (.run (.rk true) ![rest, bs.reverse ++ B, [], rep f', s4, s5, s6, (MaxCutAP1.encB bs).reverse ++ o, s8])
  | [], rest, B, o, f => by
    refine ⟨f + 3 * B.length, ?_⟩
    show Reach (.run .h ![false :: rest, B, [], rep f, s4, s5, s6, o, s8])
      (.run (.rk true) ![rest, B, [], rep (f + 3 * B.length), s4, s5, s6, false :: o, s8])
    refine Reach.trans (b := .run (.r1 (.rk true)) ![rest, B, [], rep f, s4, s5, s6, false :: o, s8]) (by cz) ?_
    exact refill _ _ _ _ _ _ _ _ _
  | b :: bs, rest, B, o, f => by
    obtain ⟨f', h⟩ := header_run s4 s5 s6 s8 bs rest (b :: B) (b :: true :: o) (f + 3 * B.length + 3 * (b :: B).length)
    refine ⟨f', ?_⟩
    rw [encB_cons]
    refine Reach.trans (b := .run (.r1 .hb) ![b :: (MaxCutAP1.encB bs ++ rest), B, [], rep f, s4, s5, s6, o, s8])
      (by cz) ?_
    refine (refill .hb _ _ _ _ _ _ _ _).trans ?_
    refine Reach.trans (b := .run (.r1 .h) ![MaxCutAP1.encB bs ++ rest, b :: B, [], rep (f + 3 * B.length),
      s4, s5, s6, b :: true :: o, s8]) (by cz) ?_
    refine (refill .h _ _ _ _ _ _ _ _).trans ?_
    convert h using 3
    all_goals simp [go]

/-! ## Tokens of one row -/

def edgeOut (i j : ℕ) : List Bool := true :: (encL i.bits ++ encL j.bits)

def rowEdges (G : Graph) (u : Fin G.vertices) (vs : List (Fin G.vertices)) : List Bool :=
  vs.flatMap fun v => if G.adj u v then edgeOut u.val v.val else []

section
variable (G : Graph) (B : List Bool) (hB : B.length = G.vertices.bits.length) (hb : 1 ≤ B.length)
  (rest : List Bool)
include hB hb

theorem tokens_run (u : Fin G.vertices) : ∀ (vs : List (Fin G.vertices)) (j f : ℕ) (o : List Bool),
    vs.map Fin.val = List.range' j vs.length → j + vs.length ≤ G.vertices →
    ∃ f', Reach (.run (.rk false) ![(vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest, B, [], rep f,
        u.val.bits, j.bits, [], o, []])
      (.run (.rk false) ![rest, B, [], rep f', u.val.bits, (j + vs.length).bits, [], (rowEdges G u vs).reverse ++ o, []])
  | [], j, f, o, _, _ => ⟨f, by simpa [rowEdges] using Reach.refl _⟩
  | v :: vs, j, f, o, hv, hj => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hv
    obtain ⟨hvj, hvs⟩ := hv
    have hu : u.val.bits.length ≤ B.length := hB ▸ bits_len_le (le_of_lt u.isLt)
    have hjb : j.bits.length ≤ B.length := hB ▸ bits_len_le (by simp at hj; omega)
    have hinc : StackMachines.incL j.bits = (j + 1).bits := (StackMachines.bits_succ j).symm
    have hrest : (j + 1) + vs.length = j + (vs.length + 1) := by omega
    have e0 : ((v :: vs).map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest =
        true :: G.adj u v :: ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest) := by
      simp [MaxCutAP1.eqw]
    rw [e0]
    have hstart : Reach (.run (.rk false) ![true :: G.adj u v :: ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest),
        B, [], rep f, u.val.bits, j.bits, [], o, []])
        (.run .tx ![G.adj u v :: ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest), B, [],
          rep (f + 3 * B.length), u.val.bits, j.bits, [], o, []]) :=
      Reach.trans (b := .run (.r1 .tx) ![G.adj u v :: ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest), B, [],
        rep f, u.val.bits, j.bits, [], o, []]) (by cz) (refill .tx _ _ _ _ _ _ _ _)
    cases hx : G.adj u v
    · -- no edge
      have h0 : Reach (.run .tx ![false :: ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest), B, [],
          rep (f + 3 * B.length), u.val.bits, j.bits, [], o, []])
          (.run .jF ![(vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest, B, [],
          rep (f + 3 * B.length + 3 * B.length), u.val.bits, j.bits, [], o, []]) :=
        Reach.trans (b := .run (.r1 .ij) ![(vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest, B, [],
          rep (f + 3 * B.length), u.val.bits, j.bits, [], o, []]) (by cz) (refill .ij _ _ _ _ _ _ _ _)
      obtain ⟨f1, hf1, h1⟩ := incJ_run _ B [] u.val.bits o [] j.bits 0 (f + 3 * B.length + 3 * B.length) (by omega)
      obtain ⟨f2, h2⟩ := tokens_run u vs (j + 1) f1 o hvs (by simp at hj; omega)
      refine ⟨f2, (hx ▸ hstart).trans (h0.trans (h1.trans ?_))⟩
      simp only [List.replicate_zero, List.nil_append, hinc]
      rw [hrest] at h2
      convert h2 using 3
      simp [rowEdges, hx]
    · -- an edge
      have h0 : Reach (.run .tx ![true :: ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest), B, [],
          rep (f + 3 * B.length), u.val.bits, j.bits, [], o, []])
          (.run .eIF ![(vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest, B, [],
          rep (f + 3 * B.length + 3 * B.length), u.val.bits, j.bits, [], true :: o, []]) :=
        Reach.trans (b := .run (.r1 .ed) ![(vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest, B, [],
          rep (f + 3 * B.length), u.val.bits, j.bits, [], true :: o, []]) (by cz) (refill .ed _ _ _ _ _ _ _ _)
      have he := emit_run ((vs.map (G.adj u)).flatMap MaxCutAP1.eqw ++ rest) B [] [] u.val.bits j.bits (true :: o)
        (f + 3 * B.length + 3 * B.length) (by omega)
      obtain ⟨f1, hf1, h1⟩ := incJ_run _ B [] u.val.bits _ [] j.bits 0
        (f + 3 * B.length + 3 * B.length - (u.val.bits.length + 1) - (j.bits.length + 1)) (by omega)
      obtain ⟨f2, h2⟩ := tokens_run u vs (j + 1) f1
        ((encL j.bits).reverse ++ ((encL u.val.bits).reverse ++ true :: o)) hvs (by simp at hj; omega)
      refine ⟨f2, (hx ▸ hstart).trans (h0.trans (he.trans (h1.trans ?_)))⟩
      simp only [List.replicate_zero, List.nil_append, hinc]
      rw [hrest] at h2
      convert h2 using 3
      simp [rowEdges, hx, edgeOut, hvj]

end

end MaxCutAP2
