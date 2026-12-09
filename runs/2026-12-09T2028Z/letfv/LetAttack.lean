/-!
Adversarial corpus for the nanoda let-fvar patch (`scripts/external/nanoda_letfv.patch`), run 2026-12-09T2028Z.

Every declaration below puts `letE` nodes into the export in a position the patch changes: the let-bound
variable stays a unique free variable with a value, unfolded only in head position. Each theorem is valid
(Lean's kernel accepts it); `mutate.py` then edits the export so that it becomes invalid, and both nanoda
builds must reject every such mutant. Names say which mechanism a case exercises.
-/

namespace LetAttack

/-- (A) shadowing: two lets with the same name and type, different values. -/
theorem shadow : (let x := 2; let x := 3; x) = 3 := rfl
theorem shadow_outer : (let x := 2; let y := 3; x + 0 * y) = 2 := rfl

/-- (B) a let value that mentions an outer bound variable; two sibling binders at the same level. -/
theorem sibling (a : Nat) (b : Bool) :
    (fun z : Nat => let y := z; y + 1) a = a + 1 ∧ (fun z : Bool => let y := z; y) b = b :=
  ⟨rfl, rfl⟩

/-- (C) a let inside the type of a binder. -/
theorem in_binder : ∀ v : (let n := 2; Fin n), v.val < 2 := fun v => v.isLt

/-- (D) a let inside a definition's value, reached by delta. -/
def sq (a : Nat) : Nat := let y := a + 1; y * y
theorem sq_two : sq 2 = 9 := rfl

/-- (E) the annotation agrees with the value's type only through an earlier let. -/
theorem through_type : (let T := Nat; let x : T := (5 : Nat); x) = 5 := rfl

/-- (G) Nat literal arithmetic behind a let-bound variable (head unfolding, then the GMP extension). -/
theorem natlit : 2 ^ 10 = 1024 := by
  let d := 2 ^ 10
  show d = 1024
  rfl

theorem natlit_lt : 0 < 2 ^ 20 := by
  let d := 2 ^ 20
  show 0 < d
  exact Nat.two_pow_pos 20

/-- (I) `decide` with a let-bound variable in the proposition (the `Bool.true` shortcut needs no free variables). -/
theorem dec : (10 : Nat) < 2 ^ 5 := by
  let d := 2 ^ 5
  show 10 < d
  decide

/-- (J) nested lets, the inner type depending on the outer let. -/
theorem nested : (let n := 3; let v : Fin n := ⟨1, by decide⟩; v.val) = 1 := rfl

/-- (K) a let-bound function in head position, applied. -/
theorem fn_head : (let f := fun x : Nat => x + 1; f 2) = 3 := rfl
theorem fn_head2 : (let f := fun (x : Nat) (y : Nat) => x * y + 1; f 2 3) = 7 := rfl

/-- (L) projections and recursors whose major premise is a let-bound variable. -/
theorem proj_local : (let p := (1, 2); p.1 + p.2) = 3 := rfl
theorem rec_local : (let n := 2; Nat.rec (motive := fun _ => Nat) 5 (fun _ ih => ih + 1) n) = 7 := rfl
theorem cases_local : (let b := true; Bool.casesOn (motive := fun _ => Nat) b 4 9) = 9 := rfl

/-- (M) structure eta with a let-bound variable. -/
theorem eta_local (q : Nat × Nat) : (let p := q; (p.1, p.2)) = q := rfl

/-- (N) `Eq.rec`/K-like reduction with a let-bound proof. -/
theorem k_local : (let h : (1 : Nat) = 1 := rfl; (Eq.rec (motive := fun _ _ => Nat) 7 h : Nat)) = 7 := rfl

/-- (O) `have` (non-dependent let) whose value is still needed definitionally. -/
theorem have_val : (have x := 4; x + x) = 8 := rfl

/-- (P) a let-bound type used as the type of a later binder, with a value the body needs. -/
theorem let_type (f : Nat → Nat) : (let T := Nat; fun (x : T) => f x) 3 = f 3 := rfl

/-- (Q) tactic-mode lets in a proof whose goal only typechecks through the value. -/
theorem tac_let (xs : List Nat) (h : xs.length = 2) : xs.length + 1 = 3 := by
  let k := xs.length
  have hk : k = 2 := h
  show k + 1 = 3
  rw [hk]

/-- (R) two lets with identical name, type and value in different branches (same pointer hazard). -/
theorem branches (b : Bool) :
    (match b with | true => (let x := 5; x) | false => (let x := 5; x)) = 5 := by
  cases b <;> rfl

/-- (S) a let whose value is a proof used for a cast (proof irrelevance against a let-bound proof). -/
theorem cast_local (n : Nat) (h : n = 3) : (let e : n = 3 := h; (e ▸ (⟨0, by omega⟩ : Fin n) : Fin 3)).val = 0 := by
  subst h; rfl

/-- (T) deep chain of lets (each value mentions the previous variable). -/
theorem chain : (let a := 1; let b := a + a; let c := b + b; let d := c + c; let e := d + d; e) = 16 := rfl

/-- (U) a let-bound variable compared against a different let-bound variable with the same value. -/
theorem two_locals : (let x := 6; let y := 6; (rfl : x = y)) = rfl := rfl

/-- (V) a let under a binder whose value is the binder, used at a dependent type. -/
theorem dep_binder : ∀ n : Nat, (let m := n; (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))).val = 0 := fun _ => rfl

end LetAttack
