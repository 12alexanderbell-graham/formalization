import Closure.StackMachines

/-!
# Two more general polynomial-time stack machines (general tools for target O)

* `counterTransducer δc fin c`: a finite-state transducer with **one unbounded counter**: on each
  input bit it sees whether the counter is zero, writes a list of bits (at most `c`), and
  increments, decrements or keeps the counter; `fin` is written at the end. It parses
  self-delimiting codes whose length is written in unary (`1^k 0 b₁…b_k`, Elias gamma), which
  no finite-state transducer can. Time linear.
* `unaryHeader`: input in pairs like `countHeader` (`[true, _]` = tick, `[false, b]` = payload
  bit); output `replicate ticks true ++ false :: payload`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace StackMachines

theorem upd4 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) w = ![w, [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd4' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (3 : Fin 4) w = ![[], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-! ## One-counter transducers -/

inductive Op | inc | dec | keep
  deriving DecidableEq

def Op.apply : Op → ℕ → ℕ
  | .inc, n => n + 1
  | .dec, n => n - 1
  | .keep, n => n

section Counter

variable {Qc : Type} (δc : Qc → Bool → Bool → Qc × List Bool × Op) (fin : Qc → List Bool)

/-- The transduction; `δc q b z`, `z` = the counter is zero. -/
@[simp] def runC : Qc → ℕ → List Bool → List Bool
  | q, _, [] => fin q
  | q, n, b :: bs => (δc q b (n == 0)).2.1 ++ runC (δc q b (n == 0)).1 ((δc q b (n == 0)).2.2.apply n) bs

/-- The counter at the end. -/
@[simp] def cntC : Qc → ℕ → List Bool → ℕ
  | _, n, [] => n
  | q, n, b :: bs => cntC (δc q b (n == 0)).1 ((δc q b (n == 0)).2.2.apply n) bs

theorem cntC_le : ∀ (q : Qc) (n : ℕ) (w : List Bool), cntC δc q n w ≤ n + w.length
  | q, n, [] => by simp
  | q, n, b :: bs => by
    have := cntC_le (δc q b (n == 0)).1 ((δc q b (n == 0)).2.2.apply n) bs
    have : (δc q b (n == 0)).2.2.apply n ≤ n + 1 := by
      cases (δc q b (n == 0)).2.2 <;> simp [Op.apply] <;> omega
    simp only [cntC, List.length_cons]; omega

theorem runC_length_le (c : ℕ) (hc : ∀ q b z, (δc q b z).2.1.length ≤ c)
    (hf : ∀ q, (fin q).length ≤ c) :
    ∀ (q : Qc) (n : ℕ) (w : List Bool), (runC δc fin q n w).length ≤ c * w.length + c
  | q, n, [] => by simpa using hf q
  | q, n, b :: bs => by
    have := runC_length_le c hc hf (δc q b (n == 0)).1 ((δc q b (n == 0)).2.2.apply n) bs
    have := hc q b (n == 0)
    simp only [runC, List.length_append, List.length_cons]
    nlinarith

/-- Counter pushes after popping `o` from the counter stack and applying `op`. -/
def cpush : Option Bool → Op → List Bool
  | some _, .inc => [true, true]
  | some _, .keep => [true]
  | some _, .dec => []
  | none, .inc => [true]
  | none, _ => []

inductive CQ (Qc : Type) | rd (q : Qc) | hb (q : Qc) (b : Bool) | drain | fl
  deriving DecidableEq

instance [Fintype Qc] : Fintype (CQ Qc) :=
  Fintype.ofEquiv (Qc ⊕ (Qc × Bool) ⊕ Bool)
    { toFun := fun x => match x with
        | .inl q => .rd q
        | .inr (.inl (q, b)) => .hb q b
        | .inr (.inr false) => .drain
        | .inr (.inr true) => .fl
      invFun := fun x => match x with
        | .rd q => .inl q
        | .hb q b => .inr (.inl (q, b))
        | .drain => .inr (.inr false)
        | .fl => .inr (.inr true)
      left_inv := by rintro (q | ⟨q, b⟩ | (_ | _)) <;> rfl
      right_inv := by rintro (q | ⟨q, b⟩ | _ | _) <;> rfl }

/-- Stacks: 0 input, 1 counter (unary), 2 buffer, 3 output. -/
@[simp] def ocSpec : Spec (Fin 4) (CQ Qc) where
  rd q := match q with
    | .rd _ => some 0
    | .hb _ _ => some 1
    | .drain => some 1
    | .fl => some 2
  δ q o := match q, o with
    | .rd q, some b => some (.hb q b, ![[], [], [], []])
    | .rd q, none => some (.drain, ![[], [], (fin q).reverse, []])
    | .hb q b, o => some (.rd (δc q b o.isNone).1,
        ![[], cpush o (δc q b o.isNone).2.2, (δc q b o.isNone).2.1.reverse, []])
    | .drain, some _ => some (.drain, ![[], [], [], []])
    | .drain, none => some (.fl, ![[], [], [], []])
    | .fl, some b => some (.fl, ![[], [], [], [b]])
    | .fl, none => none

theorem cpush_rep (n : ℕ) (op : Op) :
    cpush (List.replicate n true).head? op ++ (List.replicate n true).tail =
      List.replicate (op.apply n) true := by
  cases n <;> cases op <;> simp [cpush, Op.apply, List.replicate_succ]

theorem cpush_rep' (n : ℕ) (op : Op) :
    cpush (List.replicate n true).head? op ++ List.replicate (n - 1) true =
      List.replicate (op.apply n) true := by
  cases n <;> cases op <;> simp [cpush, Op.apply, List.replicate_succ]

theorem isNone_rep (n : ℕ) : (List.replicate n true).head?.isNone = (n == 0) := by
  cases n <;> simp [List.replicate_succ]

theorem hb_step (q : Qc) (b : Bool) (n : ℕ) (w buf : List Bool) :
    Runs (ocSpec δc fin) (.run (.hb q b) ![w, List.replicate n true, buf, []])
      (.run (.rd (δc q b (n == 0)).1) ![w, List.replicate ((δc q b (n == 0)).2.2.apply n) true,
        (δc q b (n == 0)).2.1.reverse ++ buf, []]) 1 := by
  apply Runs.single
  simp only [step, popS, ocSpec, Matrix.cons_val_one, Matrix.cons_val_zero, isNone_rep]
  congr 2
  funext k
  fin_cases k
  · simp
  · simp [cpush_rep']
  · simp
  · simp

theorem oc_read : ∀ (w : List Bool) (q : Qc) (n : ℕ) (buf : List Bool),
    Runs (ocSpec δc fin) (.run (.rd q) ![w, List.replicate n true, buf, []])
      (.run .drain ![[], List.replicate (cntC δc q n w) true, (runC δc fin q n w).reverse ++ buf, []])
      (2 * w.length + 1)
  | [], q, n, buf => by sm_step
  | b :: w, q, n, buf => by
    have h1 : Runs (ocSpec δc fin) (.run (.rd q) ![b :: w, List.replicate n true, buf, []])
        (.run (.hb q b) ![w, List.replicate n true, buf, []]) 1 := by sm_step
    have := (h1.trans (hb_step δc fin q b n w buf)).trans
      (oc_read w _ _ ((δc q b (n == 0)).2.1.reverse ++ buf))
    have e : 1 + 1 + (2 * w.length + 1) = 2 * (b :: w).length + 1 := by simp; ring
    rw [e] at this
    simpa [List.reverse_append] using this

theorem oc_drain : ∀ (m : ℕ) (buf : List Bool),
    Runs (ocSpec δc fin) (.run .drain ![[], List.replicate m true, buf, []])
      (.run .fl ![[], [], buf, []]) (m + 1)
  | 0, buf => by sm_step
  | m + 1, buf => by
    have h1 : Runs (ocSpec δc fin) (.run .drain ![[], List.replicate (m + 1) true, buf, []])
        (.run .drain ![[], List.replicate m true, buf, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (oc_drain m buf)

theorem oc_flush : ∀ (z out : List Bool),
    Runs (ocSpec δc fin) (.run .fl ![[], [], z, out]) (.done ![[], [], [], z.reverse ++ out])
      (z.length + 1)
  | [], out => by sm_step
  | b :: z, out => by
    have h1 : Runs (ocSpec δc fin) (.run .fl ![[], [], b :: z, out])
        (.run .fl ![[], [], z, b :: out]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (oc_flush z (b :: out))

variable [Fintype Qc]

/-- **A one-counter transducer with bounded list outputs is a polynomial-time TM2
computation** (counter starting at zero). -/
noncomputable def counterTransducer (q₀ : Qc) (c : ℕ) (hc : ∀ q b z, (δc q b z).2.1.length ≤ c)
    (hf : ∀ q, (fin q).length ≤ c) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (runC δc fin q₀ 0) :=
  computable (ocSpec δc fin) (.rd q₀) 0 3 (runC δc fin q₀ 0)
    (Polynomial.C (c + 3) * Polynomial.X + Polynomial.C (c + 3)) fun w => by
    refine ⟨2 * w.length + 1 + (cntC δc q₀ 0 w + 1) + ((runC δc fin q₀ 0 w).length + 1), ?_, ?_⟩
    · have := runC_length_le δc fin c hc hf q₀ 0 w
      have := cntC_le δc q₀ 0 w
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      push_cast
      nlinarith
    · rw [upd4, upd4']
      have h1 := oc_read δc fin w q₀ 0 []
      rw [List.append_nil] at h1
      have := (h1.trans (oc_drain δc fin _ _)).trans (oc_flush δc fin (runC δc fin q₀ 0 w).reverse [])
      simpa using this

end Counter

/-! ## Unary header -/

inductive UQ | uA | uB (t : Bool) | fl | em
  deriving DecidableEq, Fintype

/-- Stacks: 0 input, 1 buffer, 2 count (unary), 3 output. -/
@[simp] def uSpec : Spec (Fin 4) UQ where
  rd q := match q with
    | .uA => some 0
    | .uB _ => some 0
    | .fl => some 1
    | .em => some 2
  δ q o := match q, o with
    | .uA, none => some (.fl, ![[], [], [], []])
    | .uA, some t => some (.uB t, ![[], [], [], []])
    | .uB _, none => some (.fl, ![[], [], [], []])
    | .uB true, some _ => some (.uA, ![[], [], [true], []])
    | .uB false, some b => some (.uA, ![[], [b], [], []])
    | .fl, some b => some (.fl, ![[], [], [], [b]])
    | .fl, none => some (.em, ![[], [], [], [false]])
    | .em, some _ => some (.em, ![[], [], [], [true]])
    | .em, none => none

/-- The function computed by `unaryHeader`. -/
def uFun (w : List Bool) : List Bool := List.replicate (ticks w) true ++ false :: payload w

theorem u_read : ∀ (w : List Bool) (n : ℕ) (buf : List Bool), ∃ t ≤ w.length + 2,
    Runs uSpec (.run .uA ![w, buf, List.replicate n true, []])
      (.run .fl ![[], (payload w).reverse ++ buf, List.replicate (n + ticks w) true, []]) t
  | [], n, buf => ⟨1, by simp, by sm_step⟩
  | [x], n, buf => by
    have h1 : Runs uSpec (.run .uA ![[x], buf, List.replicate n true, []])
        (.run (.uB x) ![[], buf, List.replicate n true, []]) 1 := by sm_step
    have h2 : Runs uSpec (.run (.uB x) ![[], buf, List.replicate n true, []])
        (.run .fl ![[], (payload [x]).reverse ++ buf, List.replicate (n + ticks [x]) true, []]) 1 := by
      sm_step
    exact ⟨2, by simp, h1.trans h2⟩
  | false :: b :: w, n, buf => by
    have h1 : Runs uSpec (.run .uA ![false :: b :: w, buf, List.replicate n true, []])
        (.run (.uB false) ![b :: w, buf, List.replicate n true, []]) 1 := by sm_step
    have h2 : Runs uSpec (.run (.uB false) ![b :: w, buf, List.replicate n true, []])
        (.run .uA ![w, b :: buf, List.replicate n true, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := u_read w n (b :: buf)
    refine ⟨1 + 1 + t, by simp; omega, ?_⟩
    simpa using (h1.trans h2).trans h3
  | true :: b :: w, n, buf => by
    have h1 : Runs uSpec (.run .uA ![true :: b :: w, buf, List.replicate n true, []])
        (.run (.uB true) ![b :: w, buf, List.replicate n true, []]) 1 := by sm_step
    have h2 : Runs uSpec (.run (.uB true) ![b :: w, buf, List.replicate n true, []])
        (.run .uA ![w, buf, List.replicate (n + 1) true, []]) 1 := by
      sm_step
    obtain ⟨t, ht, h3⟩ := u_read w (n + 1) buf
    refine ⟨1 + 1 + t, by simp; omega, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using (h1.trans h2).trans h3

theorem u_fl : ∀ (z c out : List Bool),
    Runs uSpec (.run .fl ![[], z, c, out]) (.run .em ![[], [], c, false :: (z.reverse ++ out)])
      (z.length + 1)
  | [], c, out => by sm_step
  | b :: z, c, out => by
    have h1 : Runs uSpec (.run .fl ![[], b :: z, c, out]) (.run .fl ![[], z, c, b :: out]) 1 := by
      sm_step
    simpa [Nat.add_comm] using h1.trans (u_fl z c (b :: out))

theorem u_em : ∀ (m : ℕ) (out : List Bool),
    Runs uSpec (.run .em ![[], [], List.replicate m true, out])
      (.done ![[], [], [], List.replicate m true ++ out]) (m + 1)
  | 0, out => by sm_step
  | m + 1, out => by
    have h1 : Runs uSpec (.run .em ![[], [], List.replicate (m + 1) true, out])
        (.run .em ![[], [], List.replicate m true, true :: out]) 1 := by sm_step
    have := h1.trans (u_em m (true :: out))
    simpa [Nat.add_comm, List.replicate_succ'] using this

/-- **Prepending a unary count is a polynomial-time TM2 computation.** -/
noncomputable def unaryHeader : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) uFun :=
  computable uSpec .uA 0 3 uFun (3 * Polynomial.X + 5) fun w => by
    obtain ⟨t, ht, h1⟩ := u_read w 0 []
    simp only [List.append_nil, Nat.zero_add] at h1
    have h2 := u_fl (payload w).reverse (List.replicate (ticks w) true) []
    have h3 := u_em (ticks w) (false :: ((payload w).reverse.reverse ++ []))
    refine ⟨t + ((payload w).reverse.length + 1) + (ticks w + 1), ?_, ?_⟩
    · have := payload_le w
      have := ticks_le w
      simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    · rw [upd4, upd4']
      have := (h1.trans h2).trans h3
      simpa [uFun] using this

end StackMachines

#print axioms StackMachines.counterTransducer
#print axioms StackMachines.unaryHeader
