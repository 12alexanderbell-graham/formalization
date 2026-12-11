import C3.ParseA

/-! # X3 helper (run 2026-12-11T1828Z): reader A's `inputC` as a list of naturals, and the parser

`inputC k N q t a j z = (natsC k N q t a j z).flatMap encNat` (`inputC_eq`): `k, N, q, t`, the `a i r` row by row,
the `j i`, then for each `z i l` its sign bit and its absolute value. The parser reads the numbers of the string
(`ParseProof.nums`), clamps the dimensions (`1 ≤ N, k, q`; `N, k, t` at most the length of the string) and builds the
frozen decoder's input (`parseP`). On `inputC k N q t a j z` with `1 ≤ k, N, q` and `t ≤` the length it is
`(toSamplesC a j, z)` (`parseP_inputC`). -/

namespace C3

namespace ParseProof

open QL ReaderLat3A

/-- The sign bit that `encInt` writes. -/
def sgnC (z : ℤ) : ℕ := if z < 0 then 1 else 0

/-- The numbers of `inputC`, in order. -/
def natsC (k N q t : ℕ) (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ) : List ℕ :=
  [k, N, q, t] ++ (List.ofFn fun i => List.ofFn fun r => ((a i r : ℕ))).flatten ++ List.ofFn (fun i => (j i : ℕ)) ++
    (List.ofFn fun i => (List.ofFn fun l => [sgnC (z i l), (z i l).natAbs]).flatten).flatten

theorem flatMap_ofFn_flatten {n : ℕ} (f : Fin n → List ℕ) :
    (List.ofFn f).flatten.flatMap encNat = (List.finRange n).flatMap fun i => (f i).flatMap encNat := by
  rw [← List.flatMap_id', List.flatMap_assoc, List.ofFn_eq_map, List.flatMap_map]

theorem flatMap_ofFn {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).flatMap encNat = (List.finRange n).flatMap fun i => encNat (f i) := by
  rw [List.ofFn_eq_map, List.flatMap_map]

theorem inputC_eq (k N q t : ℕ) (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ) :
    inputC k N q t a j z = (natsC k N q t a j z).flatMap encNat := by
  simp only [natsC, List.flatMap_append, flatMap_ofFn_flatten, flatMap_ofFn, inputC, encInt, sgnC,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- An entry of a flattened list of blocks of one length. -/
theorem getElem?_flatten_ofFn {α : Type} {c : ℕ} :
    ∀ {n : ℕ} (f : Fin n → List α), (∀ i, (f i).length = c) → ∀ (i : Fin n) (r : ℕ), r < c →
      (List.ofFn f).flatten[i * c + r]? = (f i)[r]?
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, f, hf, i, r, hr => by
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero => simpa using List.getElem?_append_left (by rw [hf]; exact hr)
    | succ i =>
      rw [Fin.val_succ, List.getElem?_append_right (by rw [hf, Nat.add_mul]; omega), hf,
        show (i.1 + 1) * c + r - c = i * c + r by rw [Nat.add_mul]; omega]
      exact getElem?_flatten_ofFn (fun i => f i.succ) (fun i => hf _) i r hr

theorem length_flatten_ofFn {α : Type} {c n : ℕ} (f : Fin n → List α) (hf : ∀ i, (f i).length = c) :
    (List.ofFn f).flatten.length = n * c := by
  simp [List.length_flatten, Function.comp_def, hf, List.sum_replicate]

theorem get_app_right {α : Type} {l₁ l₂ : List α} {n : ℕ} (m : ℕ) (h : l₁.length = n) :
    (l₁ ++ l₂)[n + m]? = l₂[m]? := by
  rw [List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left]

section
variable {k N q t : ℕ} (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ)

theorem lenA : (List.ofFn fun i => List.ofFn fun r => ((a i r : ℕ))).flatten.length = N * k :=
  length_flatten_ofFn _ (fun _ => List.length_ofFn)

theorem lenZ (i : Fin N) : (List.ofFn fun l => [sgnC (z i l), (z i l).natAbs]).flatten.length = N * 2 :=
  length_flatten_ofFn _ (fun _ => rfl)

theorem length_natsC : (natsC k N q t a j z).length = 4 + N * k + N + N * (N * 2) := by
  simp only [natsC, List.length_append, List.length_cons, List.length_nil, List.length_ofFn, lenA,
    length_flatten_ofFn _ (lenZ z)]

theorem natsC_a (i : Fin N) (r : Fin k) : (natsC k N q t a j z)[4 + i * k + r]? = some (a i r : ℕ) := by
  have hlt : i * k + r < N * k := by
    have hi := i.2; have hr := r.2
    calc i * k + r < i * k + k := by omega
      _ = (i + 1) * k := by ring
      _ ≤ N * k := Nat.mul_le_mul_right _ hi
  rw [natsC, List.append_assoc, List.append_assoc, show 4 + i * k + r = 4 + (i * k + r) by omega,
    get_app_right (n := 4) _ rfl, List.getElem?_append_left (by rw [lenA]; exact hlt),
    getElem?_flatten_ofFn _ (fun _ => List.length_ofFn) i r r.2]
  simp

theorem natsC_j (i : Fin N) : (natsC k N q t a j z)[4 + N * k + i]? = some (j i : ℕ) := by
  rw [natsC, List.append_assoc, List.append_assoc, show 4 + N * k + i = 4 + (N * k + i) by omega,
    get_app_right (n := 4) _ rfl, get_app_right (n := N * k) _ (lenA a), List.getElem?_append_left (by simp)]
  simp

theorem natsC_z (i l : Fin N) (e : ℕ) (he : e < 2) :
    (natsC k N q t a j z)[4 + N * k + N + i * (N * 2) + (l * 2 + e)]? =
      [sgnC (z i l), (z i l).natAbs][e]? := by
  have hl2 : l * 2 + e < N * 2 := by have := l.2; omega
  rw [natsC, List.append_assoc, List.append_assoc,
    show 4 + N * k + N + i * (N * 2) + (l * 2 + e) = 4 + (N * k + (N + (i * (N * 2) + (l * 2 + e)))) by omega,
    get_app_right (n := 4) _ rfl, get_app_right (n := N * k) _ (lenA a), get_app_right (n := N) _ List.length_ofFn,
    getElem?_flatten_ofFn _ (lenZ z) i _ hl2, getElem?_flatten_ofFn (c := 2) (fun l => [sgnC (z i l), (z i l).natAbs]) (fun l => rfl) l e he]

end

end ParseProof

end C3
