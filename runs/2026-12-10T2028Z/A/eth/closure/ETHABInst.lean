import Closure.ETHAFront
import Closure.ETHBFront

/-!
# Reader A's and reader B's set formulas to reader C's list instance (run 2026-12-10T2028Z, project eth)

For a listing `L` of a set formula `F` (reader A's `Presents`, reader B's `Encodes` data), the list
instance `toC n L` of reader C is a k-CNF when `F` is, has the same satisfying-assignment count, the
same number of clauses, and every variable occurs in it when every variable occurs in `F`.
The input words of readers A and B have length at most `(n + 1) (m + 1) (K + 3)` for `m` clauses of
at most `K` literals.

The core lemmas are stated for `ETHAFront.toC`; `ETHBFront.toC` is definitionally the same map.
-/

namespace ETHABInst

set_option linter.unusedSectionVars false

/-! ## Core lemmas -/

theorem toLit_inj (n : ℕ) : Function.Injective (@ETHAFront.toLit n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [ETHAFront.toLit, ReaderETHC.Lit.mk.injEq] at h
  rw [h.1, h.2]

theorem toFinset_map_toLit {n : ℕ} (c : List (Fin n × Bool)) :
    (c.map ETHAFront.toLit).toFinset = c.toFinset.image ETHAFront.toLit := by
  classical
  ext x; simp

theorem core_sat_iff {n : ℕ} (F : Finset (Finset (Fin n × Bool))) (L : List (List (Fin n × Bool)))
    (hM : ∀ C, C ∈ F ↔ C ∈ L.map List.toFinset) (σ : Fin n → Bool) :
    ReaderETHC.Sat (ETHAFront.toC n L) σ ↔ ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2 := by
  constructor
  · intro h C hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((hM C).1 hC)
    obtain ⟨l', hl', hσ⟩ := h (c.map ETHAFront.toLit) (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact ⟨l, List.mem_toFinset.2 hl, hσ⟩
  · intro h C' hC'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hC'
    obtain ⟨l, hl, hσ⟩ := h c.toFinset ((hM _).2 (List.mem_map.2 ⟨c, hc, rfl⟩))
    exact ⟨ETHAFront.toLit l, List.mem_map.2 ⟨l, List.mem_toFinset.1 hl, rfl⟩, hσ⟩

theorem core_count {n : ℕ} (F : Finset (Finset (Fin n × Bool))) (L : List (List (Fin n × Bool)))
    (hM : ∀ C, C ∈ F ↔ C ∈ L.map List.toFinset) :
    ReaderETHC.countSat (ETHAFront.toC n L) =
      Nat.card {a : Fin n → Bool // ∀ C ∈ F, ∃ l ∈ C, a l.1 = l.2} :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun σ => core_sat_iff F L hM σ))

theorem core_isKCNF {n k : ℕ} (F : Finset (Finset (Fin n × Bool))) (hk : ∀ C ∈ F, C.card ≤ k)
    (L : List (List (Fin n × Bool))) (h1 : (L.map List.toFinset).Nodup) (h2 : ∀ c ∈ L, c.Nodup)
    (hM : ∀ C, C ∈ F ↔ C ∈ L.map List.toFinset) :
    ReaderETHC.IsKCNF k (ETHAFront.toC n L) := by
  classical
  refine ⟨?_, ?_⟩
  · intro C' hC'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hC'
    refine ⟨(h2 c hc).map (toLit_inj n), ?_⟩
    show (c.map (@ETHAFront.toLit n)).length ≤ k
    rw [List.length_map, ← List.toFinset_card_of_nodup (h2 c hc)]
    exact hk _ ((hM _).2 (List.mem_map.2 ⟨c, hc, rfl⟩))
  · have e : (ETHAFront.toC n L).clauses.map List.toFinset =
        (L.map List.toFinset).map (fun s => s.image ETHAFront.toLit) := by
      simp only [ETHAFront.toC, List.map_map]
      exact List.map_congr_left (fun c _ => toFinset_map_toLit c)
    rw [e]
    exact h1.map (Finset.image_injective (toLit_inj n))

theorem core_card {n : ℕ} (F : Finset (Finset (Fin n × Bool))) (L : List (List (Fin n × Bool)))
    (h1 : (L.map List.toFinset).Nodup) (hM : ∀ C, C ∈ F ↔ C ∈ L.map List.toFinset) :
    (ETHAFront.toC n L).clauses.length = F.card := by
  classical
  have hF : F = (L.map List.toFinset).toFinset := by
    ext C; rw [hM C, List.mem_toFinset]
  rw [hF, List.toFinset_card_of_nodup h1]
  simp [ETHAFront.toC]

theorem core_allOccur {n : ℕ} (L : List (List (Fin n × Bool)))
    (h : ∀ v : Fin n, ∃ c ∈ L, ∃ l ∈ c, l.1 = v) :
    ReaderETHC.AllOccur (ETHAFront.toC n L) := by
  intro v
  obtain ⟨c, hc, l, hl, hv⟩ := h v
  exact ⟨c.map ETHAFront.toLit, List.mem_map.2 ⟨c, hc, rfl⟩, ETHAFront.toLit l,
    List.mem_map.2 ⟨l, hl, rfl⟩, hv⟩

theorem flatMap_len_le {α β : Type} (f : α → List β) (w : ℕ) :
    ∀ L : List α, (∀ a ∈ L, (f a).length ≤ w) → (L.flatMap f).length ≤ L.length * w
  | [], _ => by simp
  | a :: L, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := flatMap_len_le f w L (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 := h a List.mem_cons_self
    omega

theorem size_lt_le {n i : ℕ} (h : i < n) : Nat.size i + 2 ≤ n + 1 := by
  have : Nat.size i ≤ i := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem size_self_le (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem arith (n m K X : ℕ) (hX : X ≤ n + 1 + m * (K * (n + 1) + 1)) :
    X ≤ (n + 1) * (m + 1) * (K + 3) := by
  have h1 : m * (K * (n + 1) + 1) ≤ m * ((n + 1) * (K + 3)) :=
    Nat.mul_le_mul_left m (by nlinarith)
  have h2 : n + 1 ≤ (n + 1) * (K + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have e : (n + 1) * (m + 1) * (K + 3) = m * ((n + 1) * (K + 3)) + (n + 1) * (K + 3) := by ring
  omega

/-! Reader A -/
theorem A_isKCNF {n k : ℕ} (F : ReaderETHA.CNF n) (hk : ReaderETHA.IsKCNF k F)
    (L : List (List (ReaderETHA.Literal n))) (hL : ReaderETHA.Presents F L) :
    ReaderETHC.IsKCNF k (ETHAFront.toC n L) :=
  core_isKCNF F hk L hL.2.1 hL.1 hL.2.2

theorem A_count {n : ℕ} (F : ReaderETHA.CNF n) (L : List (List (ReaderETHA.Literal n)))
    (hL : ReaderETHA.Presents F L) :
    ReaderETHC.countSat (ETHAFront.toC n L) = ReaderETHA.numSat F :=
  core_count F L hL.2.2

theorem A_allOccur {n : ℕ} (F : ReaderETHA.CNF n) (L : List (List (ReaderETHA.Literal n)))
    (hL : ReaderETHA.Presents F L) (h : ReaderETHA.AllVarsOccur F) :
    ReaderETHC.AllOccur (ETHAFront.toC n L) := by
  refine core_allOccur L (fun v => ?_)
  obtain ⟨C, hC, b, hb⟩ := h v
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((hL.2.2 C).1 hC)
  exact ⟨c, hc, (v, b), List.mem_toFinset.1 hb, rfl⟩

theorem A_card {n : ℕ} (F : ReaderETHA.CNF n) (L : List (List (ReaderETHA.Literal n)))
    (hL : ReaderETHA.Presents F L) :
    (ETHAFront.toC n L).clauses.length = F.card :=
  core_card F L hL.2.1 hL.2.2

theorem A_encode_len {n K : ℕ} (L : List (List (ReaderETHA.Literal n)))
    (hK : ∀ c ∈ L, c.length ≤ K) :
    (ReaderETHA.encode n L).length ≤ (n + 1) * (L.length + 1) * (K + 3) := by
  apply arith n L.length K
  have hlit : ∀ l : ReaderETHA.Literal n, (ReaderETHA.encLit l).length ≤ n + 1 := by
    intro l
    simp only [ReaderETHA.encLit, ReaderETHA.encNat, List.length_cons, List.length_append,
      List.length_map, ETHABBits.bits_length]
    have := size_lt_le l.1.isLt
    omega
  have hcl : ∀ c ∈ L, (ReaderETHA.encClause c).length ≤ K * (n + 1) + 1 := by
    intro c hc
    simp only [ReaderETHA.encClause, List.length_append, List.length_singleton]
    have := flatMap_len_le ReaderETHA.encLit (n + 1) c (fun l _ => hlit l)
    have := Nat.mul_le_mul_right (n + 1) (hK c hc)
    omega
  have := flatMap_len_le ReaderETHA.encClause (K * (n + 1) + 1) L hcl
  simp only [ReaderETHA.encode, ReaderETHA.encNat, List.length_append, List.length_map,
    ETHABBits.bits_length, List.length_singleton]
  have := size_self_le n
  omega

/-! Reader B -/
theorem B_isKCNF {n k : ℕ} (F : ReaderETHB.CNF n) (hk : ReaderETHB.IsKCNF k F)
    (cs : List (List (ReaderETHB.Lit n))) (h1 : (cs.map List.toFinset).Nodup)
    (h2 : ∀ c ∈ cs, c.Nodup) (h3 : F = (cs.map List.toFinset).toFinset) :
    ReaderETHC.IsKCNF k (ETHBFront.toC n cs) :=
  core_isKCNF F hk cs h1 h2 (fun C => by rw [h3, List.mem_toFinset])

theorem B_count {n : ℕ} (F : ReaderETHB.CNF n) (cs : List (List (ReaderETHB.Lit n)))
    (h3 : F = (cs.map List.toFinset).toFinset) :
    ReaderETHC.countSat (ETHBFront.toC n cs) = ReaderETHB.count F :=
  core_count F cs (fun C => by rw [h3, List.mem_toFinset])

theorem B_allOccur {n : ℕ} (F : ReaderETHB.CNF n) (cs : List (List (ReaderETHB.Lit n)))
    (h3 : F = (cs.map List.toFinset).toFinset) (h : ∀ i, ReaderETHB.Occurs F i) :
    ReaderETHC.AllOccur (ETHBFront.toC n cs) := by
  refine core_allOccur cs (fun v => ?_)
  obtain ⟨C, hC, l, hl, hv⟩ := h v
  rw [h3, List.mem_toFinset] at hC
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hC
  exact ⟨c, hc, l, List.mem_toFinset.1 hl, hv⟩

theorem B_card {n : ℕ} (F : ReaderETHB.CNF n) (cs : List (List (ReaderETHB.Lit n)))
    (h1 : (cs.map List.toFinset).Nodup) (h3 : F = (cs.map List.toFinset).toFinset) :
    (ETHBFront.toC n cs).clauses.length = F.card :=
  core_card F cs h1 (fun C => by rw [h3, List.mem_toFinset])

theorem B_w_len {n K : ℕ} (cs : List (List (ReaderETHB.Lit n)))
    (hK : ∀ c ∈ cs, c.length ≤ K) :
    (ETHBFront.wB n cs).length ≤ (n + 1) * (cs.length + 1) * (K + 3) := by
  apply arith n cs.length K
  have hlit : ∀ l : ReaderETHB.Lit n, (ReaderETHB.encLit l).length ≤ n + 1 := by
    intro l
    simp only [ReaderETHB.encLit, ReaderETHB.encNat, List.length_cons, List.length_append,
      List.length_map, ETHABBits.bits_length, List.length_nil]
    have := size_lt_le l.1.isLt
    omega
  have hcl : ∀ c ∈ cs, (c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).length ≤
      K * (n + 1) + 1 := by
    intro c hc
    simp only [List.length_append, List.length_singleton]
    have := flatMap_len_le ReaderETHB.encLit (n + 1) c (fun l _ => hlit l)
    have := Nat.mul_le_mul_right (n + 1) (hK c hc)
    omega
  have := flatMap_len_le (fun c => c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop])
    (K * (n + 1) + 1) cs hcl
  rw [List.flatMap_def] at this
  simp only [ETHBFront.wB, ReaderETHB.encNat, List.length_append, List.length_map,
    ETHABBits.bits_length, List.length_singleton]
  have := size_self_le n
  omega

end ETHABInst

#print axioms ETHABInst.A_isKCNF
#print axioms ETHABInst.A_count
#print axioms ETHABInst.A_allOccur
#print axioms ETHABInst.A_card
#print axioms ETHABInst.A_encode_len
#print axioms ETHABInst.B_isKCNF
#print axioms ETHABInst.B_count
#print axioms ETHABInst.B_allOccur
#print axioms ETHABInst.B_card
#print axioms ETHABInst.B_w_len
