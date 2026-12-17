import Mathlib
import Readings.hyperbolic
import ComparatorChallenges.TorsionFreeHyperbolic
import Closure.Hyperbolic
import Closure.HyperbolicMalcev

/-! # Target O, family O52: the non-linearity readings and reader C, closed (run 2026-12-17T0227Z).

From the frozen `main` (`type_of%`, never retyped):
* `not_linear`: a group that is word-hyperbolic in the frozen sense (finite `S`, connected `mulCayley S`) and not
  residually finite is not linear over any field: the connected Cayley graph makes `S` generate, and Malcev's
  theorem (`Closure.HyperbolicMalcev`) makes a finitely generated linear group residually finite.
* `A_notLinear`: reader A's second theorem (Theorem 1.1 and "not linear over any commutative field", one group).
* `B_nonlinear_false`: reader B's second theorem is false, since its first conjunct is B's false Theorem 1.1.
* `C_thm`: reader C's reading (word metric through `sInf` over words in `S ∪ S⁻¹`, geodesics as maps `ℕ → G` with
  `d(a i, a j) = |i - j|`, vertex thinness), with its non-linearity conjunct. Bridge: a walk of length `L` in
  `mulCayley S` from `p` to `q` spells a word of length `L` for `p⁻¹ q`, so `dW ≤ dist`; and `dW = 1` gives an edge.
-/

namespace TargetO.Hyperbolic

open OAI.Release075

/-! Non-linearity from the frozen statement. -/

theorem fg_of_hyp {G : Type} [Group G] (h : WordHyperbolic G) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ := by
  obtain ⟨S, hS, hc, -⟩ := h
  exact ⟨hS.toFinset, by rw [Set.Finite.coe_toFinset]; exact closure_of_connected S hc⟩

theorem not_linear {G : Type} [Group G] (h : WordHyperbolic G) (hrf : ¬ Group.ResiduallyFinite G)
    {K : Type*} [Field K] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : ¬ Function.Injective ρ := by
  intro hρ
  obtain ⟨S, hS⟩ := fg_of_hyp h
  exact hrf (Malcev.residuallyFinite_of_injective S hS ρ hρ)

theorem A_notLinear.{u} (H : type_of% @main) : type_of% @ReaderA.readingHyperbolicNotLinear.{u} := by
  obtain ⟨G, _, htf, hh, hrf⟩ := H
  refine ⟨G, _, fun g hg n hn hgn => hg (htf g n hn hgn), A_hyp hh, fun hA => hrf ?_, ?_⟩
  · exact Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} hA
  · intro K _ ⟨n, _, ρ, hρ⟩
    exact not_linear hh hrf ρ hρ

/-- Reader B's second theorem conjoins B's Theorem 1.1, which is false (`B_false`), so it is false too. -/
theorem B_nonlinear_false.{u} : ¬ type_of% @ReaderB.reading_hyperbolic_nonlinear.{u} := by
  rintro ⟨G, _, h, -⟩
  exact B_false ⟨G, _, h⟩

/-! Reader C. -/

section C
variable {G : Type} [Group G]

/-- A walk of length `L` from `p` to `q` in `mulCayley S` spells a word of length `L` in `S ∪ S⁻¹` for `p⁻¹ q`. -/
theorem word_of_walk (S : Set G) {p q : G} (w : (SimpleGraph.mulCayley S).Walk p q) :
    ∃ l : List G, l.length = w.length ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = p⁻¹ * q := by
  induction w with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons a b c hab _ ih =>
    obtain ⟨l, hl, hmem, hprod⟩ := ih
    rw [SimpleGraph.mulCayley_adj] at hab
    refine ⟨(a⁻¹ * b) :: l, by simp [hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases hab.2 with hs | hs
        · exact Or.inl hs
        · right; simpa using hs
      · exact hmem x hx
    · rw [List.prod_cons, hprod]; group

theorem dW_le_length (S : Set G) (hS : S.Finite) {p q : G} (w : (SimpleGraph.mulCayley S).Walk p q) :
    ReaderC.dW hS.toFinset p q ≤ w.length := by
  obtain ⟨l, hl, hmem, hprod⟩ := word_of_walk S w
  unfold ReaderC.dW ReaderC.wordLen
  refine hl ▸ Nat.sInf_le ⟨l, rfl, fun x hx => ?_, hprod⟩
  simpa [Set.Finite.mem_toFinset] using hmem x hx

theorem dW_le_dist (S : Set G) (hS : S.Finite) (hc : (SimpleGraph.mulCayley S).Connected) (p q : G) :
    ReaderC.dW hS.toFinset p q ≤ (SimpleGraph.mulCayley S).dist p q := by
  obtain ⟨w, hw⟩ := (hc.preconnected p q).exists_walk_length_eq_dist
  exact hw ▸ dW_le_length S hS w

/-- `dW = 1` is an edge of `mulCayley S`. -/
theorem adj_of_dW_one (S : Set G) (hS : S.Finite) {p q : G} (h : ReaderC.dW hS.toFinset p q = 1) :
    (SimpleGraph.mulCayley S).Adj p q := by
  have hne : p ≠ q := by
    rintro rfl
    have h0 : ReaderC.dW hS.toFinset p p ≤ 0 := by
      unfold ReaderC.dW ReaderC.wordLen
      exact Nat.sInf_le ⟨[], rfl, by simp, by simp⟩
    omega
  have hmem : 1 ∈ {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ hS.toFinset ∨ x⁻¹ ∈ hS.toFinset) ∧
      l.prod = p⁻¹ * q} := by
    have hne' : {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ hS.toFinset ∨ x⁻¹ ∈ hS.toFinset) ∧
        l.prod = p⁻¹ * q}.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      unfold ReaderC.dW ReaderC.wordLen at h
      rw [he, Nat.sInf_empty] at h
      exact absurd h (by norm_num)
    have := Nat.sInf_mem hne'
    unfold ReaderC.dW ReaderC.wordLen at h
    rwa [h] at this
  obtain ⟨l, hl, hl2, hprod⟩ := hmem
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [List.prod_singleton] at hprod
  subst hprod
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨hne, ?_⟩
  rcases hl2 _ (List.mem_singleton_self _) with hs | hs
  · left; simpa [Set.Finite.mem_toFinset] using hs
  · right; simpa [Set.Finite.mem_toFinset] using hs

/-- A reader-C geodesic is a frozen geodesic walk with the same vertices. -/
theorem geo_of_C (S : Set G) (hS : S.Finite) (hc : (SimpleGraph.mulCayley S).Connected) {x y : G} {n : ℕ}
    {a : ℕ → G} (h : ReaderC.IsGeodesic hS.toFinset x y n a) :
    ∃ p : (SimpleGraph.mulCayley S).Walk x y, Geodesic _ p ∧ ∀ v, v ∈ p.support ↔ ∃ i ≤ n, v = a i := by
  obtain ⟨h0, hn, hd⟩ := h
  subst h0 hn
  have hadj : ∀ i < n, (SimpleGraph.mulCayley S).Adj (a i) (a (i + 1)) := by
    intro i hi
    apply adj_of_dW_one S hS
    have := hd i (by omega) (i + 1) (by omega)
    push_cast at this
    rw [show (i : ℤ) - (i + 1) = -1 by ring, abs_neg, abs_one] at this
    exact_mod_cast this
  refine ⟨walkOf _ a n hadj, ?_, mem_support_walkOf _ a n hadj⟩
  unfold Geodesic
  rw [walkOf_length]
  apply le_antisymm
  · have := hd 0 (Nat.zero_le _) n le_rfl
    push_cast at this
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)] at this
    have h2 := dW_le_dist S hS hc (a 0) (a n)
    omega
  · simpa [walkOf_length] using SimpleGraph.dist_le (walkOf _ a n hadj)

theorem C_hyp (h : WordHyperbolic G) : ReaderC.IsWordHyperbolic G := by
  obtain ⟨S, hS, hc, δ, hthin⟩ := h
  refine ⟨hS.toFinset, by rw [Set.Finite.coe_toFinset]; exact closure_of_connected S hc, δ, ?_⟩
  intro x y z n₁ n₂ n₃ a b c ga gb gc
  obtain ⟨p, gp, sp⟩ := geo_of_C S hS hc ga
  obtain ⟨q, gq, sq⟩ := geo_of_C S hS hc gb
  obtain ⟨r, gr, sr⟩ := geo_of_C S hS hc gc
  obtain ⟨t1, t2, t3⟩ := hthin x y z p q r gp gq gr
  have near : ∀ {m : ℕ} {e : ℕ → G} {s : List G}, (∀ v, v ∈ s ↔ ∃ i ≤ m, v = e i) →
      ∀ v w, w ∈ s → (SimpleGraph.mulCayley S).dist v w ≤ δ → ReaderC.Near hS.toFinset v e m δ := by
    intro m e s hs v w hw hd
    obtain ⟨j, hj, rfl⟩ := (hs w).1 hw
    exact ⟨j, hj, (dW_le_dist S hS hc v (e j)).trans hd⟩
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun k hk => ?_⟩
  · obtain ⟨w, hw | hw, hd⟩ := t1 (a i) ((sp _).2 ⟨i, hi, rfl⟩)
    · exact Or.inl (near sq _ w hw hd)
    · exact Or.inr (near sr _ w hw hd)
  · obtain ⟨w, hw | hw, hd⟩ := t2 (b j) ((sq _).2 ⟨j, hj, rfl⟩)
    · exact Or.inr (near sr _ w hw hd)
    · exact Or.inl (near sp _ w hw hd)
  · obtain ⟨w, hw | hw, hd⟩ := t3 (c k) ((sr _).2 ⟨k, hk, rfl⟩)
    · exact Or.inl (near sp _ w hw hd)
    · exact Or.inr (near sq _ w hw hd)

theorem C_thm (H : type_of% @main) : type_of% @ReaderC.reading_hyperbolic := by
  obtain ⟨G, _, htf, hh, hrf⟩ := H
  refine ⟨G, _, ⟨htf, C_hyp hh, fun hC => hrf ?_⟩, ?_⟩
  · exact Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} hC
  · intro K _ ⟨n, _, ρ, hρ⟩
    exact not_linear hh hrf ρ hρ

end C

end TargetO.Hyperbolic

#print axioms TargetO.Hyperbolic.A_notLinear
#print axioms TargetO.Hyperbolic.C_thm
#print axioms TargetO.Hyperbolic.B_nonlinear_false
