import Mathlib
import ComparatorChallenges.SidorenkoCounterexample

/-! # Target O, family O67: amplification by tensor (categorical) powers (run 2026-12-10T0628Z).

For the categorical product `F × G` (adjacent iff both coordinates are adjacent), homomorphisms `H → F × G`
are pairs of homomorphisms and ordered adjacent pairs of `F × G` are pairs of ordered adjacent pairs, so both
the frozen `homDensity H ·` and the frozen `edgeDensity ·` are multiplicative. Iterating on the frozen host
`G` gives hosts with `t = t(H,G)^k`, `p = p(G)^k`, and `t(H,G)/p(G)^66 < 1` makes `t < c p^66` for large `k`. -/

namespace Closure.SidorenkoAmpLemmas

open OAI.SidorenkoCounterexample

/-- Categorical (tensor) product of simple graphs. -/
def tensor {V W : Type*} (G : SimpleGraph V) (G' : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ G'.Adj x.2 y.2
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := fun _ h => G.irrefl h.1

/-- Ordered adjacent pairs. -/
def pairs {V : Type*} (G : SimpleGraph V) : Type _ := {p : V × V // G.Adj p.1 p.2}

theorem card_pairs {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card (pairs G) = 2 * Nat.card G.edgeSet := by
  classical
  have := Fintype.ofFinite V
  have e : pairs G ≃ G.Dart :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun d => ⟨d.toProd, d.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_twice_card_edges,
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

theorem edgeDensity_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    edgeDensity G = (Nat.card (pairs G) : ℝ) / (Nat.card V : ℝ) ^ 2 := by
  rw [card_pairs, edgeDensity]; push_cast; ring

theorem homCount_tensor {U V W : Type*} (H : SimpleGraph U) (G : SimpleGraph V) (G' : SimpleGraph W) :
    homCount H (tensor G G') = homCount H G * homCount H G' := by
  unfold homCount
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun f => (⟨fun u => (f.1 u).1, fun a b h => (f.2 a b h).1⟩,
        ⟨fun u => (f.1 u).2, fun a b h => (f.2 a b h).2⟩)
      invFun := fun fg => ⟨fun u => (fg.1.1 u, fg.2.1 u), fun a b h => ⟨fg.1.2 a b h, fg.2.2 a b h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem pairs_tensor {V W : Type*} (G : SimpleGraph V) (G' : SimpleGraph W) :
    Nat.card (pairs (tensor G G')) = Nat.card (pairs G) * Nat.card (pairs G') := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨(p.1.1.1, p.1.2.1), p.2.1⟩, ⟨(p.1.1.2, p.1.2.2), p.2.2⟩)
      invFun := fun ab => ⟨((ab.1.1.1, ab.2.1.1), (ab.1.1.2, ab.2.1.2)), ⟨ab.1.2, ab.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem homDensity_tensor {U V W : Type*} (H : SimpleGraph U) (G : SimpleGraph V) (G' : SimpleGraph W) :
    homDensity H (tensor G G') = homDensity H G * homDensity H G' := by
  unfold homDensity
  rw [homCount_tensor, Nat.card_prod]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

theorem edgeDensity_tensor {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (G' : SimpleGraph W) :
    edgeDensity (tensor G G') = edgeDensity G * edgeDensity G' := by
  rw [edgeDensity_eq, edgeDensity_eq, edgeDensity_eq, pairs_tensor, Nat.card_prod]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

theorem homCount_comap {U V W : Type*} (H : SimpleGraph U) (G : SimpleGraph V) (e : V ≃ W) :
    homCount H (G.comap e.symm) = homCount H G :=
  Nat.card_congr
    { toFun := fun f => ⟨fun u => e.symm (f.1 u), fun a b h => f.2 a b h⟩
      invFun := fun f => ⟨fun u => e (f.1 u), fun a b h => by simpa using f.2 a b h⟩
      left_inv := fun f => Subtype.ext (funext fun u => by simp)
      right_inv := fun f => Subtype.ext (funext fun u => by simp) }

theorem pairs_comap {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    Nat.card (pairs (G.comap e.symm)) = Nat.card (pairs G) :=
  Nat.card_congr
    { toFun := fun p => ⟨(e.symm p.1.1, e.symm p.1.2), p.2⟩
      invFun := fun p => ⟨(e p.1.1, e p.1.2), by simpa [SimpleGraph.comap_adj] using p.2⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun p => Subtype.ext (by simp) }

theorem homDensity_comap {U V W : Type*} (H : SimpleGraph U) (G : SimpleGraph V) (e : V ≃ W) :
    homDensity H (G.comap e.symm) = homDensity H G := by
  unfold homDensity
  rw [homCount_comap, Nat.card_congr e.symm]

theorem edgeDensity_comap {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (e : V ≃ W) :
    edgeDensity (G.comap e.symm) = edgeDensity G := by
  rw [edgeDensity_eq, edgeDensity_eq, pairs_comap, Nat.card_congr e.symm]

/-- Tensor powers of a host on `Fin m`, transported to `Fin n`. -/
theorem power {U : Type*} (H : SimpleGraph U) {m : ℕ} (G : SimpleGraph (Fin m)) (hm : 0 < m) :
    ∀ k : ℕ, ∃ (n : ℕ) (F : SimpleGraph (Fin n)), 0 < n ∧
      homDensity H F = homDensity H G ^ (k + 1) ∧ edgeDensity F = edgeDensity G ^ (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨m, G, hm, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨n, F, hn, h1, h2⟩ := ih
    refine ⟨n * m, (tensor F G).comap finProdFinEquiv.symm, Nat.mul_pos hn hm, ?_, ?_⟩
    · rw [homDensity_comap, homDensity_tensor, h1]; ring
    · rw [edgeDensity_comap, edgeDensity_tensor, h2]; ring

/-- Amplification from the frozen statement, in the frozen densities. -/
theorem amp (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    ∀ c : ℝ, 0 < c → ∃ (n : ℕ) (F : SimpleGraph (Fin n)), 0 < n ∧
      0 < edgeDensity F ∧ homDensity H F < c * edgeDensity F ^ 66 := by
  intro c hc
  obtain ⟨m, hm, G, ⟨u, v, huv⟩, hlt⟩ := hF
  have hE : (0 : ℝ) < (Nat.card G.edgeSet : ℝ) := by
    have : Nonempty G.edgeSet := ⟨⟨s(u, v), huv⟩⟩
    exact_mod_cast Nat.card_pos
  have hmR : (0 : ℝ) < (Nat.card (Fin m) : ℝ) := by simp [hm]
  have hp : 0 < edgeDensity G := by unfold edgeDensity; positivity
  have ht : 0 ≤ homDensity H G := by unfold homDensity; positivity
  set q := edgeDensity G ^ 66 with hqdef
  have hq : 0 < q := pow_pos hp _
  set r := homDensity H G / q with hrdef
  have hr0 : 0 ≤ r := div_nonneg ht hq.le
  have hr1 : r < 1 := (div_lt_one hq).mpr hlt
  have htr : homDensity H G = r * q := by rw [hrdef, div_mul_cancel₀ _ hq.ne']
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc hr1
  obtain ⟨n, F, hn, h1, h2⟩ := power H G hm k
  refine ⟨n, F, hn, by rw [h2]; exact pow_pos hp _, ?_⟩
  have hq' : (edgeDensity G ^ (k + 1)) ^ 66 = q ^ (k + 1) := by
    rw [hqdef, ← pow_mul, ← pow_mul, mul_comm]
  rw [h1, h2, htr, mul_pow, hq']
  have : r ^ (k + 1) < c := lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ k)) hk
  exact mul_lt_mul_of_pos_right this (pow_pos hq _)

end Closure.SidorenkoAmpLemmas

namespace Closure.SidorenkoAmpLemmas
open OAI.SidorenkoCounterexample Filter Topology

/-- Blow-up: each vertex replaced by an independent set of size `s`. -/
def blowup {V : Type*} (G : SimpleGraph V) (s : ℕ) : SimpleGraph (V × Fin s) where
  Adj x y := G.Adj x.1 y.1
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := fun _ h => G.irrefl h

theorem homCount_blowup {U V : Type*} [Finite U] (H : SimpleGraph U) (G : SimpleGraph V) (s : ℕ) :
    homCount H (blowup G s) = homCount H G * s ^ Nat.card U := by
  unfold homCount
  have hc : s ^ Nat.card U = Nat.card (U → Fin s) := by simp [Nat.card_fun]
  rw [hc, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun f => (⟨fun u => (f.1 u).1, fun a b h => f.2 a b h⟩, fun u => (f.1 u).2)
      invFun := fun fg => ⟨fun u => (fg.1.1 u, fg.2 u), fun a b h => fg.1.2 a b h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem pairs_blowup {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    Nat.card (pairs (blowup G s)) = Nat.card (pairs G) * s ^ 2 := by
  have hc : s ^ 2 = Nat.card (Fin s × Fin s) := by simp [sq]
  rw [hc, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨(p.1.1.1, p.1.2.1), p.2⟩, (p.1.1.2, p.1.2.2))
      invFun := fun ab => ⟨((ab.1.1.1, ab.2.1), (ab.1.1.2, ab.2.2)), ab.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem inj_le_hom {U V : Type*} [Finite V] (H : SimpleGraph U) (G : SimpleGraph V) [Finite U] :
    Nat.card {f : U → V // Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)} ≤
      homCount H G :=
  Nat.card_le_card_of_injective (fun f => ⟨f.1, f.2.2⟩) (fun f g h => Subtype.ext (by have := congrArg Subtype.val h; exact this))

instance pairs_finite {V : Type*} [Finite V] (G : SimpleGraph V) : Finite (pairs G) := by
  unfold pairs; infer_instance

theorem pairs_lt {m : ℕ} (G : SimpleGraph (Fin m)) (u : Fin m) :
    Nat.card (pairs G) < m ^ 2 := by
  have := Finite.card_subtype_lt (p := fun q : Fin m × Fin m => G.Adj q.1 q.2) (x := (u, u)) (G.irrefl)
  simpa [pairs, sq] using this


theorem tail {N : ℕ} {r q d I : ℝ} (hr0 : 0 ≤ r) (hN : 34 ≤ N) (hq : 0 ≤ q) (hqd : q ≤ d ^ 66)
    (hs : r ≤ (1 - (1 - r) / 2) * (1 - 34 / (N : ℝ)) ^ 35) (hI : I ≤ r * q * (N : ℝ) ^ 35) :
    I ≤ (1 - (1 - r) / 2) * (N.descFactorial 35 : ℝ) * d ^ 66 := by
  have hNR : (34 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hdf : ((N - 34 : ℕ) : ℝ) ^ 35 ≤ (N.descFactorial 35 : ℝ) := by
    have := Nat.pow_sub_le_descFactorial N 35
    have h' : N + 1 - 35 = N - 34 := by omega
    rw [h'] at this
    exact_mod_cast this
  rw [Nat.cast_sub hN] at hdf
  push_cast at hdf
  have hθ : 0 ≤ 1 - (1 - r) / 2 := by linarith
  have hrN : r * (N : ℝ) ^ 35 ≤ (1 - (1 - r) / 2) * (N.descFactorial 35 : ℝ) := by
    have h1 : (1 - 34 / (N : ℝ)) ^ 35 * (N : ℝ) ^ 35 = ((N : ℝ) - 34) ^ 35 := by
      rw [← mul_pow]; congr 1; field_simp
    have hs' : r * (N : ℝ) ^ 35 ≤ (1 - (1 - r) / 2) * (1 - 34 / (N : ℝ)) ^ 35 * (N : ℝ) ^ 35 :=
      mul_le_mul_of_nonneg_right hs (pow_nonneg hNpos.le 35)
    rw [mul_assoc, h1] at hs'
    calc _ ≤ _ := hs'
      _ ≤ _ := mul_le_mul_of_nonneg_left hdf hθ
  have hD : (0 : ℝ) ≤ (1 - (1 - r) / 2) * (N.descFactorial 35 : ℝ) := mul_nonneg hθ (Nat.cast_nonneg _)
  calc I ≤ r * q * (N : ℝ) ^ 35 := hI
    _ = (r * (N : ℝ) ^ 35) * q := by ring
    _ ≤ ((1 - (1 - r) / 2) * (N.descFactorial 35 : ℝ)) * q := mul_le_mul_of_nonneg_right hrN hq
    _ ≤ ((1 - (1 - r) / 2) * (N.descFactorial 35 : ℝ)) * d ^ 66 := mul_le_mul_of_nonneg_left hqd hD

set_option maxHeartbeats 1000000 in
/-- Injective supersaturation fails, in the frozen notation: blow-ups of the frozen host. -/
theorem inj_fail (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    ∃ pStar : ℝ, 0 < pStar ∧ pStar < 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ (n : ℕ → ℕ) (F : ∀ s, SimpleGraph (Fin (n s))), Tendsto n atTop atTop ∧
        Tendsto (fun s => (Nat.card (F s).edgeSet : ℝ) / ((n s).choose 2 : ℝ)) atTop (𝓝 pStar) ∧
        ∀ᶠ s in atTop,
          (Nat.card {f : PatternVertex → Fin (n s) //
              Function.Injective f ∧ ∀ a b, H.Adj a b → (F s).Adj (f a) (f b)} : ℝ) ≤
            (1 - δ) * ((n s).descFactorial 35 : ℝ) *
              ((Nat.card (F s).edgeSet : ℝ) / ((n s).choose 2 : ℝ)) ^ 66 := by
  obtain ⟨m, hm, G, ⟨u, v, huv⟩, hlt⟩ := hF
  have hm2 : 2 ≤ m := by
    have := G.ne_of_adj huv
    by_contra h
    push_neg at h
    interval_cases m
    exact this (Subsingleton.elim _ _)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  set e2 : ℕ := Nat.card (pairs G) with he2
  have he2pos : (0 : ℝ) < e2 := by
    have : Nonempty (pairs G) := ⟨⟨(u, v), huv⟩⟩
    exact_mod_cast Nat.card_pos
  have hpe : edgeDensity G = (e2 : ℝ) / (m : ℝ) ^ 2 := by rw [edgeDensity_eq]; simp [he2]
  have hp : 0 < edgeDensity G := by rw [hpe]; positivity
  have hp1 : edgeDensity G < 1 := by
    rw [hpe, div_lt_one (by positivity)]
    exact_mod_cast pairs_lt G u
  have ht : 0 ≤ homDensity H G := by unfold homDensity; positivity
  set q := edgeDensity G ^ 66 with hqdef
  have hq : 0 < q := pow_pos hp _
  set r := homDensity H G / q with hrdef
  have hr0 : 0 ≤ r := div_nonneg ht hq.le
  have hr1 : r < 1 := (div_lt_one hq).mpr hlt
  have htr : homDensity H G = r * q := by rw [hrdef, div_mul_cancel₀ _ hq.ne']
  -- edge counts
  have hE : ∀ s : ℕ, (Nat.card ((blowup G (s + 1)).comap
      (finProdFinEquiv (m := m) (n := s + 1)).symm).edgeSet : ℝ) = e2 * ((s : ℝ) + 1) ^ 2 / 2 := by
    intro s
    have h1 := card_pairs ((blowup G (s + 1)).comap (finProdFinEquiv (m := m) (n := s + 1)).symm)
    rw [pairs_comap, pairs_blowup] at h1
    have h2 : ((e2 * (s + 1) ^ 2 : ℕ) : ℝ) = ((2 * Nat.card ((blowup G (s + 1)).comap
      (finProdFinEquiv (m := m) (n := s + 1)).symm).edgeSet : ℕ) : ℝ) := by rw [h1]
    push_cast at h2
    linarith
  have hC : ∀ s : ℕ, (((m * (s + 1)).choose 2 : ℕ) : ℝ) = m * ((s : ℝ) + 1) * (m * ((s : ℝ) + 1) - 1) / 2 := by
    intro s
    rw [Nat.cast_choose_two]; push_cast; ring
  have hd : ∀ s : ℕ, (Nat.card ((blowup G (s + 1)).comap
      (finProdFinEquiv (m := m) (n := s + 1)).symm).edgeSet : ℝ) / (((m * (s + 1)).choose 2 : ℕ) : ℝ)
      = (e2 / m) / (m - 1 / ((s : ℝ) + 1)) := by
    intro s
    rw [hE, hC]
    have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have h3 : (1 : ℝ) < m * ((s : ℝ) + 1) := by nlinarith
    have h4 : (0 : ℝ) < m - 1 / ((s : ℝ) + 1) := by
      rw [sub_pos, div_lt_iff₀ hs]; linarith
    have h5 : (m : ℝ) - 1 / ((s : ℝ) + 1) = (m * ((s : ℝ) + 1) - 1) / ((s : ℝ) + 1) := by
      field_simp
    rw [h5]
    have : (m : ℝ) * ((s : ℝ) + 1) - 1 ≠ 0 := by linarith
    field_simp
  have hpm : edgeDensity G = (e2 / m) / m := by rw [hpe, div_div, sq]
  refine ⟨edgeDensity G, hp, hp1, (1 - r) / 2, by linarith, fun s => m * (s + 1),
    fun s => (blowup G (s + 1)).comap finProdFinEquiv.symm, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun s => by simp only [id]; nlinarith) tendsto_id
  · simp only [hd]
    rw [hpm]
    refine Tendsto.div tendsto_const_nhds ?_ (by positivity)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (m : ℝ)
  · have hN : Tendsto (fun s : ℕ => m * (s + 1)) atTop atTop :=
      tendsto_atTop_mono (fun s => by simp only [id]; nlinarith) tendsto_id
    have hg : Tendsto (fun s : ℕ => (1 - (1 - r) / 2) * (1 - 34 / ((m * (s + 1) : ℕ) : ℝ)) ^ 35)
        atTop (𝓝 ((1 - (1 - r) / 2) * (1 - 0) ^ 35)) :=
      tendsto_const_nhds.mul
        (((tendsto_const_div_atTop_nhds_zero_nat 34).comp hN).const_sub 1 |>.pow 35)
    have hlim : r < (1 - (1 - r) / 2) * (1 - 0) ^ 35 := by norm_num; linarith
    filter_upwards [hg.eventually (lt_mem_nhds hlim), hN.eventually (eventually_ge_atTop 34)]
      with s hs hs34
    set N : ℕ := m * (s + 1) with hNdef
    have hNR : (34 : ℝ) ≤ N := by exact_mod_cast hs34
    have hNpos : (0 : ℝ) < N := by linarith
    -- injective count ≤ hom count = t N^35
    have hinj := inj_le_hom H ((blowup G (s + 1)).comap (finProdFinEquiv (m := m) (n := s + 1)).symm)
    rw [homCount_comap, homCount_blowup] at hinj
    have hV : Nat.card PatternVertex = 35 := by simp
    rw [hV] at hinj
    have hhom : (homCount H G : ℝ) = homDensity H G * (m : ℝ) ^ 35 := by
      unfold homDensity; rw [hV]; simp only [Nat.card_fin]
      field_simp
    have hinjR : (Nat.card {f : PatternVertex → Fin N //
        Function.Injective f ∧ ∀ a b, H.Adj a b →
          ((blowup G (s + 1)).comap (finProdFinEquiv (m := m) (n := s + 1)).symm).Adj (f a) (f b)} : ℝ)
        ≤ r * q * (N : ℝ) ^ 35 := by
      have := (Nat.cast_le (α := ℝ)).mpr hinj
      push_cast at this
      rw [hhom, htr] at this
      have hNc : (N : ℝ) = m * ((s : ℝ) + 1) := by rw [hNdef]; push_cast; ring
      rw [hNc]
      calc _ ≤ _ := this
        _ = _ := by ring
    -- d ≥ p
    have hdp : edgeDensity G ≤ (e2 / m) / (m - 1 / ((s : ℝ) + 1)) := by
      rw [hpm]
      have hs : (0 : ℝ) < (s : ℝ) + 1 := Nat.cast_add_one_pos s
      have h4 : (0 : ℝ) < m - 1 / ((s : ℝ) + 1) := by
        rw [sub_pos, div_lt_iff₀ hs]
        have h1s : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
        calc (1 : ℝ) < 2 * 1 := by norm_num
          _ ≤ m * ((s : ℝ) + 1) := mul_le_mul hmR h1s (by norm_num) (by linarith)
      have h5 : (0 : ℝ) ≤ 1 / ((s : ℝ) + 1) := (one_div_pos.mpr hs).le
      exact div_le_div_of_nonneg_left (div_nonneg he2pos.le (by linarith)) h4 (by linarith)
    have hd' := hd s
    refine le_trans ?_ (le_of_eq (congrArg
      (fun x : ℝ => (1 - (1 - r) / 2) * (N.descFactorial 35 : ℝ) * x ^ 66) hd').symm)
    have hq66 : q ≤ ((e2 / m) / (m - 1 / ((s : ℝ) + 1))) ^ 66 := by
      rw [hqdef]; exact pow_le_pow_left₀ hp.le hdp 66
    exact tail hr0 hs34 hq.le hq66 hs.le hinjR

end Closure.SidorenkoAmpLemmas
