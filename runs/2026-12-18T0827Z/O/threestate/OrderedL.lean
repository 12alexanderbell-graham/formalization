-- Copy of runs/2026-12-03T2228Z/O/threestate/bridges/Ordered.lean (run 2026-12-18T0827Z): imports retargeted from the comparator challenge (and its closure modules) to OpenAI's library module OAI.Probability.ThreeState.Main; otherwise verbatim.
import Readings.threestate
import OAI.Probability.ThreeState.Main
import Closure.ThreeStateSupL

/-!
# Bridge A, regular model (O152 `threestate`, run 2026-12-03T2228Z): Lemma fnd:ordered

`bridgeA_reg` proves the named Prop `ThreeStateClosure.BridgeA_reg` (closure/Closure.lean, and its copy
closure/ClosureSup.lean): reader A's ordered advantage `ReaderA.advReg b lam` (tuples `Fin b → …`) equals the
frozen `OAI.ThreeState.regularAdvantage b lam h` (unordered `Multiset` observations). Via the closure's proved
`bridge_reg_A_iff_B` it also gives `BridgeB_reg` (`bridgeB_reg`).

Route.
* `iidList_apply`: the frozen `iidList p n` is the product law on lists of length `n`.
* `phi`: the forgetful map from ordered to unordered observations (tuples to multisets, recursively);
  `G`: reader A's recursion read on multisets; `lik_eq_G`: `likReg = G ∘ phi`, so the ordered likelihood is
  constant on the fibres of `phi` (invariance under reordering children).
* `law_fib` (pushforward): the frozen law of an unordered observation `o` is the sum of reader A's
  likelihoods over the fibre `phi⁻¹ {o}` (induction on depth; `fib_prod` reindexes the product of fibre sums,
  `List.ofFn` identifies lists of length `b` with tuples). `law_eq`: hence it is the fibre size times `G o`.
* `advantage_eq` (general aggregation lemma): if `law i o = #(φ⁻¹{o}) · L o i` with `L ≥ 0` for a map `φ`
  from a finite type, then the frozen advantage is `∑ t, advTerm (L (φ t))` (posterior constant on fibres,
  null atoms weighted by zero on both sides).
-/

open scoped ENNReal Classical

noncomputable section

namespace ThreeStateOrdered

open OAI.ThreeState

/-! ## The frozen i.i.d. list law, pointwise -/

theorem map_cons_apply {α : Type*} (μ : PMF (List α)) (a x : α) (xs : List α) :
    (μ.map (List.cons a)) (x :: xs) = if a = x then μ xs else 0 := by
  rw [PMF.map_apply]
  by_cases ha : a = x
  · subst ha
    rw [if_pos rfl, tsum_eq_single xs]
    · simp
    · intro l hl
      simp [Ne.symm hl]
  · rw [if_neg ha]
    refine ENNReal.tsum_eq_zero.2 fun l => ?_
    simp [Ne.symm ha]

theorem map_cons_nil {α : Type*} (μ : PMF (List α)) (a : α) :
    (μ.map (List.cons a)) [] = 0 := by
  rw [PMF.map_apply]
  simp

theorem iidList_apply {α : Type*} (p : PMF α) : ∀ (n : ℕ) (l : List α),
    iidList p n l = if l.length = n then (l.map p).prod else 0
  | 0, [] => by simp [iidList]
  | 0, x :: xs => by simp [iidList]
  | n + 1, [] => by
    rw [iidList, PMF.bind_apply]
    simp
  | n + 1, x :: xs => by
    rw [iidList, PMF.bind_apply]
    simp_rw [map_cons_apply]
    rw [tsum_eq_single x (fun a ha => by simp [ha]), if_pos rfl, iidList_apply p n xs]
    simp only [List.length_cons, add_left_inj, List.map_cons, List.prod_cons]
    split_ifs <;> simp

/-! ## The forgetful map and the multiset likelihood -/

/-- Forget the order of children: a tuple of subtree observations becomes their multiset. -/
def phi (b : ℕ) : (k : ℕ) → ReaderA.ObsReg b k → Observation k
  | 0, t => t
  | k + 1, t => ((List.ofFn fun c => phi b k ((show Fin b → ReaderA.ObsReg b k from t) c) :
      List (Observation k)) : Multiset (Observation k))

theorem phi_succ (b k : ℕ) (t : Fin b → ReaderA.ObsReg b k) :
    phi b (k + 1) t =
      ((List.ofFn fun c => phi b k (t c) : List (Observation k)) : Multiset (Observation k)) := rfl

/-- The likelihood of an unordered observation (reader A's recursion, over a multiset). -/
def G (lam : ℝ) : (k : ℕ) → Observation k → Fin 3 → ℝ
  | 0, o, s => if (show Fin 3 from o) = s then 1 else 0
  | k + 1, o, s => ((show Multiset (Observation k) from o).map
      (fun y => ∑ j, ReaderA.K lam s j * G lam k y j)).prod

theorem G_succ (lam : ℝ) (k : ℕ) (m : Multiset (Observation k)) (s : Fin 3) :
    G lam (k + 1) m s = (m.map (fun y => ∑ j, ReaderA.K lam s j * G lam k y j)).prod := rfl

/-- Reader A's ordered likelihood depends only on the unordered observation (Lemma fnd:ordered). -/
theorem lik_eq_G (b : ℕ) (lam : ℝ) : ∀ (k : ℕ) (t : ReaderA.ObsReg b k) (s : Fin 3),
    ReaderA.likReg b lam k t s = G lam k (phi b k t) s
  | 0, t, s => rfl
  | k + 1, t, s => by
    have ht : ReaderA.likReg b lam (k + 1) t s = ∏ c : Fin b, ∑ j, ReaderA.K lam s j *
        ReaderA.likReg b lam k ((show Fin b → ReaderA.ObsReg b k from t) c) j := rfl
    rw [ht, phi_succ b k t, G_succ, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      List.prod_ofFn]
    simp only [Function.comp_def, lik_eq_G b lam k]

theorem K_nonneg {lam : ℝ} (h : Admissible lam) (i j : Fin 3) : 0 ≤ ReaderA.K lam i j := by
  unfold ReaderA.K
  obtain ⟨h1, h2⟩ := h
  split_ifs <;> linarith

theorem G_nonneg {lam : ℝ} (h : Admissible lam) : ∀ (k : ℕ) (o : Observation k) (s : Fin 3),
    0 ≤ G lam k o s
  | 0, o, s => by
    show 0 ≤ (if (show Fin 3 from o) = s then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  | k + 1, o, s => by
    rw [G_succ lam k o s]
    apply Multiset.prod_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
    exact Finset.sum_nonneg fun j _ => mul_nonneg (K_nonneg h s j) (G_nonneg h k y j)

theorem lik_nonneg (b : ℕ) {lam : ℝ} (h : Admissible lam) (k : ℕ) (t : ReaderA.ObsReg b k)
    (s : Fin 3) : 0 ≤ ReaderA.likReg b lam k t s := by
  rw [lik_eq_G]; exact G_nonneg h _ _ _

theorem channelPMF_apply {lam : ℝ} (h : Admissible lam) (i j : Fin 3) :
    channelPMF lam h i j = ENNReal.ofReal (ReaderA.K lam i j) := by
  simp [channelPMF, PMF.ofFintype_apply, channel, ReaderA.K]

/-! ## Pushforward: the frozen law is reader A's law pushed forward along `phi` -/

/-- A product of fibre sums, summed over tuples of fibre labels, is the sum over tuples. -/
theorem fib_prod {F O : Type*} [Fintype F] (n : ℕ) (φ : F → O) (w : F → ℝ≥0∞)
    (g : (Fin n → O) → ℝ≥0∞) :
    ∑' u : Fin n → O, g u * ∏ c, ∑ t, (if φ t = u c then w t else 0)
      = ∑ x : Fin n → F, g (fun c => φ (x c)) * ∏ c, w (x c) := by
  have h1 : ∀ u : Fin n → O, g u * ∏ c, ∑ t, (if φ t = u c then w t else 0)
      = ∑' x : Fin n → F,
          if (fun c => φ (x c)) = u then g (fun c => φ (x c)) * ∏ c, w (x c) else 0 := by
    intro u
    rw [tsum_fintype, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_ite_zero]
    by_cases hx : (fun c => φ (x c)) = u
    · subst hx; simp
    · rw [if_neg hx, if_neg, mul_zero]
      intro hall; exact hx (funext fun c => hall c (Finset.mem_univ c))
  simp_rw [h1]
  rw [ENNReal.tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tsum_eq_single (fun c => φ (x c))]
  · simp
  · intro u hu; rw [if_neg (Ne.symm hu)]

theorem law_fib (b : ℕ) (lam : ℝ) (h : Admissible lam) : ∀ (k : ℕ) (s : Fin 3) (o : Observation k),
    observedLaw (PMF.pure b) lam h k s o =
      ∑ t : ReaderA.ObsReg b k,
        if phi b k t = o then ENNReal.ofReal (ReaderA.likReg b lam k t s) else 0
  | 0, s, o => by
    revert o
    show ∀ o : ReaderA.ObsReg b 0, (observedLaw (PMF.pure b) lam h 0 s) o =
      ∑ t : ReaderA.ObsReg b 0,
        if phi b 0 t = o then ENNReal.ofReal (ReaderA.likReg b lam 0 t s) else 0
    intro o
    rw [Finset.sum_eq_single o]
    · rw [if_pos (show phi b 0 o = o from rfl)]
      revert o
      show ∀ o : Fin 3, (PMF.pure s : PMF (Fin 3)) o = ENNReal.ofReal (if o = s then 1 else 0)
      intro o
      rw [PMF.pure_apply]
      split_ifs <;> simp_all
    · intro t _ ht
      exact if_neg ht
    · intro hn; exact absurd (Finset.mem_univ _) hn
  | k + 1, s, o => by
    have ih := law_fib b lam h k
    set q := (channelPMF lam h s).bind (observedLaw (PMF.pure b) lam h k) with hq
    have hqa : ∀ y, q y = ∑ t : ReaderA.ObsReg b k, if phi b k t = y then
        ENNReal.ofReal (∑ j, ReaderA.K lam s j * ReaderA.likReg b lam k t j) else 0 := by
      intro y
      rw [hq, PMF.bind_apply, tsum_fintype]
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [ENNReal.ofReal_sum_of_nonneg
          (fun j _ => mul_nonneg (K_nonneg h s j) (lik_nonneg b h k t j))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (K_nonneg h s j), channelPMF_apply]
      · simp
    have hlaw : observedLaw (PMF.pure b) lam h (k + 1) s =
        (iidList q b).map (fun xs : List (Observation k) => (xs : Multiset (Observation k))) := by
      rw [observedLaw, PMF.pure_bind]
      rfl
    have main : ∀ m : Multiset (Observation k),
        ((iidList q b).map (fun xs : List (Observation k) => (xs : Multiset (Observation k)))) m =
          ∑ x : Fin b → ReaderA.ObsReg b k,
            (if m = ((List.ofFn fun c => phi b k (x c) : List (Observation k)) :
                Multiset (Observation k)) then 1 else 0) *
              ∏ c, ENNReal.ofReal (∑ j, ReaderA.K lam s j * ReaderA.likReg b lam k (x c) j) := by
      intro m
      rw [PMF.map_apply]
      simp_rw [iidList_apply]
      rw [← (List.ofFn_injective (n := b) (α := Observation k)).tsum_eq (f := fun l : List (Observation k) =>
        if m = (l : Multiset (Observation k)) then
          (if l.length = b then (l.map q).prod else 0) else 0) ?_]
      swap
      · intro l hl
        have hlen : l.length = b := by
          by_contra hc; apply hl; simp [hc]
        subst hlen
        exact ⟨l.get, List.ofFn_get l⟩
      refine (tsum_congr fun u => ?_).trans (fib_prod b (phi b k)
        (fun t => ENNReal.ofReal (∑ j, ReaderA.K lam s j * ReaderA.likReg b lam k t j))
        (fun u => if m = ((List.ofFn u : List (Observation k)) : Multiset (Observation k))
          then 1 else 0))
      rw [List.length_ofFn, if_pos rfl, List.map_ofFn, List.prod_ofFn]
      simp only [Function.comp_apply, hqa]
      split_ifs <;> simp
    rw [hlaw]
    refine (main o).trans ?_
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun x => ?_
    rw [Equiv.refl_apply, ← ENNReal.ofReal_prod_of_nonneg (fun c _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (K_nonneg h s j) (lik_nonneg b h k (x c) j)))]
    show _ = if phi b (k + 1) x = o then
      ENNReal.ofReal (∏ c : Fin b, ∑ j, ReaderA.K lam s j * ReaderA.likReg b lam k (x c) j) else 0
    rw [phi_succ b k x]
    by_cases h3 : o = ((List.ofFn fun c => phi b k (x c) : List (Observation k)) :
        Multiset (Observation k))
    · split_ifs with h4 h5 h5
      · rw [one_mul]
      · exact absurd h4.symm h5
      · exact absurd h3 h4
      · exact absurd h3 h4
    · split_ifs with h4 h5 h5
      · exact absurd h4 h3
      · exact absurd h4 h3
      · exact absurd h5.symm h3
      · rw [zero_mul]

/-! ## Aggregation: the advantage over a pushforward with fibre-constant likelihood -/

/-- If the frozen law at every atom `o` is the fibre size times a likelihood `L o`, then the frozen
advantage is reader A's sum over the ordered observations. -/
theorem advantage_eq {α F : Type*} [Fintype F] (law : Spin → PMF α) (φ : F → α)
    (L : α → Fin 3 → ℝ) (hL : ∀ o i, 0 ≤ L o i)
    (hlaw : ∀ i o, law i o =
      ((Finset.univ.filter fun t => φ t = o).card : ℝ≥0∞) * ENNReal.ofReal (L o i)) :
    advantage law = ∑ t, ReaderA.advTerm (L (φ t)) := by
  have hu : ∀ i : Spin, uniformSpin i = ENNReal.ofReal (1 / 3) := by
    intro i
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [uniformSpin, PMF.ofFintype_apply]
  have hterm : ∀ o, (marginal law o).toReal * ((∑ i, |posterior law o i - 1 / 3|) / 2) =
      ((Finset.univ.filter fun t => φ t = o).card : ℝ) * ReaderA.advTerm (L o) := by
    intro o
    set n : ℝ := ((Finset.univ.filter fun t => φ t = o).card : ℝ) with hn
    set A := ReaderA.atomProb (L o) with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hL o i)
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hm : marginal law o = ENNReal.ofReal (n * A) := by
      rw [marginal, PMF.bind_apply, tsum_fintype]
      simp_rw [hlaw, hu]
      rw [ENNReal.ofReal_mul hn0, hn, ENNReal.ofReal_natCast, hA, ReaderA.atomProb,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num) (hL o i)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (by norm_num)]
      ring
    have hmr : (marginal law o).toReal = n * A := by
      rw [hm, ENNReal.toReal_ofReal (mul_nonneg hn0 hA0)]
    have hlr : ∀ i, (law i o).toReal = n * L o i := by
      intro i
      rw [hlaw, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hL o i)]
    unfold ReaderA.advTerm
    by_cases hz : n * A = 0
    · rw [hmr, hz, zero_mul, ← mul_assoc, hz, zero_mul]
    · have hnA : 0 < n * A := lt_of_le_of_ne (mul_nonneg hn0 hA0) (Ne.symm hz)
      have hApos : 0 < A := by
        rcases (mul_ne_zero_iff.1 hz) with ⟨h1, h2⟩
        exact lt_of_le_of_ne hA0 (Ne.symm h2)
      have hnne : n ≠ 0 := (mul_ne_zero_iff.1 hz).1
      have hm0 : marginal law o ≠ 0 := by
        rw [hm]; intro h0
        rw [ENNReal.ofReal_eq_zero] at h0
        linarith
      have hpost : ∀ i, posterior law o i = 1 / 3 * L o i / A := by
        intro i
        unfold posterior
        rw [if_neg hm0, hlr, hmr]
        field_simp
      rw [hmr]
      simp only [ReaderA.tv, ReaderA.posterior, ReaderA.unif, hpost, ← hA, if_pos hApos]
      ring
  unfold advantage
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.univ.image φ) ?_]
  · rw [Finset.sum_comp (fun o => ReaderA.advTerm (L o)) φ]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [nsmul_eq_mul]
  · intro o ho
    have : (Finset.univ.filter fun t => φ t = o) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ht; exact ho (Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩)
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]

/-! ## The bridge -/

/-- Fibre form of the frozen regular law. -/
theorem law_eq (b : ℕ) (lam : ℝ) (h : Admissible lam) (k : ℕ) (s : Fin 3) (o : Observation k) :
    observedLaw (PMF.pure b) lam h k s o =
      ((Finset.univ.filter fun t => phi b k t = o).card : ℝ≥0∞) * ENNReal.ofReal (G lam k o s) := by
  rw [law_fib b lam h k s o]
  have : ∀ t, (if phi b k t = o then ENNReal.ofReal (ReaderA.likReg b lam k t s) else 0) =
      if phi b k t = o then ENNReal.ofReal (G lam k o s) else 0 := by
    intro t; split_ifs with ht
    · rw [lik_eq_G, ht]
    · rfl
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

theorem advReg_eq (b : ℕ) (lam : ℝ) (h : Admissible lam) (ℓ : ℕ) :
    ReaderA.advReg b lam ℓ = regularAdvantage b lam h ℓ := by
  unfold ReaderA.advReg regularAdvantage regularLaw
  rw [advantage_eq (observedLaw (PMF.pure b) lam h ℓ) (phi b ℓ) (G lam ℓ) (G_nonneg h ℓ)
    (fun i o => law_eq b lam h ℓ i o)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show ReaderA.likReg b lam ℓ t = G lam ℓ (phi b ℓ t) from funext (lik_eq_G b lam ℓ t)]

/-- The bridge `ThreeStateClosure.BridgeA_reg`, verbatim body. -/
theorem bridgeA_reg : ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    ReaderA.advReg b lam = OAI.ThreeState.regularAdvantage b lam h :=
  fun b _ lam h => funext (advReg_eq b lam h)

/-- The named Prop of the closure, proved. -/
theorem bridgeA_reg_closure : ThreeStateClosure.BridgeA_reg := bridgeA_reg

/-- Reader B's regular bridge, from the closure's proved equivalence `bridge_reg_A_iff_B`. -/
theorem bridgeB_reg : ThreeStateClosure.BridgeB_reg :=
  ThreeStateClosure.bridge_reg_A_iff_B.1 bridgeA_reg

/-- Readers A and B, regular tree: reconstruction above the Kesten–Stigum threshold, now unconditional. -/
theorem closure_A_sup_regular_uncond :
    type_of% (ThreeStateClosure.closure_A_sup_regular bridgeA_reg_closure) :=
  ThreeStateClosure.closure_A_sup_regular bridgeA_reg_closure

theorem closure_B_sup_regular_uncond :
    type_of% (ThreeStateClosure.closure_B_sup_regular bridgeA_reg_closure) :=
  ThreeStateClosure.closure_B_sup_regular bridgeA_reg_closure

end ThreeStateOrdered

#print axioms ThreeStateOrdered.bridgeA_reg
#print axioms ThreeStateOrdered.bridgeA_reg_closure
#print axioms ThreeStateOrdered.bridgeB_reg
#print axioms ThreeStateOrdered.closure_A_sup_regular_uncond
#print axioms ThreeStateOrdered.closure_B_sup_regular_uncond
