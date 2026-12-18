-- Copy of runs/2026-12-03T2228Z/O/threestate/bridges/OrderedPoi.lean (run 2026-12-18T0827Z): imports retargeted from the comparator challenge (and its closure modules) to OpenAI's library module OAI.Probability.ThreeState.Main; otherwise verbatim.
import Closure.ThreeStateOrderedL

/-!
# Bridge A, Poisson model (O152 `threestate`, run 2026-12-03T2228Z): Lemma fnd:ordered

`bridgeA_poi_closure` proves the named Prop `ThreeStateClosure.BridgeA_poi`: reader A's ordered Poisson
advantage `ReaderA.advGW d lam` (lists, extinct subtrees included, a real `tsum`) equals the frozen
`OAI.ThreeState.poissonAdvantage d hd lam h` (unordered `Multiset` observations). Same route as the regular
bridge (bridges/Ordered.lean, module `Closure.ThreeStateOrdered`), with countable fibres:
* `phiGW` forgets the order of children (lists to multisets); `GG` is reader A's recursion on multisets;
  `likGW_eq_GG`: the ordered likelihood is constant on fibres.
* `law_fib_poi` (pushforward): the frozen law of `o` is the `tsum` of reader A's likelihoods over the fibre of
  `o`; `list_fib` reindexes a product of fibre `tsum`s over a list; `poisOff_apply` identifies the frozen
  Poisson masses with reader A's `poisMass`.
* `advantage_eq_tsum` (aggregation with a possibly infinite fibre count `fibCount`): a fibre count `⊤` forces
  the likelihood to vanish (the frozen law is a PMF), and the two real `tsum`s are compared through `ℝ≥0∞`
  (`ENNReal.tsum_toReal_eq`), so no summability is needed.
-/

open scoped ENNReal Classical

noncomputable section

namespace ThreeStateOrderedPoi

open OAI.ThreeState ThreeStateOrdered

/-! ## Forgetful map and multiset likelihood -/

/-- Forget the order of children: a list of subtree observations becomes their multiset. -/
def phiGW : (k : ℕ) → ReaderA.ObsGW k → Observation k
  | 0, t => t
  | k + 1, t => (((show List (ReaderA.ObsGW k) from t).map (phiGW k) : List (Observation k)) :
      Multiset (Observation k))

theorem phiGW_succ (k : ℕ) (t : List (ReaderA.ObsGW k)) :
    phiGW (k + 1) t = ((t.map (phiGW k) : List (Observation k)) : Multiset (Observation k)) := rfl

/-- Reader A's Poisson recursion read on multisets. -/
def GG (d lam : ℝ) : (k : ℕ) → Observation k → Fin 3 → ℝ
  | 0, o, s => if (show Fin 3 from o) = s then 1 else 0
  | k + 1, o, s => ReaderA.poisMass d (Multiset.card (show Multiset (Observation k) from o)) *
      ((show Multiset (Observation k) from o).map
        (fun y => ∑ j, ReaderA.K lam s j * GG d lam k y j)).prod

theorem GG_succ (d lam : ℝ) (k : ℕ) (m : Multiset (Observation k)) (s : Fin 3) :
    GG d lam (k + 1) m s = ReaderA.poisMass d (Multiset.card m) *
      (m.map (fun y => ∑ j, ReaderA.K lam s j * GG d lam k y j)).prod := rfl

theorem likGW_eq_GG (d lam : ℝ) : ∀ (k : ℕ) (t : ReaderA.ObsGW k) (s : Fin 3),
    ReaderA.likGW d lam k t s = GG d lam k (phiGW k t) s
  | 0, t, s => rfl
  | k + 1, t, s => by
    revert t
    show ∀ t : List (ReaderA.ObsGW k),
      ReaderA.likGW d lam (k + 1) t s = GG d lam (k + 1) (phiGW (k + 1) t) s
    intro t
    show ReaderA.poisMass d t.length *
        (t.map (fun c => ∑ j, ReaderA.K lam s j * ReaderA.likGW d lam k c j)).prod =
      GG d lam (k + 1) ((t.map (phiGW k) : List (Observation k)) : Multiset (Observation k)) s
    rw [GG_succ, Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card, List.length_map,
      List.map_map]
    simp only [Function.comp_def, likGW_eq_GG d lam k]

theorem poisMass_nonneg (d : ℝ) (n : ℕ) : 0 ≤ ReaderA.poisMass d n :=
  MeasureTheory.measureReal_nonneg

theorem GG_nonneg (d : ℝ) {lam : ℝ} (h : Admissible lam) :
    ∀ (k : ℕ) (o : Observation k) (s : Fin 3), 0 ≤ GG d lam k o s
  | 0, o, s => by
    show 0 ≤ (if (show Fin 3 from o) = s then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  | k + 1, o, s => by
    rw [GG_succ d lam k o s]
    refine mul_nonneg (poisMass_nonneg d _) (Multiset.prod_nonneg fun x hx => ?_)
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
    exact Finset.sum_nonneg fun j _ => mul_nonneg (K_nonneg h s j) (GG_nonneg d h k y j)

theorem likGW_nonneg (d : ℝ) {lam : ℝ} (h : Admissible lam) (k : ℕ) (t : ReaderA.ObsGW k)
    (s : Fin 3) : 0 ≤ ReaderA.likGW d lam k t s := by
  rw [likGW_eq_GG]; exact GG_nonneg d h _ _ _

/-- The frozen Poisson offspring masses are reader A's `poisMass`. -/
theorem poisOff_apply (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    poissonOffspring d hd n = ENNReal.ofReal (ReaderA.poisMass d n) := by
  rw [show ReaderA.poisMass d n = Real.exp (-((d.toNNReal : NNReal) : ℝ)) *
      ((d.toNNReal : NNReal) : ℝ) ^ n / (Nat.factorial n : ℝ) from
    ProbabilityTheory.poissonMeasure_real_singleton _ _, Real.coe_toNNReal d hd]
  rfl

/-! ## Pushforward over lists -/

theorem cons_injective {F : Type*} : Function.Injective (fun p : F × List F => p.1 :: p.2) :=
  fun _ _ hp => Prod.ext (List.cons.inj hp).1 (List.cons.inj hp).2

/-- A product of fibre sums over a list is the sum over lists in the fibre. -/
theorem prod_fib {F O : Type*} (φ : F → O) (w : F → ℝ≥0∞) (q : O → ℝ≥0∞)
    (hq : ∀ y, q y = ∑' t, if φ t = y then w t else 0) :
    ∀ l : List O, (l.map q).prod = ∑' x : List F, if x.map φ = l then (x.map w).prod else 0
  | [] => by
    rw [tsum_eq_single []]
    · simp
    · intro x hx
      rw [if_neg]
      intro h0; exact hx (List.map_eq_nil_iff.1 h0)
  | y :: l => by
    rw [List.map_cons, List.prod_cons, prod_fib φ w q hq l, hq y, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    symm
    rw [← (cons_injective (F := F)).tsum_eq (f := fun x : List F =>
      if x.map φ = y :: l then (x.map w).prod else 0) ?_, ENNReal.tsum_prod']
    · refine tsum_congr fun t => tsum_congr fun x => ?_
      simp only [List.map_cons, List.prod_cons, List.cons.injEq]
      by_cases h1 : φ t = y <;> by_cases h2 : x.map φ = l <;> simp [h1, h2]
    · intro x hx
      cases x with
      | nil => exact absurd (by simp) hx
      | cons a x => exact ⟨(a, x), rfl⟩

theorem list_fib {F O : Type*} (φ : F → O) (w : F → ℝ≥0∞) (q : O → ℝ≥0∞)
    (hq : ∀ y, q y = ∑' t, if φ t = y then w t else 0) (g : List O → ℝ≥0∞) :
    ∑' l : List O, g l * (l.map q).prod = ∑' x : List F, g (x.map φ) * (x.map w).prod := by
  simp_rw [prod_fib φ w q hq, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (x.map φ)]
  · simp
  · intro l hl
    rw [if_neg (Ne.symm hl), mul_zero]

theorem law_fib_poi (d lam : ℝ) (μ : PMF ℕ) (hμ : ∀ n, μ n = ENNReal.ofReal (ReaderA.poisMass d n))
    (h : Admissible lam) : ∀ (k : ℕ) (s : Fin 3) (o : Observation k),
    observedLaw μ lam h k s o =
      ∑' t : ReaderA.ObsGW k,
        if phiGW k t = o then ENNReal.ofReal (ReaderA.likGW d lam k t s) else 0
  | 0, s, o => by
    revert o
    show ∀ o : ReaderA.ObsGW 0, (observedLaw μ lam h 0 s) o =
      ∑' t : ReaderA.ObsGW 0,
        if phiGW 0 t = o then ENNReal.ofReal (ReaderA.likGW d lam 0 t s) else 0
    intro o
    rw [tsum_eq_single o]
    · rw [if_pos (show phiGW 0 o = o from rfl)]
      revert o
      show ∀ o : Fin 3, (PMF.pure s : PMF (Fin 3)) o = ENNReal.ofReal (if o = s then 1 else 0)
      intro o
      rw [PMF.pure_apply]
      split_ifs <;> simp_all
    · intro t ht
      exact if_neg ht
  | k + 1, s, o => by
    have ih := law_fib_poi d lam μ hμ h k
    set q := (channelPMF lam h s).bind (observedLaw μ lam h k) with hq
    have hqa : ∀ y, q y = ∑' t : ReaderA.ObsGW k, if phiGW k t = y then
        ENNReal.ofReal (∑ j, ReaderA.K lam s j * ReaderA.likGW d lam k t j) else 0 := by
      intro y
      rw [hq, PMF.bind_apply]
      simp_rw [ih, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun t => ?_
      split_ifs
      · rw [ENNReal.ofReal_sum_of_nonneg
          (fun j _ => mul_nonneg (K_nonneg h s j) (likGW_nonneg d h k t j)), tsum_fintype]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (K_nonneg h s j), channelPMF_apply]
      · simp
    have hlaw : observedLaw μ lam h (k + 1) s =
        μ.bind fun n => (iidList q n).map
          (fun xs : List (Observation k) => (xs : Multiset (Observation k))) := by
      rw [observedLaw]
      rfl
    have main : ∀ m : Multiset (Observation k),
        (μ.bind fun n => (iidList q n).map
          (fun xs : List (Observation k) => (xs : Multiset (Observation k)))) m =
          ∑' x : List (ReaderA.ObsGW k),
            ((if m = ((x.map (phiGW k) : List (Observation k)) : Multiset (Observation k))
                then 1 else 0) * μ (x.map (phiGW k)).length) *
              (x.map fun t => ENNReal.ofReal
                (∑ j, ReaderA.K lam s j * ReaderA.likGW d lam k t j)).prod := by
      intro m
      rw [PMF.bind_apply]
      simp_rw [PMF.map_apply, iidList_apply, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      have step : ∀ l : List (Observation k),
          (∑' n, μ n * (if m = (l : Multiset (Observation k)) then
            (if l.length = n then (l.map q).prod else 0) else 0)) =
          ((if m = (l : Multiset (Observation k)) then 1 else 0) * μ l.length) *
            (l.map q).prod := by
        intro l
        rw [tsum_eq_single l.length]
        · by_cases hm : m = (l : Multiset (Observation k)) <;> simp [hm, mul_comm]
        · intro n hn
          rw [if_neg (Ne.symm hn)]
          split_ifs <;> simp
      simp_rw [step]
      exact list_fib (phiGW k) _ q hqa _
    rw [hlaw]
    refine (main o).trans (tsum_congr fun x => ?_)
    show _ = if phiGW (k + 1) x = o then ENNReal.ofReal (ReaderA.poisMass d x.length *
      (x.map fun c => ∑ j, ReaderA.K lam s j * ReaderA.likGW d lam k c j).prod) else 0
    rw [phiGW_succ k x, List.length_map, hμ, ENNReal.ofReal_mul (poisMass_nonneg d _),
      ThreeStateClosure.ofReal_list_prod _ x (fun c _ => Finset.sum_nonneg
        (fun j _ => mul_nonneg (K_nonneg h s j) (likGW_nonneg d h k c j)))]
    by_cases h3 : o = ((x.map (phiGW k) : List (Observation k)) : Multiset (Observation k))
    · split_ifs with h4 h5 h5
      · rw [one_mul]
      · exact absurd h4.symm h5
      · exact absurd h3 h4
      · exact absurd h3 h4
    · split_ifs with h4 h5 h5
      · exact absurd h4 h3
      · exact absurd h4 h3
      · exact absurd h5.symm h3
      · rw [zero_mul, zero_mul]

/-! ## Aggregation with countable fibres -/

/-- The number of ordered observations over `o`, in `ℝ≥0∞`. -/
def fibCount {F α : Type*} (φ : F → α) (o : α) : ℝ≥0∞ := ∑' t, if φ t = o then 1 else 0

theorem term_eq {α : Type*} (law : Spin → PMF α) (o : α) (n : ℝ) (hn0 : 0 ≤ n) (L : Fin 3 → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hlaw : ∀ i, law i o = ENNReal.ofReal (n * L i)) :
    (marginal law o).toReal * ((∑ i, |posterior law o i - 1 / 3|) / 2) =
      n * ReaderA.advTerm L := by
  have hu : ∀ i : Spin, uniformSpin i = ENNReal.ofReal (1 / 3) := by
    intro i
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [uniformSpin, PMF.ofFintype_apply]
  set A := ReaderA.atomProb L with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hL i)
  have hm : marginal law o = ENNReal.ofReal (n * A) := by
    rw [marginal, PMF.bind_apply, tsum_fintype]
    simp_rw [hlaw, hu]
    rw [hA, ReaderA.atomProb, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hn0 (mul_nonneg (by norm_num) (hL i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hmr : (marginal law o).toReal = n * A := by
    rw [hm, ENNReal.toReal_ofReal (mul_nonneg hn0 hA0)]
  have hlr : ∀ i, (law i o).toReal = n * L i := by
    intro i
    rw [hlaw, ENNReal.toReal_ofReal (mul_nonneg hn0 (hL i))]
  unfold ReaderA.advTerm
  by_cases hz : n * A = 0
  · rw [hmr, hz, zero_mul, ← hA, ← mul_assoc, hz, zero_mul]
  · have hApos : 0 < A := by
      rcases (mul_ne_zero_iff.1 hz) with ⟨_, h2⟩
      exact lt_of_le_of_ne hA0 (Ne.symm h2)
    have hnne : n ≠ 0 := (mul_ne_zero_iff.1 hz).1
    have hm0 : marginal law o ≠ 0 := by
      rw [hm]; intro h0
      rw [ENNReal.ofReal_eq_zero] at h0
      have : 0 < n * A := lt_of_le_of_ne (mul_nonneg hn0 hA0) (Ne.symm hz)
      linarith
    have hpost : ∀ i, posterior law o i = 1 / 3 * L i / A := by
      intro i
      unfold posterior
      rw [if_neg hm0, hlr, hmr]
      field_simp
    rw [hmr]
    simp only [ReaderA.tv, ReaderA.posterior, ReaderA.unif, hpost, ← hA, if_pos hApos]
    ring

theorem advTerm_nonneg (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) : 0 ≤ ReaderA.advTerm L :=
  mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hL i))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem real_tsum_eq {β : Type*} (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑' b, f b = (∑' b, ENNReal.ofReal (f b)).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun b => (ENNReal.toReal_ofReal (hf b)).symm

/-- Aggregation: if the frozen law at `o` is the (possibly infinite) fibre count times `L o`, the frozen
advantage is the real `tsum` of reader A's terms over the ordered observations. -/
theorem advantage_eq_tsum {α F : Type*} (law : Spin → PMF α) (φ : F → α)
    (L : α → Fin 3 → ℝ) (hL : ∀ o i, 0 ≤ L o i)
    (hlaw : ∀ i o, law i o = fibCount φ o * ENNReal.ofReal (L o i)) :
    advantage law = ∑' t, ReaderA.advTerm (L (φ t)) := by
  have htop : ∀ o, fibCount φ o = ⊤ → ∀ i, L o i = 0 := by
    intro o hN i
    by_contra hne
    have hpos : 0 < L o i := lt_of_le_of_ne (hL o i) (Ne.symm hne)
    have := PMF.apply_ne_top (law i) o
    rw [hlaw, hN, ENNReal.top_mul (ENNReal.ofReal_pos.2 hpos).ne'] at this
    exact this rfl
  have hlaw' : ∀ i o, law i o = ENNReal.ofReal ((fibCount φ o).toReal * L o i) := by
    intro i o
    rw [hlaw]
    by_cases hN : fibCount φ o = ⊤
    · rw [htop o hN i]; simp
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hN]
  have hterm : ∀ o, (marginal law o).toReal * ((∑ i, |posterior law o i - 1 / 3|) / 2) =
      (fibCount φ o).toReal * ReaderA.advTerm (L o) := fun o =>
    term_eq law o _ ENNReal.toReal_nonneg (L o) (hL o) (fun i => hlaw' i o)
  have hx : ∀ o, ENNReal.ofReal ((fibCount φ o).toReal * ReaderA.advTerm (L o)) =
      fibCount φ o * ENNReal.ofReal (ReaderA.advTerm (L o)) := by
    intro o
    by_cases hN : fibCount φ o = ⊤
    · have h0 : ReaderA.advTerm (L o) = 0 := by
        simp [ReaderA.advTerm, ReaderA.atomProb, htop o hN]
      rw [h0]; simp
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hN]
  unfold advantage
  simp_rw [hterm]
  rw [real_tsum_eq _ (fun o => mul_nonneg ENNReal.toReal_nonneg (advTerm_nonneg _ (hL o))),
    real_tsum_eq _ (fun t => advTerm_nonneg _ (hL (φ t)))]
  congr 1
  simp_rw [hx, fibCount, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single (φ t)]
  · simp
  · intro o ho
    rw [if_neg (Ne.symm ho), zero_mul]

/-! ## The bridge -/

theorem law_eq_poi (d lam : ℝ) (μ : PMF ℕ)
    (hμ : ∀ n, μ n = ENNReal.ofReal (ReaderA.poisMass d n)) (h : Admissible lam)
    (k : ℕ) (s : Fin 3) (o : Observation k) :
    observedLaw μ lam h k s o = fibCount (phiGW k) o * ENNReal.ofReal (GG d lam k o s) := by
  rw [law_fib_poi d lam μ hμ h k s o, fibCount, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun t => ?_
  split_ifs with ht
  · rw [one_mul, likGW_eq_GG, ht]
  · rw [zero_mul]

theorem advGW_eq (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : Admissible lam) (ℓ : ℕ) :
    ReaderA.advGW d lam ℓ = poissonAdvantage d hd lam h ℓ := by
  unfold ReaderA.advGW poissonAdvantage poissonLaw
  rw [advantage_eq_tsum _ (phiGW ℓ) (GG d lam ℓ) (GG_nonneg d h ℓ)
    (fun i o => law_eq_poi d lam _ (poisOff_apply d _) h ℓ i o)]
  refine tsum_congr fun t => ?_
  rw [show ReaderA.likGW d lam ℓ t = GG d lam ℓ (phiGW ℓ t) from funext (likGW_eq_GG d lam ℓ t)]

/-- The bridge `ThreeStateClosure.BridgeA_poi`, verbatim body. -/
theorem bridgeA_poi : ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    ReaderA.advGW d lam = OAI.ThreeState.poissonAdvantage d hd lam h :=
  fun d hd lam h => funext (advGW_eq d hd lam h)

/-- The named Prop of the closure, proved. -/
theorem bridgeA_poi_closure : ThreeStateClosure.BridgeA_poi := bridgeA_poi

/-- Reader B's Poisson bridge, from the closure's proved equivalence `bridge_poi_A_iff_B`. -/
theorem bridgeB_poi : ThreeStateClosure.BridgeB_poi :=
  ThreeStateClosure.bridge_poi_A_iff_B.1 bridgeA_poi_closure

/-- Readers A and B, Poisson tree: reconstruction above the Kesten–Stigum threshold, now unconditional. -/
theorem closure_A_sup_poisson_uncond :
    type_of% (ThreeStateClosure.closure_A_sup_poisson bridgeA_poi_closure) :=
  ThreeStateClosure.closure_A_sup_poisson bridgeA_poi_closure

theorem closure_B_sup_poisson_uncond :
    type_of% (ThreeStateClosure.closure_B_sup_poisson bridgeA_poi_closure) :=
  ThreeStateClosure.closure_B_sup_poisson bridgeA_poi_closure

end ThreeStateOrderedPoi

#print axioms ThreeStateOrderedPoi.bridgeA_poi
#print axioms ThreeStateOrderedPoi.bridgeA_poi_closure
#print axioms ThreeStateOrderedPoi.bridgeB_poi
#print axioms ThreeStateOrderedPoi.closure_A_sup_poisson_uncond
#print axioms ThreeStateOrderedPoi.closure_B_sup_poisson_uncond
