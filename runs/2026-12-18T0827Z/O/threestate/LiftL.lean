-- Copy of runs/2026-12-04T2028Z/O/threestateC/Lift.lean (run 2026-12-18T0827Z): imports retargeted from the comparator challenge (and its closure modules) to OpenAI's library module OAI.Probability.ThreeState.Main; otherwise verbatim.
import Closure.ThreeStateEncL

/-!
# Reader C's advantage equals reader B's (O152 `threestate`, run 2026-12-04T2028Z)

`advC_eq_advB`: for every nonnegative offspring weight and admissible `λ`, reader C's advantage (a sum over
labelled finite sets of words, posterior as a ratio of sums over labelled sets with the same observation)
equals reader B's `advE` (a sum over ordered observations, likelihood by recursion, interior spins summed
out).

Route. `lifts ℓ o`: the finite set of full labelled trees whose observation is `o` (`mem_lifts`). `lik_eq`:
reader B's likelihood is the sum of `wt` over the lifts with root spin `s` (the product of the children's
sums is the sum over tuples of lifts, `sum_listProd`). `enc` (file `Enc.lean`) is a bijection from full
labelled trees onto reader C's labelled sets, carrying weight, observation and root spin; so reader C's
posterior sums are sums over lifts (`postC_enc`), and the advantage is regrouped by observation
(`Equiv.sigmaFiberEquiv`).
-/

open scoped ENNReal
open Finset

namespace ThreeStateC

/-! ## Products of finite sets along a list -/

/-- `a :: l` from the pair `(a, l)`. -/
def consEmb (α : Type) : α × List α ↪ List α :=
  ⟨fun p => p.1 :: p.2, by
    rintro ⟨a, l⟩ ⟨b, m⟩ h
    simp only [List.cons.injEq] at h
    rw [h.1, h.2]⟩

@[simp] theorem consEmb_apply (α : Type) (p : α × List α) : consEmb α p = p.1 :: p.2 := rfl

/-- The lists whose `i`-th entry lies in the `i`-th set. -/
def listProd {α : Type} : List (Finset α) → Finset (List α)
  | [] => {[]}
  | A :: As => (A ×ˢ listProd As).map (consEmb α)

theorem mem_listProd {α : Type} : ∀ (As : List (Finset α)) (l : List α),
    l ∈ listProd As ↔ List.Forall₂ (fun a A => a ∈ A) l As
  | [], [] => by simp [listProd]
  | [], a :: l => by simp [listProd]
  | A :: As, [] => by
    simp only [listProd, mem_map, mem_product, List.forall₂_nil_left_iff, reduceCtorEq, iff_false]
    rintro ⟨⟨a, l⟩, _, h⟩
    exact List.cons_ne_nil _ _ h
  | A :: As, a :: l => by
    simp only [listProd, mem_map, mem_product, List.forall₂_cons, ← mem_listProd As l]
    constructor
    · rintro ⟨⟨b, m⟩, ⟨hb, hm⟩, h⟩
      rw [consEmb_apply, List.cons.injEq] at h
      rw [← h.1, ← h.2]
      exact ⟨hb, hm⟩
    · rintro ⟨ha, hl⟩
      exact ⟨(a, l), ⟨ha, hl⟩, rfl⟩

theorem sum_listProd {α : Type} (g : α → ℝ) : ∀ (As : List (Finset α)),
    ∑ l ∈ listProd As, (l.map g).prod = (As.map fun A => ∑ a ∈ A, g a).prod
  | [] => by simp [listProd]
  | A :: As => by
    rw [listProd, sum_map, sum_product]
    simp only [consEmb_apply, List.map_cons, List.prod_cons]
    rw [← sum_listProd g As, sum_mul_sum]

/-! ## Lifts of an observation -/

/-- The full labelled trees with observation `o`. -/
def lifts : (ℓ : ℕ) → ReaderB.Obs ℓ → Finset (LT ℓ)
  | 0, o => ({(o : Fin 3)} : Finset (Fin 3))
  | ℓ + 1, o => ((Finset.univ : Finset (Fin 3)) ×ˢ
      listProd ((o : List (ReaderB.Obs ℓ)).map (lifts ℓ)) : Finset (Fin 3 × List (LT ℓ)))

theorem mem_lifts_succ (ℓ : ℕ) (ih : ∀ (o : ReaderB.Obs ℓ) (t : LT ℓ), t ∈ lifts ℓ o ↔ fg ℓ t = o)
    (o : List (ReaderB.Obs ℓ)) (t : LT (ℓ + 1)) : t ∈ lifts (ℓ + 1) o ↔ fg (ℓ + 1) t = o := by
  change (rt t, ch t) ∈ ((Finset.univ : Finset (Fin 3)) ×ˢ listProd (o.map (lifts ℓ)) :
      Finset (Fin 3 × List (LT ℓ))) ↔ (ch t).map (fg ℓ) = o
  rw [mem_product, mem_listProd, List.forall₂_map_right_iff]
  simp only [mem_univ, true_and]
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  constructor
  · exact fun h => h.imp fun c x hc => (ih x c).1 hc
  · exact fun h => h.imp fun c x hc => (ih x c).2 hc

theorem mem_lifts_zero (o t : Fin 3) : t ∈ lifts 0 o ↔ fg 0 t = o := by
  change t ∈ ({o} : Finset (Fin 3)) ↔ t = o
  rw [mem_singleton]

theorem mem_lifts : ∀ (ℓ : ℕ) (o : ReaderB.Obs ℓ) (t : LT ℓ), t ∈ lifts ℓ o ↔ fg ℓ t = o
  | 0, o, t => mem_lifts_zero o t
  | ℓ + 1, o, t => mem_lifts_succ ℓ (mem_lifts ℓ) o t

theorem length_of_mem_listProd {α : Type} {As : List (Finset α)} {l : List α}
    (h : l ∈ listProd As) : l.length = As.length :=
  ((mem_listProd As l).1 h).length_eq

/-! ## Reader B's likelihood as a sum over lifts -/

theorem K_eq (lam : ℝ) (i j : Fin 3) : ReaderC.Kchan lam i j = ReaderB.K lam i j := rfl

theorem lik_eq_zero (off : ℕ → ℝ) (lam : ℝ) (o s : Fin 3) :
    ReaderB.lik off lam 0 o s = ∑ t ∈ (lifts 0 o).filter (fun t => root 0 t = s), wt off lam 0 t := by
  change (if o = s then (1 : ℝ) else 0) = ∑ t ∈ ({o} : Finset (Fin 3)).filter (fun t => t = s), (1 : ℝ)
  rw [filter_singleton]
  by_cases h : o = s
  · rw [if_pos h, if_pos h, sum_singleton]
  · rw [if_neg h, if_neg h, sum_empty]

theorem lik_eq_succ (off : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ)
    (ih : ∀ (o : ReaderB.Obs ℓ) (s : Fin 3),
      ReaderB.lik off lam ℓ o s = ∑ t ∈ (lifts ℓ o).filter (fun t => root ℓ t = s), wt off lam ℓ t)
    (o : List (ReaderB.Obs ℓ)) (s : Fin 3) :
    ReaderB.lik off lam (ℓ + 1) o s =
      ∑ t ∈ (lifts (ℓ + 1) o).filter (fun t => root (ℓ + 1) t = s), wt off lam (ℓ + 1) t := by
  have hL : ∀ cs ∈ listProd (o.map (lifts ℓ)), cs.length = o.length := fun cs hcs => by
    rw [length_of_mem_listProd hcs, List.length_map]
  -- the right-hand side, root spin fixed to `s`
  have hR : ∑ t ∈ (lifts (ℓ + 1) o).filter (fun t => root (ℓ + 1) t = s), wt off lam (ℓ + 1) t =
      ∑ cs ∈ listProd (o.map (lifts ℓ)), wt off lam (ℓ + 1) (mk s cs) := by
    rw [sum_filter]
    change ∑ p ∈ ((Finset.univ : Finset (Fin 3)) ×ˢ listProd (o.map (lifts ℓ))),
          (if p.1 = s then wt off lam (ℓ + 1) (mk p.1 p.2) else 0) = _
    rw [sum_product, Finset.sum_eq_single s]
    · exact sum_congr rfl fun cs _ => if_pos rfl
    · intro b _ hb
      exact sum_eq_zero fun cs _ => if_neg hb
    · intro h; exact absurd (mem_univ s) h
  rw [hR]
  have hC : ∀ c : ReaderB.Obs ℓ, (∑ t, ReaderB.K lam s t * ReaderB.lik off lam ℓ c t) =
      ∑ c' ∈ lifts ℓ c, ReaderC.Kchan lam s (root ℓ c') * wt off lam ℓ c' := by
    intro c
    simp_rw [ih c, mul_sum]
    rw [← sum_fiberwise (lifts ℓ c) (root ℓ)]
    refine sum_congr rfl fun t _ => sum_congr rfl fun c' hc' => ?_
    rw [(mem_filter.1 hc').2]; rfl
  change off o.length * (o.map (fun c => ∑ t, ReaderB.K lam s t * ReaderB.lik off lam ℓ c t)).prod = _
  simp_rw [hC]
  rw [sum_congr rfl fun cs hcs => by rw [wt_succ, ch_mk, rt_mk, hL cs hcs], ← mul_sum,
    sum_listProd (fun c => ReaderC.Kchan lam s (root ℓ c) * wt off lam ℓ c), List.map_map]
  rfl

theorem lik_eq (off : ℕ → ℝ) (lam : ℝ) : ∀ (ℓ : ℕ) (o : ReaderB.Obs ℓ) (s : Fin 3),
    ReaderB.lik off lam ℓ o s = ∑ t ∈ (lifts ℓ o).filter (fun t => root ℓ t = s), wt off lam ℓ t
  | 0, o, s => lik_eq_zero off lam o s
  | ℓ + 1, o, s => lik_eq_succ off lam ℓ (lik_eq off lam ℓ) o s

theorem wt_nonneg (off : ℕ → ℝ) (hoff : ∀ n, 0 ≤ off n) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) : ∀ (ℓ : ℕ) (t : LT ℓ), 0 ≤ wt off lam ℓ t
  | 0, _ => zero_le_one
  | ℓ + 1, t => by
    rw [wt_succ]
    refine mul_nonneg (hoff _) (List.prod_nonneg fun x hx => ?_)
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    refine mul_nonneg ?_ (wt_nonneg off hoff lam h1 h2 ℓ c)
    unfold ReaderC.Kchan; split_ifs <;> linarith

end ThreeStateC
