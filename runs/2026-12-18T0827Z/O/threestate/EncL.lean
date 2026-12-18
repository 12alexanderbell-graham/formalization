-- Copy of runs/2026-12-04T2028Z/O/threestateC/Enc.lean (run 2026-12-18T0827Z): imports retargeted from the comparator challenge (and its closure modules) to OpenAI's library module OAI.Probability.ThreeState.Main; otherwise verbatim.
import Closure.ThreeStateLTDefsL

/-!
# Reader C's labelled finsets are the recursive trees `LT` (O152 `threestate`, run 2026-12-04T2028Z)

`enc ℓ` (in `LTDefs.lean`) is a bijection from `LT ℓ` onto reader C's labelled trees of depth at most `ℓ`
(`enc_labelled`, `enc_injective`, `enc_surjective`), carrying reader C's weight to one third of `wt`
(`enc_weight`), reader C's observation to `fg` (`enc_obs`: two trees have the same observation exactly when
they have the same depth-`ℓ` forgetful image), and reader C's root-spin event to `root` (`enc_root`).
Proofs: membership of `enc (ℓ+1) t` by first letter (`mem_enc_succ_nil`, `mem_enc_succ_cons`); products and
sums over `enc (ℓ+1) t` split into the root and the children's sets (`prod_enc_succ`, `sum_enc_succ`); the
children of a labelled tree are consecutive (`Nat.find` of the first missing child), each child's subset
`sub j T` is labelled one level lower.
-/

namespace ThreeStateC

open Finset

def rt {ℓ : ℕ} (t : LT (ℓ + 1)) : Fin 3 := (show Fin 3 × List (LT ℓ) from t).1
def ch {ℓ : ℕ} (t : LT (ℓ + 1)) : List (LT ℓ) := (show Fin 3 × List (LT ℓ) from t).2
def mk {ℓ : ℕ} (s : Fin 3) (cs : List (LT ℓ)) : LT (ℓ + 1) := (s, cs)

@[simp] theorem rt_mk {ℓ : ℕ} (s : Fin 3) (cs : List (LT ℓ)) : rt (mk s cs) = s := rfl
@[simp] theorem ch_mk {ℓ : ℕ} (s : Fin 3) (cs : List (LT ℓ)) : ch (mk s cs) = cs := rfl
theorem mk_rt_ch {ℓ : ℕ} (t : LT (ℓ + 1)) : mk (rt t) (ch t) = t := rfl
theorem root_zero (t : LT 0) : root 0 t = t := rfl
theorem root_succ {ℓ : ℕ} (t : LT (ℓ + 1)) : root (ℓ + 1) t = rt t := rfl
theorem fg_succ {ℓ : ℕ} (t : LT (ℓ + 1)) : fg (ℓ + 1) t = (ch t).map (fg ℓ) := rfl
theorem wt_succ (off : ℕ → ℝ) (lam : ℝ) {ℓ : ℕ} (t : LT (ℓ + 1)) :
    wt off lam (ℓ + 1) t = off (ch t).length *
      ((ch t).map (fun c => ReaderC.Kchan lam (rt t) (root ℓ c) * wt off lam ℓ c)).prod := rfl
theorem enc_zero (t : LT 0) : enc 0 t = ({@Prod.mk (List ℕ) (Fin 3) [] t} : Finset (List ℕ × Fin 3)) := rfl
theorem enc_succ {ℓ : ℕ} (t : LT (ℓ + 1)) : enc (ℓ + 1) t = insert ([], rt t) (encL (enc ℓ) 0 (ch t)) := rfl

@[simp] theorem pre_apply (j : ℕ) (p : List ℕ × Fin 3) : pre j p = (j :: p.1, p.2) := rfl

theorem mem_enc_zero (t : LT 0) (u : List ℕ) (x : Fin 3) : (u, x) ∈ enc 0 t ↔ u = [] ∧ x = t := by
  rw [enc_zero, mem_singleton]
  exact Prod.ext_iff

theorem mem_words {T : Finset (List ℕ × Fin 3)} {u : List ℕ} :
    u ∈ T.image Prod.fst ↔ ∃ x, (u, x) ∈ T := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    exact ⟨p.2, hp⟩
  · rintro ⟨x, hx⟩
    exact mem_image.2 ⟨_, hx, rfl⟩

theorem encL_nil_mem {ℓ : ℕ} (e : LT ℓ → Finset (List ℕ × Fin 3)) :
    ∀ (j₀ : ℕ) (cs : List (LT ℓ)) (x : Fin 3), (([] : List ℕ), x) ∉ encL e j₀ cs
  | _, [], _ => by simp [encL]
  | j₀, c :: cs, x => by
    rw [encL, mem_union, not_or]
    refine ⟨?_, encL_nil_mem e (j₀ + 1) cs x⟩
    rw [mem_map]
    rintro ⟨q, _, h⟩
    simp at h

theorem encL_cons_mem {ℓ : ℕ} (e : LT ℓ → Finset (List ℕ × Fin 3)) :
    ∀ (cs : List (LT ℓ)) (j₀ j : ℕ) (w : List ℕ) (x : Fin 3),
      ((j :: w), x) ∈ encL e j₀ cs ↔ ∃ m, ∃ h : m < cs.length, j = j₀ + m ∧ (w, x) ∈ e cs[m]
  | [], j₀, j, w, x => by simp [encL]
  | c :: cs, j₀, j, w, x => by
    rw [encL, mem_union, encL_cons_mem e cs (j₀ + 1), mem_map]
    constructor
    · rintro (⟨⟨w', x'⟩, hq, he⟩ | ⟨m, hm, rfl, hmem⟩)
      · simp only [pre_apply, Prod.mk.injEq, List.cons.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact ⟨0, by simp, by simp, hq⟩
      · exact ⟨m + 1, by simpa using hm, by omega, by simpa using hmem⟩
    · rintro ⟨m, hm, rfl, hmem⟩
      cases m with
      | zero =>
        left
        exact ⟨(w, x), by simpa using hmem, by simp⟩
      | succ m =>
        right
        exact ⟨m, by simpa using hm, by omega, by simpa using hmem⟩

theorem mem_enc_succ_nil {ℓ : ℕ} (t : LT (ℓ + 1)) (x : Fin 3) :
    (([] : List ℕ), x) ∈ enc (ℓ + 1) t ↔ x = rt t := by
  rw [enc_succ, mem_insert]
  simp [encL_nil_mem]

theorem mem_enc_succ_cons {ℓ : ℕ} (t : LT (ℓ + 1)) (j : ℕ) (w : List ℕ) (x : Fin 3) :
    ((j :: w), x) ∈ enc (ℓ + 1) t ↔ ∃ h : j < (ch t).length, (w, x) ∈ enc ℓ (ch t)[j] := by
  rw [enc_succ, mem_insert, encL_cons_mem]
  simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_or, zero_add]
  constructor
  · rintro ⟨m, hm, rfl, h⟩
    exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩
    exact ⟨j, hm, rfl, h⟩

theorem mem_enc_root : ∀ (ℓ : ℕ) (t : LT ℓ), (([] : List ℕ), root ℓ t) ∈ enc ℓ t
  | 0, t => (mem_enc_zero t _ _).2 ⟨rfl, rfl⟩
  | ℓ + 1, t => (mem_enc_succ_nil t _).2 rfl

theorem enc_root (ℓ : ℕ) (t : LT ℓ) (s : Fin 3) : (([] : List ℕ), s) ∈ enc ℓ t ↔ root ℓ t = s := by
  cases ℓ with
  | zero => rw [mem_enc_zero, root_zero]; simp only [true_and]; exact eq_comm
  | succ ℓ => rw [mem_enc_succ_nil, root_succ, eq_comm]

theorem mem_words_child {ℓ : ℕ} (t : LT (ℓ + 1)) (j : ℕ) (h : j < (ch t).length) (w : List ℕ) :
    (j :: w) ∈ (enc (ℓ + 1) t).image Prod.fst ↔ w ∈ (enc ℓ (ch t)[j]).image Prod.fst := by
  rw [mem_words, mem_words]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, hx⟩ := (mem_enc_succ_cons t j w x).1 hx
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_enc_succ_cons t j w x).2 ⟨h, hx⟩⟩

theorem lt_of_mem_words {ℓ : ℕ} (t : LT (ℓ + 1)) (j : ℕ) (w : List ℕ)
    (h : (j :: w) ∈ (enc (ℓ + 1) t).image Prod.fst) : j < (ch t).length := by
  obtain ⟨x, hx⟩ := mem_words.1 h
  exact ((mem_enc_succ_cons t j w x).1 hx).1

theorem single_mem_words {ℓ : ℕ} (t : LT (ℓ + 1)) (j : ℕ) :
    [j] ∈ (enc (ℓ + 1) t).image Prod.fst ↔ j < (ch t).length := by
  constructor
  · exact lt_of_mem_words t j []
  · intro h
    exact (mem_words_child t j h []).2 (mem_words.2 ⟨_, mem_enc_root ℓ _⟩)

theorem enc_labelled : ∀ (ℓ : ℕ) (t : LT ℓ), ReaderC.IsLabelled ℓ (enc ℓ t)
  | 0, t => by
    refine ⟨⟨t, (mem_enc_zero t _ _).2 ⟨rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, x⟩ hp ⟨u', x'⟩ hq _
      rw [mem_enc_zero] at hp hq
      exact hp.2.trans hq.2.symm
    · rintro ⟨u, x⟩ hp
      rw [mem_enc_zero] at hp
      simp [hp.1]
    · rintro ⟨u, x⟩ hp hne
      rw [mem_enc_zero] at hp
      exact absurd hp.1 hne
    · intro v _ i j hj _
      obtain ⟨x, hx⟩ := mem_words.1 hj
      rw [mem_enc_zero] at hx
      simp at hx
  | ℓ + 1, t => by
    have ih := fun c => enc_labelled ℓ c
    refine ⟨⟨rt t, (mem_enc_succ_nil t _).2 rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, x⟩ hp ⟨u', x'⟩ hq (huu : u = u')
      subst huu
      cases u with
      | nil =>
        rw [mem_enc_succ_nil] at hp hq
        exact hp.trans hq.symm
      | cons j w =>
        obtain ⟨h, hp⟩ := (mem_enc_succ_cons t j w x).1 hp
        obtain ⟨_, hq⟩ := (mem_enc_succ_cons t j w x').1 hq
        exact (ih _).2.1 (w, x) hp (w, x') hq rfl
    · rintro ⟨u, x⟩ hp
      cases u with
      | nil => simp
      | cons j w =>
        obtain ⟨h, hp⟩ := (mem_enc_succ_cons t j w x).1 hp
        have := (ih _).2.2.1 _ hp
        simp only [List.length_cons] at this ⊢
        omega
    · rintro ⟨u, x⟩ hp hne
      cases u with
      | nil => exact absurd rfl hne
      | cons j w =>
        obtain ⟨h, hp⟩ := (mem_enc_succ_cons t j w x).1 hp
        by_cases hw : w = []
        · subst hw
          exact ⟨rt t, (mem_enc_succ_nil t _).2 rfl⟩
        · obtain ⟨y, hy⟩ := (ih _).2.2.2.1 _ hp hw
          refine ⟨y, ?_⟩
          show ((j :: w).dropLast, y) ∈ enc (ℓ + 1) t
          rw [List.dropLast_cons_of_ne_nil hw]
          exact (mem_enc_succ_cons t _ _ _).2 ⟨h, hy⟩
    · intro v hv i jj hj hij
      cases v with
      | nil =>
        simp only [List.nil_append] at hj ⊢
        have h := lt_of_mem_words t jj [] hj
        exact (single_mem_words t i).2 (by omega)
      | cons j w =>
        have h := lt_of_mem_words t j w hv
        simp only [List.cons_append] at hj ⊢
        rw [mem_words_child t j h] at hv hj ⊢
        exact (ih _).2.2.2.2 w hv i jj hj hij

theorem enc_injective : ∀ ℓ, Function.Injective (enc ℓ)
  | 0 => fun t t' h => by
    have : (([] : List ℕ), (t : Fin 3)) ∈ enc 0 t' := h ▸ (mem_enc_zero t _ _).2 ⟨rfl, rfl⟩
    exact ((mem_enc_zero t' _ _).1 this).2
  | ℓ + 1 => fun t t' h => by
    have hr : rt t = rt t' := (mem_enc_succ_nil t' _).1 (h ▸ (mem_enc_succ_nil t _).2 rfl)
    have key : ∀ j, j < (ch t).length ↔ j < (ch t').length := fun j => by
      rw [← single_mem_words, ← single_mem_words, h]
    have hlen : (ch t).length = (ch t').length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact absurd ((key _).2 hl) (lt_irrefl _)
      · exact absurd ((key _).1 hl) (lt_irrefl _)
    have hc : ∀ j (h1 : j < (ch t).length) (h2 : j < (ch t').length), (ch t)[j] = (ch t')[j] := by
      intro j h1 h2
      apply enc_injective ℓ
      ext ⟨w, x⟩
      have hm : ((j :: w), x) ∈ enc (ℓ + 1) t ↔ ((j :: w), x) ∈ enc (ℓ + 1) t' := by rw [h]
      rw [mem_enc_succ_cons, mem_enc_succ_cons] at hm
      constructor
      · intro hw
        exact (hm.1 ⟨h1, hw⟩).2
      · intro hw
        exact (hm.2 ⟨h2, hw⟩).2
    calc t = mk (rt t) (ch t) := rfl
      _ = mk (rt t') (ch t') := by rw [hr, List.ext_getElem hlen hc]
      _ = t' := rfl

def sub (j : ℕ) (T : Finset (List ℕ × Fin 3)) : Finset (List ℕ × Fin 3) :=
  (T.filter (fun p => p.1.head? = some j)).image (fun p => (p.1.tail, p.2))

theorem mem_sub {j : ℕ} {T : Finset (List ℕ × Fin 3)} {w : List ℕ} {x : Fin 3} :
    (w, x) ∈ sub j T ↔ (j :: w, x) ∈ T := by
  simp only [sub, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨u, y⟩, ⟨hu, hh⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases u with
    | nil => simp at hh
    | cons a u =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simpa using hu
  · intro h
    exact ⟨(j :: w, x), ⟨h, rfl⟩, rfl⟩

theorem prefix_mem {T : Finset (List ℕ × Fin 3)}
    (h4 : ∀ p ∈ T, p.1 ≠ [] → ∃ t : Fin 3, (p.1.dropLast, t) ∈ T) :
    ∀ (n : ℕ) (u v : List ℕ) (x : Fin 3), v.length = n → (u ++ v, x) ∈ T → ∃ y, (u, y) ∈ T
  | 0, u, v, x, hv, h => ⟨x, by simpa [List.length_eq_zero_iff.1 hv] using h⟩
  | n + 1, u, v, x, hv, h => by
    have hne : v ≠ [] := by rintro rfl; simp at hv
    have huv : u ++ v ≠ [] := by simp [hne]
    obtain ⟨y, hy⟩ := h4 _ h huv
    simp only [List.dropLast_append_of_ne_nil hne] at hy
    exact prefix_mem h4 n u v.dropLast y (by simp [hv]) hy

theorem enc_surjective : ∀ (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)), ReaderC.IsLabelled ℓ T →
    ∃ t, enc ℓ t = T
  | 0, T, ⟨⟨s, hs⟩, h2, h3, _, _⟩ => by
    refine ⟨s, Finset.ext fun p => ?_⟩
    obtain ⟨u, x⟩ := p
    refine (mem_enc_zero s u x).trans ?_
    constructor
    · rintro ⟨rfl, rfl⟩
      exact hs
    · intro hm
      have hu : u = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (h3 _ hm))
      subst hu
      exact ⟨rfl, h2 _ hm _ hs rfl⟩
  | ℓ + 1, T, ⟨⟨s, hs⟩, h2, h3, h4, h5⟩ => by
    have hfin : ∃ n, ¬ ∃ y, ([n], y) ∈ T := by
      by_contra hc
      push_neg at hc
      have : (↑(T.image Prod.fst) : Set (List ℕ)).Infinite :=
        Set.infinite_of_injective_forall_mem (f := fun n : ℕ => [n])
          (fun a b h => by simpa using h)
          (fun n => by
            obtain ⟨y, hy⟩ := hc n
            exact mem_coe.2 (mem_words.2 ⟨y, hy⟩))
      exact this (Finset.finite_toSet _)
    have hk : ∀ j, (∃ y, ([j], y) ∈ T) ↔ j < Nat.find hfin := by
      intro j
      constructor
      · intro hj
        by_contra hjk'
        have hjk : Nat.find hfin ≤ j := Nat.le_of_not_lt hjk'
        apply Nat.find_spec hfin
        rcases hjk.lt_or_eq with hlt | heq
        · have := h5 [] (mem_words.2 ⟨s, hs⟩) (Nat.find hfin) j (by simpa using mem_words.2 hj) hlt
          exact mem_words.1 (by simpa using this)
        · rw [heq]
          exact hj
      · intro hj
        by_contra hc
        exact Nat.find_min hfin hj hc
    have hsubL : ∀ j, j < Nat.find hfin → ReaderC.IsLabelled ℓ (sub j T) := by
      intro j hj
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨y, hy⟩ := (hk j).2 hj
        exact ⟨y, mem_sub.2 hy⟩
      · rintro ⟨w, x⟩ hp ⟨w', x'⟩ hq (he : w = w')
        subst he
        exact h2 (j :: w, x) (mem_sub.1 hp) (j :: w, x') (mem_sub.1 hq) rfl
      · rintro ⟨w, x⟩ hp
        have := h3 _ (mem_sub.1 hp)
        simp only [List.length_cons] at this ⊢
        omega
      · rintro ⟨w, x⟩ hp hne
        obtain ⟨y, hy⟩ := h4 _ (mem_sub.1 hp) (List.cons_ne_nil _ _)
        dsimp only at hy hne
        rw [List.dropLast_cons_of_ne_nil hne] at hy
        exact ⟨y, mem_sub.2 hy⟩
      · intro v hv i jj hj hij
        obtain ⟨x, hx⟩ := mem_words.1 hv
        obtain ⟨y, hy⟩ := mem_words.1 hj
        have := h5 (j :: v) (mem_words.2 ⟨x, mem_sub.1 hx⟩) i jj
          (mem_words.2 ⟨y, by simpa using mem_sub.1 hy⟩) hij
        obtain ⟨z, hz⟩ := mem_words.1 this
        exact mem_words.2 ⟨z, mem_sub.2 (by simpa using hz)⟩
    let f : Fin (Nat.find hfin) → LT ℓ := fun j =>
      Classical.choose (enc_surjective ℓ (sub j T) (hsubL j j.2))
    have hf : ∀ j, enc ℓ (f j) = sub j T := fun j =>
      Classical.choose_spec (enc_surjective ℓ (sub j T) (hsubL j j.2))
    refine ⟨mk s (List.ofFn f), ?_⟩
    ext ⟨u, x⟩
    cases u with
    | nil =>
      rw [mem_enc_succ_nil, rt_mk]
      constructor
      · rintro rfl
        exact hs
      · intro hm
        exact h2 _ hm _ hs rfl
    | cons j w =>
      rw [mem_enc_succ_cons, ch_mk]
      constructor
      · rintro ⟨h, hm⟩
        rw [List.getElem_ofFn, hf] at hm
        exact mem_sub.1 hm
      · intro hm
        have hj : j < Nat.find hfin := by
          obtain ⟨y, hy⟩ := prefix_mem h4 w.length [j] w x rfl (by simpa using hm)
          exact (hk j).1 ⟨y, hy⟩
        refine ⟨by simpa using hj, ?_⟩
        rw [List.getElem_ofFn, hf]
        exact mem_sub.2 hm

theorem mem_leaves_child {ℓ : ℕ} (t : LT (ℓ + 1)) (j : ℕ) (h : j < (ch t).length) (w : List ℕ)
    (x : Fin 3) :
    ((j :: w), x) ∈ (enc (ℓ + 1) t).filter (fun p => p.1.length = ℓ + 1) ↔
      (w, x) ∈ (enc ℓ (ch t)[j]).filter (fun p => p.1.length = ℓ) := by
  rw [mem_filter, mem_filter, mem_enc_succ_cons]
  simp only [List.length_cons, add_left_inj]
  constructor
  · rintro ⟨⟨_, hm⟩, hl⟩
    exact ⟨hm, hl⟩
  · rintro ⟨hm, hl⟩
    exact ⟨⟨h, hm⟩, hl⟩

theorem nil_not_leaf {ℓ : ℕ} (t : LT (ℓ + 1)) (x : Fin 3) :
    (([] : List ℕ), x) ∉ (enc (ℓ + 1) t).filter (fun p => p.1.length = ℓ + 1) := by
  simp

theorem len_eq_of_words {ℓ : ℕ} (t t' : LT (ℓ + 1))
    (hw : (enc (ℓ + 1) t).image Prod.fst = (enc (ℓ + 1) t').image Prod.fst) :
    (ch t).length = (ch t').length := by
  have key : ∀ j, j < (ch t).length ↔ j < (ch t').length := fun j => by
    rw [← single_mem_words, ← single_mem_words, hw]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact absurd ((key _).2 hl) (lt_irrefl _)
  · exact absurd ((key _).1 hl) (lt_irrefl _)

theorem obs_of_fg : ∀ (ℓ : ℕ) (t t' : LT ℓ), fg ℓ t = fg ℓ t' →
    ReaderC.obs ℓ (enc ℓ t) = ReaderC.obs ℓ (enc ℓ t')
  | 0, t, t', h => by
    have : t = t' := h
    rw [this]
  | ℓ + 1, t, t', h => by
    rw [fg_succ, fg_succ] at h
    have hlen : (ch t).length = (ch t').length := by simpa using congrArg List.length h
    have hc : ∀ j (h1 : j < (ch t).length) (h2 : j < (ch t').length),
        ReaderC.obs ℓ (enc ℓ (ch t)[j]) = ReaderC.obs ℓ (enc ℓ (ch t')[j]) := by
      intro j h1 h2
      apply obs_of_fg ℓ
      have := List.getElem_of_eq h (by simpa using h1)
      simpa using this
    unfold ReaderC.obs at hc ⊢
    refine Prod.ext ?_ ?_
    · ext u
      cases u with
      | nil =>
        simp only [mem_words, mem_enc_succ_nil, exists_eq]
      | cons j w =>
        constructor
        · intro hu
          have h1 := lt_of_mem_words t j w hu
          have h2 : j < (ch t').length := hlen ▸ h1
          rw [mem_words_child t j h1] at hu
          have e := hc j h1 h2
          simp only [Prod.mk.injEq] at e
          rw [mem_words_child t' j h2, ← e.1]
          exact hu
        · intro hu
          have h2 := lt_of_mem_words t' j w hu
          have h1 : j < (ch t).length := hlen ▸ h2
          rw [mem_words_child t' j h2] at hu
          have e := hc j h1 h2
          simp only [Prod.mk.injEq] at e
          rw [mem_words_child t j h1, e.1]
          exact hu
    · ext ⟨u, x⟩
      cases u with
      | nil =>
        simp
      | cons j w =>
        constructor
        · intro hu
          have h1 := lt_of_mem_words t j w (mem_words.2 ⟨x, (mem_filter.1 hu).1⟩)
          have h2 : j < (ch t').length := hlen ▸ h1
          rw [mem_leaves_child t j h1] at hu
          have e := hc j h1 h2
          simp only [Prod.mk.injEq] at e
          rw [mem_leaves_child t' j h2, ← e.2]
          exact hu
        · intro hu
          have h2 := lt_of_mem_words t' j w (mem_words.2 ⟨x, (mem_filter.1 hu).1⟩)
          have h1 : j < (ch t).length := hlen ▸ h2
          rw [mem_leaves_child t' j h2] at hu
          have e := hc j h1 h2
          simp only [Prod.mk.injEq] at e
          rw [mem_leaves_child t j h1, e.2]
          exact hu

theorem fg_of_obs : ∀ (ℓ : ℕ) (t t' : LT ℓ),
    ReaderC.obs ℓ (enc ℓ t) = ReaderC.obs ℓ (enc ℓ t') → fg ℓ t = fg ℓ t'
  | 0, t, t', h => by
    have hl := (Prod.ext_iff.1 h).2
    dsimp only [ReaderC.obs] at hl
    have hm : (([] : List ℕ), (t : Fin 3)) ∈ (enc 0 t).filter (fun p => p.1.length = 0) :=
      mem_filter.2 ⟨(mem_enc_zero t _ _).2 ⟨rfl, rfl⟩, rfl⟩
    rw [hl] at hm
    exact ((mem_enc_zero t' _ _).1 (mem_filter.1 hm).1).2
  | ℓ + 1, t, t', h => by
    have hw := (Prod.ext_iff.1 h).1
    have hl := (Prod.ext_iff.1 h).2
    have hlen := len_eq_of_words t t' hw
    rw [fg_succ, fg_succ]
    refine List.ext_getElem (by simpa using hlen) ?_
    intro j h1 h2
    simp only [List.getElem_map]
    have h1' : j < (ch t).length := by simpa using h1
    have h2' : j < (ch t').length := by simpa using h2
    apply fg_of_obs ℓ
    refine Prod.ext ?_ ?_
    · ext w
      show w ∈ (enc ℓ (ch t)[j]).image Prod.fst ↔ w ∈ (enc ℓ (ch t')[j]).image Prod.fst
      rw [← mem_words_child t j h1', ← mem_words_child t' j h2']
      exact Iff.of_eq (congrArg (fun S => (j :: w) ∈ S) hw)
    · ext ⟨w, x⟩
      show (w, x) ∈ (enc ℓ (ch t)[j]).filter (fun p => p.1.length = ℓ) ↔
        (w, x) ∈ (enc ℓ (ch t')[j]).filter (fun p => p.1.length = ℓ)
      rw [← mem_leaves_child t j h1', ← mem_leaves_child t' j h2']
      exact Iff.of_eq (congrArg (fun S => ((j :: w), x) ∈ S) hl)

theorem enc_obs (ℓ : ℕ) (t t' : LT ℓ) :
    ReaderC.obs ℓ (enc ℓ t) = ReaderC.obs ℓ (enc ℓ t') ↔ fg ℓ t = fg ℓ t' :=
  ⟨fg_of_obs ℓ t t', obs_of_fg ℓ t t'⟩

/-- The parent factor of reader C's weight at the pair `p`. -/
noncomputable def psum (lam : ℝ) (T : Finset (List ℕ × Fin 3)) (p : List ℕ × Fin 3) : ℝ :=
  ∑ q ∈ T, if q.1 = p.1.dropLast then ReaderC.Kchan lam q.2 p.2 else 0

/-- The offspring product of reader C's weight, unfiltered. -/
noncomputable def Aw (off : ℕ → ℝ) (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)) : ℝ :=
  ∏ p ∈ T, if p.1.length < ℓ then off (ReaderC.kids T p.1) else 1

/-- The channel product of reader C's weight, unfiltered. -/
noncomputable def Bw (lam : ℝ) (T : Finset (List ℕ × Fin 3)) : ℝ :=
  ∏ p ∈ T, if p.1 ≠ [] then psum lam T p else 1

theorem weight_form (off : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)) :
    ReaderC.weight ℓ off lam T = 1 / 3 * Aw off ℓ T * Bw lam T := by
  unfold ReaderC.weight Aw Bw psum
  rw [prod_filter, prod_filter]

theorem encL_disj {ℓ : ℕ} (e : LT ℓ → Finset (List ℕ × Fin 3)) (j₀ : ℕ) (c : LT ℓ)
    (cs : List (LT ℓ)) : Disjoint ((e c).map (pre j₀)) (encL e (j₀ + 1) cs) := by
  rw [Finset.disjoint_left]
  rintro ⟨u, x⟩ h1 h2
  obtain ⟨q, _, hq⟩ := mem_map.1 h1
  simp only [pre_apply, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  rw [encL_cons_mem] at h2
  obtain ⟨m, _, hm, _⟩ := h2
  omega

theorem prod_encL {ℓ : ℕ} (e : LT ℓ → Finset (List ℕ × Fin 3)) (G : List ℕ × Fin 3 → ℝ) :
    ∀ (cs : List (LT ℓ)) (j₀ : ℕ), ∏ p ∈ encL e j₀ cs, G p =
      ∏ j : Fin cs.length, ∏ q ∈ e cs[(j : ℕ)], G ((j₀ + (j : ℕ)) :: q.1, q.2)
  | [], _ => by simp [encL]
  | c :: cs, j₀ => by
    rw [encL, prod_union (encL_disj e j₀ c cs), prod_map, prod_encL e G cs (j₀ + 1)]
    show _ = ∏ j : Fin (cs.length + 1), ∏ q ∈ e (c :: cs)[(j : ℕ)], G ((j₀ + (j : ℕ)) :: q.1, q.2)
    rw [Fin.prod_univ_succ]
    simp only [pre_apply, Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine prod_congr rfl fun j _ => prod_congr rfl fun q _ => ?_
    rw [show j₀ + 1 + (j : ℕ) = j₀ + ((j : ℕ) + 1) by omega]

theorem sum_encL {ℓ : ℕ} (e : LT ℓ → Finset (List ℕ × Fin 3)) (G : List ℕ × Fin 3 → ℝ) :
    ∀ (cs : List (LT ℓ)) (j₀ : ℕ), ∑ p ∈ encL e j₀ cs, G p =
      ∑ j : Fin cs.length, ∑ q ∈ e cs[(j : ℕ)], G ((j₀ + (j : ℕ)) :: q.1, q.2)
  | [], _ => by simp [encL]
  | c :: cs, j₀ => by
    rw [encL, sum_union (encL_disj e j₀ c cs), sum_map, sum_encL e G cs (j₀ + 1)]
    show _ = ∑ j : Fin (cs.length + 1), ∑ q ∈ e (c :: cs)[(j : ℕ)], G ((j₀ + (j : ℕ)) :: q.1, q.2)
    rw [Fin.sum_univ_succ]
    simp only [pre_apply, Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
    rw [show j₀ + 1 + (j : ℕ) = j₀ + ((j : ℕ) + 1) by omega]

theorem prod_enc_succ {ℓ : ℕ} (t : LT (ℓ + 1)) (G : List ℕ × Fin 3 → ℝ) :
    ∏ p ∈ enc (ℓ + 1) t, G p =
      G ([], rt t) * ∏ j : Fin (ch t).length, ∏ q ∈ enc ℓ (ch t)[(j : ℕ)], G ((j : ℕ) :: q.1, q.2) := by
  rw [enc_succ, prod_insert (encL_nil_mem _ _ _ _), prod_encL]
  simp only [zero_add]

theorem sum_enc_succ {ℓ : ℕ} (t : LT (ℓ + 1)) (G : List ℕ × Fin 3 → ℝ) :
    ∑ p ∈ enc (ℓ + 1) t, G p =
      G ([], rt t) + ∑ j : Fin (ch t).length, ∑ q ∈ enc ℓ (ch t)[(j : ℕ)], G ((j : ℕ) :: q.1, q.2) := by
  rw [enc_succ, sum_insert (encL_nil_mem _ _ _ _), sum_encL]
  simp only [zero_add]

theorem kids_nil {ℓ : ℕ} (t : LT (ℓ + 1)) : ReaderC.kids (enc (ℓ + 1) t) [] = (ch t).length := by
  unfold ReaderC.kids
  have : ((enc (ℓ + 1) t).image Prod.fst).filter (fun u => u ≠ [] ∧ u.dropLast = []) =
      (range (ch t).length).map ⟨fun j => [j], fun a b h => by simpa using h⟩ := by
    ext u
    simp only [mem_filter, mem_map, mem_range]
    cases u with
    | nil => simp
    | cons a u' =>
      constructor
      · rintro ⟨hu, -, hd⟩
        have hu' : u' = [] := by
          cases u' with
          | nil => rfl
          | cons b l =>
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b l)] at hd
            exact absurd hd (List.cons_ne_nil _ _)
        subst hu'
        exact ⟨a, (single_mem_words t a).1 hu, rfl⟩
      · rintro ⟨j, hj, he⟩
        have he' : [j] = a :: u' := he
        injection he' with h1 h2
        subst h1
        subst h2
        exact ⟨(single_mem_words t j).2 hj, List.cons_ne_nil _ _, rfl⟩
  rw [this, card_map, card_range]

theorem kids_cons {ℓ : ℕ} (t : LT (ℓ + 1)) (j : ℕ) (h : j < (ch t).length) (w : List ℕ) :
    ReaderC.kids (enc (ℓ + 1) t) (j :: w) = ReaderC.kids (enc ℓ (ch t)[j]) w := by
  unfold ReaderC.kids
  have : ((enc (ℓ + 1) t).image Prod.fst).filter (fun u => u ≠ [] ∧ u.dropLast = j :: w) =
      (((enc ℓ (ch t)[j]).image Prod.fst).filter (fun u => u ≠ [] ∧ u.dropLast = w)).map
        ⟨List.cons j, List.cons_injective⟩ := by
    ext u
    simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hu, hne, hd⟩
      cases u with
      | nil => exact absurd rfl hne
      | cons a u' =>
        by_cases hu' : u' = []
        · subst hu'
          simp at hd
        · rw [List.dropLast_cons_of_ne_nil hu', List.cons.injEq] at hd
          obtain ⟨rfl, hd⟩ := hd
          exact ⟨u', ⟨(mem_words_child t a h u').1 hu, hu', hd⟩, rfl⟩
    · rintro ⟨u', ⟨hu, hne, hd⟩, rfl⟩
      exact ⟨(mem_words_child t j h u').2 hu, List.cons_ne_nil _ _,
        by rw [List.dropLast_cons_of_ne_nil hne, hd]⟩
  rw [this, card_map]

theorem psum_cons {ℓ : ℕ} (lam : ℝ) (t : LT (ℓ + 1)) (j : ℕ) (h : j < (ch t).length)
    (w : List ℕ) (x : Fin 3) :
    psum lam (enc (ℓ + 1) t) (j :: w, x) =
      if w = [] then ReaderC.Kchan lam (rt t) x else psum lam (enc ℓ (ch t)[j]) (w, x) := by
  unfold psum
  rw [sum_enc_succ]
  by_cases hw : w = []
  · subst hw
    simp
  · rw [if_neg hw]
    simp only [List.dropLast_cons_of_ne_nil hw, reduceCtorEq, if_false, zero_add,
      List.cons.injEq]
    rw [Finset.sum_eq_single (⟨j, h⟩ : Fin (ch t).length)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun he => hb (Fin.ext he)
      simp [this]
    · intro hn
      exact absurd (mem_univ _) hn

theorem prod_root_split {ℓ : ℕ} (c : LT ℓ) (a : Fin 3 → ℝ) (b : List ℕ × Fin 3 → ℝ) :
    ∏ q ∈ enc ℓ c, (if q.1 = [] then a q.2 else b q) =
      a (root ℓ c) * ∏ q ∈ enc ℓ c, (if q.1 ≠ [] then b q else 1) := by
  cases ℓ with
  | zero =>
    rw [enc_zero, prod_singleton, prod_singleton]
    simp [root_zero]
  | succ ℓ =>
    rw [enc_succ, prod_insert (encL_nil_mem _ _ _ _), prod_insert (encL_nil_mem _ _ _ _)]
    simp only [if_true, ne_eq, not_true_eq_false, if_false, one_mul, root_succ]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    obtain ⟨u, x⟩ := q
    cases u with
    | nil => exact absurd hq (encL_nil_mem _ _ _ _)
    | cons _ _ => simp

theorem list_prod_map_fin {α : Type} (f : α → ℝ) :
    ∀ cs : List α, (cs.map f).prod = ∏ j : Fin cs.length, f cs[(j : ℕ)]
  | [] => by simp
  | c :: cs => by
    rw [List.map_cons, List.prod_cons, list_prod_map_fin f cs]
    show _ = ∏ j : Fin (cs.length + 1), f (c :: cs)[(j : ℕ)]
    rw [Fin.prod_univ_succ]
    simp

theorem enc_AB (off : ℕ → ℝ) (lam : ℝ) :
    ∀ (ℓ : ℕ) (t : LT ℓ), Aw off ℓ (enc ℓ t) * Bw lam (enc ℓ t) = wt off lam ℓ t
  | 0, t => by
    unfold Aw Bw
    rw [enc_zero, prod_singleton, prod_singleton]
    simp only [List.length_nil, lt_self_iff_false, if_false, ne_eq, not_true_eq_false, mul_one]
    rfl
  | ℓ + 1, t => by
    unfold Aw Bw
    rw [prod_enc_succ, prod_enc_succ, wt_succ, list_prod_map_fin]
    simp only [List.length_nil, Nat.zero_lt_succ, if_true, ne_eq, not_true_eq_false, if_false,
      one_mul, kids_nil, List.length_cons, Nat.add_lt_add_iff_right, reduceCtorEq,
      not_false_eq_true]
    have hA : ∀ j : Fin (ch t).length,
        (∏ q ∈ enc ℓ (ch t)[(j : ℕ)], if q.1.length < ℓ then
          off (ReaderC.kids (enc (ℓ + 1) t) ((j : ℕ) :: q.1)) else 1) = Aw off ℓ (enc ℓ (ch t)[(j : ℕ)]) := by
      intro j
      unfold Aw
      refine prod_congr rfl fun q _ => ?_
      rw [kids_cons t j j.2]
    have hB : ∀ j : Fin (ch t).length,
        (∏ q ∈ enc ℓ (ch t)[(j : ℕ)], psum lam (enc (ℓ + 1) t) ((j : ℕ) :: q.1, q.2)) =
          ReaderC.Kchan lam (rt t) (root ℓ (ch t)[(j : ℕ)]) * Bw lam (enc ℓ (ch t)[(j : ℕ)]) := by
      intro j
      unfold Bw
      rw [← prod_root_split (ch t)[(j : ℕ)] (fun x => ReaderC.Kchan lam (rt t) x)
        (fun q => psum lam (enc ℓ (ch t)[(j : ℕ)]) q)]
      refine prod_congr rfl fun q _ => ?_
      rw [psum_cons lam t j j.2]
    rw [Finset.prod_congr rfl (fun j _ => hA j), Finset.prod_congr rfl (fun j _ => hB j)]
    simp_rw [← enc_AB off lam ℓ]
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
    ring

theorem enc_weight (off : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (t : LT ℓ) :
    ReaderC.weight ℓ off lam (enc ℓ t) = (1 / 3) * wt off lam ℓ t := by
  rw [weight_form, mul_assoc, enc_AB]

end ThreeStateC

#print axioms ThreeStateC.enc_labelled
#print axioms ThreeStateC.enc_injective
#print axioms ThreeStateC.enc_surjective
#print axioms ThreeStateC.enc_weight
#print axioms ThreeStateC.enc_obs
#print axioms ThreeStateC.enc_root
