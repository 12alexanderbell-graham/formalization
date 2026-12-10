import OAI.Probability.FreeIsing.Main
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T0028Z/O/ising/TreeCore.lean with the challenge import replaced by OpenAI's library module.

/-!
# Uniqueness of the `d`-regular tree (run 2026-12-03T0028Z, target O, family `ising`)

Mathlib has no lemma saying that a tree in which every vertex has exactly `d` neighbours is unique
up to isomorphism. Run 2026-12-02T2228Z's closure of O122 needed it (`BridgeA`, `BridgeB`); this
file proves it, for every `d` and every vertex type, against the frozen word tree of the challenge
`FreeIsing` (reduced words over `Fin d`, adjacency = appending one letter).

Construction (words are handled reversed, newest letter first): fix a root `r` and, at every
vertex `y`, a bijection `E y : Fin d ≃ G.neighborSet y`. The state of a word is a vertex and a
labelling of its neighbours by `Fin d`; reading a letter `c` moves to the neighbour labelled `c`
and relabels the neighbours of the new vertex so that `c` points back to the vertex just left.

* `inv`: every state's labelling is a bijection onto the neighbour set;
* `wk_isPath`: the walk spelled by a reduced word is a path (a non-backtracking walk in an
  acyclic graph is a path; proved here from `IsAcyclic.path_unique` and `Walk.concat_inj`);
* `st_inj`: two reduced words ending at the same vertex are equal (paths are unique in a tree,
  and the support of the walk determines the word);
* `st_surj`: every vertex is reached (induction along a walk to the root);
* `exists_equiv`: an equivalence `TreeVertex d ≃ V` carrying `treeAdj` to `G.Adj` exactly.
-/

namespace IsingTree

open SimpleGraph OAI.Problem367

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

section
variable (E : ∀ v : V, Fin d ≃ G.neighborSet v)

open Classical in
/-- One letter: move to the neighbour labelled `c`, relabel so that `c` points back. -/
noncomputable def step (s : V × (Fin d → V)) (c : Fin d) : V × (Fin d → V) :=
  (s.2 c, fun c' => if h : G.Adj (s.2 c) s.1 then
      ((E (s.2 c)) ((Equiv.swap c ((E (s.2 c)).symm ⟨s.1, h⟩)) c')).1 else s.1)

/-- The state of a reversed word (newest letter first). -/
noncomputable def st (r : V) : List (Fin d) → V × (Fin d → V)
  | [] => (r, fun c => (E r c).1)
  | c :: l => step E (st r l) c

lemma st_cons_fst (r : V) (c : Fin d) (l : List (Fin d)) :
    (st E r (c :: l)).1 = (st E r l).2 c := rfl

lemma st_cons_snd (r : V) (c : Fin d) (l : List (Fin d))
    (h : G.Adj ((st E r l).2 c) (st E r l).1) :
    (st E r (c :: l)).2 = fun c' => ((E ((st E r l).2 c))
      ((Equiv.swap c ((E ((st E r l).2 c)).symm ⟨(st E r l).1, h⟩)) c')).1 := by
  funext c'
  simp only [st, step, dif_pos h]

/-- Every state labels its neighbours bijectively. -/
theorem inv (r : V) : ∀ l : List (Fin d),
    (∀ c, G.Adj (st E r l).1 ((st E r l).2 c)) ∧ Function.Injective (st E r l).2 ∧
      (∀ y, G.Adj (st E r l).1 y → ∃ c, (st E r l).2 c = y)
  | [] => by
    refine ⟨fun c => (E r c).2, ?_, ?_⟩
    · intro a b h
      exact (E r).injective (Subtype.ext h)
    · intro y hy
      exact ⟨(E r).symm ⟨y, hy⟩, by simp [st]⟩
  | c :: l => by
    have ih := inv r l
    have h : G.Adj ((st E r l).2 c) (st E r l).1 := (ih.1 c).symm
    rw [st_cons_snd E r c l h, st_cons_fst]
    refine ⟨fun c' => (E _ _).2, ?_, ?_⟩
    · intro a b hab
      have := (E _).injective (Subtype.ext hab)
      exact (Equiv.swap _ _).injective this
    · intro y hy
      refine ⟨(Equiv.swap c ((E ((st E r l).2 c)).symm ⟨(st E r l).1, h⟩))
        ((E ((st E r l).2 c)).symm ⟨y, hy⟩), ?_⟩
      simp

/-- The letter just read points back to the previous vertex. -/
lemma st_parent (r : V) (a : Fin d) (l : List (Fin d)) :
    (st E r (a :: l)).2 a = (st E r l).1 := by
  have h : G.Adj ((st E r l).2 a) (st E r l).1 := ((inv E r l).1 a).symm
  rw [st_cons_snd E r a l h]
  simp

/-- The walk from the root spelled by a reversed word. -/
noncomputable def wk (r : V) : (l : List (Fin d)) → G.Walk r (st E r l).1
  | [] => Walk.nil
  | c :: l => (wk r l).concat ((inv E r l).1 c)

lemma wk_length (r : V) : ∀ l : List (Fin d), (wk E r l).length = l.length
  | [] => rfl
  | c :: l => by
    exact (Walk.length_concat (wk E r l) ((inv E r l).1 c)).trans
      (congrArg (· + 1) (wk_length r l))

lemma wk_support_cons (r : V) (c : Fin d) (l : List (Fin d)) :
    (wk E r (c :: l)).support = (wk E r l).support ++ [(st E r (c :: l)).1] := by
  simp [wk, Walk.support_concat, st_cons_fst]

lemma concat_isPath_iff {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).IsPath ↔ p.IsPath ∧ w ∉ p.support := by
  rw [← Walk.isPath_reverse_iff, Walk.reverse_concat, Walk.cons_isPath_iff,
    Walk.isPath_reverse_iff, Walk.support_reverse, List.mem_reverse]

/-- A reduced word spells a path: a non-backtracking walk in an acyclic graph is a path. -/
theorem wk_isPath (hA : G.IsAcyclic) (r : V) :
    ∀ l : List (Fin d), l.IsChain (· ≠ ·) → (wk E r l).IsPath
  | [], _ => Walk.IsPath.nil
  | c :: l, hl => by
    classical
    have hl' : l.IsChain (· ≠ ·) := hl.tail
    have ih := wk_isPath hA r l hl'
    change ((wk E r l).concat ((inv E r l).1 c)).IsPath
    rw [concat_isPath_iff]
    refine ⟨ih, ?_⟩
    intro hy
    match l, hl, hl', ih, hy with
    | [], _, _, _, hy =>
      have hy' : (st E r []).2 c = (st E r []).1 := List.mem_singleton.1 hy
      exact G.ne_of_adj ((inv E r []).1 c) hy'.symm
    | a :: l', hl, _, ih, hy =>
      have hca : c ≠ a := (List.isChain_cons_cons.1 hl).1
      have ih' := (concat_isPath_iff _ _).1 ih
      -- the new vertex `y` and the current vertex `x`, its parent `p`
      have hyx : G.Adj ((st E r (a :: l')).2 c) (st E r (a :: l')).1 :=
        ((inv E r (a :: l')).1 c).symm
      have hyp : (st E r (a :: l')).2 c ≠ (st E r l').1 := by
        rw [← st_parent E r a l']
        exact fun e => hca ((inv E r (a :: l')).2.1 e)
      rw [wk_support_cons, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · set q := (wk E r l').takeUntil _ hy with hq
        have hqp : q.IsPath := ih'.1.takeUntil hy
        have hxq : (st E r (a :: l')).1 ∉ q.support := fun hx =>
          ih'.2 (Walk.support_takeUntil_subset _ hy hx)
        have h1 : (q.concat hyx).IsPath := (concat_isPath_iff _ _).2 ⟨hqp, hxq⟩
        have huniq : (⟨q.concat hyx, h1⟩ : G.Path _ _) = ⟨wk E r (a :: l'), ih⟩ :=
          (hA.subsingleton_path _ _).elim _ _
        have he : q.concat hyx = (wk E r l').concat ((inv E r l').1 a) :=
          congrArg Subtype.val huniq
        obtain ⟨hv, _⟩ := Walk.concat_inj he
        exact hyp hv
      · exact G.ne_of_adj hyx hy

/-- The support of the walk determines the word. -/
theorem support_inj (r : V) : ∀ l₁ l₂ : List (Fin d),
    (wk E r l₁).support = (wk E r l₂).support → l₁ = l₂
  | [], [], _ => rfl
  | [], c :: l, h => by
    have := congrArg List.length h
    simp [Walk.length_support, wk_length] at this
  | c :: l, [], h => by
    have := congrArg List.length h
    simp [Walk.length_support, wk_length] at this
  | a :: l₁, b :: l₂, h => by
    rw [wk_support_cons, wk_support_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have := support_inj r l₁ l₂ h1
    subst this
    simp only [List.cons.injEq, and_true, st_cons_fst] at h2
    rw [(inv E r l₁).2.1 h2]

/-- Two reduced words ending at the same vertex are equal. -/
theorem st_inj (hA : G.IsAcyclic) (r : V) {l₁ l₂ : List (Fin d)}
    (h₁ : l₁.IsChain (· ≠ ·)) (h₂ : l₂.IsChain (· ≠ ·)) (h : (st E r l₁).1 = (st E r l₂).1) :
    l₁ = l₂ := by
  have p1 := wk_isPath E hA r l₁ h₁
  have p2 : ((wk E r l₂).copy rfl h.symm).IsPath := (Walk.isPath_copy _ _ _).2 (wk_isPath E hA r l₂ h₂)
  have : (⟨wk E r l₁, p1⟩ : G.Path _ _) = ⟨_, p2⟩ := (hA.subsingleton_path _ _).elim _ _
  have hs := congrArg (fun p : G.Path r (st E r l₁).1 => p.1.support) this
  simp only [Walk.support_copy] at hs
  exact support_inj E r l₁ l₂ hs

/-- Every vertex is reached by a reduced word. -/
theorem st_surj (r : V) : ∀ {x : V} (_ : G.Walk x r),
    ∃ l : List (Fin d), l.IsChain (· ≠ ·) ∧ (st E r l).1 = x
  | _, .nil => ⟨[], .nil, rfl⟩
  | x, .cons h p => by
    obtain ⟨l, hl, hy⟩ := st_surj r p
    have hadj : G.Adj (st E r l).1 x := hy ▸ h.symm
    obtain ⟨c, hc⟩ := (inv E r l).2.2 x hadj
    match l, hl, hc with
    | [], _, hc => exact ⟨[c], .singleton c, hc⟩
    | a :: l', hl, hc =>
      by_cases hca : c = a
      · subst hca
        refine ⟨l', hl.tail, ?_⟩
        rw [← hc, st_parent]
      · exact ⟨c :: a :: l', List.isChain_cons_cons.2 ⟨hca, hl⟩, hc⟩

end

lemma isChain_ne_reverse {l : List (Fin d)} (h : l.IsChain (· ≠ ·)) :
    l.reverse.IsChain (· ≠ ·) :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => Ne.symm hab)

/-- **Uniqueness of the `d`-regular tree.** A tree whose neighbour sets are all in bijection
with `Fin d` is the frozen word tree, with `treeAdj` as adjacency. -/
theorem exists_equiv (hT : G.IsTree) (E : ∀ v : V, Fin d ≃ G.neighborSet v) :
    ∃ e : TreeVertex d ≃ V, ∀ u v, G.Adj (e u) (e v) ↔ treeAdj u v := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let ψ : TreeVertex d → V := fun u => (st E r u.1.reverse).1
  have hinj : Function.Injective ψ := by
    intro u v h
    have := st_inj E hT.isAcyclic r (isChain_ne_reverse u.2) (isChain_ne_reverse v.2) h
    exact Subtype.ext (List.reverse_injective this)
  -- a reduced reversed word `l` with `(st l).1 = ψ v` is `v` reversed
  have hrec : ∀ (v : TreeVertex d) (l : List (Fin d)), l.IsChain (· ≠ ·) →
      (st E r l).1 = ψ v → v.1 = l.reverse := by
    intro v l hl h
    have := st_inj E hT.isAcyclic r hl (isChain_ne_reverse v.2) h
    rw [this, List.reverse_reverse]
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨p⟩ := hT.connected.preconnected x r
    obtain ⟨l, hl, hx⟩ := st_surj E r p
    refine ⟨⟨l.reverse, isChain_ne_reverse hl⟩, ?_⟩
    simp only [ψ, List.reverse_reverse]
    exact hx
  refine ⟨Equiv.ofBijective ψ ⟨hinj, hsurj⟩, ?_⟩
  intro u v
  change G.Adj (ψ u) (ψ v) ↔ _
  constructor
  · intro hadj
    obtain ⟨c, hc⟩ := (inv E r u.1.reverse).2.2 _ hadj
    have hu := isChain_ne_reverse u.2
    rcases hl : u.1.reverse with _ | ⟨a, l'⟩
    · -- `u` is the root
      rw [hl] at hc
      have hv := hrec v [c] (.singleton c) hc
      left; refine ⟨c, ?_⟩
      have : u.1 = [] := by simpa using hl
      rw [hv, this]; rfl
    · rw [hl] at hc hu
      by_cases hca : c = a
      · subst hca
        rw [st_parent] at hc
        have hv := hrec v l' hu.tail hc
        right; refine ⟨c, ?_⟩
        have : u.1 = (c :: l').reverse := by rw [← hl, List.reverse_reverse]
        rw [this, hv, List.reverse_cons]
      · have hcl : (c :: a :: l').IsChain (· ≠ ·) := List.isChain_cons_cons.2 ⟨hca, hu⟩
        have hv := hrec v (c :: a :: l') hcl hc
        left; refine ⟨c, ?_⟩
        rw [hv, List.reverse_cons, ← hl, List.reverse_reverse]
  · intro h
    rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
    · have : v.1.reverse = c :: u.1.reverse := by rw [hc]; simp
      change G.Adj (st E r u.1.reverse).1 (st E r v.1.reverse).1
      rw [this, st_cons_fst]
      exact (inv E r _).1 c
    · have : u.1.reverse = c :: v.1.reverse := by rw [hc]; simp
      change G.Adj (st E r u.1.reverse).1 (st E r v.1.reverse).1
      rw [this, st_cons_fst]
      exact ((inv E r _).1 c).symm

/-- Neighbour bijections from `encard` (Reader A's degree condition). -/
lemma equiv_of_encard {V : Type} {s : Set V} (h : s.encard = d) : Nonempty (Fin d ≃ s) := by
  have h' : Cardinal.mk s = d := by
    rw [Set.encard, ENat.card] at h
    exact Cardinal.toENat_eq_natCast.1 h
  exact (Cardinal.eq.1 ((Cardinal.mk_fin d).trans h'.symm))

/-- Neighbour bijections from the cardinal (Reader B's degree condition). -/
lemma equiv_of_mk {V : Type} {s : Set V} (h : Cardinal.mk s = d) : Nonempty (Fin d ≃ s) :=
  Cardinal.eq.1 ((Cardinal.mk_fin d).trans h.symm)

end IsingTree
