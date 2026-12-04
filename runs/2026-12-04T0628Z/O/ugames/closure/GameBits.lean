import ComparatorChallenges.UniqueGamesTheorem

namespace ClosureUGTBits

open OAI.UniqueGamesTheorem.Foundations.Complexity
open OAI.UniqueGamesTheorem.Foundations.Target

theorem encodeWord_succ (n : Nat) : encodeWord (n + 1) = true :: encodeWord n := by
  simp [encodeWord, List.replicate_succ]

theorem encodeWord_append_inj : ∀ (a b : Nat) (r s : List Bool),
    encodeWord a ++ r = encodeWord b ++ s → a = b ∧ r = s
  | 0, 0, r, s, h => by simpa [encodeWord] using h
  | 0, b + 1, r, s, h => by rw [encodeWord_succ] at h; simp [encodeWord] at h
  | a + 1, 0, r, s, h => by rw [encodeWord_succ] at h; simp [encodeWord] at h
  | a + 1, b + 1, r, s, h => by
      simp only [encodeWord_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := encodeWord_append_inj a b r s h
      exact ⟨by rw [this.1], this.2⟩

theorem encodeWord_ne_nil (a : Nat) (r : List Bool) : encodeWord a ++ r ≠ [] := by
  simp [encodeWord]

theorem encodeWords_injective : Function.Injective encodeWords := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons b l2 => exact absurd h.symm (encodeWord_ne_nil _ _)
  | cons a l1 ih =>
    intro l2 h
    cases l2 with
    | nil => exact absurd h (encodeWord_ne_nil _ _)
    | cons b l2 =>
      have := encodeWord_append_inj a b _ _ h
      rw [this.1, ih this.2]

theorem flatMap_injective {α β : Type*} (f : α → List β) (k : Nat) (hk : 0 < k)
    (hlen : ∀ a, (f a).length = k) (hf : Function.Injective f) :
    Function.Injective (fun l : List α => l.flatMap f) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons b l2 =>
      have := congrArg List.length h
      simp [List.flatMap_cons, hlen] at this
      omega
  | cons a l1 ih =>
    intro l2 h
    cases l2 with
    | nil =>
      have := congrArg List.length h
      simp [List.flatMap_cons, hlen] at this
      omega
    | cons b l2 =>
      simp only [List.flatMap_cons] at h
      have := List.append_inj h (by rw [hlen, hlen])
      rw [hf this.1, ih this.2]

theorem table_ext {q : Nat} (t1 t2 : PermutationTable q) (h : t1.images = t2.images) :
    t1 = t2 := by
  obtain ⟨i1, v1, l1, r1⟩ := t1
  obtain ⟨i2, v2, l2, r2⟩ := t2
  simp only at h
  subst h
  have hv : v1 = v2 := by
    apply Vector.ext
    intro i hi
    have e1 := l1 v2[(⟨i, hi⟩ : Fin q)]
    have e2 := r2 ⟨i, hi⟩
    have key : ∀ x : Fin q, x = ⟨i, hi⟩ → v1[x] = v1[(⟨i, hi⟩ : Fin q)] := by
      rintro x rfl; rfl
    exact (key _ e2).symm.trans e1
  subst hv
  rfl

theorem tableWords_injective {q : Nat} : Function.Injective (@tableWords q) := by
  intro t1 t2 h
  apply table_ext
  unfold tableWords at h
  have h' := List.map_injective_iff.mpr Fin.val_injective h
  exact Vector.toList_inj.mp h'

theorem constraintWords_injective {n q : Nat} :
    Function.Injective (@constraintWords n q) := by
  intro c1 c2 h
  obtain ⟨s1, t1, p1⟩ := c1
  obtain ⟨s2, t2, p2⟩ := c2
  simp only [constraintWords, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hs, ht, hp⟩ := h
  have := tableWords_injective hp
  rw [Fin.ext hs, Fin.ext ht, this]

theorem constraintWords_length {n q : Nat} (c : Constraint n q) :
    (constraintWords c).length = 2 + q := by
  simp [constraintWords, tableWords]
  omega

theorem gameWords_injective (q : Nat) : Function.Injective (@gameWords q) := by
  intro g1 g2 h
  obtain ⟨v1, c1, h1⟩ := g1
  obtain ⟨v2, c2, h2⟩ := g2
  simp only [gameWords, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hv, -, -, hc⟩ := h
  subst hv
  have := flatMap_injective (@constraintWords v1 q) (2 + q) (by omega)
    constraintWords_length constraintWords_injective hc
  subst this
  rfl

theorem gameBits_injective (q : Nat) :
    Function.Injective (@OAI.UniqueGamesTheorem.Foundations.Complexity.gameBits q) := by
  intro g1 g2 h
  exact gameWords_injective q (encodeWords_injective h)

end ClosureUGTBits

#print axioms ClosureUGTBits.gameBits_injective
