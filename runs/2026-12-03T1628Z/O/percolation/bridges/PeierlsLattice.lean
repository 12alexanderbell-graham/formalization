import Closure.PercolationPeierlsCore

/-!
# Peierls on `ℤ^d` from a planar slice (target O, family O145, auditor run 2026-12-03T1628Z)

Generic: any edge type with an injective map `bond : ℤ² → Fin 2 → E` (the edges `{u, u + e₁}`
and `{u, u + e₂}` of a planar slice) gives blocks `{bond u 0, bond u 1}` to which
`Peierls.survival` applies; an infinite active cluster is an infinite cluster for any adjacency
`R` in which an open `bond u k` joins `u` and `u + e_k`. The slice of `ℤ^d` (`d ≥ 2`) is
`emb u = u.1 e₀ + u.2 e₁`.
-/

set_option autoImplicit false

namespace PercPeierls

namespace Lattice

open PlanarBoundary Peierls

/-- The two positive unit steps of `ℤ²`. -/
def unit : Fin 2 → Point := ![(1,0),(0,1)]

variable {E : Type*}

/-- The block of site `u`: its two positive bonds. -/
def blocks [DecidableEq E] (bond : Point → Fin 2 → E) (u : Point) : Finset E := {bond u 0, bond u 1}

theorem blocks_card [DecidableEq E] (bond : Point → Fin 2 → E) (u : Point) :
    (blocks bond u).card ≤ 2 := Finset.card_le_two

theorem blocks_disjoint [DecidableEq E] (bond : Point → Fin 2 → E)
    (hinj : ∀ u v k l, bond u k = bond v l → u = v) :
    Pairwise (fun u v => Disjoint (blocks bond u) (blocks bond v)) := by
  intro u v huv
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [blocks, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with h | h <;> exact huv (hinj _ _ _ _ h)

theorem adj_step [DecidableEq E] (bond : Point → Fin 2 → E) {ω : E → Bool} {x y : Point}
    (h : Adj (blocks bond) ω x y) :
    ∃ k : Fin 2, (y = x+unit k ∧ ω (bond x k) = true) ∨ (x = y+unit k ∧ ω (bond y k) = true) := by
  obtain ⟨⟨d, rfl⟩, hx, hy⟩ := h
  have hx0 : ω (bond x 0) = true := hx _ (by simp [blocks])
  have hx1 : ω (bond x 1) = true := hx _ (by simp [blocks])
  have hy0 : ω (bond (x+outward d) 0) = true := hy _ (by simp [blocks])
  have hy1 : ω (bond (x+outward d) 1) = true := hy _ (by simp [blocks])
  fin_cases d
  · refine ⟨1, Or.inr ⟨?_, hy1⟩⟩
    ext <;> simp [outward, unit]
  · exact ⟨0, Or.inl ⟨by simp [outward, unit], hx0⟩⟩
  · exact ⟨1, Or.inl ⟨by simp [outward, unit], hx1⟩⟩
  · refine ⟨0, Or.inr ⟨?_, hy0⟩⟩
    ext <;> simp [outward, unit]

/-- Peierls survival transported to any adjacency in which open slice bonds connect. -/
theorem lattice_survival [DecidableEq E] (bond : Point → Fin 2 → E)
    (hinj : ∀ u v k l, bond u k = bond v l → u = v)
    (R : (E → Bool) → Point → Point → Prop)
    (hR : ∀ ω u k, ω (bond u k) = true → R ω u (u+unit k) ∧ R ω (u+unit k) u)
    (p : unitInterval) (hp : 2*(1-(p : ℝ)) ≤ (1/100 : ℝ)^4)
    (A : Set (E → Bool)) (hA : ∀ ω, {v | Relation.ReflTransGen (R ω) (0,0) v}.Infinite → ω ∈ A) :
    0 < law p A := by
  refine survival p (blocks bond) (blocks_disjoint bond hinj) (blocks_card bond) hp A ?_
  intro ω hω
  apply hA
  refine hω.mono ?_
  rintro v ⟨_, hv⟩
  change Relation.ReflTransGen (R ω) (0,0) v
  induction hv with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨k, ⟨rfl, ho⟩ | ⟨rfl, ho⟩⟩ := adj_step bond hab
    · exact ih.tail (hR ω _ k ho).1
    · exact ih.tail (hR ω _ k ho).2

/-- `Relation.ReflTransGen` along a map, in the plain form (Mathlib's `ReflTransGen.lift` states it
with `≤` between relations, which elaborates poorly when the target relation must be inferred). -/
theorem rtg_map {α β : Type*} {r : α → α → Prop} {q : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → q (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen q (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-! ### The planar slice of `ℤ^d`, `d ≥ 2` -/

section Slice

variable {d : ℕ} (hd : 2 ≤ d)

/-- First coordinate. -/
def i0 : Fin d := ⟨0, by omega⟩
/-- Second coordinate. -/
def i1 : Fin d := ⟨1, by omega⟩

theorem i0_ne_i1 : i0 hd ≠ i1 hd := by simp [i0, i1, Fin.ext_iff]

/-- The coordinate of the unit step `k`. -/
def dir (k : Fin 2) : Fin d := if k = 0 then i0 hd else i1 hd

/-- The planar slice `u ↦ u.1 e₀ + u.2 e₁`. -/
def emb (u : Point) : Fin d → ℤ := Pi.single (i0 hd) u.1+Pi.single (i1 hd) u.2

theorem emb_i0 (u : Point) : emb hd u (i0 hd) = u.1 := by
  simp [emb, (i0_ne_i1 hd)]

theorem emb_i1 (u : Point) : emb hd u (i1 hd) = u.2 := by
  simp [emb, (i0_ne_i1 hd).symm]

theorem emb_injective : Function.Injective (emb hd) := by
  intro u v h
  have h0 := congrFun h (i0 hd)
  have h1 := congrFun h (i1 hd)
  rw [emb_i0, emb_i0] at h0
  rw [emb_i1, emb_i1] at h1
  exact Prod.ext h0 h1

theorem emb_zero : emb hd (0,0) = 0 := by
  simp [emb]

theorem emb_unit (u : Point) (k : Fin 2) :
    emb hd (u+unit k) = emb hd u+Pi.single (dir hd k) 1 := by
  fin_cases k
  · simp only [unit, dir, emb]
    simp [Pi.single_add]
    abel
  · simp only [unit, dir, emb]
    simp [Pi.single_add]
    abel

theorem pair_inj {u v : Point} {k l : Fin 2} (h : s(u, u+unit k) = s(v, v+unit l)) : u = v := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hk : u = u+unit k+unit l := by rw [h2]; exact h1
    fin_cases k <;> fin_cases l <;> simp [unit, Prod.ext_iff] at hk <;> omega

theorem emb_pair_inj {u v : Point} {k l : Fin 2}
    (h : s(emb hd u, emb hd (u+unit k)) = s(emb hd v, emb hd (v+unit l))) : u = v := by
  have h' : Sym2.map (emb hd) s(u, u+unit k) = Sym2.map (emb hd) s(v, v+unit l) := by
    simpa only [Sym2.map_mk] using h
  exact pair_inj (Sym2.map.injective (emb_injective hd) h')

theorem single_abs_sum (j : Fin d) (x : Fin d → ℤ) :
    ∑ i, |x i - (x+Pi.single j 1 : Fin d → ℤ) i| = 1 := by
  have : ∀ i, |x i - (x+Pi.single j 1 : Fin d → ℤ) i| = (Pi.single j (1 : ℤ) : Fin d → ℤ) i := by
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp

theorem single_natAbs_sum (j : Fin d) (x : Fin d → ℤ) :
    ∑ i, (x i - (x+Pi.single j 1 : Fin d → ℤ) i).natAbs = 1 := by
  have : ∀ i, (x i - (x+Pi.single j 1 : Fin d → ℤ) i).natAbs = (Pi.single j (1 : ℕ) : Fin d → ℕ) i := by
    intro i
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp

end Slice

/-- The parameter used: `p₀ = 1 - 1/(2·10⁸)`. -/
noncomputable def p0 : unitInterval :=
  ⟨1-1/(2*10^8), by constructor <;> norm_num⟩

theorem p0_lt_one : (p0 : ℝ) < 1 := by simp [p0]

theorem p0_hp : 2*(1-(p0 : ℝ)) ≤ (1/100 : ℝ)^4 := by simp [p0]; norm_num

end Lattice

end PercPeierls
