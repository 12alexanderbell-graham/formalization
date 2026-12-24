import Mathlib

/-!
# Order and leading term at `s = 1` do not depend on the half-plane (run 2026-12-24T0627Z)

General tool, Mathlib only, for any outside claim that states an L-function by an Euler product on a
right half-plane and its continuation by a meromorphic function on `ℂ`.

OpenAI's FunctionFieldBSD `TheoremA` (`BSD.Continuation`) gives a rational continuation that agrees with
the Euler product on `c < Re s` for SOME `c`; the three blind readers of O176 (following the brief) ask for a
meromorphic `f` agreeing with the Euler product on `3/2 < Re s`. This file proves that the order and the leading
coefficient at `s = 1` of a continuation do not depend on which half-plane the agreement is asked on:

* `eventuallyEq_of_eqOn_open`: two functions meromorphic on `ℂ` that agree on a nonempty open set agree on a
  punctured neighbourhood of every point (identity theorem);
* `order_eq_of_leading`: if `L s / (s - 1)^r → a ≠ 0` on the punctured neighbourhood of `1`, then
  `meromorphicOrderAt L 1 = r`;
* `transfer`: from one continuation `L₀` from `Re s > c` with leading term `(r, a)`, EVERY meromorphic `f` that
  agrees with the same Euler product `E` on any half-plane `Re s > c'` has order `r` at `1` and the same limit.

So a reader's rank claim splits into (i) what `TheoremA` gives through `transfer` and (ii) the existence of a
continuation agreeing with the Euler product on `3/2 < Re s` (convergence there: Weil's bounds), which
`TheoremA` does not state; a reader's leading-term claim (`∀ f`, continuation on `3/2 < Re s` → limit) needs only (i).
-/

open Filter Topology

namespace FFBSDHalf

/-- Identity theorem on `ℂ`: meromorphic functions agreeing on a nonempty open set agree near every point,
off the point. -/
theorem eventuallyEq_of_eqOn_open {f g : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hg : MeromorphicOn g Set.univ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (h : Set.EqOn f g U) (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  obtain ⟨x, hx⟩ := hne
  have hfg : MeromorphicOn (f - g) Set.univ := hf.sub hg
  have hx0 : meromorphicOrderAt (f - g) x = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ y in 𝓝 x, (f - g) y = 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [h hy]
    exact this.filter_mono nhdsWithin_le_nhds
  have hz := hfg.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ x) (Set.mem_univ z) hx0
  rw [meromorphicOrderAt_eq_top_iff] at hz
  filter_upwards [hz] with y hy
  simpa [sub_eq_zero] using hy

/-- A leading term `L s / (s - 1)^r → a ≠ 0` at `1` fixes the order of `L` at `1`. -/
theorem order_eq_of_leading {L : ℂ → ℂ} (hL : MeromorphicAt L 1) {r : ℕ} {a : ℂ} (ha : a ≠ 0)
    (h : Tendsto (fun s => L s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a)) :
    meromorphicOrderAt L 1 = (r : ℤ) := by
  have hp : MeromorphicAt (fun s : ℂ => (s - 1) ^ r) 1 := by fun_prop
  have hq : MeromorphicAt (fun s => L s / (s - 1) ^ r) 1 := hL.div hp
  have h0 : meromorphicOrderAt (fun s => L s / (s - 1) ^ r) 1 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hq).mp ⟨a, ha, h⟩
  have hdiv : meromorphicOrderAt (fun s => L s / (s - 1) ^ r) 1 =
      meromorphicOrderAt L 1 - meromorphicOrderAt (fun s : ℂ => (s - 1) ^ r) 1 :=
    meromorphicOrderAt_div hL hp
  have hpow : meromorphicOrderAt (fun s : ℂ => (s - 1) ^ r) 1 = (r : ℤ) := by
    exact meromorphicOrderAt_pow_id_sub_const (𝕜 := ℂ) (x := (1 : ℂ)) (n := r)
  have e : meromorphicOrderAt L 1 - ((r : ℤ) : WithTop ℤ) = 0 := by
    rw [← hpow, ← hdiv]; exact h0
  generalize meromorphicOrderAt L 1 = o at e ⊢
  cases o with
  | top => exact absurd e (by simp)
  | coe n =>
    have : (n : WithTop ℤ) - ((r : ℤ) : WithTop ℤ) = ((n - r : ℤ) : WithTop ℤ) := rfl
    rw [this] at e
    have e' : n - (r : ℤ) = 0 := by exact_mod_cast e
    rw [show n = (r : ℤ) by omega]

/-- The half-plane `c < Re s` is open and nonempty. -/
theorem halfPlane_open (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem halfPlane_nonempty (c : ℝ) : ({s : ℂ | c < s.re} : Set ℂ).Nonempty :=
  ⟨((c + 1 : ℝ) : ℂ), by simp⟩

/-- Transfer along continuations: if `L₀` (meromorphic on `ℂ`) agrees with `E` on `c < Re s` and has leading term
`(r, a)` with `a ≠ 0` at `1`, then every `f` meromorphic on `ℂ` agreeing with `E` on some `c' < Re s` has order
`r` at `1` and the same leading limit. `E` is arbitrary (an Euler product, junk where it does not converge). -/
theorem transfer {E L₀ f : ℂ → ℂ} {c c' : ℝ} (hL₀ : MeromorphicOn L₀ Set.univ)
    (hE₀ : ∀ s : ℂ, c < s.re → L₀ s = E s) (hf : MeromorphicOn f Set.univ)
    (hEf : ∀ s : ℂ, c' < s.re → f s = E s) {r : ℕ} {a : ℂ} (ha : a ≠ 0)
    (hlead : Tendsto (fun s => L₀ s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a)) :
    meromorphicOrderAt f 1 = (r : ℤ) ∧
      Tendsto (fun s => f s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a) := by
  have hEq : Set.EqOn f L₀ {s : ℂ | max c c' < s.re} := by
    intro s hs
    have hs' : max c c' < s.re := hs
    rw [hEf s (lt_of_le_of_lt (le_max_right _ _) hs'), hE₀ s (lt_of_le_of_lt (le_max_left _ _) hs')]
  have hev : f =ᶠ[𝓝[≠] (1 : ℂ)] L₀ :=
    eventuallyEq_of_eqOn_open hf hL₀ (halfPlane_open _) (halfPlane_nonempty _) hEq 1
  have hlim : Tendsto (fun s => f s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 a) := by
    refine hlead.congr' ?_
    filter_upwards [hev] with s hs
    rw [hs]
  exact ⟨order_eq_of_leading (hf 1 (Set.mem_univ 1)) ha hlim, hlim⟩

/-- A rational function of `exp ((1 - s) * w)` (OpenAI's `BSD.atShift`/`lValue` shape, `w = log q`) is meromorphic
on `ℂ`. -/
theorem meromorphicOn_ratExp (P Q : Polynomial ℂ) (w : ℂ) :
    MeromorphicOn (fun s : ℂ => P.eval (Complex.exp ((1 - s) * w)) /
      Q.eval (Complex.exp ((1 - s) * w))) Set.univ := by
  have hP : Differentiable ℂ (fun s : ℂ => P.eval (Complex.exp ((1 - s) * w))) :=
    (Polynomial.differentiable P).comp (by fun_prop)
  have hQ : Differentiable ℂ (fun s : ℂ => Q.eval (Complex.exp ((1 - s) * w))) :=
    (Polynomial.differentiable Q).comp (by fun_prop)
  intro s _
  exact (hP.analyticAt s).meromorphicAt.div (hQ.analyticAt s).meromorphicAt

end FFBSDHalf
