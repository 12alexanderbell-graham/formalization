import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Readings.Heisenberg
import Closure.HL.HFrozen
import Closure.HL.HEdges
import Closure.HL.ClosureA
import Closure.HL.ClosureB
import Closure.HL.ClosureC

/-!
# O157: readers A's and B's `reading_dynamics`, closed from OpenAI's library (run 2026-12-18T0427Z)

The 2026-12-12 adjudication (`runs/2026-12-12T0228Z/adjudication/O157.md`) filed two parts of these readings as
UNDISCLOSED and not closable from the frozen statement: the box-independence of the infinite-volume dynamics
(readers A and B) and the norm continuity of `t ↦ τ_t(A)` (reader A). The frozen statement indeed gives only the
centred boxes `[-n,n]^d`, for `d ≥ 3`, `ℓ ≥ 1`. But OpenAI's library (the solution of the challenge, pin 3344da5)
proves both, for every `d` and `ℓ`:

* `OAI.Heisenberg.dynamics_tendsto_exhausting`: along every sequence of finite sets that eventually contains each
  finite set, the finite-volume dynamics converges in norm to `dynamics d ℓ t A`;
* `OAI.Heisenberg.dynamics_continuous`: `t ↦ dynamics d ℓ t B` is continuous.

This module proves readers A's, B's and C's full `reading_dynamics` statements (`A_dyn_Stmt`, `B_dyn_Stmt`, `C_dyn_Stmt`,
every `d`, `twoS`, every exhausting sequence; for C every model) from these two theorems through the bridges of
`runs/2026-12-09T0828Z/O/heisenberg/closure/` (re-targeted at the library in `runs/2026-12-18T0227Z/O/heisenberg/lib/`):
reader A's algebra is `*`-isometrically isomorphic to the frozen one (`Psi`), carrying `tauLoc` to
`finiteDynamics` (`Psi_tauLoc`); reader B's algebra is the frozen one (`toF`, `B_evolveFin_eq`).

General tool: `eventually_subset_of_exhaust` (a monotone sequence of finite sets covering every point eventually
contains every finite set), any type.
-/

namespace ClosureH

open OAI.Heisenberg
open Filter Topology

/-- General tool: a monotone sequence of finsets whose union is everything eventually contains every finite set. -/
theorem eventually_subset_of_exhaust {α : Type*} (Λ : ℕ → Finset α) (hm : Monotone Λ)
    (hx : ∀ x, ∃ n, x ∈ Λ n) (F : Finset α) : ∀ᶠ n in atTop, F ⊆ Λ n := by
  have h : ∀ x ∈ F, ∀ᶠ n in atTop, x ∈ Λ n := fun x _ => by
    obtain ⟨n0, hn0⟩ := hx x
    exact eventually_atTop.2 ⟨n0, fun n hn => hm hn hn0⟩
  filter_upwards [(eventually_all_finset F).2 h] with n hn y hy using hn y hy

/-- The library's convergence along the centred boxes, for every `d`, `ℓ` (no `3 ≤ d`, `1 ≤ ℓ`). -/
theorem dynConv_lib (d ℓ : ℕ) : DynamicsConverges d ℓ := fun t A =>
  dynamics_tendsto_exhausting d ℓ (fun n => box d n)
    (eventually_subset_of_exhaust (fun n => box d n) (fun _ _ h => box_mono h) box_exhaust) t A

/-! ## Reader A -/

/-- Reader A's full `reading_dynamics`, every `d`, `twoS`, every monotone exhausting box sequence, and norm
continuity, from OpenAI's library. -/
theorem A_dyn_of_lib : A_dyn_Stmt := by
  intro d ℓ
  have hconv := dynConv_lib d ℓ
  refine ⟨fun Λ _ hm hx t A => ?_, fun A => ?_⟩
  · have h1 : Tendsto (fun n => finiteDynamics d ℓ (Λ n) t (Psi d ℓ A)) atTop
        (𝓝 (dynamics d ℓ t (Psi d ℓ A))) :=
      dynamics_tendsto_exhausting d ℓ Λ (eventually_subset_of_exhaust Λ hm hx) t (Psi d ℓ A)
    have h2 := (Psi_symm_isometry.continuous.tendsto _).comp h1
    rw [Psi_symm_dynamics hconv, StarAlgEquiv.symm_apply_apply] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, ← Psi_tauLoc, StarAlgEquiv.symm_apply_apply]
  · have h : (fun t : ℝ => ReaderHA.tau t A) =
        fun t => (Psi d ℓ).symm (dynamics d ℓ t (Psi d ℓ A)) := by
      funext t
      rw [Psi_symm_dynamics hconv, StarAlgEquiv.symm_apply_apply]
    rw [h]
    exact Psi_symm_isometry.continuous.comp (dynamics_continuous (Psi d ℓ A))

/-- The library closes reader A's `reading_dynamics` claim outright. -/
theorem A_reading_dynamics_lib : type_of% @ReaderHA.reading_dynamics := A_dyn_of_lib

/-! ## Reader B -/

/-- Reader B's full `reading_dynamics`, every `d`, `twoS`, `t`, `A`, every monotone exhausting `Finset` sequence,
from OpenAI's library. -/
theorem B_dyn_of_lib (d ℓ : ℕ) (t : ℝ) (A : ReaderHB.QL d ℓ) : B_dyn_Stmt d ℓ t A := by
  refine ⟨ofF (dynamics d ℓ t (toF A)), fun Λ hm hx => ?_⟩
  have h1 := dynamics_tendsto_exhausting d ℓ Λ (eventually_subset_of_exhaust Λ hm hx) t (toF A)
  have h2 := (continuous_subtype_val.tendsto _).comp h1
  rw [coe_ofF]
  refine h2.congr fun k => ?_
  rw [Function.comp_apply, ← B_evolveFin_eq, coe_toF]

/-- The library closes reader B's `reading_dynamics` claim outright. -/
theorem B_reading_dynamics_lib : type_of% @ReaderHB.reading_dynamics := B_dyn_of_lib

/-! ## Reader C -/

/-- Reader C's full `reading_dynamics` (every `n`, `d`, every model `M`), from the library's convergence along
the centred boxes for every `d`, `ℓ` (the 2026-12-09 closure had it for `d ≥ 3`, `n ≥ 1` only, from the frozen
statement). -/
theorem C_dyn_of_lib : C_dyn_Stmt := fun n d M =>
  ⟨_, isDynamics_transport M (modelA n d) _ (isDynamics_model (dynConv_lib d n))⟩

/-- The library closes reader C's `reading_dynamics` claim outright. -/
theorem C_reading_dynamics_lib : type_of% @ReaderHC.reading_dynamics := C_dyn_of_lib

end ClosureH

#print axioms ClosureH.A_reading_dynamics_lib
#print axioms ClosureH.B_reading_dynamics_lib
#print axioms ClosureH.C_reading_dynamics_lib
#print axioms OAI.Heisenberg.dynamics_tendsto_exhausting
#print axioms OAI.Heisenberg.dynamics_continuous
