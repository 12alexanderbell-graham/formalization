# Writer brief: Hecke reader A, the ray-class to idèle-class dictionary (row O174, run 2026-12-16T1027Z)

Goal: prove `TargetO.HAHecke.A.RayClassBridge χ` for every number field `K : Type` and every
`χ : ReaderHAA.FiniteOrderHeckeCharacter K` (then, with `Closure.HAHeckeUniv`'s transport if time allows, every
universe). Read: `runs/2026-12-16T0827Z/O/heckeartin/A/reading.lean` (A's structure: modulus `𝔪 ≠ ⊥`, a set
`realPlaces` of real places, `toFun` on integral ideals, multiplicative on nonzero ideals, value 1 on `⊤`, zero
exactly off ideals coprime to `𝔪`, finite order on coprime ideals, trivial on `span {α}` for integral `α ≠ 0` with
`α - 1 ∈ 𝔪` and `α` positive at every place of `realPlaces`); `.../closure/Hecke.lean` lines 298-375
(`RayClassBridge`, `factorA_eq`, `hecke_closes_A_of_bridge`); the frozen file
`/home/claude/ext/oai/lean/ComparatorChallenges/HeckeArtin.lean` (`HeckeCharacter`, `ideleSingle`,
`IsUnramifiedAt`).

`RayClassBridge χ`: there is `ψ : HeckeCharacter K` (continuous, `→ₜ*` from `(AdeleRing (𝓞 K) K)ˣ` to `ℂ`,
trivial on `Kˣ`, finite order) such that for every prime `v` coprime to `𝔪`: `ψ` is trivial on the local units at
`v`, and `ψ (ideleSingle v x) = χ.toFun v.asIdeal` for every `x` of valuation `exp (-1)`.

## Plan (the classical construction)
1. **χ on divisors.** Let `G` = finitely supported `ℤ`-valued functions on the primes coprime to `𝔪`. Define
   `χ̃ : G →* ℂˣ`, `χ̃ n = ∏ χ(v)^(n v)` (zpow; `χ(v) ≠ 0` for coprime `v`, and `χ(v)^N = 1`). Show `χ̃` of the
   divisor of an integral ideal coprime to `𝔪` is `χ` of it (factorization into primes + multiplicativity).
2. **χ̃ is trivial on the ray in `Kˣ`.** If `γ ∈ Kˣ` has `v(γ - 1) ≤ v(𝔪)`-wise congruence `γ ≡ 1 mod^× 𝔪` (i.e.
   `γ = a/b` with `a, b` integral and coprime to `𝔪`, `a - b ∈ 𝔪 b`-type condition; choose the formulation that
   is easiest) and positive at `realPlaces`, then `χ̃(div' γ) = 1` (div' = divisor restricted to primes coprime to
   `𝔪`). Route: pick `b ∈ 𝓞 K` with `b γ ∈ 𝓞 K`, `b - 1 ∈ 𝔪` (CRT: the denominator ideal of `γ` is coprime to `𝔪`),
   replace `b` by `b²` (totally positive), apply `trivial_on_ray` to `b²` and to `b² γ`.
3. **Approximation.** For every idèle `a` there is `α ∈ Kˣ` with `α a_v ≡ 1 mod^× 𝔪` at each `v ∣ 𝔪` and `α a_w > 0`
   at each `w ∈ realPlaces`. Finite places: CRT / density of `K` in `∏_{v∣𝔪} K_v`. Real places: weak approximation
   (search Mathlib: `NumberField.InfinitePlace`, `exists_...`, `denseRange`, `InfiniteAdeleRing`, the unit-theorem
   files `Mathlib/NumberTheory/NumberField/Units/`); combine both with a CRT trick (multiply by `1 + m t`, `m` in a
   high power of `𝔪`).
4. **ψ.** `ψ(a) := χ̃(div'(α a))` for any `α` from step 3 (the divisor of an idèle at coprime primes: `-log v(a_v)`,
   finitely many nonzero by the restricted product); independent of `α` by step 2; a homomorphism; `ψ(x) = 1` for
   `x ∈ Kˣ` (take `α = x⁻¹`); `ψ^N = 1`; `ψ` is trivial on the subgroup `U` (`a_v ∈ 1 + 𝔪 O_v` at `v ∣ 𝔪`,
   `a_v ∈ O_v^×` elsewhere, `a_w > 0` at `realPlaces`) which is open, so `ψ` is continuous (a homomorphism trivial
   on an open subgroup is locally constant). Local values at coprime `v`: `α = 1` works for `ideleSingle v x`, and
   its divisor is `v` to the power `-log v(x)`.

This is a large construction. Priority: get the statement `RayClassBridge χ` proved from clearly named lemmas;
then fill the lemmas in the order 1, 2, 4 (hom, principal, finite order, local values), 3, continuity. Any lemma you
cannot finish: leave it as ONE named `sorry` lemma with a precise statement, and say in your reply what it needs.
Do not weaken `RayClassBridge` or change A's definitions.

## Practical
Oleans in `/home/claude/w7` (`ComparatorChallenges.HeckeArtin`, `Readings.HAA`, `Readings.HAB`, `Readings.HAC`,
`Closure.HAHecke`, `Closure.HAArtinUniv`, `Closure.HAHeckeUniv`). Your file:
`/home/claude/formalization/runs/2026-12-16T1027Z/O/heckeuniv/RayClass.lean`, module `Closure.HARayClass`,
namespace `TargetO.HARayClass`. Compile one at a time:
`cd /home/claude/formalization && flock /tmp/pinlean.lock scripts/external/mk_module.sh /home/claude/w7 Closure.HARayClass /home/claude/formalization/runs/2026-12-16T1027Z/O/heckeuniv/RayClass.lean`.
Mathlib sources: `/home/claude/pin/.lake/packages/mathlib/Mathlib` (grep exact names; never guess). End the file
with `#print axioms` of the main theorem `rayClassBridge` (and of each finished lemma if useful). Do not git
commit. Hard time limit: 55 minutes; at the limit, make sure the file compiles (with named sorry lemmas) and reply:
file path, compile line, axioms lines, the list of sorry lemmas with what each needs.
