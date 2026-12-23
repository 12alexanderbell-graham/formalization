# Blind reading brief: target O, OpenAI release update of 2026-12-19 (rev 25d68c071): the ShaAV challenge

Committed before any reader runs (run 2026-12-23T0427Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
The session that wrote this brief has seen the frozen statement (runs of 2026-12-20); this brief therefore gives
only the claim's name and the standard textbook definitions in their usual notation, and makes no choice for you.
Same protocol as the ShaFiniteness brief of run 2026-12-23T0027Z (`runs/2026-12-23T0027Z/O/sha/BRIEF.md`), which you
must NOT open (it sits next to readings of another claim).

**Claim.** The release has a comparator challenge named `ShaAV`. The claim is: *for every number field k and every
abelian variety A over k, the Tate–Shafarevich group Ш(A/k) is finite.*

**Standard definitions (textbook notation; e.g. Milne, Abelian Varieties, §I.1 and Arithmetic Duality Theorems,
§I.6):**

- A *variety* over a field k is a geometrically integral separated scheme of finite type over k. An *abelian variety*
  over k is a complete (proper over k) group variety: a variety A over k with morphisms of k-schemes m : A ×ₖ A → A,
  inv : A → A and a point e : Spec k → A making A a group object in k-schemes. (Commutativity and smoothness follow;
  you need not assume them.)
- For a k-algebra R, the R-points A(R) are the morphisms of k-schemes Spec R → A; the group law makes A(R) a group
  (commutative for an abelian variety). A k-algebra map R → S induces A(R) → A(S).
- Ш(A/k) = ker( H¹(k, A) → ∏_v H¹(k_v, A) ), where v runs over all places of k (every infinite place, real or
  complex, and every finite place, i.e. every nonzero prime of the ring of integers), k_v is the completion of k at v,
  and for a field F containing k, H¹(F, A) = H¹(Gal(F̄/F), A(F̄)) is the first continuous Galois cohomology group (Krull
  topology on the Galois group, discrete topology on A(F̄)) of the points of A over an algebraic closure F̄ of F; the
  map is the one induced by an embedding k̄ → k̄_v over k (restriction of cocycles along Gal(k̄_v/k_v) → Gal(k̄/k),
  composed with A(k̄) → A(k̄_v)).

You have NOT seen, and must not look for, any Lean formalization of Ш or of abelian varieties outside Mathlib: not
OpenAI's release, not any file under `/home/claude/ext/` except Mathlib's sources, not `runs/` other than your own
folder, no web. You may read Mathlib at `/home/claude/ext/pin/.lake/packages/mathlib` (the Mathlib of OpenAI's pin)
for general notions: `AlgebraicGeometry.Scheme`, `AlgebraicGeometry.Spec`, `CategoryTheory.Over`, morphism properties
(`AlgebraicGeometry.IsProper`, `IsSeparated`, `LocallyOfFiniteType`, `QuasiCompact`, geometric properties such as
`GeometricallyIntegral` if present), group objects (`CategoryTheory.GrpObj`, `Grp_`, `CategoryTheory.MonObj`),
`AlgebraicClosure`, `Field.absoluteGaloisGroup` (and `.map`, `.mapOfAlgebra`), `krullTopology`, `NumberField`,
`NumberField.InfinitePlace` (and `.Completion`), `IsDedekindDomain.HeightOneSpectrum` (and `adicCompletion`), group
cohomology (`groupCohomology`, `TopRep`, `continuousCohomology`, or your own cocycles). Do not open Mathlib files
whose name contains `Sha`, `Selmer`, `TateShafarevich`, `BSD` or `AbelianVariet` (if any exist).

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-23T0427Z/O/shaav/<your letter>/reading.lean`, inside
`namespace ReaderShaAV<your letter>` (`ReaderShaAVA`, `ReaderShaAVB`, `ReaderShaAVC`), with every definition the
claim needs written by you from the definitions above, and the claim as `theorem reading_shaav_finite : … := sorry`,
as literally as possible (quantified over every number field and every abelian variety over it). Fix and justify, in
a comment block below the code:
- what an abelian variety is in your file (which Mathlib notions; how "group variety" and "complete" are expressed);
- the points A(R) and the Galois action on A(k̄);
- the group H¹: continuous cocycles modulo coboundaries, or Mathlib's cohomology (say which; if you write your own,
  require continuity for the Krull topology and the discrete topology on points);
- the places and local fields k_v (which Lean types), and the local points A(k̄_v);
- how Gal(k̄_v/k_v) maps to Gal(k̄/k) and how A(k̄) maps to A(k̄_v), and whether your Ш depends on the choice of
  embedding;
- junk values: `Finite` of a type that is accidentally a subsingleton, a product or kernel that is trivially the
  whole group, an empty index set of places, a structure no abelian variety can satisfy or that every scheme
  satisfies. Say why your Ш cannot be trivially finite.

Check names and arities in Mathlib's source. Check the file compiles: `cd /home/claude/ext/pin && export
PATH=$HOME/.elan/bin:$PATH && timeout 1500 lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorem). No git commands. Reply with the file path, the theorem's statement, and one line
each for the abelian variety, H¹, the local fields, the maps, and the quantifier.
