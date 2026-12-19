# O44 referee: the first round's triangle readings (run 2026-12-19T1627Z)

Referee: a fresh Sonnet subagent, shown only the source text (introduction lines 36-38 and cor:directed-cycle-consequences (ii), from `runs/2026-12-10T0828Z/O/seymour/sources/`) and the readings (reader A `reading_triangle`, reader B `reading_seymour_directed_triangle`, run 2026-11-27T1428Z, with the definitions they use), plus the corrected versions A', B' (each reader's text with `∀ v, n ≤ 3·|{u | u → v}|` added). Its reply, verbatim:

1. Reader A does not match the source. The source assumes both δ⁺(D) ≥ n/3 and δ⁻(D) ≥ n/3. A assumes only the out-degree bound (hdeg uses N1 G v = {u | Adj v u}) and drops the in-degree hypothesis. A's theorem is therefore strictly stronger than the source. It says min out-degree ≥ n/3 forces a directed triangle in an oriented graph. That is the Caccetta–Häggkvist case r=3, which is a famous open conjecture. So A is not a faithful reading, and as a formal statement it is not something the source proves. Its other parts (IsOriented, the triangle, n ≤ 3·ncard in ℕ, Nonempty) are fine.

2. Reader B has the same defect. B states only the out-degree hypothesis (G.N1 v = out-neighbours) and omits in-degree. B's statement is stronger than the source and amounts to the open conjecture. The structure (loopless, no opposite arcs) and the triangle conclusion are fine.

3. A' is faithful. The added hypothesis {u | G.Adj u v} is exactly N⁻(v) = {u : u→v}, quantified over all v, which expresses δ⁻ ≥ n/3. The condition n ≤ 3·d in ℕ is equivalent to d ≥ n/3. Nonempty V and Fintype V give "nonempty finite". IsOriented is loopless plus no opposite arcs; multiple arcs cannot occur in a relation. The triangle a→b→c→a is automatically on three distinct vertices in an oriented graph, since a repeated vertex would give a loop. ncard is the true cardinality because V is finite. I see no remaining defect.

4. B' is faithful for the same reasons. hin uses {u | G.adj u v}, which is the in-neighbourhood. The inequality is in ℕ, V is Fintype and Nonempty, and the structure encodes "oriented". The conclusion is the directed triangle. I see no remaining defect.

5. A: defect; B: defect; A': faithful; B': faithful
