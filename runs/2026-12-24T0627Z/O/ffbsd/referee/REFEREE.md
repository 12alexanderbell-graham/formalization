# Referee report: the Re s > 3/2 half-plane in FunctionFieldBSD

## 1. Claim or background?

Verdict: background. The half-plane is not part of the claim being certified.

The rank and leading-term parts of BSD are statements about one function: the rational function of u = q^{-s} that the Euler product defines. Tate's formulation, which the brief cites, and the brief's own paragraph both treat two facts as known before the conjecture is stated: Grothendieck's rationality theorem and the convergence of the product for Re s > 3/2 (from the Weil bounds |α| = q_v^{1/2}). The brief's sentence "ord_{s=1} and the leading coefficient are taken for this rational function" presupposes these facts. It does not conjecture them. The half-plane only serves to pin down the function, and any right half-plane does that equally well. The theorem `transfer` proves this: two meromorphic functions on ℂ that agree with the Euler product E on Re s > c and on Re s > c' have the same order at s = 1 and the same leading coefficient. So the half-plane cannot change what is claimed about s = 1.

## 2. Classification of the readings

- **A, rank (existential).** Stronger than the claim, but harmlessly so. This is a Translation defect caused by the brief. `rank_iff` (proved for B's predicate; A's has the same shape) shows the existential form is equivalent to two things together: the claim in its "some half-plane" form, plus the existence of a continuation that agrees with E on Re s > 3/2. That second conjunct is a true, known theorem, not BSD. It became part of the certified statement because the brief placed the half-plane inside the definition without labelling it background. A and B made the same choice independently, which points to the brief and not to the readers.
- **B, rank (existential).** Same verdict as A, for the same reason.
- **B, leading term (universal over IsContinuation).** Faithful. The 3/2 continuation appears as a hypothesis. On its face this is weaker, since it would be vacuous if no such f existed. But one does exist (a known theorem, and B's own rank theorem asserts it). By `transfer`, quantifying over 3/2-continuations is then equivalent to quantifying over continuations on any half-plane.
- **C, rank (universal over R with EulerOK).** Faithful, by the same argument. The universal form treats the presupposition as a hypothesis. The hypothesis can be satisfied, and the identity theorem on the disc |u| < q^{-3/2} makes R unique there, so the conclusion is about the right function. Including Module.Finite (Mordell–Weil) as a conclusion is harmless.
- **A and C, leading term.** These statements are not in the material, so I give no verdict. If they follow the same pattern as their rank claims, the verdicts above carry over unchanged.

The two forms fail in opposite directions. Suppose a brief stated a wrong half-plane, such as Re s > 1, where the product diverges. The existential form (A, B) would become false and unprovable, which is a stronger-than-claim error. The universal form (C, B-leading) would become vacuously true, which is a weaker-than-claim error and the more dangerous one, because a proof would certify nothing. Here 3/2 is correct, so neither failure occurs. Even so, the universal form is safe only because the background theorem holds at exactly the stated half-plane.

## 3. OpenAI's frozen statement

Verdict: it says the same as the textbook claim. This is not a finding against the release.

`rational` asserts that a Continuation exists on some half-plane (∃ c). That is the minimal form of the background presupposition, and it is all the claim needs. `leading` quantifies over every Continuation on any half-plane, which is formally the stronger universal form. Given `rational` and `transfer`, it is equivalent to quantifying over the 3/2 continuations. Since `Leading` requires a ≠ 0, it forces order = rank B A at s = 1, so the rank claim is included. The release omits the convergence region, but that region is background, so leaving it out loses nothing that is being certified.

## 4. Recommendation

Future briefs should keep three things apart:

- **The definition.** Give the local factors L_v(T) and define L as a formal object. Preferably state it in ℚ[[u]] as ∏_v L_v(u^{deg v})^{-1} = P(u)/Q(u), so that ord_{s=1} and the leading coefficient are read off P/Q at u = 1/q with no analysis at all. Alternatively, say "the unique meromorphic function agreeing with the Euler product on some right half-plane".
- **A labelled list of background theorems.** This covers Grothendieck rationality, convergence for Re s > 3/2 and Mordell–Weil. Each should be marked "known; not part of the claim; may be used as a hypothesis or asserted with ∃ c, but must not be strengthened".
- **An explicit note that the half-plane does not matter**, citing `transfer`. Readers should state which form they use (existential or universal). If they use the universal form, they should show that its hypothesis can be satisfied, so that a vacuous statement cannot pass review.
