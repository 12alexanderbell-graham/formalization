# Theorem C input size

**Verdict: Translation error by readers A and B. A general convention decides it, not Theorem C itself. The writer's strictness argument is right. The readers' stronger claim is still plausibly true.**

**(1)** Theorem C (L1201-1215) says only "polynomial-time" and "b_i are truncated to at least log(CN/α) binary digits". Three general sentences decide it:
- L315-316: "The bit length of a rational number … is the number of bits of its binary encoding."
- L776-777: "b_i ∈ [0,1) are truncated to a fixed number of binary digits."
- L785-786: a solver "may read any number of binary digits of the numbers b_i".

Either reading gives about t bits for b_i = j/2^t. Under numerator/denominator, 2^t alone has t+1 bits. As a fixed-point string, it is exactly t bits. So b_i = 2^-t costs about t bits, while the readers charge about log t. Caveat: frozen also charges t bits when b_i has trailing zeros; the lowest-terms reading does not. That is a slight weakening, but frozen is exact under the fixed-point reading.

**(2)** Translation error. An exponent-plus-unpadded-mantissa encoding is a floating-point compression the paper never uses. GLS bit size agrees.

**(3)** The writer is right. A (∀ x, TimeBound) and B (TM2ComputableInPolyTime) are worst case over all strings. With tiny j_i and huge t, the readers' string has length O(N log t + …). Just writing the frozen input takes Ω(Nt) steps, so a decoder running in poly(t) time satisfies frozen but not the readers' claim.

The readers' claim is plausible anyway. Rounding k_j = round(⟨z_j, b⟩) needs only D = ⌈log(8N·max|z|)⌉ leading digits. Then A^T s ≡ q·Z^{-T}k mod q, solved by Gaussian elimination. The D-digit prefix costs poly(log t + |j_i| + D). Section 19 is missing from the excerpt, so this is unverified.
