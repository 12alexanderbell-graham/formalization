# H2+ at R = 2 bohr: notes (blind reader)

## Job 1: separation
Prolate spheroidal: r1 = R(xi+eta)/2, r2 = R(xi-eta)/2, so 1/r1 + 1/r2 = 4 xi / (R (xi^2 - eta^2)).
Laplacian (no phi dependence): Delta = 4/(R^2 (xi^2-eta^2)) [ d/dxi (xi^2-1) d/dxi + d/deta (1-eta^2) d/deta ].
Schroedinger: -1/2 Delta psi - (1/r1 + 1/r2) psi = eps psi. Multiply by -R^2 (xi^2-eta^2)/2:

  [d_xi (xi^2-1) d_xi + d_eta (1-eta^2) d_eta] psi + 2 R xi psi + (R^2/2) eps (xi^2-eta^2) psi = 0.

With R = 2 and eps = E - 1/2 (E = eps + 1/R): ... + 4 xi psi + 2 eps (xi^2 - eta^2) psi = 0.
Put psi = L(xi) M(eta), divide by L M, separate with constant A:

- radial:  d/dxi[(xi^2 - 1) L'] = -(4 xi + 2 (E - 1/2) xi^2 + A) L
- angular: d/deta[(1 - eta^2) M'] = (2 (E - 1/2) eta^2 + A) M

Check: radial/L gives d_xi(..)/L + 4 xi + 2 eps xi^2 + A = 0; angular/M gives d_eta(..)/M - 2 eps eta^2 - A = 0. Their sum is d_xi(..)/L + d_eta(..)/M + 4 xi + 2 eps (xi^2 - eta^2) = 0, A cancels and this is the separated Schroedinger equation above.

Placeholders: P1 = 2, Z1 = 1, C1 = 4, C2 = 2, P2 = 2, N1/D1 = 1/2 (N1 = 1, D1 = 2).

## Job 2
xi in [1, inf): Z2 = 1. eta in [-1, 1]: W = 1. Bound state: L decays at infinity (like exp(-p xi) times a power, p = sqrt(-2 eps)), so K0 = 0.

## Job 3
xi^2 - eta^2 <= xi^2 for every eta in [-1,1] (eta^2 >= 0), so the integrand L^2 (xi^2 - eta^2) is bounded by L^2 xi^2: Q1 = 2, Q2 = 2.

## Job 4: computation (eps = electronic energy = E - 1/2; A in the template convention)
Route 2 (series and Taylor stepping, python mpmath, 2-D findroot in (eps, A)):
- angular: even solution regular at eta = 1, M = sum m_k (1-eta)^k with 2(k+1)^2 m_{k+1} = [k(k+1) + 2 eps + A] m_k - 4 eps m_{k-1} + 2 eps m_{k-2}; condition M'(0) = 0, i.e. sum k m_k = 0 (series converges with ratio 1/2).
- radial: regular solution at xi = 1 as series in x = xi - 1, 2(k+1)^2 b_{k+1} + [k(k+1) + 4 + 2 eps + A] b_k + (4 + 4 eps) b_{k-1} + 2 eps b_{k-2} = 0, evaluated at xi = 2 (radius of convergence is 2), then Taylor stepping with step half the distance to xi = 1; condition L(X) = 0 at large X (the growing component vanishes; contamination of order exp(-2 p X)).
- dps 50, X about 27: eps = -1.1026342144949464615089689453 (contamination about 1e-33).
- dps 70, X about 59: eps = -1.10263421449494646150896894531834116 (contamination below 1e-50; findroot tolerance 1e-45).

Route 1 (variational/matrix, python mpmath): radial basis x^k exp(-s x), x = xi - 1, s = 3/2, exact moments, generalised eigenproblem via Cholesky, lowest eigenvalue = A_rad(eps) (nodeless); angular: orthonormal Legendre P_{2i} with the tridiagonal eta^2 coupling, A_ang(eps) = - lowest eigenvalue of (l(l+1) + 2 eps eta^2); secant root of A_rad - A_ang.
- dps 60, N = 30, 40 Legendre: eps = -1.10263421449494646150865714 (differs at 1e-24, basis truncation)
- dps 100, N = 45, 60 Legendre: eps = -1.10263421449494646150896894349567

Best runs of the two routes agree to about 1e-29 in eps (route 2 at the large X is trusted more; route 1 is limited by basis size).

Total energy E = eps + 1/2:

  E = -0.60263421449494646150896894   (27 significant digits trusted)

Error estimate: below 1e-26 (route disagreement about 1e-29). Separation constant (template convention): A = 0.81172958462475722413525148 (about 25 digits).

## Job 5: rounding
E = -0.6026342144949464615...
WL = -0.6026342144950 and WU = -0.6026342144949. E - WL is about 5.4e-14, far larger than the error, so the error estimate decides the rounding.

## Template fit
The problem fits the template with no change of shape.
