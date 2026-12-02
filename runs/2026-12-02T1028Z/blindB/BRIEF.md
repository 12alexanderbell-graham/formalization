# Blind restatement brief, second reader (run 2026-12-02T1028Z)

You are an independent reader formalizing one claim in Lean 4 + Mathlib. Do NOT read anything in the repository /home/claude/formalization other than this brief (no `Checked/`, `Work/`, `_archive/`, `scripts/`, `validation/`, `.lake/` sources, no `runs/` folder other than your own output folder, no `*.md` files, no git history). Write your output only to `runs/2026-12-02T1028Z/blindB/`. Scratch files go to a temporary directory outside the repository (e.g. /tmp/h2p_readerB).

The claim (quantum chemistry: the hydrogen molecular ion H₂⁺ with clamped nuclei):

> Atomic units (ħ = mₑ = e = 4πε₀ = 1; energies in hartree, lengths in bohr). Two protons (charge 1) are held fixed at distance R = 2 bohr; one electron moves in their Coulomb field. The total energy of a state is its electronic energy (an eigenvalue of −½Δ − 1/r₁ − 1/r₂, r₁ and r₂ the distances of the electron to the two nuclei) plus the nuclear repulsion 1/R.
> Claim: the ground state 1sσ_g has total energy in the closed interval [−0.6026342144950, −0.6026342144949].
> Formalize it as follows, since the three-dimensional operator is not available: separate the Schrödinger equation of an axially symmetric state (magnetic quantum number m = 0) in prolate spheroidal coordinates ξ = (r₁ + r₂)/R ∈ [1, ∞), η = (r₁ − r₂)/R ∈ [−1, 1], ψ = L(ξ)·M(η), with a separation constant (choose and document your own sign convention). Derive the two ordinary differential equations yourself, with R = 2 substituted. State: there exist a total energy E in the interval, a separation constant, and functions L on [1, ∞) and M on [−1, 1] solving the two equations, satisfying the boundary conditions that make ψ a bound state regular at the nuclei and on the axis (you decide how to express "regular" and "bound"), and expressing that the state is the ground state as far as the separated problem can express it (the ground state has no nodal surface).

Write `runs/2026-12-02T1028Z/blindB/H2PlusBlindB.lean`: `import Mathlib`, any definitions you need, and one theorem `blind_h2plus_b` stating the claim as faithfully as you can, `:= by sorry`. Make it compile: `export PATH=$HOME/.elan/bin:$PATH; cd /home/claude/formalization; lake env lean runs/2026-12-02T1028Z/blindB/H2PlusBlindB.lean` (timeout 600000 ms; the only message allowed is the `sorry` warning). Do not run `lake build`.

Also write `runs/2026-12-02T1028Z/blindB/notes.md`: every interpretive choice (the derivation of the separated equations with every step, your sign convention for the separation constant, how derivatives, regularity, decay or normalizability and the ground-state condition are written, and what the formalization does not capture).

Web access is not needed; do not look up any formalization of this problem. Report both file contents in full in your final message. If your Write tool is refused, put both file contents in your final message.
