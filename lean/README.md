# Exact Monod moment-box law, strict-convexity optimum, and endogenous invasion ceilings

The [single compared theorem](RegistryChallenge.lean) proves the exact hyperbolic range identity, the exact if-and-only-if Monod moment-box characterization `∑ A_i(θ) ε_i ≤ 1`, the exact inscribed cube radius `(∑ A_i(θ))⁻¹`, strict convexity of positively weighted hyperbolic box costs `C_α(θ)` on the open ordered simplex `Δ_L`, existence and uniqueness of the reflection-symmetric global minimizer `θ*` with two-sided gradient tangent enclosure, and the single-species and opposite-sign endogenous invasion ceilings, formalizing the full unconditional Section 2 core ([Theorem 2.1(1)–(2) and Theorem 2.2, lines 225–252 and 277–289, Eqs. (1)–(6)](https://doi.org/10.5281/zenodo.25173703), also posted on [Hexagon](https://hexagonmath.org/2612.01904)).

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the three unconditional Section 2 theorem modules `PlanktonZolotarev.Theorems.T01_MonodBoxExact`, `T02_StrictConvexityOptimum`, and `T03_InvasionCeilings` (backed by `Core.Basic` and `Engines.RationalChebyshev`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the finite Blaschke / rational-Chebyshev equioscillation construction, barycentric Lagrange sufficiency, log-convexity of `A_i(θ)` on `Δ_L`, and leave-one-out opposite-sign cancellation, and lists the [14 separate supporting declarations](CLAIM_MAP.tsv) in `PlanktonZolotarev`. The comparison excludes Theorem 2.3 (relative/Hill/Stieltjes extensions), Theorem 3.1 (Pfaffian volume & elliptic rate), Theorems 4.1–4.2 (periodic chemostat realizations), Theorems 5.1–5.3 (multi-resource phase transitions), Theorem 6.1 (Droop quota boundary), and Section 7 / Appendix A numerical certificates.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 15 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
