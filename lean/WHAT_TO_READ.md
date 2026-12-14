# Reading the exact Monod moment-box, strict-convexity optimum, and endogenous invasion-ceilings theorem

[MonodBox.monod_box_strict_convexity_and_invasion_ceilings](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the full unconditional Section 2 core — Theorem 2.1(1)–(2) and Theorem 2.2 — of [*Liebig's Law Breaks the Exponential Bottleneck in the Paradox of the Plankton*](https://doi.org/10.5281/zenodo.25173703) (also posted on [Hexagon](https://hexagonmath.org/2612.01904)). See the [public v1.03 source](https://github.com/david44hello/paper_plankton-coexistence-scaling/blob/5a0e2b2a9ad8272aad19efab9847fba9e2faca6f/paper_S020_v1.03.tex), lines 225–252 (Theorem 2.1(1)–(2), Eqs. (1)–(4)) and lines 277–289 (Theorem 2.2, Eqs. (5)–(6)).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Analysis.Calculus.FDeriv.Basic`, `Mathlib.Analysis.Convex.Function`, `Mathlib.Analysis.Convex.Hull`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms: every concept is expressed directly via `convexHull`, `StrictConvexOn`, `DifferentiableAt`, `fderiv`, `Real.log`, `Real.sinh`, and `Real.cosh`.

The [proof](RegistrySolution.lean) uses the same five Mathlib public imports and privately imports only the three unconditional Section 2 theorem modules `PlanktonZolotarev.Theorems.T01_MonodBoxExact`, `T02_StrictConvexityOptimum`, and `T03_InvasionCeilings` (backed by `PlanktonZolotarev.Core.Basic` and `PlanktonZolotarev.Engines.RationalChebyshev`, with zero conditional interfaces).

## Structure of the theorem and proof

For resource bounds `0 < a < b` with hyperbolic half-span `L = (1/2) ln(b / a)` and `S ≥ 1` species with positive half-saturation constants `K_i > 0`, hyperbolic trait coordinates `θ_i = (1/2) ln((K_i + b) / (K_i + a))`, Monod response `f_i(r) = r / (K_i + r)`, Monod moment hull `M_S = convexHull ℝ (f '' [a, b])`, and explicit hyperbolic rational-Chebyshev weights `A_i(θ) = (2 / d_i) ∏_{j ≠ i} coth(|θ_i - θ_j| / 2)`, the single compared theorem proves three coupled results:

1. **Theorem 2.1(1) — Exact Monod moment-box characterization (Eqs. (1)–(3), lines 225–245; `Engines.RationalChebyshev` + `T01_MonodBoxExact`).**
   - Proves `f_i(b) - f_i(a) = 2 sinh(θ_i) sinh(L - θ_i) / sinh(L)`.
   - Constructs the finite Blaschke product `B(z)` and rational Chebyshev function `T(r) = h₀ + ∑ h_i f_i(r)` with `|T(r)| ≤ 1` on `[a, b]`, `|h_i| = A_i(θ)`, and strictly alternating signs `sgn(h_i) = (-1)^i`, establishing necessity `∑ A_i(θ) ε_i ≤ 1` by testing `T` on opposite box corners.
   - Extracts the `S + 1` equioscillation nodes `a = r₀ < … < r_S = b` and barycentric Lagrange rational functions `ℓ_k(r)` whose Monod coefficients obey `∑_k |b_{ki}| = A_i(θ)`, realizing every box satisfying `∑ A_i(θ) ε_i ≤ 1` inside `conv {f(r₀), …, f(r_S)} ⊆ M_S`. Deduces the exact inscribed `ℓ_∞` cube radius `(∑ A_i(θ))⁻¹` and zero-radius collapse when two traits coincide.
2. **Theorem 2.1(2) — Strict convexity, unique symmetric optimum, and tangent enclosure (Eq. (4), lines 246–252; `T02_StrictConvexityOptimum`).**
   - Proves strict convexity of `ln A_i(θ)` (hence `A_i(θ)` and every positively weighted cost `C_α(θ) = ∑ α_i A_i(θ)`) on the open ordered hyperbolic simplex `Δ_L = {0 < θ_{S-1} < … < θ_0 < L}`.
   - Using boundary blow-up on `∂Δ_L` inside the existence proof, proves `C(θ) = ∑ A_i(θ)` attains a unique global minimizer `θ* ∈ Δ_L`, establishes exact reflection symmetry `θ*_i + θ*_{rev i} = L`, and proves differentiability with the two-sided gradient tangent enclosure `C(θ) - L ∑ |∂_i C(θ)| ≤ C(θ*) ≤ C(θ)` for every `θ ∈ Δ_L`.
3. **Theorem 2.2 — Endogenous invasion ceilings (Eqs. (5)–(6), lines 277–289; `T03_InvasionCeilings`).**
   - Testing `T` against `m^{(k)} - m` for any `m, m^{(k)} ∈ M_S` matching on `j ≠ k` yields `|m^{(k)}_k - m_k| ≤ 2 / A_k(θ)`.
   - For `S ≥ 2` and positive leave-one-out invasion rates `m^{(k)}_k - m_k ≥ r`, pairing any even index `i` and odd index `j` (opposite signs of `h_i, h_j` under `StrictMono K`) cancels `⟨h, m⟩` and yields the tighter zero-`S`-factor bound `r ≤ 2 / (A_i(θ) + A_j(θ))`.

## Scope boundary and supporting library

This comparison covers the full unconditional Section 2 core — Theorems 2.1(1)–(2) and 2.2 (Eqs. (1)–(6), lines 225–252 and 277–289). Relative-perturbation / Hill / Stieltjes extensions (Theorem 2.3), feasibility volume, closed-form Pfaffian identity, and elliptic capacity rate asymptotics (Theorem 3.1), periodic chemostat ODE / Poincaré / IFT realizations (Theorems 4.1–4.2), multi-resource smooth vs. Liebig phase transitions (Theorems 5.1–5.3), Droop internal-quota boundaries (Theorem 6.1), and certified numerical tables and empirical atlas checks (Section 7, Appendix A) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 14 separate supporting declarations in `PlanktonZolotarev`: 12 theorem targets (`C01`–`C12`, of which `C05` and `C06` include conditional parts parameterized by `CyclicPfaffianInput` and `PotentialBounds`) and 2 concrete non-vacuity consistency witnesses (`C13`–`C14`).

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 76 / line 147) and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 17 proof modules (`PlanktonZolotarev`, its 15 submodules, and `RegistrySolution`; 16 replayed modules and 1 confirmed declaration-free parent `PlanktonZolotarev`). All 623 requested safe names (623 distinct safe names; 446 private) were covered with 0 missing; 1 compiler-generated unsafe auxiliary (`PlanktonZolotarev.pfaffian._unsafe_rec`, in the supporting library only and unused by the compared theorem) was skipped from export and covered by native replay.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (49,418 declarations), `con-leche` (49,421 declarations), `con-ron` (49,421 declarations), and bundled NanoDa (51,413 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `PlanktonZolotarev_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `6f8d6560e95cb303fa5274ad6b535b6339fb6b0e938571da26ea37e032376822` (49,421 declaration records, 362,694,071 bytes). Both versions of NanoDa reported 51,413 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`15` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
