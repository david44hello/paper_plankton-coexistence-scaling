# Liebig's Law Breaks the Exponential Bottleneck in the Paradox of the Plankton

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/GSZDR.PVYJQ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25569053  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25173703  
**Hexagon Math:** https://hexagonmath.org/2612.01904

## Abstract

We resolve three quantitative problems at the core of Hutchinson's Paradox of the Plankton, periodic chemostat theory, and multi-resource competition. First, for S species with distinct Monod half-saturation constants competing on a resource fluctuating in [a,b] (ρ=b/a>1), we prove an exact box criterion Σ A_i ε_i ≤ 1, strict convexity of Σ A_i, invasion bounds |u_k| ≤ 2/A_k, an exact Pfaffian feasibility volume, and the sharp elliptic rate I(ρ) governing exponential width and super-exponential volume collapse. Second, for arbitrary S ≥ 2 and every interior moment, we construct globally attracting periodic coexistence orbits at constant dilution (persisting on an open ball under fixed input) and simultaneous leave-one-out global attraction under periodic dilution. Third, on d ≥ 2 fluctuating resources, we prove a four-regime complex-analyticity phase transition separating smooth co-limitation (including Kooijman's parallel Synthesizing Unit) from Liebig's zero-log-loss power law Θ(S-d/(d-1)), alongside a Droop quota boundary, interval certifications, phytoplankton ceilings, and dynamical tests.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_plankton-coexistence-scaling/tree/v2.01/lean (checked with lake comparator using nanoda 0.4.32). All 1 checked statements (one unified pure-Mathlib theorem establishing the Section 2 core for points of the Monod moment hull: Theorem 2.1 parts (1)–(2) (the hyperbolic range identity, exact if-and-only-if inscribed-box law, exact inscribed cube radius and coincident-trait collapse, strict convexity on the ordered simplex, unique reflection-symmetric minimizer, and two-sided gradient tangent enclosure) and Theorem 2.2 (both endogenous invasion ceilings)) are proved unconditionally using only Lean's three standard axioms. The passage from population-dynamics trajectories to the Monod moment hull, Theorems 2.3, 3.1, 4.1, 4.2, 5.1–5.3, and 6.1, certified numerical tables and empirical atlas checks of Section 7 and Appendix A, and the 14 separate supporting Lean declarations outside this single compared statement are not formalized as stated.

## Contents

- `paper/plankton_coexistence_scaling_v3.pdf`: the paper (v3, 23 pages).
- `paper/plankton_coexistence_scaling_v3.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:52:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
