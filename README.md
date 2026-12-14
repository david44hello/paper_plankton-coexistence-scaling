# Exact Scaling, Complex-Analyticity Phase Transition, and Global Periodic Realization of Multispecies Coexistence

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.02` (December 13, 2026)  
**Copyright:** All rights reserved.

## Contents

- `paper_S020_v1.02_344eebf3.pdf` — Frozen standalone preprint PDF (23 pages, `v1.02`).
- `paper_S020_v1.02.tex` — Standalone LaTeX source reproducing `paper_S020_v1.02_344eebf3.pdf` identically (`pdftotext` verified).
- `competition-replay-v1.tar.gz` — Self-contained offline numerical reproducibility supplement (28 verified files + `SHA256SUMS`), reproducing all 8 reference tables/JSON certificates byte-for-byte on CPU.
- `SHA256SUMS.txt` — SHA-256 integrity checksums for all release artifacts.

## Reproducing All Certificates Offline

Extract `competition-replay-v1.tar.gz` in a writable directory and run:

```sh
tar -xzf competition-replay-v1.tar.gz
cd competition-replay-v1
sha256sum -c SHA256SUMS
python3 replay.py --workers 8
```

A quick smoke test is available via `python3 replay.py --test`. No GPU or network account is required.

### Module & Precision Overview (Inside `competition-replay-v1.tar.gz`)

- `geometry.py` — 1536-bit Arb (`python-flint`) ball arithmetic certifying all 24 single-resource optimal cube radii `R_S(rho)` (`< 10^-36` relative width, 40 optimizations), Hill Type III (`h=2`) optima, relative ceilings, 128 exact hyperbolic Pfaffian feasibility volumes (`S=1..32`, `rho in {2,10,100,1000}`), and empirical marine phytoplankton ceilings on the CC0 Edwards–Klausmeier–Litchman (2015) tables (`inputs/Table1.csv`–`Table3.csv`).
- `validated.py` & `CYCLE_METHOD.md` — 200-bit Arb validated 22nd-order Taylor interval ODE integrator (96 subintervals per branch) + Grönwall/Banach contraction mapping theorem certifying all 127/127 periodic coexistence orbits (118 constant-dilution + 9 simultaneous full & leave-one-out variable-dilution cases), Floquet spectral gaps, and point-centered uniform parameter balls.
- `multi.py` — 512-bit Arb ball arithmetic certifying all 16 multi-resource Liebig `2^d`-corner parity cubes (`d=2` up to `S=1000`, `d=3` up to `S=256`), smooth co-limitation off-diagonal crosstalk evaluations, and 20 discrete two-resource finite-hull LP brackets.
- `compare.py`, `stress.py`, & `sweep.cu` — Double-resolution RK4 verification of all 23,160 endogenous Huisman–Weissing 3-resource community runs and 7,680 periodic-chemostat basin starts (zero step-size classification changes).

## Links

- **GitHub (durable repository root):** https://github.com/david44hello/paper_plankton-coexistence-scaling
- **Zenodo (durable all-versions Concept DOI):** https://doi.org/10.5281/zenodo.25173703
- **Hexagon (durable unversioned URL):** https://hexagonmath.org/2612.01904
