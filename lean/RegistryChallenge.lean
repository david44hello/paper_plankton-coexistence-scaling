-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Exact Monod moment-box law, strict-convexity optimum, and endogenous invasion ceilings

This standalone formalization target captures the full unconditional Section 2
core — Theorem 2.1(1)–(2) (lines 225–252, Eqs. (1)–(4)) and Theorem 2.2
(lines 277–289, Eqs. (5)–(6); public `v1.03` TeX `paper_S020_v1.03.tex` at
`main` / `v1.03` commit `5a0e2b2a9ad8272aad19efab9847fba9e2faca6f`, 1,113 lines)
of *Liebig's Law Breaks the Exponential Bottleneck in the Paradox of the
Plankton*.

The compared statement uses only Mathlib definitions, zero custom definitions,
zero custom interface structures, and zero custom axioms. For resource bounds
`0 < a < b` with hyperbolic half-span `L = (1/2) ln(b / a)` and `S ≥ 1` species
having half-saturation traits `K_i > 0`, hyperbolic trait coordinates
`θ_i = (1/2) ln((K_i + b) / (K_i + a))`, Monod curve
`f_i(r) = r / (K_i + r)`, Monod moment hull
`M_S = convexHull ℝ (f '' [a, b])`, and explicit hyperbolic rational-Chebyshev
box weights `A_i(θ) = (2 / d_i) ∏_{j ≠ i} coth(|θ_i - θ_j| / 2)`:

1. **Theorem 2.1(1) — Exact Monod moment-box characterization (Eqs. (1)–(3),
   lines 226–245):** proves the exact hyperbolic range identity
   `f(b) - f(a) = 2 sinh(θ) sinh(L - θ) / sinh(L)`, the exact if-and-only-if
   inscribed-box law
   `(∃ m ∈ M_S, m + ∏ [-ε_i, ε_i] ⊆ M_S) ↔ ∑_i A_i(θ) ε_i ≤ 1`,
   the exact inscribed `ℓ_∞` cube radius `(∑_i A_i(θ))⁻¹`, and zero-radius
   collapse whenever two traits coincide (`K_i = K_j`).
2. **Theorem 2.1(2) — Strict convexity, unique symmetric optimum, and tangent
   enclosure (Eq. (4), lines 246–251):** for every `S ≥ 1` and `L > 0`, proves
   strict convexity of every positively weighted cost `C_α(θ) = ∑ α_i A_i(θ)`
   on the open ordered simplex `Δ_L = {0 < θ_{S-1} < … < θ_0 < L}`, existence
   and uniqueness of the global minimizer `θ* ∈ Δ_L` of `C(θ) = ∑ A_i(θ)`,
   reflection symmetry `θ*_i + θ*_{rev i} = L`, and differentiability with
   two-sided gradient tangent enclosure
   `C(θ) - L ∑_i |∂_i C(θ)| ≤ C(θ*) ≤ C(θ)` at every `θ ∈ Δ_L`.
3. **Theorem 2.2 — Endogenous invasion ceilings (Eqs. (5)–(6), lines 277–289):**
   proves the single-species leave-one-out invasion ceiling
   `|m^{(k)}_k - m_k| ≤ 2 / A_k(θ)` for every `m, m^{(k)} ∈ M_S` matching on
   all `j ≠ k`, and the tighter zero-`S`-factor opposite-sign minimum invasion
   bound `r ≤ 2 / (A_i(θ) + A_j(θ))` for all `S ≥ 2`, even `i`, and odd `j`.

Outside this comparison: relative-perturbation / Hill / Stieltjes extensions
(Theorem 2.3), feasibility volume, closed-form Pfaffian identity, and elliptic
capacity rate asymptotics (Theorem 3.1), periodic chemostat ODE / Poincaré /
IFT realizations (Theorems 4.1–4.2), multi-resource smooth vs. Liebig phase
transitions (Theorems 5.1–5.3), Droop internal-quota boundaries (Theorem 6.1),
certified numerical tables and empirical atlas checks (Section 7, Appendix A),
and the 14 separate declarations in `PlanktonZolotarev` remain outside this
comparison.
-/

@[expose] public section

namespace MonodBox

open scoped BigOperators

/-- Unconditional Section 2 core (Theorem 2.1(1)–(2) and Theorem 2.2,
Eqs. (1)–(6)):
1. Exact hyperbolic range identity, exact if-and-only-if Monod moment-box law
   `∑ A_i(θ) ε_i ≤ 1`, exact inscribed cube radius `(∑ A_i(θ))⁻¹`, and
   coincident-trait zero-radius collapse;
2. Strict convexity of `C_α(θ)` on the open ordered simplex `Δ_L`, unique
   reflection-symmetric global minimizer `θ*` of `C(θ)`, and two-sided
   gradient tangent enclosure `C(θ) - L ∑ |∂_i C(θ)| ≤ C(θ*) ≤ C(θ)`;
3. Single-species endogenous invasion ceiling `|m^{(k)}_k - m_k| ≤ 2 / A_k(θ)`
   and zero-`S`-factor opposite-sign minimum invasion bound
   `r ≤ 2 / (A_i(θ) + A_j(θ))`. -/
theorem monod_box_strict_convexity_and_invasion_ceilings :
    let monod : ℝ → ℝ → ℝ := fun K r => r / (K + r)
    let monodHull : ∀ {S : ℕ}, ℝ → ℝ → (Fin S → ℝ) → Set (Fin S → ℝ) :=
      fun {_} a b K => convexHull ℝ ((fun r i => monod (K i) r) '' Set.Icc a b)
    let inscribedBox : ∀ {S : ℕ}, Set (Fin S → ℝ) → (Fin S → ℝ) → (Fin S → ℝ) → Prop :=
      fun {S} M m ε => ∀ u : Fin S → ℝ, (∀ i, |u i| ≤ ε i) → (fun i => m i + u i) ∈ M
    let hypHalfSpan : ℝ → ℝ → ℝ := fun a b => (1 / 2 : ℝ) * Real.log (b / a)
    let hypCoord : ℝ → ℝ → ℝ → ℝ := fun a b K => (1 / 2 : ℝ) * Real.log ((K + b) / (K + a))
    let hypRange : ℝ → ℝ → ℝ := fun L θ => 2 * Real.sinh θ * Real.sinh (L - θ) / Real.sinh L
    let hypBoxWeight : ∀ {S : ℕ}, ℝ → (Fin S → ℝ) → Fin S → ℝ :=
      fun {_} L θ i =>
        (2 / hypRange L (θ i)) *
          ∏ j ∈ Finset.univ.erase i,
            (Real.cosh (|θ i - θ j| / 2) / Real.sinh (|θ i - θ j| / 2))
    let boxWeight : ∀ {S : ℕ}, ℝ → ℝ → (Fin S → ℝ) → Fin S → ℝ :=
      fun {_} a b K i => hypBoxWeight (hypHalfSpan a b) (fun j => hypCoord a b (K j)) i
    let orderedSimplex : ∀ (S : ℕ), ℝ → Set (Fin S → ℝ) :=
      fun S L => {θ : Fin S → ℝ | (∀ i, 0 < θ i ∧ θ i < L) ∧ StrictAnti θ}
    let hypWeightedCost : ∀ {S : ℕ}, ℝ → (Fin S → ℝ) → (Fin S → ℝ) → ℝ :=
      fun {S} L α θ => ∑ i : Fin S, α i * hypBoxWeight L θ i
    let hypTotalCost : ∀ {S : ℕ}, ℝ → (Fin S → ℝ) → ℝ :=
      fun {S} L θ => ∑ i : Fin S, hypBoxWeight L θ i
    -- Part (1): Theorem 2.1(1) — Exact Monod moment-box characterization (Eqs. (1)–(3))
    ((∀ a b K : ℝ, 0 < a → a < b → 0 < K →
        monod K b - monod K a = hypRange (hypHalfSpan a b) (hypCoord a b K)) ∧
     (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
        ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
        ∀ (ε : Fin S → ℝ), (∀ i, 0 ≤ ε i) →
          ((∃ m ∈ monodHull a b K, inscribedBox (monodHull a b K) m ε) ↔
            ∑ i : Fin S, boxWeight a b K i * ε i ≤ 1)) ∧
     (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
        ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
        ∀ (r : ℝ), 0 ≤ r →
          ((∃ m ∈ monodHull a b K, inscribedBox (monodHull a b K) m (fun _ => r)) ↔
            r ≤ (∑ i : Fin S, boxWeight a b K i)⁻¹)) ∧
     (∀ (S : ℕ) (a b : ℝ) (K : Fin S → ℝ), 0 < a → a < b →
        (∃ i j : Fin S, i ≠ j ∧ K i = K j) →
        ∀ (m : Fin S → ℝ) (r : ℝ), 0 ≤ r →
          inscribedBox (monodHull a b K) m (fun _ => r) → r = 0)) ∧
    -- Part (2): Theorem 2.1(2) — Strict convexity, unique symmetric optimum & tangent enclosure (Eq. (4))
    (∀ (S : ℕ), 1 ≤ S → ∀ (L : ℝ), 0 < L →
      (∀ (α : Fin S → ℝ), (∀ i, 0 < α i) →
        StrictConvexOn ℝ (orderedSimplex S L) (hypWeightedCost L α)) ∧
      (∃! θStar : Fin S → ℝ,
        θStar ∈ orderedSimplex S L ∧
        ∀ θ ∈ orderedSimplex S L, hypTotalCost L θStar ≤ hypTotalCost L θ) ∧
      (∀ θStar ∈ orderedSimplex S L,
        (∀ θ ∈ orderedSimplex S L, hypTotalCost L θStar ≤ hypTotalCost L θ) →
        (∀ i : Fin S, θStar i + θStar i.rev = L) ∧
        (∀ θ ∈ orderedSimplex S L,
          DifferentiableAt ℝ (hypTotalCost L) θ ∧
          hypTotalCost L θ - L * ∑ i : Fin S, |fderiv ℝ (hypTotalCost L) θ (Pi.single i 1)| ≤
            hypTotalCost L θStar ∧
          hypTotalCost L θStar ≤ hypTotalCost L θ))) ∧
    -- Part (3): Theorem 2.2 — Endogenous invasion ceilings (Eqs. (5)–(6))
    ((∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
        ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → StrictMono K →
        ∀ (m : Fin S → ℝ), m ∈ monodHull a b K →
        ∀ (k : Fin S) (mDel : Fin S → ℝ), mDel ∈ monodHull a b K →
          (∀ j, j ≠ k → mDel j = m j) →
          |mDel k - m k| ≤ 2 / boxWeight a b K k) ∧
     (∀ (S : ℕ), 2 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
        ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → StrictMono K →
        ∀ (m : Fin S → ℝ), m ∈ monodHull a b K →
        ∀ (mDel : Fin S → Fin S → ℝ),
          (∀ k, mDel k ∈ monodHull a b K) →
          (∀ k j, j ≠ k → mDel k j = m j) →
          (∀ k, 0 < mDel k k - m k) →
          ∀ (r : ℝ), (∀ k, r ≤ mDel k k - m k) →
          ∀ (i j : Fin S), Even i.val → Odd j.val →
            r ≤ 2 / (boxWeight a b K i + boxWeight a b K j))) := by
  sorry

end MonodBox
