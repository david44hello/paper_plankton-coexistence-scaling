-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PlanktonZolotarev.Theorems.T01_MonodBoxExact
import PlanktonZolotarev.Theorems.T02_StrictConvexityOptimum
import PlanktonZolotarev.Theorems.T03_InvasionCeilings

/-! # Exact Monod moment-box law, strict-convexity optimum, and endogenous invasion ceilings

This formalization proves
`MonodBox.monod_box_strict_convexity_and_invasion_ceilings`, capturing the full
unconditional Section 2 core — Theorem 2.1(1)–(2) (lines 225–252, Eqs. (1)–(4))
and Theorem 2.2 (lines 277–289, Eqs. (5)–(6); public `v1.03` TeX
`paper_S020_v1.03.tex` at `main` / `v1.03` commit
`5a0e2b2a9ad8272aad19efab9847fba9e2faca6f`, 1,113 lines) of *Liebig's Law Breaks
the Exponential Bottleneck in the Paradox of the Plankton*.

The compared statement uses only Mathlib definitions, zero custom definitions,
zero custom interface structures, and zero custom axioms. The proof privately
imports only the three unconditional Section 2 theorem modules
`PlanktonZolotarev.Theorems.T01_MonodBoxExact`, `T02_StrictConvexityOptimum`,
and `T03_InvasionCeilings` (backed by `Core.Basic` and
`Engines.RationalChebyshev`, with zero conditional interfaces).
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
            r ≤ 2 / (boxWeight a b K i + boxWeight a b K j))) :=
  ⟨PlanktonZolotarev.t01_monod_box_exact_characterization,
   PlanktonZolotarev.t02_strict_convexity_unique_symmetric_optimum,
   PlanktonZolotarev.t03_endogenous_invasion_ceilings⟩

end MonodBox
