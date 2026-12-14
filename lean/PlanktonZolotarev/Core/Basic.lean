-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators
open MeasureTheory

/-! ## Section 1: Single-Resource Monod Curve, Hyperbolic Coordinates, and Moment Hull -/

/-- Monod (Holling Type II) functional response `f(r) = r / (K + r)`. -/
noncomputable def monod (K r : ℝ) : ℝ :=
  r / (K + r)

/-- Monod response curve across `S` species with half-saturation traits `K`. -/
noncomputable def monodCurve {S : ℕ} (K : Fin S → ℝ) (r : ℝ) : Fin S → ℝ :=
  fun i => monod (K i) r

/-- Convex hull of the Monod curve on the closed resource interval `[a, b]`. -/
def monodHull {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) : Set (Fin S → ℝ) :=
  convexHull ℝ (monodCurve K '' Set.Icc a b)

/-- An axis-parallel box centered at `m` with coordinate half-widths `ε` is inscribed in `M`. -/
def InscribedBox {S : ℕ} (M : Set (Fin S → ℝ)) (m ε : Fin S → ℝ) : Prop :=
  ∀ u : Fin S → ℝ, (∀ i, |u i| ≤ ε i) → (fun i => m i + u i) ∈ M

/-- Hyperbolic half-span `L = (1/2) ln(b / a)`. -/
noncomputable def hypHalfSpan (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (b / a)

/-- Hyperbolic trait coordinate `θ = (1/2) ln((K + b) / (K + a))`. -/
noncomputable def hypCoord (a b K : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((K + b) / (K + a))

/-- Single-species Monod range `d_i = f_i(b) - f_i(a)`. -/
noncomputable def monodRange (a b K : ℝ) : ℝ :=
  monod K b - monod K a

/-- Hyperbolic range expression `2 sinh(θ) sinh(L - θ) / sinh(L)`. -/
noncomputable def hypRange (L θ : ℝ) : ℝ :=
  2 * Real.sinh θ * Real.sinh (L - θ) / Real.sinh L

/-- Hyperbolic cotangent of half-distance `coth(|x| / 2)`. -/
noncomputable def cothHalfAbs (x : ℝ) : ℝ :=
  Real.cosh (|x| / 2) / Real.sinh (|x| / 2)

/-- Hyperbolic tangent of half-distance `tanh(|x| / 2)`. -/
noncomputable def tanhHalfAbs (x : ℝ) : ℝ :=
  Real.sinh (|x| / 2) / Real.cosh (|x| / 2)

/-- Exact box weight `A_i(θ)` in hyperbolic coordinates. -/
noncomputable def hypBoxWeight {S : ℕ} (L : ℝ) (θ : Fin S → ℝ) (i : Fin S) : ℝ :=
  (2 / hypRange L (θ i)) * ∏ j ∈ Finset.univ.erase i, cothHalfAbs (θ i - θ j)

/-- Weighted cost functional `C_α(θ) = ∑ α_i A_i(θ)` on the hyperbolic simplex. -/
noncomputable def hypWeightedCost {S : ℕ} (L : ℝ) (α θ : Fin S → ℝ) : ℝ :=
  ∑ i : Fin S, α i * hypBoxWeight L θ i

/-- Unweighted cost functional `C(θ) = ∑ A_i(θ)` on the hyperbolic simplex. -/
noncomputable def hypTotalCost {S : ℕ} (L : ℝ) (θ : Fin S → ℝ) : ℝ :=
  ∑ i : Fin S, hypBoxWeight L θ i

/-- Exact box weight `A_i(θ(K))` evaluated at half-saturation traits `K`. -/
noncomputable def boxWeight {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) (i : Fin S) : ℝ :=
  hypBoxWeight (hypHalfSpan a b) (fun j => hypCoord a b (K j)) i

/-- Sum of box weights `C(θ(K)) = ∑ A_i`. -/
noncomputable def boxWeightSum {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) : ℝ :=
  ∑ i : Fin S, boxWeight a b K i

/-- Open ordered hyperbolic simplex `Δ_L = {0 < θ_{S-1} < ... < θ_0 < L}`. -/
def orderedSimplex (S : ℕ) (L : ℝ) : Set (Fin S → ℝ) :=
  {θ | (∀ i, 0 < θ i ∧ θ i < L) ∧ StrictAnti θ}

/-- Hill functional response `r^h / (K^h + r^h)`. -/
noncomputable def hill (h K r : ℝ) : ℝ :=
  r ^ h / (K ^ h + r ^ h)

/-- Hill response curve across `S` species. -/
noncomputable def hillCurve {S : ℕ} (h : ℝ) (K : Fin S → ℝ) (r : ℝ) : Fin S → ℝ :=
  fun i => hill h (K i) r

/-- Convex hull of the Hill curve on `[a, b]`. -/
def hillHull {S : ℕ} (h a b : ℝ) (K : Fin S → ℝ) : Set (Fin S → ℝ) :=
  convexHull ℝ (hillCurve h K '' Set.Icc a b)

/-! ## Section 2: Feasibility Volume, Hyperbolic Pfaffian, and Elliptic Rate -/

/-- `S`-dimensional Lebesgue volume of the Monod moment hull. -/
noncomputable def monodVol {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) : ℝ :=
  (MeasureTheory.volume (monodHull a b K)).toReal

/-- Hyperbolic-Vandermonde volume product `W(θ)`. -/
noncomputable def hypVandermonde {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) : ℝ :=
  (∏ i : Fin S, monodRange a b (K i)) *
    ∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      tanhHalfAbs (hypCoord a b (K i) - hypCoord a b (K j))

/-- Pfaffian of an even-dimensional matrix via row-0 expansion. -/
def pfaffian : ∀ {m : ℕ}, Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ → ℝ
  | 0, _ => 1
  | m + 1, M =>
      ∑ j : Fin (2 * m + 1),
        (-1 : ℝ) ^ j.val * M 0 j.succ *
          pfaffian (fun r c : Fin (2 * m) => M (j.succAbove r).succ (j.succAbove c).succ)

/-- Closed-form hyperbolic skew-symmetric Pfaffian matrix entry. -/
noncomputable def pfaffianEntry (w : ℝ) : ℝ :=
  if w = 0 then 0
  else (if 0 < w then (1 : ℝ) else -1) *
    (Real.cosh |w| / Real.sinh |w| - |w| / (Real.sinh |w|) ^ 2)

/-- Bordered skew-symmetric hyperbolic Pfaffian matrix for `S` species. -/
noncomputable def pfaffianMatrix {S : ℕ} (θ : Fin S → ℝ) :
    Matrix (Fin (2 * ((S + 1) / 2))) (Fin (2 * ((S + 1) / 2))) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < S then
      if hj : j.val < S then pfaffianEntry (θ ⟨i.val, hi⟩ - θ ⟨j.val, hj⟩)
      else 1
    else
      if j.val < S then -1 else 0

/-- Derivative of the normalized rational Monod coordinate `a / (u + a)^2`. -/
noncomputable def normMonodDeriv (a u : ℝ) : ℝ :=
  a / (u + a) ^ 2

/-- Ordered de Bruijn integral entry for the normalized Monod curve. -/
noncomputable def pfaffianIntegralEntry (θ₁ θ₂ : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    (normMonodDeriv (Real.exp (-2 * θ₁)) u *
        (Real.exp (-2 * θ₂) / (u + Real.exp (-2 * θ₂))) -
      normMonodDeriv (Real.exp (-2 * θ₂)) u *
        (Real.exp (-2 * θ₁) / (u + Real.exp (-2 * θ₁))))

/-- Bordered skew-symmetric integral matrix arising from cyclic-curve and de Bruijn integration. -/
noncomputable def pfaffianIntegralMatrix {S : ℕ} (θ : Fin S → ℝ) :
    Matrix (Fin (2 * ((S + 1) / 2))) (Fin (2 * ((S + 1) / 2))) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < S then
      if hj : j.val < S then pfaffianIntegralEntry (θ ⟨i.val, hi⟩) (θ ⟨j.val, hj⟩)
      else ∫ u in Set.Ioi (0 : ℝ), normMonodDeriv (Real.exp (-2 * θ ⟨i.val, hi⟩)) u
    else
      if hj : j.val < S then
        -(∫ u in Set.Ioi (0 : ℝ), normMonodDeriv (Real.exp (-2 * θ ⟨j.val, hj⟩)) u)
      else 0

/-- External cyclic-curve volume and de Bruijn Pfaffian integral representation interface. -/
structure CyclicPfaffianInput (S : ℕ) (a b : ℝ) (K : Fin S → ℝ) : Prop where
  vol_eq_pfaffian_integral :
    monodVol a b K =
      ((∏ i : Fin S, monodRange a b (K i)) / (Nat.factorial S : ℝ)) *
        |pfaffian (pfaffianIntegralMatrix (fun i => hypCoord a b (K i)))|

/-- Complete elliptic integral of the first kind `K(k)` with modulus `k`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * (Real.sin u) ^ 2))⁻¹

/-- Exact Zolotarev elliptic capacity rate `I(ρ) = π K(1 / √ρ) / K(√(1 - 1 / ρ))`. -/
noncomputable def ellipticRate (ρ : ℝ) : ℝ :=
  Real.pi * ellipticK (1 / Real.sqrt ρ) / ellipticK (Real.sqrt (1 - 1 / ρ))

/-- Hyperbolic pair-interaction kernel `G(t) = ln coth(|t| / 2)`. -/
noncomputable def pairKernel (t : ℝ) : ℝ :=
  Real.log (cothHalfAbs t)

/-- `N`-term positive-definite Fourier-exponential truncation `G_N(t)`. -/
noncomputable def pairKernelTrunc (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, Real.exp (-(2 * (j : ℝ) + 1) * |t|) / (2 * (j : ℝ) + 1)

/-- Probability measure on `[0, L]` with two-sided potential bounds and uniform truncation tail. -/
structure PotentialBounds (L I_low I_high : ℝ) where
  ν : Measure ℝ
  prob : IsProbabilityMeasure ν
  support_Icc : ν (Set.Icc 0 L)ᶜ = 0
  integrable_kernel : ∀ θ ∈ Set.Icc 0 L, Integrable (fun φ => pairKernel (θ - φ)) ν
  potential_lower : ∀ θ ∈ Set.Icc 0 L, I_low ≤ ∫ φ, pairKernel (θ - φ) ∂ν
  potential_upper : ∀ θ ∈ Set.Icc 0 L, ∫ φ, pairKernel (θ - φ) ∂ν ≤ I_high
  C_tail : ℝ
  C_tail_pos : 0 < C_tail
  tail_bound :
    ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Icc 0 L,
      ∫ φ, (pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) ∂ν ≤
        C_tail / Real.sqrt (N : ℝ)

/-! ## Section 3: Periodic Chemostat Dynamics and Leave-One-Out Symmetrization -/

/-- Exact differentiable solution of the `S`-species Monod chemostat with dilution `D` and input `I`. -/
def IsChemostatSol {S : ℕ} (D I : ℝ → ℝ) (K v : Fin S → ℝ)
    (R : ℝ → ℝ) (x : Fin S → ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt R (D t * (I t - R t) - ∑ i : Fin S, v i * monod (K i) (R t) * x i t) t ∧
    ∀ i : Fin S, HasDerivAt (x i) (x i t * (v i * monod (K i) (R t) - D t)) t

/-- Limiting first-variation matrix `B_0` arising in the rising-segment periodic-dilution construction. -/
noncomputable def looKernelMatrix {S : ℕ} (K v : Fin S → ℝ) (rStar c : ℝ) :
    Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j =>
    v i * K i * (K j + rStar) ^ 2 / ((K i + rStar) * (K j + rStar) - c) ^ 2

/-- Goh–Volterra Lyapunov function `H_u(y) = ∑ W_i (y_i - u_i - u_i ln(y_i / u_i))`. -/
noncomputable def gohVolterra {S : ℕ} (W u y : Fin S → ℝ) : ℝ :=
  ∑ i : Fin S, W i * (y i - u i - u i * Real.log (y i / u i))

/-! ## Section 4: Multi-Resource Phase Transition and Liebig Parity Geometry -/

/-- Axis-parallel `d`-resource fluctuation box `∏ [a_k, b_k]`. -/
def resourceBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {r | ∀ k, r k ∈ Set.Icc (a k) (b k)}

/-- Additive (substitutable) multi-resource Monod response. -/
noncomputable def additiveMonod {d : ℕ} (w K r : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, w k * monod (K k) (r k)

/-- Multiplicative co-limitation Monod response. -/
noncomputable def multiplicativeMonod {d : ℕ} (K r : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, monod (K k) (r k)

/-- Evaluation of a finitely supported signed measure against a real-valued function. -/
noncomputable def suppEval {α : Type*} (μ : α →₀ ℝ) (g : α → ℝ) : ℝ :=
  μ.sum fun x w => w * g x

/-- Total variation norm of a finitely supported signed measure. -/
noncomputable def suppTV {α : Type*} (μ : α →₀ ℝ) : ℝ :=
  μ.sum fun _ w => |w|

/-- Product of `d` finitely supported signed measures on `ℝ`. -/
noncomputable def tensorFinsupp {d : ℕ} (μ : Fin d → (ℝ →₀ ℝ)) : (Fin d → ℝ) →₀ ℝ :=
  Finsupp.onFinset
    (Fintype.piFinset fun k => (μ k).support)
    (fun r => ∏ k : Fin d, μ k (r k))
    (fun r hr => by
      rw [Fintype.mem_piFinset]
      intro k
      rw [Finsupp.mem_support_iff]
      intro hk
      apply hr
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk)

/-- Weighted integer multi-index simplex `{j ∈ ℕ^d | ∑ I_k j_k ≤ T}`. -/
def weightedSimplex {d : ℕ} (I : Fin d → ℝ) (T : ℝ) : Set (Fin d → ℕ) :=
  {j | ∑ k : Fin d, I k * (j k : ℝ) ≤ T}

/-- Complex extension of inverse power-mean co-limitation in log-resource coordinates `z`. -/
noncomputable def invPowerMean {d : ℕ} (p : ℝ) (u : Fin d → ℝ) (z : Fin d → ℂ) : ℂ :=
  ((1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)) ^
    (-(1 / (p : ℂ)))

/-- Inclusion-exclusion expected parallel waiting time `M(y, A)` for Kooijman's Synthesizing Unit. -/
noncomputable def suWaitingTime {d : ℕ} (y : Fin d → ℂ) (A : Finset (Fin d)) : ℂ :=
  ∑ B ∈ A.powerset.filter Finset.Nonempty,
    (-1 : ℂ) ^ (B.card + 1) * (∑ k ∈ B, y k)⁻¹

/-- Complex extension of Kooijman's `d`-resource parallel Synthesizing Unit in log-resource coordinates. -/
noncomputable def kooijmanSU {d : ℕ} (u : Fin d → ℝ) (z : Fin d → ℂ) : ℂ :=
  (1 + suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ)⁻¹

/-- Logistic Monod response in log coordinates `σ(z) = e^z / (1 + e^z)`. -/
noncomputable def logistic (z : ℝ) : ℝ :=
  Real.exp z / (1 + Real.exp z)

/-- Liebig's Law of the Minimum uptake across `d` resources. -/
noncomputable def liebig {d : ℕ} [NeZero d] (K r : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k => monod (K k) (r k)

/-- Multi-species Liebig uptake curve. -/
noncomputable def liebigCurve {d S : ℕ} [NeZero d] (K : Fin S → Fin d → ℝ) (r : Fin d → ℝ) :
    Fin S → ℝ :=
  fun i => liebig (K i) r

/-- Occupation hull of `S` species under Liebig's Law of the Minimum on `resourceBox a b`. -/
def liebigHull {d S : ℕ} [NeZero d] (a b : Fin d → ℝ) (K : Fin S → Fin d → ℝ) :
    Set (Fin S → ℝ) :=
  convexHull ℝ (liebigCurve K '' resourceBox a b)

/-- `S`-dimensional Lebesgue volume of the Liebig occupation hull. -/
noncomputable def liebigVol {d S : ℕ} [NeZero d] (a b : Fin d → ℝ) (K : Fin S → Fin d → ℝ) : ℝ :=
  (MeasureTheory.volume (liebigHull a b K)).toReal

/-- Corner parity sign `(-1)^{#false}` on `Fin d → Bool`. -/
def paritySign {d : ℕ} (s : Fin d → Bool) : ℝ :=
  (-1 : ℝ) ^ ((Finset.univ.filter fun k => s k = false).card)

/-- `2^d`-corner vertex `u ± h` determined by bitmask `s`. -/
def cornerShift {d : ℕ} (u : Fin d → ℝ) (h : ℝ) (s : Fin d → Bool) : Fin d → ℝ :=
  fun k => u k + if s k then h else -h

/-- Log-coordinate Liebig response `min_k σ(x_k - u_k)`. -/
noncomputable def liebigLog {d : ℕ} [NeZero d] (u x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k => logistic (x k - u k)

/-- Normalized alternating `2^d`-corner parity difference against trait `v`. -/
noncomputable def parityDiff {d : ℕ} [NeZero d] (u v : Fin d → ℝ) (h : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (d - 1)) * ∑ s : Fin d → Bool, paritySign s * liebigLog v (cornerShift u h s)

/-! ## Section 5: Droop Internal-Quota Luxury Storage Boundary -/

/-- Droop growth rate `μ(Q) = μ_max (1 - q_min / Q)`. -/
noncomputable def droopGrowth (μMax qMin Q : ℝ) : ℝ :=
  μMax * (1 - qMin / Q)

/-- Equilibrium Droop internal quota `Q^eq(m) = q_min / (1 - m / μ_max)`. -/
noncomputable def droopEqQuota (μMax qMin m : ℝ) : ℝ :=
  qMin / (1 - m / μMax)

/-- Normalized Droop uptake requirement `c(m) = m Q^eq(m) / ρ_max`. -/
noncomputable def droopUptakeReq (ρMax μMax qMin m : ℝ) : ℝ :=
  m * droopEqQuota μMax qMin m / ρMax

/-- Droop storage amplification factor `γ(m) = μ_max Q^eq(m) / ρ_max`. -/
noncomputable def droopGamma (ρMax μMax qMin m : ℝ) : ℝ :=
  μMax * droopEqQuota μMax qMin m / ρMax

/-- Differentiable trajectory of the Droop internal-quota chemostat equations on `[0, ∞)`. -/
def IsDroopTrajectory (ρMax μMax qMin K m : ℝ) (R Q x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt Q (ρMax * monod K (R t) - droopGrowth μMax qMin (Q t) * Q t) t ∧
    HasDerivAt x (x t * (droopGrowth μMax qMin (Q t) - m)) t

end PlanktonZolotarev
