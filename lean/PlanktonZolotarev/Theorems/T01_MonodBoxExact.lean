-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators

private lemma affine_bound_on_monodHull {S : ℕ} {a b : ℝ} {K : Fin S → ℝ}
    {h₀ : ℝ} {h : Fin S → ℝ}
    (hbnd : ∀ r ∈ Set.Icc a b, |h₀ + ∑ i : Fin S, h i * monod (K i) r| ≤ 1)
    {m : Fin S → ℝ} (hm : m ∈ monodHull a b K) :
    |h₀ + ∑ i : Fin S, h i * m i| ≤ 1 := by
  let Sset : Set (Fin S → ℝ) := {x | |h₀ + ∑ i : Fin S, h i * x i| ≤ 1}
  have hconv : Convex ℝ Sset := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    change |h₀ + ∑ i : Fin S, h i * (c₁ * x i + c₂ * y i)| ≤ 1
    have hlin : h₀ + ∑ i : Fin S, h i * (c₁ * x i + c₂ * y i) =
        c₁ * (h₀ + ∑ i : Fin S, h i * x i) + c₂ * (h₀ + ∑ i : Fin S, h i * y i) := by
      have h1 : ∑ i : Fin S, h i * (c₁ * x i + c₂ * y i) =
          c₁ * (∑ i : Fin S, h i * x i) + c₂ * (∑ i : Fin S, h i * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1]
      calc
        h₀ + (c₁ * ∑ i, h i * x i + c₂ * ∑ i, h i * y i)
          = (c₁ + c₂) * h₀ + (c₁ * ∑ i, h i * x i + c₂ * ∑ i, h i * y i) := by rw [hsum, one_mul]
        _ = c₁ * (h₀ + ∑ i, h i * x i) + c₂ * (h₀ + ∑ i, h i * y i) := by ring
    rw [hlin]
    calc
      |c₁ * (h₀ + ∑ i, h i * x i) + c₂ * (h₀ + ∑ i, h i * y i)|
        ≤ |c₁ * (h₀ + ∑ i, h i * x i)| + |c₂ * (h₀ + ∑ i, h i * y i)| := abs_add_le _ _
      _ = c₁ * |h₀ + ∑ i, h i * x i| + c₂ * |h₀ + ∑ i, h i * y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ ≤ c₁ * 1 + c₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left hx hc₁)
          (mul_le_mul_of_nonneg_left hy hc₂)
      _ = 1 := by linarith
  have hsub : monodCurve K '' Set.Icc a b ⊆ Sset := by
    rintro _ ⟨r, hr, rfl⟩
    exact hbnd r hr
  exact convexHull_min hsub hconv hm

private lemma monod_box_iff_strictMono {S : ℕ} (hS : 1 ≤ S) {a b : ℝ} {K : Fin S → ℝ}
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) (hKmono : StrictMono K)
    {ε : Fin S → ℝ} (hε : ∀ i, 0 ≤ ε i) :
    (∃ m ∈ monodHull a b K, InscribedBox (monodHull a b K) m ε) ↔
      ∑ i : Fin S, boxWeight a b K i * ε i ≤ 1 := by
  rcases exists_rational_chebyshev hS ha hab hK hKmono with ⟨D⟩
  constructor
  · rintro ⟨m, _, hbox⟩
    let uPlus : Fin S → ℝ := fun i => (-1 : ℝ) ^ (i.val + 1) * ε i
    let uMinus : Fin S → ℝ := fun i => -((-1 : ℝ) ^ (i.val + 1) * ε i)
    have huP : ∀ i, |uPlus i| ≤ ε i := fun i => by
      simp only [uPlus, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hε i)]
      exact le_rfl
    have huM : ∀ i, |uMinus i| ≤ ε i := fun i => by
      simp only [uMinus, abs_neg, abs_mul, abs_pow, abs_one, one_pow, one_mul, abs_of_nonneg (hε i)]
      exact le_rfl
    have h1 := affine_bound_on_monodHull D.bound (hbox uPlus huP)
    have h2 := affine_bound_on_monodHull D.bound (hbox uMinus huM)
    have hdiff :
        (D.h₀ + ∑ i : Fin S, D.h i * (m i + uPlus i)) -
          (D.h₀ + ∑ i : Fin S, D.h i * (m i + uMinus i)) =
        2 * ∑ i : Fin S, boxWeight a b K i * ε i := by
      have hsub :
          (D.h₀ + ∑ i : Fin S, D.h i * (m i + uPlus i)) -
            (D.h₀ + ∑ i : Fin S, D.h i * (m i + uMinus i)) =
          ∑ i : Fin S, D.h i * (uPlus i - uMinus i) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsub, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [D.h_eq i, uPlus, uMinus]
      have hs : ((-1 : ℝ) ^ (i.val + 1)) * ((-1 : ℝ) ^ (i.val + 1)) = 1 := by
        rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      calc
        (-1 : ℝ) ^ (i.val + 1) * boxWeight a b K i *
            ((-1 : ℝ) ^ (i.val + 1) * ε i - -((-1 : ℝ) ^ (i.val + 1) * ε i))
          = 2 * (((-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (i.val + 1)) * (boxWeight a b K i * ε i)) := by ring
        _ = 2 * (boxWeight a b K i * ε i) := by rw [hs, one_mul]
    have hle1 := (abs_le.mp h1).2
    have hle2 := (abs_le.mp h2).1
    linarith
  · intro hsum
    let p : Fin (S + 1) → ℝ := fun k => ∑ i : Fin S, |D.bMat k i| * ε i
    have hp_nonneg : ∀ k, 0 ≤ p k := fun k =>
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hε i)
    have hp_sum : ∑ k : Fin (S + 1), p k ≤ 1 := by
      calc
        ∑ k : Fin (S + 1), p k = ∑ i : Fin S, (∑ k : Fin (S + 1), |D.bMat k i|) * ε i := by
          simp only [p]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_mul]
        _ = ∑ i : Fin S, boxWeight a b K i * ε i :=
          Finset.sum_congr rfl fun i _ => by rw [D.bMat_abs_sum i]
        _ ≤ 1 := hsum
    let slack : ℝ := (1 - ∑ k : Fin (S + 1), p k) / ((S + 1 : ℕ) : ℝ)
    have hslack : 0 ≤ slack := div_nonneg (by linarith) (by positivity)
    let q : Fin (S + 1) → ℝ := fun k => p k + slack
    have hq_nonneg : ∀ k, 0 ≤ q k := fun k => add_nonneg (hp_nonneg k) hslack
    have hq_sum : ∑ k : Fin (S + 1), q k = 1 := by
      simp only [q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, slack]
      have hS1 : ((S + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hS1]
      ring
    let m : Fin S → ℝ := fun j => ∑ k : Fin (S + 1), q k * monod (K j) (D.r k)
    have hcomb_mem : ∀ w : Fin (S + 1) → ℝ, (∀ k, 0 ≤ w k) → (∑ k, w k = 1) →
        (fun j => ∑ k : Fin (S + 1), w k * monod (K j) (D.r k)) ∈ monodHull a b K := by
      intro w hw hwsum
      have hcm := (convex_convexHull ℝ (monodCurve K '' Set.Icc a b)).centerMass_mem
        (t := Finset.univ) (w := w) (z := fun k => monodCurve K (D.r k))
        (fun k _ => hw k) (by rw [hwsum]; exact zero_lt_one)
        (fun k _ => subset_convexHull ℝ _ ⟨D.r k, D.r_mem k, rfl⟩)
      have heq : Finset.univ.centerMass w (fun k => monodCurve K (D.r k)) =
          fun j => ∑ k : Fin (S + 1), w k * monod (K j) (D.r k) := by
        ext j
        simp [Finset.centerMass, hwsum, monodCurve]
      rwa [← heq]
    refine ⟨m, hcomb_mem q hq_nonneg hq_sum, ?_⟩
    intro u hu
    let w : Fin (S + 1) → ℝ := fun k => q k + ∑ i : Fin S, D.bMat k i * u i
    have hw_nonneg : ∀ k, 0 ≤ w k := by
      intro k
      have h1 : |∑ i : Fin S, D.bMat k i * u i| ≤ p k := by
        calc
          |∑ i : Fin S, D.bMat k i * u i| ≤ ∑ i : Fin S, |D.bMat k i * u i| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin S, |D.bMat k i| * |u i| :=
            Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin S, |D.bMat k i| * ε i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
      have h2 := (abs_le.mp h1).1
      simp only [w, q]
      linarith
    have hw_sum : ∑ k : Fin (S + 1), w k = 1 := by
      simp only [w, Finset.sum_add_distrib, hq_sum]
      have h0 : ∑ k : Fin (S + 1), ∑ i : Fin S, D.bMat k i * u i = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        rw [← Finset.sum_mul, D.bMat_sum_zero i, zero_mul]
      linarith
    have hval : (fun j => ∑ k : Fin (S + 1), w k * monod (K j) (D.r k)) =
        fun j => m j + u j := by
      ext j
      simp only [w, m, add_mul, Finset.sum_add_distrib]
      congr 1
      calc
        ∑ k : Fin (S + 1), (∑ i : Fin S, D.bMat k i * u i) * monod (K j) (D.r k)
          = ∑ i : Fin S, (∑ k : Fin (S + 1), D.bMat k i * monod (K j) (D.r k)) * u i := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro k _; ring
        _ = ∑ i : Fin S, (if i = j then (1 : ℝ) else 0) * u i :=
              Finset.sum_congr rfl fun i _ => by rw [D.bMat_dual i j]
        _ = u j := by simp
    rw [← hval]
    exact hcomb_mem w hw_nonneg hw_sum

private lemma monodHull_comp_perm {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) (σ : Equiv.Perm (Fin S))
    (x : Fin S → ℝ) :
    x ∈ monodHull a b K ↔ (x ∘ σ) ∈ monodHull a b (K ∘ σ) := by
  let e : (Fin S → ℝ) ≃ₗ[ℝ] (Fin S → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ σ
  have himg : e '' (monodCurve K '' Set.Icc a b) = monodCurve (K ∘ σ) '' Set.Icc a b := by
    ext y
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨monodCurve K r, ⟨r, hr, rfl⟩, rfl⟩
  have hconv : e '' monodHull a b K = monodHull a b (K ∘ σ) := by
    unfold monodHull
    change (e.toLinearMap : (Fin S → ℝ) → (Fin S → ℝ)) '' _ = _
    rw [LinearMap.image_convexHull]
    exact congrArg (convexHull ℝ) himg
  constructor
  · intro hx
    rw [← hconv]
    exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← hconv] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have : y = x := e.injective hyx
    rwa [← this]

private lemma boxWeight_comp_perm {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) (σ : Equiv.Perm (Fin S))
    (i : Fin S) :
    boxWeight a b (K ∘ σ) i = boxWeight a b K (σ i) := by
  unfold boxWeight hypBoxWeight
  congr 1
  refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact σ.injective.ne hj
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨σ.symm j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.apply_symm_apply j⟩
    intro h; exact hj (by rw [← h, σ.apply_symm_apply])
  · intro j _; rfl

/-- Target 01 (Theorem 2.1(1), Eqs. (1)-(3)): Exact hyperbolic range identity, exact
if-and-only-if box characterization for the Monod moment hull, inscribed cube radius
`1 / C(θ)`, and zero-radius collapse under coincident traits. -/
theorem t01_monod_box_exact_characterization :
    (∀ a b K : ℝ, 0 < a → a < b → 0 < K →
      monodRange a b K = hypRange (hypHalfSpan a b) (hypCoord a b K)) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
      ∀ (ε : Fin S → ℝ), (∀ i, 0 ≤ ε i) →
        ((∃ m ∈ monodHull a b K, InscribedBox (monodHull a b K) m ε) ↔
          ∑ i : Fin S, boxWeight a b K i * ε i ≤ 1)) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
      ∀ (r : ℝ), 0 ≤ r →
        ((∃ m ∈ monodHull a b K, InscribedBox (monodHull a b K) m (fun _ => r)) ↔
          r ≤ (boxWeightSum a b K)⁻¹)) ∧
    (∀ (S : ℕ) (a b : ℝ) (K : Fin S → ℝ), 0 < a → a < b →
      (∃ i j : Fin S, i ≠ j ∧ K i = K j) →
      ∀ (m : Fin S → ℝ) (r : ℝ), 0 ≤ r →
        InscribedBox (monodHull a b K) m (fun _ => r) → r = 0) := by
  have hpart2 :
      ∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
        ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
        ∀ (ε : Fin S → ℝ), (∀ i, 0 ≤ ε i) →
          ((∃ m ∈ monodHull a b K, InscribedBox (monodHull a b K) m ε) ↔
            ∑ i : Fin S, boxWeight a b K i * ε i ≤ 1) := by
    intro S hS a b ha hab K hK hinj ε hε
    let σ : Equiv.Perm (Fin S) := Tuple.sort K
    have hKmono : StrictMono (K ∘ σ) :=
      (Tuple.monotone_sort K).strictMono_of_injective (hinj.comp σ.injective)
    have hiff := monod_box_iff_strictMono hS ha hab (fun i => hK (σ i)) hKmono (fun i => hε (σ i))
    have hsum_eq : ∑ i : Fin S, boxWeight a b (fun j => K (σ j)) i * ε (σ i) =
        ∑ i : Fin S, boxWeight a b K i * ε i := by
      change ∑ i : Fin S, boxWeight a b (K ∘ σ) i * ε (σ i) = _
      simp_rw [boxWeight_comp_perm]
      exact Equiv.sum_comp σ (fun i => boxWeight a b K i * ε i)
    rw [hsum_eq] at hiff
    rw [← hiff]
    constructor
    · rintro ⟨m, hm, hbox⟩
      refine ⟨m ∘ σ, (monodHull_comp_perm a b K σ m).mp hm, ?_⟩
      intro u hu
      have hmem := hbox (u ∘ σ.symm) (fun i => by simpa using hu (σ.symm i))
      have heq : ((fun i => m i + (u ∘ σ.symm) i) ∘ σ) = fun i => (m ∘ σ) i + u i := by
        ext i; simp
      rw [← heq]
      exact (monodHull_comp_perm a b K σ _).mp hmem
    · rintro ⟨m', hm', hbox'⟩
      refine ⟨m' ∘ σ.symm, ?_, ?_⟩
      · rw [monodHull_comp_perm a b K σ]
        simpa [Function.comp_def] using hm'
      · intro u hu
        rw [monodHull_comp_perm a b K σ]
        have hmem := hbox' (u ∘ σ) (fun i => hu (σ i))
        simpa [Function.comp_def] using hmem
  refine ⟨fun a b K ha hab hK => monodRange_eq_hypRange ha hab hK, hpart2, ?_, ?_⟩
  · intro S hS a b ha hab K hK hinj r hr
    rw [hpart2 S hS a b ha hab K hK hinj (fun _ => r) (fun _ => hr)]
    rw [← Finset.sum_mul]
    change boxWeightSum a b K * r ≤ 1 ↔ r ≤ (boxWeightSum a b K)⁻¹
    have hC : 0 < boxWeightSum a b K := boxWeightSum_pos hS ha hab hK hinj
    rw [← one_div, le_div_iff₀ hC, mul_comm]
  · intro S a b K _ _ ⟨i, j, hij, hKij⟩ m r hr hbox
    have hdiag : ∀ x ∈ monodHull a b K, x i = x j := by
      let Sset : Set (Fin S → ℝ) := {x | x i = x j}
      have hconv : Convex ℝ Sset := by
        intro x hx y hy c₁ c₂ _ _ _
        change c₁ * x i + c₂ * y i = c₁ * x j + c₂ * y j
        rw [hx, hy]
      have hsub : monodCurve K '' Set.Icc a b ⊆ Sset := by
        rintro _ ⟨t, _, rfl⟩
        change monod (K i) t = monod (K j) t
        rw [hKij]
      exact fun x hx => convexHull_min hsub hconv hx
    let u₁ : Fin S → ℝ := Pi.single i r
    let u₂ : Fin S → ℝ := Pi.single i (-r)
    have h1 := hdiag _ (hbox u₁ fun k => by
      by_cases hk : k = i
      · subst hk; simp [u₁, abs_of_nonneg hr]
      · simp [u₁, hk, hr])
    have h2 := hdiag _ (hbox u₂ fun k => by
      by_cases hk : k = i
      · subst hk; simp [u₂, abs_of_nonneg hr]
      · simp [u₂, hk, hr])
    simp only [u₁, u₂, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, add_zero] at h1 h2
    linarith

end PlanktonZolotarev
