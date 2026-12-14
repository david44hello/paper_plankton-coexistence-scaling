-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import Mathlib.Analysis.Convex.Hull

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators

private lemma chebyshev_hull_bound {S : ℕ} {a b : ℝ} {K : Fin S → ℝ}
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

/-- Target 03 (Theorem 2.2, Eqs. (5)-(6)): Endogenous single-species invasion ceiling
`|u_k| ≤ 2 / A_k(θ)` and tighter zero-`S`-factor opposite-sign minimum invasion bound. -/
theorem t03_endogenous_invasion_ceilings :
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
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
          r ≤ 2 / (boxWeight a b K i + boxWeight a b K j)) := by
  constructor
  · intro S hS a b ha hab K hK hKmono m hm k mDel hmDel hagree
    rcases exists_rational_chebyshev hS ha hab hK hKmono with ⟨D⟩
    have h1 := chebyshev_hull_bound D.bound hm
    have h2 := chebyshev_hull_bound D.bound hmDel
    have hdiff : D.h k * (mDel k - m k) =
        (D.h₀ + ∑ l : Fin S, D.h l * mDel l) - (D.h₀ + ∑ l : Fin S, D.h l * m l) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k]
      · ring
      · intro l _ hlk; rw [hagree l hlk]; ring
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hAk : 0 < boxWeight a b K k := boxWeight_pos ha hab hK hKmono.injective k
    have habs_hk : |D.h k| = boxWeight a b K k := by
      rw [D.h_eq k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hAk]
    have hle : boxWeight a b K k * |mDel k - m k| ≤ 2 := by
      rw [← habs_hk, ← abs_mul, hdiff]
      calc
        |(D.h₀ + ∑ l, D.h l * mDel l) - (D.h₀ + ∑ l, D.h l * m l)|
          ≤ |D.h₀ + ∑ l, D.h l * mDel l| + |D.h₀ + ∑ l, D.h l * m l| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h2 h1
        _ = 2 := by norm_num
    rw [le_div_iff₀ hAk]
    linarith
  · intro S hS a b ha hab K hK hKmono m hm mDel hmDel hagree _ r hr i j hi hj
    rcases exists_rational_chebyshev (by omega : 1 ≤ S) ha hab hK hKmono with ⟨D⟩
    set Tm := D.h₀ + ∑ l : Fin S, D.h l * m l
    have hTm_i := chebyshev_hull_bound D.bound (hmDel i)
    have hTm_j := chebyshev_hull_bound D.bound (hmDel j)
    have hdiff_i : D.h i * (mDel i i - m i) =
        (D.h₀ + ∑ l : Fin S, D.h l * mDel i l) - Tm := by
      simp only [Tm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · ring
      · intro l _ hli; rw [hagree i l hli]; ring
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hdiff_j : D.h j * (mDel j j - m j) =
        (D.h₀ + ∑ l : Fin S, D.h l * mDel j l) - Tm := by
      simp only [Tm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · ring
      · intro l _ hlj; rw [hagree j l hlj]; ring
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hhi : D.h i = -boxWeight a b K i := by
      rw [D.h_eq i, pow_succ, hi.neg_one_pow]
      ring
    have hhj : D.h j = boxWeight a b K j := by
      rw [D.h_eq j, pow_succ, hj.neg_one_pow]
      ring
    have hAi : 0 < boxWeight a b K i := boxWeight_pos ha hab hK hKmono.injective i
    have hAj : 0 < boxWeight a b K j := boxWeight_pos ha hab hK hKmono.injective j
    have hbi : boxWeight a b K i * (mDel i i - m i) ≤ Tm + 1 := by
      have hge := (abs_le.mp hTm_i).1
      rw [hhi] at hdiff_i
      linarith
    have hbj : boxWeight a b K j * (mDel j j - m j) ≤ 1 - Tm := by
      have hle := (abs_le.mp hTm_j).2
      rw [hhj] at hdiff_j
      linarith
    have hsum : (boxWeight a b K i + boxWeight a b K j) * r ≤ 2 := by
      calc
        (boxWeight a b K i + boxWeight a b K j) * r
          = boxWeight a b K i * r + boxWeight a b K j * r := by ring
        _ ≤ boxWeight a b K i * (mDel i i - m i) + boxWeight a b K j * (mDel j j - m j) :=
            add_le_add (mul_le_mul_of_nonneg_left (hr i) (le_of_lt hAi))
              (mul_le_mul_of_nonneg_left (hr j) (le_of_lt hAj))
        _ ≤ (Tm + 1) + (1 - Tm) := add_le_add hbi hbj
        _ = 2 := by ring
    rw [le_div_iff₀ (add_pos hAi hAj)]
    linarith

end PlanktonZolotarev
