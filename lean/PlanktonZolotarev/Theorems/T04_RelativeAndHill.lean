-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import PlanktonZolotarev.Theorems.T01_MonodBoxExact
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators

/-- Target 04 (Theorem 2.3(1)-(3)): Relative mortality and maximal-growth perturbation
invariance with uniform lower bound `2 m_i / d_i > 2 / (ρ - 1)`, Hill `h > 0` transfer
sending `ρ ↦ ρ^h` and `L ↦ h L`, and Stieltjes mixture membership in the Monod convex hull. -/
theorem t04_relative_perturbation_and_hill_stieltjes :
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
      ∀ (m : Fin S → ℝ), m ∈ monodHull a b K →
      ∀ (δ : ℝ), 0 ≤ δ →
        (InscribedBox (monodHull a b K) m (fun i => m i * δ) →
          δ ≤ (∑ i : Fin S, boxWeight a b K i * m i)⁻¹) ∧
        (∀ i : Fin S,
          monod (K i) a ≤ m i ∧ m i ≤ 1 ∧
          (2 / (b / a - 1)) * (1 + b / K i) ≤ 2 * m i / monodRange a b (K i) ∧
          2 / (b / a - 1) < 2 * m i / monodRange a b (K i))) ∧
    (∀ (m₀ t : ℝ), 0 < m₀ → 0 ≤ t → t < 1 →
      Set.Icc (m₀ / (1 + t)) (m₀ / (1 - t)) =
        Set.Icc (m₀ / (1 - t ^ 2) - t * m₀ / (1 - t ^ 2))
          (m₀ / (1 - t ^ 2) + t * m₀ / (1 - t ^ 2))) ∧
    (∀ (S : ℕ) (h a b : ℝ) (K : Fin S → ℝ), 0 < h → 0 < a → a < b → (∀ i, 0 < K i) →
      hillHull h a b K = monodHull (a ^ h) (b ^ h) (fun i => (K i) ^ h) ∧
      b ^ h / a ^ h = (b / a) ^ h ∧
      hypHalfSpan (a ^ h) (b ^ h) = h * hypHalfSpan a b) ∧
    (∀ (M : ℕ) (w K : Fin M → ℝ),
      (∀ m, 0 ≤ w m) → (∑ m : Fin M, w m = 1) → (∀ m, 0 < K m) →
      (fun r => ∑ m : Fin M, w m * monod (K m) r) ∈
        convexHull ℝ {g : ℝ → ℝ | ∃ k : ℝ, 0 < k ∧ g = monod k}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS a b ha hab K hK hinj m hm δ hδ
    have hm_bounds : ∀ i : Fin S, monod (K i) a ≤ m i ∧ m i ≤ 1 := by
      intro i
      let Sset : Set (Fin S → ℝ) := {x | monod (K i) a ≤ x i ∧ x i ≤ 1}
      have hconv : Convex ℝ Sset := by
        intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
        rcases hx with ⟨hx1, hx2⟩
        rcases hy with ⟨hy1, hy2⟩
        constructor
        · change monod (K i) a ≤ c₁ * x i + c₂ * y i
          nlinarith
        · change c₁ * x i + c₂ * y i ≤ 1
          nlinarith
      have hsub : monodCurve K '' Set.Icc a b ⊆ Sset := by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨(monod_mem_Icc ha (hK i) hr).1,
          le_of_lt (monod_lt_one (hK i) (le_of_lt (lt_of_lt_of_le ha hr.1)))⟩
      exact convexHull_min hsub hconv hm
    have hm_pos : ∀ i : Fin S, 0 < m i := fun i =>
      lt_of_lt_of_le (monod_pos (hK i) ha) (hm_bounds i).1
    constructor
    · intro hbox
      have hiff := (t01_monod_box_exact_characterization.2.1 S hS a b ha hab K hK hinj
        (fun i => m i * δ) (fun i => mul_nonneg (le_of_lt (hm_pos i)) hδ)).mp ⟨m, hm, hbox⟩
      have hsum_pos : 0 < ∑ i : Fin S, boxWeight a b K i * m i := by
        have hne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact Finset.sum_pos
          (fun i _ => mul_pos (boxWeight_pos ha hab hK hinj i) (hm_pos i)) hne
      have hmul : (∑ i : Fin S, boxWeight a b K i * m i) * δ ≤ 1 := by
        rw [Finset.sum_mul]
        simpa [mul_assoc] using hiff
      rw [← one_div, le_div_iff₀ hsum_pos, mul_comm]
      exact hmul
    · intro i
      have hlo := (hm_bounds i).1
      have hhi := (hm_bounds i).2
      have hd_pos : 0 < monodRange a b (K i) := monodRange_pos ha hab (hK i)
      have hba_pos : 0 < b / a - 1 := sub_pos.mpr ((one_lt_div ha).mpr hab)
      have hb_pos : 0 < b := lt_trans ha hab
      have h1 : (2 / (b / a - 1)) * (1 + b / K i) = 2 * monod (K i) a / monodRange a b (K i) := by
        rw [monodRange_eq_div ha hab (hK i)]
        unfold monod
        have hKa : K i + a ≠ 0 := ne_of_gt (by linarith [hK i])
        have hKb : K i + b ≠ 0 := ne_of_gt (by linarith [hK i])
        have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
        field_simp [ne_of_gt ha, ne_of_gt (hK i), hKa, hKb, hba, ne_of_gt hba_pos]
      have hge : (2 / (b / a - 1)) * (1 + b / K i) ≤ 2 * m i / monodRange a b (K i) := by
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
      have hgt : 2 / (b / a - 1) < (2 / (b / a - 1)) * (1 + b / K i) := by
        have hbk : 0 < b / K i := div_pos hb_pos (hK i)
        have h2pos : 0 < 2 / (b / a - 1) := div_pos (by norm_num) hba_pos
        nlinarith
      exact ⟨hlo, hhi, hge, lt_of_lt_of_le hgt hge⟩
  · intro m₀ t _ ht0 ht1
    have h1 : m₀ / (1 + t) = m₀ / (1 - t ^ 2) - t * m₀ / (1 - t ^ 2) := by
      have hp : 1 + t ≠ 0 := by linarith
      have hm : 1 - t ≠ 0 := by linarith
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [hp, hm, hsq]
      ring
    have h2 : m₀ / (1 - t) = m₀ / (1 - t ^ 2) + t * m₀ / (1 - t ^ 2) := by
      have hp : 1 + t ≠ 0 := by linarith
      have hm : 1 - t ≠ 0 := by linarith
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [hp, hm, hsq]
      ring
    rw [h1, h2]
  · intro S h a b K hh ha hab hK
    have hb : 0 < b := lt_trans ha hab
    refine ⟨?_, ?_, ?_⟩
    · unfold hillHull monodHull
      congr 1
      ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r ^ h, ⟨Real.rpow_le_rpow (le_of_lt ha) hr.1 (le_of_lt hh),
          Real.rpow_le_rpow (le_of_lt (lt_of_lt_of_le ha hr.1)) hr.2 (le_of_lt hh)⟩, ?_⟩
        ext i; rfl
      · rintro ⟨s, hs, rfl⟩
        have hs_pos : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos ha h) hs.1
        refine ⟨s ^ h⁻¹, ?_, ?_⟩
        · have hh_inv : 0 < h⁻¹ := inv_pos.mpr hh
          constructor
          · have h1 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos ha h)) hs.1 (le_of_lt hh_inv)
            rwa [← Real.rpow_mul (le_of_lt ha), mul_inv_cancel₀ (ne_of_gt hh), Real.rpow_one] at h1
          · have h2 := Real.rpow_le_rpow (le_of_lt hs_pos) hs.2 (le_of_lt hh_inv)
            rwa [← Real.rpow_mul (le_of_lt hb), mul_inv_cancel₀ (ne_of_gt hh), Real.rpow_one] at h2
        · ext i
          simp only [hillCurve, hill, monodCurve, monod]
          rw [← Real.rpow_mul (le_of_lt hs_pos), inv_mul_cancel₀ (ne_of_gt hh), Real.rpow_one]
    · exact (Real.div_rpow (le_of_lt hb) (le_of_lt ha) h).symm
    · unfold hypHalfSpan
      rw [← Real.div_rpow (le_of_lt hb) (le_of_lt ha) h, Real.log_rpow (div_pos hb ha)]
      ring
  · intro M w K hw hwsum hK
    have hcm := (convex_convexHull ℝ {g : ℝ → ℝ | ∃ k : ℝ, 0 < k ∧ g = monod k}).centerMass_mem
      (t := Finset.univ) (w := w) (z := fun m => monod (K m))
      (fun m _ => hw m) (by rw [hwsum]; exact zero_lt_one)
      (fun m _ => subset_convexHull ℝ _ ⟨K m, hK m, rfl⟩)
    have heq : Finset.univ.centerMass w (fun m => monod (K m)) =
        fun r => ∑ m : Fin M, w m * monod (K m) r := by
      ext r
      simp [Finset.centerMass, hwsum]
    rwa [← heq]

end PlanktonZolotarev
