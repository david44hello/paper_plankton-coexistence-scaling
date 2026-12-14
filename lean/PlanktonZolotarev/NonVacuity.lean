-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import PlanktonZolotarev.Theorems.T05_VolumeSandwichPfaffian
import PlanktonZolotarev.Theorems.T06_EllipticCapacityRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

namespace PlanktonZolotarev

open scoped BigOperators ENNReal
open MeasureTheory

/-- Concrete `S = 1` non-vacuity witness for `CyclicPfaffianInput`: the 1D Monod interval
volume `d_0 = f_0(2) - f_0(1) = 1/6` matches `(d_0 / 1!) * |Pf([[0, ∫ f̃'], [-∫ f̃', 0]])|`. -/
theorem nv_cyclicPfaffianInput :
    CyclicPfaffianInput 1 1 2 (fun _ => 1) := by
  constructor
  have h1 : (1 : ℝ) < 2 := by norm_num
  have hsand := t05_volume_sandwich_and_pfaffian_identity.1 1 le_rfl 1 2 zero_lt_one h1
    (fun _ => 1) (fun _ => zero_lt_one)
  have hW1 : hypVandermonde 1 2 (fun _ : Fin 1 => (1 : ℝ)) = monodRange 1 2 1 := by
    unfold hypVandermonde
    have hempty : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
      ext j; simp [Subsingleton.elim j i]
    simp_rw [hempty, Finset.prod_empty]
    simp
  have hvol : monodVol 1 2 (fun _ : Fin 1 => (1 : ℝ)) = monodRange 1 2 1 := by
    rw [hW1, Nat.factorial_one, Nat.cast_one, div_one] at hsand
    linarith
  have hθpos : 0 < hypCoord 1 2 1 := (hypCoord_mem_Ioo zero_lt_one h1 zero_lt_one).1
  have hint1 : ∫ u in Set.Ioi (0 : ℝ), normMonodDeriv (Real.exp (-2 * hypCoord 1 2 1)) u = 1 :=
    t05_volume_sandwich_and_pfaffian_identity.2.2.1 (hypCoord 1 2 1) hθpos
  have hpf : pfaffian (pfaffianIntegralMatrix (fun _ : Fin 1 => hypCoord 1 2 1)) = 1 := by
    have hpf0 : ∀ M : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℝ, pfaffian M = 1 := fun _ => rfl
    simpa [pfaffian, pfaffianIntegralMatrix, hpf0] using hint1
  rw [hvol, hpf, abs_one, mul_one, Nat.factorial_one, Nat.cast_one, div_one, Fin.prod_univ_one]

/-- Concrete uniform-Lebesgue-measure non-vacuity witness for `PotentialBounds` on `[0, 1]`,
with explicit positive lower bound `I_low = pairKernel 1 > 0`, upper bound `I_high = 3 + ln 2`,
and uniform truncation tail `C_tail / √N` (`C_tail = 2`). -/
noncomputable def nv_potentialBounds :
    PotentialBounds 1 (pairKernel 1) (3 + Real.log 2) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [ν, Measure.restrict_apply]
  -- Pointwise upper bound: for 0 < |t| ≤ 1, pairKernel t ≤ 1 + log 2 - log |t|
  have hG_upper : ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 → pairKernel t ≤ 1 + Real.log 2 - Real.log |t| := by
    intro t ht hle
    unfold pairKernel cothHalfAbs
    have habs_pos : 0 < |t| := abs_pos.mpr ht
    have hu : 0 < |t| / 2 := by linarith
    -- coth(u) = (e^{2u} + 1)/(e^{2u} - 1) ≤ 2 e^{2u} / (2u) = e^{2u} / u = 2 e^{|t|} / |t|
    have hsinh_pos : 0 < Real.sinh (|t| / 2) := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(|t| / 2) < |t| / 2)]
    have hcoth_le : Real.cosh (|t| / 2) / Real.sinh (|t| / 2) ≤ 2 * Real.exp |t| / |t| := by
      have he_eq : Real.cosh (|t| / 2) / Real.sinh (|t| / 2) =
          (Real.exp |t| + 1) / (Real.exp |t| - 1) := by
        rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
        have he_ne : Real.exp (|t| / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hsq : Real.exp |t| = Real.exp (|t| / 2) * Real.exp (|t| / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hden1 : Real.exp (|t| / 2) - (Real.exp (|t| / 2))⁻¹ ≠ 0 := by
          have : 1 < Real.exp (|t| / 2) := Real.one_lt_exp_iff.mpr hu
          have : (Real.exp (|t| / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
          linarith
        have hden2 : Real.exp |t| - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr habs_pos))
        rw [hsq]
        field_simp [he_ne, hden1, hden2]
      rw [he_eq]
      have hden_ge : |t| ≤ Real.exp |t| - 1 := by linarith [Real.add_one_le_exp |t|]
      have hnum_le : Real.exp |t| + 1 ≤ 2 * Real.exp |t| := by
        linarith [Real.one_le_exp (le_of_lt habs_pos)]
      exact div_le_div₀ (by positivity) hnum_le habs_pos hden_ge
    have hlog := Real.log_le_log (div_pos (Real.cosh_pos _) hsinh_pos) hcoth_le
    rw [Real.log_div (by positivity) (ne_of_gt habs_pos),
      Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    linarith
  have hG_nonneg : ∀ t : ℝ, 0 ≤ pairKernel t := fun t => by
    unfold pairKernel cothHalfAbs
    by_cases ht : t = 0
    · subst ht; simp
    · apply Real.log_nonneg
      have hpos : 0 < |t| / 2 := div_pos (abs_pos.mpr ht) (by norm_num)
      have hsinh_pos : 0 < Real.sinh (|t| / 2) := by
        rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(|t| / 2) < |t| / 2)]
      rw [one_le_div hsinh_pos, Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(|t| / 2))]
  have hint_neg_log : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun φ => -Real.log |θ - φ|) ν ∧ ∫ φ, (-Real.log |θ - φ|) ∂ν ≤ 2 := by
    intro θ hθ
    have heq_fn : (fun φ : ℝ => -Real.log |θ - φ|) = fun φ => -Real.log (θ - φ) := by
      ext φ; rw [Real.log_abs]
    have hint_ii : IntervalIntegrable (fun φ : ℝ => -Real.log (θ - φ)) volume 0 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ => -Real.log u) volume (θ - 0) (θ - 1) :=
        intervalIntegral.intervalIntegrable_log'.neg
      simpa using h1.comp_sub_left θ
    have hint_Ioc : IntegrableOn (fun φ : ℝ => -Real.log (θ - φ)) (Set.Ioc 0 1) volume := hint_ii.1
    have hint_Icc : IntegrableOn (fun φ : ℝ => -Real.log (θ - φ)) (Set.Icc 0 1) volume :=
      hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
    have hval : ∫ φ in Set.Icc (0 : ℝ) 1, (-Real.log (θ - φ)) ≤ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun u => -Real.log u) θ, sub_zero,
        intervalIntegral.integral_neg, integral_log]
      have hxlog : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → -x * Real.log x ≤ 1 - x := by
        intro x hx0 hx1
        by_cases hx : x = 0
        · subst hx; simp
        · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
          have h1 := Real.add_one_le_exp (x⁻¹ - 1)
          have h2 := Real.log_le_log (inv_pos.mpr hx_pos) (by linarith : x⁻¹ ≤ Real.exp (x⁻¹ - 1))
          rw [Real.log_inv, Real.log_exp] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hx_pos)
          rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hx_pos), mul_one] at h3
          linarith
      have h1 := hxlog θ hθ.1 hθ.2
      have h2 := hxlog (1 - θ) (by linarith [hθ.2]) (by linarith [hθ.1])
      have hneg_log : Real.log (θ - 1) = Real.log (1 - θ) := by
        rw [← Real.log_neg_eq_log]; congr 1; ring
      rw [hneg_log]
      linarith
    rw [heq_fn]
    exact ⟨hint_Icc, hval⟩
  have hint_kernel : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun φ => pairKernel (θ - φ)) ν := by
    intro θ hθ
    have hmeas : Measurable (fun φ : ℝ => pairKernel (θ - φ)) := by
      unfold pairKernel cothHalfAbs
      have harg : Measurable (fun φ : ℝ => |θ - φ| / 2) :=
        (continuous_abs.measurable.comp (measurable_const.sub measurable_id)).div_const 2
      exact Real.measurable_log.comp ((Real.continuous_cosh.measurable.comp harg).div
        (Real.continuous_sinh.measurable.comp harg))
    have hdom : Integrable (fun φ => (1 + Real.log 2) + (-Real.log |θ - φ|)) ν :=
      (integrable_const (1 + Real.log 2)).add (hint_neg_log θ hθ).1
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    have hν_sing : ν {θ} = 0 := by
      rw [show ν {θ} = volume ({θ} ∩ Set.Icc 0 1) from Measure.restrict_apply (measurableSet_singleton θ)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton θ)
    have hae_ne : ∀ᵐ φ ∂ν, φ ∈ Set.Icc (0 : ℝ) 1 ∧ φ ≠ θ := by
      refine Filter.Eventually.and (ae_restrict_mem measurableSet_Icc) ?_
      rw [ae_iff, show {φ | ¬ φ ≠ θ} = {θ} by ext φ; simp]
      exact hν_sing
    filter_upwards [hae_ne] with φ ⟨hφ, hne⟩
    rw [Real.norm_of_nonneg (hG_nonneg (θ - φ))]
    have habs_le : |θ - φ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
    have := hG_upper (θ - φ) (sub_ne_zero.mpr hne.symm) habs_le
    linarith
  have hpot_lo : ∀ θ ∈ Set.Icc (0 : ℝ) 1, pairKernel 1 ≤ ∫ φ, pairKernel (θ - φ) ∂ν := by
    intro θ hθ
    have hν_sing : ν {θ} = 0 := by
      rw [show ν {θ} = volume ({θ} ∩ Set.Icc 0 1) from Measure.restrict_apply (measurableSet_singleton θ)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton θ)
    have hae_pt : ∀ᵐ φ ∂ν, pairKernel 1 ≤ pairKernel (θ - φ) := by
      have hae_ne : ∀ᵐ φ ∂ν, φ ∈ Set.Icc (0 : ℝ) 1 ∧ φ ≠ θ := by
        refine Filter.Eventually.and (ae_restrict_mem measurableSet_Icc) ?_
        rw [ae_iff, show {φ | ¬ φ ≠ θ} = {θ} by ext φ; simp]
        exact hν_sing
      filter_upwards [hae_ne] with φ ⟨hφ, hne⟩
      have hpos : 0 < |θ - φ| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hle : |θ - φ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
      unfold pairKernel cothHalfAbs
      rw [abs_one]
      have hsinh_pos1 : 0 < Real.sinh (|θ - φ| / 2) := by
        rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(|θ - φ| / 2) < |θ - φ| / 2)]
      have hsinh_pos2 : 0 < Real.sinh ((1 : ℝ) / 2) := by
        rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : -((1 : ℝ) / 2) < (1 : ℝ) / 2)]
      apply Real.log_le_log (div_pos (Real.cosh_pos _) hsinh_pos2)
      rw [div_le_div_iff₀ hsinh_pos2 hsinh_pos1]
      have hsub := Real.sinh_sub ((1 : ℝ) / 2) (|θ - φ| / 2)
      have hs_nn : 0 ≤ Real.sinh ((1 : ℝ) / 2 - |θ - φ| / 2) := by
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -((1 : ℝ) / 2 - |θ - φ| / 2) ≤ (1 : ℝ) / 2 - |θ - φ| / 2)]
      linarith
    have h1 := integral_mono_ae (integrable_const (pairKernel 1)) (hint_kernel θ hθ) hae_pt
    simpa [integral_const, measureReal_def, measure_univ] using h1
  have hpot_hi : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∫ φ, pairKernel (θ - φ) ∂ν ≤ 3 + Real.log 2 := by
    intro θ hθ
    have hν_sing : ν {θ} = 0 := by
      rw [show ν {θ} = volume ({θ} ∩ Set.Icc 0 1) from Measure.restrict_apply (measurableSet_singleton θ)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton θ)
    have hae_pt : ∀ᵐ φ ∂ν, pairKernel (θ - φ) ≤ (1 + Real.log 2) + (-Real.log |θ - φ|) := by
      have hae_ne : ∀ᵐ φ ∂ν, φ ∈ Set.Icc (0 : ℝ) 1 ∧ φ ≠ θ := by
        refine Filter.Eventually.and (ae_restrict_mem measurableSet_Icc) ?_
        rw [ae_iff, show {φ | ¬ φ ≠ θ} = {θ} by ext φ; simp]
        exact hν_sing
      filter_upwards [hae_ne] with φ ⟨hφ, hne⟩
      have habs_le : |θ - φ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
      linarith [hG_upper (θ - φ) (sub_ne_zero.mpr hne.symm) habs_le]
    have hdom : Integrable (fun φ => (1 + Real.log 2) + (-Real.log |θ - φ|)) ν :=
      (integrable_const (1 + Real.log 2)).add (hint_neg_log θ hθ).1
    have h1 := integral_mono_ae (hint_kernel θ hθ) hdom hae_pt
    rw [integral_add (integrable_const _) (hint_neg_log θ hθ).1, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h1
    linarith [(hint_neg_log θ hθ).2]
  have htail : ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∫ φ, (pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) ∂ν ≤ 2 / Real.sqrt (N : ℝ) := by
    intro N hN θ hθ
    -- Express G(t) - G_N(t) = ∫_0^{exp(-|t|)} 2 s^{2N} / (1 - s^2) ds and swap via Tonelli!
    have hν_sing : ν {θ} = 0 := by
      rw [show ν {θ} = volume ({θ} ∩ Set.Icc 0 1) from Measure.restrict_apply (measurableSet_singleton θ)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton θ)
    have hdiff_eq : ∀ t : ℝ, t ≠ 0 →
        pairKernel t - pairKernelTrunc N t =
          ∫ s in Set.Ioo (0 : ℝ) 1,
            if s ≤ Real.exp (-|t|) then 2 * s ^ (2 * N) / (1 - s ^ 2) else 0 := by
      intro t ht
      set r := Real.exp (-|t|)
      have hr0 : 0 < r := Real.exp_pos _
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr ht))
      -- Exact FTC identity on [0, r]
      have hftc : pairKernel t - pairKernelTrunc N t = ∫ s in (0 : ℝ)..r, 2 * s ^ (2 * N) / (1 - s ^ 2) := by
        have hcoth : cothHalfAbs t = (1 + r) / (1 - r) := by
          unfold cothHalfAbs
          rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
          have hsq : r = (Real.exp (|t| / 2))⁻¹ ^ 2 := by
            simp only [r, sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          have he_ne : Real.exp (|t| / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
          have hden1 : Real.exp (|t| / 2) - (Real.exp (|t| / 2))⁻¹ ≠ 0 := by
            have : 1 < Real.exp (|t| / 2) := Real.one_lt_exp_iff.mpr (div_pos (abs_pos.mpr ht) (by norm_num))
            have : (Real.exp (|t| / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
            linarith
          have hden2 : 1 - r ≠ 0 := by linarith
          rw [hsq] at hden2 ⊢
          field_simp [he_ne, hden1, hden2]
        have hsum_eq : pairKernelTrunc N t = 2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
          unfold pairKernelTrunc
          congr 1; apply Finset.sum_congr rfl; intro j _
          congr 1; simp only [r, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        unfold pairKernel
        rw [hcoth, hsum_eq]
        let F : ℝ → ℝ := fun s =>
          Real.log ((1 + s) / (1 - s)) - 2 * ∑ j ∈ Finset.range N, s ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F (2 * s ^ (2 * N) / (1 - s ^ 2)) s := by
          intro s hs
          rw [Set.uIcc_of_le (le_of_lt hr0)] at hs
          have h1p : 0 < 1 + s := by linarith [hs.1]
          have h1m : 0 < 1 - s := by linarith [hs.2, hr1]
          have hd_log : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := by
            have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + s)) s := by
              simpa using ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log (ne_of_gt h1p)
            have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-(1 / (1 - s))) s := by
              have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log (ne_of_gt h1m)
              simpa [neg_div] using this
            have hsub := h1.sub h2
            have heq : (fun u => Real.log ((1 + u) / (1 - u))) =ᶠ[nhds s]
                (fun u => Real.log (1 + u) - Real.log (1 - u)) := by
              have hI : Set.Ioo (-1 : ℝ) 1 ∈ nhds s := Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2, hr1])
              filter_upwards [hI] with u hu
              exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
            convert hsub.congr_of_eventuallyEq heq using 1
            have hsq : 1 - s ^ 2 ≠ 0 := by nlinarith
            field_simp [ne_of_gt h1p, ne_of_gt h1m, hsq]; ring
          have hd_sum : HasDerivAt (fun u => 2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
              (2 * ∑ j ∈ Finset.range N, s ^ (2 * j)) s := by
            refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 2
            have h1 := (hasDerivAt_pow (2 * j + 1) s).div_const (2 * (j : ℝ) + 1)
            convert h1 using 1
            have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
            push_cast; field_simp [hne]
          convert hd_log.sub hd_sum using 1
          have hgeom : (1 - s ^ 2) * ∑ j ∈ Finset.range N, s ^ (2 * j) = 1 - s ^ (2 * N) := by
            have h1 : ∑ j ∈ Finset.range N, s ^ (2 * j) = ∑ j ∈ Finset.range N, (s ^ 2) ^ j :=
              Finset.sum_congr rfl fun j _ => by rw [pow_mul]
            rw [h1, mul_comm, geom_sum_mul_neg, ← pow_mul]
          have hsq : 1 - s ^ 2 ≠ 0 := by nlinarith
          field_simp [hsq]; linarith [hgeom]
        have hint : IntervalIntegrable (fun s => 2 * s ^ (2 * N) / (1 - s ^ 2)) volume 0 r := by
          refine (ContinuousOn.div (continuousOn_const.mul (continuousOn_id.pow _))
            (continuousOn_const.sub (continuousOn_id.pow 2)) fun s hs => ?_).intervalIntegrable_of_Icc
            (le_of_lt hr0)
          change (1 : ℝ) - s ^ 2 ≠ 0
          nlinarith [hs.1, hs.2, hr1]
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hF0 : F 0 = 0 := by simp [F]
        rw [hF0, sub_zero] at h1
        exact h1.symm
      rw [hftc, intervalIntegral.integral_of_le (le_of_lt hr0)]
      have hcongr : Set.EqOn (fun s => if s ≤ r then 2 * s ^ (2 * N) / (1 - s ^ 2) else 0)
          (Set.indicator (Set.Ioc 0 r) (fun s => 2 * s ^ (2 * N) / (1 - s ^ 2))) (Set.Ioo 0 1) := by
        intro s hs
        by_cases hsr : s ≤ r
        · simp [hsr, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs.1, hsr⟩)]
        · simp [hsr]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioo_right hr1)]
    -- Now bound the double integral via Tonelli in ENNReal!
    let K_fn : ℝ → ℝ → ℝ := fun φ s =>
      if s ≤ Real.exp (-|θ - φ|) then 2 * s ^ (2 * N) / (1 - s ^ 2) else 0
    have hK_nn : ∀ φ, ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ K_fn φ s := fun φ s hs => by
      simp only [K_fn]; split_ifs
      · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hs.1) _)) (by nlinarith [hs.1, hs.2])
      · exact le_rfl
    have hK_meas : Measurable (Function.uncurry K_fn) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ Real.exp (-|θ - p.1|)} :=
        measurableSet_le measurable_snd (Real.continuous_exp.measurable.comp
          ((continuous_abs.measurable.comp (measurable_const.sub measurable_fst)).neg))
      exact Measurable.ite hset
        ((measurable_const.mul (measurable_snd.pow_const _)).div
          (measurable_const.sub (measurable_snd.pow_const 2))) measurable_const
    let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have htonelli :
        ∫⁻ φ, (∫⁻ s, ENNReal.ofReal (K_fn φ s) ∂μI) ∂ν =
          ∫⁻ s, (∫⁻ φ, ENNReal.ofReal (K_fn φ s) ∂ν) ∂μI :=
      lintegral_lintegral_swap (Measurable.ennreal_ofReal hK_meas).aemeasurable
    -- Inner integral over φ for fixed s ∈ (0, 1): ν {φ | s ≤ exp(-|θ - φ|)} ≤ ENNReal.ofReal (2 * (-log s))
    have hinner_le : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ φ, ENNReal.ofReal (K_fn φ s) ∂ν ≤ ENNReal.ofReal (4 * s ^ (2 * N - 1)) := by
      intro s hs
      have hset_eq : ∀ φ, ENNReal.ofReal (K_fn φ s) =
          Set.indicator {φ | |θ - φ| ≤ -Real.log s} (fun _ => ENNReal.ofReal (2 * s ^ (2 * N) / (1 - s ^ 2))) φ := by
        intro φ
        have hiff : s ≤ Real.exp (-|θ - φ|) ↔ |θ - φ| ≤ -Real.log s := by
          rw [← Real.log_le_iff_le_exp hs.1]; constructor <;> intro h <;> linarith
        by_cases h : |θ - φ| ≤ -Real.log s
        · simp [K_fn, hiff.mpr h, Set.indicator, h]
        · simp [K_fn, mt hiff.mp h, Set.indicator, h]
      simp_rw [hset_eq]
      have hmeas_set : MeasurableSet {φ : ℝ | |θ - φ| ≤ -Real.log s} :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub measurable_id)) measurable_const
      rw [lintegral_indicator hmeas_set, lintegral_const, Measure.restrict_apply_univ]
      have hsub_Icc : {φ : ℝ | |θ - φ| ≤ -Real.log s} ⊆ Set.Icc (θ + Real.log s) (θ - Real.log s) := by
        intro φ hφ; rw [Set.mem_ofPred_eq, abs_le] at hφ; constructor <;> linarith
      have hmeas_le : ν {φ | |θ - φ| ≤ -Real.log s} ≤ ENNReal.ofReal (2 * (-Real.log s)) := by
        calc
          ν {φ | |θ - φ| ≤ -Real.log s} ≤ volume {φ | |θ - φ| ≤ -Real.log s} :=
            Measure.restrict_le_self _
          _ ≤ volume (Set.Icc (θ + Real.log s) (θ - Real.log s)) := measure_mono hsub_Icc
          _ = ENNReal.ofReal ((θ - Real.log s) - (θ + Real.log s)) := Real.volume_Icc
          _ = ENNReal.ofReal (2 * (-Real.log s)) := by congr 1; ring
      have hlog_bound : -Real.log s ≤ (1 - s) / s := by
        have h1 := Real.add_one_le_exp (s⁻¹ - 1)
        have h2 : s⁻¹ ≤ Real.exp (s⁻¹ - 1) := by linarith
        have h3 := Real.log_le_log (inv_pos.mpr hs.1) h2
        rw [Real.log_inv, Real.log_exp] at h3
        have h4 : s⁻¹ - 1 = (1 - s) / s := by field_simp [ne_of_gt hs.1]
        linarith
      have hval_le : 2 * s ^ (2 * N) / (1 - s ^ 2) * (2 * (-Real.log s)) ≤ 4 * s ^ (2 * N - 1) := by
        have hfac_nn : 0 ≤ 2 * s ^ (2 * N) / (1 - s ^ 2) :=
          div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hs.1) _)) (by nlinarith [hs.1, hs.2])
        have h1 : 2 * s ^ (2 * N) / (1 - s ^ 2) * (2 * (-Real.log s)) ≤
            2 * s ^ (2 * N) / (1 - s ^ 2) * (2 * ((1 - s) / s)) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nn
        have h2 : 2 * s ^ (2 * N) / (1 - s ^ 2) * (2 * ((1 - s) / s)) =
            4 * s ^ (2 * N - 1) / (1 + s) := by
          have hpow : s ^ (2 * N) = s ^ (2 * N - 1) * s := by
            rw [← pow_succ]; congr 1; omega
          rw [hpow]
          have h1m : 1 - s ≠ 0 := by linarith [hs.2]
          have h1p : 1 + s ≠ 0 := by linarith [hs.1]
          have hsne : s ≠ 0 := ne_of_gt hs.1
          have hsq : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
          rw [hsq]
          field_simp [h1m, h1p, hsne]
          ring
        have h3 : 4 * s ^ (2 * N - 1) / (1 + s) ≤ 4 * s ^ (2 * N - 1) :=
          div_le_self (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hs.1) _)) (by linarith [hs.1])
        linarith
      calc
        ENNReal.ofReal (2 * s ^ (2 * N) / (1 - s ^ 2)) * ν {φ | |θ - φ| ≤ -Real.log s}
          ≤ ENNReal.ofReal (2 * s ^ (2 * N) / (1 - s ^ 2)) * ENNReal.ofReal (2 * (-Real.log s)) :=
            mul_le_mul_of_nonneg_left hmeas_le zero_le
        _ = ENNReal.ofReal (2 * s ^ (2 * N) / (1 - s ^ 2) * (2 * (-Real.log s))) := by
            rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hs.1) _))
              (by nlinarith [hs.1, hs.2]))]
        _ ≤ ENNReal.ofReal (4 * s ^ (2 * N - 1)) := ENNReal.ofReal_le_ofReal hval_le
    -- Integrate 4 * s^(2N - 1) over (0, 1) = 2 / N
    have hint_pow : ∫⁻ s, ENNReal.ofReal (4 * s ^ (2 * N - 1)) ∂μI = ENNReal.ofReal (2 / (N : ℝ)) := by
      have hreal : ∫ s in (0 : ℝ)..1, 4 * s ^ (2 * N - 1) = 2 / (N : ℝ) := by
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => (2 / (N : ℝ)) * x ^ (2 * N)) (4 * s ^ (2 * N - 1)) s := by
          intro s _
          have h1 := (hasDerivAt_pow (2 * N) s).const_mul (2 / (N : ℝ))
          convert h1 using 1
          have hNne : (N : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hNne]; ring
        have hint : IntervalIntegrable (fun s : ℝ => 4 * s ^ (2 * N - 1)) volume 0 1 :=
          (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        simp [zero_pow (by omega : 2 * N ≠ 0)]
      have hint_on : IntegrableOn (fun s : ℝ => 4 * s ^ (2 * N - 1)) (Set.Ioo 0 1) volume :=
        (continuous_const.mul (continuous_pow _)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← hreal, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun s hs =>
          mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hs.1) _)))).symm
    -- Connect back to Bochner integral of pairKernel - pairKernelTrunc N
    have hlint_le : ∫⁻ φ, ENNReal.ofReal (pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) ∂ν ≤
        ENNReal.ofReal (2 / (N : ℝ)) := by
      have hae_eq_lint : ∀ᵐ φ ∂ν,
          ENNReal.ofReal (pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) =
            ∫⁻ s, ENNReal.ofReal (K_fn φ s) ∂μI := by
        have hae_ne : ∀ᵐ φ ∂ν, φ ≠ θ := by
          rw [ae_iff, show {φ | ¬ φ ≠ θ} = {θ} by ext φ; simp]
          exact hν_sing
        filter_upwards [hae_ne] with φ hne
        rw [hdiff_eq (θ - φ) (sub_ne_zero.mpr hne.symm)]
        have hint_s : IntegrableOn (K_fn φ) (Set.Ioo 0 1) volume := by
          set r := Real.exp (-|θ - φ|)
          have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr (sub_ne_zero.mpr hne.symm)))
          refine Integrable.mono' (integrable_const (2 / (1 - r ^ 2)))
            (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_of_nonneg (hK_nn φ s hs)]
          simp only [K_fn]
          split_ifs with hsr
          · have hnum : 2 * s ^ (2 * N) ≤ 2 := by
              have : s ^ (2 * N) ≤ 1 := pow_le_one₀ (le_of_lt hs.1) (le_of_lt hs.2)
              linarith
            have hden : 1 - r ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2, hr1]
            exact div_le_div₀ (by norm_num) hnum (by nlinarith [hs.1, hs.2, hr1]) hden
          · exact div_nonneg (by norm_num) (by nlinarith [Real.exp_pos (-|θ - φ|), hr1])
        exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall (hK_nn φ)))
      calc
        ∫⁻ φ, ENNReal.ofReal (pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) ∂ν
          = ∫⁻ φ, (∫⁻ s, ENNReal.ofReal (K_fn φ s) ∂μI) ∂ν := lintegral_congr_ae hae_eq_lint
        _ = ∫⁻ s, (∫⁻ φ, ENNReal.ofReal (K_fn φ s) ∂ν) ∂μI := htonelli
        _ ≤ ∫⁻ s, ENNReal.ofReal (4 * s ^ (2 * N - 1)) ∂μI :=
            setLIntegral_mono' measurableSet_Ioo hinner_le
        _ = ENNReal.ofReal (2 / (N : ℝ)) := hint_pow
    have htrunc_int : Integrable (fun φ => pairKernelTrunc N (θ - φ)) ν := by
      refine Integrable.of_bound ?_ (pairKernelTrunc N 0) ?_
      · unfold pairKernelTrunc
        exact (continuous_const.mul (continuous_finsetSum _ fun m _ =>
          (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub continuous_id).abs))).div_const _)).aestronglyMeasurable
      · filter_upwards with φ
        have hnn : 0 ≤ pairKernelTrunc N (θ - φ) := by
          unfold pairKernelTrunc
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ =>
            div_nonneg (le_of_lt (Real.exp_pos _)) (by positivity))
        rw [Real.norm_of_nonneg hnn]
        unfold pairKernelTrunc
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro m _
        apply div_le_div_of_nonneg_right _ (by positivity)
        simp only [abs_zero, mul_zero, Real.exp_zero]
        exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (θ - φ)])
    have hae_nn : ∀ᵐ φ ∂ν, 0 ≤ pairKernel (θ - φ) - pairKernelTrunc N (θ - φ) := by
      have hae_ne : ∀ᵐ φ ∂ν, φ ≠ θ := by
        rw [ae_iff, show {φ | ¬ φ ≠ θ} = {θ} by ext φ; simp]
        exact hν_sing
      filter_upwards [hae_ne] with φ hne
      have h1 : pairKernelTrunc N (θ - φ) ≤ pairKernel (θ - φ) := by
        have := hdiff_eq (θ - φ) (sub_ne_zero.mpr hne.symm)
        have hnn_int : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) 1,
            if s ≤ Real.exp (-|θ - φ|) then 2 * s ^ (2 * N) / (1 - s ^ 2) else 0 :=
          setIntegral_nonneg measurableSet_Ioo fun s hs => hK_nn φ s hs
        linarith
      linarith
    have hdiff_int : Integrable (fun φ => pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) ν :=
      (hint_kernel θ hθ).sub htrunc_int
    have hboch := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdiff_int hae_nn
    rw [← hboch] at hlint_le
    have hle_N : ∫ φ, (pairKernel (θ - φ) - pairKernelTrunc N (θ - φ)) ∂ν ≤ 2 / (N : ℝ) := by
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn),
        ENNReal.toReal_ofReal (by positivity)] at htoReal
      exact htoReal
    have hN_ge_sqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc
        Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (N : ℝ) := Real.sqrt_sq (by positivity)
    exact le_trans hle_N (div_le_div_of_nonneg_left (by norm_num) (by positivity) hN_ge_sqrt)
  exact ⟨ν, hprob, hsupp, hint_kernel, hpot_lo, hpot_hi, 2, by norm_num, htail⟩

end PlanktonZolotarev
