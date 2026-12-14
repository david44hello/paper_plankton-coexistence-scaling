-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import PlanktonZolotarev.Theorems.T01_MonodBoxExact
import PlanktonZolotarev.Theorems.T05_VolumeSandwichPfaffian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators
open MeasureTheory Filter

/-! ## Part 1 & 2: Exact Elliptic Rate `I(2) = π` and Strict Inequality `I(ρ) > π² / ln(16 ρ)` -/

private noncomputable def agmIntegral (a b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (a ^ 2 * (Real.cos u) ^ 2 + b ^ 2 * (Real.sin u) ^ 2))⁻¹

private lemma sqrt_one_sub_sq_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (1 - x ^ 2) < 1 := by
  calc
    Real.sqrt (1 - x ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    _ = 1 := Real.sqrt_one

private lemma ellipticK_eq_agmIntegral {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ellipticK k = agmIntegral 1 (Real.sqrt (1 - k ^ 2)) := by
  unfold ellipticK agmIntegral
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hsc := Real.sin_sq_add_cos_sq u
  rw [one_pow, one_mul, Real.sq_sqrt h1k]
  congr 2
  nlinarith

private lemma ellipticK_ge_pi_div_two {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Real.pi / 2 ≤ ellipticK k := by
  unfold ellipticK
  have hcont : ContinuousOn (fun u => (Real.sqrt (1 - k ^ 2 * (Real.sin u) ^ 2))⁻¹)
      (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) ?_
    · exact continuousOn_const.sub (continuousOn_const.mul (Real.continuous_sin.continuousOn.pow 2))
    · intro u _
      have hs : (Real.sin u) ^ 2 ≤ 1 := Real.sin_sq_le_one u
      have hpos : 0 < 1 - k ^ 2 * (Real.sin u) ^ 2 := by nlinarith [sq_nonneg k, sq_nonneg (Real.sin u)]
      exact ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (1 : ℝ) ≤ (Real.sqrt (1 - k ^ 2 * (Real.sin u) ^ 2))⁻¹ := by
    intro u _
    have hs : (Real.sin u) ^ 2 ≤ 1 := Real.sin_sq_le_one u
    have hpos : 0 < 1 - k ^ 2 * (Real.sin u) ^ 2 := by nlinarith [sq_nonneg k, sq_nonneg (Real.sin u)]
    have hle1 : Real.sqrt (1 - k ^ 2 * (Real.sin u) ^ 2) ≤ 1 := by
      calc
        Real.sqrt (1 - k ^ 2 * (Real.sin u) ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k, sq_nonneg (Real.sin u)])
        _ = 1 := Real.sqrt_one
    exact (one_le_inv₀ (Real.sqrt_pos.mpr hpos)).mpr hle1
  have h1 := intervalIntegral.integral_mono_on (le_of_lt Real.pi_div_two_pos)
    (intervalIntegrable_const (μ := volume))
    (hcont.intervalIntegrable_of_Icc (le_of_lt Real.pi_div_two_pos)) hle
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h1

private lemma ellipticRate_two : ellipticRate 2 = Real.pi := by
  unfold ellipticRate
  have h1 : 1 / Real.sqrt 2 = Real.sqrt (1 - 1 / 2) := by
    have hsq : (1 / Real.sqrt 2) ^ 2 = 1 - 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hnn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    rw [← Real.sqrt_sq hnn, hsq]
  rw [h1]
  have hk_lt : Real.sqrt (1 - 1 / 2) < 1 := by
    calc Real.sqrt (1 - 1 / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hKpos : 0 < ellipticK (Real.sqrt (1 - 1 / 2)) :=
    lt_of_lt_of_le Real.pi_div_two_pos (ellipticK_ge_pi_div_two (Real.sqrt_nonneg _) hk_lt)
  exact mul_div_cancel_right₀ Real.pi (ne_of_gt hKpos)

private lemma agmIntegral_scale {c a b : ℝ} (hc : 0 < c) :
    agmIntegral (c * a) (c * b) = c⁻¹ * agmIntegral a b := by
  unfold agmIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  have hfac : (c * a) ^ 2 * (Real.cos u) ^ 2 + (c * b) ^ 2 * (Real.sin u) ^ 2 =
      c ^ 2 * (a ^ 2 * (Real.cos u) ^ 2 + b ^ 2 * (Real.sin u) ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc), mul_inv]

private lemma agmIntegral_eq_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmIntegral a b = ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)))⁻¹ := by
  unfold agmIntegral
  rw [intervalIntegral.integral_of_le (le_of_lt Real.pi_div_two_pos),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let φ : ℝ → ℝ := fun u => b * Real.tan u
  let φ' : ℝ → ℝ := fun u => b / (Real.cos u) ^ 2
  have himg : φ '' Set.Ioo 0 (Real.pi / 2) = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two hu.1 hu.2)
    · intro ht
      have htb : 0 < t / b := div_pos (Set.mem_Ioi.mp ht) hb
      refine ⟨Real.arctan (t / b), ⟨Real.arctan_pos.mpr htb, Real.arctan_lt_pi_div_two _⟩, ?_⟩
      simp only [φ, Real.tan_arctan, mul_div_cancel₀ _ (ne_of_gt hb)]
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (φ' u) (Set.Ioo 0 (Real.pi / 2)) u := by
    intro u hu
    have hcos : Real.cos u ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
    have h1 : HasDerivAt Real.tan (1 / (Real.cos u) ^ 2) u := Real.hasDerivAt_tan hcos
    have h2 := h1.const_mul b
    convert h2.hasDerivWithinAt using 1
    simp only [φ']; ring
  have hinj : Set.InjOn φ (Set.Ioo 0 (Real.pi / 2)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have htan : Real.tan u₁ = Real.tan u₂ := mul_left_cancel₀ (ne_of_gt hb) heq
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [hu₁.1, Real.pi_pos], hu₁.2⟩
      ⟨by linarith [hu₂.1, Real.pi_pos], hu₂.2⟩ htan
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have hcos_ne : Real.cos u ≠ 0 := ne_of_gt hcos_pos
  have hφ'_pos : 0 < φ' u := div_pos hb (sq_pos_of_pos hcos_pos)
  rw [abs_of_pos hφ'_pos, smul_eq_mul]
  have htan_eq : Real.tan u = Real.sin u / Real.cos u := Real.tan_eq_sin_div_cos u
  have hsc := Real.sin_sq_add_cos_sq u
  have hprod : (a ^ 2 + (φ u) ^ 2) * (b ^ 2 + (φ u) ^ 2) =
      (b / (Real.cos u) ^ 2) ^ 2 * (a ^ 2 * (Real.cos u) ^ 2 + b ^ 2 * (Real.sin u) ^ 2) := by
    simp only [φ, htan_eq]
    field_simp [hcos_ne]
    nlinarith [hsc]
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hφ'_pos), mul_inv]
  simp only [φ']
  field_simp [ne_of_gt hφ'_pos]

private lemma agmIntegral_agm_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmIntegral a b = agmIntegral ((a + b) / 2) (Real.sqrt (a * b)) := by
  set a₁ := (a + b) / 2
  set b₁ := Real.sqrt (a * b)
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [agmIntegral_eq_Ioi ha hb, agmIntegral_eq_Ioi ha₁ hb₁]
  let g : ℝ → ℝ := fun s => (Real.sqrt ((a₁ ^ 2 + s ^ 2) * (b₁ ^ 2 + s ^ 2)))⁻¹
  -- Substitution ψ(t) = (t - a*b/t)/2 mapping Ioi 0 bijectively onto univ
  let ψ : ℝ → ℝ := fun t => (t - a * b / t) / 2
  let ψ' : ℝ → ℝ := fun t => (1 + a * b / t ^ 2) / 2
  have himg : ψ '' Set.Ioi 0 = Set.univ := by
    ext s
    simp only [Set.mem_univ, iff_true, Set.mem_image, Set.mem_Ioi]
    let t := s + Real.sqrt (s ^ 2 + a * b)
    have hsq_gt : |s| < Real.sqrt (s ^ 2 + a * b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith [mul_pos ha hb])
    have ht_pos : 0 < t := by
      have := neg_abs_le s
      linarith
    refine ⟨t, ht_pos, ?_⟩
    simp only [ψ]
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hprod : t * (Real.sqrt (s ^ 2 + a * b) - s) = a * b := by
      have hnn : 0 ≤ s ^ 2 + a * b := by positivity
      calc
        t * (Real.sqrt (s ^ 2 + a * b) - s)
          = (Real.sqrt (s ^ 2 + a * b)) ^ 2 - s ^ 2 := by simp only [t]; ring
        _ = (s ^ 2 + a * b) - s ^ 2 := by rw [Real.sq_sqrt hnn]
        _ = a * b := by ring
    have hdiv : a * b / t = Real.sqrt (s ^ 2 + a * b) - s := by
      rw [div_eq_iff ht_ne]; linarith
    rw [hdiv]; simp only [t]; ring
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Set.Ioi 0) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (Set.mem_Ioi.mp ht)
    have h1 : HasDerivAt (fun x : ℝ => a * b / x) (-(a * b) / t ^ 2) t := by
      have hinv := (hasDerivAt_id t).fun_inv ht_ne
      have h2 := hinv.const_mul (a * b)
      convert h2 using 1
      · funext x; simp [div_eq_mul_inv]
      · simp [id_eq]; ring
    have h2 := ((hasDerivAt_id t).fun_sub h1).div_const 2
    convert h2.hasDerivWithinAt using 1
    · funext x; simp [ψ]
    · simp only [ψ']; ring
  have hinj : Set.InjOn ψ (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' : 0 < t₁ := Set.mem_Ioi.mp ht₁
    have ht₂' : 0 < t₂ := Set.mem_Ioi.mp ht₂
    have h1 : t₁ - a * b / t₁ = t₂ - a * b / t₂ := by
      simp only [ψ] at heq; linarith
    have h2 : (t₁ - t₂) * (1 + a * b / (t₁ * t₂)) = 0 := by
      field_simp [ne_of_gt ht₁', ne_of_gt ht₂'] at h1 ⊢
      nlinarith
    have hpos : 0 < 1 + a * b / (t₁ * t₂) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (ne_of_gt hpos))
  have hsubst : ∫ s in Set.univ, g s =
      ∫ t in Set.Ioi (0 : ℝ), |ψ' t| • g (ψ t) := by
    rw [← himg]
    exact MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  have hintegrand_eq : ∫ t in Set.Ioi (0 : ℝ), |ψ' t| • g (ψ t) =
      2 * ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)))⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hψ'_pos : 0 < ψ' t := by simp only [ψ']; positivity
    rw [abs_of_pos hψ'_pos, smul_eq_mul]
    have h1 : (a₁ ^ 2 + (ψ t) ^ 2) * (b₁ ^ 2 + (ψ t) ^ 2) =
        ((ψ' t / 2) ^ 2) * ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) := by
      have hb₁_sq : b₁ ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
      have ha₁_def : a₁ = (a + b) / 2 := rfl
      simp only [ψ, ψ', ha₁_def, hb₁_sq]
      field_simp [ht_ne]
      ring
    simp only [g, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : 0 ≤ ψ' t / 2), mul_inv]
    have hne : ψ' t ≠ 0 := ne_of_gt hψ'_pos
    field_simp [hne]
  -- Split ∫_univ g = 2 * ∫_{Ioi 0} g by evenness of g
  have hg_int : Integrable g volume := by
    have hcont : Continuous g := by
      refine Continuous.inv₀ (Continuous.sqrt ?_) (fun s => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      exact (continuous_const.add (continuous_pow 2)).mul (continuous_const.add (continuous_pow 2))
    have hbound : ∀ s : ℝ, ‖g s‖ ≤ (b₁ ^ 2 + s ^ 2)⁻¹ := by
      intro s
      have hpos : 0 < Real.sqrt ((a₁ ^ 2 + s ^ 2) * (b₁ ^ 2 + s ^ 2)) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
      have hle : b₁ ^ 2 + s ^ 2 ≤ Real.sqrt ((a₁ ^ 2 + s ^ 2) * (b₁ ^ 2 + s ^ 2)) := by
        have hba : b₁ ^ 2 ≤ a₁ ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt (mul_pos ha hb))]
          simp only [a₁]; nlinarith [sq_nonneg (a - b)]
        have hsq : (b₁ ^ 2 + s ^ 2) ^ 2 ≤ (a₁ ^ 2 + s ^ 2) * (b₁ ^ 2 + s ^ 2) := by
          nlinarith [sq_nonneg b₁, sq_nonneg s]
        calc
          b₁ ^ 2 + s ^ 2 = Real.sqrt ((b₁ ^ 2 + s ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((a₁ ^ 2 + s ^ 2) * (b₁ ^ 2 + s ^ 2)) := Real.sqrt_le_sqrt hsq
      exact inv_anti₀ (by positivity) hle
    have hint_dom : Integrable (fun s : ℝ => (b₁ ^ 2 + s ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := by
        have hpos_int : IntegrableOn (fun u : ℝ => (1 + u ^ 2)⁻¹) (Set.Ioi 0) volume :=
          integrableOn_Ioi_deriv_of_nonneg Real.continuous_arctan.continuousWithinAt
            (fun u _ => by simpa only [one_div] using Real.hasDerivAt_arctan u)
            (fun u _ => by positivity)
            (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
        have hneg_int : IntegrableOn (fun u : ℝ => (1 + u ^ 2)⁻¹) (Set.Iic 0) volume := by
          have hpre : -Set.Ioi (0 : ℝ) = Set.Iio 0 := by
            ext u; simp
          have h1' : IntegrableOn (fun u : ℝ => (1 + (-u) ^ 2)⁻¹) (Set.Iio 0) volume := by
            have := hpos_int.comp_neg
            rwa [hpre] at this
          have h2' : IntegrableOn (fun u : ℝ => (1 + u ^ 2)⁻¹) (Set.Iio 0) volume :=
            h1'.congr_fun (fun u _ => by simp) measurableSet_Iio
          have hae_Iic : (Set.Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iic 0 := Iio_ae_eq_Iic
          exact h2'.congr_set_ae hae_Iic.symm
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hneg_int.union hpos_int
      have h2 := h1.comp_div (ne_of_gt hb₁)
      have h3 := h2.const_mul (b₁ ^ 2)⁻¹
      refine h3.congr (Filter.Eventually.of_forall fun s => ?_)
      have hbne : b₁ ≠ 0 := ne_of_gt hb₁
      field_simp [hbne]
    exact hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have heven : ∫ s in Set.univ, g s = 2 * ∫ s in Set.Ioi (0 : ℝ), g s := by
    rw [MeasureTheory.setIntegral_univ]
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hg_int
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hcompl] at hsplit
    have hneg : ∫ s in Set.Iic (0 : ℝ), g s = ∫ s in Set.Ioi (0 : ℝ), g s := by
      have h1 : ∫ s in Set.Iic (0 : ℝ), g s = ∫ s in Set.Iio (0 : ℝ), g s :=
        MeasureTheory.integral_Iic_eq_integral_Iio
      rw [h1]
      have himg_neg : (fun t : ℝ => -t) '' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩; simp only [Set.mem_Ioi] at ht; simp only [Set.mem_Iio]; linarith
        · intro hx; simp only [Set.mem_Iio] at hx; exact ⟨-x, by simp only [Set.mem_Ioi]; linarith, neg_neg x⟩
      have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn g
      rw [himg_neg] at hsub
      rw [hsub]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [g]
    linarith
  linarith [hsubst, hintegrand_eq, heven]

private noncomputable def landenMod (k : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - k ^ 2)) / (1 + Real.sqrt (1 - k ^ 2))

private lemma landenMod_mem_Ioo {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < landenMod k ∧ landenMod k < 1 := by
  unfold landenMod
  have h1k : 0 < 1 - k ^ 2 := by nlinarith
  have hk'_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr h1k
  have hk'_lt : Real.sqrt (1 - k ^ 2) < 1 := sqrt_one_sub_sq_lt_one hk0 hk1
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma landenMod_eq_sq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    landenMod k = k ^ 2 / (1 + Real.sqrt (1 - k ^ 2)) ^ 2 := by
  unfold landenMod
  have h1k : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hden : 1 + Real.sqrt (1 - k ^ 2) ≠ 0 := by positivity
  field_simp [hden]
  have hsq : (Real.sqrt (1 - k ^ 2)) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1k
  nlinarith

private noncomputable def ellipticMu (k : ℝ) : ℝ :=
  Real.pi * ellipticK (Real.sqrt (1 - k ^ 2)) / (2 * ellipticK k)

private lemma ellipticMu_landen {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ellipticMu k = (1 / 2 : ℝ) * ellipticMu (landenMod k) := by
  set k' := Real.sqrt (1 - k ^ 2)
  set k₁ := landenMod k
  have hk'0 : 0 < k' := Real.sqrt_pos.mpr (by nlinarith)
  have hk'1 : k' < 1 := sqrt_one_sub_sq_lt_one hk0 hk1
  have hk₁_mem := landenMod_mem_Ioo hk0 hk1
  have hk₁'_eq : Real.sqrt (1 - k₁ ^ 2) = 2 * Real.sqrt k' / (1 + k') := by
    have hnn : 0 ≤ 2 * Real.sqrt k' / (1 + k') := by positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    simp only [k₁, landenMod, k']
    have hden : 1 + Real.sqrt (1 - k ^ 2) ≠ 0 := by positivity
    have hsq : (Real.sqrt (Real.sqrt (1 - k ^ 2))) ^ 2 = Real.sqrt (1 - k ^ 2) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    field_simp [hden]
    nlinarith [hsq]
  have hK_k : ellipticK k = (2 / (1 + k')) * ellipticK k₁ := by
    rw [ellipticK_eq_agmIntegral (le_of_lt hk0) hk1,
      ellipticK_eq_agmIntegral (le_of_lt hk₁_mem.1) hk₁_mem.2, hk₁'_eq]
    rw [agmIntegral_agm_step zero_lt_one hk'0]
    have hscale := agmIntegral_scale (c := (1 + k') / 2) (a := 1) (b := 2 * Real.sqrt k' / (1 + k'))
      (by linarith)
    have ha_eq : (1 + k') / 2 * 1 = (1 + k') / 2 := mul_one _
    have hb_eq : (1 + k') / 2 * (2 * Real.sqrt k' / (1 + k')) = Real.sqrt (1 * k') := by
      rw [one_mul]; field_simp [show 1 + k' ≠ 0 by linarith]
    rw [ha_eq, hb_eq] at hscale
    rw [hscale]
    have hinv : ((1 + k') / 2)⁻¹ = 2 / (1 + k') := by field_simp
    rw [hinv]
  have hK_k' : ellipticK k' = (1 / (1 + k')) * ellipticK (Real.sqrt (1 - k₁ ^ 2)) := by
    have hk'sq : Real.sqrt (1 - k' ^ 2) = k := by
      have : 1 - k' ^ 2 = k ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; ring
      rw [this, Real.sqrt_sq (le_of_lt hk0)]
    have hk₁'0 : 0 ≤ Real.sqrt (1 - k₁ ^ 2) := Real.sqrt_nonneg _
    have hk₁'1 : Real.sqrt (1 - k₁ ^ 2) < 1 := sqrt_one_sub_sq_lt_one hk₁_mem.1 hk₁_mem.2
    have hk₁sq : Real.sqrt (1 - (Real.sqrt (1 - k₁ ^ 2)) ^ 2) = k₁ := by
      have : 1 - (Real.sqrt (1 - k₁ ^ 2)) ^ 2 = k₁ ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith [hk₁_mem.1, hk₁_mem.2])]; ring
      rw [this, Real.sqrt_sq (le_of_lt hk₁_mem.1)]
    rw [ellipticK_eq_agmIntegral (le_of_lt hk'0) hk'1, hk'sq,
      ellipticK_eq_agmIntegral hk₁'0 hk₁'1, hk₁sq]
    have hstep := agmIntegral_agm_step (a := 1 + k') (b := 1 - k') (by linarith) (by linarith)
    have h1 : (1 + k' + (1 - k')) / 2 = 1 := by ring
    have h2 : Real.sqrt ((1 + k') * (1 - k')) = k := by
      have : (1 + k') * (1 - k') = k ^ 2 := by
        have hsq : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
        nlinarith
      rw [this, Real.sqrt_sq (le_of_lt hk0)]
    rw [h1, h2] at hstep
    rw [← hstep]
    have hscale := agmIntegral_scale (c := 1 + k') (a := 1) (b := k₁) (by linarith)
    have ha_eq : (1 + k') * 1 = 1 + k' := mul_one _
    have hb_eq : (1 + k') * k₁ = 1 - k' := by
      simp only [k₁, landenMod, k']; field_simp [show 1 + Real.sqrt (1 - k ^ 2) ≠ 0 by positivity]
    rw [ha_eq, hb_eq] at hscale
    rw [hscale, one_div]
  unfold ellipticMu
  rw [hK_k', hK_k]
  have h1p : 1 + k' ≠ 0 := by linarith
  have hK1_ne : ellipticK k₁ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le Real.pi_div_two_pos (ellipticK_ge_pi_div_two (le_of_lt hk₁_mem.1) hk₁_mem.2))
  field_simp [h1p, hK1_ne]

private lemma hasDerivAt_sqrt_pos {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.sqrt (2 * Real.sqrt a)⁻¹ a := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (fun h : ℝ => (Real.sqrt (a + h) + Real.sqrt a)⁻¹) 0 := by
    refine ContinuousAt.inv₀ ((Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.add continuousAt_id)).add continuousAt_const) ?_
    rw [add_zero]
    exact ne_of_gt (by positivity)
  have htend : Tendsto (fun h : ℝ => (Real.sqrt (a + h) + Real.sqrt a)⁻¹) (nhdsWithin 0 {0}ᶜ)
      (nhds (2 * Real.sqrt a)⁻¹) := by
    have h1 : Tendsto (fun h : ℝ => (Real.sqrt (a + h) + Real.sqrt a)⁻¹) (nhdsWithin 0 {0}ᶜ)
        (nhds (Real.sqrt (a + 0) + Real.sqrt a)⁻¹) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [add_zero, ← two_mul] at h1
  refine htend.congr' ?_
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, -a < h ∧ h ≠ 0 :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin
  filter_upwards [hev] with h ⟨hpos, hne⟩
  simp only [smul_eq_mul]
  have hsq : (Real.sqrt (a + h) - Real.sqrt a) * (Real.sqrt (a + h) + Real.sqrt a) = h := by
    have h1 := Real.mul_self_sqrt (by linarith : 0 ≤ a + h)
    have h2 := Real.mul_self_sqrt (le_of_lt ha)
    nlinarith
  have hsum_ne : Real.sqrt (a + h) + Real.sqrt a ≠ 0 := ne_of_gt (by positivity)
  field_simp [hne, hsum_ne]
  linarith [hsq]

private lemma ellipticK_compl_le {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2)
    (hδ2 : δ < 2) (ht0 : 0 < t) (ht1 : t < 1) :
    ellipticK (Real.sqrt (1 - t ^ 2)) ≤
      (1 / Real.cos δ) * (Real.log (4 / t) + 1) + (Real.pi / 2) / Real.sin δ := by
  have ht'_lt : Real.sqrt (1 - t ^ 2) < 1 := sqrt_one_sub_sq_lt_one ht0 ht1
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ1⟩
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hflip : ellipticK (Real.sqrt (1 - t ^ 2)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹ := by
    unfold ellipticK
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => (Real.sqrt (1 - (Real.sqrt (1 - t ^ 2)) ^ 2 * (Real.sin u) ^ 2))⁻¹) (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [Real.sin_pi_div_two_sub, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2)]
    congr 2
    nlinarith [Real.sin_sq_add_cos_sq u]
  rw [hflip]
  have hcont_full : ContinuousOn
      (fun u => (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹)
      (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) ?_
    · exact (Real.continuous_sin.continuousOn.pow 2).add
        (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2))
    · intro u _
      have hsc := Real.sin_sq_add_cos_sq u
      have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
      have hge : t ^ 2 * ((Real.sin u) ^ 2 + (Real.cos u) ^ 2) ≤ (Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2 := by
        nlinarith [sq_nonneg (Real.sin u)]
      rw [hsc, mul_one] at hge
      have hpos : 0 < (Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos ht0) hge
      exact ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_full.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hδ1)) |>.intervalIntegrable_of_Icc (le_of_lt hδ0))
    (hcont_full.mono (Set.Icc_subset_Icc (le_of_lt hδ0) le_rfl) |>.intervalIntegrable_of_Icc (le_of_lt hδ1))]
  have hpartA : ∫ u in (0 : ℝ)..δ, (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹ ≤
      (1 / Real.cos δ) * (Real.log (4 / t) + 1) := by
    have hdom_cont : ContinuousOn (fun u => (1 / Real.cos δ) * (Real.sqrt (u ^ 2 + t ^ 2))⁻¹)
        (Set.Icc 0 δ) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) ?_)
      · exact (continuousOn_id.pow 2).add continuousOn_const
      · intro u _; exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hleA : ∀ u ∈ Set.Icc (0 : ℝ) δ,
        (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹ ≤
          (1 / Real.cos δ) * (Real.sqrt (u ^ 2 + t ^ 2))⁻¹ := by
      intro u hu
      have hcos_u : Real.cos δ ≤ Real.cos u :=
        Real.strictAntiOn_cos.antitoneOn ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩
          ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩ hu.2
      have hsin_u : u * Real.cos δ ≤ Real.sin u := by
        rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
        · simp
        · have hmvt := exists_hasDerivAt_eq_slope Real.sin Real.cos hu_pos
            Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
          rcases hmvt with ⟨c, hc, hslope⟩
          rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff (ne_of_gt hu_pos)] at hslope
          have hcos_c : Real.cos δ ≤ Real.cos c :=
            Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hc.1, by linarith [hc.2, hu.2, Real.pi_pos]⟩
              ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩ (le_trans (le_of_lt hc.2) hu.2)
          nlinarith
      have hden_ge : Real.cos δ * Real.sqrt (u ^ 2 + t ^ 2) ≤
          Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2) := by
        rw [← Real.sqrt_sq (le_of_lt hcos_pos), ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hs1 : (u * Real.cos δ) ^ 2 ≤ (Real.sin u) ^ 2 := by
          nlinarith [mul_nonneg hu.1 (le_of_lt hcos_pos)]
        have hs2 : (Real.cos δ) ^ 2 ≤ (Real.cos u) ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      rw [one_div, ← mul_inv]
      exact inv_anti₀ (mul_pos hcos_pos (Real.sqrt_pos.mpr (by positivity))) hden_ge
    have hintA := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hδ0)
      (hcont_full.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hδ1)) |>.intervalIntegrable_of_Icc (le_of_lt hδ0))
      (hdom_cont.intervalIntegrable_of_Icc (le_of_lt hδ0)) hleA
    -- Exact antiderivative of (√(u² + t²))⁻¹ is log(u + √(u² + t²))!
    have hanti : ∫ u in (0 : ℝ)..δ, (Real.sqrt (u ^ 2 + t ^ 2))⁻¹ =
        Real.log ((δ + Real.sqrt (δ ^ 2 + t ^ 2)) / t) := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) δ,
          HasDerivAt (fun x => Real.log (x + Real.sqrt (x ^ 2 + t ^ 2)))
            (Real.sqrt (u ^ 2 + t ^ 2))⁻¹ u := by
        intro u _
        have hpos : 0 < u ^ 2 + t ^ 2 := by positivity
        have hsq_pos : 0 < Real.sqrt (u ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hpos
        have hsum_pos : 0 < u + Real.sqrt (u ^ 2 + t ^ 2) := by
          have : |u| < Real.sqrt (u ^ 2 + t ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [sq_pos_of_pos ht0])
          linarith [neg_abs_le u]
        have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 + t ^ 2) (2 * u) u := by
          simpa using ((hasDerivAt_pow 2 u).add_const (t ^ 2))
        have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + t ^ 2))
            ((2 * Real.sqrt (u ^ 2 + t ^ 2))⁻¹ * (2 * u)) u :=
          (hasDerivAt_sqrt_pos hpos).comp u hd1
        have hd3 : HasDerivAt (fun x : ℝ => Real.log (x + Real.sqrt (x ^ 2 + t ^ 2)))
            ((1 + (2 * Real.sqrt (u ^ 2 + t ^ 2))⁻¹ * (2 * u)) / (u + Real.sqrt (u ^ 2 + t ^ 2))) u :=
          ((hasDerivAt_id u).fun_add hd2).log (ne_of_gt hsum_pos)
        convert hd3 using 1
        have hne1 : Real.sqrt (u ^ 2 + t ^ 2) ≠ 0 := ne_of_gt hsq_pos
        have hne2 : u + Real.sqrt (u ^ 2 + t ^ 2) ≠ 0 := ne_of_gt hsum_pos
        field_simp [hne1, hne2]
        ring
      have hint_sq : IntervalIntegrable (fun u => (Real.sqrt (u ^ 2 + t ^ 2))⁻¹) volume 0 δ := by
        refine (ContinuousOn.inv₀ (ContinuousOn.sqrt ?_) ?_).intervalIntegrable_of_Icc (le_of_lt hδ0)
        · exact (continuousOn_id.pow 2).add continuousOn_const
        · intro u _; exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sq]
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq (le_of_lt ht0)]
      rw [← Real.log_div (by positivity) (ne_of_gt ht0)]
    have hlog_le : Real.log ((δ + Real.sqrt (δ ^ 2 + t ^ 2)) / t) ≤ Real.log (4 / t) + 1 := by
      have hδ_le : δ < 2 := hδ2
      have hsqrt_le : Real.sqrt (δ ^ 2 + t ^ 2) ≤ δ + t := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ δ + t)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hnum : (δ + Real.sqrt (δ ^ 2 + t ^ 2)) / t ≤ 4 / t + 1 := by
        rw [div_le_iff₀ ht0]
        have : (4 / t + 1) * t = 4 + t := by field_simp [ne_of_gt ht0]
        rw [this]
        nlinarith [hsqrt_le, hδ_le]
      have h4t : 4 / t + 1 ≤ 4 / t * Real.exp 1 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hgt4 : (4 : ℝ) < 4 / t := by rw [lt_div_iff₀ ht0]; linarith
        nlinarith
      calc
        Real.log ((δ + Real.sqrt (δ ^ 2 + t ^ 2)) / t)
          ≤ Real.log (4 / t * Real.exp 1) :=
            Real.log_le_log (by positivity) (le_trans hnum h4t)
        _ = Real.log (4 / t) + 1 := by
            rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
    calc
      ∫ u in (0 : ℝ)..δ, (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹
        ≤ ∫ u in (0 : ℝ)..δ, (1 / Real.cos δ) * (Real.sqrt (u ^ 2 + t ^ 2))⁻¹ := hintA
      _ = (1 / Real.cos δ) * ∫ u in (0 : ℝ)..δ, (Real.sqrt (u ^ 2 + t ^ 2))⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / Real.cos δ) * (Real.log (4 / t) + 1) := by
          rw [hanti]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  -- Part B: on [δ, π/2], sin u ≥ sin δ, so integrand ≤ (sin δ)⁻¹
  have hpartB : ∫ u in δ..(Real.pi / 2), (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹ ≤
      (Real.pi / 2) / Real.sin δ := by
    have hleB : ∀ u ∈ Set.Icc δ (Real.pi / 2),
        (Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2))⁻¹ ≤ (Real.sin δ)⁻¹ := by
      intro u hu
      have hsin_ge : Real.sin δ ≤ Real.sin u :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], le_of_lt hδ1⟩
          ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩ hu.1
      have hden_ge : Real.sin δ ≤ Real.sqrt ((Real.sin u) ^ 2 + t ^ 2 * (Real.cos u) ^ 2) := by
        rw [← Real.sqrt_sq (le_of_lt hsin_pos)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t * Real.cos u)])
      exact inv_anti₀ hsin_pos hden_ge
    have hintB := intervalIntegral.integral_mono_on (le_of_lt hδ1)
      (hcont_full.mono (Set.Icc_subset_Icc (le_of_lt hδ0) le_rfl) |>.intervalIntegrable_of_Icc (le_of_lt hδ1))
      (intervalIntegrable_const (μ := volume)) hleB
    rw [intervalIntegral.integral_const, smul_eq_mul] at hintB
    have hlen : (Real.pi / 2 - δ) * (Real.sin δ)⁻¹ ≤ (Real.pi / 2) / Real.sin δ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt hsin_pos))
    exact le_trans hintB hlen
  linarith [hpartA, hpartB]

private lemma ellipticRate_gt_bound {ρ : ℝ} (hρ : 1 < ρ) :
    Real.pi ^ 2 / Real.log (16 * ρ) < ellipticRate ρ := by
  set k := 1 / Real.sqrt ρ
  have hρ_pos : 0 < ρ := by linarith
  have hk0 : 0 < k := by positivity
  have hk1 : k < 1 := by
    simp only [k, div_lt_one (Real.sqrt_pos.mpr hρ_pos)]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ρ := Real.sqrt_lt_sqrt (by norm_num) hρ
  have h1k2 : 1 - k ^ 2 = 1 - 1 / ρ := by
    simp only [k, div_pow, one_pow, Real.sq_sqrt (le_of_lt hρ_pos)]
  -- Show ellipticMu k < log(4 / k)
  let seq : ℕ → ℝ := fun n => Nat.recOn n k (fun _ x => landenMod x)
  have hseq_mem : ∀ n, 0 < seq n ∧ seq n < 1 := by
    intro n
    induction n with
    | zero => exact ⟨hk0, hk1⟩
    | succ m ih => exact landenMod_mem_Ioo ih.1 ih.2
  have hseq_mu : ∀ n, ellipticMu k = ellipticMu (seq n) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ m ih =>
      rw [ih, show seq (m + 1) = landenMod (seq m) from rfl,
        ellipticMu_landen (hseq_mem m).1 (hseq_mem m).2, pow_succ]
      ring
  have hstep_log : ∀ x, 0 < x → x < 1 →
      Real.log (4 / landenMod x) / 2 < Real.log (4 / x) := by
    intro x hx0 hx1
    have hsq := landenMod_eq_sq hx0 hx1
    have hx'_lt : Real.sqrt (1 - x ^ 2) < 1 := sqrt_one_sub_sq_lt_one hx0 hx1
    have hlt : 4 / landenMod x < (4 / x) ^ 2 := by
      rw [hsq, div_div_eq_mul_div, div_pow]
      have h1 : (1 + Real.sqrt (1 - x ^ 2)) ^ 2 < 4 := by
        have : 0 ≤ 1 + Real.sqrt (1 - x ^ 2) := by positivity
        nlinarith
      exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hx0)
    have hlog := Real.log_lt_log (div_pos (by norm_num) (landenMod_mem_Ioo hx0 hx1).1) hlt
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hseq_log : ∀ n, 1 ≤ n →
      Real.log (4 / seq n) / (2 : ℝ) ^ n ≤ Real.log (4 / seq 1) / 2 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := by omega
        have hstep := le_of_lt (hstep_log (seq m) (hseq_mem m).1 (hseq_mem m).2)
        have h1 : Real.log (4 / seq (m + 1)) / (2 : ℝ) ^ (m + 1) ≤
            Real.log (4 / seq m) / (2 : ℝ) ^ m := by
          rw [pow_succ, show seq (m + 1) = landenMod (seq m) from rfl]
          have h2m : 0 < (2 : ℝ) ^ m := by positivity
          calc
            Real.log (4 / landenMod (seq m)) / ((2 : ℝ) ^ m * 2)
              = (Real.log (4 / landenMod (seq m)) / 2) / (2 : ℝ) ^ m := by ring
            _ ≤ Real.log (4 / seq m) / (2 : ℝ) ^ m :=
                div_le_div_of_nonneg_right hstep (le_of_lt h2m)
        exact le_trans h1 (ih hm1)
  -- For any δ ∈ (0, min(π/2, 2)), ellipticMu k ≤ (1 / cos δ) * (log(4 / seq 1) / 2)
  have hmu_le_cos : ∀ δ, 0 < δ → δ < Real.pi / 2 → δ < 2 →
      ellipticMu k ≤ (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2) := by
    intro δ hδ0 hδ1 hδ2
    set Cδ : ℝ := (1 / Real.cos δ) + (Real.pi / 2) / Real.sin δ
    have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ1⟩
    have hfor_n : ∀ n : ℕ, 1 ≤ n →
        ellipticMu k ≤ (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2) + Cδ / (2 : ℝ) ^ n := by
      intro n hn
      have hK_ge := ellipticK_ge_pi_div_two (le_of_lt (hseq_mem n).1) (hseq_mem n).2
      have hK_compl := ellipticK_compl_le hδ0 hδ1 hδ2 (hseq_mem n).1 (hseq_mem n).2
      have hmu_n : ellipticMu (seq n) ≤
          (1 / Real.cos δ) * Real.log (4 / seq n) + Cδ := by
        unfold ellipticMu
        have hpi_le : Real.pi / (2 * ellipticK (seq n)) ≤ 1 := by
          rw [div_le_one (by linarith [Real.pi_div_two_pos])]
          linarith
        have hK_nn : 0 ≤ ellipticK (Real.sqrt (1 - (seq n) ^ 2)) := by
          have hs_lt : Real.sqrt (1 - (seq n) ^ 2) < 1 :=
            sqrt_one_sub_sq_lt_one (hseq_mem n).1 (hseq_mem n).2
          exact le_trans (le_of_lt Real.pi_div_two_pos)
            (ellipticK_ge_pi_div_two (Real.sqrt_nonneg _) hs_lt)
        have h1 : Real.pi * ellipticK (Real.sqrt (1 - (seq n) ^ 2)) / (2 * ellipticK (seq n)) ≤
            ellipticK (Real.sqrt (1 - (seq n) ^ 2)) := by
          rw [mul_div_right_comm]
          exact mul_le_of_le_one_left hK_nn hpi_le
        linarith [h1, hK_compl]
      rw [hseq_mu n]
      have h2n : 0 < (2 : ℝ) ^ n := by positivity
      calc
        ellipticMu (seq n) / (2 : ℝ) ^ n
          ≤ ((1 / Real.cos δ) * Real.log (4 / seq n) + Cδ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hmu_n (le_of_lt h2n)
        _ = (1 / Real.cos δ) * (Real.log (4 / seq n) / (2 : ℝ) ^ n) + Cδ / (2 : ℝ) ^ n := by ring
        _ ≤ (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2) + Cδ / (2 : ℝ) ^ n := by
            have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ1⟩
            have hmul := mul_le_mul_of_nonneg_left (hseq_log n hn) (le_of_lt (div_pos one_pos hcos_pos))
            linarith
    by_contra hgt
    push Not at hgt
    set gap := ellipticMu k - (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2)
    have hgap : 0 < gap := sub_pos.mpr hgt
    have htend : Tendsto (fun n : ℕ => Cδ / (2 : ℝ) ^ n) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact tendsto_const_nhds.div_atTop hpow
    rcases (Metric.tendsto_atTop.mp htend gap hgap) with ⟨N, hN⟩
    have h1 := hfor_n (max N 1) (le_max_right N 1)
    have h2 := hN (max N 1) (le_max_left N 1)
    rw [Real.dist_eq, sub_zero] at h2
    have hlt2 : Cδ / (2 : ℝ) ^ (max N 1) < ellipticMu k - (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2) :=
      (abs_lt.mp h2).2
    linarith [h1, hlt2]
  have hmu_le_1 : ellipticMu k ≤ Real.log (4 / seq 1) / 2 := by
    by_contra hgt
    push Not at hgt
    have hA_pos : 0 < Real.log (4 / seq 1) / 2 := by
      have : 1 < 4 / seq 1 := by rw [one_lt_div (hseq_mem 1).1]; linarith [(hseq_mem 1).2]
      exact div_pos (Real.log_pos this) (by norm_num)
    have htend : Tendsto (fun δ : ℝ => (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (4 / seq 1) / 2)) := by
      have hc : Tendsto (fun δ : ℝ => (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2))
          (nhds 0) (nhds ((1 / Real.cos 0) * (Real.log (4 / seq 1) / 2))) :=
        ((continuousAt_const.div Real.continuous_cos.continuousAt (by simp)).mul continuousAt_const).tendsto
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hlt_ev : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        (1 / Real.cos δ) * (Real.log (4 / seq 1) / 2) < ellipticMu k :=
      htend.eventually (gt_mem_nhds hgt)
    have hIoo : Set.Ioo (0 : ℝ) (min (Real.pi / 2) 2) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min Real.pi_div_two_pos (by norm_num))))
    rcases (hlt_ev.and hIoo).exists with ⟨δ, hlt, hδ⟩
    linarith [hmu_le_cos δ hδ.1 (lt_of_lt_of_le hδ.2 (min_le_left _ _)) (lt_of_lt_of_le hδ.2 (min_le_right _ _))]
  have hmu_lt : ellipticMu k < Real.log (4 / k) :=
    lt_of_le_of_lt hmu_le_1 (hstep_log k hk0 hk1)
  have hlog16 : 2 * Real.log (4 / k) = Real.log (16 * ρ) := by
    have h4k : (4 / k) ^ 2 = 16 * ρ := by
      simp only [k, div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt (le_of_lt hρ_pos)]
      ring
    rw [← h4k, Real.log_pow]
    push_cast; ring
  have hmu_pos : 0 < ellipticMu k := by
    unfold ellipticMu
    have h1 : 0 < ellipticK k := lt_of_lt_of_le Real.pi_div_two_pos (ellipticK_ge_pi_div_two (le_of_lt hk0) hk1)
    have hk'_lt : Real.sqrt (1 - k ^ 2) < 1 := sqrt_one_sub_sq_lt_one hk0 hk1
    have h2 : 0 < ellipticK (Real.sqrt (1 - k ^ 2)) :=
      lt_of_lt_of_le Real.pi_div_two_pos (ellipticK_ge_pi_div_two (Real.sqrt_nonneg _) hk'_lt)
    positivity
  have hlog16_pos : 0 < Real.log (16 * ρ) := Real.log_pos (by linarith)
  have hrate_eq : ellipticRate ρ = Real.pi ^ 2 / (2 * ellipticMu k) := by
    unfold ellipticRate ellipticMu
    rw [h1k2]
    have h1 : ellipticK (Real.sqrt (1 - 1 / ρ)) ≠ 0 := by
      have hlt : Real.sqrt (1 - 1 / ρ) < 1 := by
        have hsub_nn : 0 ≤ 1 - 1 / ρ := by
          rw [sub_nonneg, div_le_one hρ_pos]; exact le_of_lt hρ
        calc
          Real.sqrt (1 - 1 / ρ) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt hsub_nn (by linarith [div_pos zero_lt_one hρ_pos])
          _ = 1 := Real.sqrt_one
      exact ne_of_gt (lt_of_lt_of_le Real.pi_div_two_pos (ellipticK_ge_pi_div_two (Real.sqrt_nonneg _) hlt))
    have h2 : ellipticK k ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le Real.pi_div_two_pos (ellipticK_ge_pi_div_two (le_of_lt hk0) hk1))
    field_simp [h1, h2]
    rfl
  rw [hrate_eq]
  exact div_lt_div_of_pos_left (sq_pos_of_pos Real.pi_pos) (by linarith) (by linarith)

/-! ## Part 3: Positive-Definite Exponential Kernel -/

private lemma exp_abs_psd {n : ℕ} {α : ℝ} (hα : 0 < α) (x c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.exp (-α * |x i - x j|) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let y : Fin n → ℝ := x ∘ σ
  let d : Fin n → ℝ := c ∘ σ
  have hy : Monotone y := Tuple.monotone_sort x
  have hperm : ∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.exp (-α * |x i - x j|) =
      ∑ i : Fin n, ∑ j : Fin n, d i * d j * Real.exp (-α * |y i - y j|) := by
    rw [← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro i _
    exact (Equiv.sum_comp σ (fun j => c (σ i) * c j * Real.exp (-α * |x (σ i) - x j|))).symm
  rw [hperm]
  -- Define w_k = exp(α y_k) (increasing) and Δ_k = w_k² - w_{k-1}² ≥ 0
  let w : Fin n → ℝ := fun k => Real.exp (α * y k)
  have hw_pos : ∀ k, 0 < w k := fun k => Real.exp_pos _
  let wPrev : Fin n → ℝ := fun k =>
    if hk : 0 < k.val then w ⟨k.val - 1, by omega⟩ else 0
  let Δ : Fin n → ℝ := fun k => (w k) ^ 2 - (wPrev k) ^ 2
  have hΔ_nn : ∀ k, 0 ≤ Δ k := by
    intro k
    simp only [Δ, wPrev]
    split_ifs with hk
    · have hle : y ⟨k.val - 1, by omega⟩ ≤ y k := hy (Fin.mk_le_mk.mpr (by omega))
      have hwle : w ⟨k.val - 1, by omega⟩ ≤ w k :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (le_of_lt hα))
      nlinarith [hw_pos k, hw_pos ⟨k.val - 1, by omega⟩]
    · nlinarith [hw_pos k]
  -- Telescoping sum: ∑_{k ≤ m} Δ_k = (w m)^2
  have htele : ∀ m : Fin n, ∑ k ∈ Finset.univ.filter (fun k => k ≤ m), Δ k = (w m) ^ 2 := by
    intro m
    rcases m with ⟨mval, hm⟩
    induction mval with
    | zero =>
      have hfilt : Finset.univ.filter (fun k : Fin n => k ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
        ext k; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp [Δ, wPrev]
    | succ r ih =>
      have hr : r < n := by omega
      have hfilt : Finset.univ.filter (fun k : Fin n => k ≤ ⟨r + 1, hm⟩) =
          insert ⟨r + 1, hm⟩ (Finset.univ.filter (fun k : Fin n => k ≤ ⟨r, hr⟩)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have hnotmem : (⟨r + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => k ≤ ⟨r, hr⟩) := by
        simp [Fin.le_iff_val_le_val]
      rw [hfilt, Finset.sum_insert hnotmem, ih hr]
      simp [Δ, wPrev]
  -- Exact identity: exp(-α|y_i - y_j|) = w_i⁻¹ * w_j⁻¹ * (w (min i j))^2
  have hkern : ∀ i j : Fin n,
      Real.exp (-α * |y i - y j|) = (w i)⁻¹ * (w j)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k => k ≤ i ∧ k ≤ j), Δ k := by
    intro i j
    have hfilt : Finset.univ.filter (fun k : Fin n => k ≤ i ∧ k ≤ j) =
        Finset.univ.filter (fun k : Fin n => k ≤ min i j) := by
      ext k; simp
    rw [hfilt, htele (min i j)]
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, abs_of_nonpos (sub_nonpos.mpr (hy hij))]
      simp only [w]
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    · rw [min_eq_right hji, abs_of_nonneg (sub_nonneg.mpr (hy hji))]
      simp only [w]
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  have hsum_sq :
      ∑ i : Fin n, ∑ j : Fin n, d i * d j * Real.exp (-α * |y i - y j|) =
        ∑ k : Fin n, Δ k * (∑ i ∈ Finset.univ.filter (fun i => k ≤ i), d i * (w i)⁻¹) ^ 2 := by
    have hRHS :
        ∑ k : Fin n, Δ k * (∑ i ∈ Finset.univ.filter (fun i => k ≤ i), d i * (w i)⁻¹) ^ 2 =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          if k ≤ i ∧ k ≤ j then Δ k * (d i * (w i)⁻¹) * (d j * (w j)⁻¹) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      have h1 : ∀ f : Fin n → ℝ,
          ∑ i ∈ Finset.univ.filter (fun i => k ≤ i), ∑ j ∈ Finset.univ.filter (fun j => k ≤ j),
            Δ k * (f i * f j) =
          ∑ i : Fin n, ∑ j : Fin n, if k ≤ i ∧ k ≤ j then Δ k * f i * f j else 0 := by
        intro f
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hki : k ≤ i
        · simp only [hki, ↓reduceIte, true_and, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        · simp [hki]
      simpa only [Finset.mul_sum] using h1 (fun i => d i * (w i)⁻¹)
    rw [hRHS]
    calc
      ∑ i : Fin n, ∑ j : Fin n, d i * d j * Real.exp (-α * |y i - y j|)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if k ≤ i ∧ k ≤ j then Δ k * (d i * (w i)⁻¹) * (d j * (w j)⁻¹) else 0 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hkern i j, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro k _
          split_ifs <;> ring
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            if k ≤ i ∧ k ≤ j then Δ k * (d i * (w i)⁻¹) * (d j * (w j)⁻¹) else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            if k ≤ i ∧ k ≤ j then Δ k * (d i * (w i)⁻¹) * (d j * (w j)⁻¹) else 0 :=
          Finset.sum_comm
  rw [hsum_sq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hΔ_nn k) (sq_nonneg _)

/-! ## Part 4: Simultaneous Fixed-`ρ` Asymptotics from Two-Sided Potential Measure -/

private lemma pairKernel_ge_trunc {N : ℕ} {t : ℝ} (ht : t ≠ 0) :
    pairKernelTrunc N t ≤ pairKernel t := by
  unfold pairKernelTrunc pairKernel cothHalfAbs
  set x := |t| / 2
  have hx : 0 < x := div_pos (abs_pos.mpr ht) (by norm_num)
  set r := Real.exp (-|t|)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr ht))
  have hcoth : Real.cosh x / Real.sinh x = (1 + r) / (1 - r) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have h2x : Real.exp (-x) * Real.exp (-x) = r := by
      rw [← Real.exp_add]; congr 1; simp only [x]; ring
    have hex_ne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
    have hmul : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have hr_eq : r = (Real.exp x)⁻¹ ^ 2 := by rw [← h2x, hmul, sq]
    rw [hmul, hr_eq]
    have hne : 1 - (Real.exp x)⁻¹ ^ 2 ≠ 0 := by rw [← hr_eq]; linarith
    have hne2 : Real.exp x - (Real.exp x)⁻¹ ≠ 0 := by
      have : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      have : (Real.exp x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
      linarith
    field_simp [hex_ne, hne, hne2]
  rw [hcoth]
  -- Prove 2 ∑_{j<N} r^{2j+1}/(2j+1) ≤ log((1+r)/(1-r)) via FTC on s ∈ [0, r]!
  have hftc : Real.log ((1 + r) / (1 - r)) -
      2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      ∫ s in (0 : ℝ)..r, 2 * s ^ (2 * N) / (1 - s ^ 2) := by
    let F : ℝ → ℝ := fun s =>
      Real.log ((1 + s) / (1 - s)) -
        2 * ∑ j ∈ Finset.range N, s ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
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
        field_simp [ne_of_gt h1p, ne_of_gt h1m, hsq]
        ring
      have hd_sum : HasDerivAt (fun u => 2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
          (2 * ∑ j ∈ Finset.range N, s ^ (2 * j)) s := by
        refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 2
        have h1 := (hasDerivAt_pow (2 * j + 1) s).div_const (2 * (j : ℝ) + 1)
        convert h1 using 1
        have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      have hdF := hd_log.sub hd_sum
      convert hdF using 1
      have hgeom : (1 - s ^ 2) * ∑ j ∈ Finset.range N, s ^ (2 * j) = 1 - s ^ (2 * N) := by
        have h1 : ∑ j ∈ Finset.range N, s ^ (2 * j) = ∑ j ∈ Finset.range N, (s ^ 2) ^ j :=
          Finset.sum_congr rfl fun j _ => by rw [pow_mul]
        rw [h1, mul_comm, geom_sum_mul_neg, ← pow_mul]
      have hsq : 1 - s ^ 2 ≠ 0 := by nlinarith
      have hsub_eq : 2 / (1 - s ^ 2) - 2 * ∑ j ∈ Finset.range N, s ^ (2 * j) =
          2 * (1 - (1 - s ^ 2) * ∑ j ∈ Finset.range N, s ^ (2 * j)) / (1 - s ^ 2) := by
        field_simp [hsq]
      rw [hsub_eq, hgeom]
      ring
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
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..r, 2 * s ^ (2 * N) / (1 - s ^ 2) := by
    apply intervalIntegral.integral_nonneg (le_of_lt hr0)
    intro s hs
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs.1 _)) (by nlinarith [hs.1, hs.2, hr1])
  have hsum_eq : ∑ j ∈ Finset.range N, Real.exp (-(2 * (j : ℝ) + 1) * |t|) / (2 * (j : ℝ) + 1) =
      ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [r, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_eq]
  linarith [hftc, hint_nn]


private lemma coth_gt_inv {u : ℝ} (hu : 0 < u) : u⁻¹ < Real.cosh u / Real.sinh u := by
  have hsinh : 0 < Real.sinh u := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -u < u)]
  rw [inv_eq_one_div, div_lt_div_iff₀ hu hsinh, one_mul]
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x, HasDerivAt g (x * Real.sinh x) x := fun x => by
    have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 := h1.fun_sub (Real.hasDerivAt_sinh x)
    convert h2 using 1
    · funext s; simp [g]
    · simp [id_eq]
  have hstrict : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [(hderiv x).deriv]
        have hx' : 0 < x := by simpa [interior_Ici] using hx
        have hs : 0 < Real.sinh x := by
          rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
        exact mul_pos hx' hs)
  have h0 : g 0 < g u := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hu)) hu
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma pairKernel_nonneg (t : ℝ) : 0 ≤ pairKernel t := by
  unfold pairKernel cothHalfAbs
  by_cases ht : t = 0
  · subst ht; simp
  · apply Real.log_nonneg
    have hpos : 0 < |t| / 2 := div_pos (abs_pos.mpr ht) (by norm_num)
    have hsinh_pos : 0 < Real.sinh (|t| / 2) := by
      rw [Real.sinh_eq]
      have := Real.exp_lt_exp.mpr (by linarith : -(|t| / 2) < |t| / 2)
      linarith
    rw [one_le_div hsinh_pos, Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(|t| / 2))]

private lemma potentialBounds_atomless {L I_low I_high : ℝ} (hL : 0 < L)
    (P : PotentialBounds L I_low I_high) :
    ∀ x ∈ Set.Icc (0 : ℝ) L, P.ν {x} = 0 := by
  have : IsProbabilityMeasure P.ν := P.prob
  intro x hx
  by_contra hne
  have hpos_real : 0 < (P.ν {x}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top P.ν _)
  set M := (max I_high 0 + 1) / (P.ν {x}).toReal
  have hM_pos : 0 < M := by positivity
  set δ := min (L / 2) (Real.exp (-M))
  have hδ_pos : 0 < δ := lt_min (by linarith) (Real.exp_pos _)
  have hex_θ : ∃ θ ∈ Set.Icc (0 : ℝ) L, |θ - x| = δ := by
    by_cases hxr : x + δ ≤ L
    · exact ⟨x + δ, ⟨by linarith [hx.1], hxr⟩, by simp [abs_of_pos hδ_pos]⟩
    · refine ⟨x - δ, ⟨?_, by linarith [hx.2]⟩, by simp [abs_of_pos hδ_pos]⟩
      have hδL : δ ≤ L / 2 := min_le_left _ _
      linarith [hx.2]
  rcases hex_θ with ⟨θ, hθ, hdist⟩
  have hG_gt : M < pairKernel (θ - x) := by
    unfold pairKernel cothHalfAbs
    rw [hdist]
    have hδ_le : δ ≤ Real.exp (-M) := min_le_right _ _
    have h1 : (δ / 2)⁻¹ < Real.cosh (δ / 2) / Real.sinh (δ / 2) :=
      coth_gt_inv (by linarith)
    have h2 : Real.exp M < (δ / 2)⁻¹ := by
      have hinv : Real.exp M ≤ δ⁻¹ := by
        have := inv_anti₀ hδ_pos hδ_le
        rwa [Real.exp_neg, inv_inv] at this
      have hhalf : δ⁻¹ < (δ / 2)⁻¹ := by
        rw [inv_div, div_eq_mul_inv]
        have : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
        linarith
      linarith
    have hlt := lt_trans h2 h1
    have hlog := Real.log_lt_log (Real.exp_pos M) hlt
    rwa [Real.log_exp] at hlog
  have hle_int : (P.ν {x}).toReal * pairKernel (θ - x) ≤ ∫ φ, pairKernel (θ - φ) ∂P.ν := by
    have h1 := setIntegral_le_integral (P.integrable_kernel θ hθ)
      (Filter.Eventually.of_forall fun φ => pairKernel_nonneg (θ - φ))
      (s := {x})
    simpa [MeasureTheory.integral_singleton, smul_eq_mul, measureReal_def] using h1
  have hup := P.potential_upper θ hθ
  have hprod : max I_high 0 + 1 < (P.ν {x}).toReal * pairKernel (θ - x) := by
    have := mul_lt_mul_of_pos_left hG_gt hpos_real
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos_real)] at this
  linarith [le_max_left I_high 0]

private lemma pairKernelTrunc_discrete_lower {S N : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N)
    {L I_low I_high : ℝ} (_hL : 0 < L) (P : PotentialBounds L I_low I_high)
    (θ : Fin S → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc 0 L) :
    I_low - P.C_tail / Real.sqrt (N : ℝ) ≤
      (1 / (S : ℝ) ^ 2) * ∑ i : Fin S, ∑ j : Fin S, pairKernelTrunc N (θ i - θ j) := by
  have : IsProbabilityMeasure P.ν := P.prob
  let Δ : Set (Fin S → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin S, w i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin S => Set.Icc (0 : ℝ) 1) := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc
        w i ≤ ∑ j : Fin S, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {w : Fin S → ℝ | ∀ i, 0 ≤ w i} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin S → ℝ | ∑ i : Fin S, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let wUnif : Fin S → ℝ := fun _ => 1 / (S : ℝ)
  have hwUnif_mem : wUnif ∈ Δ := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [wUnif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (S : ℝ) ≠ 0 by positivity]
  let Q : (Fin S → ℝ) → ℝ := fun w => ∑ i : Fin S, ∑ j : Fin S, w i * w j * pairKernelTrunc N (θ i - θ j)
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  rcases hΔ_compact.exists_isMinOn ⟨wUnif, hwUnif_mem⟩ hQ_cont.continuousOn with ⟨wStar, hwStar_mem, hmin⟩
  set IStar := Q wStar
  have hQ_unif_ge : IStar ≤ (1 / (S : ℝ) ^ 2) * ∑ i : Fin S, ∑ j : Fin S, pairKernelTrunc N (θ i - θ j) := by
    have hle := hmin hwUnif_mem
    have heq : Q wUnif = (1 / (S : ℝ) ^ 2) * ∑ i : Fin S, ∑ j : Fin S, pairKernelTrunc N (θ i - θ j) := by
      simp only [Q, wUnif, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rwa [← heq]
  let U : ℝ → ℝ := fun x => ∑ j : Fin S, wStar j * pairKernelTrunc N (x - θ j)
  have hU_ge : ∀ i : Fin S, IStar ≤ U (θ i) := by
    intro i
    by_contra hlt
    push Not at hlt
    have hsymm : ∀ a b : Fin S, pairKernelTrunc N (θ a - θ b) = pairKernelTrunc N (θ b - θ a) :=
      fun a b => by unfold pairKernelTrunc; rw [abs_sub_comm]
    have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 →
        IStar ≤ (1 - t) ^ 2 * IStar + 2 * t * (1 - t) * U (θ i) + t ^ 2 * pairKernelTrunc N 0 := by
      intro t ht0 ht1
      let wt : Fin S → ℝ := fun k => (1 - t) * wStar k + t * (if k = i then 1 else 0)
      have hwt_mem : wt ∈ Δ := by
        refine ⟨fun k => ?_, ?_⟩
        · have h1 := hwStar_mem.1 k
          simp only [wt]
          split_ifs <;> nlinarith
        · simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, hwStar_mem.2, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          ring
      have hle := hmin hwt_mem
      have hexp : Q wt = (1 - t) ^ 2 * IStar + 2 * t * (1 - t) * U (θ i) + t ^ 2 * pairKernelTrunc N 0 := by
        have h1 : Q wt = ∑ a : Fin S, ∑ b : Fin S,
            ((1 - t) ^ 2 * (wStar a * wStar b * pairKernelTrunc N (θ a - θ b)) +
             t * (1 - t) * (wStar a * (if b = i then 1 else 0) * pairKernelTrunc N (θ a - θ b)) +
             t * (1 - t) * ((if a = i then 1 else 0) * wStar b * pairKernelTrunc N (θ a - θ b)) +
             t ^ 2 * ((if a = i then 1 else 0) * (if b = i then 1 else 0) * pairKernelTrunc N (θ a - θ b))) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp only [wt]; ring
        rw [h1]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcross1 : ∑ a : Fin S, ∑ b : Fin S,
            wStar a * (if b = i then (1 : ℝ) else 0) * pairKernelTrunc N (θ a - θ b) = U (θ i) := by
          trans ∑ a : Fin S, wStar a * pairKernelTrunc N (θ a - θ i)
          · apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hbi; simp [hbi]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · apply Finset.sum_congr rfl; intro a _; rw [hsymm a i]
        have hcross2 : ∑ a : Fin S, ∑ b : Fin S,
            (if a = i then (1 : ℝ) else 0) * wStar b * pairKernelTrunc N (θ a - θ b) = U (θ i) := by
          rw [Finset.sum_eq_single i]
          · apply Finset.sum_congr rfl; intro b _; simp
          · intro a _ hai; simp [hai]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hdiag : ∑ a : Fin S, ∑ b : Fin S,
            (if a = i then (1 : ℝ) else 0) * (if b = i then 1 else 0) * pairKernelTrunc N (θ a - θ b) =
            pairKernelTrunc N 0 := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hbi; simp [hbi]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · intro a _ hai; simp [hai]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hcross1, hcross2, hdiag]
        change (1 - t) ^ 2 * IStar + t * (1 - t) * U (θ i) + t * (1 - t) * U (θ i) +
            t ^ 2 * pairKernelTrunc N 0 = _
        ring
      have hle' : IStar ≤ Q wt := hle
      linarith
    set A := IStar - 2 * U (θ i) + pairKernelTrunc N 0
    set t := min 1 ((IStar - U (θ i)) / (|A| + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hq := hquad t ht0 ht1
    have hrearr : 2 * (IStar - U (θ i)) ≤ t * A := by
      have : t * (2 * (IStar - U (θ i)) - t * A) ≤ 0 := by
        have : (1 - t) ^ 2 * IStar + 2 * t * (1 - t) * U (θ i) + t ^ 2 * pairKernelTrunc N 0 - IStar =
            -(t * (2 * (IStar - U (θ i)) - t * A)) := by simp only [A]; ring
        linarith
      nlinarith
    have hle_tA : t * A ≤ IStar - U (θ i) := by
      have ht_le : t ≤ (IStar - U (θ i)) / (|A| + 1) := min_le_right _ _
      calc
        t * A ≤ t * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) (le_of_lt ht0)
        _ ≤ ((IStar - U (θ i)) / (|A| + 1)) * |A| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg A)
        _ ≤ (IStar - U (θ i)) * 1 := by
            rw [div_mul_eq_mul_div, mul_div_assoc]
            have hle1 : |A| / (|A| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [abs_nonneg A])
            exact mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr (le_of_lt hlt))
        _ = IStar - U (θ i) := mul_one _
    linarith
  have hU_eq_active : ∀ i : Fin S, 0 < wStar i → U (θ i) = IStar := by
    intro i hwi
    have hsum0 : ∑ j : Fin S, wStar j * (U (θ j) - IStar) = 0 := by
      have h1 : ∑ j : Fin S, wStar j * U (θ j) = IStar := by
        simp only [U, IStar, Q, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, h1, ← Finset.sum_mul, hwStar_mem.2, one_mul, sub_self]
    have hterm0 : wStar i * (U (θ i) - IStar) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hwStar_mem.1 j) (sub_nonneg.mpr (hU_ge j))).mp hsum0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwi))
  have hU_le_all : ∀ x : ℝ, U x ≤ IStar := by
    let Act : Finset (Fin S) := Finset.univ.filter (fun j => 0 < wStar j)
    have hAct_ne : Act.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ j : Fin S, wStar j = 0 := fun j => by
        have hnot : j ∉ Act := by rw [hempty]; exact Finset.notMem_empty j
        simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hwStar_mem.1 j)
      have hsum0 : ∑ j : Fin S, wStar j = 0 := Finset.sum_eq_zero fun j _ => hzero j
      linarith [hwStar_mem.2]
    have hU_Act : ∀ x : ℝ, U x = ∑ j ∈ Act, wStar j * pairKernelTrunc N (x - θ j) := fun x => by
      simp only [U, Act]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hj
      · rfl
      · have : wStar j = 0 := le_antisymm (not_lt.mp hj) (hwStar_mem.1 j)
        rw [this, zero_mul]
    let SAct : Finset ℝ := Act.image θ
    have hSAct_ne : SAct.Nonempty := hAct_ne.image θ
    have hU_on_SAct : ∀ y ∈ SAct, U y = IStar := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hU_eq_active j (Finset.mem_filter.mp hj).2
    have hGN_anti : ∀ t₁ t₂ : ℝ, |t₁| ≤ |t₂| → pairKernelTrunc N t₂ ≤ pairKernelTrunc N t₁ := by
      intro t₁ t₂ hle
      unfold pairKernelTrunc
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum; intro m _
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith)
    intro x
    set yMin := SAct.min' hSAct_ne
    set yMax := SAct.max' hSAct_ne
    by_cases hleft : x ≤ yMin
    · rw [← hU_on_SAct yMin (Finset.min'_mem SAct hSAct_ne), hU_Act x, hU_Act yMin]
      apply Finset.sum_le_sum; intro j hj
      apply mul_le_mul_of_nonneg_left _ (hwStar_mem.1 j)
      have hge : yMin ≤ θ j := Finset.min'_le SAct (θ j) (Finset.mem_image_of_mem θ hj)
      apply hGN_anti
      rw [abs_of_nonpos (sub_nonpos.mpr hge), abs_of_nonpos (sub_nonpos.mpr (le_trans hleft hge))]
      linarith
    · by_cases hright : yMax ≤ x
      · rw [← hU_on_SAct yMax (Finset.max'_mem SAct hSAct_ne), hU_Act x, hU_Act yMax]
        apply Finset.sum_le_sum; intro j hj
        apply mul_le_mul_of_nonneg_left _ (hwStar_mem.1 j)
        have hle : θ j ≤ yMax := Finset.le_max' SAct (θ j) (Finset.mem_image_of_mem θ hj)
        apply hGN_anti
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr (le_trans hle hright))]
        linarith
      · push Not at hleft hright
        let S_le : Finset ℝ := SAct.filter (fun y => y ≤ x)
        let S_ge : Finset ℝ := SAct.filter (fun y => x ≤ y)
        have hSle_ne : S_le.Nonempty := ⟨yMin, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, le_of_lt hleft⟩⟩
        have hSge_ne : S_ge.Nonempty := ⟨yMax, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, le_of_lt hright⟩⟩
        set yL := S_le.max' hSle_ne
        set yR := S_ge.min' hSge_ne
        have hyL_mem : yL ∈ SAct := (Finset.mem_filter.mp (Finset.max'_mem S_le hSle_ne)).1
        have hyR_mem : yR ∈ SAct := (Finset.mem_filter.mp (Finset.min'_mem S_ge hSge_ne)).1
        have hyL_le : yL ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S_le hSle_ne)).2
        have hx_le_yR : x ≤ yR := (Finset.mem_filter.mp (Finset.min'_mem S_ge hSge_ne)).2
        have hconv_finset_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
            (∀ k ∈ s, ConvexOn ℝ (Set.Icc yL yR) (f k)) →
            ConvexOn ℝ (Set.Icc yL yR) (fun u => ∑ k ∈ s, f k u) := by
          intro ι s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simpa using convexOn_const (0 : ℝ) (convex_Icc yL yR)
          | @insert a s' ha ih =>
            have h1 : (fun u => ∑ k ∈ insert a s', f k u) = fun u => f a u + ∑ k ∈ s', f k u := by
              funext u; exact Finset.sum_insert ha
            rw [h1]
            exact (hf a (Finset.mem_insert_self a s')).add
              (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
        have hconv_U : ConvexOn ℝ (Set.Icc yL yR) U := by
          have heq : Set.EqOn U (fun u => ∑ j ∈ Act, wStar j * pairKernelTrunc N (u - θ j)) (Set.Icc yL yR) :=
            fun u _ => hU_Act u
          have hconv_sum : ConvexOn ℝ (Set.Icc yL yR)
              (fun u => ∑ j ∈ Act, wStar j * pairKernelTrunc N (u - θ j)) := by
            refine hconv_finset_sum Act (fun j u => wStar j * pairKernelTrunc N (u - θ j)) fun j hj => ?_
            refine ConvexOn.smul (hwStar_mem.1 j) ?_
            unfold pairKernelTrunc
            refine ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 2)
              (hconv_finset_sum (Finset.range N)
                (fun m u => Real.exp (-(2 * (m : ℝ) + 1) * |u - θ j|) / (2 * (m : ℝ) + 1)) fun m _ => ?_)
            have hθ_out : θ j ≤ yL ∨ yR ≤ θ j := by
              by_cases h1 : θ j ≤ x
              · left; exact Finset.le_max' S_le (θ j) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem θ hj, h1⟩)
              · right; exact Finset.min'_le S_ge (θ j) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem θ hj, le_of_not_ge h1⟩)
            have hconv_exp_lin : ∀ (c d : ℝ), ConvexOn ℝ (Set.Icc yL yR) (fun u => Real.exp (c * u + d)) := by
              intro c d
              refine ⟨convex_Icc yL yR, fun x _ y _ a b ha hb hab => ?_⟩
              dsimp only
              have hlin : c * (a • x + b • y) + d = a • (c * x + d) + b • (c * y + d) := by
                simp only [smul_eq_mul]; linear_combination -d * hab
              rw [hlin]
              exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
            have hconv_exp : ConvexOn ℝ (Set.Icc yL yR)
                (fun u => Real.exp (-(2 * (m : ℝ) + 1) * |u - θ j|)) := by
              rcases hθ_out with hle | hge
              · refine (hconv_exp_lin (-(2 * (m : ℝ) + 1)) ((2 * (m : ℝ) + 1) * θ j)).congr ?_
                intro u hu
                dsimp only
                rw [abs_of_nonneg (by linarith [hu.1])]
                congr 1; ring
              · refine (hconv_exp_lin (2 * (m : ℝ) + 1) (-(2 * (m : ℝ) + 1) * θ j)).congr ?_
                intro u hu
                dsimp only
                rw [abs_of_nonpos (by linarith [hu.2])]
                congr 1; ring
            have hdiv : (fun u => Real.exp (-(2 * (m : ℝ) + 1) * |u - θ j|) / (2 * (m : ℝ) + 1)) =
                fun u => ((2 * (m : ℝ) + 1)⁻¹) • Real.exp (-(2 * (m : ℝ) + 1) * |u - θ j|) := by
              ext u; simp [div_eq_inv_mul]
            rw [hdiv]
            exact hconv_exp.smul (by positivity)
          exact hconv_sum.congr (fun u hu => (heq hu).symm)
        by_cases hLR : yL = yR
        · have hx_eq : x = yL := le_antisymm (hLR ▸ hx_le_yR) hyL_le
          rw [hx_eq, hU_on_SAct yL hyL_mem]
        · have hyLR : yL < yR := lt_of_le_of_ne (le_trans hyL_le hx_le_yR) hLR
          let t : ℝ := (x - yL) / (yR - yL)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyL_le) (sub_nonneg.mpr (le_of_lt hyLR))
          have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hyLR)).mpr (by linarith))
          have hx_comb : (1 - t) • yL + t • yR = x := by
            simp only [smul_eq_mul, t]
            field_simp [ne_of_gt (sub_pos.mpr hyLR)]
            ring
          have hcvx := hconv_U.2 ⟨le_rfl, le_of_lt hyLR⟩ ⟨le_of_lt hyLR, le_rfl⟩ ht1 ht0 (by ring)
          rw [hx_comb, hU_on_SAct yL hyL_mem, hU_on_SAct yR hyR_mem] at hcvx
          have hlin : (1 - t) * IStar + t * IStar = IStar := by ring
          simp only [smul_eq_mul] at hcvx
          linarith
  have htrunc_int : ∀ t : ℝ, Integrable (fun φ => pairKernelTrunc N (φ - t)) P.ν := fun t => by
    refine Integrable.of_bound ?_ (pairKernelTrunc N 0) ?_
    · unfold pairKernelTrunc
      exact (continuous_const.mul (continuous_finsetSum _ fun m _ =>
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).abs))).div_const _)).aestronglyMeasurable
    · filter_upwards with φ
      have hnn : 0 ≤ pairKernelTrunc N (φ - t) := by
        unfold pairKernelTrunc
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ =>
          div_nonneg (le_of_lt (Real.exp_pos _)) (by positivity))
      rw [Real.norm_of_nonneg hnn]
      unfold pairKernelTrunc
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum; intro m _
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [abs_zero, mul_zero, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (φ - t)])
  have hU_int : Integrable U P.ν :=
    integrable_finsetSum _ fun j _ => (htrunc_int (θ j)).const_mul (wStar j)
  have hint_U_le : ∫ φ, U φ ∂P.ν ≤ IStar := by
    have h1 := integral_mono hU_int (integrable_const IStar) hU_le_all
    simpa [integral_const, measureReal_def, measure_univ] using h1
  have hint_U_ge : I_low - P.C_tail / Real.sqrt (N : ℝ) ≤ ∫ φ, U φ ∂P.ν := by
    have hswap : ∫ φ, U φ ∂P.ν = ∑ j : Fin S, wStar j * ∫ φ, pairKernelTrunc N (θ j - φ) ∂P.ν := by
      simp only [U]
      rw [integral_finsetSum _ fun j _ => (htrunc_int (θ j)).const_mul (wStar j)]
      apply Finset.sum_congr rfl; intro j _
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with φ
      unfold pairKernelTrunc; rw [abs_sub_comm]
    rw [hswap]
    have hterm_ge : ∀ j : Fin S,
        wStar j * (I_low - P.C_tail / Real.sqrt (N : ℝ)) ≤
          wStar j * ∫ φ, pairKernelTrunc N (θ j - φ) ∂P.ν := by
      intro j
      apply mul_le_mul_of_nonneg_left _ (hwStar_mem.1 j)
      have htail := P.tail_bound N hN (θ j) (hθ j)
      have htrunc_symm : Integrable (fun φ => pairKernelTrunc N (θ j - φ)) P.ν := by
        refine (htrunc_int (θ j)).congr (Filter.Eventually.of_forall fun φ => ?_)
        dsimp only; unfold pairKernelTrunc; rw [abs_sub_comm]
      rw [integral_sub (P.integrable_kernel (θ j) (hθ j)) htrunc_symm] at htail
      linarith [P.potential_lower (θ j) (hθ j)]
    calc
      I_low - P.C_tail / Real.sqrt (N : ℝ)
        = (∑ j : Fin S, wStar j) * (I_low - P.C_tail / Real.sqrt (N : ℝ)) := by rw [hwStar_mem.2, one_mul]
      _ = ∑ j : Fin S, wStar j * (I_low - P.C_tail / Real.sqrt (N : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin S, wStar j * ∫ φ, pairKernelTrunc N (θ j - φ) ∂P.ν := Finset.sum_le_sum fun j _ => hterm_ge j
  linarith [hQ_unif_ge, hint_U_le, hint_U_ge]

private lemma tanh_mul_ge {lam x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hx : 0 ≤ x) :
    lam * Real.tanh x ≤ Real.tanh (lam * x) := by
  let g : ℝ → ℝ := fun u => Real.tanh (lam * u) - lam * Real.tanh u
  have hderiv : ∀ u ≥ 0, HasDerivAt g (lam * ((Real.cosh (lam * u)) ^ 2)⁻¹ - lam * ((Real.cosh u) ^ 2)⁻¹) u := by
    intro u _
    have hdt : ∀ v : ℝ, HasDerivAt Real.tanh ((Real.cosh v) ^ 2)⁻¹ v := fun v => by
      have heq : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
      rw [heq]
      have hc : Real.cosh v ≠ 0 := ne_of_gt (Real.cosh_pos v)
      have h := (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) hc
      convert h using 1
      have hsc := Real.cosh_sq_sub_sinh_sq v
      field_simp [hc]
      nlinarith
    have h1 : HasDerivAt (fun u => Real.tanh (lam * u)) (((Real.cosh (lam * u)) ^ 2)⁻¹ * lam) u := by
      have hmul : HasDerivAt (fun x : ℝ => lam * x) lam u := by
        simpa using (hasDerivAt_id u).const_mul lam
      exact (hdt (lam * u)).comp u hmul
    have h2 : HasDerivAt (fun u => lam * Real.tanh u) (lam * ((Real.cosh u) ^ 2)⁻¹) u :=
      (hdt u).const_mul lam
    convert h1.fun_sub h2 using 1
    ring
  have hnn : ∀ u ≥ 0, 0 ≤ lam * ((Real.cosh (lam * u)) ^ 2)⁻¹ - lam * ((Real.cosh u) ^ 2)⁻¹ := by
    intro u hu
    have hle : lam * u ≤ u := by nlinarith
    have hcosh_le : Real.cosh (lam * u) ≤ Real.cosh u := by
      have hsub : Real.cosh u - Real.cosh (lam * u) =
          2 * Real.sinh ((u + lam * u) / 2) * Real.sinh ((u - lam * u) / 2) := by
        rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
        have h1 : Real.exp ((u + lam * u) / 2) * Real.exp ((u - lam * u) / 2) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp ((u + lam * u) / 2) * Real.exp (-((u - lam * u) / 2)) = Real.exp (lam * u) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-((u + lam * u) / 2)) * Real.exp ((u - lam * u) / 2) = Real.exp (-(lam * u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h4 : Real.exp (-((u + lam * u) / 2)) * Real.exp (-((u - lam * u) / 2)) = Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [h1, h2, h3, h4]
      have hs1 : 0 ≤ Real.sinh ((u + lam * u) / 2) := by
        rw [Real.sinh_eq]
        have := Real.exp_le_exp.mpr (by linarith [mul_nonneg (le_of_lt hlam0) hu] :
          -((u + lam * u) / 2) ≤ (u + lam * u) / 2)
        linarith
      have hs2 : 0 ≤ Real.sinh ((u - lam * u) / 2) := by
        rw [Real.sinh_eq]
        have := Real.exp_le_exp.mpr (by linarith : -((u - lam * u) / 2) ≤ (u - lam * u) / 2)
        linarith
      nlinarith
    have hsq : (Real.cosh (lam * u)) ^ 2 ≤ (Real.cosh u) ^ 2 := by
      nlinarith [Real.cosh_pos (lam * u), Real.cosh_pos u]
    have hinv : ((Real.cosh u) ^ 2)⁻¹ ≤ ((Real.cosh (lam * u)) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos (Real.cosh_pos _)) hsq
    nlinarith
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hderiv u (interior_subset hu)).deriv]; exact hnn u (interior_subset hu))
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, mul_zero, Real.tanh_zero, sub_zero] at h0
  linarith

private lemma pairKernel_scale_le {lam t : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ht : t ≠ 0) :
    pairKernel (lam * t) ≤ pairKernel t + Real.log (lam⁻¹) := by
  unfold pairKernel cothHalfAbs
  have h1 : |lam * t| / 2 = lam * (|t| / 2) := by
    rw [abs_mul, abs_of_pos hlam0]; ring
  rw [h1]
  have hx : 0 < |t| / 2 := div_pos (abs_pos.mpr ht) (by norm_num)
  have htanh := tanh_mul_ge hlam0 hlam1 (le_of_lt hx)
  have htanh_pos : 0 < Real.tanh (|t| / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    apply div_pos _ (Real.cosh_pos _)
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(|t| / 2) < |t| / 2)]
  have hcoth_eq : ∀ u : ℝ, Real.cosh u / Real.sinh u = (Real.tanh u)⁻¹ := fun u => by
    rw [Real.tanh_eq_sinh_div_cosh, inv_div]
  rw [hcoth_eq, hcoth_eq]
  have hle : (Real.tanh (lam * (|t| / 2)))⁻¹ ≤ (lam * Real.tanh (|t| / 2))⁻¹ :=
    inv_anti₀ (mul_pos hlam0 htanh_pos) htanh
  rw [mul_inv, mul_comm lam⁻¹] at hle
  calc
    Real.log (Real.tanh (lam * (|t| / 2)))⁻¹
      ≤ Real.log ((Real.tanh (|t| / 2))⁻¹ * lam⁻¹) :=
        Real.log_le_log (inv_pos.mpr (lt_of_lt_of_le (mul_pos hlam0 htanh_pos) htanh)) hle
    _ = Real.log (Real.tanh (|t| / 2))⁻¹ + Real.log lam⁻¹ :=
        Real.log_mul (ne_of_gt (inv_pos.mpr htanh_pos)) (ne_of_gt (inv_pos.mpr hlam0))

private lemma hypCoord_surj {a b θ : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ0 : 0 < θ) (hθL : θ < hypHalfSpan a b) :
    ∃ K : ℝ, 0 < K ∧ hypCoord a b K = θ := by
  set E := Real.exp (2 * θ)
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (by linarith)
  have hEba : E < b / a := by
    have h2L : 2 * hypHalfSpan a b = Real.log (b / a) := by unfold hypHalfSpan; ring
    have hlt : 2 * θ < Real.log (b / a) := by linarith
    have := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log (div_pos (lt_trans ha hab) ha)] at this
  let K : ℝ := (b - a * E) / (E - 1)
  have hKpos : 0 < K := by
    apply div_pos _ (sub_pos.mpr hE1)
    have : a * E < b := by rwa [lt_div_iff₀ ha, mul_comm] at hEba
    linarith
  refine ⟨K, hKpos, ?_⟩
  unfold hypCoord
  have hfrac : (K + b) / (K + a) = E := by
    have hKa : K + a ≠ 0 := ne_of_gt (by linarith)
    have hE1ne : E - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hE1)
    have hnum : K + b = E * (K + a) := by
      simp only [K]
      field_simp [hE1ne]
      ring
    rw [hnum, mul_div_cancel_right₀ E hKa]
  rw [hfrac, Real.log_exp]
  ring

private lemma pairKernelTrunc_zero_le (N : ℕ) (hN : 1 ≤ N) :
    pairKernelTrunc N 0 ≤ 2 * (1 + Real.log (2 * (N : ℝ))) := by
  unfold pairKernelTrunc
  simp only [abs_zero, mul_zero, Real.exp_zero, one_div]
  have hsum : ∑ j ∈ Finset.range N, ((2 * (j : ℝ) + 1))⁻¹ ≤ 1 + Real.log (2 * (N : ℝ)) := by
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
          inv_one, Nat.cast_one, mul_one, le_add_iff_nonneg_right]
        exact Real.log_nonneg (by norm_num)
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_range_succ]
        have hih := ih hm1
        have hstep : ((2 * (m : ℝ) + 1))⁻¹ ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ)) - Real.log (2 * (m : ℝ)) := by
          have hmpos : (0 : ℝ) < m := by positivity
          have hlog : Real.log (2 * ((m + 1 : ℕ) : ℝ)) - Real.log (2 * (m : ℝ)) =
              Real.log (1 + (m : ℝ)⁻¹) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; push_cast; field_simp [ne_of_gt hmpos]
          rw [hlog]
          have hineq : (m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹) ≤ Real.log (1 + (m : ℝ)⁻¹) := by
            have h1 := Real.add_one_le_exp (-((m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹)))
            have h2 : 1 - (m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹) = (1 + (m : ℝ)⁻¹)⁻¹ := by
              field_simp [ne_of_gt hmpos]; ring
            have h3 : (1 + (m : ℝ)⁻¹)⁻¹ ≤ Real.exp (-((m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹))) := by linarith
            have h4 := Real.log_le_log (by positivity) h3
            rw [Real.log_inv, Real.log_exp] at h4
            linarith
          have hcmp : ((2 * (m : ℝ) + 1))⁻¹ ≤ (m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹) := by
            have hsimp : (m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹) = ((m : ℝ) + 1)⁻¹ := by
              field_simp [ne_of_gt hmpos]
            rw [hsimp]
            exact inv_anti₀ (by positivity) (by linarith)
          exact le_trans hcmp hineq
        linarith
  linarith

private lemma hypRange_ge_linear {L θ : ℝ} (_hL : 0 < L) (hθ0 : 0 < θ) (hθL : θ < L) :
    2 * θ * (L - θ) / Real.sinh L ≤ hypRange L θ := by
  unfold hypRange
  have hsinhL : 0 < Real.sinh L := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -L < L)]
  have hge : ∀ u ≥ 0, u ≤ Real.sinh u := fun u hu => by
    let g : ℝ → ℝ := fun x => Real.sinh x - x
    have hderiv : ∀ x, HasDerivAt g (Real.cosh x - 1) x := fun x =>
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x _ => by rw [(hderiv x).deriv]; linarith [Real.one_le_cosh x])
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    simp only [g, Real.sinh_zero, sub_zero] at this
    linarith
  have h1 := hge θ (le_of_lt hθ0)
  have h2 := hge (L - θ) (by linarith)
  apply div_le_div_of_nonneg_right _ (le_of_lt hsinhL)
  nlinarith

set_option maxHeartbeats 600000 in
/-- Target 06 (Theorem 3.1(3), Eqs. (8), (12)): Exact elliptic capacity rate `I(2) = π`,
strict bound `I(ρ) > π^2 / ln(16 ρ)` for every `ρ > 1`, positive-definiteness of the
exponential kernel `e^{-α|x_i - x_j|}`, and simultaneous sharp fixed-`ρ` volume and
cube-radius asymptotics from a two-sided potential measure. -/
theorem t06_elliptic_capacity_rate_and_asymptotics :
    ellipticRate 2 = Real.pi ∧
    (∀ ρ : ℝ, 1 < ρ → Real.pi ^ 2 / Real.log (16 * ρ) < ellipticRate ρ) ∧
    (∀ (n : ℕ) (α : ℝ) (x c : Fin n → ℝ), 0 < α →
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.exp (-α * |x i - x j|)) ∧
    (∀ (a b I_low I_high : ℝ), 0 < a → a < b → 0 < I_low →
      PotentialBounds (hypHalfSpan a b) I_low I_high →
      ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ), 1 ≤ S →
        (∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
          Real.log (monodVol a b K) ≤
            -(1 / 2 : ℝ) * I_low * (S : ℝ) ^ 2 + C * (S : ℝ) * Real.log ((S : ℝ) + 1) ∧
          Real.log ((boxWeightSum a b K)⁻¹) ≤
            -I_low * (S : ℝ) + C * Real.log ((S : ℝ) + 1)) ∧
        (∃ (K : Fin S → ℝ), (∀ i, 0 < K i) ∧ StrictMono K ∧
          -(1 / 2 : ℝ) * I_high * (S : ℝ) ^ 2 - C * (S : ℝ) * Real.log ((S : ℝ) + 1) ≤
            Real.log (monodVol a b K) ∧
          -I_high * (S : ℝ) - C * Real.log ((S : ℝ) + 1) ≤
            Real.log ((boxWeightSum a b K)⁻¹))) := by
  refine ⟨ellipticRate_two, fun _ hρ => ellipticRate_gt_bound hρ,
    fun _ _ x c hα => exp_abs_psd hα x c, ?_⟩
  intro a b I_low I_high ha hab hIlow P
  set L := hypHalfSpan a b
  have hL : 0 < L := hypHalfSpan_pos ha hab
  have : IsProbabilityMeasure P.ν := P.prob
  have hae : ∀ᵐ φ ∂P.ν, φ ∈ Set.Icc 0 L := by rw [ae_iff]; exact P.support_Icc
  have hIlo_le_hi : I_low ≤ I_high :=
    le_trans (P.potential_lower 0 ⟨le_rfl, le_of_lt hL⟩) (P.potential_upper 0 ⟨le_rfl, le_of_lt hL⟩)
  have hIhi_pos : 0 < I_high := lt_of_lt_of_le hIlow hIlo_le_hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsinhL_pos : 0 < Real.sinh L := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -L < L)]
  set c_geo : ℝ := L ^ 2 / (4 * Real.sinh L)
  have hc_geo_pos : 0 < c_geo := by positivity
  set C_up : ℝ := (P.C_tail + 10) / Real.log 2 + 10
  set C_lo : ℝ := (|Real.log c_geo| + 2 * I_high + 10) / Real.log 2 + 10
  set C : ℝ := max C_up C_lo
  have hC_up_pos : 0 < C_up := by
    have : 0 < P.C_tail := P.C_tail_pos
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_up_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun S hS => ⟨?_, ?_⟩⟩
  · -- Part (a): Upper bounds on log(monodVol) and log(boxWeightSum⁻¹) for all injective positive K
    intro K hK hinj
    let θ : Fin S → ℝ := fun i => hypCoord a b (K i)
    have hθ_mem : ∀ i, θ i ∈ Set.Icc 0 L := fun i =>
      let h := hypCoord_mem_Ioo ha hab (hK i)
      ⟨le_of_lt h.1, le_of_lt h.2⟩
    have hS1_real : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hlogS1_ge : Real.log 2 ≤ Real.log ((S : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlogS1_pos : 0 < Real.log ((S : ℝ) + 1) := lt_of_lt_of_le hlog2_pos hlogS1_ge
    set N : ℕ := S * S
    have hN : 1 ≤ N := Nat.mul_pos hS hS
    have hdisc := pairKernelTrunc_discrete_lower hS hN hL P θ hθ_mem
    have hsqrtN : Real.sqrt (N : ℝ) = (S : ℝ) := by
      simp only [N, Nat.cast_mul]; exact Real.sqrt_mul_self (Nat.cast_nonneg S)
    rw [hsqrtN] at hdisc
    have hdiag_split :
        ∑ i : Fin S, ∑ k : Fin S, pairKernelTrunc N (θ i - θ k) ≤
          2 * (∑ i : Fin S, ∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernel (θ i - θ k)) +
            (S : ℝ) * pairKernelTrunc N 0 := by
      have hsymm : ∀ i k : Fin S, pairKernel (θ k - θ i) = pairKernel (θ i - θ k) := fun i k => by
        unfold pairKernel cothHalfAbs; rw [abs_sub_comm]
      have hlt_eq : ∑ i : Fin S, ∑ k ∈ Finset.univ.filter (fun k => k < i), pairKernel (θ i - θ k) =
          ∑ i : Fin S, ∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernel (θ i - θ k) := by
        calc
          ∑ i : Fin S, ∑ k ∈ Finset.univ.filter (fun k => k < i), pairKernel (θ i - θ k)
            = ∑ i : Fin S, ∑ k : Fin S, if k < i then pairKernel (θ i - θ k) else 0 := by
                simp_rw [Finset.sum_filter]
          _ = ∑ k : Fin S, ∑ i : Fin S, if k < i then pairKernel (θ k - θ i) else 0 := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro i _
                split_ifs <;> simp [hsymm]
          _ = ∑ k : Fin S, ∑ i ∈ Finset.univ.filter (fun i => k < i), pairKernel (θ k - θ i) := by
                simp_rw [Finset.sum_filter]
      have hsplit_i : ∀ i : Fin S,
          ∑ k : Fin S, pairKernelTrunc N (θ i - θ k) ≤
            (∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernel (θ i - θ k)) +
            (∑ k ∈ Finset.univ.filter (fun k => k < i), pairKernel (θ i - θ k)) +
            pairKernelTrunc N 0 := by
        intro i
        have hdecomp : ∑ k : Fin S, pairKernelTrunc N (θ i - θ k) =
            (∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernelTrunc N (θ i - θ k)) +
            (∑ k ∈ Finset.univ.filter (fun k => k < i), pairKernelTrunc N (θ i - θ k)) +
            pairKernelTrunc N 0 := by
          have h1 : ∑ k : Fin S, pairKernelTrunc N (θ i - θ k) =
              ∑ k : Fin S, ((if i < k then pairKernelTrunc N (θ i - θ k) else 0) +
                (if k < i then pairKernelTrunc N (θ i - θ k) else 0) +
                (if k = i then pairKernelTrunc N 0 else 0)) := by
            apply Finset.sum_congr rfl; intro k _
            rcases lt_trichotomy i k with hlt | rfl | hgt
            · simp [hlt, not_lt.mpr (le_of_lt hlt), ne_of_gt hlt]
            · simp
            · simp [hgt, not_lt.mpr (le_of_lt hgt), ne_of_lt hgt]
          rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
            ← Finset.sum_filter]
          simp
        rw [hdecomp]
        have hne_θ : ∀ k : Fin S, k ≠ i → θ i - θ k ≠ 0 := by
          intro k hki h0
          have hKne : K i ≠ K k := fun h => hki (hinj h).symm
          rcases lt_or_gt_of_ne hKne with hlt | hgt
          · exact ne_of_gt (hypCoord_strictAnti ha hab (hK i) (hK k) hlt) (sub_eq_zero.mp h0)
          · exact ne_of_lt (hypCoord_strictAnti ha hab (hK k) (hK i) hgt) (sub_eq_zero.mp h0)
        have hle1 : ∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernelTrunc N (θ i - θ k) ≤
            ∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernel (θ i - θ k) :=
          Finset.sum_le_sum fun k hk => pairKernel_ge_trunc (hne_θ k (ne_of_gt (Finset.mem_filter.mp hk).2))
        have hle2 : ∑ k ∈ Finset.univ.filter (fun k => k < i), pairKernelTrunc N (θ i - θ k) ≤
            ∑ k ∈ Finset.univ.filter (fun k => k < i), pairKernel (θ i - θ k) :=
          Finset.sum_le_sum fun k hk => pairKernel_ge_trunc (hne_θ k (ne_of_lt (Finset.mem_filter.mp hk).2))
        linarith
      have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsplit_i i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at htot
      linarith [htot, hlt_eq]
    have hGN0 : pairKernelTrunc N 0 ≤ 2 + 6 * Real.log ((S : ℝ) + 1) := by
      have h1 := pairKernelTrunc_zero_le N hN
      have h2 : Real.log (2 * (N : ℝ)) ≤ 3 * Real.log ((S : ℝ) + 1) := by
        have hle : 2 * (N : ℝ) ≤ ((S : ℝ) + 1) ^ 3 := by
          simp only [N, Nat.cast_mul]
          have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
          nlinarith
        calc
          Real.log (2 * (N : ℝ)) ≤ Real.log (((S : ℝ) + 1) ^ 3) :=
            Real.log_le_log (by positivity) hle
          _ = 3 * Real.log ((S : ℝ) + 1) := by rw [Real.log_pow]; push_cast; ring
      linarith
    set E_pair := ∑ i : Fin S, ∑ k ∈ Finset.univ.filter (fun k => i < k), pairKernel (θ i - θ k)
    have hE_lower : (1 / 2 : ℝ) * I_low * (S : ℝ) ^ 2 - (C / 2) * (S : ℝ) * Real.log ((S : ℝ) + 1) ≤ E_pair := by
      have hS_pos : (0 : ℝ) < S := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdisc (sq_nonneg (S : ℝ))
      have hsimp : (S : ℝ) ^ 2 * ((1 / (S : ℝ) ^ 2) * ∑ i, ∑ k, pairKernelTrunc N (θ i - θ k)) =
          ∑ i, ∑ k, pairKernelTrunc N (θ i - θ k) := by
        field_simp [ne_of_gt hS_pos]
      rw [hsimp] at hmul
      have hS2 : (S : ℝ) ^ 2 * (I_low - P.C_tail / (S : ℝ)) = I_low * (S : ℝ) ^ 2 - P.C_tail * (S : ℝ) := by
        field_simp [ne_of_gt hS_pos]
      rw [hS2] at hmul
      have herr : P.C_tail + (2 + 6 * Real.log ((S : ℝ) + 1)) ≤ C * Real.log ((S : ℝ) + 1) := by
        have hC_ge : C_up ≤ C := le_max_left _ _
        have h1 : (P.C_tail + 10) ≤ ((P.C_tail + 10) / Real.log 2) * Real.log ((S : ℝ) + 1) := by
          have hP10 : 0 < P.C_tail + 10 := by linarith [P.C_tail_pos]
          calc
            P.C_tail + 10 = ((P.C_tail + 10) / Real.log 2) * Real.log 2 := by
              field_simp [ne_of_gt hlog2_pos]
            _ ≤ ((P.C_tail + 10) / Real.log 2) * Real.log ((S : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hlogS1_ge (le_of_lt (div_pos hP10 hlog2_pos))
        have h2 : C_up * Real.log ((S : ℝ) + 1) =
            ((P.C_tail + 10) / Real.log 2) * Real.log ((S : ℝ) + 1) + 10 * Real.log ((S : ℝ) + 1) := by
          simp only [C_up]; ring
        have h3 : C_up * Real.log ((S : ℝ) + 1) ≤ C * Real.log ((S : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hC_ge (le_of_lt hlogS1_pos)
        linarith [h1, h2, h3, P.C_tail_pos]
      have hmul_S := mul_le_mul_of_nonneg_left herr (le_of_lt hS_pos)
      nlinarith [hmul, hdiag_split, hGN0, hmul_S]
    have hW_pos : 0 < hypVandermonde a b K := by
      unfold hypVandermonde
      apply mul_pos (Finset.prod_pos fun i _ => monodRange_pos ha hab (hK i))
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      have hKne : K i ≠ K j := fun h => hij (hinj h)
      have hθne : θ i - θ j ≠ 0 := by
        intro h0
        rcases lt_or_gt_of_ne hKne with hlt | hgt
        · exact ne_of_gt (hypCoord_strictAnti ha hab (hK i) (hK j) hlt) (sub_eq_zero.mp h0)
        · exact ne_of_lt (hypCoord_strictAnti ha hab (hK j) (hK i) hgt) (sub_eq_zero.mp h0)
      exact tanhHalfAbs_pos hθne
    have hsand := t05_volume_sandwich_and_pfaffian_identity.1 S hS a b ha hab K hK
    have hvol_pos : 0 < monodVol a b K := lt_of_lt_of_le (div_pos hW_pos (by positivity)) hsand.1
    have hlog_W : Real.log (hypVandermonde a b K) ≤ -E_pair := by
      unfold hypVandermonde
      have hprod_d_pos : 0 < ∏ i : Fin S, monodRange a b (K i) :=
        Finset.prod_pos fun i _ => monodRange_pos ha hab (hK i)
      have hprod_d_le1 : ∏ i : Fin S, monodRange a b (K i) ≤ 1 := by
        have hstep : ∀ s : Finset (Fin S), ∏ i ∈ s, monodRange a b (K i) ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s' hi ih =>
            rw [Finset.prod_insert hi]
            have hd_pos : 0 ≤ monodRange a b (K i) := le_of_lt (monodRange_pos ha hab (hK i))
            have hd_le1 : monodRange a b (K i) ≤ 1 := by
              unfold monodRange
              have h1 : monod (K i) b < 1 := monod_lt_one (hK i) (le_of_lt (lt_trans ha hab))
              have h2 : 0 < monod (K i) a := monod_pos (hK i) ha
              linarith
            have hprod_nn : 0 ≤ ∏ j ∈ s', monodRange a b (K j) :=
              Finset.prod_nonneg fun j _ => le_of_lt (monodRange_pos ha hab (hK j))
            nlinarith
        exact hstep Finset.univ
      have hprod_t_eq :
          ∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j => i < j), tanhHalfAbs (θ i - θ j) =
            Real.exp (-E_pair) := by
        simp only [E_pair]
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        apply Finset.prod_congr rfl; intro i _
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        apply Finset.prod_congr rfl; intro j hj
        have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        have hKne : K i ≠ K j := fun h => hij (hinj h)
        have hθne : θ i - θ j ≠ 0 := by
          intro h0
          rcases lt_or_gt_of_ne hKne with hlt | hgt
          · exact ne_of_gt (hypCoord_strictAnti ha hab (hK i) (hK j) hlt) (sub_eq_zero.mp h0)
          · exact ne_of_lt (hypCoord_strictAnti ha hab (hK j) (hK i) hgt) (sub_eq_zero.mp h0)
        unfold pairKernel
        rw [Real.exp_neg, Real.exp_log (cothHalfAbs_pos hθne)]
        have hmul := cothHalfAbs_mul_tanhHalfAbs hθne
        have hc_ne : cothHalfAbs (θ i - θ j) ≠ 0 := ne_of_gt (cothHalfAbs_pos hθne)
        field_simp [hc_ne]
        linarith
      rw [Real.log_mul (ne_of_gt hprod_d_pos) (by rw [hprod_t_eq]; exact ne_of_gt (Real.exp_pos _)),
        hprod_t_eq, Real.log_exp]
      linarith [Real.log_nonpos (le_of_lt hprod_d_pos) hprod_d_le1]
    constructor
    · calc
        Real.log (monodVol a b K) ≤ Real.log (hypVandermonde a b K) :=
          Real.log_le_log hvol_pos hsand.2
        _ ≤ -E_pair := hlog_W
        _ ≤ -(1 / 2 : ℝ) * I_low * (S : ℝ) ^ 2 + (C / 2) * (S : ℝ) * Real.log ((S : ℝ) + 1) := by
            linarith [hE_lower]
        _ ≤ -(1 / 2 : ℝ) * I_low * (S : ℝ) ^ 2 + C * (S : ℝ) * Real.log ((S : ℝ) + 1) := by
            have hnn : 0 ≤ (C / 2) * (S : ℝ) * Real.log ((S : ℝ) + 1) := by positivity
            linarith
    · have hCsum_pos : 0 < boxWeightSum a b K := boxWeightSum_pos hS ha hab hK hinj
      have hlog_AMGM : (1 / (S : ℝ)) * ∑ i : Fin S, Real.log (boxWeight a b K i) ≤
          Real.log (boxWeightSum a b K) := by
        have hS_pos : (0 : ℝ) < S := by positivity
        have hle_sum : ∑ i : Fin S, (1 / (S : ℝ)) * Real.log (boxWeight a b K i) ≤
            Real.log (∑ i : Fin S, (1 / (S : ℝ)) * boxWeight a b K i) := by
          have := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (S : ℝ))
            (fun i => boxWeight a b K i) (fun _ _ => by positivity)
            (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hS_pos)])
            (fun i _ => le_of_lt (boxWeight_pos ha hab hK hinj i))
          have hpos_L : 0 < ∏ i : Fin S, boxWeight a b K i ^ (1 / (S : ℝ)) :=
            Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (boxWeight_pos ha hab hK hinj i) _
          have hlog := Real.log_le_log hpos_L this
          rw [Real.log_prod fun i _ => ne_of_gt (Real.rpow_pos_of_pos (boxWeight_pos ha hab hK hinj i) _)] at hlog
          simpa only [Real.log_rpow (boxWeight_pos ha hab hK hinj _)] using hlog
        have hsum_eq : ∑ i : Fin S, (1 / (S : ℝ)) * boxWeight a b K i = boxWeightSum a b K / (S : ℝ) := by
          rw [← Finset.mul_sum]; unfold boxWeightSum; ring
        have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
        have hdiv_le : boxWeightSum a b K / (S : ℝ) ≤ boxWeightSum a b K :=
          div_le_self (le_of_lt hCsum_pos) hS1
        have hlog_le : Real.log (boxWeightSum a b K / (S : ℝ)) ≤ Real.log (boxWeightSum a b K) :=
          Real.log_le_log (div_pos hCsum_pos hS_pos) hdiv_le
        rw [← Finset.mul_sum] at hle_sum
        rw [hsum_eq] at hle_sum
        exact le_trans hle_sum hlog_le
      have hsum_logA : 2 * E_pair ≤ ∑ i : Fin S, Real.log (boxWeight a b K i) := by
        have hlogA_i : ∀ i : Fin S,
            ∑ j ∈ Finset.univ.erase i, pairKernel (θ i - θ j) ≤ Real.log (boxWeight a b K i) := by
          intro i
          unfold boxWeight hypBoxWeight
          rw [← monodRange_eq_hypRange ha hab (hK i)]
          have hd_pos : 0 < monodRange a b (K i) := monodRange_pos ha hab (hK i)
          have hd_le1 : monodRange a b (K i) ≤ 1 := by
            unfold monodRange
            linarith [monod_lt_one (hK i) (le_of_lt (lt_trans ha hab)), monod_pos (hK i) ha]
          have h2d_ge1 : 1 ≤ 2 / monodRange a b (K i) := by
            rw [one_le_div hd_pos]; linarith
          have hne_coth : ∀ j ∈ Finset.univ.erase i, cothHalfAbs (θ i - θ j) ≠ 0 := by
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hKne : K i ≠ K j := fun h => hji (hinj h.symm)
            have hθne : θ i - θ j ≠ 0 := by
              intro h0
              rcases lt_or_gt_of_ne hKne with hlt | hgt
              · exact ne_of_gt (hypCoord_strictAnti ha hab (hK i) (hK j) hlt) (sub_eq_zero.mp h0)
              · exact ne_of_lt (hypCoord_strictAnti ha hab (hK j) (hK i) hgt) (sub_eq_zero.mp h0)
            exact ne_of_gt (cothHalfAbs_pos hθne)
          have hprod_ne : ∏ j ∈ Finset.univ.erase i, cothHalfAbs (θ i - θ j) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr hne_coth
          rw [Real.log_mul (by positivity) hprod_ne, Real.log_prod hne_coth]
          have hlog2d : 0 ≤ Real.log (2 / monodRange a b (K i)) := Real.log_nonneg h2d_ge1
          unfold pairKernel
          linarith
        have hsum_erase : ∑ i : Fin S, ∑ j ∈ Finset.univ.erase i, pairKernel (θ i - θ j) = 2 * E_pair := by
          have hsymm : ∀ i j : Fin S, pairKernel (θ j - θ i) = pairKernel (θ i - θ j) := fun i j => by
            unfold pairKernel cothHalfAbs; rw [abs_sub_comm]
          have hsplit : ∀ i : Fin S,
              ∑ j ∈ Finset.univ.erase i, pairKernel (θ i - θ j) =
                (∑ j ∈ Finset.univ.filter (fun j => i < j), pairKernel (θ i - θ j)) +
                (∑ j ∈ Finset.univ.filter (fun j => j < i), pairKernel (θ i - θ j)) := by
            intro i
            have h1 : Finset.univ.erase i =
                Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
              ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                Finset.mem_filter, true_and]
              exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
            have hdisj : Disjoint (Finset.univ.filter (fun j : Fin S => i < j))
                (Finset.univ.filter (fun j : Fin S => j < i)) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [h1, Finset.sum_union hdisj]
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hlt_eq : ∑ i : Fin S, ∑ j ∈ Finset.univ.filter (fun j => j < i), pairKernel (θ i - θ j) = E_pair := by
            simp only [E_pair]
            calc
              ∑ i : Fin S, ∑ j ∈ Finset.univ.filter (fun j => j < i), pairKernel (θ i - θ j)
                = ∑ i : Fin S, ∑ j : Fin S, if j < i then pairKernel (θ i - θ j) else 0 := by
                    simp_rw [Finset.sum_filter]
              _ = ∑ j : Fin S, ∑ i : Fin S, if j < i then pairKernel (θ j - θ i) else 0 := by
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro j _
                    apply Finset.sum_congr rfl; intro i _
                    split_ifs <;> simp [hsymm]
              _ = ∑ j : Fin S, ∑ i ∈ Finset.univ.filter (fun i => j < i), pairKernel (θ j - θ i) := by
                    simp_rw [Finset.sum_filter]
          rw [hlt_eq]; change E_pair + E_pair = 2 * E_pair; ring
        calc
          2 * E_pair = ∑ i : Fin S, ∑ j ∈ Finset.univ.erase i, pairKernel (θ i - θ j) := hsum_erase.symm
          _ ≤ ∑ i : Fin S, Real.log (boxWeight a b K i) := Finset.sum_le_sum fun i _ => hlogA_i i
      rw [Real.log_inv]
      have hS_pos : (0 : ℝ) < S := by positivity
      have hdiv_E : I_low * (S : ℝ) - C * Real.log ((S : ℝ) + 1) ≤ (1 / (S : ℝ)) * (2 * E_pair) := by
        have h1 := mul_le_mul_of_nonneg_left hE_lower (show (0 : ℝ) ≤ 2 / (S : ℝ) by positivity)
        have hL1 : 2 / (S : ℝ) * ((1 / 2 : ℝ) * I_low * (S : ℝ) ^ 2 - (C / 2) * (S : ℝ) * Real.log ((S : ℝ) + 1)) =
            I_low * (S : ℝ) - C * Real.log ((S : ℝ) + 1) := by
          field_simp [ne_of_gt hS_pos]
        have hR1 : 2 / (S : ℝ) * E_pair = (1 / (S : ℝ)) * (2 * E_pair) := by ring
        rw [hL1, hR1] at h1
        exact h1
      have hdiv_log : (1 / (S : ℝ)) * (2 * E_pair) ≤ Real.log (boxWeightSum a b K) :=
        le_trans (mul_le_mul_of_nonneg_left hsum_logA (by positivity)) hlog_AMGM
      linarith
  · -- Part (b): Simultaneous matching Fekete lower bounds for ONE StrictMono K
    have hS1_real : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hlogS1_ge : Real.log 2 ≤ Real.log ((S : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlogS1_pos : 0 < Real.log ((S : ℝ) + 1) := lt_of_lt_of_le hlog2_pos hlogS1_ge
    by_cases hS1 : S = 1
    · subst hS1
      rcases hypCoord_surj ha hab (by linarith : 0 < L / 2) (by linarith : L / 2 < L) with ⟨k₀, hk₀, hθ₀⟩
      have hd0 : monodRange a b k₀ = hypRange L (L / 2) := by
        rw [monodRange_eq_hypRange ha hab hk₀, hθ₀]
      have hd0_ge : c_geo ≤ monodRange a b k₀ := by
        rw [hd0]
        have h1 := hypRange_ge_linear hL (by linarith : 0 < L / 2) (by linarith : L / 2 < L)
        have h2 : 2 * (L / 2) * (L - L / 2) / Real.sinh L = L ^ 2 / (2 * Real.sinh L) := by ring
        rw [h2] at h1
        have h3 : c_geo ≤ L ^ 2 / (2 * Real.sinh L) := by
          simp only [c_geo]
          exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
        exact le_trans h3 h1
      have hvol1 : monodVol a b (fun _ : Fin 1 => k₀) = monodRange a b k₀ := by
        have hsand := t05_volume_sandwich_and_pfaffian_identity.1 1 le_rfl a b ha hab (fun _ => k₀) (fun _ => hk₀)
        have hW1 : hypVandermonde a b (fun _ : Fin 1 => k₀) = monodRange a b k₀ := by
          unfold hypVandermonde
          have hempty : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
            ext j; simp [Subsingleton.elim j i]
          simp_rw [hempty, Finset.prod_empty]
          simp
        rw [hW1, Nat.factorial_one, Nat.cast_one, div_one] at hsand
        linarith
      have hbw1 : (boxWeightSum a b (fun _ : Fin 1 => k₀))⁻¹ = monodRange a b k₀ / 2 := by
        unfold boxWeightSum boxWeight hypBoxWeight
        rw [Fin.sum_univ_one, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
          Finset.prod_empty, mul_one, ← monodRange_eq_hypRange ha hab hk₀, inv_div]
      have hC_ge : C_lo ≤ C := le_max_right _ _
      have hC_log2 : |Real.log c_geo| + 2 * I_high + 10 ≤ C * Real.log ((1 : ℝ) + 1) := by
        have h1 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h1]
        have h2 : C_lo * Real.log 2 = |Real.log c_geo| + 2 * I_high + 10 + 10 * Real.log 2 := by
          simp only [C_lo]; field_simp [ne_of_gt hlog2_pos]
        have h3 : C_lo * Real.log 2 ≤ C * Real.log 2 := mul_le_mul_of_nonneg_right hC_ge (le_of_lt hlog2_pos)
        linarith
      have hlog2_lt : Real.log 2 < 2 := by
        have : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have := Real.log_lt_log (by norm_num) this
        rwa [Real.log_exp] at this
      refine ⟨fun _ => k₀, fun _ => hk₀, fun i j hij => by omega, ?_, ?_⟩
      · rw [hvol1]
        have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
        have hC_log2' : |Real.log c_geo| + 2 * I_high + 10 ≤ C * Real.log 2 := by
          simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hC_log2
        calc
          -(1 / 2 : ℝ) * I_high * ((1 : ℕ) : ℝ) ^ 2 - C * ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) + 1)
            = -(1 / 2 : ℝ) * I_high - C * Real.log 2 := by rw [h11]; norm_num
          _ ≤ -|Real.log c_geo| := by linarith [hC_log2', hIhi_pos]
          _ ≤ Real.log c_geo := neg_abs_le (Real.log c_geo)
          _ ≤ Real.log (monodRange a b k₀) := Real.log_le_log hc_geo_pos hd0_ge
      · rw [hbw1, Real.log_div (ne_of_gt (monodRange_pos ha hab hk₀)) (by norm_num)]
        have hlog_ge : Real.log c_geo ≤ Real.log (monodRange a b k₀) :=
          Real.log_le_log hc_geo_pos hd0_ge
        have habs := neg_abs_le (Real.log c_geo)
        simp only [Nat.cast_one, mul_one] at hC_log2 ⊢
        linarith
    · -- S ≥ 2: Fekete maximizer of Fobj(θ) = ∏_{i<j} tanh(|θ_i - θ_j|/2) on [η, L - η]^S
      have hS2 : 2 ≤ S := by omega
      have hS_pos : (0 : ℝ) < S := by positivity
      set η : ℝ := L / (4 * (S : ℝ))
      have hη_pos : 0 < η := by positivity
      have hη_lt : η < L - η := by
        simp only [η]
        have : (2 : ℝ) ≤ S := by exact_mod_cast hS2
        have h4S : 0 < 4 * (S : ℝ) := by positivity
        rw [lt_sub_iff_add_lt, ← two_mul, mul_div_assoc', div_lt_iff₀ h4S]
        nlinarith
      let Box : Set (Fin S → ℝ) := Set.pi Set.univ (fun _ : Fin S => Set.Icc η (L - η))
      have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
      let Fobj : (Fin S → ℝ) → ℝ := fun θ =>
        ∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j => i < j), tanhHalfAbs (θ i - θ j)
      have hFobj_cont : Continuous Fobj := by
        refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
        unfold tanhHalfAbs
        have harg : Continuous (fun θ : Fin S → ℝ => |θ i - θ j| / 2) :=
          (((continuous_apply i).sub (continuous_apply j)).abs).div_const 2
        exact (Real.continuous_sinh.comp harg).div (Real.continuous_cosh.comp harg)
          fun θ => ne_of_gt (Real.cosh_pos _)
      let θEq : Fin S → ℝ := fun i => η + ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ)) * (L - 2 * η)
      have hθEq_mem : θEq ∈ Box := by
        intro i _
        have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - 1 by omega)
        have hi_le : (i.val : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val ≤ S - 1 by omega)
        have hfrac0 : 0 ≤ (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) := by positivity
        have hfrac1 : (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hS1_pos).mpr hi_le
        constructor
        · simp only [θEq]; nlinarith
        · simp only [θEq]; nlinarith
      have hFobj_Eq_pos : 0 < Fobj θEq := by
        refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => tanhHalfAbs_pos ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - 1 by omega)
        have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
        have hne : θEq i < θEq j := by
          simp only [θEq]
          have h1 : (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) < (j.val : ℝ) / ((S - 1 : ℕ) : ℝ) :=
            div_lt_div_of_pos_right hlt hS1_pos
          nlinarith
        exact sub_ne_zero.mpr (ne_of_lt hne)
      rcases hBox_comp.exists_isMaxOn ⟨θEq, hθEq_mem⟩ hFobj_cont.continuousOn with
        ⟨θRaw, hθRaw_mem, hθRaw_max⟩
      have hFobj_pos : 0 < Fobj θRaw := lt_of_lt_of_le hFobj_Eq_pos (hθRaw_max hθEq_mem)
      have hθRaw_inj : Function.Injective θRaw := by
        intro i j hij
        by_contra hne
        have h0 : Fobj θRaw = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · apply Finset.prod_eq_zero (Finset.mem_univ i)
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            simp [hij, tanhHalfAbs]
          · apply Finset.prod_eq_zero (Finset.mem_univ j)
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
            simp [hij, tanhHalfAbs]
        linarith
      let σ : Equiv.Perm (Fin S) := Tuple.sort (fun i => -θRaw i)
      let θStar : Fin S → ℝ := θRaw ∘ σ
      have hθStar_anti : StrictAnti θStar := by
        have hmono : StrictMono (fun i => -θRaw (σ i)) :=
          (Tuple.monotone_sort (fun i => -θRaw i)).strictMono_of_injective
            ((neg_injective.comp hθRaw_inj).comp σ.injective)
        intro i j hij
        have := hmono hij
        simp only [θStar, Function.comp_apply] at this ⊢
        linarith
      have hθStar_mem : θStar ∈ Box := fun i _ => hθRaw_mem (σ i) (Set.mem_univ _)
      have hFobj_sq : ∀ θ : Fin S → ℝ,
          (Fobj θ) ^ 2 = ∏ i : Fin S, ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (θ i - θ j) := by
        intro θ
        have hsymm : ∀ i j : Fin S, tanhHalfAbs (θ j - θ i) = tanhHalfAbs (θ i - θ j) := fun i j => by
          unfold tanhHalfAbs; rw [abs_sub_comm]
        have hsplit : ∀ i : Fin S,
            ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (θ i - θ j) =
              (∏ j ∈ Finset.univ.filter (fun j => i < j), tanhHalfAbs (θ i - θ j)) *
              (∏ j ∈ Finset.univ.filter (fun j => j < i), tanhHalfAbs (θ i - θ j)) := by
          intro i
          have h1 : Finset.univ.erase i =
              Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_filter, true_and]
            exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
          have hdisj : Disjoint (Finset.univ.filter (fun j : Fin S => i < j))
              (Finset.univ.filter (fun j : Fin S => j < i)) := by
            rw [Finset.disjoint_left]
            intro j h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [h1, Finset.prod_union hdisj]
        simp_rw [hsplit, Finset.prod_mul_distrib]
        rw [sq]
        congr 1
        have hlt_eq : ∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j => j < i), tanhHalfAbs (θ i - θ j) =
            Fobj θ := by
          simp only [Fobj]
          calc
            ∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j => j < i), tanhHalfAbs (θ i - θ j)
              = ∏ i : Fin S, ∏ j : Fin S, if j < i then tanhHalfAbs (θ i - θ j) else 1 := by
                  simp_rw [Finset.prod_filter]
            _ = ∏ j : Fin S, ∏ i : Fin S, if j < i then tanhHalfAbs (θ j - θ i) else 1 := by
                  rw [Finset.prod_comm]
                  apply Finset.prod_congr rfl; intro j _
                  apply Finset.prod_congr rfl; intro i _
                  split_ifs <;> simp [hsymm]
            _ = ∏ j : Fin S, ∏ i ∈ Finset.univ.filter (fun i => j < i), tanhHalfAbs (θ j - θ i) := by
                  simp_rw [Finset.prod_filter]
        exact hlt_eq.symm
      have hFobj_nn : ∀ θ : Fin S → ℝ, 0 ≤ Fobj θ := fun θ =>
        Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
          unfold tanhHalfAbs
          have hs : 0 ≤ Real.sinh (|θ i - θ j| / 2) := by
            rw [Real.sinh_eq]
            linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg (θ i - θ j)] :
              -(|θ i - θ j| / 2) ≤ |θ i - θ j| / 2)]
          exact div_nonneg hs (le_of_lt (Real.cosh_pos _))
      have hFobj_perm : Fobj θStar = Fobj θRaw := by
        have hsq_eq : (Fobj θStar) ^ 2 = (Fobj θRaw) ^ 2 := by
          rw [hFobj_sq, hFobj_sq]
          rw [← Equiv.prod_comp σ (fun i => ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (θRaw i - θRaw j))]
          apply Finset.prod_congr rfl; intro i _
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
        nlinarith [hFobj_nn θStar, hFobj_nn θRaw]
      have hθStar_max : ∀ θ ∈ Box, Fobj θ ≤ Fobj θStar := fun θ hθ => by
        rw [hFobj_perm]; exact hθRaw_max hθ
      have hrow_min : ∀ (i : Fin S) (x : ℝ), x ∈ Set.Icc η (L - η) →
          (∀ j ∈ Finset.univ.erase i, x ≠ θStar j) →
          ∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j) ≤
            ∑ j ∈ Finset.univ.erase i, pairKernel (x - θStar j) := by
        intro i x hx havoid
        let θ' : Fin S → ℝ := Function.update θStar i x
        have hθ'_mem : θ' ∈ Box := by
          intro j _
          by_cases hji : j = i
          · subst hji; simpa [θ'] using hx
          · simpa [θ', hji] using hθStar_mem j (Set.mem_univ _)
        have hle_sq : (Fobj θ') ^ 2 ≤ (Fobj θStar) ^ 2 := by
          have h1 := hθStar_max θ' hθ'_mem
          nlinarith [hFobj_nn θ', hFobj_nn θStar]
        rw [hFobj_sq, hFobj_sq] at hle_sq
        have hfactor : ∀ (v : Fin S → ℝ), (∀ j ≠ i, v j = θStar j) →
            ∏ a : Fin S, ∏ b ∈ Finset.univ.erase a, tanhHalfAbs (v a - v b) =
              (∏ j ∈ Finset.univ.erase i, tanhHalfAbs (v i - θStar j)) ^ 2 *
                ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase a).erase i,
                  tanhHalfAbs (θStar a - θStar b) := by
          intro v hv
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrow_i : ∏ b ∈ Finset.univ.erase i, tanhHalfAbs (v i - v b) =
              ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (v i - θStar j) :=
            Finset.prod_congr rfl fun j hj => by rw [hv j (Finset.mem_erase.mp hj).1]
          have hrest :
              ∏ a ∈ Finset.univ.erase i, ∏ b ∈ Finset.univ.erase a, tanhHalfAbs (v a - v b) =
                (∏ a ∈ Finset.univ.erase i, tanhHalfAbs (v i - θStar a)) *
                  ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase a).erase i,
                    tanhHalfAbs (θStar a - θStar b) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro a ha
            have hai : a ≠ i := (Finset.mem_erase.mp ha).1
            have hi_mem : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩
            rw [← Finset.mul_prod_erase _ _ hi_mem]
            congr 1
            · rw [hv a hai]; unfold tanhHalfAbs; rw [abs_sub_comm]
            · apply Finset.prod_congr rfl; intro b hb
              have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
              rw [hv a hai, hv b hbi]
          rw [hrow_i, hrest]; ring
        rw [hfactor θ' (fun j hj => Function.update_of_ne hj _ _),
          hfactor θStar (fun _ _ => rfl)] at hle_sq
        have hrem_pos : 0 < ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase a).erase i,
            tanhHalfAbs (θStar a - θStar b) := by
          refine Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => tanhHalfAbs_pos ?_
          have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          exact sub_ne_zero.mpr (hθStar_anti.injective.ne hba.symm)
        have hprod_le : ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (x - θStar j) ≤
            ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (θStar i - θStar j) := by
          have hsq : (∏ j ∈ Finset.univ.erase i, tanhHalfAbs (x - θStar j)) ^ 2 ≤
              (∏ j ∈ Finset.univ.erase i, tanhHalfAbs (θStar i - θStar j)) ^ 2 := by
            have h1 := le_of_mul_le_mul_right hle_sq hrem_pos
            simpa [θ'] using h1
          have hnn1 : 0 ≤ ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (x - θStar j) :=
            Finset.prod_nonneg fun j hj => le_of_lt (tanhHalfAbs_pos (sub_ne_zero.mpr (havoid j hj)))
          have hnn2 : 0 ≤ ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (θStar i - θStar j) :=
            Finset.prod_nonneg fun j hj =>
              le_of_lt (tanhHalfAbs_pos (sub_ne_zero.mpr (hθStar_anti.injective.ne (Finset.mem_erase.mp hj).1.symm)))
          nlinarith
        have hpos_x : 0 < ∏ j ∈ Finset.univ.erase i, tanhHalfAbs (x - θStar j) :=
          Finset.prod_pos fun j hj => tanhHalfAbs_pos (sub_ne_zero.mpr (havoid j hj))
        have hlog := Real.log_le_log hpos_x hprod_le
        have hlog_eq : ∀ (y : ℝ), (∀ j ∈ Finset.univ.erase i, y ≠ θStar j) →
            Real.log (∏ j ∈ Finset.univ.erase i, tanhHalfAbs (y - θStar j)) =
              -(∑ j ∈ Finset.univ.erase i, pairKernel (y - θStar j)) := by
          intro y hy
          rw [Real.log_prod fun j hj => ne_of_gt (tanhHalfAbs_pos (sub_ne_zero.mpr (hy j hj))),
            ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro j hj
          have hne : y - θStar j ≠ 0 := sub_ne_zero.mpr (hy j hj)
          unfold pairKernel
          have hmul := cothHalfAbs_mul_tanhHalfAbs hne
          have h1 : tanhHalfAbs (y - θStar j) = (cothHalfAbs (y - θStar j))⁻¹ := by
            have hc : cothHalfAbs (y - θStar j) ≠ 0 := ne_of_gt (cothHalfAbs_pos hne)
            field_simp [hc]; linarith
          rw [h1, Real.log_inv]
        rw [hlog_eq x havoid, hlog_eq (θStar i) (fun j hj => hθStar_anti.injective.ne (Finset.mem_erase.mp hj).1.symm)] at hlog
        linarith
      -- Integrate hrow_min against P.ν via φ ↦ η + lam * φ
      set lam : ℝ := (L - 2 * η) / L
      have hlam_eq : lam = 1 - 1 / (2 * (S : ℝ)) := by
        simp only [lam, η]; field_simp [ne_of_gt hL, ne_of_gt hS_pos]; ring
      have hlam_pos : 0 < lam := by
        rw [hlam_eq]
        have : (2 : ℝ) ≤ S := by exact_mod_cast hS2
        have : 1 / (2 * (S : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hlam_le1 : lam ≤ 1 := by
        rw [hlam_eq]; linarith [show (0 : ℝ) < 1 / (2 * (S : ℝ)) by positivity]
      let φStar : Fin S → ℝ := fun j => (θStar j - η) / lam
      have hφStar_mem : ∀ j : Fin S, φStar j ∈ Set.Icc (0 : ℝ) L := fun j => by
        refine ⟨div_nonneg (sub_nonneg.mpr (hθStar_mem j (Set.mem_univ _)).1) (le_of_lt hlam_pos), ?_⟩
        rw [div_le_iff₀ hlam_pos]
        have h1 : lam * L = L - 2 * η := div_mul_cancel₀ _ (ne_of_gt hL)
        linarith [(hθStar_mem j (Set.mem_univ _)).2]
      have hφStar_eq : ∀ j : Fin S, η + lam * φStar j = θStar j := fun j => by
        simp only [φStar]; rw [mul_div_cancel₀ _ (ne_of_gt hlam_pos)]; ring
      have hlog_lam_inv : Real.log lam⁻¹ ≤ 1 / (S : ℝ) := by
        have hlam_ge : (3 / 4 : ℝ) ≤ lam := by
          rw [hlam_eq]
          have : (2 : ℝ) ≤ S := by exact_mod_cast hS2
          have : 1 / (2 * (S : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        -- log(1 / lam) ≤ 1/lam - 1 = (1 - lam) / lam = (1/(2S)) / lam ≤ (1/(2S)) / (3/4) = 2/(3S) ≤ 1/S
        have h1 : Real.log lam⁻¹ ≤ lam⁻¹ - 1 := by
          have := Real.add_one_le_exp (lam⁻¹ - 1)
          have h2 : lam⁻¹ ≤ Real.exp (lam⁻¹ - 1) := by linarith
          have h3 := Real.log_le_log (inv_pos.mpr hlam_pos) h2
          rwa [Real.log_exp] at h3
        have h2 : lam⁻¹ - 1 ≤ 1 / (S : ℝ) := by
          rw [inv_eq_one_div, div_sub_one (ne_of_gt hlam_pos), hlam_eq]
          have h1m : 1 - (1 - 1 / (2 * (S : ℝ))) = 1 / (2 * (S : ℝ)) := by ring
          rw [h1m, div_le_iff₀ (by rwa [← hlam_eq] : 0 < 1 - 1 / (2 * (S : ℝ)))]
          have : 1 / (2 * (S : ℝ)) ≤ 1 / (S : ℝ) * (3 / 4) := by
            field_simp [ne_of_gt hS_pos]; norm_num
          have hge' : (3 / 4 : ℝ) ≤ 1 - 1 / (2 * (S : ℝ)) := by rwa [← hlam_eq]
          nlinarith [show (0 : ℝ) < 1 / (S : ℝ) by positivity]
        exact le_trans h1 h2
      have hrow_upper : ∀ i : Fin S,
          ∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j) ≤
            ((S : ℝ) - 1) * I_high + 1 := by
        intro i
        have hae_avoid : ∀ᵐ φ ∂P.ν, φ ∈ Set.Icc (0 : ℝ) L ∧
            ∀ j ∈ Finset.univ.erase i, η + lam * φ ≠ θStar j := by
          have hae_j : ∀ j ∈ Finset.univ.erase i, ∀ᵐ φ ∂P.ν, η + lam * φ ≠ θStar j := by
            intro j _
            rw [ae_iff]
            have hsub : {φ | ¬ η + lam * φ ≠ θStar j} ⊆ {φStar j} := by
              intro φ hφ
              simp only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] at hφ ⊢
              have h1 : η + lam * φ = η + lam * φStar j := hφ.trans (hφStar_eq j).symm
              exact mul_left_cancel₀ (ne_of_gt hlam_pos) (by linarith)
            exact measure_mono_null hsub (potentialBounds_atomless hL P (φStar j) (hφStar_mem j))
          rw [Filter.eventually_and]
          exact ⟨hae, (ae_ball_iff (Finset.countable_toSet _)).mpr hae_j⟩
        have hpoint_le : ∀ᵐ φ ∂P.ν,
            ∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j) ≤
              ∑ j ∈ Finset.univ.erase i, (pairKernel (φStar j - φ) + Real.log lam⁻¹) := by
          filter_upwards [hae_avoid] with φ ⟨hφ, hav⟩
          have hx_mem : η + lam * φ ∈ Set.Icc η (L - η) := by
            have h1 : lam * L = L - 2 * η := div_mul_cancel₀ _ (ne_of_gt hL)
            exact ⟨by nlinarith [hφ.1], by nlinarith [hφ.2]⟩
          have h1 := hrow_min i (η + lam * φ) hx_mem hav
          refine le_trans h1 (Finset.sum_le_sum fun j hj => ?_)
          have hdiff : (η + lam * φ) - θStar j = -(lam * (φStar j - φ)) := by
            rw [← hφStar_eq j]; ring
          have hne_φ : φStar j - φ ≠ 0 := by
            intro h0
            have heq : φ = φStar j := (sub_eq_zero.mp h0).symm
            exact hav j hj (by rw [heq, hφStar_eq j])
          have hsymm : pairKernel (-(lam * (φStar j - φ))) = pairKernel (lam * (φStar j - φ)) := by
            unfold pairKernel cothHalfAbs; rw [abs_neg]
          rw [hdiff, hsymm]
          exact pairKernel_scale_le hlam_pos hlam_le1 hne_φ
        have hint_term : ∀ j ∈ Finset.univ.erase i,
            Integrable (fun φ => pairKernel (φStar j - φ) + Real.log lam⁻¹) P.ν := fun j _ =>
          (P.integrable_kernel (φStar j) (hφStar_mem j)).add (integrable_const (Real.log lam⁻¹))
        have hint_rhs : Integrable (fun φ => ∑ j ∈ Finset.univ.erase i, (pairKernel (φStar j - φ) + Real.log lam⁻¹)) P.ν :=
          integrable_finsetSum _ hint_term
        have hint_le := integral_mono_ae (integrable_const _) hint_rhs hpoint_le
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_le
        rw [integral_finsetSum _ hint_term] at hint_le
        have hterm_ub : ∀ j ∈ Finset.univ.erase i,
            ∫ φ, (pairKernel (φStar j - φ) + Real.log lam⁻¹) ∂P.ν ≤ I_high + 1 / (S : ℝ) := by
          intro j _
          rw [integral_add (P.integrable_kernel (φStar j) (hφStar_mem j)) (integrable_const _),
            integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          linarith [P.potential_upper (φStar j) (hφStar_mem j), hlog_lam_inv]
        have hsum_ub := Finset.sum_le_sum hterm_ub
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hS, Nat.cast_one] at hsum_ub
        have h1 : ((S : ℝ) - 1) * (I_high + 1 / (S : ℝ)) ≤ ((S : ℝ) - 1) * I_high + 1 := by
          have h2 : ((S : ℝ) - 1) * (1 / (S : ℝ)) ≤ 1 := by
            rw [mul_one_div, div_le_one hS_pos]; linarith
          linarith
        exact le_trans hint_le (le_trans hsum_ub h1)
      -- Recover K : Fin S → ℝ positive and StrictMono with hypCoord a b (K i) = θStar i!
      have hex_K : ∀ i : Fin S, ∃ k : ℝ, 0 < k ∧ hypCoord a b k = θStar i := fun i =>
        hypCoord_surj ha hab (lt_of_lt_of_le hη_pos (hθStar_mem i (Set.mem_univ _)).1)
          (lt_of_le_of_lt (hθStar_mem i (Set.mem_univ _)).2 (by linarith))
      choose K hK_pos hK_θ using hex_K
      have hK_mono : StrictMono K := by
        intro i j hij
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : θStar i = θStar j := by rw [← hK_θ i, ← hK_θ j, heq]
          exact ne_of_gt (hθStar_anti hij) this
        · have := hypCoord_strictAnti ha hab (hK_pos j) (hK_pos i) hlt
          rw [hK_θ i, hK_θ j] at this
          exact lt_asymm (hθStar_anti hij) this
      -- Lower bound on d_i = monodRange a b (K i) ≥ c_geo / S
      have hd_ge : ∀ i : Fin S, c_geo / (S : ℝ) ≤ monodRange a b (K i) := by
        intro i
        rw [monodRange_eq_hypRange ha hab (hK_pos i), hK_θ i]
        have hmem := hθStar_mem i (Set.mem_univ _)
        have h1 := hypRange_ge_linear hL (lt_of_lt_of_le hη_pos hmem.1) (lt_of_le_of_lt hmem.2 (by linarith))
        have hprod_ge : η * (L / 2) ≤ θStar i * (L - θStar i) := by
          by_cases hmid : θStar i ≤ L / 2
          · have h2 : L / 2 ≤ L - θStar i := by linarith
            exact mul_le_mul hmem.1 h2 (by positivity) (le_of_lt (lt_of_lt_of_le hη_pos hmem.1))
          · push Not at hmid
            have h2 : η ≤ L - θStar i := by linarith [hmem.2]
            have h3 : (L / 2) * η ≤ θStar i * (L - θStar i) :=
              mul_le_mul (le_of_lt hmid) h2 (le_of_lt hη_pos) (le_of_lt (lt_of_lt_of_le hη_pos hmem.1))
            linarith
        have h2 : c_geo / (S : ℝ) = 2 * (η * (L / 2)) / Real.sinh L := by
          simp only [c_geo, η]; field_simp [ne_of_gt hsinhL_pos, ne_of_gt hS_pos]
        rw [h2]
        exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hsinhL_pos)) h1
      -- Common error budget bound from C ≥ C_lo
      have hC_ge : C_lo ≤ C := le_max_right _ _
      have hC_budget : |Real.log c_geo| + 2 * I_high + 10 + 10 * Real.log ((S : ℝ) + 1) ≤
          C * Real.log ((S : ℝ) + 1) := by
        have h1 : |Real.log c_geo| + 2 * I_high + 10 ≤
            ((|Real.log c_geo| + 2 * I_high + 10) / Real.log 2) * Real.log ((S : ℝ) + 1) := by
          calc
            |Real.log c_geo| + 2 * I_high + 10
              = ((|Real.log c_geo| + 2 * I_high + 10) / Real.log 2) * Real.log 2 := by
                  field_simp [ne_of_gt hlog2_pos]
            _ ≤ ((|Real.log c_geo| + 2 * I_high + 10) / Real.log 2) * Real.log ((S : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hlogS1_ge (by positivity)
        have h2 : C_lo * Real.log ((S : ℝ) + 1) =
            ((|Real.log c_geo| + 2 * I_high + 10) / Real.log 2) * Real.log ((S : ℝ) + 1) +
              10 * Real.log ((S : ℝ) + 1) := by simp only [C_lo]; ring
        have h3 : C_lo * Real.log ((S : ℝ) + 1) ≤ C * Real.log ((S : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hC_ge (le_of_lt hlogS1_pos)
        linarith
      have hlogS_le : Real.log (S : ℝ) ≤ Real.log ((S : ℝ) + 1) :=
        Real.log_le_log hS_pos (by linarith)
      have hlog2_lt : Real.log 2 < 2 := by
        have : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have := Real.log_lt_log (by norm_num) this
        rwa [Real.log_exp] at this
      refine ⟨K, hK_pos, hK_mono, ?_, ?_⟩
      · -- Simultaneous lower bound on log (monodVol a b K) via T05 sandwich W / S! ≤ monodVol
        have hsand := t05_volume_sandwich_and_pfaffian_identity.1 S hS a b ha hab K hK_pos
        have hW_pos : 0 < hypVandermonde a b K := by
          unfold hypVandermonde
          apply mul_pos (Finset.prod_pos fun i _ => monodRange_pos ha hab (hK_pos i))
          refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => tanhHalfAbs_pos ?_
          rw [hK_θ i, hK_θ j]
          exact sub_ne_zero.mpr (ne_of_gt (hθStar_anti (Finset.mem_filter.mp hj).2))
        have hlog_ge : Real.log (hypVandermonde a b K / (Nat.factorial S : ℝ)) ≤ Real.log (monodVol a b K) :=
          Real.log_le_log (div_pos hW_pos (by positivity)) hsand.1
        -- Bound log(hypVandermonde) = ∑ log d_i - E_pair
        set E_pair := ∑ i : Fin S, ∑ j ∈ Finset.univ.filter (fun j => i < j), pairKernel (θStar i - θStar j)
        have hE_upper : 2 * E_pair ≤ (S : ℝ) * (((S : ℝ) - 1) * I_high + 1) := by
          have hsymm : ∀ i j : Fin S, pairKernel (θStar j - θStar i) = pairKernel (θStar i - θStar j) :=
            fun i j => by unfold pairKernel cothHalfAbs; rw [abs_sub_comm]
          have hsum_erase : ∑ i : Fin S, ∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j) = 2 * E_pair := by
            have hsplit : ∀ i : Fin S,
                ∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j) =
                  (∑ j ∈ Finset.univ.filter (fun j => i < j), pairKernel (θStar i - θStar j)) +
                  (∑ j ∈ Finset.univ.filter (fun j => j < i), pairKernel (θStar i - θStar j)) := by
              intro i
              have h1 : Finset.univ.erase i =
                  Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
                ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_filter, true_and]
                exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
              have hdisj : Disjoint (Finset.univ.filter (fun j : Fin S => i < j))
                  (Finset.univ.filter (fun j : Fin S => j < i)) := by
                rw [Finset.disjoint_left]
                intro j h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              rw [h1, Finset.sum_union hdisj]
            simp_rw [hsplit, Finset.sum_add_distrib]
            have hlt_eq : ∑ i : Fin S, ∑ j ∈ Finset.univ.filter (fun j => j < i), pairKernel (θStar i - θStar j) = E_pair := by
              simp only [E_pair]
              calc
                ∑ i : Fin S, ∑ j ∈ Finset.univ.filter (fun j => j < i), pairKernel (θStar i - θStar j)
                  = ∑ i : Fin S, ∑ j : Fin S, if j < i then pairKernel (θStar i - θStar j) else 0 := by
                      simp_rw [Finset.sum_filter]
                _ = ∑ j : Fin S, ∑ i : Fin S, if j < i then pairKernel (θStar j - θStar i) else 0 := by
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl; intro j _
                      apply Finset.sum_congr rfl; intro i _
                      split_ifs <;> simp [hsymm]
                _ = ∑ j : Fin S, ∑ i ∈ Finset.univ.filter (fun i => j < i), pairKernel (θStar j - θStar i) := by
                      simp_rw [Finset.sum_filter]
            rw [hlt_eq]; change E_pair + E_pair = 2 * E_pair; ring
          rw [← hsum_erase]
          calc
            ∑ i : Fin S, ∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j)
              ≤ ∑ _i : Fin S, (((S : ℝ) - 1) * I_high + 1) := Finset.sum_le_sum fun i _ => hrow_upper i
            _ = (S : ℝ) * (((S : ℝ) - 1) * I_high + 1) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hlog_W_eq : Real.log (hypVandermonde a b K) =
            (∑ i : Fin S, Real.log (monodRange a b (K i))) - E_pair := by
          unfold hypVandermonde
          have hprod_d_ne : ∏ i : Fin S, monodRange a b (K i) ≠ 0 :=
            ne_of_gt (Finset.prod_pos fun i _ => monodRange_pos ha hab (hK_pos i))
          have hprod_t_eq :
              ∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j => i < j),
                tanhHalfAbs (hypCoord a b (K i) - hypCoord a b (K j)) = Real.exp (-E_pair) := by
            simp only [E_pair]
            rw [← Finset.sum_neg_distrib, Real.exp_sum]
            apply Finset.prod_congr rfl; intro i _
            rw [← Finset.sum_neg_distrib, Real.exp_sum]
            apply Finset.prod_congr rfl; intro j hj
            rw [hK_θ i, hK_θ j]
            have hθne : θStar i - θStar j ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hθStar_anti (Finset.mem_filter.mp hj).2))
            unfold pairKernel
            rw [Real.exp_neg, Real.exp_log (cothHalfAbs_pos hθne)]
            have hmul := cothHalfAbs_mul_tanhHalfAbs hθne
            have hc_ne : cothHalfAbs (θStar i - θStar j) ≠ 0 := ne_of_gt (cothHalfAbs_pos hθne)
            field_simp [hc_ne]
            linarith
          rw [Real.log_mul hprod_d_ne (by rw [hprod_t_eq]; exact ne_of_gt (Real.exp_pos _)),
            hprod_t_eq, Real.log_exp, Real.log_prod fun i _ => ne_of_gt (monodRange_pos ha hab (hK_pos i))]
          ring
        have hfact_le : Real.log (Nat.factorial S : ℝ) ≤ (S : ℝ) * Real.log (S : ℝ) := by
          have hnat : (Nat.factorial S : ℝ) ≤ (S : ℝ) ^ S := by
            exact_mod_cast Nat.factorial_le_pow S
          calc
            Real.log (Nat.factorial S : ℝ) ≤ Real.log ((S : ℝ) ^ S) :=
              Real.log_le_log (by positivity) hnat
            _ = (S : ℝ) * Real.log (S : ℝ) := Real.log_pow (S : ℝ) S
        have hsum_d_ge : (S : ℝ) * (Real.log c_geo - Real.log (S : ℝ)) ≤
            ∑ i : Fin S, Real.log (monodRange a b (K i)) := by
          calc
            (S : ℝ) * (Real.log c_geo - Real.log (S : ℝ))
              = ∑ _i : Fin S, Real.log (c_geo / (S : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Real.log_div (ne_of_gt hc_geo_pos) (ne_of_gt hS_pos)]
            _ ≤ ∑ i : Fin S, Real.log (monodRange a b (K i)) :=
                Finset.sum_le_sum fun i _ => Real.log_le_log (by positivity) (hd_ge i)
        rw [Real.log_div (ne_of_gt hW_pos) (by positivity), hlog_W_eq] at hlog_ge
        have habs := neg_abs_le (Real.log c_geo)
        have hmul_S := mul_le_mul_of_nonneg_left hC_budget (le_of_lt hS_pos)
        nlinarith [hlog_ge, hsum_d_ge, hfact_le, hE_upper, hlogS_le, habs, hmul_S, hIhi_pos]
      · -- Simultaneous lower bound on log ((boxWeightSum a b K)⁻¹)
        rw [Real.log_inv]
        have hA_ub : ∀ i : Fin S,
            boxWeight a b K i ≤ (2 * (S : ℝ) / c_geo) * Real.exp (((S : ℝ) - 1) * I_high + 1) := by
          intro i
          unfold boxWeight hypBoxWeight
          rw [← monodRange_eq_hypRange ha hab (hK_pos i)]
          have h2d_le : 2 / monodRange a b (K i) ≤ 2 * (S : ℝ) / c_geo := by
            have h1 := hd_ge i
            have hd_pos : 0 < monodRange a b (K i) := monodRange_pos ha hab (hK_pos i)
            rw [div_le_div_iff₀ hd_pos hc_geo_pos]
            have := (div_le_iff₀ hS_pos).mp h1
            nlinarith
          have hprod_eq : ∏ j ∈ Finset.univ.erase i, cothHalfAbs (hypCoord a b (K i) - hypCoord a b (K j)) =
              Real.exp (∑ j ∈ Finset.univ.erase i, pairKernel (θStar i - θStar j)) := by
            rw [Real.exp_sum]
            apply Finset.prod_congr rfl; intro j hj
            rw [hK_θ i, hK_θ j]
            have hθne : θStar i - θStar j ≠ 0 :=
              sub_ne_zero.mpr (hθStar_anti.injective.ne (Finset.mem_erase.mp hj).1.symm)
            unfold pairKernel
            exact (Real.exp_log (cothHalfAbs_pos hθne)).symm
          rw [hprod_eq]
          exact mul_le_mul h2d_le (Real.exp_le_exp.mpr (hrow_upper i))
            (le_of_lt (Real.exp_pos _)) (by positivity)
        have hsum_ub : boxWeightSum a b K ≤
            (2 * (S : ℝ) ^ 2 / c_geo) * Real.exp (((S : ℝ) - 1) * I_high + 1) := by
          unfold boxWeightSum
          calc
            ∑ i : Fin S, boxWeight a b K i
              ≤ ∑ _i : Fin S, ((2 * (S : ℝ) / c_geo) * Real.exp (((S : ℝ) - 1) * I_high + 1)) :=
                Finset.sum_le_sum fun i _ => hA_ub i
            _ = (2 * (S : ℝ) ^ 2 / c_geo) * Real.exp (((S : ℝ) - 1) * I_high + 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hCsum_pos : 0 < boxWeightSum a b K := boxWeightSum_pos hS ha hab hK_pos hK_mono.injective
        have hlog_ub := Real.log_le_log hCsum_pos hsum_ub
        rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
          Real.log_div (by positivity) (ne_of_gt hc_geo_pos),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_ub
        push_cast at hlog_ub
        have habs := neg_abs_le (Real.log c_geo)
        linarith [hlog_ub, hC_budget, hlogS_le, hlog2_lt, habs, hIhi_pos]

end PlanktonZolotarev
