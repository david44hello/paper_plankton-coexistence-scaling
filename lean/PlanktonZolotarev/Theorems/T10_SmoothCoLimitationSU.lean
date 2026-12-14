-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PlanktonZolotarev

/-!
# Proof of T10 — Smooth Co-Limitation Polystrip Analyticity and Kooijman Parallel Synthesizing Unit
-/

-- Helper: elementary cone geometry for complex numbers with Re > 0 and |Im| ≤ tan θ * Re
private lemma t10_abs_arg_le_of_re_pos_and_im_le {w : ℂ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (hre : 0 < w.re) (him : |w.im| ≤ Real.tan θ * w.re) :
    |Complex.arg w| ≤ θ := by
  have hw : w ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have hcos_pos : 0 < Real.cos (Complex.arg w) := by
    rw [Complex.cos_arg hw]; exact div_pos hre (norm_pos_iff.mpr hw)
  have harg_lt : |Complex.arg w| < Real.pi / 2 := by
    rw [abs_lt]
    have hmem := Complex.arg_mem_Ioc w
    constructor
    · by_contra hle; push Not at hle
      have hcos_np : Real.cos (Complex.arg w) ≤ 0 := by
        have h1 : Real.cos (Complex.arg w) = -Real.cos (Complex.arg w + Real.pi) := by
          rw [Real.cos_add_pi]; ring
        rw [h1]
        have h2 : 0 ≤ Real.cos (Complex.arg w + Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hmem.1, Real.pi_pos], by linarith only [hle]⟩
        linarith only [h2]
      linarith only [hcos_pos, hcos_np]
    · by_contra hge; push Not at hge
      have hcos_np : Real.cos (Complex.arg w) ≤ 0 := by
        have h1 : Real.cos (Complex.arg w) = -Real.cos (Complex.arg w - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [h1]
        have h2 : 0 ≤ Real.cos (Complex.arg w - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hge], by linarith only [hmem.2, Real.pi_pos]⟩
        linarith only [h2]
      linarith only [hcos_pos, hcos_np]
  have htan_eq : Real.tan (Complex.arg w) = w.im / w.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw]
    field_simp [norm_ne_zero_iff.mpr hw, ne_of_gt hre]
  have harg_eq : Complex.arg w = Real.arctan (w.im / w.re) := by
    rw [← htan_eq, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]
  rw [harg_eq, abs_le]
  have htan_div : |w.im / w.re| ≤ Real.tan θ := by
    rw [abs_div, abs_of_pos hre, div_le_iff₀ hre]; exact him
  have htan_bounds := abs_le.mp htan_div
  have hatan_tan : Real.arctan (Real.tan θ) = θ :=
    Real.arctan_tan (by linarith only [hθ0, hθpi, Real.pi_pos]) hθpi
  constructor
  · have h1 : Real.arctan (-Real.tan θ) ≤ Real.arctan (w.im / w.re) :=
      Real.arctan_mono htan_bounds.1
    rw [Real.arctan_neg, hatan_tan] at h1
    exact h1
  · have h2 : Real.arctan (w.im / w.re) ≤ Real.arctan (Real.tan θ) :=
      Real.arctan_mono htan_bounds.2
    rw [hatan_tan] at h2
    exact h2

-- Helper: converse, |arg w| ≤ θ (< π/2) and w ≠ 0 implies Re w > 0 and |Im w| ≤ tan θ * Re w
private lemma t10_cone_of_abs_arg_le {w : ℂ} {θ : ℝ}
    (hθpi : θ < Real.pi / 2) (hw : w ≠ 0) (harg : |Complex.arg w| ≤ θ) :
    0 < w.re ∧ |w.im| ≤ Real.tan θ * w.re := by
  have hθ0 : 0 ≤ θ := le_trans (abs_nonneg _) harg
  have hbounds := abs_le.mp harg
  have hcos_pos : 0 < Real.cos (Complex.arg w) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hbounds.1, hθpi], by linarith only [hbounds.2, hθpi]⟩
  have hre_eq : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
    have := Complex.cos_arg hw
    field_simp [norm_ne_zero_iff.mpr hw] at this ⊢
    linarith only [this]
  have him_eq : w.im = ‖w‖ * Real.sin (Complex.arg w) := by
    have := Complex.sin_arg w
    field_simp [norm_ne_zero_iff.mpr hw] at this ⊢
    linarith only [this]
  have hre_pos : 0 < w.re := by rw [hre_eq]; exact mul_pos (norm_pos_iff.mpr hw) hcos_pos
  refine ⟨hre_pos, ?_⟩
  rw [him_eq, hre_eq, abs_mul, abs_of_pos (norm_pos_iff.mpr hw)]
  have htan_eq : Real.tan (Complex.arg w) = Real.sin (Complex.arg w) / Real.cos (Complex.arg w) :=
    Real.tan_eq_sin_div_cos _
  have htan_le : |Real.tan (Complex.arg w)| ≤ Real.tan θ := by
    rw [abs_le]
    have htan_mono_lo := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith only [hθ0, hθpi, Real.pi_pos], by linarith only [hθ0, hθpi, Real.pi_pos]⟩
      ⟨by linarith only [hbounds.1, hθpi], by linarith only [hbounds.2, hθpi]⟩ hbounds.1
    have htan_mono_hi := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith only [hbounds.1, hθpi], by linarith only [hbounds.2, hθpi]⟩
      ⟨by linarith only [hθ0, hθpi, Real.pi_pos], by linarith only [hθ0, hθpi, Real.pi_pos]⟩ hbounds.2
    rw [Real.tan_neg] at htan_mono_lo
    exact ⟨htan_mono_lo, htan_mono_hi⟩
  rw [htan_eq, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos] at htan_le
  have hmul := mul_le_mul_of_nonneg_left htan_le (norm_nonneg w)
  linarith only [hmul]

-- Helper: (cos φ)^p ≤ cos (p * φ) for 0 < p < 1 and 0 ≤ φ < π / 2
private lemma t10_rpow_cos_le_cos_mul (p φ : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hφ0 : 0 ≤ φ) (hφpi : φ < Real.pi / 2) :
    Real.cos φ ^ p ≤ Real.cos (p * φ) := by
  let g : ℝ → ℝ := fun t => Real.log (Real.cos (p * t)) - p * Real.log (Real.cos t)
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) φ, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht.1, Real.pi_pos], by linarith only [ht.2, hφpi]⟩
  have hcos_p_pos : ∀ t ∈ Set.Icc (0 : ℝ) φ, 0 < Real.cos (p * t) := fun t ht => by
    have hpt_le : p * t ≤ t := mul_le_of_le_one_left ht.1 (le_of_lt hp1)
    exact Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith only [hp0, ht.1, Real.pi_pos], by linarith only [hpt_le, ht.2, hφpi]⟩
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) φ,
      HasDerivAt g (p * (Real.tan t - Real.tan (p * t))) t := by
    intro t ht
    have hpt : HasDerivAt (fun x => p * x) p t := by simpa using (hasDerivAt_id t).const_mul p
    have hd1 : HasDerivAt (fun x => Real.log (Real.cos (p * x)))
        ((-Real.sin (p * t) * p) / Real.cos (p * t)) t :=
      (hpt.cos).log (ne_of_gt (hcos_p_pos t ht))
    have hd2 : HasDerivAt (fun x => p * Real.log (Real.cos x))
        (p * ((-Real.sin t) / Real.cos t)) t :=
      ((Real.hasDerivAt_cos t).log (ne_of_gt (hcos_pos t ht))).const_mul p
    convert hd1.sub hd2 using 1
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt (hcos_pos t ht), ne_of_gt (hcos_p_pos t ht)]
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 φ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 φ)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) φ := interior_subset ht
      rw [(hg_deriv t htIcc).deriv]
      have hpt_le : p * t ≤ t := mul_le_of_le_one_left htIcc.1 (le_of_lt hp1)
      have htan_le : Real.tan (p * t) ≤ Real.tan t :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨by nlinarith only [hp0, htIcc.1, Real.pi_pos], by linarith only [hpt_le, htIcc.2, hφpi]⟩
          ⟨by linarith only [htIcc.1, Real.pi_pos], by linarith only [htIcc.2, hφpi]⟩
          hpt_le
      exact mul_nonneg (le_of_lt hp0) (by linarith only [htan_le])
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hg_mono (Set.left_mem_Icc.mpr hφ0) (Set.right_mem_Icc.mpr hφ0) hφ0
  rw [hg0] at hge
  dsimp only [g] at hge
  have hlog_le : p * Real.log (Real.cos φ) ≤ Real.log (Real.cos (p * φ)) := by linarith only [hge]
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hcos_p_pos φ (Set.right_mem_Icc.mpr hφ0))] at hexp
  have hrpow : Real.cos φ ^ p = Real.exp (p * Real.log (Real.cos φ)) := by
    rw [Real.rpow_def_of_pos (hcos_pos φ (Set.right_mem_Icc.mpr hφ0)), mul_comm]
  rwa [← hrpow] at hexp

-- Part 1: Inverse power-mean polystrip norm bounds and holomorphicity
private lemma t10_part1 (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 0 < p) (u : Fin d → ℝ) :
    (∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ Real.pi / (4 * max 1 p)) →
      (1 ≤ p → ‖invPowerMean p u z‖ ≤ Real.sqrt 2) ∧
      (p < 1 → ‖invPowerMean p u z‖ ≤ 1)) ∧
    DifferentiableOn ℂ (invPowerMean p u)
      {z : Fin d → ℂ | ∀ k, |(z k).im| < Real.pi / (4 * max 1 p)} := by
  set θp : ℝ := Real.pi / (4 * max 1 p)
  have hθp_pos : 0 < θp := by dsimp only [θp]; positivity
  have hθp_le_pi4 : θp ≤ Real.pi / 4 := by
    dsimp only [θp]
    have hmax1 : 1 ≤ max 1 p := le_max_left 1 p
    have hden : 4 ≤ 4 * max 1 p := by linarith only [hmax1]
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hden
  have hθp_lt_pi2 : θp < Real.pi / 2 := by linarith only [hθp_le_pi4, Real.pi_pos]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  -- Core estimate on each term (1 + exp(u_k - z_k))^p
  have hterm_est : ∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ θp) →
      (∀ k, 1 ≤ (1 + Complex.exp ((u k : ℂ) - z k)).re ∧
            |Complex.arg (1 + Complex.exp ((u k : ℂ) - z k))| ≤ θp) ∧
      (1 ≤ p → 1 / Real.sqrt 2 ≤
        ((1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re) ∧
      (p < 1 → 1 ≤
        ((1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re) := by
    intro z hz
    have h1w : ∀ k : Fin d,
        1 ≤ (1 + Complex.exp ((u k : ℂ) - z k)).re ∧
        |Complex.arg (1 + Complex.exp ((u k : ℂ) - z k))| ≤ θp := by
      intro k
      set w : ℂ := Complex.exp ((u k : ℂ) - z k)
      have hw_re : w.re = Real.exp (u k - (z k).re) * Real.cos (-(z k).im) := by
        dsimp only [w]; rw [Complex.exp_re]; simp
      have hw_im : w.im = Real.exp (u k - (z k).re) * Real.sin (-(z k).im) := by
        dsimp only [w]; rw [Complex.exp_im]; simp
      have hzk := hz k
      have hzk_b := abs_le.mp hzk
      have hcos_pos : 0 < Real.cos (-(z k).im) := by
        rw [Real.cos_neg]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hzk_b.1, hθp_lt_pi2], by linarith only [hzk_b.2, hθp_lt_pi2]⟩
      have hw_re_pos : 0 < w.re := by rw [hw_re]; exact mul_pos (Real.exp_pos _) hcos_pos
      have h1w_re : 1 ≤ (1 + w).re := by simp; linarith only [hw_re_pos]
      have h1w_re_pos : 0 < (1 + w).re := by linarith only [h1w_re]
      have hw_cone : |w.im| ≤ Real.tan θp * w.re := by
        rw [hw_im, hw_re, abs_mul, abs_of_pos (Real.exp_pos _), Real.sin_neg, abs_neg, Real.cos_neg]
        have hcos_pos' : 0 < Real.cos (z k).im := by rwa [Real.cos_neg] at hcos_pos
        have htan_le : |Real.tan (z k).im| ≤ Real.tan θp := by
          rw [abs_le]
          have hlo := Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith only [hθp_pos, hθp_lt_pi2, Real.pi_pos], by linarith only [hθp_pos, hθp_lt_pi2, Real.pi_pos]⟩
            ⟨by linarith only [hzk_b.1, hθp_lt_pi2], by linarith only [hzk_b.2, hθp_lt_pi2]⟩ hzk_b.1
          have hhi := Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith only [hzk_b.1, hθp_lt_pi2], by linarith only [hzk_b.2, hθp_lt_pi2]⟩
            ⟨by linarith only [hθp_pos, hθp_lt_pi2, Real.pi_pos], by linarith only [hθp_pos, hθp_lt_pi2, Real.pi_pos]⟩ hzk_b.2
          rw [Real.tan_neg] at hlo
          exact ⟨hlo, hhi⟩
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos', div_le_iff₀ hcos_pos'] at htan_le
        have hmul := mul_le_mul_of_nonneg_left htan_le (le_of_lt (Real.exp_pos (u k - (z k).re)))
        linarith only [hmul]
      have htan_nn : 0 ≤ Real.tan θp := Real.tan_nonneg_of_nonneg_of_le_pi_div_two
        (le_of_lt hθp_pos) (le_of_lt hθp_lt_pi2)
      have h1w_cone : |(1 + w).im| ≤ Real.tan θp * (1 + w).re := by
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.add_re, Complex.one_re]
        linarith only [hw_cone, htan_nn]
      exact ⟨h1w_re, t10_abs_arg_le_of_re_pos_and_im_le (le_of_lt hθp_pos) hθp_lt_pi2 h1w_re_pos h1w_cone⟩
    have hre_avg : ((1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re =
        (1 / (d : ℝ)) * ∑ k : Fin d, ((1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re := by
      have h1d : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1d, Complex.re_ofReal_mul, Complex.re_sum]
    have hcpow_re : ∀ (ζ : ℂ), ζ ≠ 0 →
        (ζ ^ (p : ℂ)).re = ‖ζ‖ ^ p * Real.cos (p * Complex.arg ζ) := by
      intro ζ hζ
      rw [Complex.cpow_def_of_ne_zero hζ, Complex.exp_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
        Complex.log_im, mul_zero, sub_zero, Complex.mul_im, zero_add]
      rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hζ), mul_comm (Complex.arg ζ) p]
    refine ⟨h1w, ?_, ?_⟩
    · intro hp1
      rw [hre_avg]
      have hterm_lb : ∀ k : Fin d,
          1 / Real.sqrt 2 ≤ ((1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re := by
        intro k
        set ζ : ℂ := 1 + Complex.exp ((u k : ℂ) - z k)
        have hζ_re : 1 ≤ ζ.re := (h1w k).1
        have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0] at hζ_re; norm_num at hζ_re
        rw [hcpow_re ζ hζ_ne]
        have hnorm_ge1 : 1 ≤ ‖ζ‖ := le_trans hζ_re (Complex.re_le_norm ζ)
        have hrpow_ge1 : 1 ≤ ‖ζ‖ ^ p := Real.one_le_rpow hnorm_ge1 (le_of_lt hp)
        have hparg : |p * Complex.arg ζ| ≤ Real.pi / 4 := by
          rw [abs_mul, abs_of_pos hp]
          have h1 := mul_le_mul_of_nonneg_left (h1w k).2 (le_of_lt hp)
          have hθp_eq : θp = Real.pi / (4 * p) := by dsimp only [θp]; rw [max_eq_right hp1]
          rw [hθp_eq] at h1
          have hcancel : p * (Real.pi / (4 * p)) = Real.pi / 4 := by field_simp [ne_of_gt hp]
          linarith only [h1, hcancel]
        have hcos_ge : 1 / Real.sqrt 2 ≤ Real.cos (p * Complex.arg ζ) := by
          have habs := abs_le.mp hparg
          have hcos_eq : Real.cos (p * Complex.arg ζ) = Real.cos |p * Complex.arg ζ| := by
            rw [Real.cos_abs]
          rw [hcos_eq]
          have hanti := Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, le_trans hparg (by linarith only [Real.pi_pos])⟩
            ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hparg
          rw [Real.cos_pi_div_four] at hanti
          have hsq2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
            field_simp [ne_of_gt (Real.sqrt_pos.mpr two_pos)]
            exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          linarith only [hanti, hsq2]
        have hcos_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
        calc 1 / Real.sqrt 2 = 1 * (1 / Real.sqrt 2) := (one_mul _).symm
          _ ≤ ‖ζ‖ ^ p * Real.cos (p * Complex.arg ζ) :=
              mul_le_mul hrpow_ge1 hcos_ge hcos_nn (Real.rpow_nonneg (norm_nonneg _) p)
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm_lb k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (d : ℝ))
      have hcancel : (1 / (d : ℝ)) * ((d : ℝ) * (1 / Real.sqrt 2)) = 1 / Real.sqrt 2 := by
        field_simp [ne_of_gt hd_pos]
      linarith only [hmul, hcancel]
    · intro hp1
      rw [hre_avg]
      have hterm_lb : ∀ k : Fin d,
          1 ≤ ((1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re := by
        intro k
        set ζ : ℂ := 1 + Complex.exp ((u k : ℂ) - z k)
        have hζ_re : 1 ≤ ζ.re := (h1w k).1
        have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0] at hζ_re; norm_num at hζ_re
        rw [hcpow_re ζ hζ_ne]
        set φ : ℝ := |Complex.arg ζ|
        have hφ0 : 0 ≤ φ := abs_nonneg _
        have hφ_lt : φ < Real.pi / 2 := lt_of_le_of_lt (h1w k).2 hθp_lt_pi2
        have hcos_pos : 0 < Real.cos φ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ0, Real.pi_pos], hφ_lt⟩
        have hre_eq : ζ.re = ‖ζ‖ * Real.cos φ := by
          have := Complex.cos_arg hζ_ne
          rw [← Real.cos_abs (Complex.arg ζ)] at this
          field_simp [norm_ne_zero_iff.mpr hζ_ne] at this ⊢
          linarith only [this]
        have hnorm_ge : (Real.cos φ)⁻¹ ≤ ‖ζ‖ := by
          rw [inv_le_iff_one_le_mul₀' hcos_pos, mul_comm, ← hre_eq]
          exact hζ_re
        have hrpow_ge : (Real.cos φ ^ p)⁻¹ ≤ ‖ζ‖ ^ p := by
          rw [← Real.inv_rpow (le_of_lt hcos_pos)]
          exact Real.rpow_le_rpow (by positivity) hnorm_ge (le_of_lt hp)
        have hcos_p_ge : Real.cos φ ^ p ≤ Real.cos (p * Complex.arg ζ) := by
          have heq : Real.cos (p * Complex.arg ζ) = Real.cos (p * φ) := by
            rw [← Real.cos_abs (p * Complex.arg ζ), abs_mul, abs_of_pos hp]
          rw [heq]
          exact t10_rpow_cos_le_cos_mul p φ hp hp1 hφ0 hφ_lt
        have hprod := mul_le_mul hrpow_ge hcos_p_ge (Real.rpow_nonneg (le_of_lt hcos_pos) p)
          (Real.rpow_nonneg (norm_nonneg _) p)
        rw [inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hcos_pos p))] at hprod
        exact hprod
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm_lb k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (d : ℝ))
      have hcancel : (1 / (d : ℝ)) * ((d : ℝ) * 1) = 1 := by field_simp [ne_of_gt hd_pos]
      linarith only [hmul, hcancel]
  -- Norm bounds + DifferentiableOn
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨_, hge_big, hge_small⟩ := hterm_est z hz
    set A : ℂ := (1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)
    have hnorm_cpow : ∀ (hA : A ≠ 0), ‖A ^ (-(1 / (p : ℂ)))‖ = ‖A‖ ^ (-(1 / p)) := by
      intro hA
      rw [Complex.cpow_def_of_ne_zero hA, Complex.norm_exp]
      have hre_eq : (Complex.log A * -(1 / (p : ℂ))).re = -(1 / p) * Real.log ‖A‖ := by
        have h1 : -(1 / (p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]; ring
      rw [hre_eq, Real.rpow_def_of_pos (norm_pos_iff.mpr hA), mul_comm]
    refine ⟨fun hp1 => ?_, fun hp1 => ?_⟩
    · have hAre : 1 / Real.sqrt 2 ≤ A.re := hge_big hp1
      have hA_norm : 1 / Real.sqrt 2 ≤ ‖A‖ := le_trans hAre (Complex.re_le_norm A)
      have hA_ne : A ≠ 0 := by intro h0; rw [h0] at hAre; simp at hAre; linarith [Real.sqrt_pos.mpr two_pos]
      unfold invPowerMean
      change ‖A ^ (-(1 / (p : ℂ)))‖ ≤ Real.sqrt 2
      rw [hnorm_cpow hA_ne]
      have h1 : ‖A‖ ^ (-(1 / p)) ≤ (1 / Real.sqrt 2) ^ (-(1 / p)) := by
        rw [Real.rpow_neg (norm_nonneg A), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hA_norm (by positivity))
      have h2 : (1 / Real.sqrt 2) ^ (-(1 / p)) = (Real.sqrt 2) ^ (1 / p) := by
        rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      have h3 : (Real.sqrt 2) ^ (1 / p) ≤ Real.sqrt 2 := by
        have hsq_ge1 : 1 ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hinv_le1 : 1 / p ≤ 1 := (div_le_one hp).mpr hp1
        calc (Real.sqrt 2) ^ (1 / p) ≤ (Real.sqrt 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hsq_ge1 hinv_le1
          _ = Real.sqrt 2 := Real.rpow_one _
      linarith only [h1, h2, h3]
    · have hAre : 1 ≤ A.re := hge_small hp1
      have hA_norm : 1 ≤ ‖A‖ := le_trans hAre (Complex.re_le_norm A)
      have hA_ne : A ≠ 0 := by intro h0; rw [h0] at hAre; norm_num at hAre
      unfold invPowerMean
      change ‖A ^ (-(1 / (p : ℂ)))‖ ≤ 1
      rw [hnorm_cpow hA_ne, Real.rpow_neg (norm_nonneg A)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hA_norm (by positivity))
  · -- DifferentiableOn on the open polystrip
    intro z hz
    have hz_le : ∀ k, |(z k).im| ≤ θp := fun k => le_of_lt (hz k)
    obtain ⟨h1w, hge_big, hge_small⟩ := hterm_est z hz_le
    have hA_re_pos : 0 < ((1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - z k)) ^ (p : ℂ)).re := by
      by_cases hp1 : 1 ≤ p
      · exact lt_of_lt_of_le (by positivity) (hge_big hp1)
      · exact lt_of_lt_of_le zero_lt_one (hge_small (not_le.mp hp1))
    have hdiff_at : DifferentiableAt ℂ (invPowerMean p u) z := by
      unfold invPowerMean
      have hterm_diff : ∀ k : Fin d,
          DifferentiableAt ℂ (fun w : Fin d → ℂ => (1 + Complex.exp ((u k : ℂ) - w k)) ^ (p : ℂ)) z := by
        intro k
        have hinner : DifferentiableAt ℂ (fun w : Fin d → ℂ => 1 + Complex.exp ((u k : ℂ) - w k)) z := by
          have hcoord : DifferentiableAt ℂ (fun w : Fin d → ℂ => w k) z :=
            differentiableAt_pi.mp differentiableAt_id k
          exact (differentiableAt_const 1).add (((differentiableAt_const _).sub hcoord).cexp)
        have hslit : 1 + Complex.exp ((u k : ℂ) - z k) ∈ Complex.slitPlane :=
          Or.inl (by linarith only [(h1w k).1])
        exact hinner.cpow_const hslit
      have hsum_diff : DifferentiableAt ℂ
          (fun w : Fin d → ℂ => (1 / (d : ℂ)) * ∑ k : Fin d, (1 + Complex.exp ((u k : ℂ) - w k)) ^ (p : ℂ)) z :=
        (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun k _ => hterm_diff k)
      exact hsum_diff.cpow_const (Or.inl hA_re_pos)
    exact hdiff_at.differentiableWithinAt

-- Part 2: Exact Markov-clock recursion for Kooijman's parallel Synthesizing Unit
private lemma t10_part2 (d : ℕ) (y : Fin d → ℂ) (A : Finset (Fin d))
    (hA_card : 2 ≤ A.card) (hsum_ne : ∀ B ⊆ A, B.Nonempty → ∑ k ∈ B, y k ≠ 0) :
    suWaitingTime y A =
      (∑ k ∈ A, y k)⁻¹ * (1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k)) := by
  have hA_ne : ∑ k ∈ A, y k ≠ 0 :=
    hsum_ne A Finset.Subset.rfl (Finset.card_pos.mp (by omega))
  rw [eq_inv_mul_iff_mul_eq₀ hA_ne]
  unfold suWaitingTime
  set P : Finset (Finset (Fin d)) := A.powerset.filter Finset.Nonempty
  -- Expand RHS sum by swapping order of summation over k ∈ A and B ∈ P
  have hrhs_swap : ∑ k ∈ A, y k * ∑ B ∈ (A.erase k).powerset.filter Finset.Nonempty,
      (-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹ =
      ∑ B ∈ P, (∑ k ∈ A \ B, y k) * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹) := by
    have h1 : ∑ k ∈ A, y k * ∑ B ∈ (A.erase k).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹ =
        ∑ k ∈ A, ∑ B ∈ P,
          if k ∉ B then y k * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun B _ => rfl
      ext B
      simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      tauto
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp [Finset.mem_sdiff]
  rw [hrhs_swap, Finset.mul_sum]
  have hdiff : (∑ B ∈ P, (∑ k ∈ A, y k) * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹)) -
      (∑ B ∈ P, (∑ k ∈ A \ B, y k) * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹)) = 1 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ B ∈ P,
        (∑ k ∈ A, y k) * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹) -
        (∑ k ∈ A \ B, y k) * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹) =
          (-1 : ℂ) ^ (B.card + 1) := by
      intro B hB
      have hBsub : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have hBne : B.Nonempty := (Finset.mem_filter.mp hB).2
      have hsumB : ∑ k ∈ A, y k = (∑ k ∈ A \ B, y k) + ∑ k ∈ B, y k :=
        (Finset.sum_sdiff hBsub).symm
      have hB_nz : ∑ j ∈ B, y j ≠ 0 := hsum_ne B hBsub hBne
      rw [← sub_mul, hsumB, add_sub_cancel_left]
      calc (∑ j ∈ B, y j) * ((-1 : ℂ) ^ (B.card + 1) * (∑ j ∈ B, y j)⁻¹)
          = (-1 : ℂ) ^ (B.card + 1) * ((∑ j ∈ B, y j) * (∑ j ∈ B, y j)⁻¹) := by ring
        _ = (-1 : ℂ) ^ (B.card + 1) := by rw [mul_inv_cancel₀ hB_nz, mul_one]
    rw [Finset.sum_congr rfl hterm]
    -- Show ∑_{B ⊆ A, B ≠ ∅} (-1)^{|B|+1} = 1
    have hpow_sum : ∑ B ∈ A.powerset, (-1 : ℂ) ^ B.card = 0 := by
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      induction A using Finset.induction_on with
      | empty => simp at hne
      | insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image (fun X hX Y hY hXY => by
            have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
            have haY : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
            ext z
            have hz := Finset.ext_iff.mp hXY z
            simp only [Finset.mem_insert] at hz
            constructor
            · intro hzX
              rcases hz.mp (Or.inr hzX) with rfl | hzY
              · exact absurd hzX haX
              · exact hzY
            · intro hzY
              rcases hz.mpr (Or.inr hzY) with rfl | hzX
              · exact absurd hzY haY
              · exact hzX)]
          have hcard : ∀ X ∈ s.powerset, (-1 : ℂ) ^ (insert a X).card = -((-1 : ℂ) ^ X.card) := by
            intro X hX
            have haX : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
            rw [Finset.card_insert_of_notMem haX, pow_succ]; ring
          rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
        · rw [Finset.disjoint_left]
          intro X hX hXimg
          obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hXimg
          exact ha (Finset.mem_powerset.mp hX (Finset.mem_insert_self a Y))
    have hsplit : A.powerset = insert ∅ P := by
      ext B; simp only [P, Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hB; by_cases h : B = ∅
        · exact Or.inl h
        · exact Or.inr ⟨hB, Finset.nonempty_iff_ne_empty.mpr h⟩
      · rintro (rfl | ⟨hB, _⟩)
        · exact Finset.empty_subset A
        · exact hB
    have hempty_not : (∅ : Finset (Fin d)) ∉ P := by simp [P]
    rw [hsplit, Finset.sum_insert hempty_not, Finset.card_empty, pow_zero] at hpow_sum
    have hneg : ∑ B ∈ P, (-1 : ℂ) ^ (B.card + 1) = -(∑ B ∈ P, (-1 : ℂ) ^ B.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B _ => by rw [pow_succ]; ring
    rw [hneg]
    linear_combination -hpow_sum
  linear_combination hdiff

-- Helper: sum of complex numbers in closed cone {Re > 0, |Im| ≤ tan θ * Re} stays in the cone
private lemma t10_sum_cone {ι : Type*} (s : Finset ι) (f : ι → ℂ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ |Complex.arg (f i)| ≤ θ) :
    (∑ i ∈ s, f i) ≠ 0 ∧ |Complex.arg (∑ i ∈ s, f i)| ≤ θ := by
  have hre : 0 < (∑ i ∈ s, f i).re := by
    rw [Complex.re_sum]
    exact Finset.sum_pos (fun i hi => (t10_cone_of_abs_arg_le hθpi (hf i hi).1 (hf i hi).2).1) hs
  have hne : (∑ i ∈ s, f i) ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have him : |(∑ i ∈ s, f i).im| ≤ Real.tan θ * (∑ i ∈ s, f i).re := by
    rw [Complex.im_sum, Complex.re_sum, Finset.mul_sum]
    calc |∑ i ∈ s, (f i).im|
        ≤ ∑ i ∈ s, |(f i).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, Real.tan θ * (f i).re :=
          Finset.sum_le_sum fun i hi => (t10_cone_of_abs_arg_le hθpi (hf i hi).1 (hf i hi).2).2
  exact ⟨hne, t10_abs_arg_le_of_re_pos_and_im_le hθ0 hθpi hre him⟩

-- Helper: |arg(w₁ * w₂)| ≤ α + β when α + β < π
private lemma t10_abs_arg_mul_le {w₁ w₂ : ℂ} {α β : ℝ}
    (h1 : |Complex.arg w₁| ≤ α) (h2 : |Complex.arg w₂| ≤ β) (hsum : α + β < Real.pi) :
    |Complex.arg (w₁ * w₂)| ≤ α + β := by
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  have hmem : Complex.arg w₁ + Complex.arg w₂ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith only [hb1.1, hb2.1, hsum], by linarith only [hb1.2, hb2.2, hsum]⟩
  by_cases hw1 : w₁ = 0
  · simp [hw1]; linarith only [abs_nonneg (Complex.arg w₁), abs_nonneg (Complex.arg w₂), h1, h2]
  · by_cases hw2 : w₂ = 0
    · simp [hw2]; linarith only [abs_nonneg (Complex.arg w₁), abs_nonneg (Complex.arg w₂), h1, h2]
    · have hpolar1 : w₁ = (‖w₁‖ : ℂ) * (Complex.cos (Complex.arg w₁) + Complex.sin (Complex.arg w₁) * Complex.I) :=
        (Complex.norm_mul_cos_add_sin_mul_I w₁).symm
      have hpolar2 : w₂ = (‖w₂‖ : ℂ) * (Complex.cos (Complex.arg w₂) + Complex.sin (Complex.arg w₂) * Complex.I) :=
        (Complex.norm_mul_cos_add_sin_mul_I w₂).symm
      have hprod : w₁ * w₂ = ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) *
          (Complex.cos ((Complex.arg w₁ + Complex.arg w₂ : ℝ) : ℂ) +
            Complex.sin ((Complex.arg w₁ + Complex.arg w₂ : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [hpolar1, hpolar2]
        rw [Complex.ofReal_add, Complex.cos_add, Complex.sin_add]
        push_cast
        linear_combination (‖w₁‖ : ℂ) * (‖w₂‖ : ℂ) *
          Complex.sin (Complex.arg w₁) * Complex.sin (Complex.arg w₂) * Complex.I_sq
      rw [hprod, Complex.arg_real_mul _ (mul_pos (norm_pos_iff.mpr hw1) (norm_pos_iff.mpr hw2)),
        Complex.arg_cos_add_sin_mul_I hmem]
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

-- Helper: |arg(w⁻¹)| = |arg w| when |arg w| < π
private lemma t10_abs_arg_inv_le {w : ℂ} {α : ℝ}
    (h1 : |Complex.arg w| ≤ α) (hα : α < Real.pi) :
    |Complex.arg w⁻¹| ≤ α := by
  by_cases hw : w = 0
  · simp [hw]; exact le_trans (abs_nonneg _) h1
  · have harg_ne : Complex.arg w ≠ Real.pi := by
      have := (abs_le.mp h1).2; linarith only [this, hα]
    rw [Complex.arg_inv]
    simp only [harg_ne, ↓reduceIte, abs_neg]
    exact h1

-- Part 3: Cone-angle induction and linear-in-d polystrip bound |F_SU^(d)| ≤ 1 + holomorphicity
private lemma t10_part3 (d : ℕ) (hd : 1 ≤ d) (u : Fin d → ℝ) :
    (∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ Real.pi / (2 * (2 * (d : ℝ) - 1))) →
      1 ≤ (1 + suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re ∧
      ‖kooijmanSU u z‖ ≤ 1) ∧
    DifferentiableOn ℂ (kooijmanSU u)
      {z : Fin d → ℂ | ∀ k, |(z k).im| < Real.pi / (2 * (2 * (d : ℝ) - 1))} := by
  set θ : ℝ := Real.pi / (2 * (2 * (d : ℝ) - 1))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2dm1 : 1 ≤ 2 * (d : ℝ) - 1 := by linarith only [hd1]
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_d : (2 * (d : ℝ) - 1) * θ = Real.pi / 2 := by
    dsimp only [θ]; field_simp [show 2 * (d : ℝ) - 1 ≠ 0 by linarith only [h2dm1]]
  have hcone_y : ∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ θ) →
      ∀ k : Fin d, Complex.exp (z k - (u k : ℂ)) ≠ 0 ∧
        |Complex.arg (Complex.exp (z k - (u k : ℂ)))| ≤ θ := by
    intro z hz k
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    have him : (z k - (u k : ℂ)).im = (z k).im := by simp
    have hlt_pi : θ < Real.pi := by
      have : θ ≤ Real.pi / 2 := by
        dsimp only [θ]
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) two_pos (by linarith only [h2dm1])
      linarith only [this, Real.pi_pos]
    have hmem : (z k - (u k : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [him]
      have hb := abs_le.mp (hz k)
      exact ⟨by linarith only [hb.1, hlt_pi], by linarith only [hb.2, hlt_pi]⟩
    have hexp_polar : Complex.exp (z k - (u k : ℂ)) =
        ((Real.exp (z k - (u k : ℂ)).re : ℝ) : ℂ) *
          (Complex.cos ((z k).im : ℂ) + Complex.sin ((z k).im : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_re_mul_sin_add_cos, him, Complex.ofReal_exp]
    rw [hexp_polar, Complex.arg_real_mul _ (Real.exp_pos _),
      Complex.arg_cos_add_sin_mul_I (by rwa [him] at hmem)]
    exact hz k
  -- Cone-angle induction on subset size m = A.card (1 ≤ m ≤ d)
  have hind : ∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ θ) →
      ∀ (m : ℕ), 1 ≤ m → m ≤ d →
        ∀ (A : Finset (Fin d)), A.card = m →
          suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) A ≠ 0 ∧
          |Complex.arg (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) A)| ≤
            (2 * (m : ℝ) - 1) * θ := by
    intro z hz m
    let y : Fin d → ℂ := fun k => Complex.exp (z k - (u k : ℂ))
    have hy : ∀ k : Fin d, y k ≠ 0 ∧ |Complex.arg (y k)| ≤ θ := hcone_y z hz
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmd A hAcard
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hAcard
        have hsu1 : suWaitingTime y {k} = (y k)⁻¹ := by
          unfold suWaitingTime
          have hfilt : ({k} : Finset (Fin d)).powerset.filter Finset.Nonempty = {{k}} := by
            ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
              Finset.subset_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl, hne⟩
              · simp at hne
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, Finset.singleton_nonempty k⟩
          rw [hfilt, Finset.sum_singleton, Finset.card_singleton, Finset.sum_singleton]
          norm_num
        rw [hsu1]
        have hθ_lt_pi : θ < Real.pi := by
          have : θ ≤ Real.pi / 2 := by
            dsimp only [θ]; exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) two_pos (by linarith only [h2dm1])
          linarith only [this, Real.pi_pos]
        refine ⟨inv_ne_zero (hy k).1, ?_⟩
        have h1 : (2 * ((1 : ℕ) : ℝ) - 1) * θ = θ := by norm_num
        rw [h1]
        exact t10_abs_arg_inv_le (hy k).2 hθ_lt_pi
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hA2 : 2 ≤ A.card := by omega
        have hθ_lt_pi2 : θ < Real.pi / 2 := by
          have hlt : (1 : ℝ) < 2 * (d : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
            linarith only [this]
          have h1 : θ < Real.pi / 2 := by
            dsimp only [θ]
            rw [div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith only [Real.pi_pos, hlt]
          exact h1
        have hsub_ne : ∀ B ⊆ A, B.Nonempty → ∑ k ∈ B, y k ≠ 0 := fun B _ hBne =>
          (t10_sum_cone B y (le_of_lt hθ_pos) hθ_lt_pi2 hBne fun k _ => hy k).1
        rw [t10_part2 d y A hA2 hsub_ne]
        set α : ℝ := (2 * (m : ℝ)) * θ
        have hα_pos : 0 ≤ α := by dsimp only [α]; positivity
        have hα_lt_pi2 : α < Real.pi / 2 := by
          have hle : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hmd
          have hlt : 2 * (m : ℝ) < 2 * (d : ℝ) - 1 := by linarith only [hle]
          calc α = (2 * (m : ℝ)) * θ := rfl
            _ < (2 * (d : ℝ) - 1) * θ := mul_lt_mul_of_pos_right hlt hθ_pos
            _ = Real.pi / 2 := hθ_d
        have hα_lt_pi : α < Real.pi := by linarith only [hα_lt_pi2, Real.pi_pos]
        have hterm_cone : ∀ k ∈ A,
            y k * suWaitingTime y (A.erase k) ≠ 0 ∧
            |Complex.arg (y k * suWaitingTime y (A.erase k))| ≤ α := by
          intro k hk
          have herase_card : (A.erase k).card = m := by
            rw [Finset.card_erase_of_mem hk, hAcard]; omega
          obtain ⟨hM_ne, hM_arg⟩ := ih hm1 (by omega) (A.erase k) herase_card
          refine ⟨mul_ne_zero (hy k).1 hM_ne, ?_⟩
          have hsum_eq : θ + (2 * (m : ℝ) - 1) * θ = α := by dsimp only [α]; ring
          rw [← hsum_eq]
          exact t10_abs_arg_mul_le (hy k).2 hM_arg (by linarith only [hsum_eq, hα_lt_pi])
        have hsum_inner := t10_sum_cone A (fun k => y k * suWaitingTime y (A.erase k))
          hα_pos hα_lt_pi2 (Finset.card_pos.mp (by omega)) hterm_cone
        have h1_cone : (1 : ℂ) ≠ 0 ∧ |Complex.arg (1 : ℂ)| ≤ α := by
          simp [hα_pos]
        have hnum_re : 0 < (1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k)).re := by
          have h1 := (t10_cone_of_abs_arg_le hα_lt_pi2 hsum_inner.1 hsum_inner.2).1
          simp only [Complex.add_re, Complex.one_re]; linarith only [h1]
        have hnum_ne : (1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k)) ≠ 0 := by
          intro h0; rw [h0] at hnum_re; simp at hnum_re
        have hnum_im : |(1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k)).im| ≤
            Real.tan α * (1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k)).re := by
          have h1 := (t10_cone_of_abs_arg_le hα_lt_pi2 hsum_inner.1 hsum_inner.2).2
          have htan_nn : 0 ≤ Real.tan α :=
            Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα_pos (le_of_lt hα_lt_pi2)
          simp only [Complex.add_im, Complex.one_im, zero_add, Complex.add_re, Complex.one_re]
          linarith only [h1, htan_nn]
        have hnum_arg : |Complex.arg (1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k))| ≤ α :=
          t10_abs_arg_le_of_re_pos_and_im_le hα_pos hα_lt_pi2 hnum_re hnum_im
        have hden := t10_sum_cone A y (le_of_lt hθ_pos) hθ_lt_pi2 (Finset.card_pos.mp (by omega))
          (fun k _ => hy k)
        have hden_inv_arg : |Complex.arg (∑ k ∈ A, y k)⁻¹| ≤ θ :=
          t10_abs_arg_inv_le hden.2 (by linarith only [hθ_lt_pi2, Real.pi_pos])
        refine ⟨mul_ne_zero (inv_ne_zero hden.1) hnum_ne, ?_⟩
        have htot_eq : θ + α = (2 * ((m + 1 : ℕ) : ℝ) - 1) * θ := by
          dsimp only [α]; push_cast; ring
        have htot_lt_pi : θ + α < Real.pi := by
          have hle : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
          have h1 : (2 * ((m + 1 : ℕ) : ℝ) - 1) * θ ≤ (2 * (d : ℝ) - 1) * θ :=
            mul_le_mul_of_nonneg_right (by linarith only [hle]) (le_of_lt hθ_pos)
          linarith only [htot_eq, h1, hθ_d, Real.pi_pos]
        rw [← htot_eq]
        exact t10_abs_arg_mul_le hden_inv_arg hnum_arg htot_lt_pi
  refine ⟨fun z hz => ?_, ?_⟩
  · have hM := hind z hz d hd le_rfl Finset.univ (by simp)
    rw [hθ_d] at hM
    have hM_re_nn : 0 ≤ (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re := by
      have hbounds := abs_le.mp hM.2
      have hcos_nn : 0 ≤ Real.cos (Complex.arg (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ)) :=
        Real.cos_nonneg_of_mem_Icc hbounds
      have hcos_eq := Complex.cos_arg hM.1
      have hre_eq : (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re =
          ‖suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ‖ *
            Real.cos (Complex.arg (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ)) := by
        field_simp [norm_ne_zero_iff.mpr hM.1] at hcos_eq ⊢
        linarith only [hcos_eq]
      rw [hre_eq]
      exact mul_nonneg (norm_nonneg _) hcos_nn
    have h1M_re : 1 ≤ (1 + suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith only [hM_re_nn]
    refine ⟨h1M_re, ?_⟩
    unfold kooijmanSU
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_trans h1M_re (Complex.re_le_norm _))
  · -- DifferentiableOn on the open polystrip
    intro z hz
    have hz_le : ∀ k, |(z k).im| ≤ θ := fun k => le_of_lt (hz k)
    have hM := hind z hz_le d hd le_rfl Finset.univ (by simp)
    rw [hθ_d] at hM
    have h1M_ne : 1 + suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ ≠ 0 := by
      have hbounds := abs_le.mp hM.2
      have hcos_nn : 0 ≤ Real.cos (Complex.arg (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ)) :=
        Real.cos_nonneg_of_mem_Icc hbounds
      have hcos_eq := Complex.cos_arg hM.1
      have hre_eq : (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re =
          ‖suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ‖ *
            Real.cos (Complex.arg (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ)) := by
        field_simp [norm_ne_zero_iff.mpr hM.1] at hcos_eq ⊢
        linarith only [hcos_eq]
      have hre_ge1 : 1 ≤ (1 + suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re := by
        simp only [Complex.add_re, Complex.one_re]
        have hnn : 0 ≤ (suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re := by
          rw [hre_eq]; exact mul_nonneg (norm_nonneg _) hcos_nn
        linarith only [hnn]
      intro h0; rw [h0] at hre_ge1; norm_num at hre_ge1
    have hy_re_pos : ∀ k : Fin d, 0 < (Complex.exp (z k - (u k : ℂ))).re := by
      intro k
      rw [Complex.exp_re]
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      have hlt_pi2 : |(z k).im| < Real.pi / 2 := by
        have hle : θ ≤ Real.pi / 2 := by
          dsimp only [θ]; exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) two_pos (by linarith only [h2dm1])
        exact lt_of_lt_of_le (hz k) hle
      have hb := abs_lt.mp hlt_pi2
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hb)
    have hdiff_M : DifferentiableAt ℂ
        (fun w : Fin d → ℂ => suWaitingTime (fun k => Complex.exp (w k - (u k : ℂ))) Finset.univ) z := by
      unfold suWaitingTime
      refine DifferentiableAt.fun_sum fun B hB => ?_
      have hBne : B.Nonempty := (Finset.mem_filter.mp hB).2
      have hsum_ne : (∑ k ∈ B, Complex.exp (z k - (u k : ℂ))) ≠ 0 := by
        have hre : 0 < (∑ k ∈ B, Complex.exp (z k - (u k : ℂ))).re := by
          rw [Complex.re_sum]; exact Finset.sum_pos (fun k _ => hy_re_pos k) hBne
        intro h0; rw [h0] at hre; simp at hre
      have hsum_diff : DifferentiableAt ℂ (fun w : Fin d → ℂ => ∑ k ∈ B, Complex.exp (w k - (u k : ℂ))) z := by
        have hind_sum : ∀ s : Finset (Fin d),
            DifferentiableAt ℂ (fun w : Fin d → ℂ => ∑ k ∈ s, Complex.exp (w k - (u k : ℂ))) z := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [differentiableAt_const]
          | insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hid : DifferentiableAt ℂ (fun w : Fin d → ℂ => w) z := differentiableAt_id
            have hcoord : DifferentiableAt ℂ (fun w : Fin d → ℂ => w a) z := differentiableAt_pi.mp hid a
            have hterm : DifferentiableAt ℂ (fun w : Fin d → ℂ => Complex.exp (w a - (u a : ℂ))) z :=
              (hcoord.fun_sub (differentiableAt_const (u a : ℂ))).cexp
            exact hterm.fun_add ih
        exact hind_sum B
      exact (differentiableAt_const _).mul (hsum_diff.inv hsum_ne)
    have hdiff : DifferentiableAt ℂ (kooijmanSU u) z := by
      unfold kooijmanSU
      exact ((differentiableAt_const 1).add hdiff_M).inv h1M_ne
    exact hdiff.differentiableWithinAt

theorem t10_smooth_colimitation_and_kooijman_su_polystrip :
    (∀ (d : ℕ), 1 ≤ d → ∀ (p : ℝ), 0 < p → ∀ (u : Fin d → ℝ),
      (∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ Real.pi / (4 * max 1 p)) →
        (1 ≤ p → ‖invPowerMean p u z‖ ≤ Real.sqrt 2) ∧
        (p < 1 → ‖invPowerMean p u z‖ ≤ 1)) ∧
      DifferentiableOn ℂ (invPowerMean p u)
        {z : Fin d → ℂ | ∀ k, |(z k).im| < Real.pi / (4 * max 1 p)}) ∧
    (∀ (d : ℕ) (y : Fin d → ℂ) (A : Finset (Fin d)),
      2 ≤ A.card → (∀ B ⊆ A, B.Nonempty → ∑ k ∈ B, y k ≠ 0) →
      suWaitingTime y A =
        (∑ k ∈ A, y k)⁻¹ * (1 + ∑ k ∈ A, y k * suWaitingTime y (A.erase k))) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (u : Fin d → ℝ),
      (∀ (z : Fin d → ℂ), (∀ k, |(z k).im| ≤ Real.pi / (2 * (2 * (d : ℝ) - 1))) →
        1 ≤ (1 + suWaitingTime (fun k => Complex.exp (z k - (u k : ℂ))) Finset.univ).re ∧
        ‖kooijmanSU u z‖ ≤ 1) ∧
      DifferentiableOn ℂ (kooijmanSU u)
        {z : Fin d → ℂ | ∀ k, |(z k).im| < Real.pi / (2 * (2 * (d : ℝ) - 1))}) :=
  ⟨t10_part1, t10_part2, t10_part3⟩

end PlanktonZolotarev
