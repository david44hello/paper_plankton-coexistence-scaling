-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.sinh x < 0 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp x < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma card_erase_filter_lt {N : ℕ} (i : Fin N) :
    ((Finset.univ.erase i).filter (fun j : Fin N => j < i)).card = i.val := by
  rw [← Finset.card_range i.val]
  refine Finset.card_bij (fun (j : Fin N) _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def] at hj
    exact Finset.mem_range.mpr hj.2
  · intro j₁ _ j₂ _ heq
    exact Fin.ext heq
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨⟨m, lt_trans hm i.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def]
    exact ⟨Fin.ne_of_lt hm, hm⟩

/-! ## Elementary Hyperbolic & Monod Identities -/

lemma monod_pos {K r : ℝ} (hK : 0 < K) (hr : 0 < r) : 0 < monod K r :=
  div_pos hr (add_pos hK hr)

lemma monod_lt_one {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) : monod K r < 1 := by
  unfold monod
  rw [div_lt_one (by linarith)]
  linarith

lemma monod_strictMono {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (monod K) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  unfold monod
  have h1 : 0 < K + r₁ := by linarith [Set.mem_Ioi.mp hr₁]
  have h2 : 0 < K + r₂ := by linarith [Set.mem_Ioi.mp hr₂]
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

lemma monod_mem_Icc {a b K r : ℝ} (ha : 0 < a) (hK : 0 < K) (hr : r ∈ Set.Icc a b) :
    monod K r ∈ Set.Icc (monod K a) (monod K b) := by
  constructor
  · by_cases h : a = r
    · subst h; exact le_rfl
    · exact le_of_lt (monod_strictMono hK ha (lt_of_lt_of_le ha hr.1) (lt_of_le_of_ne hr.1 h))
  · by_cases h : r = b
    · subst h; exact le_rfl
    · exact le_of_lt (monod_strictMono hK (lt_of_lt_of_le ha hr.1)
        (lt_of_lt_of_le ha (le_trans hr.1 hr.2)) (lt_of_le_of_ne hr.2 h))

lemma monodRange_eq_div {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    monodRange a b K = K * (b - a) / ((K + a) * (K + b)) := by
  unfold monodRange monod
  have h1 : K + a ≠ 0 := by linarith
  have h2 : K + b ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

lemma monodRange_pos {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    0 < monodRange a b K := by
  rw [monodRange_eq_div ha hab hK]
  exact div_pos (mul_pos hK (sub_pos.mpr hab)) (mul_pos (by linarith) (by linarith))

lemma hypHalfSpan_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < hypHalfSpan a b := by
  unfold hypHalfSpan
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  exact mul_pos (by norm_num) (Real.log_pos hba)

lemma hypCoord_mem_Ioo {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    0 < hypCoord a b K ∧ hypCoord a b K < hypHalfSpan a b := by
  unfold hypCoord hypHalfSpan
  have hKa : 0 < K + a := by linarith
  have hKb : 0 < K + b := by linarith
  have h1 : 1 < (K + b) / (K + a) := (one_lt_div hKa).mpr (by linarith)
  have h2 : (K + b) / (K + a) < b / a := by
    rw [div_lt_div_iff₀ hKa ha]
    nlinarith
  exact ⟨mul_pos (by norm_num) (Real.log_pos h1),
    mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hKb hKa) h2) (by norm_num)⟩

lemma hypCoord_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (hypCoord a b) (Set.Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  unfold hypCoord
  have h1 : 0 < K₁ + a := by linarith [Set.mem_Ioi.mp hK₁]
  have h2 : 0 < K₂ + a := by linarith [Set.mem_Ioi.mp hK₂]
  have hfrac : (K₂ + b) / (K₂ + a) < (K₁ + b) / (K₁ + a) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos (by linarith [Set.mem_Ioi.mp hK₂]) h2) hfrac) (by norm_num)

lemma monodRange_eq_hypRange {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    monodRange a b K = hypRange (hypHalfSpan a b) (hypCoord a b K) := by
  rw [monodRange_eq_div ha hab hK]
  unfold hypRange hypHalfSpan hypCoord
  set L := (1 / 2 : ℝ) * Real.log (b / a)
  set θ := (1 / 2 : ℝ) * Real.log ((K + b) / (K + a))
  have hb : 0 < b := lt_trans ha hab
  have hKa : 0 < K + a := by linarith
  have hKb : 0 < K + b := by linarith
  have he2L : Real.exp (2 * L) = b / a := by
    have : 2 * L = Real.log (b / a) := by ring
    rw [this, Real.exp_log (div_pos hb ha)]
  have he2θ : Real.exp (2 * θ) = (K + b) / (K + a) := by
    have : 2 * θ = Real.log ((K + b) / (K + a)) := by ring
    rw [this, Real.exp_log (div_pos hKb hKa)]
  have heL_pos : 0 < Real.exp L := Real.exp_pos L
  have heθ_pos : 0 < Real.exp θ := Real.exp_pos θ
  have hsinhL_pos : 0 < Real.sinh L := by
    have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos ((one_lt_div ha).mpr hab))
    exact sinh_pos_of_pos hL
  rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq]
  have hnum :
      2 * ((Real.exp θ - Real.exp (-θ)) / 2) *
        ((Real.exp (L - θ) - Real.exp (-(L - θ))) / 2) =
      (Real.exp (2 * L) + 1 - Real.exp (2 * θ) - Real.exp (2 * L) / Real.exp (2 * θ)) /
        (2 * Real.exp L) := by
    have h1 : Real.exp (-θ) = (Real.exp θ)⁻¹ := Real.exp_neg θ
    have h2 : Real.exp (L - θ) = Real.exp L / Real.exp θ := Real.exp_sub L θ
    have h3 : Real.exp (-(L - θ)) = Real.exp θ / Real.exp L := by
      rw [neg_sub, Real.exp_sub]
    have h4 : Real.exp (2 * L) = Real.exp L * Real.exp L := by
      rw [two_mul, Real.exp_add]
    have h5 : Real.exp (2 * θ) = Real.exp θ * Real.exp θ := by
      rw [two_mul, Real.exp_add]
    rw [h1, h2, h3, h4, h5]
    field_simp [ne_of_gt heL_pos, ne_of_gt heθ_pos]
    ring
  have hden : (Real.exp L - Real.exp (-L)) / 2 = (Real.exp (2 * L) - 1) / (2 * Real.exp L) := by
    rw [Real.exp_neg, show Real.exp (2 * L) = Real.exp L * Real.exp L by rw [two_mul, Real.exp_add]]
    field_simp [ne_of_gt heL_pos]
  rw [hnum, hden]
  have h2eL : 2 * Real.exp L ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ h2eL, he2L, he2θ]
  have hba : b / a - 1 ≠ 0 := by
    have : 1 < b / a := (one_lt_div ha).mpr hab
    linarith
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hKa, ne_of_gt hKb, hba]
  ring

lemma cothHalfAbs_pos {x : ℝ} (hx : x ≠ 0) : 0 < cothHalfAbs x := by
  unfold cothHalfAbs
  have habs : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) (by norm_num)
  exact div_pos (Real.cosh_pos _) (sinh_pos_of_pos habs)

lemma tanhHalfAbs_pos {x : ℝ} (hx : x ≠ 0) : 0 < tanhHalfAbs x := by
  unfold tanhHalfAbs
  have habs : 0 < |x| / 2 := div_pos (abs_pos.mpr hx) (by norm_num)
  exact div_pos (sinh_pos_of_pos habs) (Real.cosh_pos _)

lemma cothHalfAbs_mul_tanhHalfAbs {x : ℝ} (hx : x ≠ 0) :
    cothHalfAbs x * tanhHalfAbs x = 1 := by
  unfold cothHalfAbs tanhHalfAbs
  have h1 : Real.sinh (|x| / 2) ≠ 0 := ne_of_gt (sinh_pos_of_pos (div_pos (abs_pos.mpr hx) (by norm_num)))
  have h2 : Real.cosh (|x| / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [h1, h2]

lemma boxWeight_pos {S : ℕ} {a b : ℝ} {K : Fin S → ℝ}
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) (hinj : Function.Injective K) (i : Fin S) :
    0 < boxWeight a b K i := by
  unfold boxWeight hypBoxWeight
  rw [← monodRange_eq_hypRange ha hab (hK i)]
  apply mul_pos (div_pos (by norm_num) (monodRange_pos ha hab (hK i)))
  apply Finset.prod_pos
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hKne : K i ≠ K j := fun h => hne (hinj h.symm)
  have hθne : hypCoord a b (K i) ≠ hypCoord a b (K j) := by
    intro h
    rcases lt_or_gt_of_ne hKne with hlt | hgt
    · exact ne_of_gt (hypCoord_strictAnti ha hab (hK i) (hK j) hlt) h
    · exact ne_of_lt (hypCoord_strictAnti ha hab (hK j) (hK i) hgt) h
  exact cothHalfAbs_pos (sub_ne_zero.mpr hθne)

lemma boxWeightSum_pos {S : ℕ} (hS : 1 ≤ S) {a b : ℝ} {K : Fin S → ℝ}
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) (hinj : Function.Injective K) :
    0 < boxWeightSum a b K := by
  unfold boxWeightSum
  have hne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => boxWeight_pos ha hab hK hinj i) hne

/-! ## Blaschke Partial-Fraction Construction & Rational Chebyshev Function -/

private noncomputable def blaschkeW (a b K : ℝ) : ℝ :=
  Real.tanh (hypCoord a b K / 2)

private lemma blaschkeW_mem_Ioo {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    0 < blaschkeW a b K ∧ blaschkeW a b K < 1 := by
  unfold blaschkeW
  have hθ : 0 < hypCoord a b K := (hypCoord_mem_Ioo ha hab hK).1
  have h2 : 0 < hypCoord a b K / 2 := by linarith
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · exact div_pos (sinh_pos_of_pos h2) (Real.cosh_pos _)
  · rw [div_lt_one (Real.cosh_pos _)]
    have hneg : 0 < Real.exp (-(hypCoord a b K / 2)) := Real.exp_pos _
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith

private lemma blaschkeW_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (blaschkeW a b) (Set.Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  unfold blaschkeW
  have hθ : hypCoord a b K₂ < hypCoord a b K₁ := hypCoord_strictAnti ha hab hK₁ hK₂ hlt
  have h2 : hypCoord a b K₂ / 2 < hypCoord a b K₁ / 2 := by linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have hsub : Real.sinh (hypCoord a b K₁ / 2 - hypCoord a b K₂ / 2) =
      Real.sinh (hypCoord a b K₁ / 2) * Real.cosh (hypCoord a b K₂ / 2) -
      Real.cosh (hypCoord a b K₁ / 2) * Real.sinh (hypCoord a b K₂ / 2) := Real.sinh_sub _ _
  have hpos : 0 < Real.sinh (hypCoord a b K₁ / 2 - hypCoord a b K₂ / 2) :=
    sinh_pos_of_pos (sub_pos.mpr h2)
  linarith

private lemma one_add_w_sq_div_two_w {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    (1 + (blaschkeW a b K) ^ 2) / (2 * blaschkeW a b K) = (2 * K + a + b) / (b - a) := by
  set θ := hypCoord a b K
  set w := blaschkeW a b K
  have hw0 : 0 < w := (blaschkeW_mem_Ioo ha hab hK).1
  have hKa : 0 < K + a := by linarith
  have hKb : 0 < K + b := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have he2θ : Real.exp (2 * θ) = (K + b) / (K + a) := by
    have : 2 * θ = Real.log ((K + b) / (K + a)) := by unfold θ hypCoord; ring
    rw [this, Real.exp_log (div_pos hKb hKa)]
  have h1 : (1 + w ^ 2) / (2 * w) = Real.cosh θ / Real.sinh θ := by
    have hw_def : w = Real.sinh (θ / 2) / Real.cosh (θ / 2) := by
      unfold w blaschkeW; rw [Real.tanh_eq_sinh_div_cosh]
    rw [hw_def]
    have hc : Real.cosh (θ / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hs : Real.sinh (θ / 2) ≠ 0 :=
      ne_of_gt (sinh_pos_of_pos (div_pos (hypCoord_mem_Ioo ha hab hK).1 (by norm_num)))
    have h2s : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
      have := Real.sinh_two_mul (θ / 2); rwa [mul_div_cancel₀ _ (by norm_num)] at this
    have h2c : Real.cosh θ = (Real.cosh (θ / 2)) ^ 2 + (Real.sinh (θ / 2)) ^ 2 := by
      have := Real.cosh_two_mul (θ / 2)
      have hsc := Real.cosh_sq_sub_sinh_sq (θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num)] at this
      linarith
    rw [h2s, h2c]
    field_simp [hc, hs]
  rw [h1, Real.cosh_eq, Real.sinh_eq]
  have heθ : Real.exp θ ≠ 0 := ne_of_gt (Real.exp_pos θ)
  have h2 : (Real.exp θ + Real.exp (-θ)) / 2 / ((Real.exp θ - Real.exp (-θ)) / 2) =
      (Real.exp (2 * θ) + 1) / (Real.exp (2 * θ) - 1) := by
    rw [Real.exp_neg, show Real.exp (2 * θ) = Real.exp θ * Real.exp θ by rw [two_mul, Real.exp_add]]
    field_simp [heθ]
  rw [h2, he2θ]
  have hne : (K + b) / (K + a) - 1 ≠ 0 := by
    have : 1 < (K + b) / (K + a) := (one_lt_div hKa).mpr (by linarith)
    linarith
  field_simp [ne_of_gt hKa, ne_of_gt hba, hne]
  ring

private lemma one_sub_w_sq_sq_div {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    (b - a) * (1 - (blaschkeW a b K) ^ 2) ^ 2 / (8 * (blaschkeW a b K) ^ 2 * K) =
      2 / monodRange a b K := by
  set θ := hypCoord a b K
  set w := blaschkeW a b K
  have hw0 : 0 < w := (blaschkeW_mem_Ioo ha hab hK).1
  have hKa : 0 < K + a := by linarith
  have hKb : 0 < K + b := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (1 - w ^ 2) / (2 * w) = 1 / Real.sinh θ := by
    have hw_def : w = Real.sinh (θ / 2) / Real.cosh (θ / 2) := by
      unfold w blaschkeW; rw [Real.tanh_eq_sinh_div_cosh]
    rw [hw_def]
    have hc : Real.cosh (θ / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hs : Real.sinh (θ / 2) ≠ 0 :=
      ne_of_gt (sinh_pos_of_pos (div_pos (hypCoord_mem_Ioo ha hab hK).1 (by norm_num)))
    have h2s : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
      have := Real.sinh_two_mul (θ / 2); rwa [mul_div_cancel₀ _ (by norm_num)] at this
    have hsc := Real.cosh_sq_sub_sinh_sq (θ / 2)
    rw [h2s]
    field_simp [hc, hs]
    linarith
  have hsinh_sq : (Real.sinh θ) ^ 2 = (b - a) ^ 2 / (4 * (K + a) * (K + b)) := by
    have he2θ : Real.exp (2 * θ) = (K + b) / (K + a) := by
      have : 2 * θ = Real.log ((K + b) / (K + a)) := by unfold θ hypCoord; ring
      rw [this, Real.exp_log (div_pos hKb hKa)]
    rw [Real.sinh_eq, Real.exp_neg]
    have heθ : Real.exp θ ≠ 0 := ne_of_gt (Real.exp_pos θ)
    have hsq : ((Real.exp θ - (Real.exp θ)⁻¹) / 2) ^ 2 =
        (Real.exp (2 * θ) - 1) ^ 2 / (4 * Real.exp (2 * θ)) := by
      rw [show Real.exp (2 * θ) = Real.exp θ * Real.exp θ by rw [two_mul, Real.exp_add]]
      field_simp [heθ]
      ring
    rw [hsq, he2θ]
    field_simp [ne_of_gt hKa, ne_of_gt hKb]
    ring
  rw [monodRange_eq_div ha hab hK]
  have hsq : ((1 - w ^ 2) / (2 * w)) ^ 2 = (1 / Real.sinh θ) ^ 2 := by rw [h1]
  have hsq2 : (1 - w ^ 2) ^ 2 / (4 * w ^ 2) = 4 * (K + a) * (K + b) / (b - a) ^ 2 := by
    have : ((1 - w ^ 2) / (2 * w)) ^ 2 = (1 - w ^ 2) ^ 2 / (4 * w ^ 2) := by ring
    rw [← this, hsq, one_div, inv_pow, hsinh_sq, inv_div]
  have hLHS : (b - a) * (1 - w ^ 2) ^ 2 / (8 * w ^ 2 * K) =
      (b - a) / (2 * K) * ((1 - w ^ 2) ^ 2 / (4 * w ^ 2)) := by ring
  rw [hLHS, hsq2]
  field_simp [ne_of_gt hK, ne_of_gt hba, ne_of_gt hKa, ne_of_gt hKb]
  ring

private lemma w_cross_ratio_eq_coth {a b K₁ K₂ : ℝ} :
    (1 - blaschkeW a b K₁ * blaschkeW a b K₂) / |blaschkeW a b K₁ - blaschkeW a b K₂| =
      cothHalfAbs (hypCoord a b K₁ - hypCoord a b K₂) := by
  set θ₁ := hypCoord a b K₁
  set θ₂ := hypCoord a b K₂
  have hc1 : 0 < Real.cosh (θ₁ / 2) := Real.cosh_pos _
  have hc2 : 0 < Real.cosh (θ₂ / 2) := Real.cosh_pos _
  have hnum : 1 - blaschkeW a b K₁ * blaschkeW a b K₂ =
      Real.cosh ((θ₁ - θ₂) / 2) / (Real.cosh (θ₁ / 2) * Real.cosh (θ₂ / 2)) := by
    unfold blaschkeW
    change 1 - Real.tanh (θ₁ / 2) * Real.tanh (θ₂ / 2) = _
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      show (θ₁ - θ₂) / 2 = θ₁ / 2 - θ₂ / 2 by ring, Real.cosh_sub]
    field_simp [ne_of_gt hc1, ne_of_gt hc2]
  have hden : blaschkeW a b K₁ - blaschkeW a b K₂ =
      Real.sinh ((θ₁ - θ₂) / 2) / (Real.cosh (θ₁ / 2) * Real.cosh (θ₂ / 2)) := by
    unfold blaschkeW
    change Real.tanh (θ₁ / 2) - Real.tanh (θ₂ / 2) = _
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      show (θ₁ - θ₂) / 2 = θ₁ / 2 - θ₂ / 2 by ring, Real.sinh_sub]
    field_simp [ne_of_gt hc1, ne_of_gt hc2]
  rw [hnum, hden, abs_div, abs_of_pos (mul_pos hc1 hc2),
    div_div_div_cancel_right₀ (ne_of_gt (mul_pos hc1 hc2))]
  unfold cothHalfAbs
  have hcosh_abs : Real.cosh ((θ₁ - θ₂) / 2) = Real.cosh (|θ₁ - θ₂| / 2) := by
    rcases le_or_gt 0 (θ₁ - θ₂) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, Real.cosh_neg]
  have hsinh_abs : |Real.sinh ((θ₁ - θ₂) / 2)| = Real.sinh (|θ₁ - θ₂| / 2) := by
    rcases le_or_gt 0 (θ₁ - θ₂) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_of_nonneg (by linarith))]
    · rw [abs_of_neg h, neg_div, Real.sinh_neg, abs_of_neg (sinh_neg_of_neg (by linarith))]
  rw [hcosh_abs, hsinh_abs]

/-- Rational Chebyshev polynomial identity & equioscillation data for strictly increasing `K`. -/
structure RationalChebyshevData {S : ℕ} (a b : ℝ) (K : Fin S → ℝ) where
  h₀ : ℝ
  h : Fin S → ℝ
  r : Fin (S + 1) → ℝ
  bMat : Fin (S + 1) → Fin S → ℝ
  h_eq : ∀ i, h i = (-1 : ℝ) ^ (i.val + 1) * boxWeight a b K i
  bound : ∀ x ∈ Set.Icc a b, |h₀ + ∑ i : Fin S, h i * monod (K i) x| ≤ 1
  r_mem : ∀ k, r k ∈ Set.Icc a b
  r_strictMono : StrictMono r
  equiosc : ∀ k : Fin (S + 1), h₀ + ∑ i : Fin S, h i * monod (K i) (r k) = (-1 : ℝ) ^ k.val
  bMat_sum_zero : ∀ i, ∑ k : Fin (S + 1), bMat k i = 0
  bMat_dual : ∀ i j, ∑ k : Fin (S + 1), bMat k i * monod (K j) (r k) = if i = j then 1 else 0
  bMat_abs_sum : ∀ i, ∑ k : Fin (S + 1), |bMat k i| = boxWeight a b K i

private lemma poly_eq_of_card_roots_lt {p q : Polynomial ℝ} {s : Finset ℝ}
    (hp : p.natDegree < s.card) (hq : q.natDegree < s.card)
    (heq : ∀ x ∈ s, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree < s.card := lt_of_le_of_lt (Polynomial.natDegree_sub_le p q) (max_lt hp hq)
  have hmem : ∀ x ∈ s, x ∈ (p - q).roots := by
    intro x hx
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, heq x hx, sub_self]
  have hle : s.card ≤ (p - q).roots.card := by
    have hnd : s.val.Nodup := s.nodup
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hmem)
  have hle2 : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

set_option maxHeartbeats 600000 in
/-- Construct the exact Blaschke rational Chebyshev function and its dual barycentric
Lagrange basis on the `S + 1` equioscillation nodes. -/
theorem exists_rational_chebyshev {S : ℕ} (hS : 1 ≤ S) {a b : ℝ} {K : Fin S → ℝ}
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) (hKmono : StrictMono K) :
    Nonempty (RationalChebyshevData a b K) := by
  classical
  let w : Fin S → ℝ := fun i => blaschkeW a b (K i)
  have hw_mem : ∀ i, 0 < w i ∧ w i < 1 := fun i => blaschkeW_mem_Ioo ha hab (hK i)
  have hw_anti : StrictAnti w := fun i j hij => blaschkeW_strictAnti ha hab (hK i) (hK j) (hKmono hij)
  -- Define signed Chebyshev weights h_i
  let h : Fin S → ℝ := fun i => (-1 : ℝ) ^ (i.val + 1) * boxWeight a b K i
  have hh_prod : ∀ i : Fin S,
      h i = -(2 / monodRange a b (K i)) * ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / (w i - w j) := by
    intro i
    have hA : boxWeight a b K i =
        (2 / monodRange a b (K i)) *
          ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / |w i - w j| := by
      unfold boxWeight hypBoxWeight
      rw [← monodRange_eq_hypRange ha hab (hK i)]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact w_cross_ratio_eq_coth.symm
    have hsign_prod :
        ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / (w i - w j) =
          (-1 : ℝ) ^ i.val * ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / |w i - w j| := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          (1 - w i * w j) / (w i - w j) =
            (if j < i then (-1 : ℝ) else 1) * ((1 - w i * w j) / |w i - w j|) := by
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        split_ifs with hlt
        · have hwlt : w i < w j := hw_anti hlt
          rw [abs_of_neg (sub_neg.mpr hwlt)]
          have hne' : w i - w j ≠ 0 := ne_of_lt (sub_neg.mpr hwlt)
          field_simp [hne']
        · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          have hwgt : w j < w i := hw_anti hgt
          rw [abs_of_pos (sub_pos.mpr hwgt)]
          ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_erase_filter_lt]
    simp only [h, hA, hsign_prod, pow_succ]
    ring
  -- Choose h₀ so T(a) = 1
  let h₀ : ℝ := 1 - ∑ i : Fin S, h i * monod (K i) a
  -- Step 1: Prove the algebraic Blaschke identity via polynomial interpolation at 2S + 1 points
  -- For any z ∈ ℂ with z ≠ 0 and 1 - w_i z ≠ 0 and z - w_i ≠ 0, we relate
  -- P(z) / Q(z) to h₀ + ∑ h_i f_i(r) where x = (z + z⁻¹)/2, r = (a+b)/2 - (b-a)/2 * x.
  let hInf : ℝ := h₀ + ∑ i : Fin S, h i
  let P_lhs : Polynomial ℝ :=
    Polynomial.C (1 / 2 : ℝ) *
      ((∏ j : Fin S, (Polynomial.X - Polynomial.C (w j)) ^ 2) +
       (∏ j : Fin S, (1 - Polynomial.C (w j) * Polynomial.X) ^ 2))
  let Q_poly : Polynomial ℝ :=
    ∏ j : Fin S, (Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)
  let P_rhs : Polynomial ℝ :=
    Polynomial.C hInf * Q_poly -
      ∑ i : Fin S,
        Polynomial.C (h i * K i * (4 * w i / (b - a))) * Polynomial.X *
          ∏ j ∈ Finset.univ.erase i,
            (Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)
  have hQ_eval : ∀ z : ℝ, Q_poly.eval z = ∏ j : Fin S, (z - w j) * (1 - w j * z) := by
    intro z
    simp [Q_poly, Polynomial.eval_prod]
  have hPlhs_eval : ∀ z : ℝ,
      P_lhs.eval z = (1 / 2 : ℝ) * ((∏ j : Fin S, (z - w j) ^ 2) + (∏ j : Fin S, (1 - w j * z) ^ 2)) := by
    intro z
    simp [P_lhs, Polynomial.eval_prod]
  have hPrhs_eval : ∀ z : ℝ,
      P_rhs.eval z =
        hInf * (∏ j : Fin S, (z - w j) * (1 - w j * z)) -
          ∑ i : Fin S,
            (h i * K i * (4 * w i / (b - a))) * z *
              ∏ j ∈ Finset.univ.erase i, (z - w j) * (1 - w j * z) := by
    intro z
    simp [P_rhs, Q_poly, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  -- Evaluate at z = w_i
  have h_at_w : ∀ i : Fin S, P_lhs.eval (w i) = P_rhs.eval (w i) := by
    intro i
    rw [hPlhs_eval, hPrhs_eval]
    have hprod_zero : ∏ j : Fin S, (w i - w j) ^ 2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    have hQ_zero : ∏ j : Fin S, (w i - w j) * (1 - w j * w i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    have hsum_single :
        ∑ k : Fin S, (h k * K k * (4 * w k / (b - a))) * w i *
            ∏ j ∈ Finset.univ.erase k, (w i - w j) * (1 - w j * w i) =
          (h i * K i * (4 * w i / (b - a))) * w i *
            ∏ j ∈ Finset.univ.erase i, (w i - w j) * (1 - w j * w i) := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        have : ∏ j ∈ Finset.univ.erase k, (w i - w j) * (1 - w j * w i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by ring)
        rw [this, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hprod_zero, zero_add, hQ_zero, mul_zero, zero_sub, hsum_single, hh_prod i]
    have hfac := one_sub_w_sq_sq_div ha hab (hK i)
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hcoeff :
        -(-(2 / monodRange a b (K i))) * K i * (4 * w i / (b - a)) * w i =
          (1 / 2 : ℝ) * (1 - w i ^ 2) ^ 2 := by
      have hw0 : w i ≠ 0 := ne_of_gt (hw_mem i).1
      have hK0 : K i ≠ 0 := ne_of_gt (hK i)
      have hfac' : (b - a) * (1 - w i ^ 2) ^ 2 / (8 * w i ^ 2 * K i) = 2 / monodRange a b (K i) :=
        hfac
      rw [← hfac']
      field_simp [hba, hw0, hK0]
      ring
    have hprod_split :
        ∏ j : Fin S, (1 - w j * w i) ^ 2 =
          (1 - w i ^ 2) ^ 2 * ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) ^ 2 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · apply Finset.prod_congr rfl; intro j _; ring
    have hprod_cancel :
        (∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / (w i - w j)) *
          (∏ j ∈ Finset.univ.erase i, (w i - w j) * (1 - w j * w i)) =
          ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hne : w i - w j ≠ 0 := by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact ne_of_lt (sub_neg.mpr (hw_anti hlt))
        · exact ne_of_gt (sub_pos.mpr (hw_anti hgt))
      field_simp [hne]
    rw [hprod_split]
    calc
      (1 / 2 : ℝ) * ((1 - w i ^ 2) ^ 2 * ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) ^ 2)
        = ((1 / 2 : ℝ) * (1 - w i ^ 2) ^ 2) * ∏ j ∈ Finset.univ.erase i, (1 - w i * w j) ^ 2 := by ring
      _ = (-(-(2 / monodRange a b (K i))) * K i * (4 * w i / (b - a)) * w i) *
            ((∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / (w i - w j)) *
              (∏ j ∈ Finset.univ.erase i, (w i - w j) * (1 - w j * w i))) := by
            rw [hcoeff, hprod_cancel]
      _ = -(-(2 / monodRange a b (K i)) * (∏ j ∈ Finset.univ.erase i, (1 - w i * w j) / (w i - w j)) *
            K i * (4 * w i / (b - a)) * w i *
            ∏ j ∈ Finset.univ.erase i, (w i - w j) * (1 - w j * w i)) := by ring
  -- Palindromic symmetry: z^{2S} P(1/z) = P(z) for both P_lhs and P_rhs
  have hpal_lhs : ∀ z : ℝ, z ≠ 0 → z ^ (2 * S) * P_lhs.eval z⁻¹ = P_lhs.eval z := by
    intro z hz
    rw [hPlhs_eval, hPlhs_eval]
    have hpowS : z ^ (2 * S) = ∏ _j : Fin S, z ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have h1 : z ^ (2 * S) * (∏ j : Fin S, (z⁻¹ - w j) ^ 2) = ∏ j : Fin S, (1 - w j * z) ^ 2 := by
      rw [hpowS, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      field_simp [hz]
    have h2 : z ^ (2 * S) * (∏ j : Fin S, (1 - w j * z⁻¹) ^ 2) = ∏ j : Fin S, (z - w j) ^ 2 := by
      rw [hpowS, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      field_simp [hz]
    calc
      z ^ (2 * S) * ((1 / 2 : ℝ) * ((∏ j, (z⁻¹ - w j) ^ 2) + (∏ j, (1 - w j * z⁻¹) ^ 2)))
        = (1 / 2 : ℝ) * (z ^ (2 * S) * (∏ j, (z⁻¹ - w j) ^ 2) +
            z ^ (2 * S) * (∏ j, (1 - w j * z⁻¹) ^ 2)) := by ring
      _ = (1 / 2 : ℝ) * ((∏ j, (1 - w j * z) ^ 2) + (∏ j, (z - w j) ^ 2)) := by rw [h1, h2]
      _ = (1 / 2 : ℝ) * ((∏ j, (z - w j) ^ 2) + (∏ j, (1 - w j * z) ^ 2)) := by ring
  have hpal_rhs : ∀ z : ℝ, z ≠ 0 → z ^ (2 * S) * P_rhs.eval z⁻¹ = P_rhs.eval z := by
    intro z hz
    rw [hPrhs_eval, hPrhs_eval]
    have hpowS : z ^ (2 * S) = ∏ _j : Fin S, z ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hQ : z ^ (2 * S) * (∏ j : Fin S, (z⁻¹ - w j) * (1 - w j * z⁻¹)) =
        ∏ j : Fin S, (z - w j) * (1 - w j * z) := by
      rw [hpowS, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      field_simp [hz]
    have hterm : ∀ i : Fin S,
        z ^ (2 * S) * (z⁻¹ * ∏ j ∈ Finset.univ.erase i, (z⁻¹ - w j) * (1 - w j * z⁻¹)) =
          z * ∏ j ∈ Finset.univ.erase i, (z - w j) * (1 - w j * z) := by
      intro i
      have hpow : z ^ (2 * S) * z⁻¹ = z * z ^ (2 * (S - 1)) := by
        have hS1 : 2 * S = 2 * (S - 1) + 2 := by omega
        rw [hS1, pow_add]
        field_simp [hz]
      have hpowE : z ^ (2 * (S - 1)) = ∏ _j ∈ Finset.univ.erase i, z ^ 2 := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
      rw [← mul_assoc, hpow, mul_assoc]
      congr 1
      rw [hpowE, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      field_simp [hz]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · rw [← mul_assoc, mul_comm (z ^ (2 * S)) hInf, mul_assoc, hQ]
    · apply Finset.sum_congr rfl
      intro i _
      have := hterm i
      calc
        z ^ (2 * S) * (h i * K i * (4 * w i / (b - a)) * z⁻¹ *
            ∏ j ∈ Finset.univ.erase i, (z⁻¹ - w j) * (1 - w j * z⁻¹))
          = (h i * K i * (4 * w i / (b - a))) *
              (z ^ (2 * S) * (z⁻¹ * ∏ j ∈ Finset.univ.erase i, (z⁻¹ - w j) * (1 - w j * z⁻¹))) := by ring
        _ = (h i * K i * (4 * w i / (b - a))) *
              (z * ∏ j ∈ Finset.univ.erase i, (z - w j) * (1 - w j * z)) := by rw [this]
        _ = h i * K i * (4 * w i / (b - a)) * z *
              ∏ j ∈ Finset.univ.erase i, (z - w j) * (1 - w j * z) := by ring
  -- Evaluate at z = 1 (corresponds to r = a)
  have h_at_one : P_lhs.eval 1 = P_rhs.eval 1 := by
    rw [hPlhs_eval, hPrhs_eval]
    have hfac1 : ∀ j : Fin S, (1 - w j) ^ 2 = (1 - w j) * (1 - w j * 1) := fun j => by ring
    have hQ1_ne : ∏ j : Fin S, (1 - w j) * (1 - w j * 1) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      have hj : w j < 1 := (hw_mem j).2
      nlinarith
    have hK_rel : ∀ i : Fin S,
        (4 * w i / (b - a)) / ((1 - w i) * (1 - w i * 1)) = 1 / (K i + a) := by
      intro i
      have h1 := one_add_w_sq_div_two_w ha hab (hK i)
      have hw0 : w i ≠ 0 := ne_of_gt (hw_mem i).1
      have hw1 : 1 - w i ≠ 0 := ne_of_gt (sub_pos.mpr (hw_mem i).2)
      have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      have hKa : K i + a ≠ 0 := ne_of_gt (by linarith [hK i])
      have hsub : (1 - w i) ^ 2 / (2 * w i) = (1 + w i ^ 2) / (2 * w i) - 1 := by
        field_simp [hw0]; ring
      rw [h1] at hsub
      have hsub2 : (1 - w i) ^ 2 / (2 * w i) = 2 * (K i + a) / (b - a) := by
        rw [hsub]; field_simp [hba]; ring
      field_simp [hw0, hw1, hba, hKa] at hsub2 ⊢
      nlinarith
    have hsum1 :
        ∑ i : Fin S,
            (h i * K i * (4 * w i / (b - a))) * 1 *
              ∏ j ∈ Finset.univ.erase i, (1 - w j) * (1 - w j * 1) =
          (∏ j : Fin S, (1 - w j) * (1 - w j * 1)) * ∑ i : Fin S, h i * (K i / (K i + a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hwi : (1 - w i) * (1 - w i * 1) ≠ 0 := by
        have := (hw_mem i).2; nlinarith
      have hki := hK_rel i
      set P_rem := ∏ j ∈ Finset.univ.erase i, (1 - w j) * (1 - w j * 1)
      calc
        h i * K i * (4 * w i / (b - a)) * 1 * P_rem
          = ((1 - w i) * (1 - w i * 1) * P_rem) *
              (h i * K i * ((4 * w i / (b - a)) / ((1 - w i) * (1 - w i * 1)))) := by
              rw [mul_comm ((1 - w i) * (1 - w i * 1)) P_rem]
              have : (P_rem * ((1 - w i) * (1 - w i * 1))) *
                  (h i * K i * ((4 * w i / (b - a)) / ((1 - w i) * (1 - w i * 1)))) =
                h i * K i * (((4 * w i / (b - a)) / ((1 - w i) * (1 - w i * 1))) *
                  ((1 - w i) * (1 - w i * 1))) * P_rem := by ring
              rw [this, div_mul_cancel₀ _ hwi]
              ring
        _ = ((1 - w i) * (1 - w i * 1) * P_rem) *
              (h i * (K i / (K i + a))) := by rw [hki]; ring
    rw [hsum1]
    have hP1 : (1 / 2 : ℝ) * ((∏ j : Fin S, (1 - w j) ^ 2) + (∏ j : Fin S, (1 - w j * 1) ^ 2)) =
        ∏ j : Fin S, (1 - w j) * (1 - w j * 1) := by
      have hA : ∏ j : Fin S, (1 - w j) ^ 2 = ∏ j : Fin S, (1 - w j) * (1 - w j * 1) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hB : ∏ j : Fin S, (1 - w j * 1) ^ 2 = ∏ j : Fin S, (1 - w j) * (1 - w j * 1) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hA, hB]; ring
    rw [hP1]
    have hcoeff1 : hInf - ∑ i : Fin S, h i * (K i / (K i + a)) = 1 := by
      simp only [hInf, h₀]
      have hsplit : ∑ i : Fin S, h i - ∑ i : Fin S, h i * (K i / (K i + a)) =
          ∑ i : Fin S, h i * monod (K i) a := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold monod
        have hKa : K i + a ≠ 0 := ne_of_gt (by linarith [hK i])
        field_simp [hKa]
        ring
      linarith
    calc
      ∏ j : Fin S, (1 - w j) * (1 - w j * 1)
        = (hInf - ∑ i : Fin S, h i * (K i / (K i + a))) *
            ∏ j : Fin S, (1 - w j) * (1 - w j * 1) := by rw [hcoeff1, one_mul]
      _ = hInf * (∏ j : Fin S, (1 - w j) * (1 - w j * 1)) -
            (∏ j : Fin S, (1 - w j) * (1 - w j * 1)) * ∑ i : Fin S, h i * (K i / (K i + a)) := by
            ring
  -- Conclude P_lhs = P_rhs as polynomials in ℝ[X]
  have hP_eq : P_lhs = P_rhs := by
    let s₁ : Finset ℝ := Finset.univ.image w
    let s₂ : Finset ℝ := Finset.univ.image (fun i => (w i)⁻¹)
    let s : Finset ℝ := insert (1 : ℝ) (s₁ ∪ s₂)
    have hs₁_card : s₁.card = S := by
      rw [Finset.card_image_of_injective _ hw_anti.injective, Finset.card_fin]
    have hs₂_card : s₂.card = S := by
      have hinj : Function.Injective (fun i => (w i)⁻¹) := fun i j hij =>
        hw_anti.injective (inv_injective hij)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
      have h1 : w i < 1 := (hw_mem i).2
      have h2 : 1 < (w j)⁻¹ := one_lt_inv_iff₀.mpr ⟨(hw_mem j).1, (hw_mem j).2⟩
      linarith
    have h1_not_mem : (1 : ℝ) ∉ s₁ ∪ s₂ := by
      rw [Finset.mem_union]
      rintro (h1 | h2)
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
        exact ne_of_lt (hw_mem i).2 hi
      · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        exact ne_of_gt (one_lt_inv_iff₀.mpr ⟨(hw_mem i).1, (hw_mem i).2⟩) hi
    have hs_card : s.card = 2 * S + 1 := by
      rw [Finset.card_insert_of_notMem h1_not_mem, Finset.card_union_of_disjoint hdisj,
        hs₁_card, hs₂_card]
      omega
    have hdeg_lin : ∀ c : ℝ, (Polynomial.X - Polynomial.C c).natDegree ≤ 1 := fun c =>
      le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    have hdeg_lin2 : ∀ c : ℝ, (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := fun c => by
      have h1 : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) h1)
    have hdeg_Q : Q_poly.natDegree ≤ 2 * S := by
      have ha1 : Q_poly.natDegree ≤ ∑ j : Fin S,
          ((Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have ha2 : ∑ j : Fin S,
          ((Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree ≤
          ∑ _j : Fin S, 2 :=
        Finset.sum_le_sum fun j _ =>
          le_trans Polynomial.natDegree_mul_le (by linarith [hdeg_lin (w j), hdeg_lin2 (w j)])
      have ha3 : (∑ _j : Fin S, 2) = 2 * S := by simp [mul_comm]
      omega
    have hdeg_lhs : P_lhs.natDegree < s.card := by
      rw [hs_card]
      have h1 : (∏ j : Fin S, (Polynomial.X - Polynomial.C (w j)) ^ 2).natDegree ≤ 2 * S := by
        have hb1 : (∏ j : Fin S, (Polynomial.X - Polynomial.C (w j)) ^ 2).natDegree ≤
            ∑ j : Fin S, ((Polynomial.X - Polynomial.C (w j)) ^ 2).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have hb2 : ∑ j : Fin S, ((Polynomial.X - Polynomial.C (w j)) ^ 2).natDegree ≤ ∑ _j : Fin S, 2 :=
          Finset.sum_le_sum fun j _ => le_trans Polynomial.natDegree_pow_le (by linarith [hdeg_lin (w j)])
        have hb3 : (∑ _j : Fin S, 2) = 2 * S := by simp [mul_comm]
        omega
      have h2 : (∏ j : Fin S, (1 - Polynomial.C (w j) * Polynomial.X) ^ 2).natDegree ≤ 2 * S := by
        have hc1 : (∏ j : Fin S, (1 - Polynomial.C (w j) * Polynomial.X) ^ 2).natDegree ≤
            ∑ j : Fin S, ((1 - Polynomial.C (w j) * Polynomial.X) ^ 2).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have hc2 : ∑ j : Fin S, ((1 - Polynomial.C (w j) * Polynomial.X) ^ 2).natDegree ≤ ∑ _j : Fin S, 2 :=
          Finset.sum_le_sum fun j _ => le_trans Polynomial.natDegree_pow_le (by linarith [hdeg_lin2 (w j)])
        have hc3 : (∑ _j : Fin S, 2) = 2 * S := by simp [mul_comm]
        omega
      have h3 : P_lhs.natDegree ≤ 2 * S :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2))
      omega
    have hdeg_rhs : P_rhs.natDegree < s.card := by
      rw [hs_card]
      have h1 : (Polynomial.C hInf * Q_poly).natDegree ≤ 2 * S :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg_Q
      have h2 : (∑ i : Fin S,
          Polynomial.C (h i * K i * (4 * w i / (b - a))) * Polynomial.X *
            ∏ j ∈ Finset.univ.erase i,
              (Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree ≤
          2 * S := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i _ => ?_⟩
        have hp : (∏ j ∈ Finset.univ.erase i,
            (Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree ≤
            2 * (S - 1) := by
          have hd1 : (∏ j ∈ Finset.univ.erase i,
              (Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree ≤
              ∑ j ∈ Finset.univ.erase i,
                ((Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree :=
            Polynomial.natDegree_prod_le _ _
          have hd2 : ∑ j ∈ Finset.univ.erase i,
              ((Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree ≤
              ∑ _j ∈ Finset.univ.erase i, 2 :=
            Finset.sum_le_sum fun j _ =>
              le_trans Polynomial.natDegree_mul_le (by linarith [hdeg_lin (w j), hdeg_lin2 (w j)])
          have hd3 : (∑ _j ∈ Finset.univ.erase i, 2) = 2 * (S - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i), mul_comm]
          omega
        have hcx : (Polynomial.C (h i * K i * (4 * w i / (b - a))) * Polynomial.X).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have hmul : (Polynomial.C (h i * K i * (4 * w i / (b - a))) * Polynomial.X *
            ∏ j ∈ Finset.univ.erase i,
              (Polynomial.X - Polynomial.C (w j)) * (1 - Polynomial.C (w j) * Polynomial.X)).natDegree ≤
            1 + 2 * (S - 1) :=
          le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hcx hp)
        exact le_trans hmul (by omega)
      have h3 : P_rhs.natDegree ≤ 2 * S := le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
      omega
    refine poly_eq_of_card_roots_lt hdeg_lhs hdeg_rhs ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h_at_one
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact h_at_w i
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have hwi0 : w i ≠ 0 := ne_of_gt (hw_mem i).1
        have hpow_ne : (w i) ^ (2 * S) ≠ 0 := pow_ne_zero _ hwi0
        have := h_at_w i
        rw [← hpal_lhs (w i) hwi0, ← hpal_rhs (w i) hwi0] at this
        exact mul_left_cancel₀ hpow_ne this
  -- Step 2: Evaluate P_lhs = P_rhs on the unit circle z = exp(i t) to get T(r(t)) = cos(Φ(t))!
  let Φi : Fin S → ℝ → ℝ := fun i t =>
    if t < Real.pi then 2 * Real.arctan ((1 + w i) / (1 - w i) * Real.tan (t / 2))
    else Real.pi
  let Φ : ℝ → ℝ := fun t => ∑ i : Fin S, Φi i t
  have hΦi_cont : ∀ i, ContinuousOn (Φi i) (Set.Icc 0 Real.pi) := by
    intro i t ht
    by_cases htp : t < Real.pi
    · have hopen : Set.Iio Real.pi ∈ nhdsWithin t (Set.Icc 0 Real.pi) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htp)
      have hcos : Real.cos (t / 2) ≠ 0 := by
        have ht0 : 0 ≤ t / 2 := by linarith [ht.1]
        have htpi : t / 2 < Real.pi / 2 := by linarith
        exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi⟩)
      have htan : ContinuousAt (fun s => Real.tan (s / 2)) t := by
        have heq : (fun s => Real.tan (s / 2)) = fun s => Real.sin (s / 2) / Real.cos (s / 2) := by
          ext s; exact Real.tan_eq_sin_div_cos (s / 2)
        rw [heq]
        exact (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.div
          (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt hcos
      have hcomp : ContinuousAt
          (fun s => 2 * Real.arctan ((1 + w i) / (1 - w i) * Real.tan (s / 2))) t :=
        continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
          (continuousAt_const.mul htan))
      refine hcomp.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [Φi, htp])
      filter_upwards [hopen] with s hs
      simp [Φi, Set.mem_Iio.mp hs]
    · have hteq : t = Real.pi := le_antisymm ht.2 (not_lt.mp htp)
      subst hteq
      rw [ContinuousWithinAt, show Φi i Real.pi = Real.pi by simp [Φi]]
      have hα : 0 < (1 + w i) / (1 - w i) :=
        div_pos (by linarith [(hw_mem i).1]) (sub_pos.mpr (hw_mem i).2)
      -- Show tendsto on Iio π, then combine with value at π
      have htend_lt : Filter.Tendsto (fun s => 2 * Real.arctan ((1 + w i) / (1 - w i) * Real.tan (s / 2)))
          (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds Real.pi) := by
        have hdiv : Filter.Tendsto (fun s : ℝ => s / 2)
            (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact ((continuous_id.div_const 2).tendsto Real.pi).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact div_lt_div_of_pos_right hs (by norm_num)
        have htan_top : Filter.Tendsto (fun s : ℝ => Real.tan (s / 2))
            (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop := by
          have hsin : Filter.Tendsto (fun s : ℝ => Real.sin (s / 2))
              (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds 1) := by
            have h1 := ((Real.continuous_sin.comp (continuous_id.div_const 2)).tendsto Real.pi).mono_left
              (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
            simpa [Function.comp_def, Real.sin_pi_div_two] using h1
          have hcos : Filter.Tendsto (fun s : ℝ => Real.cos (s / 2))
              (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhdsWithin 0 (Set.Ioi 0)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have h1 := ((Real.continuous_cos.comp (continuous_id.div_const 2)).tendsto Real.pi).mono_left
                (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
              simpa [Function.comp_def, Real.cos_pi_div_two] using h1
            · have hopen : Set.Ioo (0 : ℝ) Real.pi ∈ nhdsWithin Real.pi (Set.Iio Real.pi) :=
                Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds Real.pi_pos))
                  self_mem_nhdsWithin
              filter_upwards [hopen] with s hs
              exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
          have hinv : Filter.Tendsto (fun s : ℝ => (Real.cos (s / 2))⁻¹)
              (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
            tendsto_inv_nhdsGT_zero.comp hcos
          have hprod := Filter.Tendsto.pos_mul_atTop zero_lt_one hsin hinv
          exact hprod.congr fun s =>
            (div_eq_mul_inv (Real.sin (s / 2)) (Real.cos (s / 2))).symm.trans
              (Real.tan_eq_sin_div_cos (s / 2)).symm
        have hmul_top : Filter.Tendsto (fun s : ℝ => (1 + w i) / (1 - w i) * Real.tan (s / 2))
            (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hα htan_top
        have harc : Filter.Tendsto (fun s => 2 * Real.arctan ((1 + w i) / (1 - w i) * Real.tan (s / 2)))
            (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds (2 * (Real.pi / 2))) :=
          (tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul_top))
        rwa [mul_div_cancel₀ _ (by norm_num)] at harc
      rw [Metric.tendsto_nhdsWithin_nhds] at htend_lt ⊢
      intro ε hε
      rcases htend_lt ε hε with ⟨δ, hδ, hspec⟩
      refine ⟨δ, hδ, fun s hs hdist => ?_⟩
      by_cases hlt : s < Real.pi
      · simpa [Φi, hlt] using hspec hlt hdist
      · have hseq : s = Real.pi := le_antisymm hs.2 (not_lt.mp hlt)
        subst hseq
        simpa [Φi] using hε
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 Real.pi) :=
    continuousOn_finsetSum _ fun i _ => hΦi_cont i
  have hΦi_mono : ∀ i, StrictMonoOn (Φi i) (Set.Icc 0 Real.pi) := by
    intro i s hs t ht hst
    have hα : 0 < (1 + w i) / (1 - w i) :=
      div_pos (by linarith [(hw_mem i).1]) (sub_pos.mpr (hw_mem i).2)
    have hsp : s < Real.pi := lt_of_lt_of_le hst ht.2
    simp only [Φi, hsp, ↓reduceIte]
    split_ifs with htp
    · apply mul_lt_mul_of_pos_left _ (by norm_num)
      apply Real.arctan_strictMono
      apply mul_lt_mul_of_pos_left _ hα
      exact Real.strictMonoOn_tan
        ⟨by linarith [hs.1, Real.pi_pos], by linarith⟩
        ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩
        (by linarith)
    · have := Real.arctan_lt_pi_div_two ((1 + w i) / (1 - w i) * Real.tan (s / 2))
      linarith
  have hΦ_mono : StrictMonoOn Φ (Set.Icc 0 Real.pi) := by
    intro s hs t ht hst
    have hne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne fun i _ => hΦi_mono i hs ht hst
  have hΦ_zero : Φ 0 = 0 := by
    simp [Φ, Φi, Real.pi_pos]
  have hΦ_pi : Φ Real.pi = (S : ℝ) * Real.pi := by
    simp [Φ, Φi]
  -- Core evaluation identity: for t ∈ [0, π], with r(t) = (a+b)/2 - (b-a)/2 * cos(t),
  -- h₀ + ∑ h_i * monod(K_i, r(t)) = cos(Φ(t))!
  let rOfT : ℝ → ℝ := fun t => (a + b) / 2 - (b - a) / 2 * Real.cos t
  have hT_eq_cos : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      h₀ + ∑ i : Fin S, h i * monod (K i) (rOfT t) = Real.cos (Φ t) := by
    intro t ht
    -- Map polynomial identity P_lhs = P_rhs into ℂ and evaluate at z = exp(i t)
    let z : ℂ := Complex.exp (t * Complex.I)
    have hz_norm : ‖z‖ = 1 := by
      simp [z, Complex.norm_exp_ofReal_mul_I]
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hP_c : Polynomial.map (algebraMap ℝ ℂ) P_lhs = Polynomial.map (algebraMap ℝ ℂ) P_rhs :=
      congrArg (Polynomial.map (algebraMap ℝ ℂ)) hP_eq
    have heval_c := congrArg (fun p => p.eval z) hP_c
    have hQ_ne : ∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      have h1 : z - (w j : ℂ) ≠ 0 := by
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [hz_norm, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hw_mem j).1)] at this
        linarith [(hw_mem j).2]
      have h2 : 1 - (w j : ℂ) * z ≠ 0 := by
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_one, norm_mul, hz_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (hw_mem j).1)] at this
        linarith [(hw_mem j).2]
      exact mul_ne_zero h1 h2
    -- Relate (z - w_i)(1 - w_i z) / z to K_i + rOfT t
    have hden_rel : ∀ i : Fin S,
        (z - (w i : ℂ)) * (1 - (w i : ℂ) * z) =
          (((4 * w i / (b - a)) * (K i + rOfT t) : ℝ) : ℂ) * z := by
      intro i
      have hadd : z + z⁻¹ = (2 * Real.cos t : ℝ) := by
        have hinv : z⁻¹ = Complex.exp ((-(t : ℂ)) * Complex.I) := by
          simp only [z, ← Complex.exp_neg]; congr 1; ring
        have hz1 : z = Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I :=
          Complex.exp_mul_I (t : ℂ)
        have hz2 : z⁻¹ = Complex.cos (t : ℂ) - Complex.sin (t : ℂ) * Complex.I := by
          rw [hinv, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
        have hcos_eq : Complex.cos (t : ℂ) = (Real.cos t : ℂ) := by
          exact_mod_cast (Complex.ofReal_cos t).symm
        calc
          z + z⁻¹ = (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) +
              (Complex.cos (t : ℂ) - Complex.sin (t : ℂ) * Complex.I) := by rw [hz2, hz1]
          _ = 2 * Complex.cos (t : ℂ) := by ring
          _ = ((2 * Real.cos t : ℝ) : ℂ) := by rw [hcos_eq]; push_cast; ring
      have h1 := one_add_w_sq_div_two_w ha hab (hK i)
      have hw0 : w i ≠ 0 := ne_of_gt (hw_mem i).1
      have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      have hreal : (1 + w i ^ 2) - 2 * w i * Real.cos t =
          (4 * w i / (b - a)) * (K i + rOfT t) := by
        unfold rOfT
        have h1' : 1 + w i ^ 2 = 2 * w i * ((2 * K i + a + b) / (b - a)) := by
          have h1w : (1 + w i ^ 2) / (2 * w i) = (2 * K i + a + b) / (b - a) := h1
          rw [← h1w]; field_simp [hw0]
        rw [h1']
        field_simp [hba]
        ring
      have h2 : (z - (w i : ℂ)) * (1 - (w i : ℂ) * z) =
          ((1 + (w i : ℂ) ^ 2) - (w i : ℂ) * (z + z⁻¹)) * z := by
        field_simp [hz_ne]
        ring
      rw [h2, hadd]
      have hcast : ((1 + (w i : ℂ) ^ 2) - (w i : ℂ) * ((2 * Real.cos t : ℝ) : ℂ)) =
          (((4 * w i / (b - a)) * (K i + rOfT t) : ℝ) : ℂ) := by
        rw [← hreal]; push_cast; ring
      rw [hcast]
    -- Evaluate RHS of heval_c divided by Q_poly(z)
    have hrhs_div :
        (Polynomial.map (algebraMap ℝ ℂ) P_rhs).eval z /
            (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) =
          ((h₀ + ∑ i : Fin S, h i * monod (K i) (rOfT t) : ℝ) : ℂ) := by
      have hPr : (Polynomial.map (algebraMap ℝ ℂ) P_rhs).eval z =
          (hInf : ℂ) * (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) -
            ∑ i : Fin S,
              ((h i * K i * (4 * w i / (b - a)) : ℝ) : ℂ) * z *
                ∏ j ∈ Finset.univ.erase i, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z) := by
        simp [P_rhs, Q_poly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
          Polynomial.map_prod, Polynomial.eval_finsetSum, Polynomial.eval_prod]
      rw [hPr, sub_div, mul_div_cancel_right₀ _ hQ_ne, Finset.sum_div]
      have hterm : ∀ i : Fin S,
          ((h i * K i * (4 * w i / (b - a)) : ℝ) : ℂ) * z *
              (∏ j ∈ Finset.univ.erase i, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) /
              (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) =
            ((h i * (K i / (K i + rOfT t)) : ℝ) : ℂ) := by
        intro i
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrem_ne : ∏ j ∈ Finset.univ.erase i, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z) ≠ 0 := by
          intro h0
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h0, mul_zero] at hQ_ne
          exact hQ_ne rfl
        rw [mul_div_mul_right _ _ hrem_ne, hden_rel i]
        have h4w : ((4 * w i / (b - a) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (div_pos (mul_pos (by norm_num) (hw_mem i).1) (sub_pos.mpr hab))
        have hr_ge : a ≤ rOfT t := by
          unfold rOfT
          have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
          nlinarith
        have hKr_ne : ((K i + rOfT t : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (by linarith [hK i])
        have hmul1 : ((h i * K i * (4 * w i / (b - a)) : ℝ) : ℂ) * z =
            ((h i * K i : ℝ) : ℂ) * ((4 * w i / (b - a) : ℝ) : ℂ) * z := by
          push_cast; ring
        have hmul2 : (((4 * w i / (b - a)) * (K i + rOfT t) : ℝ) : ℂ) * z =
            ((4 * w i / (b - a) : ℝ) : ℂ) * ((K i + rOfT t : ℝ) : ℂ) * z := by
          push_cast; ring
        have hmul3 : ((h i * (K i / (K i + rOfT t)) : ℝ) : ℂ) =
            ((h i * K i : ℝ) : ℂ) / ((K i + rOfT t : ℝ) : ℂ) := by
          push_cast; ring
        rw [hmul1, hmul2, hmul3]
        field_simp [hz_ne, h4w, hKr_ne]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      have hreal_eq : hInf - ∑ i : Fin S, h i * (K i / (K i + rOfT t)) =
          h₀ + ∑ i : Fin S, h i * monod (K i) (rOfT t) := by
        simp only [hInf]
        have hsplit : ∑ i : Fin S, h i - ∑ i : Fin S, h i * (K i / (K i + rOfT t)) =
            ∑ i : Fin S, h i * monod (K i) (rOfT t) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          unfold monod
          have hr_ge : a ≤ rOfT t := by
            unfold rOfT
            have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
            nlinarith
          have hKr : K i + rOfT t ≠ 0 := ne_of_gt (by linarith [hK i])
          field_simp [hKr]
          ring
        linarith
      rw [← hreal_eq]
      push_cast
      rfl
    -- Evaluate LHS of heval_c divided by Q_poly(z) = (1/2) (B(z) + B(z)⁻¹) = cos(Φ t)
    have hfactor_exp : ∀ j : Fin S,
        (z - (w j : ℂ)) / (1 - (w j : ℂ) * z) = Complex.exp ((Φi j t : ℂ) * Complex.I) := by
      intro j
      have hden_ne : 1 - (w j : ℂ) * z ≠ 0 := by
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_one, norm_mul, hz_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (hw_mem j).1)] at this
        linarith [(hw_mem j).2]
      by_cases htp : t < Real.pi
      · simp only [Φi, htp, ↓reduceIte]
        set u := Real.tan (t / 2)
        set α := (1 + w j) / (1 - w j)
        set θ := Real.arctan (α * u)
        have hcos_half_pos : 0 < Real.cos (t / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩
        have hcos_half_ne : (Real.cos (t / 2) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hcos_half_pos
        have h1mu_ne : (1 : ℂ) - (u : ℂ) * Complex.I ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp at this
        have hz_cayley : z = (1 + (u : ℂ) * Complex.I) / (1 - (u : ℂ) * Complex.I) := by
          have hhalf : z = Complex.exp ((t / 2 : ℂ) * Complex.I) /
              Complex.exp ((-(t / 2 : ℂ)) * Complex.I) := by
            simp only [z, ← Complex.exp_sub]
            congr 1; ring
          rw [hhalf, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
          have hcos_eq : Complex.cos (t / 2 : ℂ) = (Real.cos (t / 2) : ℂ) := by
            exact_mod_cast (Complex.ofReal_cos (t / 2)).symm
          have hsin_eq : Complex.sin (t / 2 : ℂ) = (Real.sin (t / 2) : ℂ) := by
            exact_mod_cast (Complex.ofReal_sin (t / 2)).symm
          have htan_eq : (u : ℂ) = (Real.sin (t / 2) : ℂ) / (Real.cos (t / 2) : ℂ) := by
            simp only [u, Real.tan_eq_sin_div_cos]; push_cast; rfl
          have hden_c : (Real.cos (t / 2) : ℂ) + -(Real.sin (t / 2) : ℂ) * Complex.I ≠ 0 := by
            intro h0
            have hre := congrArg Complex.re h0
            simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, neg_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
            linarith
          have h1mu_ne2 : (1 : ℂ) - (Real.sin (t / 2) : ℂ) / (Real.cos (t / 2) : ℂ) * Complex.I ≠ 0 := by
            rwa [← htan_eq]
          rw [hcos_eq, hsin_eq, htan_eq]
          rw [div_eq_div_iff hden_c h1mu_ne2]
          field_simp [hcos_half_ne]
          ring
        have h1mαu_ne' : (1 : ℂ) - ((α * u : ℝ) : ℂ) * Complex.I ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
            Complex.zero_re] at hre
          norm_num at hre
        have hθ_cayley : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
            (1 + ((α * u : ℝ) : ℂ) * Complex.I) / (1 - ((α * u : ℝ) : ℂ) * Complex.I) := by
          have hcosθ_pos : 0 < Real.cos θ :=
            Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
          have hcosθ_ne : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hcosθ_pos
          have hhalf : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp ((-(θ : ℂ)) * Complex.I) := by
            rw [← Complex.exp_sub]
            congr 1; push_cast; ring
          rw [hhalf, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
          have hcos_eq : Complex.cos (θ : ℂ) = (Real.cos θ : ℂ) := by
            exact_mod_cast (Complex.ofReal_cos θ).symm
          have hsin_eq : Complex.sin (θ : ℂ) = (Real.sin θ : ℂ) := by
            exact_mod_cast (Complex.ofReal_sin θ).symm
          have htanθ : (Real.sin θ : ℂ) / (Real.cos θ : ℂ) = ((α * u : ℝ) : ℂ) := by
            have : Real.sin θ / Real.cos θ = α * u := by
              rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
            exact_mod_cast this
          have hden_θ : (Real.cos θ : ℂ) + -(Real.sin θ : ℂ) * Complex.I ≠ 0 := by
            intro h0
            have hre := congrArg Complex.re h0
            simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, neg_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
            linarith
          have h1mαu_ne2 : (1 : ℂ) - (Real.sin θ : ℂ) / (Real.cos θ : ℂ) * Complex.I ≠ 0 := by
            rwa [htanθ]
          rw [hcos_eq, hsin_eq, ← htanθ]
          rw [div_eq_div_iff hden_θ h1mαu_ne2]
          field_simp [hcosθ_ne]
          ring
        rw [hθ_cayley, hz_cayley]
        have h1mw_ne : (1 : ℂ) - (w j : ℂ) ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith [(hw_mem j).2]
        have hαc : ((α * u : ℝ) : ℂ) = ((1 + (w j : ℂ)) / (1 - (w j : ℂ))) * (u : ℂ) := by
          simp only [α]; push_cast; rfl
        have h1mαu_ne : (1 : ℂ) - ((1 + (w j : ℂ)) / (1 - (w j : ℂ))) * (u : ℂ) * Complex.I ≠ 0 := by
          rwa [← hαc]
        have hden2_ne : (1 - (u : ℂ) * Complex.I) - (w j : ℂ) * (1 + (u : ℂ) * Complex.I) ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith [(hw_mem j).2]
        rw [hαc]
        field_simp [h1mu_ne, h1mw_ne, h1mαu_ne, hden2_ne]
        ring
      · have hteq : t = Real.pi := le_antisymm ht.2 (not_lt.mp htp)
        subst hteq
        simp only [Φi, lt_irrefl, ↓reduceIte]
        have hz_neg1 : z = -1 := by
          simp only [z]
          exact Complex.exp_pi_mul_I
        rw [hz_neg1, Complex.exp_pi_mul_I]
        have hne : (1 : ℂ) - (w j : ℂ) * (-1) ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith [(hw_mem j).1]
        rw [div_eq_iff hne]
        ring
    have hlhs_div :
        (Polynomial.map (algebraMap ℝ ℂ) P_lhs).eval z /
            (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) =
          ((Real.cos (Φ t) : ℝ) : ℂ) := by
      have hPl : (Polynomial.map (algebraMap ℝ ℂ) P_lhs).eval z =
          (1 / 2 : ℂ) *
            ((∏ j : Fin S, (z - (w j : ℂ)) ^ 2) + (∏ j : Fin S, (1 - (w j : ℂ) * z) ^ 2)) := by
        simp [P_lhs, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_prod,
          Polynomial.map_pow, Polynomial.eval_prod]
      rw [hPl, mul_div_assoc, add_div]
      have hQ_split :
          ∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z) =
            (∏ j : Fin S, (z - (w j : ℂ))) * (∏ j : Fin S, (1 - (w j : ℂ) * z)) :=
        Finset.prod_mul_distrib
      have h1_ne : ∏ j : Fin S, (z - (w j : ℂ)) ≠ 0 := by
        intro h0; rw [hQ_split, h0, zero_mul] at hQ_ne; exact hQ_ne rfl
      have h2_ne : ∏ j : Fin S, (1 - (w j : ℂ) * z) ≠ 0 := by
        intro h0; rw [hQ_split, h0, mul_zero] at hQ_ne; exact hQ_ne rfl
      have hB1 : (∏ j : Fin S, (z - (w j : ℂ)) ^ 2) /
            (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) =
          Complex.exp ((Φ t : ℂ) * Complex.I) := by
        rw [Finset.prod_pow, sq, hQ_split, mul_div_mul_left _ _ h1_ne, ← Finset.prod_div_distrib]
        rw [Finset.prod_congr rfl fun j _ => hfactor_exp j, ← Complex.exp_sum]
        congr 1
        simp only [Φ]
        push_cast
        rw [Finset.sum_mul]
      have hB2 : (∏ j : Fin S, (1 - (w j : ℂ) * z) ^ 2) /
            (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) =
          Complex.exp (-((Φ t : ℂ) * Complex.I)) := by
        rw [Finset.prod_pow, sq, hQ_split, mul_div_mul_right _ _ h2_ne, ← Finset.prod_div_distrib]
        have hinv : ∀ j : Fin S,
            (1 - (w j : ℂ) * z) / (z - (w j : ℂ)) = Complex.exp (-((Φi j t : ℂ) * Complex.I)) := by
          intro j
          rw [Complex.exp_neg, ← hfactor_exp j, inv_div]
        rw [Finset.prod_congr rfl fun j _ => hinv j, ← Complex.exp_sum]
        congr 1
        simp only [Φ]
        push_cast
        rw [Finset.sum_neg_distrib, Finset.sum_mul]
      rw [hB1, hB2]
      have hcos_c : ((Real.cos (Φ t) : ℝ) : ℂ) = Complex.cos (Φ t : ℂ) := by
        exact_mod_cast (Complex.ofReal_cos (Φ t)).symm
      rw [hcos_c, show -((Φ t : ℂ) * Complex.I) = -(Φ t : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hdiv_eq :
        (Polynomial.map (algebraMap ℝ ℂ) P_lhs).eval z /
            (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) =
        (Polynomial.map (algebraMap ℝ ℂ) P_rhs).eval z /
            (∏ j : Fin S, (z - (w j : ℂ)) * (1 - (w j : ℂ) * z)) :=
      congrArg (· / _) heval_c
    rw [hlhs_div, hrhs_div] at hdiv_eq
    exact Complex.ofReal_injective hdiv_eq.symm
  -- Step 3: Deduce |T(x)| ≤ 1 on [a, b] and extract the S + 1 equioscillation nodes
  have hrOfT_mem : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, rOfT t ∈ Set.Icc a b := by
    intro t _
    unfold rOfT
    have hc1 := Real.neg_one_le_cos t
    have hc2 := Real.cos_le_one t
    constructor <;> nlinarith
  have hrOfT_mono : StrictMonoOn rOfT (Set.Icc 0 Real.pi) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    unfold rOfT
    have hcos : Real.cos t₂ < Real.cos t₁ := Real.strictAntiOn_cos ht₁ ht₂ hlt
    nlinarith
  have hrOfT_surj : ∀ x ∈ Set.Icc a b, ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, rOfT t = x := by
    intro x hx
    set c := (a + b - 2 * x) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hba]; linarith [hx.2]
      · rw [div_le_iff₀ hba]; linarith [hx.1]
    refine ⟨Real.arccos c, ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩, ?_⟩
    unfold rOfT
    rw [Real.cos_arccos hc_mem.1 hc_mem.2]
    simp only [c]
    field_simp [ne_of_gt hba]
    ring
  have hT_bound : ∀ x ∈ Set.Icc a b, |h₀ + ∑ i : Fin S, h i * monod (K i) x| ≤ 1 := by
    intro x hx
    rcases hrOfT_surj x hx with ⟨t, ht, rfl⟩
    rw [hT_eq_cos t ht]
    exact Real.abs_cos_le_one (Φ t)
  have hex_t : ∀ k : Fin (S + 1), ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, Φ t = (k.val : ℝ) * Real.pi := by
    intro k
    have hk_mem : (k.val : ℝ) * Real.pi ∈ Set.Icc (Φ 0) (Φ Real.pi) := by
      rw [hΦ_zero, hΦ_pi]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_of_lt Real.pi_pos), ?_⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) (le_of_lt Real.pi_pos)
    exact intermediate_value_Icc (le_of_lt Real.pi_pos) hΦ_cont hk_mem
  choose tNode htNode_mem htNode_eq using hex_t
  let rNode : Fin (S + 1) → ℝ := fun k => rOfT (tNode k)
  have htNode_mono : StrictMono tNode := by
    intro k₁ k₂ hk
    by_contra hle
    have hge : tNode k₂ ≤ tNode k₁ := le_of_not_gt hle
    have hΦge : Φ (tNode k₂) ≤ Φ (tNode k₁) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact le_of_lt (hΦ_mono (htNode_mem k₂) (htNode_mem k₁) hlt)
    rw [htNode_eq k₁, htNode_eq k₂] at hΦge
    have hk_lt : (k₁.val : ℝ) * Real.pi < (k₂.val : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hk) Real.pi_pos
    linarith
  have hrNode_mono : StrictMono rNode := fun k₁ k₂ hk =>
    hrOfT_mono (htNode_mem k₁) (htNode_mem k₂) (htNode_mono hk)
  have hrNode_mem : ∀ k, rNode k ∈ Set.Icc a b := fun k => hrOfT_mem (tNode k) (htNode_mem k)
  have hrNode_equiosc : ∀ k : Fin (S + 1),
      h₀ + ∑ i : Fin S, h i * monod (K i) (rNode k) = (-1 : ℝ) ^ k.val := by
    intro k
    rw [hT_eq_cos (tNode k) (htNode_mem k), htNode_eq k]
    exact Real.cos_nat_mul_pi k.val
  -- Step 4: Define the barycentric Lagrange dual matrix bMat and prove all 3 identities
  -- via degree <= S polynomial equality at the S + 1 equioscillation nodes rNode!
  let bMat : Fin (S + 1) → Fin S → ℝ := fun k i =>
    -(∏ j : Fin S, (rNode k + K j)) /
      (K i * ∏ j ∈ Finset.univ.erase i, (K j - K i)) *
      ∏ p ∈ Finset.univ.erase k, (-K i - rNode p) / (rNode k - rNode p)
  -- Polynomials L_k(X) of degree <= S with L_k(rNode p) = δ_{kp} * D(rNode k)
  let D_poly : Polynomial ℝ := ∏ j : Fin S, (Polynomial.X + Polynomial.C (K j))
  have hD_eval : ∀ x : ℝ, D_poly.eval x = ∏ j : Fin S, (x + K j) := by
    intro x; simp [D_poly, Polynomial.eval_prod]
  have hD_deg : D_poly.natDegree ≤ S := by
    have h1 : D_poly.natDegree ≤ ∑ j : Fin S, (Polynomial.X + Polynomial.C (K j)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∑ j : Fin S, (Polynomial.X + Polynomial.C (K j)).natDegree ≤ ∑ _j : Fin S, 1 :=
      Finset.sum_le_sum fun j _ => le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    have h3 : (∑ _j : Fin S, 1) = S := by simp
    omega
  let L_poly : Fin (S + 1) → Polynomial ℝ := fun k =>
    Polynomial.C (∏ j : Fin S, (rNode k + K j)) *
      ∏ p ∈ Finset.univ.erase k,
        Polynomial.C ((rNode k - rNode p)⁻¹) * (Polynomial.X - Polynomial.C (rNode p))
  have hL_eval : ∀ (k : Fin (S + 1)) (x : ℝ),
      (L_poly k).eval x =
        (∏ j : Fin S, (rNode k + K j)) *
          ∏ p ∈ Finset.univ.erase k, (x - rNode p) / (rNode k - rNode p) := by
    intro k x
    simp only [L_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    ring
  have hL_deg : ∀ k : Fin (S + 1), (L_poly k).natDegree ≤ S := by
    intro k
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    have h1 : (∏ p ∈ Finset.univ.erase k,
        Polynomial.C ((rNode k - rNode p)⁻¹) * (Polynomial.X - Polynomial.C (rNode p))).natDegree ≤
        ∑ p ∈ Finset.univ.erase k,
          (Polynomial.C ((rNode k - rNode p)⁻¹) * (Polynomial.X - Polynomial.C (rNode p))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∑ p ∈ Finset.univ.erase k,
          (Polynomial.C ((rNode k - rNode p)⁻¹) * (Polynomial.X - Polynomial.C (rNode p))).natDegree ≤
        ∑ _p ∈ Finset.univ.erase k, 1 :=
      Finset.sum_le_sum fun p _ =>
        le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (by simp))
    have h3 : (∑ _p ∈ Finset.univ.erase k, 1) = S := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    omega
  have hL_at_node : ∀ k p : Fin (S + 1),
      (L_poly k).eval (rNode p) = if p = k then D_poly.eval (rNode k) else 0 := by
    intro k p
    rw [hL_eval, hD_eval]
    split_ifs with hpk
    · subst hpk
      have hprod1 : ∏ q ∈ Finset.univ.erase p, (rNode p - rNode q) / (rNode p - rNode q) = 1 := by
        apply Finset.prod_eq_one
        intro q hq
        have hne : rNode p - rNode q ≠ 0 := sub_ne_zero.mpr (hrNode_mono.injective.ne (Finset.mem_erase.mp hq).1.symm)
        exact div_self hne
      rw [hprod1, mul_one]
    · have hprod0 : ∏ q ∈ Finset.univ.erase k, (rNode p - rNode q) / (rNode k - rNode q) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpk, Finset.mem_univ p⟩) (by simp)
      rw [hprod0, mul_zero]
  have hL_at_pole : ∀ (k : Fin (S + 1)) (i : Fin S),
      (L_poly k).eval (-K i) = -bMat k i * K i * ∏ j ∈ Finset.univ.erase i, (K j - K i) := by
    intro k i
    rw [hL_eval]
    simp only [bMat]
    have hK_ne : K i ≠ 0 := ne_of_gt (hK i)
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (K j - K i) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (hKmono.injective.ne (Finset.mem_erase.mp hj).1)
    field_simp [hK_ne, hprod_ne]
  -- Helper: any degree <= S polynomial agreeing with ∑ c_k L_k at all rNode p equals ∑ c_k L_k
  have hnodes_finset : (Finset.univ.image rNode).card = S + 1 := by
    rw [Finset.card_image_of_injective _ hrNode_mono.injective, Finset.card_fin]
  have hlagrange_eq : ∀ (P : Polynomial ℝ) (c : Fin (S + 1) → ℝ),
      P.natDegree ≤ S →
      (∀ p : Fin (S + 1), P.eval (rNode p) = c p * D_poly.eval (rNode p)) →
      P = ∑ k : Fin (S + 1), Polynomial.C (c k) * L_poly k := by
    intro P c hPdeg hPval
    have hRdeg : (∑ k : Fin (S + 1), Polynomial.C (c k) * L_poly k).natDegree ≤ S := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun k _ => le_trans (Polynomial.natDegree_C_mul_le _ _) (hL_deg k)⟩
    refine poly_eq_of_card_roots_lt (by rw [hnodes_finset]; omega) (by rw [hnodes_finset]; omega) ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    rw [hPval p, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single p]
    · simp [hL_at_node]
    · intro k _ hkp
      simp [hL_at_node, hkp.symm]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  -- Identity 1: ∑_k L_k = D_poly  ==>  evaluating at -K_i gives ∑_k bMat k i = 0
  have hsum_L : D_poly = ∑ k : Fin (S + 1), Polynomial.C (1 : ℝ) * L_poly k :=
    hlagrange_eq D_poly (fun _ => 1) hD_deg (fun p => by simp)
  have hbMat_sum_zero : ∀ i : Fin S, ∑ k : Fin (S + 1), bMat k i = 0 := by
    intro i
    have hev := congrArg (fun p => p.eval (-K i)) hsum_L
    have hD0 : D_poly.eval (-K i) = 0 := by
      rw [hD_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    rw [hD0, Polynomial.eval_finsetSum] at hev
    have hsum_eq :
        ∑ k : Fin (S + 1), (Polynomial.C (1 : ℝ) * L_poly k).eval (-K i) =
          -(K i * ∏ j ∈ Finset.univ.erase i, (K j - K i)) * ∑ k : Fin (S + 1), bMat k i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, one_mul, hL_at_pole]
      ring
    rw [hsum_eq] at hev
    have hfac_ne : -(K i * ∏ j ∈ Finset.univ.erase i, (K j - K i)) ≠ 0 := by
      apply neg_ne_zero.mpr
      apply mul_ne_zero (ne_of_gt (hK i))
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (hKmono.injective.ne (Finset.mem_erase.mp hj).1)
    exact mul_left_cancel₀ hfac_ne (by linarith)
  -- Identity 2: f_j(X) * D_poly(X) = ∑_k f_j(rNode k) * L_k(X)  ==>  evaluating at -K_i gives dual!
  have hbMat_dual : ∀ i j : Fin S,
      ∑ k : Fin (S + 1), bMat k i * monod (K j) (rNode k) = if i = j then 1 else 0 := by
    intro i j
    let Fj_poly : Polynomial ℝ :=
      Polynomial.X * ∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l))
    have hFj_deg : Fj_poly.natDegree ≤ S := by
      have hp : (∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l))).natDegree ≤ S - 1 := by
        have h1 : (∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l))).natDegree ≤
            ∑ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l)).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have h2 : ∑ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l)).natDegree ≤
            ∑ _l ∈ Finset.univ.erase j, 1 :=
          Finset.sum_le_sum fun l _ => le_trans (Polynomial.natDegree_add_le _ _) (by simp)
        have h3 : (∑ _l ∈ Finset.univ.erase j, 1) = S - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
        omega
      have hmul : Fj_poly.natDegree ≤ 1 + (S - 1) :=
        le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (by simp : Polynomial.X.natDegree ≤ 1) hp)
      omega
    have hFj_eval : ∀ x : ℝ, Fj_poly.eval x = x * ∏ l ∈ Finset.univ.erase j, (x + K l) := by
      intro x; simp [Fj_poly, Polynomial.eval_prod]
    have hFj_at_node : ∀ p : Fin (S + 1),
        Fj_poly.eval (rNode p) = monod (K j) (rNode p) * D_poly.eval (rNode p) := by
      intro p
      rw [hFj_eval, hD_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      unfold monod
      have hpos : K j + rNode p ≠ 0 := ne_of_gt (by linarith [hK j, (hrNode_mem p).1])
      field_simp [hpos]
      ring
    have hFj_eq := hlagrange_eq Fj_poly (fun k => monod (K j) (rNode k)) hFj_deg hFj_at_node
    have hev := congrArg (fun p => p.eval (-K i)) hFj_eq
    rw [hFj_eval, Polynomial.eval_finsetSum] at hev
    have hRHS :
        ∑ k : Fin (S + 1), (Polynomial.C (monod (K j) (rNode k)) * L_poly k).eval (-K i) =
          -(K i * ∏ l ∈ Finset.univ.erase i, (K l - K i)) *
            ∑ k : Fin (S + 1), bMat k i * monod (K j) (rNode k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hL_at_pole]
      ring
    rw [hRHS] at hev
    have hfac_ne : -(K i * ∏ l ∈ Finset.univ.erase i, (K l - K i)) ≠ 0 := by
      apply neg_ne_zero.mpr
      apply mul_ne_zero (ne_of_gt (hK i))
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl
      exact sub_ne_zero.mpr (hKmono.injective.ne (Finset.mem_erase.mp hl).1)
    split_ifs with hij
    · subst hij
      have hLHS : (-K i) * ∏ l ∈ Finset.univ.erase i, (-K i + K l) =
          -(K i * ∏ l ∈ Finset.univ.erase i, (K l - K i)) * 1 := by
        have hcongr : ∏ l ∈ Finset.univ.erase i, (-K i + K l) =
            ∏ l ∈ Finset.univ.erase i, (K l - K i) :=
          Finset.prod_congr rfl fun l _ => by ring
        rw [hcongr]; ring
      rw [hLHS] at hev
      exact (mul_left_cancel₀ hfac_ne hev).symm
    · have hLHS0 : (-K i) * ∏ l ∈ Finset.univ.erase j, (-K i + K l) = 0 := by
        have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [Finset.prod_eq_zero hmem (by ring), mul_zero]
      rw [hLHS0] at hev
      exact mul_left_cancel₀ hfac_ne (by linarith)
  -- Identity 3: T(X) * D_poly(X) = ∑_k (-1)^k L_k(X)  ==>  ∑_k (-1)^k bMat k i = h_i,
  -- and checking signs of bMat k i gives ∑_k |bMat k i| = boxWeight a b K i!
  have hbMat_abs_sum : ∀ i : Fin S, ∑ k : Fin (S + 1), |bMat k i| = boxWeight a b K i := by
    intro i
    let T_poly : Polynomial ℝ :=
      Polynomial.C h₀ * D_poly +
        ∑ j : Fin S, Polynomial.C (h j) *
          (Polynomial.X * ∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l)))
    have hT_deg : T_poly.natDegree ≤ S := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hD_deg
      · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun j _ => le_trans (Polynomial.natDegree_C_mul_le _ _) ?_⟩
        have hp : (∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l))).natDegree ≤ S - 1 := by
          have h1 : (∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l))).natDegree ≤
              ∑ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l)).natDegree :=
            Polynomial.natDegree_prod_le _ _
          have h2 : ∑ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l)).natDegree ≤
              ∑ _l ∈ Finset.univ.erase j, 1 :=
            Finset.sum_le_sum fun l _ => le_trans (Polynomial.natDegree_add_le _ _) (by simp)
          have h3 : (∑ _l ∈ Finset.univ.erase j, 1) = S - 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
          omega
        have hmul : (Polynomial.X * ∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (K l))).natDegree ≤
            1 + (S - 1) :=
          le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (by simp : Polynomial.X.natDegree ≤ 1) hp)
        exact le_trans hmul (by omega)
    have hT_at_node : ∀ p : Fin (S + 1),
        T_poly.eval (rNode p) = (-1 : ℝ) ^ p.val * D_poly.eval (rNode p) := by
      intro p
      have h1 : T_poly.eval (rNode p) =
          (h₀ + ∑ j : Fin S, h j * monod (K j) (rNode p)) * D_poly.eval (rNode p) := by
        simp only [T_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_finsetSum, Polynomial.eval_X, Polynomial.eval_prod]
        rw [add_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [hD_eval, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        unfold monod
        have hpos : K j + rNode p ≠ 0 := ne_of_gt (by linarith [hK j, (hrNode_mem p).1])
        field_simp [hpos]
        ring
      rw [h1, hrNode_equiosc p]
    have hT_eq := hlagrange_eq T_poly (fun k => (-1 : ℝ) ^ k.val) hT_deg hT_at_node
    have hev := congrArg (fun p => p.eval (-K i)) hT_eq
    have hT_at_pole : T_poly.eval (-K i) =
        -(K i * ∏ l ∈ Finset.univ.erase i, (K l - K i)) * h i := by
      simp only [T_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_X, Polynomial.eval_prod]
      have hD0 : D_poly.eval (-K i) = 0 := by
        rw [hD_eval]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
      rw [hD0, mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · have hcongr : ∏ l ∈ Finset.univ.erase i, (-K i + K l) =
            ∏ l ∈ Finset.univ.erase i, (K l - K i) :=
          Finset.prod_congr rfl fun l _ => by ring
        rw [hcongr]; ring
      · intro j _ hji
        have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
        rw [Finset.prod_eq_zero hmem (by ring), mul_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hR_at_pole :
        (∑ k : Fin (S + 1), Polynomial.C ((-1 : ℝ) ^ k.val) * L_poly k).eval (-K i) =
          -(K i * ∏ l ∈ Finset.univ.erase i, (K l - K i)) *
            ∑ k : Fin (S + 1), (-1 : ℝ) ^ k.val * bMat k i := by
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hL_at_pole]
      ring
    rw [hT_at_pole, hR_at_pole] at hev
    have hfac_ne : -(K i * ∏ l ∈ Finset.univ.erase i, (K l - K i)) ≠ 0 := by
      apply neg_ne_zero.mpr
      apply mul_ne_zero (ne_of_gt (hK i))
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl
      exact sub_ne_zero.mpr (hKmono.injective.ne (Finset.mem_erase.mp hl).1)
    have hsum_alt : ∑ k : Fin (S + 1), (-1 : ℝ) ^ k.val * bMat k i = h i :=
      (mul_left_cancel₀ hfac_ne hev).symm
    -- Now check exact sign of (-1)^k * bMat k i = (-1)^{i+1} * |bMat k i|!
    have hsign_b : ∀ k : Fin (S + 1),
        (-1 : ℝ) ^ (i.val + 1) * ((-1 : ℝ) ^ k.val * bMat k i) = |bMat k i| := by
      intro k
      have hpos_val : 0 < (-1 : ℝ) ^ (i.val + 1) * ((-1 : ℝ) ^ k.val * bMat k i) := by
        simp only [bMat]
        have hnum : 0 < ∏ j : Fin S, (rNode k + K j) :=
          Finset.prod_pos fun j _ => by linarith [hK j, (hrNode_mem k).1]
        have hKpos : 0 < K i := hK i
        have hprodK :
            ∏ j ∈ Finset.univ.erase i, (K j - K i) =
              (-1 : ℝ) ^ i.val * ∏ j ∈ Finset.univ.erase i, |K j - K i| := by
          have hterm : ∀ j ∈ Finset.univ.erase i,
              K j - K i = (if j < i then (-1 : ℝ) else 1) * |K j - K i| := by
            intro j hj
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            split_ifs with hlt
            · rw [abs_of_neg (sub_neg.mpr (hKmono hlt))]; ring
            · rw [abs_of_pos (sub_pos.mpr (hKmono (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)))]; ring
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_erase_filter_lt]
        have hprodR :
            ∏ p ∈ Finset.univ.erase k, (-K i - rNode p) / (rNode k - rNode p) =
              (-1 : ℝ) ^ k.val * ∏ p ∈ Finset.univ.erase k, (K i + rNode p) / |rNode k - rNode p| := by
          have hterm : ∀ p ∈ Finset.univ.erase k,
              (-K i - rNode p) / (rNode k - rNode p) =
                (if p < k then (-1 : ℝ) else 1) * ((K i + rNode p) / |rNode k - rNode p|) := by
            intro p hp
            have hne : p ≠ k := (Finset.mem_erase.mp hp).1
            split_ifs with hlt
            · rw [abs_of_pos (sub_pos.mpr (hrNode_mono hlt))]; ring
            · rw [abs_of_neg (sub_neg.mpr (hrNode_mono (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)))]
              have hne' : rNode k - rNode p ≠ 0 :=
                ne_of_lt (sub_neg.mpr (hrNode_mono (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)))
              field_simp [hne']
              ring
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_erase_filter_lt]
        rw [hprodK, hprodR]
        have hsign_cancel :
            (-1 : ℝ) ^ (i.val + 1) * ((-1 : ℝ) ^ k.val *
              (-(∏ j : Fin S, (rNode k + K j)) /
                (K i * ((-1 : ℝ) ^ i.val * ∏ j ∈ Finset.univ.erase i, |K j - K i|)) *
                ((-1 : ℝ) ^ k.val * ∏ p ∈ Finset.univ.erase k, (K i + rNode p) / |rNode k - rNode p|))) =
            (∏ j : Fin S, (rNode k + K j)) /
              (K i * ∏ j ∈ Finset.univ.erase i, |K j - K i|) *
              ∏ p ∈ Finset.univ.erase k, (K i + rNode p) / |rNode k - rNode p| := by
          set N₁ := ∏ j : Fin S, (rNode k + K j)
          set D₁ := ∏ j ∈ Finset.univ.erase i, |K j - K i|
          set P₁ := ∏ p ∈ Finset.univ.erase k, (K i + rNode p) / |rNode k - rNode p|
          have hs2 : ((-1 : ℝ) ^ k.val) * ((-1 : ℝ) ^ k.val) = 1 := by
            rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
          have hne_i : (-1 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
          have hne_K : K i ≠ 0 := ne_of_gt hKpos
          have hne_D : D₁ ≠ 0 := ne_of_gt (Finset.prod_pos fun j hj =>
            abs_pos.mpr (sub_ne_zero.mpr (hKmono.injective.ne (Finset.mem_erase.mp hj).1)))
          rw [pow_succ]
          have hcancel : (-1 : ℝ) ^ i.val * (-1) *
              ((-1) ^ k.val * (-N₁ / (K i * ((-1) ^ i.val * D₁)) * ((-1) ^ k.val * P₁))) =
              ((-1 : ℝ) ^ i.val / (-1 : ℝ) ^ i.val) *
              (((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) * (N₁ / (K i * D₁) * P₁)) := by
            ring
          rw [hcancel, div_self hne_i, hs2, one_mul, one_mul]
        rw [hsign_cancel]
        apply mul_pos
        · apply div_pos hnum
          apply mul_pos hKpos
          apply Finset.prod_pos
          intro j hj
          exact abs_pos.mpr (sub_ne_zero.mpr (hKmono.injective.ne (Finset.mem_erase.mp hj).1))
        · apply Finset.prod_pos
          intro p hp
          exact div_pos (by linarith [hK i, (hrNode_mem p).1])
            (abs_pos.mpr (sub_ne_zero.mpr (hrNode_mono.injective.ne (Finset.mem_erase.mp hp).1.symm)))
      have habs : |(-1 : ℝ) ^ (i.val + 1) * ((-1 : ℝ) ^ k.val * bMat k i)| = |bMat k i| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        norm_num
      rw [← habs, abs_of_pos hpos_val]
    calc
      ∑ k : Fin (S + 1), |bMat k i|
        = ∑ k : Fin (S + 1), (-1 : ℝ) ^ (i.val + 1) * ((-1 : ℝ) ^ k.val * bMat k i) :=
          Finset.sum_congr rfl fun k _ => (hsign_b k).symm
      _ = (-1 : ℝ) ^ (i.val + 1) * ∑ k : Fin (S + 1), (-1 : ℝ) ^ k.val * bMat k i := by
          rw [Finset.mul_sum]
      _ = (-1 : ℝ) ^ (i.val + 1) * h i := by rw [hsum_alt]
      _ = boxWeight a b K i := by
          simp only [h]
          have hs : ((-1 : ℝ) ^ (i.val + 1)) * ((-1 : ℝ) ^ (i.val + 1)) = 1 := by
            rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [← mul_assoc, hs, one_mul]
  exact ⟨⟨h₀, h, rNode, bMat, fun _ => rfl, hT_bound, hrNode_mem, hrNode_mono, hrNode_equiosc,
    hbMat_sum_zero, hbMat_dual, hbMat_abs_sum⟩⟩

end PlanktonZolotarev

