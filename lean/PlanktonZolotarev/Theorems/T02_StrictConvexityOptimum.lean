-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PlanktonZolotarev

/-!
# Proof of T02 — Strict Convexity of Weighted Hyperbolic Box Cost, Unique Symmetric Optimum, and Gradient Enclosure
-/

private lemma t02_orderedSimplex_convex (S : ℕ) (L : ℝ) :
    Convex ℝ (orderedSimplex S L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx1 := (hx.1 i).1; have hx2 := (hx.1 i).2
    have hy1 := (hy.1 i).1; have hy2 := (hy.1 i).2
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith only [hab]
        rw [hb1]; linarith only [hy1]
      · nlinarith only [ha', hb, hx1, hy1]
    · have hsum_lt : a * x i + b * y i < a * L + b * L := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hy2]
        · nlinarith only [ha', hb, hx2, hy2]
      have hL_eq : a * L + b * L = L := by linear_combination L * hab
      linarith only [hsum_lt, hL_eq]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxj : x j < x i := hx.2 hij
    have hyj : y j < y i := hy.2 hij
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith only [hab]
      rw [hb1]; linarith only [hyj]
    · nlinarith only [ha', hb, hxj, hyj]

-- Helper: 1D strict convexity on Ioi 0 from strictly increasing derivative (via MVT)
private lemma t02_strictConvexOn_Ioi_of_deriv_strictMono {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn f' (Set.Ioi 0)) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  suffices h : ∀ u v : ℝ, u ∈ Set.Ioi (0 : ℝ) → v ∈ Set.Ioi (0 : ℝ) → u < v →
      ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 → f (α * u + β * v) < α * f u + β * f v by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact h x y hx hy hlt a b ha hb hab
    · rw [add_comm (a * x) (b * y), add_comm (a * f x) (b * f y)]
      exact h y x hy hx hgt b a hb ha (by linarith only [hab])
  intro u v hu hv huv α β hα hβ hαβ
  set m : ℝ := α * u + β * v
  have hm_u : m - u = β * (v - u) := by dsimp only [m]; linear_combination u * hαβ
  have hv_m : v - m = α * (v - u) := by dsimp only [m]; linear_combination -v * hαβ
  have hum : u < m := by
    have : 0 < β * (v - u) := mul_pos hβ (sub_pos.mpr huv); linarith only [hm_u, this]
  have hmv : m < v := by
    have : 0 < α * (v - u) := mul_pos hα (sub_pos.mpr huv); linarith only [hv_m, this]
  have hcont1 : ContinuousOn f (Set.Icc u m) := fun t ht =>
    (hd t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn f (Set.Icc m v) := fun t ht =>
    (hd t (lt_of_lt_of_le (lt_trans hu hum) ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hum hcont1
    fun t ht => hd t (lt_trans hu ht.1)
  obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hmv hcont2
    fun t ht => hd t (lt_trans (lt_trans hu hum) ht.1)
  have hlt_d : f' c₁ < f' c₂ := hmono (lt_trans hu hc₁.1) (lt_trans (lt_trans hu hum) hc₂.1)
    (lt_trans hc₁.2 hc₂.1)
  rw [hslope1, hslope2] at hlt_d
  rw [hm_u, hv_m, div_lt_div_iff₀ (mul_pos hβ (sub_pos.mpr huv)) (mul_pos hα (sub_pos.mpr huv))] at hlt_d
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have h1 : (f m - f u) * α < (f v - f m) * β := by nlinarith only [hlt_d, hvu_pos]
  linear_combination h1 - f m * hαβ

-- Helper: 1D convexity on Ioi 0 from monotone derivative (via MVT)
private lemma t02_convexOn_Ioi_of_deriv_mono {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Set.Ioi 0)) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith only [hab]
    rw [hb1]; simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith only [hab]
    rw [ha1]; simp
  by_cases hxy : x = y
  · subst hxy
    have h1 : a * x + b * x = x := by linear_combination x * hab
    have h2 : a * f x + b * f x = f x := by linear_combination f x * hab
    rw [h1, h2]
  suffices h : ∀ u v : ℝ, u ∈ Set.Ioi (0 : ℝ) → v ∈ Set.Ioi (0 : ℝ) → u < v →
      ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 → f (α * u + β * v) ≤ α * f u + β * f v by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact h x y hx hy hlt a b ha' hb' hab
    · rw [add_comm (a * x) (b * y), add_comm (a * f x) (b * f y)]
      exact h y x hy hx hgt b a hb' ha' (by linarith only [hab])
  intro u v hu hv huv α β hα hβ hαβ
  set m : ℝ := α * u + β * v
  have hm_u : m - u = β * (v - u) := by dsimp only [m]; linear_combination u * hαβ
  have hv_m : v - m = α * (v - u) := by dsimp only [m]; linear_combination -v * hαβ
  have hum : u < m := by
    have : 0 < β * (v - u) := mul_pos hβ (sub_pos.mpr huv); linarith only [hm_u, this]
  have hmv : m < v := by
    have : 0 < α * (v - u) := mul_pos hα (sub_pos.mpr huv); linarith only [hv_m, this]
  have hcont1 : ContinuousOn f (Set.Icc u m) := fun t ht =>
    (hd t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn f (Set.Icc m v) := fun t ht =>
    (hd t (lt_of_lt_of_le (lt_trans hu hum) ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hum hcont1
    fun t ht => hd t (lt_trans hu ht.1)
  obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hmv hcont2
    fun t ht => hd t (lt_trans (lt_trans hu hum) ht.1)
  have hle_d : f' c₁ ≤ f' c₂ := hmono (lt_trans hu hc₁.1) (lt_trans (lt_trans hu hum) hc₂.1)
    (le_of_lt (lt_trans hc₁.2 hc₂.1))
  rw [hslope1, hslope2] at hle_d
  rw [hm_u, hv_m, div_le_div_iff₀ (mul_pos hβ (sub_pos.mpr huv)) (mul_pos hα (sub_pos.mpr huv))] at hle_d
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have h1 : (f m - f u) * α ≤ (f v - f m) * β := by nlinarith only [hle_d, hvu_pos]
  linear_combination h1 - f m * hαβ

-- Strict convexity of x ↦ -log(sinh x) on (0, ∞)
private lemma t02_strictConvex_neg_log_sinh :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x => -Real.log (Real.sinh x)) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t => -Real.log (Real.sinh t)) (-(Real.cosh x / Real.sinh x)) x := fun x hx => by
    have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    exact ((Real.hasDerivAt_sinh x).log (ne_of_gt hsh)).neg
  have hderiv2 : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t => -(Real.cosh t / Real.sinh t)) (1 / Real.sinh x ^ 2) x := fun x hx => by
    have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have hq := (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) (ne_of_gt hsh)
    convert hq.neg using 1
    have hid := Real.cosh_sq_sub_sinh_sq x
    field_simp [ne_of_gt hsh]
    linear_combination -hid
  have hmono : StrictMonoOn (fun x => -(Real.cosh x / Real.sinh x)) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun x hx => (hderiv2 x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv2 x hx).deriv]
      have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
      positivity
  exact t02_strictConvexOn_Ioi_of_deriv_strictMono hderiv hmono

-- Convexity of t ↦ log(cosh(t/2)/sinh(t/2)) on (0, ∞)
private lemma t02_convex_log_coth_half :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t => Real.log (Real.cosh (t / 2) / Real.sinh (t / 2))) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => Real.log (Real.cosh (x / 2) / Real.sinh (x / 2)))
        (-(1 / (2 * Real.sinh (t / 2) * Real.cosh (t / 2)))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsh : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by linarith only [ht0])
    have hch : 0 < Real.cosh (t / 2) := Real.cosh_pos _
    have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have hch_d : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (Real.sinh (t / 2) * (1 / 2)) t :=
      hhalf.cosh
    have hsh_d : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (Real.cosh (t / 2) * (1 / 2)) t :=
      hhalf.sinh
    have hq := (hch_d.div hsh_d (ne_of_gt hsh)).log (ne_of_gt (div_pos hch hsh))
    convert hq using 1
    simp only [Pi.div_apply]
    have hid := Real.cosh_sq_sub_sinh_sq (t / 2)
    have hch2 : Real.cosh (t / 2) ^ 2 = 1 + Real.sinh (t / 2) ^ 2 := by linarith only [hid]
    field_simp [ne_of_gt hsh, ne_of_gt hch]
    rw [hch2]; ring
  have hderiv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => -(1 / (2 * Real.sinh (x / 2) * Real.cosh (x / 2))))
        ((Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2) /
          (4 * Real.sinh (t / 2) ^ 2 * Real.cosh (t / 2) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsh : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by linarith only [ht0])
    have hch : 0 < Real.cosh (t / 2) := Real.cosh_pos _
    have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have hprod : HasDerivAt (fun x : ℝ => 2 * Real.sinh (x / 2) * Real.cosh (x / 2))
        (Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2) t := by
      have h1 := (hhalf.sinh.const_mul 2).mul hhalf.cosh
      convert h1 using 1; ring
    have hinv := (hprod.inv (by positivity)).neg
    convert hinv using 1
    · funext x; simp [one_div]
    · field_simp [ne_of_gt hsh, ne_of_gt hch]; ring
  have hmono : MonotoneOn (fun t => -(1 / (2 * Real.sinh (t / 2) * Real.cosh (t / 2)))) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hderiv2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv2 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv2 t ht).deriv]
      have hsh : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.mpr (by linarith only [show 0 < t from ht])
      have hch : 0 < Real.cosh (t / 2) := Real.cosh_pos _
      positivity
  exact t02_convexOn_Ioi_of_deriv_mono hderiv hmono

-- Positivity & log decomposition of hypBoxWeight on orderedSimplex S L
private lemma t02_hypBoxWeight_pos_and_log {S : ℕ} {L : ℝ} (hL : 0 < L)
    {θ : Fin S → ℝ} (hθ : θ ∈ orderedSimplex S L) (i : Fin S) :
    0 < hypBoxWeight L θ i ∧
    Real.log (hypBoxWeight L θ i) =
      Real.log (Real.sinh L) + (-Real.log (Real.sinh (θ i))) +
        (-Real.log (Real.sinh (L - θ i))) +
        ∑ j ∈ Finset.univ.erase i,
          Real.log (Real.cosh (|θ i - θ j| / 2) / Real.sinh (|θ i - θ j| / 2)) := by
  have hshL : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hshi : 0 < Real.sinh (θ i) := Real.sinh_pos_iff.mpr (hθ.1 i).1
  have hshLi : 0 < Real.sinh (L - θ i) := Real.sinh_pos_iff.mpr (by linarith only [(hθ.1 i).2])
  have hr_pos : 0 < hypRange L (θ i) := by
    unfold hypRange; positivity
  have hcoth_pos : ∀ j ∈ Finset.univ.erase i, 0 < cothHalfAbs (θ i - θ j) := by
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have habs : 0 < |θ i - θ j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (hθ.2.injective h).symm))
    unfold cothHalfAbs
    exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (by linarith only [habs]))
  have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, cothHalfAbs (θ i - θ j) :=
    Finset.prod_pos hcoth_pos
  have hpos : 0 < hypBoxWeight L θ i := mul_pos (div_pos two_pos hr_pos) hprod_pos
  refine ⟨hpos, ?_⟩
  unfold hypBoxWeight
  rw [Real.log_mul (ne_of_gt (div_pos two_pos hr_pos)) (ne_of_gt hprod_pos),
    Real.log_prod fun j hj => ne_of_gt (hcoth_pos j hj)]
  have h2r : 2 / hypRange L (θ i) = Real.sinh L / (Real.sinh (θ i) * Real.sinh (L - θ i)) := by
    unfold hypRange; field_simp [ne_of_gt hshL, ne_of_gt hshi, ne_of_gt hshLi]
  rw [h2r, Real.log_div (ne_of_gt hshL) (ne_of_gt (mul_pos hshi hshLi)),
    Real.log_mul (ne_of_gt hshi) (ne_of_gt hshLi)]
  unfold cothHalfAbs
  ring

-- Each hypBoxWeight L · i is ConvexOn orderedSimplex S L, and strictly convex when x i ≠ y i
private lemma t02_hypBoxWeight_convex {S : ℕ} {L : ℝ} (hL : 0 < L) (i : Fin S) :
    ConvexOn ℝ (orderedSimplex S L) (fun θ => hypBoxWeight L θ i) ∧
    ∀ x ∈ orderedSimplex S L, ∀ y ∈ orderedSimplex S L, x i ≠ y i →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        hypBoxWeight L (a • x + b • y) i < a * hypBoxWeight L x i + b * hypBoxWeight L y i := by
  have hconv_set := t02_orderedSimplex_convex S L
  have hlog_ineq : ∀ x ∈ orderedSimplex S L, ∀ y ∈ orderedSimplex S L,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        Real.log (hypBoxWeight L (a • x + b • y) i) ≤
          a * Real.log (hypBoxWeight L x i) + b * Real.log (hypBoxWeight L y i) ∧
        (x i ≠ y i → 0 < a → 0 < b →
          Real.log (hypBoxWeight L (a • x + b • y) i) <
            a * Real.log (hypBoxWeight L x i) + b * Real.log (hypBoxWeight L y i)) := by
    intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ orderedSimplex S L := hconv_set hx hy ha hb hab
    rw [(t02_hypBoxWeight_pos_and_log hL hxy i).2,
      (t02_hypBoxWeight_pos_and_log hL hx i).2,
      (t02_hypBoxWeight_pos_and_log hL hy i).2]
    have h1_le : -Real.log (Real.sinh ((a • x + b • y) i)) ≤
        a * (-Real.log (Real.sinh (x i))) + b * (-Real.log (Real.sinh (y i))) := by
      simpa [smul_eq_mul] using t02_strictConvex_neg_log_sinh.convexOn.2 (hx.1 i).1 (hy.1 i).1 ha hb hab
    have h2_le : -Real.log (Real.sinh (L - (a • x + b • y) i)) ≤
        a * (-Real.log (Real.sinh (L - x i))) + b * (-Real.log (Real.sinh (L - y i))) := by
      have hcomb : L - (a • x + b • y) i = a • (L - x i) + b • (L - y i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -L * hab
      rw [hcomb]
      simpa [smul_eq_mul] using t02_strictConvex_neg_log_sinh.convexOn.2
        (show 0 < L - x i by linarith only [(hx.1 i).2])
        (show 0 < L - y i by linarith only [(hy.1 i).2]) ha hb hab
    have hsum_le : ∑ j ∈ Finset.univ.erase i,
          Real.log (Real.cosh (|(a • x + b • y) i - (a • x + b • y) j| / 2) /
            Real.sinh (|(a • x + b • y) i - (a • x + b • y) j| / 2)) ≤
        a * (∑ j ∈ Finset.univ.erase i,
          Real.log (Real.cosh (|x i - x j| / 2) / Real.sinh (|x i - x j| / 2))) +
        b * (∑ j ∈ Finset.univ.erase i,
          Real.log (Real.cosh (|y i - y j| / 2) / Real.sinh (|y i - y j| / 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne hne with hji | hij
      · have hdx : 0 < x j - x i := sub_pos.mpr (hx.2 hji)
        have hdy : 0 < y j - y i := sub_pos.mpr (hy.2 hji)
        have hdxy : 0 < (a • x + b • y) j - (a • x + b • y) i := sub_pos.mpr (hxy.2 hji)
        have ha1 : |(a • x + b • y) i - (a • x + b • y) j| = a • (x j - x i) + b • (y j - y i) := by
          rw [abs_sub_comm, abs_of_pos hdxy]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have ha2 : |x i - x j| = x j - x i := by rw [abs_sub_comm, abs_of_pos hdx]
        have ha3 : |y i - y j| = y j - y i := by rw [abs_sub_comm, abs_of_pos hdy]
        rw [ha1, ha2, ha3]
        simpa [smul_eq_mul] using t02_convex_log_coth_half.2 hdx hdy ha hb hab
      · have hdx : 0 < x i - x j := sub_pos.mpr (hx.2 hij)
        have hdy : 0 < y i - y j := sub_pos.mpr (hy.2 hij)
        have hdxy : 0 < (a • x + b • y) i - (a • x + b • y) j := sub_pos.mpr (hxy.2 hij)
        have ha1 : |(a • x + b • y) i - (a • x + b • y) j| = a • (x i - x j) + b • (y i - y j) := by
          rw [abs_of_pos hdxy]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have ha2 : |x i - x j| = x i - x j := abs_of_pos hdx
        have ha3 : |y i - y j| = y i - y j := abs_of_pos hdy
        rw [ha1, ha2, ha3]
        simpa [smul_eq_mul] using t02_convex_log_coth_half.2 hdx hdy ha hb hab
    have hconst : Real.log (Real.sinh L) = a * Real.log (Real.sinh L) + b * Real.log (Real.sinh L) := by
      linear_combination -Real.log (Real.sinh L) * hab
    refine ⟨by linarith only [hconst, h1_le, h2_le, hsum_le], fun hne ha' hb' => ?_⟩
    have h1_lt : -Real.log (Real.sinh ((a • x + b • y) i)) <
        a * (-Real.log (Real.sinh (x i))) + b * (-Real.log (Real.sinh (y i))) := by
      simpa [smul_eq_mul] using t02_strictConvex_neg_log_sinh.2 (hx.1 i).1 (hy.1 i).1 hne ha' hb' hab
    linarith only [hconst, h1_lt, h2_le, hsum_le]
  refine ⟨⟨hconv_set, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx y hy hne a b ha hb hab => ?_⟩
  · have hxy := hconv_set hx hy ha hb hab
    have hlog := (hlog_ineq x hx y hy a b ha hb hab).1
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (t02_hypBoxWeight_pos_and_log hL hxy i).1] at hexp
    have hconv_exp := convexOn_exp.2 (Set.mem_univ (Real.log (hypBoxWeight L x i)))
      (Set.mem_univ (Real.log (hypBoxWeight L y i))) ha hb hab
    simp only [smul_eq_mul, Real.exp_log (t02_hypBoxWeight_pos_and_log hL hx i).1,
      Real.exp_log (t02_hypBoxWeight_pos_and_log hL hy i).1] at hconv_exp ⊢
    exact le_trans hexp hconv_exp
  · have hxy := hconv_set hx hy (le_of_lt ha) (le_of_lt hb) hab
    have hlog := (hlog_ineq x hx y hy a b (le_of_lt ha) (le_of_lt hb) hab).2 hne ha hb
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (t02_hypBoxWeight_pos_and_log hL hxy i).1] at hexp
    have hconv_exp := convexOn_exp.2 (Set.mem_univ (Real.log (hypBoxWeight L x i)))
      (Set.mem_univ (Real.log (hypBoxWeight L y i))) (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul, Real.exp_log (t02_hypBoxWeight_pos_and_log hL hx i).1,
      Real.exp_log (t02_hypBoxWeight_pos_and_log hL hy i).1] at hconv_exp
    exact lt_of_lt_of_le hexp hconv_exp

-- Part 1: Strict convexity of hypWeightedCost L α on orderedSimplex S L
private lemma t02_strictConvex_weighted {S : ℕ} {L : ℝ} (hL : 0 < L)
    (α : Fin S → ℝ) (hα : ∀ i, 0 < α i) :
    StrictConvexOn ℝ (orderedSimplex S L) (hypWeightedCost L α) := by
  refine ⟨t02_orderedSimplex_convex S L, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hne_i : ∃ i₀ : Fin S, x i₀ ≠ y i₀ := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne_i
  unfold hypWeightedCost
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hle := (t02_hypBoxWeight_convex hL i).1.2 hx hy (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hα i))
    linarith only [hmul]
  · have hlt := (t02_hypBoxWeight_convex hL i₀).2 x hx y hy hi₀ a b ha hb hab
    have hmul := mul_lt_mul_of_pos_left hlt (hα i₀)
    linarith only [hmul]

-- Smoothness of hypTotalCost L on orderedSimplex S L
private lemma t02_hypTotalCost_diff {S : ℕ} {L : ℝ} (hL : 0 < L)
    {θ : Fin S → ℝ} (hθ : θ ∈ orderedSimplex S L) :
    DifferentiableAt ℝ (hypTotalCost L) θ := by
  unfold hypTotalCost
  refine DifferentiableAt.fun_sum fun i _ => ?_
  unfold hypBoxWeight
  have hshL : Real.sinh L ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hL)
  have hshi : Real.sinh (θ i) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (hθ.1 i).1)
  have hshLi : Real.sinh (L - θ i) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith only [(hθ.1 i).2]))
  have hcoord : ∀ k : Fin S, DifferentiableAt ℝ (fun x : Fin S → ℝ => x k) θ := fun k =>
    differentiableAt_pi.mp differentiableAt_id k
  have hrange_diff : DifferentiableAt ℝ (fun x : Fin S → ℝ => 2 / hypRange L (x i)) θ := by
    unfold hypRange
    have h1 : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.sinh (x i)) θ :=
      DifferentiableAt.comp (g := Real.sinh) θ (Real.hasDerivAt_sinh (θ i)).differentiableAt (hcoord i)
    have h2 : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.sinh (L - x i)) θ :=
      DifferentiableAt.comp (g := Real.sinh) θ (Real.hasDerivAt_sinh (L - θ i)).differentiableAt
        ((differentiableAt_const L).sub (hcoord i))
    have hnum : DifferentiableAt ℝ (fun x : Fin S → ℝ => 2 * Real.sinh (x i) * Real.sinh (L - x i) / Real.sinh L) θ := by
      have hmul : DifferentiableAt ℝ (fun x : Fin S → ℝ => 2 * Real.sinh (x i) * Real.sinh (L - x i)) θ :=
        ((differentiableAt_const 2).fun_mul h1).fun_mul h2
      have hdiv : DifferentiableAt ℝ (fun x : Fin S → ℝ => 2 * Real.sinh (x i) * Real.sinh (L - x i) * (Real.sinh L)⁻¹) θ :=
        hmul.fun_mul (differentiableAt_const (Real.sinh L)⁻¹)
      simp_rw [div_eq_mul_inv]; exact hdiv
    have hr_ne : 2 * Real.sinh (θ i) * Real.sinh (L - θ i) / Real.sinh L ≠ 0 := by
      have h1' : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
      have h2' : 0 < Real.sinh (θ i) := Real.sinh_pos_iff.mpr (hθ.1 i).1
      have h3' : 0 < Real.sinh (L - θ i) := Real.sinh_pos_iff.mpr (by linarith only [(hθ.1 i).2])
      positivity
    have hinv_num : DifferentiableAt ℝ (fun x : Fin S → ℝ => 2 * (2 * Real.sinh (x i) * Real.sinh (L - x i) / Real.sinh L)⁻¹) θ :=
      (differentiableAt_const 2).fun_mul (hnum.inv hr_ne)
    simp_rw [div_eq_mul_inv]; exact hinv_num
  have hprod_diff : DifferentiableAt ℝ
      (fun x : Fin S → ℝ => ∏ j ∈ Finset.univ.erase i, cothHalfAbs (x i - x j)) θ := by
    have hfactor : ∀ j ∈ Finset.univ.erase i, DifferentiableAt ℝ (fun x : Fin S → ℝ => cothHalfAbs (x i - x j)) θ := by
      intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      have hdiff_ne : θ i - θ j ≠ 0 := sub_ne_zero.mpr fun h => hne (hθ.2.injective h).symm
      rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
      · have hev : (fun x : Fin S → ℝ => cothHalfAbs (x i - x j)) =ᶠ[nhds θ]
            (fun x : Fin S → ℝ => Real.cosh ((x j - x i) / 2) / Real.sinh ((x j - x i) / 2)) := by
          have hopen : IsOpen {x : Fin S → ℝ | x i - x j < 0} :=
            isOpen_lt ((continuous_apply i).sub (continuous_apply j)) continuous_const
          filter_upwards [hopen.mem_nhds hneg] with x hx
          unfold cothHalfAbs
          rw [abs_of_neg hx]; ring_nf
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        have hlin : DifferentiableAt ℝ (fun x : Fin S → ℝ => (x j - x i) / 2) θ := by
          have h1 : DifferentiableAt ℝ (fun x : Fin S → ℝ => (x j - x i) * (2 : ℝ)⁻¹) θ :=
            ((hcoord j).fun_sub (hcoord i)).fun_mul (differentiableAt_const (2 : ℝ)⁻¹)
          simp_rw [div_eq_mul_inv]; exact h1
        have hch : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.cosh ((x j - x i) / 2)) θ :=
          DifferentiableAt.comp (g := Real.cosh) θ (Real.hasDerivAt_cosh _).differentiableAt hlin
        have hsh : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.sinh ((x j - x i) / 2)) θ :=
          DifferentiableAt.comp (g := Real.sinh) θ (Real.hasDerivAt_sinh _).differentiableAt hlin
        have hsh_ne : Real.sinh ((θ j - θ i) / 2) ≠ 0 :=
          ne_of_gt (Real.sinh_pos_iff.mpr (by linarith only [hneg] : 0 < (θ j - θ i) / 2))
        have hq : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.cosh ((x j - x i) / 2) * (Real.sinh ((x j - x i) / 2))⁻¹) θ :=
          hch.fun_mul (hsh.inv hsh_ne)
        simp_rw [div_eq_mul_inv]; exact hq
      · have hev : (fun x : Fin S → ℝ => cothHalfAbs (x i - x j)) =ᶠ[nhds θ]
            (fun x : Fin S → ℝ => Real.cosh ((x i - x j) / 2) / Real.sinh ((x i - x j) / 2)) := by
          have hopen : IsOpen {x : Fin S → ℝ | 0 < x i - x j} :=
            isOpen_lt continuous_const ((continuous_apply i).sub (continuous_apply j))
          filter_upwards [hopen.mem_nhds hpos] with x hx
          unfold cothHalfAbs
          rw [abs_of_pos hx]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        have hlin : DifferentiableAt ℝ (fun x : Fin S → ℝ => (x i - x j) / 2) θ := by
          have h1 : DifferentiableAt ℝ (fun x : Fin S → ℝ => (x i - x j) * (2 : ℝ)⁻¹) θ :=
            ((hcoord i).fun_sub (hcoord j)).fun_mul (differentiableAt_const (2 : ℝ)⁻¹)
          simp_rw [div_eq_mul_inv]; exact h1
        have hch : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.cosh ((x i - x j) / 2)) θ :=
          DifferentiableAt.comp (g := Real.cosh) θ (Real.hasDerivAt_cosh _).differentiableAt hlin
        have hsh : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.sinh ((x i - x j) / 2)) θ :=
          DifferentiableAt.comp (g := Real.sinh) θ (Real.hasDerivAt_sinh _).differentiableAt hlin
        have hsh_ne : Real.sinh ((θ i - θ j) / 2) ≠ 0 :=
          ne_of_gt (Real.sinh_pos_iff.mpr (by linarith only [hpos] : 0 < (θ i - θ j) / 2))
        have hq : DifferentiableAt ℝ (fun x : Fin S → ℝ => Real.cosh ((x i - x j) / 2) * (Real.sinh ((x i - x j) / 2))⁻¹) θ :=
          hch.fun_mul (hsh.inv hsh_ne)
        simp_rw [div_eq_mul_inv]; exact hq
    have hind_prod : ∀ s : Finset (Fin S),
        (∀ j ∈ s, DifferentiableAt ℝ (fun x : Fin S → ℝ => cothHalfAbs (x i - x j)) θ) →
        DifferentiableAt ℝ (fun x : Fin S → ℝ => ∏ j ∈ s, cothHalfAbs (x i - x j)) θ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [differentiableAt_const]
      | insert a t ha ih =>
        intro hs
        simp_rw [Finset.prod_insert ha]
        exact (hs a (Finset.mem_insert_self a t)).fun_mul
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact hind_prod (Finset.univ.erase i) hfactor
  exact hrange_diff.mul hprod_diff

-- Elementary bound: sinh t ≤ t * cosh L for t ∈ [0, L]
private lemma t02_sinh_le_mul_cosh {L t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L) :
    Real.sinh t ≤ t * Real.cosh L := by
  let g : ℝ → ℝ := fun x => x * Real.cosh L - Real.sinh x
  have hg_d : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (Real.cosh L - Real.cosh x) x := fun x _ => by
    convert ((hasDerivAt_id x).mul_const (Real.cosh L)).sub (Real.hasDerivAt_sinh x) using 1
    · funext y; simp [g]
    · ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hg_d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) t := interior_subset hx
      rw [(hg_d x hxIcc).deriv]
      have hch_le : Real.cosh x ≤ Real.cosh L :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hxIcc.1, abs_of_nonneg (le_trans hxIcc.1 (le_trans hxIcc.2 htL))]; exact le_trans hxIcc.2 htL)
      linarith only [hch_le]
  have hge := hg_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at hge
  linarith only [hge]

-- Symmetry of hypTotalCost under reflection θ ↦ L - θ ∘ Fin.rev
private lemma t02_hypTotalCost_reflect {S : ℕ} {L : ℝ} (θ : Fin S → ℝ) :
    hypTotalCost L (fun i => L - θ i.rev) = hypTotalCost L θ := by
  unfold hypTotalCost
  let e : Fin S ≃ Fin S := Fin.revPerm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [e]
  unfold hypBoxWeight hypRange
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have h1 : 2 * Real.sinh (L - θ i) * Real.sinh (L - (L - θ i)) / Real.sinh L =
      2 * Real.sinh (θ i) * Real.sinh (L - θ i) / Real.sinh L := by
    rw [sub_sub_cancel]; ring
  rw [h1]
  congr 1
  refine Finset.prod_bij (fun j _ => j.rev) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    intro h; exact hj (by simpa [Fin.rev_rev] using congrArg Fin.rev h)
  · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
  · intro j hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    intro h; exact hj (by simpa [Fin.rev_rev] using congrArg Fin.rev h)
  · intro j _
    unfold cothHalfAbs
    have habs : |(L - θ i) - (L - θ j.rev)| = |θ i - θ j.rev| := by
      have : (L - θ i) - (L - θ j.rev) = -(θ i - θ j.rev) := by ring
      rw [this, abs_neg]
    rw [habs]

theorem t02_strict_convexity_unique_symmetric_optimum :
    ∀ (S : ℕ), 1 ≤ S → ∀ (L : ℝ), 0 < L →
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
          hypTotalCost L θStar ≤ hypTotalCost L θ)) := by
  intro S hS L hL
  have hstrict_all : ∀ (α : Fin S → ℝ), (∀ i, 0 < α i) →
      StrictConvexOn ℝ (orderedSimplex S L) (hypWeightedCost L α) :=
    fun α hα => t02_strictConvex_weighted hL α hα
  have hstrict_tot : StrictConvexOn ℝ (orderedSimplex S L) (hypTotalCost L) := by
    have heq : (hypTotalCost L : (Fin S → ℝ) → ℝ) = hypWeightedCost L (fun _ : Fin S => 1) := by
      funext θ; unfold hypTotalCost hypWeightedCost; simp
    rw [heq]; exact hstrict_all (fun _ => 1) fun _ => zero_lt_one
  -- Existence & uniqueness of global minimizer on orderedSimplex S L
  have hex_uniq : ∃! θStar : Fin S → ℝ,
      θStar ∈ orderedSimplex S L ∧
      ∀ θ ∈ orderedSimplex S L, hypTotalCost L θStar ≤ hypTotalCost L θ := by
    -- Explicit interior point θ₀ i = L * (S - i) / (S + 1)
    let θ₀ : Fin S → ℝ := fun i => L * ((S - i.val : ℝ) / ((S : ℝ) + 1))
    have hθ₀_mem : θ₀ ∈ orderedSimplex S L := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have hi : (i.val : ℝ) < (S : ℝ) := by exact_mod_cast i.isLt
        have hpos : 0 < (S - i.val : ℝ) := by linarith only [hi]
        have hlt1 : (S - i.val : ℝ) / ((S : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith only [Nat.cast_nonneg (α := ℝ) i.val]
        refine ⟨by positivity, ?_⟩
        nlinarith only [hL, hlt1]
      · have hij_r : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
        dsimp only [θ₀]
        apply mul_lt_mul_of_pos_left _ hL
        exact div_lt_div_of_pos_right (by linarith only [hij_r]) (by positivity)
    set M₀ : ℝ := hypTotalCost L θ₀
    have hM₀_pos : 0 < M₀ := by
      unfold M₀ hypTotalCost
      exact Finset.sum_pos (fun i _ => (t02_hypBoxWeight_pos_and_log hL hθ₀_mem i).1)
        ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
    set δ : ℝ := min (L / (2 * ((S : ℝ) + 1))) (1 / ((M₀ + 1) * Real.cosh L))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let K : Set (Fin S → ℝ) :=
      {θ | (∀ i, δ ≤ θ i ∧ θ i ≤ L - δ) ∧ ∀ i j : Fin S, i < j → δ ≤ θ i - θ j}
    have hK_sub : K ⊆ orderedSimplex S L := fun θ hθ =>
      ⟨fun i => ⟨lt_of_lt_of_le hδ_pos (hθ.1 i).1, by linarith only [hδ_pos, (hθ.1 i).2]⟩,
       fun i j hij => by linarith only [hδ_pos, hθ.2 i j hij]⟩
    have hθ₀_K : θ₀ ∈ K := by
      have hδ_le : δ ≤ L / (2 * ((S : ℝ) + 1)) := min_le_left _ _
      refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
      · have hi1 : (1 : ℝ) ≤ (S : ℝ) - (i.val : ℝ) := by
          have : (i.val : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast i.isLt
          linarith only [this]
        dsimp only [θ₀]
        have h1 : L / (2 * ((S : ℝ) + 1)) ≤ L * ((1 : ℝ) / ((S : ℝ) + 1)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_left (le_of_lt hL) (by positivity) (by linarith)
        have h2 : L * ((1 : ℝ) / ((S : ℝ) + 1)) ≤ L * (((S : ℝ) - (i.val : ℝ)) / ((S : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi1 (by positivity)) (le_of_lt hL)
        linarith only [hδ_le, h1, h2]
      · dsimp only [θ₀]
        have hdiff : L - L * (((S : ℝ) - (i.val : ℝ)) / ((S : ℝ) + 1)) =
            L * (((i.val : ℝ) + 1) / ((S : ℝ) + 1)) := by
          field_simp [show (S : ℝ) + 1 ≠ 0 by positivity]; ring
        have h1 : L / (2 * ((S : ℝ) + 1)) ≤ L * (((i.val : ℝ) + 1) / ((S : ℝ) + 1)) := by
          have hi0 : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) i.val]
          calc L / (2 * ((S : ℝ) + 1)) ≤ L * ((1 : ℝ) / ((S : ℝ) + 1)) := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_left (le_of_lt hL) (by positivity) (by linarith)
            _ ≤ L * (((i.val : ℝ) + 1) / ((S : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi0 (by positivity)) (le_of_lt hL)
        linarith only [hδ_le, hdiff, h1]
      · have hij1 : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
          have : i.val + 1 ≤ j.val := hij
          have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
          linarith only [h1]
        dsimp only [θ₀]
        have hdiff : L * (((S : ℝ) - (i.val : ℝ)) / ((S : ℝ) + 1)) -
            L * (((S : ℝ) - (j.val : ℝ)) / ((S : ℝ) + 1)) =
            L * (((j.val : ℝ) - (i.val : ℝ)) / ((S : ℝ) + 1)) := by ring
        have h1 : L / (2 * ((S : ℝ) + 1)) ≤ L * (((j.val : ℝ) - (i.val : ℝ)) / ((S : ℝ) + 1)) := by
          calc L / (2 * ((S : ℝ) + 1)) ≤ L * ((1 : ℝ) / ((S : ℝ) + 1)) := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_left (le_of_lt hL) (by positivity) (by linarith)
            _ ≤ L * (((j.val : ℝ) - (i.val : ℝ)) / ((S : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hij1 (by positivity)) (le_of_lt hL)
        linarith only [hδ_le, hdiff, h1]
    have hK_compact : IsCompact K := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin S => Set.Icc (0 : ℝ) L) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      refine hbox.of_isClosed_subset ?_ fun θ hθ i _ =>
        ⟨le_trans (le_of_lt hδ_pos) (hθ.1 i).1, le_trans (hθ.1 i).2 (by linarith only [hδ_pos])⟩
      have h1 : IsClosed {θ : Fin S → ℝ | ∀ i, δ ≤ θ i ∧ θ i ≤ L - δ} := by
        have heq : {θ : Fin S → ℝ | ∀ i, δ ≤ θ i ∧ θ i ≤ L - δ} =
            ⋂ i : Fin S, ({θ : Fin S → ℝ | δ ≤ θ i} ∩ {θ : Fin S → ℝ | θ i ≤ L - δ}) := by
          ext θ; simp
        rw [heq]
        exact isClosed_iInter fun i =>
          (isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_le (continuous_apply i) continuous_const)
      have h2 : IsClosed {θ : Fin S → ℝ | ∀ i j : Fin S, i < j → δ ≤ θ i - θ j} := by
        have heq : {θ : Fin S → ℝ | ∀ i j : Fin S, i < j → δ ≤ θ i - θ j} =
            ⋂ i : Fin S, ⋂ j : Fin S, ⋂ (_ : i < j), {θ : Fin S → ℝ | δ ≤ θ i - θ j} := by
          ext θ; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const ((continuous_apply i).sub (continuous_apply j))
      exact h1.inter h2
    have hcont_K : ContinuousOn (hypTotalCost L) K := fun θ hθ =>
      (t02_hypTotalCost_diff hL (hK_sub hθ)).continuousAt.continuousWithinAt
    obtain ⟨θStar, hθStar_K, hθStar_min⟩ := hK_compact.exists_isMinOn ⟨θ₀, hθ₀_K⟩ hcont_K
    have hθStar_le_M₀ : hypTotalCost L θStar ≤ M₀ := hθStar_min hθ₀_K
    -- Boundary blow-up: outside K in orderedSimplex S L, hypTotalCost L θ > M₀
    have houtside : ∀ θ ∈ orderedSimplex S L, θ ∉ K → M₀ < hypTotalCost L θ := by
      intro θ hθ hnotK
      have hδ_bound : δ ≤ 1 / ((M₀ + 1) * Real.cosh L) := min_le_right _ _
      have hcoth_ge1 : ∀ x : ℝ, x ≠ 0 → 1 ≤ cothHalfAbs x := by
        intro x hx
        unfold cothHalfAbs
        have habs : 0 < |x| := abs_pos.mpr hx
        have hsh : 0 < Real.sinh (|x| / 2) := Real.sinh_pos_iff.mpr (by linarith only [habs])
        rw [one_le_div hsh]
        have hsq := Real.cosh_sq_sub_sinh_sq (|x| / 2)
        have hch : 0 < Real.cosh (|x| / 2) := Real.cosh_pos _
        nlinarith only [hsq, hsh, hch]
      have hone_le_prod : ∀ (s : Finset (Fin S)) (g : Fin S → ℝ), (∀ k ∈ s, 1 ≤ g k) → 1 ≤ ∏ k ∈ s, g k := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          have hga := hg a (Finset.mem_insert_self a t)
          have hgt := ih fun k hk => hg k (Finset.mem_insert_of_mem hk)
          nlinarith only [hga, hgt]
      have hterm_ge_range : ∀ i : Fin S, 2 / hypRange L (θ i) ≤ hypBoxWeight L θ i := by
        intro i
        unfold hypBoxWeight
        have hprod1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, cothHalfAbs (θ i - θ j) :=
          hone_le_prod _ _ fun j hj => hcoth_ge1 _ (sub_ne_zero.mpr fun h =>
            Finset.ne_of_mem_erase hj (hθ.2.injective h).symm)
        have hshL : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
        have hshi : 0 < Real.sinh (θ i) := Real.sinh_pos_iff.mpr (hθ.1 i).1
        have hshLi : 0 < Real.sinh (L - θ i) := Real.sinh_pos_iff.mpr (by linarith only [(hθ.1 i).2])
        have hr_pos : 0 < 2 / hypRange L (θ i) := by unfold hypRange; positivity
        nlinarith only [hprod1, hr_pos]
      have hrange_lt1 : ∀ t : ℝ, 0 < t → t < L → hypRange L t < 1 := by
        intro t ht0 htL
        unfold hypRange
        have hshL : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
        rw [div_lt_one hshL]
        have hprod_eq : 2 * Real.sinh t * Real.sinh (L - t) = Real.cosh L - Real.cosh (L - 2 * t) := by
          have h1 := Real.cosh_add t (L - t)
          have h2 := Real.cosh_sub (L - t) t
          rw [show t + (L - t) = L by ring] at h1
          rw [show L - t - t = L - 2 * t by ring] at h2
          linarith only [h1, h2]
        have hch_ge1 : 1 ≤ Real.cosh (L - 2 * t) := Real.one_le_cosh _
        have hch_lt : Real.cosh L - 1 < Real.sinh L := by
          have hsum : Real.cosh L - Real.sinh L = Real.exp (-L) := by
            rw [Real.cosh_eq, Real.sinh_eq]; ring
          have hexp_lt1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hL])
          linarith only [hsum, hexp_lt1]
        linarith only [hprod_eq, hch_ge1, hch_lt]
      have hsum_ge_one : ∀ i : Fin S, hypBoxWeight L θ i ≤ hypTotalCost L θ := fun i =>
        Finset.single_le_sum (f := fun j => hypBoxWeight L θ j)
          (fun j _ => le_of_lt (t02_hypBoxWeight_pos_and_log hL hθ j).1) (Finset.mem_univ i)
      by_cases hbdry : ∃ i : Fin S, θ i < δ ∨ L - δ < θ i
      · rcases hbdry with ⟨i, hi | hi⟩
        · have hshL : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
          have hshi : Real.sinh (θ i) ≤ θ i * Real.cosh L :=
            t02_sinh_le_mul_cosh (le_of_lt (hθ.1 i).1) (le_of_lt (hθ.1 i).2)
          have hshLi : Real.sinh (L - θ i) ≤ Real.sinh L :=
            Real.sinh_le_sinh.mpr (by linarith only [(hθ.1 i).1])
          have hr_le : hypRange L (θ i) ≤ 2 * (θ i * Real.cosh L) := by
            unfold hypRange
            have h1 : 2 * Real.sinh (θ i) * Real.sinh (L - θ i) ≤
                2 * (θ i * Real.cosh L) * Real.sinh L := by
              have hsh_nn : 0 ≤ Real.sinh (θ i) := le_of_lt (Real.sinh_pos_iff.mpr (hθ.1 i).1)
              have hshLi_nn : 0 ≤ Real.sinh (L - θ i) := le_of_lt (Real.sinh_pos_iff.mpr (by linarith only [(hθ.1 i).2]))
              have hmul := mul_le_mul hshi hshLi hshLi_nn (mul_nonneg (le_of_lt (hθ.1 i).1) (le_of_lt (Real.cosh_pos L)))
              linarith only [hmul]
            rw [div_le_iff₀ hshL]; exact h1
          have hr_pos : 0 < hypRange L (θ i) := by
            unfold hypRange
            have hshL' : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
            have hshi' : 0 < Real.sinh (θ i) := Real.sinh_pos_iff.mpr (hθ.1 i).1
            have hshLi' : 0 < Real.sinh (L - θ i) := Real.sinh_pos_iff.mpr (show 0 < L - θ i by linarith only [(hθ.1 i).2])
            positivity
          have hinv : M₀ + 1 < 2 / hypRange L (θ i) := by
            have hlt : θ i * Real.cosh L < 1 / (M₀ + 1) := by
              have h1 := mul_lt_mul_of_pos_right hi (Real.cosh_pos L)
              have h2 : δ * Real.cosh L ≤ 1 / (M₀ + 1) := by
                have h3 := mul_le_mul_of_nonneg_right hδ_bound (le_of_lt (Real.cosh_pos L))
                have hcancel : 1 / ((M₀ + 1) * Real.cosh L) * Real.cosh L = 1 / (M₀ + 1) := by
                  field_simp [ne_of_gt (Real.cosh_pos L), show M₀ + 1 ≠ 0 by positivity]
                linarith only [h3, hcancel]
              linarith only [h1, h2]
            have h1 : 1 / (θ i * Real.cosh L) ≤ 2 / hypRange L (θ i) := by
              rw [div_le_div_iff₀ (mul_pos (hθ.1 i).1 (Real.cosh_pos L)) hr_pos]
              linarith only [hr_le]
            have h2 : M₀ + 1 < 1 / (θ i * Real.cosh L) := by
              rw [lt_div_iff₀ (mul_pos (hθ.1 i).1 (Real.cosh_pos L))]
              have h3 := (lt_div_iff₀ (by positivity : 0 < M₀ + 1)).mp hlt
              linarith only [h3]
            linarith only [h1, h2]
          linarith only [hinv, hterm_ge_range i, hsum_ge_one i]
        · have hLmt0 : 0 < L - θ i := by linarith only [(hθ.1 i).2]
          have hLmt_lt : L - θ i < δ := by linarith only [hi]
          have hshL : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
          have hshLi : Real.sinh (L - θ i) ≤ (L - θ i) * Real.cosh L :=
            t02_sinh_le_mul_cosh (le_of_lt hLmt0) (by linarith only [(hθ.1 i).1])
          have hshi : Real.sinh (θ i) ≤ Real.sinh L := Real.sinh_le_sinh.mpr (le_of_lt (hθ.1 i).2)
          have hr_le : hypRange L (θ i) ≤ 2 * ((L - θ i) * Real.cosh L) := by
            unfold hypRange
            have h1 : 2 * Real.sinh (θ i) * Real.sinh (L - θ i) ≤
                2 * Real.sinh L * ((L - θ i) * Real.cosh L) := by
              have hmul := mul_le_mul hshi hshLi (le_of_lt (Real.sinh_pos_iff.mpr hLmt0)) (le_of_lt hshL)
              linarith only [hmul]
            rw [div_le_iff₀ hshL]; linarith only [h1]
          have hr_pos : 0 < hypRange L (θ i) := by
            unfold hypRange
            have hshL' : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
            have hshi' : 0 < Real.sinh (θ i) := Real.sinh_pos_iff.mpr (hθ.1 i).1
            have hshLi' : 0 < Real.sinh (L - θ i) := Real.sinh_pos_iff.mpr hLmt0
            positivity
          have hinv : M₀ + 1 < 2 / hypRange L (θ i) := by
            have hlt : (L - θ i) * Real.cosh L < 1 / (M₀ + 1) := by
              have h1 := mul_lt_mul_of_pos_right hLmt_lt (Real.cosh_pos L)
              have h2 : δ * Real.cosh L ≤ 1 / (M₀ + 1) := by
                have h3 := mul_le_mul_of_nonneg_right hδ_bound (le_of_lt (Real.cosh_pos L))
                have hcancel : 1 / ((M₀ + 1) * Real.cosh L) * Real.cosh L = 1 / (M₀ + 1) := by
                  field_simp [ne_of_gt (Real.cosh_pos L), show M₀ + 1 ≠ 0 by positivity]
                linarith only [h3, hcancel]
              linarith only [h1, h2]
            have h1 : 1 / ((L - θ i) * Real.cosh L) ≤ 2 / hypRange L (θ i) := by
              rw [div_le_div_iff₀ (mul_pos hLmt0 (Real.cosh_pos L)) hr_pos]
              linarith only [hr_le]
            have h2 : M₀ + 1 < 1 / ((L - θ i) * Real.cosh L) := by
              rw [lt_div_iff₀ (mul_pos hLmt0 (Real.cosh_pos L))]
              have h3 := (lt_div_iff₀ (by positivity : 0 < M₀ + 1)).mp hlt
              linarith only [h3]
            linarith only [h1, h2]
          linarith only [hinv, hterm_ge_range i, hsum_ge_one i]
      · push Not at hbdry
        have hex_gap : ∃ i j : Fin S, i < j ∧ θ i - θ j < δ := by
          by_contra hall; push Not at hall
          exact hnotK ⟨hbdry, hall⟩
        obtain ⟨i, j, hij, hgap⟩ := hex_gap
        have hdiff_pos : 0 < θ i - θ j := sub_pos.mpr (hθ.2 hij)
        have hdiff_leL : (θ i - θ j) / 2 ≤ L := by
          have h1 := (hθ.1 i).2; have h2 := (hθ.1 j).1; linarith only [hL, h1, h2]
        have hsh_le : Real.sinh ((θ i - θ j) / 2) ≤ ((θ i - θ j) / 2) * Real.cosh L :=
          t02_sinh_le_mul_cosh (by linarith only [hdiff_pos]) hdiff_leL
        have hch_ge1 : 1 ≤ Real.cosh ((θ i - θ j) / 2) := Real.one_le_cosh _
        have hcoth_ge : 2 / ((θ i - θ j) * Real.cosh L) ≤ cothHalfAbs (θ i - θ j) := by
          unfold cothHalfAbs
          rw [abs_of_pos hdiff_pos]
          have hsh_pos : 0 < Real.sinh ((θ i - θ j) / 2) := Real.sinh_pos_iff.mpr (by linarith only [hdiff_pos])
          rw [div_le_div_iff₀ (mul_pos hdiff_pos (Real.cosh_pos L)) hsh_pos]
          have h1 : 2 * Real.sinh ((θ i - θ j) / 2) ≤ (θ i - θ j) * Real.cosh L := by linarith only [hsh_le]
          have hpos_den : 0 < (θ i - θ j) * Real.cosh L := mul_pos hdiff_pos (Real.cosh_pos L)
          nlinarith only [h1, hch_ge1, hpos_den]
        have h2r_gt2 : 2 < 2 / hypRange L (θ i) := by
          have hr_lt1 := hrange_lt1 (θ i) (hθ.1 i).1 (hθ.1 i).2
          have hr_pos : 0 < hypRange L (θ i) := by
            unfold hypRange
            have := Real.sinh_pos_iff.mpr hL
            have := Real.sinh_pos_iff.mpr (hθ.1 i).1
            have := Real.sinh_pos_iff.mpr (show 0 < L - θ i by linarith only [(hθ.1 i).2])
            positivity
          rw [lt_div_iff₀ hr_pos]; linarith only [hr_lt1]
        have hprod_ge : cothHalfAbs (θ i - θ j) ≤ ∏ k ∈ Finset.univ.erase i, cothHalfAbs (θ i - θ k) := by
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          have hrest : 1 ≤ ∏ k ∈ (Finset.univ.erase i).erase j, cothHalfAbs (θ i - θ k) :=
            hone_le_prod _ _ fun k hk => hcoth_ge1 _ (sub_ne_zero.mpr fun h =>
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk) (hθ.2.injective h).symm)
          have hpos_c : 0 < cothHalfAbs (θ i - θ j) := lt_of_lt_of_le (by positivity) hcoth_ge
          nlinarith only [hrest, hpos_c]
        have hA_gt : M₀ + 1 < hypBoxWeight L θ i := by
          unfold hypBoxWeight
          have hlt : (θ i - θ j) * Real.cosh L < 1 / (M₀ + 1) := by
            have h1 := mul_lt_mul_of_pos_right hgap (Real.cosh_pos L)
            have h2 : δ * Real.cosh L ≤ 1 / (M₀ + 1) := by
              have h3 := mul_le_mul_of_nonneg_right hδ_bound (le_of_lt (Real.cosh_pos L))
              have hcancel : 1 / ((M₀ + 1) * Real.cosh L) * Real.cosh L = 1 / (M₀ + 1) := by
                field_simp [ne_of_gt (Real.cosh_pos L), show M₀ + 1 ≠ 0 by positivity]
              linarith only [h3, hcancel]
            linarith only [h1, h2]
          have h1 : M₀ + 1 < 1 / ((θ i - θ j) * Real.cosh L) := by
            rw [lt_div_iff₀ (mul_pos hdiff_pos (Real.cosh_pos L))]
            have h2 := (lt_div_iff₀ (by positivity : 0 < M₀ + 1)).mp hlt
            linarith only [h2]
          have h2 : 1 / ((θ i - θ j) * Real.cosh L) ≤ cothHalfAbs (θ i - θ j) := by
            have hpos := mul_pos hdiff_pos (Real.cosh_pos L)
            have : 1 / ((θ i - θ j) * Real.cosh L) ≤ 2 / ((θ i - θ j) * Real.cosh L) :=
              div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpos)
            linarith only [this, hcoth_ge]
          have hpos_c : 0 < cothHalfAbs (θ i - θ j) := lt_of_lt_of_le (by positivity) hcoth_ge
          nlinarith only [h1, h2, hprod_ge, h2r_gt2, hpos_c]
        linarith only [hA_gt, hsum_ge_one i]
    have hglobal : ∀ θ ∈ orderedSimplex S L, hypTotalCost L θStar ≤ hypTotalCost L θ := by
      intro θ hθ
      by_cases hK : θ ∈ K
      · exact hθStar_min hK
      · exact le_trans hθStar_le_M₀ (le_of_lt (houtside θ hθ hK))
    refine ⟨θStar, ⟨hK_sub hθStar_K, hglobal⟩, fun θ' ⟨hθ'_mem, hθ'_min⟩ => ?_⟩
    by_contra hne
    have hmid := hstrict_tot.2 hθ'_mem (hK_sub hθStar_K) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid_mem := (t02_orderedSimplex_convex S L) hθ'_mem (hK_sub hθStar_K)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hle1 := hθ'_min _ hmid_mem
    have hle2 := hglobal θ' hθ'_mem
    simp only [smul_eq_mul] at hmid
    linarith only [hmid, hle1, hle2]
  refine ⟨hstrict_all, hex_uniq, ?_⟩
  intro θStar hθStar_mem hθStar_min
  -- Reflection symmetry: θ' i = L - θStar i.rev is also a global minimizer
  have hsym : ∀ i : Fin S, θStar i + θStar i.rev = L := by
    let θ' : Fin S → ℝ := fun i => L - θStar i.rev
    have hθ'_mem : θ' ∈ orderedSimplex S L := by
      refine ⟨fun i => ⟨by linarith only [(hθStar_mem.1 i.rev).2],
                        by linarith only [(hθStar_mem.1 i.rev).1]⟩, fun i j hij => ?_⟩
      dsimp only [θ']
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      linarith only [hθStar_mem.2 hrev]
    have hθ'_min : ∀ θ ∈ orderedSimplex S L, hypTotalCost L θ' ≤ hypTotalCost L θ := by
      intro θ hθ
      rw [t02_hypTotalCost_reflect θStar]
      exact hθStar_min θ hθ
    have heq : θ' = θStar := by
      obtain ⟨_, _, huniq⟩ := hex_uniq
      have h1 := huniq θ' ⟨hθ'_mem, hθ'_min⟩
      have h2 := huniq θStar ⟨hθStar_mem, hθStar_min⟩
      exact h1.trans h2.symm
    intro i
    have hi := congrFun heq i
    dsimp only [θ'] at hi
    linarith only [hi]
  refine ⟨hsym, fun θ hθ => ?_⟩
  have hdiff := t02_hypTotalCost_diff hL hθ
  refine ⟨hdiff, ?_, hθStar_min θ hθ⟩
  -- Gradient tangent inequality along the segment t ↦ θ + t • (θStar - θ)
  let γ : ℝ → Fin S → ℝ := fun t => θ + t • (θStar - θ)
  have hγ_d : HasDerivAt γ (θStar - θ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (θStar - θ)) ((1 : ℝ) • (θStar - θ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (θStar - θ)
    simpa [γ] using h1.const_add θ
  have hcomp_d : HasDerivAt (fun t : ℝ => hypTotalCost L (γ t))
      (fderiv ℝ (hypTotalCost L) θ (θStar - θ)) 0 := by
    have hγ0 : γ 0 = θ := by simp [γ]
    have hfd : HasFDerivAt (hypTotalCost L) (fderiv ℝ (hypTotalCost L) θ) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ_d
  -- Difference quotients (f(γ t) - f(γ 0)) / t ≤ f(θStar) - f(θ) for t ∈ (0, 1]
  have hslope_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (hypTotalCost L (γ t) - hypTotalCost L θ) / t ≤ hypTotalCost L θStar - hypTotalCost L θ := by
    intro t ht
    have hγt_eq : γ t = (1 - t) • θ + t • θStar := by
      ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hγt_eq]
    have hconv := hstrict_tot.convexOn.2 hθ hθStar_mem
      (show 0 ≤ 1 - t by linarith only [ht.2]) (le_of_lt ht.1) (by ring)
    simp only [smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]
    linarith only [hconv]
  have htend : Filter.Tendsto (fun t : ℝ => (hypTotalCost L (γ t) - hypTotalCost L θ) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ (hypTotalCost L) θ (θStar - θ))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hcomp_d).mono_left
      (nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hγ0 : γ 0 = θ := by simp [γ]
    simp [slope_def_field, hγ0]
  have htan : fderiv ℝ (hypTotalCost L) θ (θStar - θ) ≤ hypTotalCost L θStar - hypTotalCost L θ := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hslope_le t ht
  -- Expand fderiv ℝ (hypTotalCost L) θ (θStar - θ) in standard basis Pi.single i 1
  have hbasis : θStar - θ = ∑ i : Fin S, (θStar i - θ i) • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hfderiv_exp : fderiv ℝ (hypTotalCost L) θ (θStar - θ) =
      ∑ i : Fin S, (θStar i - θ i) * fderiv ℝ (hypTotalCost L) θ (Pi.single i 1) := by
    conv_lhs => rw [hbasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have habs_le : -(L * ∑ i : Fin S, |fderiv ℝ (hypTotalCost L) θ (Pi.single i 1)|) ≤
      fderiv ℝ (hypTotalCost L) θ (θStar - θ) := by
    rw [hfderiv_exp, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiff_abs : |θStar i - θ i| ≤ L := by
      rw [abs_le]
      exact ⟨by linarith only [(hθStar_mem.1 i).1, (hθ.1 i).2],
             by linarith only [(hθStar_mem.1 i).2, (hθ.1 i).1]⟩
    have hprod := mul_le_mul_of_nonneg_right hdiff_abs
      (abs_nonneg (fderiv ℝ (hypTotalCost L) θ (Pi.single i 1)))
    have hneg := neg_abs_le ((θStar i - θ i) * fderiv ℝ (hypTotalCost L) θ (Pi.single i 1))
    rw [abs_mul] at hneg
    linarith only [hprod, hneg]
  linarith only [htan, habs_le]

end PlanktonZolotarev
