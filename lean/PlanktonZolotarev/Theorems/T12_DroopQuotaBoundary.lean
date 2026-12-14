-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators
open MeasureTheory Filter

private lemma affine_bound_on_monodHull_t12 {S : ℕ} {a b : ℝ} {K : Fin S → ℝ}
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

private lemma tendsto_div_atTop_zero_of_bound {T f : ℕ → ℝ} {C : ℝ}
    (hT : Tendsto T atTop atTop) (hf : ∀ᶠ k in atTop, |f k| ≤ C) :
    Tendsto (fun k => f k / T k) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  have hT_ev := (tendsto_atTop.mp hT) (max C 1 / ε + 1)
  rcases Filter.eventually_atTop.mp (hT_ev.and hf) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rcases hN k hk with ⟨hTk, hfk⟩
  have hTk_pos : 0 < T k := lt_of_lt_of_le (by positivity) hTk
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hTk_pos, div_lt_iff₀ hTk_pos]
  have hle : |f k| ≤ max C 1 := le_trans hfk (le_max_left _ _)
  have hlt : max C 1 / ε < T k := by linarith
  have hlt2 : max C 1 < ε * T k := by
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  linarith

/-- Target 12 (Theorem 6.1, Eqs. (20)-(23)): Droop internal-quota luxury storage boundary —
ODE Cesàro-limit derivation, exact Droop-Jensen identity with point-mass equality
characterization, sharp two-point Kantorovich bound, and exact one-sided `1/8` additive
box relaxation. -/
theorem t12_droop_jensen_kantorovich_box_boundary :
    (∀ (ρMax μMax qMin K m QMin QMax xMin xMax : ℝ) (R Q x : ℝ → ℝ) (T : ℕ → ℝ),
      0 < ρMax → 0 < μMax → 0 < qMin → 0 < K → 0 < m → m < μMax →
      qMin < QMin → QMin ≤ QMax → 0 < xMin → xMin ≤ xMax →
      IsDroopTrajectory ρMax μMax qMin K m R Q x →
      ContinuousOn R (Set.Ici 0) → (∀ t ≥ 0, 0 ≤ R t) →
      (∀ t ≥ 0, Q t ∈ Set.Icc QMin QMax ∧ x t ∈ Set.Icc xMin xMax) →
      Filter.Tendsto T Filter.atTop Filter.atTop →
      Filter.Tendsto (fun k => (1 / T k) * ∫ t in (0 : ℝ)..(T k), (Q t)⁻¹)
        Filter.atTop (nhds (droopEqQuota μMax qMin m)⁻¹) ∧
      Filter.Tendsto
        (fun k => (1 / T k) * ∫ t in (0 : ℝ)..(T k),
          (monod K (R t) - droopUptakeReq ρMax μMax qMin m -
            (μMax / ρMax) * (Q t - droopEqQuota μMax qMin m)))
        Filter.atTop (nhds 0)) ∧
    (∀ (QMin QMax : ℝ), 0 < QMin → QMin ≤ QMax →
      let η : ℝ := QMax / QMin - 1
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Set.Icc QMin QMax)ᶜ = 0 →
        1 ≤ (∫ q, q ∂ν) * (∫ q, q⁻¹ ∂ν) ∧
        (∫ q, q ∂ν) * (∫ q, q⁻¹ ∂ν) ≤ 1 + η ^ 2 / (4 * (1 + η)) ∧
        ((∫ q, q ∂ν) * (∫ q, q⁻¹ ∂ν) = 1 ↔ ν = Measure.dirac (∫ q, q ∂ν)) ∧
        (∀ (ρMax μMax qMin m fbar : ℝ),
          0 < ρMax → 0 < μMax → 0 < qMin → 0 < m → m < μMax →
          ∫ q, q⁻¹ ∂ν = (droopEqQuota μMax qMin m)⁻¹ →
          fbar - droopUptakeReq ρMax μMax qMin m =
            (μMax / ρMax) * (∫ q, q ∂ν - (∫ q, q⁻¹ ∂ν)⁻¹) →
          0 ≤ fbar - droopUptakeReq ρMax μMax qMin m ∧
          fbar - droopUptakeReq ρMax μMax qMin m ≤
            droopGamma ρMax μMax qMin m * (η ^ 2 / (4 * (1 + η))))) ∧
      (let ν₂ : Measure ℝ :=
        ENNReal.ofReal (1 / 2) • Measure.dirac QMin +
        ENNReal.ofReal (1 / 2) • Measure.dirac QMax
       (∫ q, q ∂ν₂) * (∫ q, q⁻¹ ∂ν₂) = 1 + η ^ 2 / (4 * (1 + η)))) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
      ∀ (γ η : ℝ), 0 ≤ γ → 0 ≤ η →
      let Δ : ℝ := γ * η ^ 2 / (4 * (1 + η))
      ∀ (c₀ ε : Fin S → ℝ), (∀ i, 0 ≤ ε i) →
        (∀ u : Fin S → ℝ, (∀ i, |u i| ≤ ε i) →
          ∃ y ∈ monodHull a b K, ∀ i, 0 ≤ y i - (c₀ i + u i) ∧ y i - (c₀ i + u i) ≤ Δ) →
        ∑ i : Fin S, boxWeight a b K i * ε i ≤
          1 + (γ * η ^ 2 / (8 * (1 + η))) * boxWeightSum a b K) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
      ∀ (γ η : ℝ), 0 ≤ γ → 0 ≤ η →
      let Δ : ℝ := γ * η ^ 2 / (4 * (1 + η))
      ∀ (c₀ : Fin S → ℝ) (r : ℝ), 0 ≤ r →
        (∀ u : Fin S → ℝ, (∀ i, |u i| ≤ r) →
          ∃ y ∈ monodHull a b K, ∀ i, 0 ≤ y i - (c₀ i + u i) ∧ y i - (c₀ i + u i) ≤ Δ) →
        r ≤ (boxWeightSum a b K)⁻¹ + γ * η ^ 2 / (8 * (1 + η))) := by
  have hpart3 :
      ∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
        ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → Function.Injective K →
        ∀ (γ η : ℝ), 0 ≤ γ → 0 ≤ η →
        let Δ : ℝ := γ * η ^ 2 / (4 * (1 + η))
        ∀ (c₀ ε : Fin S → ℝ), (∀ i, 0 ≤ ε i) →
          (∀ u : Fin S → ℝ, (∀ i, |u i| ≤ ε i) →
            ∃ y ∈ monodHull a b K, ∀ i, 0 ≤ y i - (c₀ i + u i) ∧ y i - (c₀ i + u i) ≤ Δ) →
          ∑ i : Fin S, boxWeight a b K i * ε i ≤
            1 + (γ * η ^ 2 / (8 * (1 + η))) * boxWeightSum a b K := by
    intro S hS a b ha hab K hK hinj γ η hγ hη Δ c₀ ε hε hbox
    let σ : Equiv.Perm (Fin S) := Tuple.sort K
    have hKmono : StrictMono (K ∘ σ) :=
      (Tuple.monotone_sort K).strictMono_of_injective (hinj.comp σ.injective)
    rcases exists_rational_chebyshev hS ha hab (fun i => hK (σ i)) hKmono with ⟨D⟩
    have hbox_perm : ∀ (m : Fin S → ℝ), m ∈ monodHull a b K →
        |D.h₀ + ∑ i : Fin S, D.h i * m (σ i)| ≤ 1 := by
      intro m hm
      have hconv_img : (m ∘ σ) ∈ monodHull a b (K ∘ σ) := by
        let e : (Fin S → ℝ) ≃ₗ[ℝ] (Fin S → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ σ
        have himg : e '' (monodCurve K '' Set.Icc a b) = monodCurve (K ∘ σ) '' Set.Icc a b := by
          ext y; constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩
          · rintro ⟨r, hr, rfl⟩; exact ⟨monodCurve K r, ⟨r, hr, rfl⟩, rfl⟩
        have hconv : e '' monodHull a b K = monodHull a b (K ∘ σ) := by
          unfold monodHull
          change (e.toLinearMap : (Fin S → ℝ) → (Fin S → ℝ)) '' _ = _
          rw [LinearMap.image_convexHull]
          exact congrArg (convexHull ℝ) himg
        rw [← hconv]; exact ⟨m, hm, rfl⟩
      exact affine_bound_on_monodHull_t12 D.bound hconv_img
    let uPlus : Fin S → ℝ := fun j => (-1 : ℝ) ^ ((σ.symm j).val + 1) * ε j
    let uMinus : Fin S → ℝ := fun j => -((-1 : ℝ) ^ ((σ.symm j).val + 1) * ε j)
    have huP : ∀ j, |uPlus j| ≤ ε j := fun j => by
      simp only [uPlus, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hε j)]
      exact le_rfl
    have huM : ∀ j, |uMinus j| ≤ ε j := fun j => by
      simp only [uMinus, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hε j)]
      exact le_rfl
    rcases hbox uPlus huP with ⟨yP, hyP, hδP⟩
    rcases hbox uMinus huM with ⟨yM, hyM, hδM⟩
    have hTP := hbox_perm yP hyP
    have hTM := hbox_perm yM hyM
    have hbw_perm : ∀ i : Fin S, boxWeight a b (K ∘ σ) i = boxWeight a b K (σ i) := by
      intro i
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
    have hdiff_split :
        (D.h₀ + ∑ i : Fin S, D.h i * yP (σ i)) - (D.h₀ + ∑ i : Fin S, D.h i * yM (σ i)) =
          2 * (∑ i : Fin S, boxWeight a b K i * ε i) +
            ∑ i : Fin S, D.h i * ((yP (σ i) - (c₀ (σ i) + uPlus (σ i))) -
              (yM (σ i) - (c₀ (σ i) + uMinus (σ i)))) := by
      have hsum_Aε : ∑ i : Fin S, boxWeight a b K i * ε i =
          ∑ i : Fin S, boxWeight a b (K ∘ σ) i * ε (σ i) := by
        simp_rw [hbw_perm]
        exact (Equiv.sum_comp σ (fun i => boxWeight a b K i * ε i)).symm
      rw [hsum_Aε, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hs : ((-1 : ℝ) ^ (i.val + 1)) * ((-1 : ℝ) ^ (i.val + 1)) = 1 := by
        rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hup : uPlus (σ i) = (-1 : ℝ) ^ (i.val + 1) * ε (σ i) := by
        simp [uPlus]
      have hum : uMinus (σ i) = -((-1 : ℝ) ^ (i.val + 1) * ε (σ i)) := by
        simp [uMinus]
      rw [D.h_eq i, hup, hum]
      have hterm : (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i *
            ((-1 : ℝ) ^ (i.val + 1) * ε (σ i) - -((-1 : ℝ) ^ (i.val + 1) * ε (σ i))) =
          2 * (boxWeight a b (K ∘ σ) i * ε (σ i)) := by
        calc
          (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i *
              ((-1 : ℝ) ^ (i.val + 1) * ε (σ i) - -((-1 : ℝ) ^ (i.val + 1) * ε (σ i)))
            = 2 * (((-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (i.val + 1)) *
                (boxWeight a b (K ∘ σ) i * ε (σ i))) := by ring
          _ = 2 * (boxWeight a b (K ∘ σ) i * ε (σ i)) := by rw [hs, one_mul]
      have hsplit2 : (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i * (yP (σ i) - yM (σ i)) =
          (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i *
            ((-1 : ℝ) ^ (i.val + 1) * ε (σ i) - -((-1 : ℝ) ^ (i.val + 1) * ε (σ i))) +
          (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i *
            ((yP (σ i) - (c₀ (σ i) + (-1 : ℝ) ^ (i.val + 1) * ε (σ i))) -
              (yM (σ i) - (c₀ (σ i) + -((-1 : ℝ) ^ (i.val + 1) * ε (σ i))))) := by ring
      change (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i * yP (σ i) -
          (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i * yM (σ i) =
        2 * (boxWeight a b (K ∘ σ) i * ε (σ i)) +
          (-1 : ℝ) ^ (i.val + 1) * boxWeight a b (K ∘ σ) i *
            ((yP (σ i) - (c₀ (σ i) + (-1 : ℝ) ^ (i.val + 1) * ε (σ i))) -
              (yM (σ i) - (c₀ (σ i) + -((-1 : ℝ) ^ (i.val + 1) * ε (σ i)))))
      linarith [hterm, hsplit2]
    have hδ_bound :
        |∑ i : Fin S, D.h i * ((yP (σ i) - (c₀ (σ i) + uPlus (σ i))) -
          (yM (σ i) - (c₀ (σ i) + uMinus (σ i))))| ≤ Δ * boxWeightSum a b K := by
      have hsum_C : boxWeightSum a b K = ∑ i : Fin S, boxWeight a b (K ∘ σ) i := by
        unfold boxWeightSum
        simp_rw [hbw_perm]
        exact (Equiv.sum_comp σ (fun i => boxWeight a b K i)).symm
      rw [hsum_C, Finset.mul_sum]
      calc
        |∑ i : Fin S, D.h i * ((yP (σ i) - (c₀ (σ i) + uPlus (σ i))) -
            (yM (σ i) - (c₀ (σ i) + uMinus (σ i))))|
          ≤ ∑ i : Fin S, |D.h i * ((yP (σ i) - (c₀ (σ i) + uPlus (σ i))) -
              (yM (σ i) - (c₀ (σ i) + uMinus (σ i))))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin S, Δ * boxWeight a b (K ∘ σ) i := by
            apply Finset.sum_le_sum
            intro i _
            have hAi : 0 < boxWeight a b (K ∘ σ) i :=
              boxWeight_pos ha hab (fun j => hK (σ j)) hKmono.injective i
            have habs_h : |D.h i| = boxWeight a b (K ∘ σ) i := by
              rw [D.h_eq i, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact abs_of_pos hAi
            have hdiff_le : |(yP (σ i) - (c₀ (σ i) + uPlus (σ i))) -
                (yM (σ i) - (c₀ (σ i) + uMinus (σ i)))| ≤ Δ := by
              rw [abs_le]
              constructor <;> linarith [(hδP (σ i)).1, (hδP (σ i)).2, (hδM (σ i)).1, (hδM (σ i)).2]
            rw [abs_mul, habs_h, mul_comm]
            exact mul_le_mul_of_nonneg_right hdiff_le (le_of_lt hAi)
    have hTdiff : (D.h₀ + ∑ i : Fin S, D.h i * yP (σ i)) -
        (D.h₀ + ∑ i : Fin S, D.h i * yM (σ i)) ≤ 2 := by
      linarith [(abs_le.mp hTP).2, (abs_le.mp hTM).1]
    have hδ_neg := (abs_le.mp hδ_bound).1
    have h2le : 2 * (∑ i : Fin S, boxWeight a b K i * ε i) ≤ 2 + Δ * boxWeightSum a b K := by
      linarith [hdiff_split, hTdiff, hδ_neg]
    have hΔ8 : Δ * boxWeightSum a b K = 2 * ((γ * η ^ 2 / (8 * (1 + η))) * boxWeightSum a b K) := by
      simp only [Δ]
      have h1η : 1 + η ≠ 0 := by linarith
      field_simp [h1η]
      ring
    linarith [h2le, hΔ8]
  refine ⟨?_, ?_, hpart3, ?_⟩
  · -- Part 1: Droop ODE Cesàro limits
    intro ρMax μMax qMin K m QMin QMax xMin xMax R Q x T
      hρ hμ hq hK hm hmμ hqQ hQQ hxMin hxMax htraj hRcont hRnn hQx hT
    have hQMin_pos : 0 < QMin := lt_trans hq hqQ
    have hQcont : ContinuousOn Q (Set.Ici 0) := fun t ht =>
      (htraj t ht).1.continuousAt.continuousWithinAt
    have hxcont : ContinuousOn x (Set.Ici 0) := fun t ht =>
      (htraj t ht).2.continuousAt.continuousWithinAt
    have hQeq_pos : 0 < droopEqQuota μMax qMin m := by
      unfold droopEqQuota
      have h1 : 0 < 1 - m / μMax := by
        rw [sub_pos, div_lt_one hμ]; exact hmμ
      exact div_pos hq h1
    constructor
    · -- Limit of (1/T_k) ∫ (Q t)⁻¹ = (Q^eq)⁻¹
      have hftc : ∀ᶠ k in atTop,
          ((1 / T k) * ∫ t in (0 : ℝ)..(T k), (Q t)⁻¹) - (droopEqQuota μMax qMin m)⁻¹ =
            -((Real.log (x (T k)) - Real.log (x 0)) / (μMax * qMin)) / T k := by
        filter_upwards [(tendsto_atTop.mp hT) 1] with k hk
        have hTk_pos : 0 < T k := by linarith
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (T k),
            HasDerivAt (fun s => Real.log (x s)) (droopGrowth μMax qMin (Q t) - m) t := by
          intro t ht
          rw [Set.uIcc_of_le (le_of_lt hTk_pos)] at ht
          have hxpos : x t ≠ 0 := ne_of_gt (lt_of_lt_of_le hxMin (hQx t ht.1).2.1)
          have h1 := (htraj t ht.1).2.log hxpos
          have heq : x t * (droopGrowth μMax qMin (Q t) - m) / x t =
              droopGrowth μMax qMin (Q t) - m := by
            field_simp [hxpos]
          rwa [heq] at h1
        have hint : IntervalIntegrable (fun t => droopGrowth μMax qMin (Q t) - m) volume 0 (T k) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (le_of_lt hTk_pos)]
          have hQsub : Set.Icc (0 : ℝ) (T k) ⊆ Set.Ici 0 := fun _ ht => ht.1
          refine (ContinuousOn.mul continuousOn_const
            (continuousOn_const.sub (continuousOn_const.div (hQcont.mono hQsub)
              fun t ht => ne_of_gt (lt_of_lt_of_le hQMin_pos (hQx t ht.1).1.1)))).sub
            continuousOn_const
        have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hpoint : ∀ t, droopGrowth μMax qMin (Q t) - m =
            -(μMax * qMin) * ((Q t)⁻¹ - (droopEqQuota μMax qMin m)⁻¹) := by
          intro t
          unfold droopGrowth droopEqQuota
          have hμne : μMax ≠ 0 := ne_of_gt hμ
          have hqne : qMin ≠ 0 := ne_of_gt hq
          field_simp [hμne, hqne]
          ring
        have hmul : ∫ t in (0 : ℝ)..(T k), (droopGrowth μMax qMin (Q t) - m) =
            -(μMax * qMin) * ∫ t in (0 : ℝ)..(T k), ((Q t)⁻¹ - (droopEqQuota μMax qMin m)⁻¹) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t _ => hpoint t
        rw [hmul] at hlog
        have hμq : μMax * qMin ≠ 0 := ne_of_gt (mul_pos hμ hq)
        have hTk_ne : T k ≠ 0 := ne_of_gt hTk_pos
        have h1 : ∫ t in (0 : ℝ)..(T k), ((Q t)⁻¹ - (droopEqQuota μMax qMin m)⁻¹) =
            -((Real.log (x (T k)) - Real.log (x 0)) / (μMax * qMin)) := by
          field_simp [hμq] at hlog ⊢
          linarith
        have h3 : ((1 / T k) * ∫ t in (0 : ℝ)..(T k), (Q t)⁻¹) - (droopEqQuota μMax qMin m)⁻¹ =
            (1 / T k) * ∫ t in (0 : ℝ)..(T k), ((Q t)⁻¹ - (droopEqQuota μMax qMin m)⁻¹) := by
          have hintQ : IntervalIntegrable (fun t => (Q t)⁻¹) volume 0 (T k) := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (le_of_lt hTk_pos)]
            exact (hQcont.mono fun _ ht => ht.1).inv₀ fun t ht =>
              ne_of_gt (lt_of_lt_of_le hQMin_pos (hQx t ht.1).1.1)
          rw [intervalIntegral.integral_sub hintQ intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          field_simp [hTk_ne]
        rw [h3, h1]
        ring
      have hbd : ∀ᶠ k in atTop,
          |-((Real.log (x (T k)) - Real.log (x 0)) / (μMax * qMin))| ≤
            (|Real.log xMax| + |Real.log xMin| + |Real.log (x 0)|) / (μMax * qMin) := by
        filter_upwards [(tendsto_atTop.mp hT) 0] with k hk
        rw [abs_neg, abs_div, abs_of_pos (mul_pos hμ hq)]
        apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hμ hq))
        have h1 : Real.log xMin ≤ Real.log (x (T k)) :=
          Real.log_le_log hxMin (hQx (T k) hk).2.1
        have h2 : Real.log (x (T k)) ≤ Real.log xMax :=
          Real.log_le_log (lt_of_lt_of_le hxMin (hQx (T k) hk).2.1) (hQx (T k) hk).2.2
        have h3 : |Real.log (x (T k))| ≤ |Real.log xMax| + |Real.log xMin| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log xMin), abs_nonneg (Real.log xMax)]
          · linarith [le_abs_self (Real.log xMax), abs_nonneg (Real.log xMin)]
        calc
          |Real.log (x (T k)) - Real.log (x 0)|
            ≤ |Real.log (x (T k))| + |Real.log (x 0)| := abs_sub _ _
          _ ≤ |Real.log xMax| + |Real.log xMin| + |Real.log (x 0)| := by linarith
      have hzero := tendsto_div_atTop_zero_of_bound hT hbd
      have hsub : Tendsto
          (fun k => ((1 / T k) * ∫ t in (0 : ℝ)..(T k), (Q t)⁻¹) - (droopEqQuota μMax qMin m)⁻¹)
          atTop (nhds 0) := hzero.congr' (hftc.mono fun k hk => hk.symm)
      have hadd := hsub.add_const (droopEqQuota μMax qMin m)⁻¹
      simpa using hadd
    · -- Limit of (1/T_k) ∫ (monod K (R t) - c(m) - (μMax/ρMax)(Q t - Q^eq)) = 0
      have hftc : ∀ᶠ k in atTop,
          (1 / T k) * ∫ t in (0 : ℝ)..(T k),
            (monod K (R t) - droopUptakeReq ρMax μMax qMin m -
              (μMax / ρMax) * (Q t - droopEqQuota μMax qMin m)) =
            ((Q (T k) - Q 0) / ρMax) / T k := by
        filter_upwards [(tendsto_atTop.mp hT) 1] with k hk
        have hTk_pos : 0 < T k := by linarith
        have hpoint : ∀ t ≥ 0,
            monod K (R t) - droopUptakeReq ρMax μMax qMin m -
              (μMax / ρMax) * (Q t - droopEqQuota μMax qMin m) =
            (1 / ρMax) * (ρMax * monod K (R t) - droopGrowth μMax qMin (Q t) * Q t) := by
          intro t ht
          unfold droopUptakeReq droopEqQuota droopGrowth
          have hρne : ρMax ≠ 0 := ne_of_gt hρ
          have hμne : μMax ≠ 0 := ne_of_gt hμ
          have hQtne : Q t ≠ 0 := ne_of_gt (lt_of_lt_of_le hQMin_pos (hQx t ht).1.1)
          have h1m : 1 - m / μMax ≠ 0 := by
            have : m / μMax < 1 := (div_lt_one hμ).mpr hmμ
            linarith
          field_simp [hρne, hμne, hQtne, h1m]
          ring
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (T k),
            HasDerivAt Q (ρMax * monod K (R t) - droopGrowth μMax qMin (Q t) * Q t) t := by
          intro t ht
          rw [Set.uIcc_of_le (le_of_lt hTk_pos)] at ht
          exact (htraj t ht.1).1
        have hint : IntervalIntegrable
            (fun t => ρMax * monod K (R t) - droopGrowth μMax qMin (Q t) * Q t) volume 0 (T k) := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (le_of_lt hTk_pos)]
          have hsub : Set.Icc (0 : ℝ) (T k) ⊆ Set.Ici 0 := fun _ ht => ht.1
          have hmon : ContinuousOn (fun t => monod K (R t)) (Set.Icc 0 (T k)) :=
            (hRcont.mono hsub).div (continuousOn_const.add (hRcont.mono hsub))
              fun t ht => ne_of_gt (by linarith [hRnn t ht.1])
          have hdg : ContinuousOn (fun t => droopGrowth μMax qMin (Q t) * Q t) (Set.Icc 0 (T k)) :=
            (ContinuousOn.mul continuousOn_const
              (continuousOn_const.sub (continuousOn_const.div (hQcont.mono hsub)
                fun t ht => ne_of_gt (lt_of_lt_of_le hQMin_pos (hQx t ht.1).1.1)))).mul
              (hQcont.mono hsub)
          exact (continuousOn_const.mul hmon).sub hdg
        have hQint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hcongr :
            ∫ t in (0 : ℝ)..(T k),
              (monod K (R t) - droopUptakeReq ρMax μMax qMin m -
                (μMax / ρMax) * (Q t - droopEqQuota μMax qMin m)) =
            (1 / ρMax) * ∫ t in (0 : ℝ)..(T k),
              (ρMax * monod K (R t) - droopGrowth μMax qMin (Q t) * Q t) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (le_of_lt hTk_pos)] at ht
          exact hpoint t ht.1
        rw [hcongr, hQint]
        ring
      have hbd : ∀ᶠ k in atTop, |(Q (T k) - Q 0) / ρMax| ≤ (QMax - QMin) / ρMax := by
        filter_upwards [(tendsto_atTop.mp hT) 0] with k hk
        rw [abs_div, abs_of_pos hρ]
        apply div_le_div_of_nonneg_right _ (le_of_lt hρ)
        rw [abs_le]
        constructor <;> linarith [(hQx (T k) hk).1.1, (hQx (T k) hk).1.2,
          (hQx 0 le_rfl).1.1, (hQx 0 le_rfl).1.2]
      exact (tendsto_div_atTop_zero_of_bound hT hbd).congr' (hftc.mono fun k hk => hk.symm)
  · -- Part 2: Exact Droop-Jensen identity, point-mass equality, Kantorovich & 2-point sharpness
    intro QMin QMax hQMin hQQ η
    have hQMax_pos : 0 < QMax := lt_of_lt_of_le hQMin hQQ
    have h1η : 1 + η = QMax / QMin := by simp only [η]; ring
    have hkant_alg : 1 + η ^ 2 / (4 * (1 + η)) = (QMin + QMax) ^ 2 / (4 * QMin * QMax) := by
      simp only [η]
      have hne1 : QMin ≠ 0 := ne_of_gt hQMin
      have hne2 : QMax ≠ 0 := ne_of_gt hQMax_pos
      have hne3 : 1 + (QMax / QMin - 1) ≠ 0 := by rw [show 1 + (QMax / QMin - 1) = QMax / QMin by ring]; exact div_ne_zero hne2 hne1
      field_simp [hne1, hne2, hne3]
      ring
    constructor
    · intro ν hprob hsupp
      have hae : ∀ᵐ q ∂ν, q ∈ Set.Icc QMin QMax := by
        rw [ae_iff]; exact hsupp
      have hint_id : Integrable (fun q : ℝ => q) ν := by
        refine Integrable.mono' (integrable_const QMax) aestronglyMeasurable_id ?_
        filter_upwards [hae] with q hq
        rw [Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hQMin hq.1))]
        exact hq.2
      have hint_inv : Integrable (fun q : ℝ => q⁻¹) ν := by
        refine Integrable.mono' (integrable_const QMin⁻¹)
          (measurable_id.inv.aestronglyMeasurable) ?_
        filter_upwards [hae] with q hq
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le hQMin hq.1)))]
        exact inv_anti₀ hQMin hq.1
      set μ : ℝ := ∫ q, q ∂ν
      have hμ_ge : QMin ≤ μ := by
        have h1 : ∫ _ : ℝ, QMin ∂ν ≤ ∫ q, q ∂ν :=
          integral_mono_ae (integrable_const QMin) hint_id (hae.mono fun q hq => hq.1)
        simpa [integral_const, measureReal_def, measure_univ] using h1
      have hμ_le : μ ≤ QMax := by
        have h1 : ∫ q, q ∂ν ≤ ∫ _ : ℝ, QMax ∂ν :=
          integral_mono_ae hint_id (integrable_const QMax) (hae.mono fun q hq => hq.2)
        simpa [integral_const, measureReal_def, measure_univ] using h1
      have hμ_pos : 0 < μ := lt_of_lt_of_le hQMin hμ_ge
      -- Exact Jensen surplus integral: μ * ∫ q⁻¹ - 1 = ∫ (q - μ)^2 / (q * μ) ∂ν
      have hint_surp : Integrable (fun q : ℝ => (q - μ) ^ 2 / (q * μ)) ν := by
        have hmeas : AEStronglyMeasurable (fun q : ℝ => (q - μ) ^ 2 / (q * μ)) ν :=
          (((measurable_id.sub measurable_const).pow_const 2).div
            (measurable_id.mul measurable_const)).aestronglyMeasurable
        refine Integrable.mono' (integrable_const ((QMax - QMin) ^ 2 / (QMin * μ))) hmeas ?_
        filter_upwards [hae] with q hq
        have hqpos : 0 < q := lt_of_lt_of_le hQMin hq.1
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hqpos) (le_of_lt hμ_pos)))]
        have hnum : (q - μ) ^ 2 ≤ (QMax - QMin) ^ 2 := by
          have habs : |q - μ| ≤ QMax - QMin := by
            rw [abs_le]; constructor <;> linarith [hq.1, hq.2, hμ_ge, hμ_le]
          nlinarith [sq_abs (q - μ), abs_nonneg (q - μ)]
        exact div_le_div₀ (sq_nonneg _) hnum (mul_pos hQMin hμ_pos)
          (mul_le_mul_of_nonneg_right hq.1 (le_of_lt hμ_pos))
      have hsurp_eq : μ * (∫ q, q⁻¹ ∂ν) - 1 = ∫ q, (q - μ) ^ 2 / (q * μ) ∂ν := by
        have hae_alg : ∀ᵐ q ∂ν, (q - μ) ^ 2 / (q * μ) = μ * q⁻¹ - 2 + q / μ := by
          filter_upwards [hae] with q hq
          have hqne : q ≠ 0 := ne_of_gt (lt_of_lt_of_le hQMin hq.1)
          have hμne : μ ≠ 0 := ne_of_gt hμ_pos
          field_simp [hqne, hμne]
          ring
        rw [integral_congr_ae hae_alg]
        have h1 : Integrable (fun q : ℝ => μ * q⁻¹ - 2) ν :=
          (hint_inv.const_mul μ).sub (integrable_const 2)
        have h2 : Integrable (fun q : ℝ => q / μ) ν := hint_id.div_const μ
        rw [integral_add h1 h2, integral_sub (hint_inv.const_mul μ) (integrable_const 2),
          integral_const_mul, integral_div, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        have hμne : μ ≠ 0 := ne_of_gt hμ_pos
        change μ * (∫ q, q⁻¹ ∂ν) - 1 = μ * (∫ q, q⁻¹ ∂ν) - 2 + μ / μ
        rw [div_self hμne]
        ring
      have hlo : 1 ≤ μ * (∫ q, q⁻¹ ∂ν) := by
        have hnn : 0 ≤ ∫ q, (q - μ) ^ 2 / (q * μ) ∂ν :=
          integral_nonneg_of_ae (hae.mono fun q hq =>
            div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (lt_of_lt_of_le hQMin hq.1)) (le_of_lt hμ_pos)))
        linarith [hsurp_eq]
      have hhi : μ * (∫ q, q⁻¹ ∂ν) ≤ 1 + η ^ 2 / (4 * (1 + η)) := by
        have hpt : ∀ᵐ q ∂ν, q + QMin * QMax * q⁻¹ ≤ QMin + QMax := by
          filter_upwards [hae] with q hq
          have hqpos : 0 < q := lt_of_lt_of_le hQMin hq.1
          have hprod : 0 ≤ (QMax - q) * (q - QMin) := mul_nonneg (by linarith [hq.2]) (by linarith [hq.1])
          have hdiv : 0 ≤ (QMax - q) * (q - QMin) / q := div_nonneg hprod (le_of_lt hqpos)
          have heq : (QMax - q) * (q - QMin) / q = QMin + QMax - (q + QMin * QMax * q⁻¹) := by
            field_simp [ne_of_gt hqpos]; ring
          linarith
        have hint_le : μ + QMin * QMax * (∫ q, q⁻¹ ∂ν) ≤ QMin + QMax := by
          have hint_sum : Integrable (fun q : ℝ => q + QMin * QMax * q⁻¹) ν :=
            hint_id.add (hint_inv.const_mul (QMin * QMax))
          have h1 := integral_mono_ae hint_sum (integrable_const (QMin + QMax)) hpt
          rw [integral_add hint_id (hint_inv.const_mul _), integral_const_mul, integral_const] at h1
          simpa [measureReal_def, measure_univ] using h1
        have hamgm : 4 * (QMin * QMax) * (μ * (∫ q, q⁻¹ ∂ν)) ≤ (QMin + QMax) ^ 2 := by
          have hsq : 4 * (μ * (QMin * QMax * ∫ q, q⁻¹ ∂ν)) ≤ (μ + QMin * QMax * ∫ q, q⁻¹ ∂ν) ^ 2 := by
            nlinarith [sq_nonneg (μ - QMin * QMax * ∫ q, q⁻¹ ∂ν)]
          have hnn_lhs : 0 ≤ μ + QMin * QMax * ∫ q, q⁻¹ ∂ν := by
            have hinv_nn : 0 ≤ ∫ q, q⁻¹ ∂ν := integral_nonneg_of_ae (hae.mono fun q hq =>
              inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le hQMin hq.1)))
            nlinarith [mul_pos hQMin hQMax_pos]
          nlinarith [hsq, hint_le, hnn_lhs]
        rw [hkant_alg, le_div_iff₀ (by positivity)]
        linarith
      refine ⟨hlo, hhi, ?_, ?_⟩
      · constructor
        · intro heq
          have hzero : ∫ q, (q - μ) ^ 2 / (q * μ) ∂ν = 0 := by linarith [hsurp_eq]
          have hae0 : (fun q : ℝ => (q - μ) ^ 2 / (q * μ)) =ᵐ[ν] 0 :=
            (integral_eq_zero_iff_of_nonneg_ae
              (hae.mono fun q hq =>
                div_nonneg (sq_nonneg _)
                  (mul_nonneg (le_of_lt (lt_of_lt_of_le hQMin hq.1)) (le_of_lt hμ_pos)))
              hint_surp).mp hzero
          have hae_eq : ∀ᵐ q ∂ν, q = μ := by
            filter_upwards [hae, hae0] with q hq h0
            have hden : q * μ ≠ 0 := ne_of_gt (mul_pos (lt_of_lt_of_le hQMin hq.1) hμ_pos)
            have hsq0 : (q - μ) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          ext s hs
          by_cases hμs : μ ∈ s
          · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hμs, Pi.one_apply]
            have hcompl : ν sᶜ = 0 := by
              have hsub : sᶜ ⊆ {q | q ≠ μ} := fun q hq he => hq (he ▸ hμs)
              exact measure_mono_null hsub (ae_iff.mp hae_eq)
            have hsum := measure_add_measure_compl hs (μ := ν)
            rw [hcompl, add_zero, measure_univ] at hsum
            exact hsum
          · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hμs]
            have hsub : s ⊆ {q | q ≠ μ} := fun q hq he => hμs (he ▸ hq)
            exact measure_mono_null hsub (ae_iff.mp hae_eq)
        · intro hdirac
          have hinv_eq : ∫ q, q⁻¹ ∂ν = μ⁻¹ := by
            rw [hdirac, integral_dirac]
          rw [hinv_eq, mul_inv_cancel₀ (ne_of_gt hμ_pos)]
      · intro ρMax μMax qMin m fbar hρ hμ' hq hm hmμ hinv_eq hfbar
        have hQeq_pos : 0 < droopEqQuota μMax qMin m := by
          unfold droopEqQuota
          exact div_pos hq (sub_pos.mpr ((div_lt_one hμ').mpr hmμ))
        have hinv_pos : 0 < ∫ q, q⁻¹ ∂ν := by
          rw [hinv_eq]; exact inv_pos.mpr hQeq_pos
        have hinv_inv : (∫ q, q⁻¹ ∂ν)⁻¹ = droopEqQuota μMax qMin m := by
          rw [hinv_eq, inv_inv]
        rw [hfbar, hinv_inv]
        constructor
        · apply mul_nonneg (div_nonneg (le_of_lt hμ') (le_of_lt hρ))
          have hge : droopEqQuota μMax qMin m ≤ μ := by
            have := hlo
            rw [hinv_eq, ← div_eq_mul_inv, one_le_div hQeq_pos] at this
            exact this
          linarith
        · unfold droopGamma
          have hle : μ - droopEqQuota μMax qMin m ≤
              droopEqQuota μMax qMin m * (η ^ 2 / (4 * (1 + η))) := by
            have := hhi
            rw [hinv_eq, ← div_eq_mul_inv, div_le_iff₀ hQeq_pos] at this
            linarith
          have hfac : 0 ≤ μMax / ρMax := div_nonneg (le_of_lt hμ') (le_of_lt hρ)
          calc
            μMax / ρMax * (μ - droopEqQuota μMax qMin m)
              ≤ μMax / ρMax * (droopEqQuota μMax qMin m * (η ^ 2 / (4 * (1 + η)))) :=
                mul_le_mul_of_nonneg_left hle hfac
            _ = μMax * droopEqQuota μMax qMin m / ρMax * (η ^ 2 / (4 * (1 + η))) := by ring
    · -- Two-point sharpness
      dsimp only
      set ν₂ : Measure ℝ :=
        ENNReal.ofReal (1 / 2) • Measure.dirac QMin +
        ENNReal.ofReal (1 / 2) • Measure.dirac QMax
      have hhalf : (ENNReal.ofReal (1 / 2)).toReal = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)
      have hint1 : Integrable (fun q : ℝ => q) (ENNReal.ofReal (1 / 2) • Measure.dirac QMin) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hint2 : Integrable (fun q : ℝ => q) (ENNReal.ofReal (1 / 2) • Measure.dirac QMax) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hint3 : Integrable (fun q : ℝ => q⁻¹) (ENNReal.ofReal (1 / 2) • Measure.dirac QMin) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hint4 : Integrable (fun q : ℝ => q⁻¹) (ENNReal.ofReal (1 / 2) • Measure.dirac QMax) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hI1 : ∫ q, q ∂ν₂ = (QMin + QMax) / 2 := by
        simp only [ν₂]
        rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac, hhalf, smul_eq_mul, smul_eq_mul]
        ring
      have hI2 : ∫ q, q⁻¹ ∂ν₂ = (QMin⁻¹ + QMax⁻¹) / 2 := by
        simp only [ν₂]
        rw [integral_add_measure hint3 hint4, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac, hhalf, smul_eq_mul, smul_eq_mul]
        ring
      rw [hI1, hI2, hkant_alg]
      field_simp [ne_of_gt hQMin, ne_of_gt hQMax_pos]
      ring
  · -- Part 4: Uniform-radius corollary of Part 3
    intro S hS a b ha hab K hK hinj γ η hγ hη Δ c₀ r hr hbox
    have hsum := hpart3 S hS a b ha hab K hK hinj γ η hγ hη c₀ (fun _ => r) (fun _ => hr) hbox
    rw [← Finset.sum_mul] at hsum
    have hC : 0 < boxWeightSum a b K := boxWeightSum_pos hS ha hab hK hinj
    change boxWeightSum a b K * r ≤ 1 + γ * η ^ 2 / (8 * (1 + η)) * boxWeightSum a b K at hsum
    have hdiv := (div_le_div_iff_of_pos_right hC).mpr hsum
    rw [mul_div_cancel_left₀ _ (ne_of_gt hC), add_div, one_div,
      mul_div_cancel_right₀ _ (ne_of_gt hC)] at hdiv
    exact hdiv

end PlanktonZolotarev
