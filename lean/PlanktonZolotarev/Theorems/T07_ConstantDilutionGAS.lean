-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PlanktonZolotarev

/-!
# Proof of T07 — Constant-Dilution Periodic Realization Core
-/

-- Part 1: Strict break-even ordering q₁ < ... < q_S
private lemma t07_part1 (S : ℕ) (a b : ℝ) (ha : 0 < a) (_hab : a < b)
    (K : Fin S → ℝ) (hK_pos : ∀ i, 0 < K i) (hK_mono : StrictMono K)
    (r : ℝ → ℝ) (hr_cont : ContinuousOn r (Set.Icc 0 1))
    (hr_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, r s ∈ Set.Icc a b)
    (hr_nonconst : ∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1, r s₁ ≠ r s₂) :
    let m : Fin S → ℝ := fun i => ∫ s in (0 : ℝ)..1, monod (K i) (r s)
    let q : Fin S → ℝ := fun i =>
      (∫ s in (0 : ℝ)..1, r s / (K i + r s)) / (∫ s in (0 : ℝ)..1, 1 / (K i + r s))
    (∀ i, q i ∈ Set.Ioo a b ∧ monod (K i) (q i) = m i) ∧ StrictMono q := by
  intro m q
  have hden_pos : ∀ (i : Fin S) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → 0 < K i + r s := fun i s hs => by
    linarith only [hK_pos i, ha, (hr_mem s hs).1]
  have hinv_cont : ∀ i : Fin S, ContinuousOn (fun s => 1 / (K i + r s)) (Set.Icc 0 1) := fun i =>
    continuousOn_const.div (continuousOn_const.add hr_cont) fun s hs => ne_of_gt (hden_pos i s hs)
  have hmon_cont : ∀ i : Fin S, ContinuousOn (fun s => r s / (K i + r s)) (Set.Icc 0 1) := fun i =>
    hr_cont.div (continuousOn_const.add hr_cont) fun s hs => ne_of_gt (hden_pos i s hs)
  have hB_pos : ∀ i : Fin S, 0 < ∫ s in (0 : ℝ)..1, 1 / (K i + r s) := fun i =>
    intervalIntegral.integral_pos zero_lt_one (hinv_cont i)
      (fun s hs => le_of_lt (div_pos one_pos (hden_pos i s (Set.Ioc_subset_Icc_self hs))))
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, div_pos one_pos (hden_pos i 0 (Set.left_mem_Icc.mpr zero_le_one))⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hne12⟩ := hr_nonconst
  have hpart_i : ∀ i : Fin S, q i ∈ Set.Ioo a b ∧ monod (K i) (q i) = m i := by
    intro i
    set A : ℝ := ∫ s in (0 : ℝ)..1, r s / (K i + r s)
    set B : ℝ := ∫ s in (0 : ℝ)..1, 1 / (K i + r s)
    have hBp : 0 < B := hB_pos i
    have hAB1 : A + K i * B = 1 := by
      have hmul : K i * B = ∫ s in (0 : ℝ)..1, K i / (K i + r s) := by
        dsimp only [B]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hmul]
      have h1 : IntervalIntegrable (fun s => r s / (K i + r s)) MeasureTheory.volume 0 1 :=
        (hmon_cont i).intervalIntegrable_of_Icc zero_le_one
      have h2 : IntervalIntegrable (fun s => K i / (K i + r s)) MeasureTheory.volume 0 1 :=
        (continuousOn_const.div (continuousOn_const.add hr_cont)
          fun s hs => ne_of_gt (hden_pos i s hs)).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_add h1 h2]
      have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) 1, r s / (K i + r s) + K i / (K i + r s) = 1 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hne := ne_of_gt (hden_pos i s hs)
        field_simp [hne]; ring
      rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const]
      simp
    have hmon_eq : monod (K i) (q i) = m i := by
      unfold monod
      dsimp only [q, m]
      change (A / B) / (K i + A / B) = A
      have hden_eq : K i + A / B = 1 / B := by
        have hne := ne_of_gt hBp
        field_simp [hne]; linarith only [hAB1]
      rw [hden_eq]
      field_simp [ne_of_gt hBp]
    have ha_lt : a < q i := by
      dsimp only [q]
      change a < A / B
      rw [lt_div_iff₀ hBp]
      have hdiff : A - a * B = ∫ s in (0 : ℝ)..1, (r s - a) / (K i + r s) := by
        dsimp only [A, B]
        have h1 : IntervalIntegrable (fun s => r s / (K i + r s)) MeasureTheory.volume 0 1 :=
          (hmon_cont i).intervalIntegrable_of_Icc zero_le_one
        have h2 : IntervalIntegrable (fun s => a * (1 / (K i + r s))) MeasureTheory.volume 0 1 :=
          (continuousOn_const.mul (hinv_cont i)).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun s _ => by ring
      have hcont_d : ContinuousOn (fun s => (r s - a) / (K i + r s)) (Set.Icc 0 1) :=
        (hr_cont.sub continuousOn_const).div (continuousOn_const.add hr_cont)
          fun s hs => ne_of_gt (hden_pos i s hs)
      have hex_gt_a : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, a < r s₀ := by
        by_cases h1 : a < r s₁
        · exact ⟨s₁, hs₁, h1⟩
        · have heq1 : r s₁ = a := le_antisymm (not_lt.mp h1) (hr_mem s₁ hs₁).1
          exact ⟨s₂, hs₂, lt_of_le_of_ne (hr_mem s₂ hs₂).1 (fun h => hne12 (heq1.trans h))⟩
      obtain ⟨s₀, hs₀, hrs₀⟩ := hex_gt_a
      have hpos : 0 < ∫ s in (0 : ℝ)..1, (r s - a) / (K i + r s) :=
        intervalIntegral.integral_pos zero_lt_one hcont_d
          (fun s hs => div_nonneg (by linarith only [(hr_mem s (Set.Ioc_subset_Icc_self hs)).1])
            (le_of_lt (hden_pos i s (Set.Ioc_subset_Icc_self hs))))
          ⟨s₀, hs₀, div_pos (by linarith only [hrs₀]) (hden_pos i s₀ hs₀)⟩
      linarith only [hdiff, hpos]
    have hlt_b : q i < b := by
      dsimp only [q]
      change A / B < b
      rw [div_lt_iff₀ hBp]
      have hdiff : b * B - A = ∫ s in (0 : ℝ)..1, (b - r s) / (K i + r s) := by
        dsimp only [A, B]
        have h1 : IntervalIntegrable (fun s => b * (1 / (K i + r s))) MeasureTheory.volume 0 1 :=
          (continuousOn_const.mul (hinv_cont i)).intervalIntegrable_of_Icc zero_le_one
        have h2 : IntervalIntegrable (fun s => r s / (K i + r s)) MeasureTheory.volume 0 1 :=
          (hmon_cont i).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun s _ => by ring
      have hcont_d : ContinuousOn (fun s => (b - r s) / (K i + r s)) (Set.Icc 0 1) :=
        (continuousOn_const.sub hr_cont).div (continuousOn_const.add hr_cont)
          fun s hs => ne_of_gt (hden_pos i s hs)
      have hex_lt_b : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, r s₀ < b := by
        by_cases h1 : r s₁ < b
        · exact ⟨s₁, hs₁, h1⟩
        · have heq1 : r s₁ = b := le_antisymm (hr_mem s₁ hs₁).2 (not_lt.mp h1)
          exact ⟨s₂, hs₂, lt_of_le_of_ne (hr_mem s₂ hs₂).2 (fun h => hne12 (heq1.trans h.symm))⟩
      obtain ⟨s₀, hs₀, hrs₀⟩ := hex_lt_b
      have hpos : 0 < ∫ s in (0 : ℝ)..1, (b - r s) / (K i + r s) :=
        intervalIntegral.integral_pos zero_lt_one hcont_d
          (fun s hs => div_nonneg (by linarith only [(hr_mem s (Set.Ioc_subset_Icc_self hs)).2])
            (le_of_lt (hden_pos i s (Set.Ioc_subset_Icc_self hs))))
          ⟨s₀, hs₀, div_pos (by linarith only [hrs₀]) (hden_pos i s₀ hs₀)⟩
      linarith only [hdiff, hpos]
    exact ⟨⟨ha_lt, hlt_b⟩, hmon_eq⟩
  refine ⟨hpart_i, ?_⟩
  intro i j hij
  have hKij : K i < K j := hK_mono hij
  dsimp only [q]
  set Ai : ℝ := ∫ s in (0 : ℝ)..1, r s / (K i + r s)
  set Bi : ℝ := ∫ s in (0 : ℝ)..1, 1 / (K i + r s)
  set Aj : ℝ := ∫ s in (0 : ℝ)..1, r s / (K j + r s)
  set Bj : ℝ := ∫ s in (0 : ℝ)..1, 1 / (K j + r s)
  rw [div_lt_div_iff₀ (hB_pos i) (hB_pos j)]
  -- Show 2 * (Aj * Bi - Ai * Bj) = ∫_0^1 (∫_0^1 (K j - K i) * (r s - r t)^2 / prod ds) dt > 0
  let u : ℝ → ℝ := fun s => 1 / (K i + r s)
  let v : ℝ → ℝ := fun s => 1 / (K j + r s)
  let G : ℝ → ℝ := fun t =>
    ∫ s in (0 : ℝ)..1, (K j - K i) * (r s - r t) ^ 2 * (u s * v s * u t * v t)
  have hG_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G t = (Aj * u t - Bj * (r t * u t)) + (Bi * (r t * v t) - Ai * v t) := by
    intro t ht
    have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (K j - K i) * (r s - r t) ^ 2 * (u s * v s * u t * v t) =
          (r s * v s * u t - v s * (r t * u t)) + (u s * (r t * v t) - r s * u s * v t) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only [u, v]
      field_simp [ne_of_gt (hden_pos i s hs), ne_of_gt (hden_pos j s hs),
        ne_of_gt (hden_pos i t ht), ne_of_gt (hden_pos j t ht)]
      ring
    dsimp only [G]
    rw [intervalIntegral.integral_congr hpt]
    have h1 : IntervalIntegrable (fun s => r s * v s * u t) MeasureTheory.volume 0 1 :=
      (((hr_cont.mul (hinv_cont j)).mul continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun s => v s * (r t * u t)) MeasureTheory.volume 0 1 :=
      ((hinv_cont j).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have h3 : IntervalIntegrable (fun s => u s * (r t * v t)) MeasureTheory.volume 0 1 :=
      ((hinv_cont i).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have h4 : IntervalIntegrable (fun s => r s * u s * v t) MeasureTheory.volume 0 1 :=
      ((hr_cont.mul (hinv_cont i)).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add (h1.sub h2) (h3.sub h4),
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h3 h4,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have hrv : (∫ s in (0 : ℝ)..1, r s * v s) = Aj :=
      intervalIntegral.integral_congr fun s _ => by dsimp only [v]; ring
    have hru : (∫ s in (0 : ℝ)..1, r s * u s) = Ai :=
      intervalIntegral.integral_congr fun s _ => by dsimp only [u]; ring
    rw [hrv, hru]
  have hG_int : (∫ t in (0 : ℝ)..1, G t) = 2 * (Aj * Bi - Ai * Bj) := by
    rw [intervalIntegral.integral_congr fun t ht => hG_eval t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    have h1 : IntervalIntegrable (fun t => Aj * u t) MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul (hinv_cont i)).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun t => Bj * (r t * u t)) MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul (hr_cont.mul (hinv_cont i))).intervalIntegrable_of_Icc zero_le_one
    have h3 : IntervalIntegrable (fun t => Bi * (r t * v t)) MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul (hr_cont.mul (hinv_cont j))).intervalIntegrable_of_Icc zero_le_one
    have h4 : IntervalIntegrable (fun t => Ai * v t) MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul (hinv_cont j)).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add (h1.sub h2) (h3.sub h4),
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h3 h4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hru : (∫ t in (0 : ℝ)..1, r t * u t) = Ai :=
      intervalIntegral.integral_congr fun t _ => by dsimp only [u]; ring
    have hrv : (∫ t in (0 : ℝ)..1, r t * v t) = Aj :=
      intervalIntegral.integral_congr fun t _ => by dsimp only [v]; ring
    rw [hru, hrv]; dsimp only [u, v, Bi, Bj]; ring
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    have hcont_rhs : ContinuousOn
        (fun t => (Aj * u t - Bj * (r t * u t)) + (Bi * (r t * v t) - Ai * v t)) (Set.Icc 0 1) :=
      ((continuousOn_const.mul (hinv_cont i)).sub
        (continuousOn_const.mul (hr_cont.mul (hinv_cont i)))).add
      ((continuousOn_const.mul (hr_cont.mul (hinv_cont j))).sub
        (continuousOn_const.mul (hinv_cont j)))
    exact hcont_rhs.congr hG_eval
  have hG_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G t := by
    intro t ht
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
    have h1 : 0 < K j - K i := by linarith only [hKij]
    have h2 : 0 ≤ (r s - r t) ^ 2 := sq_nonneg _
    have h3 : 0 < u s := div_pos one_pos (hden_pos i s hs)
    have h4 : 0 < v s := div_pos one_pos (hden_pos j s hs)
    have h5 : 0 < u t := div_pos one_pos (hden_pos i t ht)
    have h6 : 0 < v t := div_pos one_pos (hden_pos j t ht)
    positivity
  have hG_s₂_pos : 0 < G s₂ := by
    dsimp only [G]
    have hcont_s : ContinuousOn
        (fun s => (K j - K i) * (r s - r s₂) ^ 2 * (u s * v s * u s₂ * v s₂)) (Set.Icc 0 1) :=
      (continuousOn_const.mul ((hr_cont.sub continuousOn_const).pow 2)).mul
        ((((hinv_cont i).mul (hinv_cont j)).mul continuousOn_const).mul continuousOn_const)
    refine intervalIntegral.integral_pos zero_lt_one hcont_s (fun s hs => ?_) ⟨s₁, hs₁, ?_⟩
    · have h1 : 0 < K j - K i := by linarith only [hKij]
      have h3 : 0 < u s := div_pos one_pos (hden_pos i s (Set.Ioc_subset_Icc_self hs))
      have h4 : 0 < v s := div_pos one_pos (hden_pos j s (Set.Ioc_subset_Icc_self hs))
      have h5 : 0 < u s₂ := div_pos one_pos (hden_pos i s₂ hs₂)
      have h6 : 0 < v s₂ := div_pos one_pos (hden_pos j s₂ hs₂)
      positivity
    · have h1 : 0 < K j - K i := by linarith only [hKij]
      have h2 : 0 < (r s₁ - r s₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne12)
      have h3 : 0 < u s₁ := div_pos one_pos (hden_pos i s₁ hs₁)
      have h4 : 0 < v s₁ := div_pos one_pos (hden_pos j s₁ hs₁)
      have h5 : 0 < u s₂ := div_pos one_pos (hden_pos i s₂ hs₂)
      have h6 : 0 < v s₂ := div_pos one_pos (hden_pos j s₂ hs₂)
      positivity
  have hpos := intervalIntegral.integral_pos zero_lt_one hG_cont
    (fun t ht => hG_nn t (Set.Ioc_subset_Icc_self ht)) ⟨s₂, hs₂, hG_s₂_pos⟩
  linarith only [hG_int, hpos]

-- Part 2: Exact constant-dilution periodic solution + exponential total-mass contraction e^{-t}
private lemma t07_part2 (S : ℕ) (K v p : Fin S → ℝ) (τ : ℝ) (r : ℝ → ℝ) (φ : Fin S → ℝ → ℝ)
    (_hK : ∀ i, 0 < K i) (_hv : ∀ i, 0 < v i) (_hp : ∀ i, 0 < p i) (_hτ : 0 < τ)
    (hr_diff : Differentiable ℝ r) (_hr_pos : ∀ t, 0 < r t)
    (hφ : ∀ i t, HasDerivAt (φ i) ((v i * monod (K i) (r t) - 1) * φ i t) t) :
    let ZStar : ℝ → ℝ := fun t => r t + τ * ∑ i : Fin S, p i * φ i t
    let xStar : Fin S → ℝ → ℝ := fun i t => τ * p i * φ i t
    let I : ℝ → ℝ := fun t =>
      r t + deriv r t + τ * ∑ i : Fin S, p i * (v i * monod (K i) (r t)) * φ i t
    IsChemostatSol (fun _ => 1) I K v r xStar ∧
    ∀ (R : ℝ → ℝ) (x : Fin S → ℝ → ℝ),
      IsChemostatSol (fun _ => 1) I K v R x →
      ∀ t : ℝ, (R t + ∑ i : Fin S, x i t) - ZStar t =
        Real.exp (-t) * ((R 0 + ∑ i : Fin S, x i 0) - ZStar 0) := by
  intro ZStar xStar I
  have hsol_star : IsChemostatSol (fun _ => 1) I K v r xStar := by
    intro t
    refine ⟨?_, fun i => ?_⟩
    · convert (hr_diff t).hasDerivAt using 1
      dsimp only [I, xStar]
      rw [one_mul, Finset.mul_sum]
      have hsum : ∑ i : Fin S, τ * (p i * (v i * monod (K i) (r t)) * φ i t) =
          ∑ i : Fin S, v i * monod (K i) (r t) * (τ * p i * φ i t) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]; ring
    · convert (hφ i t).const_mul (τ * p i) using 1
      dsimp only [xStar]; ring
  refine ⟨hsol_star, ?_⟩
  intro R x hsol t
  let Z : ℝ → ℝ := fun s => R s + ∑ i : Fin S, x i s
  have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (I s - Z s) s := by
    intro s
    have hR_d := (hsol s).1
    have hsum_d : HasDerivAt (fun u => ∑ i : Fin S, x i u)
        (∑ i : Fin S, x i s * (v i * monod (K i) (R s) - 1)) s :=
      HasDerivAt.fun_sum fun i _ => (hsol s).2 i
    convert hR_d.add hsum_d using 1
    dsimp only [Z]
    have hsplit : ∑ i : Fin S, x i s * (v i * monod (K i) (R s) - 1) =
        (∑ i : Fin S, v i * monod (K i) (R s) * x i s) - ∑ i : Fin S, x i s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [one_mul, hsplit]; ring
  have hZStar_deriv : ∀ s : ℝ, HasDerivAt ZStar (I s - ZStar s) s := by
    intro s
    have hR_d := (hsol_star s).1
    have hsum_d : HasDerivAt (fun u => ∑ i : Fin S, xStar i u)
        (∑ i : Fin S, xStar i s * (v i * monod (K i) (r s) - 1)) s :=
      HasDerivAt.fun_sum fun i _ => (hsol_star s).2 i
    have hZeq : ZStar = fun u => r u + ∑ i : Fin S, xStar i u := by
      funext u; dsimp only [ZStar, xStar]; rw [Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hZeq]
    convert hR_d.add hsum_d using 1
    have hsplit : ∑ i : Fin S, xStar i s * (v i * monod (K i) (r s) - 1) =
        (∑ i : Fin S, v i * monod (K i) (r s) * xStar i s) - ∑ i : Fin S, xStar i s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [one_mul, hsplit]; ring
  let g : ℝ → ℝ := fun s => Real.exp s * (Z s - ZStar s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hdiff := (hZ_deriv s).sub (hZStar_deriv s)
    convert (Real.hasDerivAt_exp s).mul hdiff using 1
    simp only [Pi.sub_apply]; ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  dsimp only [g, Z] at hg_const
  rw [Real.exp_zero, one_mul] at hg_const
  have hmul := congrArg (Real.exp (-t) * ·) hg_const
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

-- Helper: scalar contracting recurrence limsup bound
private lemma t07_limsup_contraction (w g α : ℕ → ℝ) (cMin : ℝ)
    (hcMin : 0 < cMin) (hα : ∀ n, cMin ≤ α n ∧ α n ≤ 1)
    (hrec : ∀ n, w (n + 1) = (1 - α n) * w n + α n * g n)
    (hg_bdd : ∃ M : ℝ, ∀ n, |g n| ≤ M) :
    Filter.limsup (fun n => |w n|) Filter.atTop ≤
      Filter.limsup (fun n => |g n|) Filter.atTop := by
  obtain ⟨Mg, hMg⟩ := hg_bdd
  have hMg_nn : 0 ≤ Mg := le_trans (abs_nonneg _) (hMg 0)
  have hstep : ∀ n, |w (n + 1)| ≤ (1 - α n) * |w n| + α n * |g n| := fun n => by
    rw [hrec n]
    have h1 := abs_add_le ((1 - α n) * w n) (α n * g n)
    have h1m : |1 - α n| = 1 - α n := abs_of_nonneg (by linarith only [(hα n).2])
    have ha : |α n| = α n := abs_of_nonneg (by linarith only [hcMin, (hα n).1])
    rw [abs_mul, abs_mul, h1m, ha] at h1
    exact h1
  have hw_bdd : ∀ n, |w n| ≤ max |w 0| Mg := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have h1 := hstep n
      have h2 : |g n| ≤ max |w 0| Mg := le_trans (hMg n) (le_max_right _ _)
      have hα0 : 0 ≤ α n := le_trans (le_of_lt hcMin) (hα n).1
      have h1mα : 0 ≤ 1 - α n := by linarith only [(hα n).2]
      have h3 := mul_le_mul_of_nonneg_left ih h1mα
      have h4 := mul_le_mul_of_nonneg_left h2 hα0
      linarith only [h1, h3, h4]
  have hcobdd_w : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n => |w n|) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => abs_nonneg (w n)
  have hbdd_g : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => |g n|) :=
    Filter.isBoundedUnder_of ⟨Mg, hMg⟩
  have hcobdd_g : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n => |g n|) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => abs_nonneg (g n)
  set Lg : ℝ := Filter.limsup (fun n => |g n|) Filter.atTop
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_g : ∀ᶠ n in Filter.atTop, |g n| < Lg + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (by linarith only [hε]) hbdd_g
  rw [Filter.eventually_atTop] at hev_g
  obtain ⟨N₀, hN₀⟩ := hev_g
  have hdecay : ∀ m : ℕ, |w (N₀ + m)| ≤ (1 - cMin) ^ m * |w N₀| + (Lg + ε / 2) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      have hLg_nn : 0 ≤ Lg := Filter.le_limsup_of_le hbdd_g fun b hb => by
        obtain ⟨k, hk⟩ := hb.exists
        exact le_trans (abs_nonneg _) hk
      linarith only [hLg_nn, hε]
    | succ m ih =>
      have h1 := hstep (N₀ + m)
      have hgn : |g (N₀ + m)| ≤ Lg + ε / 2 := le_of_lt (hN₀ (N₀ + m) (Nat.le_add_right N₀ m))
      have hα_lo : cMin ≤ α (N₀ + m) := (hα (N₀ + m)).1
      have hα_hi : α (N₀ + m) ≤ 1 := (hα (N₀ + m)).2
      have h1mα : 0 ≤ 1 - α (N₀ + m) := by linarith only [hα_hi]
      have hα0 : 0 ≤ α (N₀ + m) := le_trans (le_of_lt hcMin) hα_lo
      have h2 : (1 - α (N₀ + m)) * |w (N₀ + m)| ≤
          (1 - α (N₀ + m)) * ((1 - cMin) ^ m * |w N₀| + (Lg + ε / 2)) :=
        mul_le_mul_of_nonneg_left ih h1mα
      have h3 : α (N₀ + m) * |g (N₀ + m)| ≤ α (N₀ + m) * (Lg + ε / 2) :=
        mul_le_mul_of_nonneg_left hgn hα0
      have h4 : (1 - α (N₀ + m)) * ((1 - cMin) ^ m * |w N₀|) ≤
          (1 - cMin) ^ (m + 1) * |w N₀| := by
        have h1c_nn : 0 ≤ 1 - cMin := by linarith only [(hα 0).1, (hα 0).2]
        have hpow_nn : 0 ≤ (1 - cMin) ^ m * |w N₀| := mul_nonneg (pow_nonneg h1c_nn m) (abs_nonneg _)
        have h5 := mul_le_mul_of_nonneg_right (show 1 - α (N₀ + m) ≤ 1 - cMin by linarith only [hα_lo]) hpow_nn
        rw [pow_succ', mul_assoc]
        exact h5
      rw [← Nat.add_assoc]
      linarith only [h1, h2, h3, h4]
  have h1c_nn : 0 ≤ 1 - cMin := by linarith only [(hα 0).1, (hα 0).2]
  have h1c_lt1 : 1 - cMin < 1 := by linarith only [hcMin]
  have hpow_tend : Filter.Tendsto (fun m : ℕ => (1 - cMin) ^ m * |w N₀|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nn h1c_lt1).mul_const |w N₀|
  have hev_m : ∀ᶠ m in Filter.atTop, (1 - cMin) ^ m * |w N₀| < ε / 2 :=
    hpow_tend.eventually (gt_mem_nhds (by linarith only [hε]))
  rw [Filter.eventually_atTop] at hev_m
  obtain ⟨M₁, hM₁⟩ := hev_m
  have hev_w : ∀ᶠ n in Filter.atTop, |w n| ≤ Lg + ε := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀ + M₁, fun n hn => ?_⟩
    set m := n - N₀
    have hnm : N₀ + m = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right N₀ M₁) hn)
    have hm : M₁ ≤ m := Nat.le_sub_of_add_le' hn
    rw [← hnm]
    linarith only [hdecay m, hM₁ m hm]
  exact Filter.limsup_le_of_le hcobdd_w hev_w

-- Helper: limsup of sum of bounded nonneg sequences
private lemma t07_limsup_add_le (u v : ℕ → ℝ) (Mu Mv : ℝ)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ Mu) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ Mv) :
    Filter.limsup (fun n => u n + v n) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop := by
  have hcu : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => (hu n).1
  have hbu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨Mu, fun n => (hu n).2⟩
  have hbv : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v :=
    Filter.isBoundedUnder_of ⟨Mv, fun n => (hv n).2⟩
  have hcuv : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n => u n + v n) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => add_nonneg (hu n).1 (hv n).1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have heu := Filter.eventually_lt_of_limsup_lt (by linarith only [hε] : Filter.limsup u Filter.atTop < Filter.limsup u Filter.atTop + ε / 2) hbu
  have hev := Filter.eventually_lt_of_limsup_lt (by linarith only [hε] : Filter.limsup v Filter.atTop < Filter.limsup v Filter.atTop + ε / 2) hbv
  refine Filter.limsup_le_of_le hcuv ?_
  filter_upwards [heu, hev] with n h1 h2
  linarith only [h1, h2]

-- Helper: limsup of finite sum of weighted bounded nonneg sequences
private lemma t07_limsup_finset_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → ℕ → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (M : ℝ) (_hM : 0 ≤ M) (hu : ∀ i ∈ s, ∀ n, 0 ≤ u i n ∧ u i n ≤ M) :
    Filter.limsup (fun n => ∑ i ∈ s, c i * u i n) Filter.atTop ≤
      ∑ i ∈ s, c i * Filter.limsup (u i) Filter.atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a t)
    have hua : ∀ n, 0 ≤ c a * u a n ∧ c a * u a n ≤ c a * M := fun n =>
      ⟨mul_nonneg hca (hu a (Finset.mem_insert_self a t) n).1,
       mul_le_mul_of_nonneg_left (hu a (Finset.mem_insert_self a t) n).2 hca⟩
    have hut : ∀ n, 0 ≤ (∑ i ∈ t, c i * u i n) ∧ (∑ i ∈ t, c i * u i n) ≤ (∑ i ∈ t, c i) * M := fun n => by
      refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hc i (Finset.mem_insert_of_mem hi))
        (hu i (Finset.mem_insert_of_mem hi) n).1, ?_⟩
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hu i (Finset.mem_insert_of_mem hi) n).2 (hc i (Finset.mem_insert_of_mem hi))
    have hadd := t07_limsup_add_le (fun n => c a * u a n) (fun n => ∑ i ∈ t, c i * u i n)
      (c a * M) ((∑ i ∈ t, c i) * M) hua hut
    have hca_lim : Filter.limsup (fun n => c a * u a n) Filter.atTop ≤
        c a * Filter.limsup (u a) Filter.atTop := by
      have hbu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (u a) :=
        Filter.isBoundedUnder_of ⟨M, fun n => (hu a (Finset.mem_insert_self a t) n).2⟩
      have hcu : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n => c a * u a n) :=
        Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => (hua n).1
      rcases eq_or_lt_of_le hca with h0 | hpos
      · simp [← h0]
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have hev := Filter.eventually_lt_of_limsup_lt
          (by linarith [div_pos hε hpos] : Filter.limsup (u a) Filter.atTop < Filter.limsup (u a) Filter.atTop + ε / c a) hbu
        refine Filter.limsup_le_of_le hcu ?_
        filter_upwards [hev] with n hn
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hn) hca
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
        exact hmul
    have iht := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    linarith only [hadd, hca_lim, iht]

-- Part 3: Inductive triangular limsup global convergence forcing z_i(n) → 0
private lemma t07_part3 (S : ℕ) [NeZero S] (lam : Fin S → Fin S → ℝ) (σ cMin η : ℝ)
    (z a b : ℕ → Fin S → ℝ)
    (_hσ : 0 < σ) (hcMin : 0 < cMin) (hη : 0 < η)
    (hz_bdd : ∃ M : ℝ, ∀ n i, |z n i| ≤ M)
    (hstep_a : ∀ n k, cMin ≤ σ * a n k ∧ σ * a n k ≤ 1)
    (hrec : ∀ n k,
      (z (n + 1) k - ∑ j ∈ Finset.univ.filter (· < k), lam k j * z (n + 1) j) =
        (1 - σ * a n k) *
          (z n k - ∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j) +
        σ * a n k *
          (-(∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j) + b n k))
    (hb_lim :
      let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun i => Filter.limsup (fun n => |z n i|) Filter.atTop)
      ∀ k, Filter.limsup (fun n => |b n k|) Filter.atTop ≤ η * L_max)
    (hcontr : η * (∏ k : Fin S, (1 + 2 * ∑ j ∈ Finset.univ.filter (· < k), |lam k j|)) < 1) :
    ∀ i : Fin S, Filter.Tendsto (fun n => z n i) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hz_bdd
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne S)⟩)
  let L : Fin S → ℝ := fun i => Filter.limsup (fun n => |z n i|) Filter.atTop
  let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hL_nn : ∀ i, 0 ≤ L i := fun i =>
    Filter.le_limsup_of_le (Filter.isBoundedUnder_of ⟨M, fun n => hM n i⟩) fun x hx => by
      obtain ⟨k, hk⟩ := hx.exists; exact le_trans (abs_nonneg _) hk
  have hLmax_nn : 0 ≤ L_max :=
    le_trans (hL_nn ⟨0, Nat.pos_of_ne_zero (NeZero.ne S)⟩)
      (Finset.le_sup' L (Finset.mem_univ _))
  -- Key per-coordinate limsup inequality: L k ≤ 2 ∑_{j < k} |lam k j| L j + η L_max
  have hL_ineq : ∀ k : Fin S,
      L k ≤ 2 * (∑ j ∈ Finset.univ.filter (· < k), |lam k j| * L j) + η * L_max := by
    intro k
    let w : ℕ → ℝ := fun n => z n k - ∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j
    let g : ℕ → ℝ := fun n => -(∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j) + b n k
    -- Bound |b n k| from hrec and |z n i| ≤ M
    have hb_bdd : ∃ Mb : ℝ, ∀ n, |b n k| ≤ Mb := by
      set C_lam : ℝ := ∑ j ∈ Finset.univ.filter (· < k), |lam k j|
      have hw_M : ∀ n, |w n| ≤ (1 + C_lam) * M := fun n => by
        dsimp only [w]
        have h1 := abs_sub (z n k) (∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j)
        have h2 : |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j| ≤ C_lam * M := by
          calc |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j|
              ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j * z n j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by simp_rw [abs_mul]
            _ ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
            _ = C_lam * M := by rw [← Finset.sum_mul]
        linarith only [h1, h2, hM n k]
      refine ⟨(2 * (1 + C_lam) / cMin + C_lam) * M, fun n => ?_⟩
      have hre := hrec n k
      change w (n + 1) = (1 - σ * a n k) * w n + σ * a n k * g n at hre
      have hα_lo := (hstep_a n k).1
      have hα_hi := (hstep_a n k).2
      have hα_pos : 0 < σ * a n k := lt_of_lt_of_le hcMin hα_lo
      have hg_eq : g n = (w (n + 1) - (1 - σ * a n k) * w n) / (σ * a n k) := by
        rw [eq_div_iff (ne_of_gt hα_pos)]; linarith only [hre]
      have hg_le : |g n| ≤ 2 * (1 + C_lam) * M / cMin := by
        rw [hg_eq, abs_div, abs_of_pos hα_pos]
        have hnum : |w (n + 1) - (1 - σ * a n k) * w n| ≤ 2 * (1 + C_lam) * M := by
          have h1 := abs_sub (w (n + 1)) ((1 - σ * a n k) * w n)
          have h1m : |1 - σ * a n k| = 1 - σ * a n k := abs_of_nonneg (by linarith only [hα_hi])
          rw [abs_mul, h1m] at h1
          have h2 : (1 - σ * a n k) * |w n| ≤ 1 * |w n| :=
            mul_le_mul_of_nonneg_right (by linarith only [hα_pos]) (abs_nonneg _)
          linarith only [h1, h2, hw_M (n + 1), hw_M n]
        calc |w (n + 1) - (1 - σ * a n k) * w n| / (σ * a n k)
            ≤ (2 * (1 + C_lam) * M) / (σ * a n k) := div_le_div_of_nonneg_right hnum (le_of_lt hα_pos)
          _ ≤ (2 * (1 + C_lam) * M) / cMin := by
              refine div_le_div_of_nonneg_left ?_ hcMin hα_lo
              have : 0 ≤ C_lam := Finset.sum_nonneg fun j _ => abs_nonneg _
              positivity
      have hsum_le : |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j| ≤ C_lam * M := by
        calc |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j|
            ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => lam k j * z n j) _
          _ ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
          _ = C_lam * M := by rw [← Finset.sum_mul]
      have hbeq : b n k = g n + ∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j := by
        dsimp only [g]; ring
      rw [hbeq]
      have htri := abs_add_le (g n) (∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j)
      have hrhs : 2 * (1 + C_lam) * M / cMin + C_lam * M = (2 * (1 + C_lam) / cMin + C_lam) * M := by ring
      linarith only [htri, hg_le, hsum_le, hrhs]
    obtain ⟨Mb, hMb⟩ := hb_bdd
    have hMb_nn : 0 ≤ Mb := le_trans (abs_nonneg _) (hMb 0)
    set C_lam : ℝ := ∑ j ∈ Finset.univ.filter (· < k), |lam k j|
    have hg_bdd : ∃ Mg : ℝ, ∀ n, |g n| ≤ Mg := by
      refine ⟨C_lam * M + Mb, fun n => ?_⟩
      dsimp only [g]
      have htri := abs_add_le (-(∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j)) (b n k)
      rw [abs_neg] at htri
      have hsum_le : |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j| ≤ C_lam * M := by
        calc |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j|
            ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => lam k j * z n j) _
          _ ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
          _ = C_lam * M := by rw [← Finset.sum_mul]
      linarith only [htri, hsum_le, hMb n]
    have hw_lim := t07_limsup_contraction w g (fun n => σ * a n k) cMin hcMin
      (fun n => hstep_a n k) (fun n => hrec n k) hg_bdd
    have hsum_lim : Filter.limsup
        (fun n => ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|) Filter.atTop ≤
        ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * L j :=
      t07_limsup_finset_sum_le (Finset.univ.filter (· < k)) (fun j => |lam k j|)
        (fun j n => |z n j|) (fun j _ => abs_nonneg _) M hM_nn
        (fun j _ n => ⟨abs_nonneg _, hM n j⟩)
    have hg_lim : Filter.limsup (fun n => |g n|) Filter.atTop ≤
        (∑ j ∈ Finset.univ.filter (· < k), |lam k j| * L j) + η * L_max := by
      have hpt : ∀ n, |g n| ≤ (∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|) + |b n k| := by
        intro n; dsimp only [g]
        have h1 := abs_add_le (-(∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j)) (b n k)
        rw [abs_neg] at h1
        have h2 : |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j| ≤
            ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => lam k j * z n j) _
        linarith only [h1, h2]
      have hmono : Filter.limsup (fun n => |g n|) Filter.atTop ≤
          Filter.limsup (fun n => (∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|) + |b n k|) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)
          (Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => abs_nonneg _)
          (Filter.isBoundedUnder_of ⟨C_lam * M + Mb, fun n => by
            have h1 : (∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|) ≤ C_lam * M := by
              calc ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|
                  ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
                _ = C_lam * M := by rw [← Finset.sum_mul]
            linarith only [h1, hMb n]⟩)
      have hadd := t07_limsup_add_le
        (fun n => ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|)
        (fun n => |b n k|) (C_lam * M) Mb
        (fun n => ⟨Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _), by
          calc ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|
              ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
            _ = C_lam * M := by rw [← Finset.sum_mul]⟩)
        (fun n => ⟨abs_nonneg _, hMb n⟩)
      have hb_le : Filter.limsup (fun n => |b n k|) Filter.atTop ≤ η * L_max := hb_lim k
      linarith only [hmono, hadd, hsum_lim, hb_le]
    have hz_pt : ∀ n, |z n k| ≤ |w n| + ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by
      intro n
      have hzeq : z n k = w n + ∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j := by
        dsimp only [w]; ring
      rw [hzeq]
      have h1 := abs_add_le (w n) (∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j)
      have h2 : |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j| ≤
          ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => lam k j * z n j) _
      linarith only [h1, h2]
    have hw_M : ∀ n, |w n| ≤ (1 + C_lam) * M := fun n => by
      dsimp only [w]
      have h1 := abs_sub (z n k) (∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j)
      have h2 : |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j| ≤ C_lam * M := by
        calc |∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j|
            ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => lam k j * z n j) _
          _ ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
          _ = C_lam * M := by rw [← Finset.sum_mul]
      linarith only [h1, h2, hM n k]
    have hzk_mono : L k ≤ Filter.limsup
        (fun n => |w n| + ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|) Filter.atTop :=
      Filter.limsup_le_limsup (Filter.Eventually.of_forall hz_pt)
        (Filter.isCoboundedUnder_le_of_le Filter.atTop fun n => abs_nonneg _)
        (Filter.isBoundedUnder_of ⟨(1 + C_lam) * M + C_lam * M, fun n => by
          have h2 : (∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|) ≤ C_lam * M := by
            calc ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|
                ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
              _ = C_lam * M := by rw [← Finset.sum_mul]
          linarith only [hw_M n, h2]⟩)
    have hadd2 := t07_limsup_add_le (fun n => |w n|)
      (fun n => ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|)
      ((1 + C_lam) * M) (C_lam * M)
      (fun n => ⟨abs_nonneg _, hw_M n⟩)
      (fun n => ⟨Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _), by
        calc ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * |z n j|
            ≤ ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * M :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM n j) (abs_nonneg _)
          _ = C_lam * M := by rw [← Finset.sum_mul]⟩)
    linarith only [hzk_mono, hadd2, hw_lim, hg_lim, hsum_lim]
  -- Induct on k.val to show L k ≤ η * L_max * ∏_{m ≤ k} (1 + 2 ∑_{j < m} |lam m j|)
  let f_fac : Fin S → ℝ := fun m => 1 + 2 * ∑ j ∈ Finset.univ.filter (· < m), |lam m j|
  have hf_ge1 : ∀ m : Fin S, 1 ≤ f_fac m := fun m => by
    dsimp only [f_fac]
    have : 0 ≤ ∑ j ∈ Finset.univ.filter (· < m), |lam m j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith only [this]
  have hone_le_prod : ∀ (s : Finset (Fin S)), 1 ≤ ∏ m ∈ s, f_fac m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have hfa := hf_ge1 a
      nlinarith only [hfa, ih]
  have hind : ∀ (r : ℕ) (k : Fin S), k.val < r →
      L k ≤ η * L_max * ∏ m ∈ Finset.univ.filter (fun m : Fin S => m.val < r), f_fac m := by
    intro r
    induction r with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ r ih =>
      intro k hk
      by_cases hkr : k.val < r
      · have hprev := ih k hkr
        have hsub : Finset.univ.filter (fun m : Fin S => m.val < r) ⊆
            Finset.univ.filter (fun m : Fin S => m.val < r + 1) := by
          intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega
        have hprod_le : ∏ m ∈ Finset.univ.filter (fun m : Fin S => m.val < r), f_fac m ≤
            ∏ m ∈ Finset.univ.filter (fun m : Fin S => m.val < r + 1), f_fac m := by
          rw [← Finset.prod_sdiff hsub]
          have h1 : 1 ≤ ∏ m ∈ (Finset.univ.filter (fun m : Fin S => m.val < r + 1)) \
              (Finset.univ.filter (fun m : Fin S => m.val < r)), f_fac m :=
            hone_le_prod _
          have h2 : 0 ≤ ∏ m ∈ Finset.univ.filter (fun m : Fin S => m.val < r), f_fac m :=
            Finset.prod_nonneg fun m _ => le_trans zero_le_one (hf_ge1 m)
          nlinarith only [h1, h2]
        exact le_trans hprev (mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (le_of_lt hη) hLmax_nn))
      · have hkeq : k.val = r := by omega
        set P_prev : ℝ := ∏ m ∈ Finset.univ.filter (fun m : Fin S => m.val < r), f_fac m
        have hP_ge1 : 1 ≤ P_prev := hone_le_prod _
        have hsum_le : ∑ j ∈ Finset.univ.filter (· < k), |lam k j| * L j ≤
            (∑ j ∈ Finset.univ.filter (· < k), |lam k j|) * (η * L_max * P_prev) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j < k := (Finset.mem_filter.mp hj).2
          have hjr : j.val < r := by rw [← hkeq]; exact hjk
          exact mul_le_mul_of_nonneg_left (ih j hjr) (abs_nonneg _)
        have hP_split : ∏ m ∈ Finset.univ.filter (fun m : Fin S => m.val < r + 1), f_fac m =
            P_prev * f_fac k := by
          have hset : Finset.univ.filter (fun m : Fin S => m.val < r + 1) =
              insert k (Finset.univ.filter (fun m : Fin S => m.val < r)) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases hm : m.val < r
              · exact Or.inr hm
              · exact Or.inl (Fin.ext (by omega))
            · rintro (rfl | hm)
              · omega
              · omega
          have hnotmem : k ∉ Finset.univ.filter (fun m : Fin S => m.val < r) := by
            simp [hkeq]
          rw [hset, Finset.prod_insert hnotmem, mul_comm]
        have hstep1 := hL_ineq k
        have hηL_nn : 0 ≤ η * L_max := mul_nonneg (le_of_lt hη) hLmax_nn
        have h1 : η * L_max ≤ η * L_max * P_prev := by nlinarith only [hηL_nn, hP_ge1]
        rw [hP_split]
        have heq : 2 * ((∑ j ∈ Finset.univ.filter (· < k), |lam k j|) * (η * L_max * P_prev)) +
            η * L_max * P_prev = η * L_max * (P_prev * f_fac k) := by
          dsimp only [f_fac]; ring
        linarith only [hstep1, hsum_le, h1, heq]
  have hLmax_le : L_max ≤ η * L_max * ∏ k : Fin S, f_fac k := by
    apply Finset.sup'_le
    intro k _
    have hfilt : Finset.univ.filter (fun m : Fin S => m.val < S) = Finset.univ := by
      ext m; simp
    have h := hind S k k.isLt
    rwa [hfilt] at h
  have hLmax_zero : L_max = 0 := by
    by_contra hne
    have hpos : 0 < L_max := lt_of_le_of_ne hLmax_nn (Ne.symm hne)
    have h1 : L_max < L_max := by
      calc L_max ≤ η * L_max * ∏ k : Fin S, f_fac k := hLmax_le
        _ = (η * ∏ k : Fin S, f_fac k) * L_max := by ring
        _ < 1 * L_max := mul_lt_mul_of_pos_right hcontr hpos
        _ = L_max := one_mul _
    exact lt_irrefl _ h1
  intro i
  have hLi0 : L i = 0 := le_antisymm (by rw [← hLmax_zero]; exact Finset.le_sup' L (Finset.mem_univ i)) (hL_nn i)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := Filter.eventually_lt_of_limsup_lt (by rw [hLi0]; exact hε : L i < ε)
    (Filter.isBoundedUnder_of ⟨M, fun n => hM n i⟩)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

theorem t07_constant_dilution_periodic_realization_core :
    (∀ (S : ℕ) (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → StrictMono K →
      ∀ (r : ℝ → ℝ), ContinuousOn r (Set.Icc 0 1) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, r s ∈ Set.Icc a b) →
        (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1, r s₁ ≠ r s₂) →
        let m : Fin S → ℝ := fun i => ∫ s in (0 : ℝ)..1, monod (K i) (r s)
        let q : Fin S → ℝ := fun i =>
          (∫ s in (0 : ℝ)..1, r s / (K i + r s)) / (∫ s in (0 : ℝ)..1, 1 / (K i + r s))
        (∀ i, q i ∈ Set.Ioo a b ∧ monod (K i) (q i) = m i) ∧ StrictMono q) ∧
    (∀ (S : ℕ) (K v p : Fin S → ℝ) (τ : ℝ) (r : ℝ → ℝ) (φ : Fin S → ℝ → ℝ),
      (∀ i, 0 < K i) → (∀ i, 0 < v i) → (∀ i, 0 < p i) → 0 < τ →
      Differentiable ℝ r → (∀ t, 0 < r t) →
      (∀ i t, HasDerivAt (φ i) ((v i * monod (K i) (r t) - 1) * φ i t) t) →
      let ZStar : ℝ → ℝ := fun t => r t + τ * ∑ i : Fin S, p i * φ i t
      let xStar : Fin S → ℝ → ℝ := fun i t => τ * p i * φ i t
      let I : ℝ → ℝ := fun t =>
        r t + deriv r t + τ * ∑ i : Fin S, p i * (v i * monod (K i) (r t)) * φ i t
      IsChemostatSol (fun _ => 1) I K v r xStar ∧
      ∀ (R : ℝ → ℝ) (x : Fin S → ℝ → ℝ),
        IsChemostatSol (fun _ => 1) I K v R x →
        ∀ t : ℝ, (R t + ∑ i : Fin S, x i t) - ZStar t =
          Real.exp (-t) * ((R 0 + ∑ i : Fin S, x i 0) - ZStar 0)) ∧
    (∀ (S : ℕ) [NeZero S] (lam : Fin S → Fin S → ℝ) (σ cMin η : ℝ)
      (z a b : ℕ → Fin S → ℝ),
      0 < σ → 0 < cMin → 0 < η →
      (∃ M : ℝ, ∀ n i, |z n i| ≤ M) →
      (∀ n k, cMin ≤ σ * a n k ∧ σ * a n k ≤ 1) →
      (∀ n k,
        (z (n + 1) k - ∑ j ∈ Finset.univ.filter (· < k), lam k j * z (n + 1) j) =
          (1 - σ * a n k) *
            (z n k - ∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j) +
          σ * a n k *
            (-(∑ j ∈ Finset.univ.filter (· < k), lam k j * z n j) + b n k)) →
      let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun i => Filter.limsup (fun n => |z n i|) Filter.atTop)
      (∀ k, Filter.limsup (fun n => |b n k|) Filter.atTop ≤ η * L_max) →
      η * (∏ k : Fin S, (1 + 2 * ∑ j ∈ Finset.univ.filter (· < k), |lam k j|)) < 1 →
      ∀ i : Fin S, Filter.Tendsto (fun n => z n i) Filter.atTop (nhds 0)) :=
  ⟨t07_part1, t07_part2, t07_part3⟩

end PlanktonZolotarev
