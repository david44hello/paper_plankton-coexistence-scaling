-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PlanktonZolotarev

open scoped Matrix

/-!
# Proof of T08 — Leave-One-Out Diagonal Symmetrization and Goh--Volterra Global Convergence
-/

-- Helper: (1 - x)⁻² = ∑' n, (n + 1) * x^n for |x| < 1
private lemma t08_hasSum_nat_add_one_mul_pow (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) ((1 - x) ^ 2)⁻¹ := by
  have h1mx : 1 - x ≠ 0 := by linarith only [(abs_lt.mp hx).2]
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * x ^ k =
        (1 - ((N : ℝ) + 1) * x ^ N + (N : ℝ) * x ^ (N + 1)) / (1 - x) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp [h1mx]
      ring
  have hnorm_sum : Summable (fun n : ℕ => ‖((n : ℝ) + 1) * x ^ n‖) := by
    set r : ℝ := (|x| + 1) / 2
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith only [abs_nonneg x]
    have hr1 : r < 1 := by dsimp only [r]; linarith only [hx]
    have hgap : 0 < 1 - |x| / r := by
      have hr_pos : 0 < r := by dsimp only [r]; linarith only [abs_nonneg x]
      have hx_lt_r : |x| < r := by dsimp only [r]; linarith only [hx]
      have hdiv : |x| / r < 1 := (div_lt_one hr_pos).mpr hx_lt_r
      linarith only [hdiv]
    have hr_pos : 0 < r := by dsimp only [r]; linarith only [abs_nonneg x]
    have hC : ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * |x| ^ n ≤ C * r ^ n := by
      -- For every n, (|x|/r)^n * (n+1) is bounded since r > |x|
      set q : ℝ := |x| / r
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by dsimp only [r]; linarith only [hx])
      refine ⟨1 / (1 - q) + 1, fun n => ?_⟩
      have hbern : 1 + (n : ℝ) * (1 - q) ≤ (1 + (1 - q)) ^ n := by
        have := one_add_mul_le_pow (by linarith only [hq1] : (-2 : ℝ) ≤ 1 - q) n
        linarith only [this]
      have hq_inv : ∀ hq_pos : 0 < q, q ^ n * ((n : ℝ) + 1) ≤ 1 / (1 - q) + 1 := by
        intro hq_pos
        have hq_le : q ≤ (1 + (1 - q))⁻¹ := by
          rw [← one_div, le_div_iff₀ (by linarith only [hq1])]
          nlinarith only [sq_nonneg (1 - q)]
        have hpow_le : q ^ n ≤ ((1 + (1 - q)) ^ n)⁻¹ := by
          rw [← inv_pow]; exact pow_le_pow_left₀ hq0 hq_le n
        have hpos_pow : 0 < (1 + (1 - q)) ^ n := pow_pos (by linarith only [hq1]) n
        have hstep1 : q ^ n * (n : ℝ) ≤ (n : ℝ) / (1 + (n : ℝ) * (1 - q)) := by
          calc q ^ n * (n : ℝ) ≤ ((1 + (1 - q)) ^ n)⁻¹ * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg n)
            _ = (n : ℝ) / (1 + (1 - q)) ^ n := by rw [inv_mul_eq_div]
            _ ≤ (n : ℝ) / (1 + (n : ℝ) * (1 - q)) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hbern
        have hstep2 : (n : ℝ) / (1 + (n : ℝ) * (1 - q)) ≤ 1 / (1 - q) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith only [hq1])]
          linarith only [show (0 : ℝ) ≤ 1 by norm_num]
        have hqpow_le1 : q ^ n ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
        linarith only [hstep1, hstep2, hqpow_le1]
      have hmain : ((n : ℝ) + 1) * q ^ n ≤ 1 / (1 - q) + 1 := by
        rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
        · cases n with
          | zero => simp [← hq_zero]
          | succ n =>
            simp only [← hq_zero, zero_pow (Nat.succ_ne_zero n), mul_zero]
            have : 0 ≤ 1 / (1 - q) := by rw [← hq_zero]; norm_num
            linarith only [this]
        · linarith only [hq_inv hq_pos]
      have hmul := mul_le_mul_of_nonneg_right hmain (pow_nonneg hr0 n)
      have hcancel : ((n : ℝ) + 1) * q ^ n * r ^ n = ((n : ℝ) + 1) * |x| ^ n := by
        rw [mul_assoc, ← mul_pow]
        dsimp only [q]
        rw [div_mul_cancel₀ _ (ne_of_gt hr_pos)]
      linarith only [hmul, hcancel]
    obtain ⟨C, hC⟩ := hC
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    exact hC n
  have hs_sum : Summable (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) :=
    Summable.of_norm hnorm_sum
  have hterm_tend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) Filter.atTop (nhds 0) :=
    hs_sum.tendsto_atTop_zero
  have hN_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) * x ^ (N + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (((N : ℝ) + 1) * x ^ N - x ^ N) * x)
        Filter.atTop (nhds 0) := by
      have hxpow : Filter.Tendsto (fun N : ℕ => x ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx
      simpa using (hterm_tend.sub hxpow).mul_const x
    refine h1.congr fun N => by rw [pow_succ]; ring
  have hpart_tend : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * x ^ k)
      Filter.atTop (nhds ((1 - x) ^ 2)⁻¹) := by
    simp_rw [hpart]
    have hnum : Filter.Tendsto (fun N : ℕ => 1 - ((N : ℝ) + 1) * x ^ N + (N : ℝ) * x ^ (N + 1))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub hterm_tend).add hN_tend
    simpa [one_div] using hnum.div_const ((1 - x) ^ 2)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr hpart_tend

-- Part 1: Diagonal symmetrization W B₀ = V H V ≻ 0 via Vandermonde power-series SPD
private lemma t08_part1 (S : ℕ) (_hS : 1 ≤ S) (K v : Fin S → ℝ)
    (hK_pos : ∀ i, 0 < K i) (hK_mono : StrictMono K) (hv_pos : ∀ i, 0 < v i)
    (rStar c : ℝ) (hrStar : 0 < rStar) (hc : 0 < c)
    (hc_lt : ∀ i, c < (K i + rStar) ^ 2) :
    let W : Fin S → ℝ := fun i => (K i + rStar) ^ 2 / (v i * K i)
    (∀ i, 0 < W i) ∧ Matrix.PosDef (Matrix.diagonal W * looKernelMatrix K v rStar c) := by
  intro W
  have hW_pos : ∀ i, 0 < W i := fun i => by
    dsimp only [W]
    have h1 : 0 < K i := hK_pos i
    have h2 : 0 < v i := hv_pos i
    positivity
  refine ⟨hW_pos, ?_⟩
  let t : Fin S → ℝ := fun i => (K i + rStar)⁻¹
  have ht_pos : ∀ i, 0 < t i := fun i => inv_pos.mpr (by linarith only [hK_pos i, hrStar])
  have ht_inj : Function.Injective t := by
    intro i j hij
    have h1 : K i + rStar = K j + rStar := inv_injective hij
    exact hK_mono.injective (by linarith only [h1])
  have hct_lt1 : ∀ i j : Fin S, c * t i * t j < 1 := by
    intro i j
    have hi : c < (K i + rStar) ^ 2 := hc_lt i
    have hj : c < (K j + rStar) ^ 2 := hc_lt j
    have hKi : 0 < K i + rStar := by linarith only [hK_pos i, hrStar]
    have hKj : 0 < K j + rStar := by linarith only [hK_pos j, hrStar]
    have hsq : c ^ 2 < ((K i + rStar) * (K j + rStar)) ^ 2 := by
      have := mul_lt_mul hi (le_of_lt hj) (by positivity) (by positivity)
      linarith only [this, show ((K i + rStar) * (K j + rStar)) ^ 2 =
        (K i + rStar) ^ 2 * (K j + rStar) ^ 2 by ring]
    have hlt : c < (K i + rStar) * (K j + rStar) := by
      have hpos : 0 < (K i + rStar) * (K j + rStar) := mul_pos hKi hKj
      nlinarith only [hc, hpos, hsq]
    dsimp only [t]
    have hrew : c * (K i + rStar)⁻¹ * (K j + rStar)⁻¹ = c / ((K i + rStar) * (K j + rStar)) := by
      field_simp [ne_of_gt hKi, ne_of_gt hKj]
    rw [hrew, div_lt_one (mul_pos hKi hKj)]
    exact hlt
  let M : Matrix (Fin S) (Fin S) ℝ := Matrix.diagonal W * looKernelMatrix K v rStar c
  have hM_entry : ∀ i j : Fin S, M i j = ((1 - c * t i * t j) ^ 2)⁻¹ := by
    intro i j
    dsimp only [M, W, looKernelMatrix, t]
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    have hKi : 0 < K i + rStar := by linarith only [hK_pos i, hrStar]
    have hKj : 0 < K j + rStar := by linarith only [hK_pos j, hrStar]
    have hv : v i ≠ 0 := ne_of_gt (hv_pos i)
    have hK : K i ≠ 0 := ne_of_gt (hK_pos i)
    have hden_ne : (K i + rStar) * (K j + rStar) - c ≠ 0 := by
      have h1 := hct_lt1 i j
      dsimp only [t] at h1
      have h2 : c / ((K i + rStar) * (K j + rStar)) < 1 := by
        calc c / ((K i + rStar) * (K j + rStar))
            = c * (K i + rStar)⁻¹ * (K j + rStar)⁻¹ := by field_simp [ne_of_gt hKi, ne_of_gt hKj]
          _ < 1 := h1
      have h3 : c < (K i + rStar) * (K j + rStar) := (div_lt_one (mul_pos hKi hKj)).mp h2
      linarith only [h3]
    field_simp [ne_of_gt hKi, ne_of_gt hKj, hv, hK, hden_ne]
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hM_entry]
    ring_nf
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun x hx => ?_⟩
  have hquad_hasSum :
      HasSum (fun n : ℕ => ((n : ℝ) + 1) * c ^ n * (∑ i : Fin S, x i * t i ^ n) ^ 2)
        (star x ⬝ᵥ M.mulVec x) := by
    have hterm : ∀ i j : Fin S,
        HasSum (fun n : ℕ => x i * x j * (((n : ℝ) + 1) * (c * t i * t j) ^ n))
          (x i * (M i j * x j)) := by
      intro i j
      have habs : |c * t i * t j| < 1 := by
        rw [abs_of_pos (mul_pos (mul_pos hc (ht_pos i)) (ht_pos j))]
        exact hct_lt1 i j
      have hs := (t08_hasSum_nat_add_one_mul_pow (c * t i * t j) habs).mul_left (x i * x j)
      rw [← hM_entry i j] at hs
      convert hs using 1
      ring
    have hsum_ij := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      hasSum_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    convert hsum_ij using 1
    · funext n
      calc ((n : ℝ) + 1) * c ^ n * (∑ i : Fin S, x i * t i ^ n) ^ 2
          = ((n : ℝ) + 1) * c ^ n * ((∑ i : Fin S, x i * t i ^ n) * (∑ j : Fin S, x j * t j ^ n)) := by
            rw [sq]
        _ = ∑ i : Fin S, ∑ j : Fin S, ((n : ℝ) + 1) * c ^ n * ((x i * t i ^ n) * (x j * t j ^ n)) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ i : Fin S, ∑ j : Fin S, x i * x j * (((n : ℝ) + 1) * (c * t i * t j) ^ n) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, mul_pow]; ring
    · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  have hnonneg : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * c ^ n * (∑ i : Fin S, x i * t i ^ n) ^ 2 := fun n => by
    positivity
  -- Show some term with n < S is strictly positive by Vandermonde non-singularity
  have hex_pos : ∃ n : ℕ, 0 < ((n : ℝ) + 1) * c ^ n * (∑ i : Fin S, x i * t i ^ n) ^ 2 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ n : Fin S, ∑ i : Fin S, x i * t i ^ n.val = 0 := by
      intro n
      have hle := hall n.val
      have hfac : 0 < ((n.val : ℝ) + 1) * c ^ n.val := by positivity
      have hsq : (∑ i : Fin S, x i * t i ^ n.val) ^ 2 ≤ 0 := by nlinarith only [hle, hfac]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hvm : (Matrix.vandermonde t)ᵀ.mulVec x = 0 := by
      ext n
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      have hcomm : ∑ i : Fin S, t i ^ n.val * x i = ∑ i : Fin S, x i * t i ^ n.val :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, hzero n]
    have hdet_ne : (Matrix.vandermonde t)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hlt : i < j := (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr (fun h => ne_of_gt hlt (ht_inj h))
    have hx0 : x = 0 := by
      have hmul := congrArg (Matrix.mulVec (Matrix.vandermonde t)ᵀ⁻¹) hvm
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    exact hx hx0
  obtain ⟨n₀, hn₀⟩ := hex_pos
  have hle_tsum := Summable.le_tsum hquad_hasSum.summable n₀ fun m _ => hnonneg m
  rw [hquad_hasSum.tsum_eq] at hle_tsum
  exact lt_of_lt_of_le hn₀ hle_tsum

-- Part 2: Cauchy-Schwarz simultaneous positivity of all S deletion equilibria & invasion rates
private lemma t08_part2 (S : ℕ) (_hS : 1 ≤ S) (B : Matrix (Fin S) (Fin S) ℝ)
    (W : Fin S → ℝ) (hW_pos : ∀ i, 0 < W i) (hWB_pos : Matrix.PosDef (Matrix.diagonal W * B)) :
    let G : Matrix (Fin S) (Fin S) ℝ := (Matrix.diagonal W * B)⁻¹
    let p : Fin S → ℝ := fun i => Real.sqrt (G i i)
    IsUnit B.det ∧
    (∀ i, 0 < p i ∧ 0 < B⁻¹ i i ∧ 0 < p i / B⁻¹ i i) ∧
    (∀ i j : Fin S, j ≠ i → 0 < p j - p i * (B⁻¹ j i / B⁻¹ i i)) := by
  intro G p
  set A : Matrix (Fin S) (Fin S) ℝ := Matrix.diagonal W * B
  have hA_dot : ∀ x : Fin S → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A.mulVec x := fun x hx => by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hWB_pos).2 hx
  have hA_det_ne : A.det ≠ 0 := by
    intro hdet0
    obtain ⟨x, hx_ne, hAx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hpos := hA_dot x hx_ne
    rw [hAx0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
  have hW_det_pos : 0 < (Matrix.diagonal W).det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun i _ => hW_pos i
  have hB_det_ne : B.det ≠ 0 := by
    intro h0; apply hA_det_ne
    dsimp only [A]; rw [Matrix.det_mul, h0, mul_zero]
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det_ne
  have hA_sym : Aᵀ = A := by
    ext i j
    have := congrFun (congrFun hWB_pos.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hG_sym : Gᵀ = G := by
    change A⁻¹ᵀ = A⁻¹
    rw [Matrix.transpose_nonsing_inv, hA_sym]
  have hG_dot : ∀ x : Fin S → ℝ, x ≠ 0 → 0 < x ⬝ᵥ G.mulVec x := by
    intro x hx
    set y : Fin S → ℝ := G.mulVec x
    have hy_ne : y ≠ 0 := by
      intro hy0; apply hx
      have hmul := congrArg A.mulVec hy0
      dsimp only [y, G] at hmul
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    have hAy : A.mulVec y = x := by
      dsimp only [y, G]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    have hdot_eq : x ⬝ᵥ G.mulVec x = y ⬝ᵥ A.mulVec y := by
      rw [hAy]; exact dotProduct_comm x y
    rw [hdot_eq]
    exact hA_dot y hy_ne
  have hG_diag_pos : ∀ i : Fin S, 0 < G i i := by
    intro i
    have hne : (Pi.single i (1 : ℝ) : Fin S → ℝ) ≠ 0 := by
      intro h0; have := congrFun h0 i; simp at this
    have hpos := hG_dot (Pi.single i 1) hne
    have hdot : (Pi.single i (1 : ℝ) : Fin S → ℝ) ⬝ᵥ G.mulVec (Pi.single i 1) = G i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hdot] at hpos
  have hBinv_eq : B⁻¹ = G * Matrix.diagonal W := by
    have hmul : B * (G * Matrix.diagonal W) = 1 := by
      have hW_unit : IsUnit (Matrix.diagonal W).det := isUnit_iff_ne_zero.mpr (ne_of_gt hW_det_pos)
      have hAG : A * G = 1 := Matrix.mul_nonsing_inv A hA_unit
      have h1 : Matrix.diagonal W * (B * (G * Matrix.diagonal W)) = Matrix.diagonal W := by
        calc Matrix.diagonal W * (B * (G * Matrix.diagonal W))
            = (A * G) * Matrix.diagonal W := by dsimp only [A]; simp [Matrix.mul_assoc]
          _ = Matrix.diagonal W := by rw [hAG, Matrix.one_mul]
      have h2 := congrArg ((Matrix.diagonal W)⁻¹ * ·) h1
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW_unit, Matrix.one_mul] at h2
      exact h2
    have hleft := congrArg (B⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB_unit, Matrix.one_mul, Matrix.mul_one] at hleft
    exact hleft.symm
  have hBinv_entry : ∀ j i : Fin S, B⁻¹ j i = G j i * W i := by
    intro j i
    rw [hBinv_eq, Matrix.mul_diagonal]
  refine ⟨hB_unit, ?_, ?_⟩
  · intro i
    have hpi : 0 < p i := Real.sqrt_pos.mpr (hG_diag_pos i)
    have hBi : 0 < B⁻¹ i i := by rw [hBinv_entry]; exact mul_pos (hG_diag_pos i) (hW_pos i)
    exact ⟨hpi, hBi, div_pos hpi hBi⟩
  · intro i j hji
    rw [hBinv_entry j i, hBinv_entry i i]
    have hWi_ne : W i ≠ 0 := ne_of_gt (hW_pos i)
    have hGi : 0 < G i i := hG_diag_pos i
    have hGj : 0 < G j j := hG_diag_pos j
    have hpi : 0 < p i := Real.sqrt_pos.mpr hGi
    have hpj : 0 < p j := Real.sqrt_pos.mpr hGj
    have hdiv : G j i * W i / (G i i * W i) = G j i / G i i := by
      field_simp [hWi_ne, ne_of_gt hGi]
    rw [hdiv]
    -- Evaluate vᵀ G v > 0 at v = p j • e_i - p i • e_j ≠ 0
    let v : Fin S → ℝ := fun k => (if k = i then p j else 0) - (if k = j then p i else 0)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hvj := congrFun h0 j
      simp [v, hji] at hvj
      linarith only [hpi, hvj]
    have hv_pos := hG_dot v hv_ne
    have hGij : G i j = G j i := by
      have := congrFun (congrFun hG_sym j) i
      simpa [Matrix.transpose_apply] using this
    have hv_eval : v ⬝ᵥ G.mulVec v = 2 * G i i * G j j - 2 * p i * p j * G j i := by
      have hmulv : ∀ k : Fin S, G.mulVec v k = G k i * p j - G k j * p i := by
        intro k
        simp only [Matrix.mulVec, dotProduct, v, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ j) h
      simp only [dotProduct, hmulv, v, sub_mul, Finset.sum_sub_distrib]
      have hs1 : ∑ k : Fin S, (if k = i then p j else 0) * (G k i * p j - G k j * p i) =
          p j * (G i i * p j - G i j * p i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hs2 : ∑ k : Fin S, (if k = j then p i else 0) * (G k i * p j - G k j * p i) =
          p i * (G j i * p j - G j j * p i) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hs1, hs2, hGij]
      have hsqi : p i ^ 2 = G i i := Real.sq_sqrt (le_of_lt hGi)
      have hsqj : p j ^ 2 = G j j := Real.sq_sqrt (le_of_lt hGj)
      linear_combination G i i * hsqj + G j j * hsqi
    rw [hv_eval] at hv_pos
    have hsqi : p i ^ 2 = G i i := Real.sq_sqrt (le_of_lt hGi)
    have hsqj : p j ^ 2 = G j j := Real.sq_sqrt (le_of_lt hGj)
    have hcs : G j i < p i * p j := by
      have h1 : 2 * p i * p j * G j i < 2 * (p i * p j) ^ 2 := by
        rw [mul_pow, hsqi, hsqj]; linarith only [hv_pos]
      have hpos_p : 0 < 2 * p i * p j := by positivity
      nlinarith only [h1, hpos_p]
    have hrew : p j - p i * (G j i / G i i) = (p i * p j - G j i) / p i := by
      rw [← hsqi]; field_simp [ne_of_gt hpi]
    rw [hrew]
    exact div_pos (by linarith only [hcs]) hpi

-- Part 3: Goh-Volterra Lyapunov positivity, zero characterization, and global convergence
private lemma t08_part3 (S : ℕ) (_hS : 1 ≤ S) (W u : Fin S → ℝ)
    (hW_pos : ∀ i, 0 < W i) (hu_pos : ∀ i, 0 < u i) :
    (∀ y : Fin S → ℝ, (∀ i, 0 < y i) →
      0 ≤ gohVolterra W u y ∧ (gohVolterra W u y = 0 ↔ y = u)) ∧
    (∀ (y : ℕ → Fin S → ℝ) (c₁ c₂ : ℝ) (e : ℕ → ℝ),
      (∀ n i, 0 < y n i) → 0 < c₁ → 0 < c₂ →
      (∀ n, 0 ≤ e n) → Summable e →
      (∀ n, gohVolterra W u (y (n + 1)) ≤
        gohVolterra W u (y n) - min (c₁ * (dist (y n) u) ^ 2) c₂ + e n) →
      Filter.Tendsto y Filter.atTop (nhds u)) := by
  have hterm_nn : ∀ (y : Fin S → ℝ) (i : Fin S), 0 < y i →
      0 ≤ W i * (y i - u i - u i * Real.log (y i / u i)) := by
    intro y i hyi
    have hlog := Real.log_le_sub_one_of_pos (div_pos hyi (hu_pos i))
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hu_pos i))
    have hcancel : u i * (y i / u i - 1) = y i - u i := by
      field_simp [ne_of_gt (hu_pos i)]
    rw [hcancel] at hmul
    exact mul_nonneg (le_of_lt (hW_pos i)) (by linarith only [hmul])
  have hbasic : ∀ y : Fin S → ℝ, (∀ i, 0 < y i) →
      0 ≤ gohVolterra W u y ∧ (gohVolterra W u y = 0 ↔ y = u) := by
    intro y hy
    refine ⟨Finset.sum_nonneg fun i _ => hterm_nn y i (hy i), ?_⟩
    constructor
    · intro h0
      funext i
      have hi0 : W i * (y i - u i - u i * Real.log (y i / u i)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn y j (hy j)).mp h0 i (Finset.mem_univ i)
      have hdiff0 : y i - u i - u i * Real.log (y i / u i) = 0 :=
        (mul_eq_zero.mp hi0).resolve_left (ne_of_gt (hW_pos i))
      by_contra hne
      have hdiv_ne : y i / u i ≠ 1 := by
        intro h1; exact hne ((div_eq_one_iff_eq (ne_of_gt (hu_pos i))).mp h1)
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (hy i) (hu_pos i)) hdiv_ne
      have hmul := mul_lt_mul_of_pos_left hlt (hu_pos i)
      have hcancel : u i * (y i / u i - 1) = y i - u i := by
        field_simp [ne_of_gt (hu_pos i)]
      rw [hcancel] at hmul
      linarith only [hdiff0, hmul]
    · intro heq; rw [heq]; unfold gohVolterra
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [div_self (ne_of_gt (hu_pos i)), Real.log_one]; ring
  refine ⟨hbasic, ?_⟩
  intro y c₁ c₂ e hy hc₁ hc₂ he_nn he_sum hstep
  let d : ℕ → ℝ := fun n => min (c₁ * (dist (y n) u) ^ 2) c₂
  have hd_nn : ∀ n, 0 ≤ d n := fun n => le_min (by positivity) (le_of_lt hc₂)
  have hpartial_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, d n ≤ gohVolterra W u (y 0) + ∑' n, e n := by
    intro N
    have htele : ∑ n ∈ Finset.range N, d n ≤
        gohVolterra W u (y 0) - gohVolterra W u (y N) + ∑ n ∈ Finset.range N, e n := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hs := hstep N
        linarith only [ih, hs]
    have hHN_nn : 0 ≤ gohVolterra W u (y N) := (hbasic (y N) (hy N)).1
    have hsum_le : ∑ n ∈ Finset.range N, e n ≤ ∑' n, e n :=
      he_sum.sum_le_tsum (Finset.range N) fun n _ => he_nn n
    linarith only [htele, hHN_nn, hsum_le]
  have hd_summable : Summable d :=
    summable_of_sum_range_le hd_nn hpartial_le
  have hd_tend : Filter.Tendsto d Filter.atTop (nhds 0) :=
    hd_summable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (c₁ * ε ^ 2) c₂
  have hδ : 0 < δ := lt_min (by positivity) hc₂
  rw [Metric.tendsto_atTop] at hd_tend
  obtain ⟨N, hN⟩ := hd_tend δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hdn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n)] at hdn
  have hlt1 : d n < c₂ := lt_of_lt_of_le hdn (min_le_right _ _)
  have hlt2 : d n < c₁ * ε ^ 2 := lt_of_lt_of_le hdn (min_le_left _ _)
  have hdeq : d n = c₁ * (dist (y n) u) ^ 2 := by
    dsimp only [d] at hlt1 ⊢
    exact min_eq_left (le_of_lt (by
      by_contra hge
      push Not at hge
      rw [min_eq_right hge] at hlt1
      exact lt_irrefl _ hlt1))
  rw [hdeq] at hlt2
  have hsq_lt : (dist (y n) u) ^ 2 < ε ^ 2 := by nlinarith only [hc₁, hlt2]
  nlinarith only [hsq_lt, hε, dist_nonneg (x := y n) (y := u)]

theorem t08_leave_one_out_symmetrization_and_goh_volterra :
    (∀ (S : ℕ), 1 ≤ S → ∀ (K v : Fin S → ℝ), (∀ i, 0 < K i) → StrictMono K →
      (∀ i, 0 < v i) → ∀ (rStar c : ℝ), 0 < rStar → 0 < c →
      (∀ i, c < (K i + rStar) ^ 2) →
      let W : Fin S → ℝ := fun i => (K i + rStar) ^ 2 / (v i * K i)
      (∀ i, 0 < W i) ∧ Matrix.PosDef (Matrix.diagonal W * looKernelMatrix K v rStar c)) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (B : Matrix (Fin S) (Fin S) ℝ) (W : Fin S → ℝ),
      (∀ i, 0 < W i) → Matrix.PosDef (Matrix.diagonal W * B) →
      let G : Matrix (Fin S) (Fin S) ℝ := (Matrix.diagonal W * B)⁻¹
      let p : Fin S → ℝ := fun i => Real.sqrt (G i i)
      IsUnit B.det ∧
      (∀ i, 0 < p i ∧ 0 < B⁻¹ i i ∧ 0 < p i / B⁻¹ i i) ∧
      (∀ i j : Fin S, j ≠ i → 0 < p j - p i * (B⁻¹ j i / B⁻¹ i i))) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (W u : Fin S → ℝ), (∀ i, 0 < W i) → (∀ i, 0 < u i) →
      (∀ y : Fin S → ℝ, (∀ i, 0 < y i) →
        0 ≤ gohVolterra W u y ∧ (gohVolterra W u y = 0 ↔ y = u)) ∧
      (∀ (y : ℕ → Fin S → ℝ) (c₁ c₂ : ℝ) (e : ℕ → ℝ),
        (∀ n i, 0 < y n i) → 0 < c₁ → 0 < c₂ →
        (∀ n, 0 ≤ e n) → Summable e →
        (∀ n, gohVolterra W u (y (n + 1)) ≤
          gohVolterra W u (y n) - min (c₁ * (dist (y n) u) ^ 2) c₂ + e n) →
        Filter.Tendsto y Filter.atTop (nhds u))) :=
  ⟨t08_part1, t08_part2, t08_part3⟩

end PlanktonZolotarev
