-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PlanktonZolotarev

/-!
# Proof of T11 — Exact Zero-Log-Loss Power Law for Liebig's Law of the Minimum
-/

private lemma t11_logistic_strictMono : StrictMono logistic := by
  intro x y hxy
  unfold logistic
  have hex : 0 < Real.exp x := Real.exp_pos x
  have hey : 0 < Real.exp y := Real.exp_pos y
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hlt : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  nlinarith only [hlt]

private lemma t11_paritySign_update {d : ℕ} (s : Fin d → Bool) (k : Fin d) :
    paritySign (Function.update s k (!s k)) = -paritySign s := by
  unfold paritySign
  set A : Finset (Fin d) := Finset.univ.filter fun j => s j = false
  set B : Finset (Fin d) := Finset.univ.filter fun j => Function.update s k (!s k) j = false
  cases hsk : s k
  · -- s k = false, so update sets k to true, removing k from B
    have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsk⟩
    have hBeq : B = A.erase k := by
      ext j
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hjk : j = k
      · subst hjk; simp [hsk]
      · simp [hjk]
    have hcard : A.card = B.card + 1 := by
      rw [hBeq]; exact (Finset.card_erase_add_one hkA).symm
    rw [hcard, pow_succ]; ring
  · -- s k = true, so update sets k to false, inserting k into B
    have hkA : k ∉ A := by simp [A, hsk]
    have hBeq : B = insert k A := by
      ext j
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hjk : j = k
      · subst hjk; simp [hsk]
      · simp [hjk]
    rw [hBeq, Finset.card_insert_of_notMem hkA, pow_succ]; ring

-- Helper: sum of paritySign over all s : Fin d → Bool is 0 when d ≥ 1
private lemma t11_sum_paritySign {d : ℕ} [NeZero d] :
    ∑ s : Fin d → Bool, paritySign s = 0 := by
  let k₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun s => Function.update s k₀ (!s k₀)
      invFun := fun s => Function.update s k₀ (!s k₀)
      left_inv := fun s => by
        ext j; by_cases h : j = k₀
        · subst h; simp
        · simp [Function.update_of_ne h]
      right_inv := fun s => by
        ext j; by_cases h : j = k₀
        · subst h; simp
        · simp [Function.update_of_ne h] }
  have h1 : ∑ s : Fin d → Bool, paritySign s = ∑ s : Fin d → Bool, paritySign (e s) :=
    (Equiv.sum_comp e paritySign).symm
  have h2 : ∑ s : Fin d → Bool, paritySign (e s) = -(∑ s : Fin d → Bool, paritySign s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => t11_paritySign_update s k₀
  linarith only [h1, h2]

-- Part 1: Exact 2^d-corner parity cancellation and diagonal tanh(h/2) / 2^{d-1}
private lemma t11_part1 (d : ℕ) [NeZero d] (u v : Fin d → ℝ) (h : ℝ) (hh : 0 < h) :
    ((∃ k₁ k₂ : Fin d, (u k₁ - v k₁) - (u k₂ - v k₂) > 2 * h) → parityDiff u v h = 0) ∧
    parityDiff u u h = Real.tanh (h / 2) / (2 : ℝ) ^ (d - 1) := by
  constructor
  · rintro ⟨k₁, k₂, hsep⟩
    unfold parityDiff
    have hinv : ∀ s : Fin d → Bool,
        liebigLog v (cornerShift u h (Function.update s k₁ (!s k₁))) =
          liebigLog v (cornerShift u h s) := by
      intro s
      have hk12 : k₁ ≠ k₂ := by intro heq; rw [heq] at hsep; linarith only [hh, hsep]
      have hdom : ∀ (t : Fin d → Bool),
          logistic (cornerShift u h t k₂ - v k₂) < logistic (cornerShift u h t k₁ - v k₁) := by
        intro t
        apply t11_logistic_strictMono
        unfold cornerShift
        cases t k₁ <;> cases t k₂ <;> simp <;> linarith only [hh, hsep]
      have hne_er : (Finset.univ.erase k₁).Nonempty :=
        ⟨k₂, Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k₂⟩⟩
      have hinf_eq : ∀ (t : Fin d → Bool),
          liebigLog v (cornerShift u h t) =
            (Finset.univ.erase k₁).inf' hne_er
              (fun k => logistic (cornerShift u h t k - v k)) := by
        intro t
        unfold liebigLog
        have hinf_le : (Finset.univ.erase k₁).inf' hne_er (fun k => logistic (cornerShift u h t k - v k)) ≤
            logistic (cornerShift u h t k₁ - v k₁) := by
          have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k₂⟩
          exact le_trans (Finset.inf'_le (f := fun k => logistic (cornerShift u h t k - v k)) hk2_mem)
            (le_of_lt (hdom t))
        apply le_antisymm
        · exact Finset.le_inf' hne_er _ fun k _ =>
            Finset.inf'_le (f := fun j => logistic (cornerShift u h t j - v j)) (Finset.mem_univ k)
        · exact Finset.le_inf' Finset.univ_nonempty _ fun k _ => by
            by_cases hkk1 : k = k₁
            · rw [hkk1]; exact hinf_le
            · exact Finset.inf'_le (f := fun j => logistic (cornerShift u h t j - v j))
                (Finset.mem_erase.mpr ⟨hkk1, Finset.mem_univ k⟩)
      rw [hinf_eq, hinf_eq]
      refine Finset.inf'_congr _ rfl fun k hk => ?_
      have hkk1 : k ≠ k₁ := Finset.ne_of_mem_erase hk
      unfold cornerShift
      rw [Function.update_of_ne hkk1]
    let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun s => Function.update s k₁ (!s k₁)
        invFun := fun s => Function.update s k₁ (!s k₁)
        left_inv := fun s => by
          ext j; by_cases h' : j = k₁
          · subst h'; simp
          · simp [Function.update_of_ne h']
        right_inv := fun s => by
          ext j; by_cases h' : j = k₁
          · subst h'; simp
          · simp [Function.update_of_ne h'] }
    have hsum1 : ∑ s : Fin d → Bool, paritySign s * liebigLog v (cornerShift u h s) =
        ∑ s : Fin d → Bool, paritySign (e s) * liebigLog v (cornerShift u h (e s)) :=
      (Equiv.sum_comp e fun s => paritySign s * liebigLog v (cornerShift u h s)).symm
    have hsum2 : ∑ s : Fin d → Bool, paritySign (e s) * liebigLog v (cornerShift u h (e s)) =
        -(∑ s : Fin d → Bool, paritySign s * liebigLog v (cornerShift u h s)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      change paritySign (Function.update s k₁ (!s k₁)) *
          liebigLog v (cornerShift u h (Function.update s k₁ (!s k₁))) =
        -(paritySign s * liebigLog v (cornerShift u h s))
      rw [t11_paritySign_update s k₁, hinv s]; ring
    have hsum0 : ∑ s : Fin d → Bool, paritySign s * liebigLog v (cornerShift u h s) = 0 := by
      linarith only [hsum1, hsum2]
    rw [hsum0, mul_zero]
  · -- Diagonal u = v
    unfold parityDiff
    let allT : Fin d → Bool := fun _ => true
    have hallT_val : liebigLog u (cornerShift u h allT) = logistic h := by
      unfold liebigLog cornerShift allT
      simp only [↓reduceIte, add_sub_cancel_left]
      exact Finset.inf'_const Finset.univ_nonempty (logistic h)
    have hother_val : ∀ s : Fin d → Bool, s ≠ allT →
        liebigLog u (cornerShift u h s) = logistic (-h) := by
      intro s hs
      have hex_f : ∃ k : Fin d, s k = false := by
        by_contra hall; push Not at hall
        apply hs; funext k
        cases hk : s k
        · exact absurd hk (hall k)
        · rfl
      obtain ⟨k₀, hk₀⟩ := hex_f
      unfold liebigLog
      apply le_antisymm
      · have hle : (Finset.univ.inf' Finset.univ_nonempty fun k => logistic (cornerShift u h s k - u k)) ≤
            logistic (cornerShift u h s k₀ - u k₀) :=
          Finset.inf'_le (f := fun k => logistic (cornerShift u h s k - u k)) (Finset.mem_univ k₀)
        have hval : cornerShift u h s k₀ - u k₀ = -h := by simp [cornerShift, hk₀]
        rwa [hval] at hle
      · rw [Finset.le_inf'_iff]
        intro k _
        unfold cornerShift
        cases s k
        · simp
        · simp only [↓reduceIte, add_sub_cancel_left]
          exact le_of_lt (t11_logistic_strictMono (by linarith only [hh]))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allT)]
    have hsum_er : ∑ s ∈ Finset.univ.erase allT, paritySign s * liebigLog u (cornerShift u h s) =
        (∑ s ∈ Finset.univ.erase allT, paritySign s) * logistic (-h) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs => by rw [hother_val s (Finset.ne_of_mem_erase hs)]
    have hallT_sign : paritySign allT = 1 := by
      unfold paritySign allT; simp
    have hsum_er_sign : ∑ s ∈ Finset.univ.erase allT, paritySign s = -1 := by
      have htot := t11_sum_paritySign (d := d)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allT), hallT_sign] at htot
      linarith only [htot]
    rw [hallT_sign, one_mul, hallT_val, hsum_er, hsum_er_sign]
    have htanh_eq : logistic h + (-1) * logistic (-h) = Real.tanh (h / 2) := by
      unfold logistic
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hlhs : Real.exp h / (1 + Real.exp h) + (-1) * (Real.exp (-h) / (1 + Real.exp (-h))) =
          (Real.exp h - 1) / (Real.exp h + 1) := by
        rw [Real.exp_neg]
        have he : 0 < Real.exp h := Real.exp_pos h
        field_simp [ne_of_gt he, show 1 + Real.exp h ≠ 0 by positivity,
          show 1 + (Real.exp h)⁻¹ ≠ 0 by positivity]
        ring
      have hrhs : (Real.exp (h / 2) - Real.exp (-(h / 2))) / 2 /
          ((Real.exp (h / 2) + Real.exp (-(h / 2))) / 2) =
          (Real.exp h - 1) / (Real.exp h + 1) := by
        rw [Real.exp_neg]
        have he2 : 0 < Real.exp (h / 2) := Real.exp_pos (h / 2)
        have hsq : Real.exp (h / 2) ^ 2 = Real.exp h := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        field_simp [ne_of_gt he2, show Real.exp (h / 2) + (Real.exp (h / 2))⁻¹ ≠ 0 by positivity,
          show Real.exp h + 1 ≠ 0 by positivity]
        rw [← hsq]; ring
      rw [hlhs, hrhs]
    rw [htanh_eq]; ring

-- Helper: Lebesgue volume of an axis-parallel box of radius r in Fin S → ℝ
private lemma t11_volume_box {S : ℕ} (m : Fin S → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume {y : Fin S → ℝ | ∀ i, |y i - m i| ≤ r} =
      ENNReal.ofReal ((2 * r) ^ S) := by
  have hset : {y : Fin S → ℝ | ∀ i, |y i - m i| ≤ r} =
      Set.pi Set.univ fun i : Fin S => Set.Icc (m i - r) (m i + r) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      abs_le]
    constructor <;> intro h i <;> constructor <;> linarith only [(h i).1, (h i).2]
  rw [hset, MeasureTheory.volume_pi_pi]
  have hterm : ∀ i : Fin S, MeasureTheory.volume (Set.Icc (m i - r) (m i + r)) = ENNReal.ofReal (2 * r) := by
    intro i; rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith only [hr])]

-- Helper: closedBall in Fin S → ℝ equals the axis-parallel box
private lemma t11_closedBall_eq_box {S : ℕ} (c : Fin S → ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    Metric.closedBall c eps = {y : Fin S → ℝ | ∀ i, |y i - c i| ≤ eps} := by
  ext y
  simp only [Metric.mem_closedBall, dist_pi_le_iff heps, Real.dist_eq, Set.mem_ofPred_eq]

-- Helper: sinh t ≥ t for t ≥ 0
private lemma t11_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  let g : ℝ → ℝ := fun x => Real.sinh x - x
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (Real.cosh x - 1) x := fun x _ =>
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      linarith only [Real.one_le_cosh x]
  have hge := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [g, Real.sinh_zero, sub_self] at hge
  linarith only [hge]

-- Part 2: Unconditional matching cube-radius and volume lower bounds Ω(S^{-d/(d-1)})
private lemma t11_part2 (d : ℕ) [NeZero d] (hd : 2 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ k, 0 < a k ∧ a k < b k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : ℕ), 1 ≤ S →
      ∃ (K : Fin S → Fin d → ℝ) (m : Fin S → ℝ),
        (∀ i k, 0 < K i k) ∧ m ∈ liebigHull a b K ∧
        InscribedBox (liebigHull a b K) m
          (fun _ => c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1)))) ∧
        2 * c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) ≤
          (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ)) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [this]
  set L_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin d => Real.log (b k / a k)
  have hL_pos : 0 < L_min := by
    dsimp only [L_min]
    rw [Finset.lt_inf'_iff]
    intro k _
    exact Real.log_pos ((one_lt_div (hab k).1).mpr (hab k).2)
  have hL_le : ∀ k : Fin d, L_min ≤ Real.log (b k / a k) := fun k =>
    Finset.inf'_le (f := fun j : Fin d => Real.log (b j / a j)) (Finset.mem_univ k)
  set c : ℝ := L_min / (16 * (d : ℝ) * (2 : ℝ) ^ d * Real.cosh (L_min / 2))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
    have hch : 0 < Real.cosh (L_min / 2) := Real.cosh_pos _
    positivity
  refine ⟨c, hc_pos, fun S hS => ?_⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  set exp_inv : ℝ := (1 : ℝ) / ((d : ℝ) - 1)
  set S_root : ℝ := (S : ℝ) ^ exp_inv
  have hS_root_ge1 : 1 ≤ S_root := Real.one_le_rpow hS_ge1 (by dsimp only [exp_inv]; positivity)
  set mN : ℕ := Nat.ceil S_root
  have hmN_ge1 : 1 ≤ mN := by
    have : (1 : ℝ) ≤ (mN : ℝ) := le_trans hS_root_ge1 (Nat.le_ceil S_root)
    exact_mod_cast this
  have hmN_le : (mN : ℝ) ≤ 2 * S_root := by
    have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one hS_root_ge1)
    linarith only [hlt, hS_root_ge1]
  have hS_le_pow : S ≤ mN ^ (d - 1) := by
    have h1 : (S : ℝ) ≤ (mN : ℝ) ^ (d - 1) := by
      have h2 : S_root ^ ((d - 1 : ℕ) : ℝ) ≤ (mN : ℝ) ^ ((d - 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow (by positivity) (Nat.le_ceil S_root) (Nat.cast_nonneg _)
      have h3 : S_root ^ ((d - 1 : ℕ) : ℝ) = (S : ℝ) := by
        dsimp only [S_root, exp_inv]
        rw [← Real.rpow_mul (le_of_lt hS_pos)]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ d by omega)]; norm_num
        rw [hcast, one_div_mul_cancel (ne_of_gt hd1_pos), Real.rpow_one]
      rw [h3, Real.rpow_natCast] at h2
      exact h2
    exact_mod_cast h1
  -- Injective placement of S species into Fin (d - 1) → Fin mN
  let eqv := Fintype.equivFin (Fin (d - 1) → Fin mN)
  have hcard_eq : Fintype.card (Fin (d - 1) → Fin mN) = mN ^ (d - 1) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  let idx : Fin S → (Fin (d - 1) → Fin mN) := fun i =>
    eqv.symm ⟨i.val, lt_of_lt_of_le i.isLt (hcard_eq.symm ▸ hS_le_pow)⟩
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have h1 := eqv.symm.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  set h : ℝ := L_min / (3 * (d : ℝ) * (mN : ℝ) + 2)
  have hh_pos : 0 < h := by
    dsimp only [h]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
    have hm_pos : (0 : ℝ) < (mN : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    positivity
  -- Construct log-trait vectors u : Fin S → Fin d → ℝ on constant-sum hyperplane
  let u : Fin S → Fin d → ℝ := fun i k =>
    if hk : k.val < d - 1 then
      Real.log (a k) + h + 3 * h * ((idx i ⟨k.val, hk⟩).val : ℝ)
    else
      Real.log (a k) + L_min - h - 3 * h * ∑ j : Fin (d - 1), ((idx i j).val : ℝ)
  let K : Fin S → Fin d → ℝ := fun i k => Real.exp (u i k)
  have hK_pos : ∀ i k, 0 < K i k := fun i k => Real.exp_pos _
  -- Check every shifted corner exp(cornerShift (u i) h s) lies in resourceBox a b
  have hcorner_mem : ∀ (i : Fin S) (s : Fin d → Bool),
      (fun k => Real.exp (cornerShift (u i) h s k)) ∈ resourceBox a b := by
    intro i s k
    have hak : 0 < a k := (hab k).1
    have hbk : 0 < b k := lt_trans hak (hab k).2
    have hlog_b : Real.log (a k) + L_min ≤ Real.log (b k) := by
      have h1 := hL_le k
      rw [Real.log_div (ne_of_gt hbk) (ne_of_gt hak)] at h1
      linarith only [h1]
    have hlo_hi : Real.log (a k) ≤ u i k - h ∧ u i k + h ≤ Real.log (b k) := by
      dsimp only [u]
      split_ifs with hk
      · have hidx_le : ((idx i ⟨k.val, hk⟩).val : ℝ) ≤ (mN : ℝ) := by
          exact_mod_cast le_of_lt (idx i ⟨k.val, hk⟩).isLt
        have hidx_nn : (0 : ℝ) ≤ ((idx i ⟨k.val, hk⟩).val : ℝ) := Nat.cast_nonneg _
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hbound : (3 * ((idx i ⟨k.val, hk⟩).val : ℝ) + 2) * h ≤ L_min := by
          dsimp only [h]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have : 3 * ((idx i ⟨k.val, hk⟩).val : ℝ) + 2 ≤ 3 * (d : ℝ) * (mN : ℝ) + 2 := by
            nlinarith only [hidx_le, hd_ge1, Nat.cast_nonneg (α := ℝ) mN]
          nlinarith only [this, hL_pos]
        exact ⟨by nlinarith only [hh_pos, hidx_nn], by linarith only [hbound, hlog_b]⟩
      · have hsum_nn : 0 ≤ ∑ j : Fin (d - 1), ((idx i j).val : ℝ) :=
          Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
        have hsum_le : ∑ j : Fin (d - 1), ((idx i j).val : ℝ) ≤ (d : ℝ) * (mN : ℝ) := by
          have h1 : ∑ j : Fin (d - 1), ((idx i j).val : ℝ) ≤ ∑ _j : Fin (d - 1), (mN : ℝ) :=
            Finset.sum_le_sum fun j _ => by exact_mod_cast le_of_lt (idx i j).isLt
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          have hd_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
          nlinarith only [h1, hd_le, Nat.cast_nonneg (α := ℝ) mN]
        have hbound : (3 * (∑ j : Fin (d - 1), ((idx i j).val : ℝ)) + 2) * h ≤ L_min := by
          dsimp only [h]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith only [hsum_le, hL_pos]
        exact ⟨by linarith only [hbound], by nlinarith only [hh_pos, hsum_nn, hlog_b]⟩
    have hmem_log : Real.log (a k) ≤ cornerShift (u i) h s k ∧ cornerShift (u i) h s k ≤ Real.log (b k) := by
      unfold cornerShift
      cases s k <;> simp <;> constructor <;> linarith only [hh_pos, hlo_hi.1, hlo_hi.2]
    exact ⟨by rw [← Real.exp_log hak]; exact Real.exp_le_exp.mpr hmem_log.1,
           by rw [← Real.exp_log hbk]; exact Real.exp_le_exp.mpr hmem_log.2⟩
  -- Key identity: liebig (K j) (fun k => exp (x k)) = liebigLog (u j) x
  have hliebig_exp : ∀ (j : Fin S) (x : Fin d → ℝ),
      liebig (K j) (fun k => Real.exp (x k)) = liebigLog (u j) x := by
    intro j x
    unfold liebig liebigLog
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun k _ => ?_
    unfold monod logistic K
    have hex : Real.exp (x k - u j k) = Real.exp (x k) / Real.exp (u j k) := Real.exp_sub _ _
    rw [hex]
    field_simp [ne_of_gt (Real.exp_pos (u j k)),
      ne_of_gt (add_pos (Real.exp_pos (u j k)) (Real.exp_pos (x k)))]
  -- Separation for distinct species i ≠ j
  have hsep_ij : ∀ i j : Fin S, i ≠ j →
      ∃ k₁ k₂ : Fin d, (u i k₁ - u j k₁) - (u i k₂ - u j k₂) > 2 * h := by
    intro i j hij
    let δ : Fin d → ℝ := fun k => u i k - u j k
    have hsum0 : ∑ k : Fin d, δ k = 0 := by
      let kLast : Fin d := ⟨d - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kLast)]
      have hlast : δ kLast = -(3 * h * ∑ r : Fin (d - 1),
          (((idx i r).val : ℝ) - ((idx j r).val : ℝ))) := by
        dsimp only [δ, u, kLast]
        simp only [lt_irrefl, ↓reduceDIte]
        rw [Finset.sum_sub_distrib]; ring
      have hrest : ∑ k ∈ Finset.univ.erase kLast, δ k =
          3 * h * ∑ r : Fin (d - 1), (((idx i r).val : ℝ) - ((idx j r).val : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k hk => ⟨k.val, by
          have hne : k ≠ kLast := Finset.ne_of_mem_erase hk
          have hval_ne : k.val ≠ d - 1 := fun hv => hne (Fin.ext hv)
          omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r _
          refine ⟨⟨r.val, by omega⟩, Finset.mem_erase.mpr ⟨fun hv => by
            have := congrArg Fin.val hv; dsimp only [kLast] at this; omega, Finset.mem_univ _⟩, rfl⟩
        · intro k hk
          have hne : k ≠ kLast := Finset.ne_of_mem_erase hk
          have hlt : k.val < d - 1 := by
            have hval_ne : k.val ≠ d - 1 := fun hv => hne (Fin.ext hv); omega
          dsimp only [δ, u]
          simp only [hlt, ↓reduceDIte]; ring
      rw [hlast, hrest, neg_add_cancel]
    have hex_ne : ∃ r : Fin (d - 1), idx i r ≠ idx j r := by
      by_contra hall; push Not at hall
      exact hij (hidx_inj (funext hall))
    obtain ⟨r₀, hr₀⟩ := hex_ne
    let k₀ : Fin d := ⟨r₀.val, by omega⟩
    have hδk₀ : |δ k₀| ≥ 3 * h := by
      dsimp only [δ, u, k₀]
      simp only [r₀.isLt, ↓reduceDIte]
      have hdiff_eq : Real.log (a k₀) + h + 3 * h * ((idx i r₀).val : ℝ) -
          (Real.log (a k₀) + h + 3 * h * ((idx j r₀).val : ℝ)) =
          3 * h * (((idx i r₀).val : ℝ) - ((idx j r₀).val : ℝ)) := by ring
      rw [hdiff_eq, abs_mul, abs_of_pos (by linarith only [hh_pos])]
      have hne_val : (idx i r₀).val ≠ (idx j r₀).val := fun hv => hr₀ (Fin.ext hv)
      have hge1 : (1 : ℝ) ≤ |((idx i r₀).val : ℝ) - ((idx j r₀).val : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : ((idx i r₀).val : ℝ) + 1 ≤ ((idx j r₀).val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith only [this])]; linarith only [this]
        · have : ((idx j r₀).val : ℝ) + 1 ≤ ((idx i r₀).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith only [this])]; linarith only [this]
      nlinarith only [hh_pos, hge1]
    rcases le_or_gt 0 (δ k₀) with hge0 | hlt0
    · rw [abs_of_nonneg hge0] at hδk₀
      have hex_neg : ∃ k₂ : Fin d, δ k₂ < 0 := by
        by_contra hall; push Not at hall
        have hpos : 0 < ∑ k : Fin d, δ k :=
          lt_of_lt_of_le (by linarith only [hh_pos, hδk₀])
            (Finset.single_le_sum (fun k _ => hall k) (Finset.mem_univ k₀))
        linarith only [hsum0, hpos]
      obtain ⟨k₂, hk₂⟩ := hex_neg
      exact ⟨k₀, k₂, by linarith only [hh_pos, hδk₀, hk₂]⟩
    · rw [abs_of_neg hlt0] at hδk₀
      have hex_pos : ∃ k₁ : Fin d, 0 < δ k₁ := by
        by_contra hall; push Not at hall
        have hneg : ∑ k : Fin d, δ k < 0 := by
          have hle : ∑ k : Fin d, δ k ≤ δ k₀ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
            have hrest : ∑ k ∈ Finset.univ.erase k₀, δ k ≤ 0 :=
              Finset.sum_nonpos fun k _ => hall k
            linarith only [hrest]
          linarith only [hh_pos, hδk₀, hle]
        linarith only [hsum0, hneg]
      obtain ⟨k₁, hk₁⟩ := hex_pos
      exact ⟨k₁, k₀, by linarith only [hh_pos, hδk₀, hk₁]⟩
  -- Build center m and InscribedBox of radius rad = tanh(h/2) / (2^d * S)
  set rad : ℝ := Real.tanh (h / 2) / ((2 : ℝ) ^ d * (S : ℝ))
  have hrad_pos : 0 < rad := by
    have hth : 0 < Real.tanh (h / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by linarith only [hh_pos])) (Real.cosh_pos _)
    positivity
  -- Uniform average over all S * 2^d corners
  let m : Fin S → ℝ := fun j =>
    (1 / ((S : ℝ) * (2 : ℝ) ^ d)) *
      ∑ i : Fin S, ∑ s : Fin d → Bool, liebigLog (u j) (cornerShift (u i) h s)
  have hbox_rad : ∀ δ : Fin S → ℝ, (∀ i, |δ i| ≤ rad) →
      (fun j => m j + δ j) ∈ liebigHull a b K := by
    intro δ hδ
    let α : Fin S → ℝ := fun i => δ i / rad
    have hα_le1 : ∀ i, |α i| ≤ 1 := fun i => by
      dsimp only [α]; rw [abs_div, abs_of_pos hrad_pos, div_le_one hrad_pos]; exact hδ i
    -- Convex combination over (i, s) : Fin S × (Fin d → Bool)
    let w : Fin S × (Fin d → Bool) → ℝ := fun p =>
      (1 + α p.1 * paritySign p.2) / ((S : ℝ) * (2 : ℝ) ^ d)
    let pt : Fin S × (Fin d → Bool) → Fin S → ℝ := fun p =>
      liebigCurve K (fun k => Real.exp (cornerShift (u p.1) h p.2 k))
    have hw_nn : ∀ p ∈ (Finset.univ : Finset (Fin S × (Fin d → Bool))), 0 ≤ w p := by
      intro p _
      dsimp only [w]
      have hsign : |paritySign p.2| = 1 := by unfold paritySign; simp
      have habs : |α p.1 * paritySign p.2| ≤ 1 := by rw [abs_mul, hsign, mul_one]; exact hα_le1 p.1
      have h1 : 0 ≤ 1 + α p.1 * paritySign p.2 := by linarith only [(abs_le.mp habs).1]
      exact div_nonneg h1 (by positivity)
    have hw_sum : ∑ p ∈ (Finset.univ : Finset (Fin S × (Fin d → Bool))), w p = 1 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin S, ∑ s : Fin d → Bool, w (i, s) = 1 / (S : ℝ) := by
        intro i
        dsimp only [w]
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, t11_sum_paritySign,
          mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        field_simp [ne_of_gt hS_pos, show (2 : ℝ) ^ d ≠ 0 by positivity]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hS_pos]
    have hpt_mem : ∀ p ∈ (Finset.univ : Finset (Fin S × (Fin d → Bool))),
        pt p ∈ liebigCurve K '' resourceBox a b := fun p _ =>
      ⟨fun k => Real.exp (cornerShift (u p.1) h p.2 k), hcorner_mem p.1 p.2, rfl⟩
    have hcomb := convex_convexHull ℝ (liebigCurve K '' resourceBox a b)
      |>.sum_mem hw_nn hw_sum (fun p hp => subset_convexHull ℝ _ (hpt_mem p hp))
    have hcomb_eq : ∑ p ∈ (Finset.univ : Finset (Fin S × (Fin d → Bool))), w p • pt p =
        fun j => m j + δ j := by
      ext j
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      simp only [Pi.smul_apply, smul_eq_mul, pt, liebigCurve, hliebig_exp]
      have hsplit : ∀ i : Fin S,
          ∑ s : Fin d → Bool, w (i, s) * liebigLog (u j) (cornerShift (u i) h s) =
          (1 / ((S : ℝ) * (2 : ℝ) ^ d)) *
            (∑ s : Fin d → Bool, liebigLog (u j) (cornerShift (u i) h s)) +
          (α i / (2 * (S : ℝ))) * parityDiff (u i) (u j) h := by
        intro i
        dsimp only [w, parityDiff]
        have hterm : ∀ s : Fin d → Bool,
            (1 + α i * paritySign s) / ((S : ℝ) * (2 : ℝ) ^ d) *
              liebigLog (u j) (cornerShift (u i) h s) =
            (1 / ((S : ℝ) * (2 : ℝ) ^ d)) * liebigLog (u j) (cornerShift (u i) h s) +
            (α i / (2 * (S : ℝ))) * ((1 / (2 : ℝ) ^ (d - 1)) *
              (paritySign s * liebigLog (u j) (cornerShift (u i) h s))) := by
          intro s
          have hpow : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
            conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          rw [← hpow]
          field_simp [ne_of_gt hS_pos, show (2 : ℝ) ^ (d - 1) ≠ 0 by positivity]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [(t11_part1 d (u j) (u j) h hh_pos).2]
        have hpow : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        dsimp only [α, rad]
        field_simp [ne_of_gt hS_pos, show (2 : ℝ) ^ d ≠ 0 by positivity,
          show (2 : ℝ) ^ (d - 1) ≠ 0 by positivity,
          ne_of_gt (show 0 < Real.tanh (h / 2) by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_pos (Real.sinh_pos_iff.mpr (by linarith only [hh_pos])) (Real.cosh_pos _))]
        linear_combination -δ j * hpow
      · intro i _ hij
        rw [(t11_part1 d (u i) (u j) h hh_pos).1 (hsep_ij i j hij), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    rwa [hcomb_eq] at hcomb
  -- Compare rad ≥ c * S^{-d/(d-1)}
  have hrad_ge : c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) ≤ rad := by
    have hh_le : h / 2 ≤ L_min / 2 := by
      have hden : (1 : ℝ) ≤ 3 * (d : ℝ) * (mN : ℝ) + 2 := by
        have : (0 : ℝ) ≤ 3 * (d : ℝ) * (mN : ℝ) := by positivity
        linarith only [this]
      have h1 : h ≤ L_min := div_le_self (le_of_lt hL_pos) hden
      linarith only [h1]
    have htanh_ge : (h / 2) / Real.cosh (L_min / 2) ≤ Real.tanh (h / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsh : h / 2 ≤ Real.sinh (h / 2) := t11_le_sinh (by linarith only [hh_pos])
      have hch : Real.cosh (h / 2) ≤ Real.cosh (L_min / 2) :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith only [hh_pos]), abs_of_pos (by linarith only [hL_pos])]; exact hh_le)
      calc (h / 2) / Real.cosh (L_min / 2)
          ≤ Real.sinh (h / 2) / Real.cosh (L_min / 2) :=
            div_le_div_of_nonneg_right hsh (le_of_lt (Real.cosh_pos _))
        _ ≤ Real.sinh (h / 2) / Real.cosh (h / 2) :=
            div_le_div_of_nonneg_left (le_of_lt (Real.sinh_pos_iff.mpr (by linarith only [hh_pos])))
              (Real.cosh_pos _) hch
    have hden_le : 3 * (d : ℝ) * (mN : ℝ) + 2 ≤ 8 * (d : ℝ) * S_root := by
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : 3 * (d : ℝ) * (mN : ℝ) ≤ 6 * (d : ℝ) * S_root := by
        have := mul_le_mul_of_nonneg_left hmN_le (by positivity : 0 ≤ 3 * (d : ℝ))
        linarith only [this]
      have h2 : (2 : ℝ) ≤ 2 * (d : ℝ) * S_root := by nlinarith only [hd_ge2, hS_root_ge1]
      linarith only [h1, h2]
    have hh_ge : L_min / (8 * (d : ℝ) * S_root) ≤ h :=
      div_le_div_of_nonneg_left (le_of_lt hL_pos) (by positivity) hden_le
    have hpow_eq : (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) = (S_root * (S : ℝ))⁻¹ := by
      dsimp only [S_root, exp_inv]
      rw [← Real.rpow_add_one (ne_of_gt hS_pos), ← Real.rpow_neg (le_of_lt hS_pos)]
      congr 1
      field_simp [ne_of_gt hd1_pos]
      ring
    rw [hpow_eq]
    dsimp only [c, rad]
    have h1 : L_min / (16 * (d : ℝ) * S_root * Real.cosh (L_min / 2)) ≤ Real.tanh (h / 2) := by
      calc L_min / (16 * (d : ℝ) * S_root * Real.cosh (L_min / 2))
          = (L_min / (8 * (d : ℝ) * S_root) / 2) / Real.cosh (L_min / 2) := by ring
        _ ≤ (h / 2) / Real.cosh (L_min / 2) :=
            div_le_div_of_nonneg_right (by linarith only [hh_ge]) (le_of_lt (Real.cosh_pos _))
        _ ≤ Real.tanh (h / 2) := htanh_ge
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ d * (S : ℝ))
    have hlhs : L_min / (16 * (d : ℝ) * (2 : ℝ) ^ d * Real.cosh (L_min / 2)) * (S_root * (S : ℝ))⁻¹ =
        L_min / (16 * (d : ℝ) * S_root * Real.cosh (L_min / 2)) / ((2 : ℝ) ^ d * (S : ℝ)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
      have hSr_pos : 0 < S_root := by positivity
      field_simp [ne_of_gt hd_pos, ne_of_gt hSr_pos, ne_of_gt hS_pos,
        ne_of_gt (Real.cosh_pos (L_min / 2)), show (2 : ℝ) ^ d ≠ 0 by positivity]
    linarith only [h2, hlhs]
  have hm_mem : m ∈ liebigHull a b K := by
    have h0 := hbox_rad (fun _ => 0) (fun _ => by simp [le_of_lt hrad_pos])
    simpa using h0
  have hinsc : InscribedBox (liebigHull a b K) m
      (fun _ => c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1)))) := fun u hu =>
    hbox_rad u fun i => le_trans (hu i) hrad_ge
  -- Volume lower bound: (2 * rad)^S ≤ liebigVol a b K
  have hvol_lb : 2 * c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) ≤
      (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ)) := by
    set R0 : ℝ := c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1)))
    have hR0_pos : 0 < R0 := mul_pos hc_pos (Real.rpow_pos_of_pos hS_pos _)
    have hsub_box : {y : Fin S → ℝ | ∀ i, |y i - m i| ≤ R0} ⊆ liebigHull a b K := by
      intro y hy
      have heq : y = fun i => m i + (y i - m i) := by ext i; ring
      rw [heq]; exact hinsc (fun i => y i - m i) hy
    have hhull_bdd : liebigHull a b K ⊆ Set.pi Set.univ fun _ : Fin S => Set.Icc (0 : ℝ) 1 := by
      refine convexHull_min ?_ (convex_pi fun _ _ => convex_Icc 0 1)
      rintro _ ⟨r, hr, rfl⟩ i _
      unfold liebigCurve liebig
      refine ⟨?_, ?_⟩
      · rw [Finset.le_inf'_iff]; intro k _
        unfold monod
        have hrk : 0 < r k := lt_of_lt_of_le (hab k).1 (hr k).1
        have hKk : 0 < K i k := hK_pos i k
        positivity
      · let k₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
        refine le_trans (Finset.inf'_le (f := fun k => monod (K i k) (r k)) (Finset.mem_univ k₀)) ?_
        unfold monod
        have hrk : 0 < r k₀ := lt_of_lt_of_le (hab k₀).1 (hr k₀).1
        have hKk : 0 < K i k₀ := hK_pos i k₀
        rw [div_le_one (by positivity)]; linarith only [hKk]
    have hvol_fin : MeasureTheory.volume (liebigHull a b K) ≠ ⊤ := by
      have h1 : MeasureTheory.volume (liebigHull a b K) ≤
          MeasureTheory.volume (Set.pi Set.univ fun _ : Fin S => Set.Icc (0 : ℝ) 1) :=
        MeasureTheory.measure_mono hhull_bdd
      have h2 : MeasureTheory.volume (Set.pi Set.univ fun _ : Fin S => Set.Icc (0 : ℝ) 1) < ⊤ := by
        rw [MeasureTheory.volume_pi_pi]
        simp [Real.volume_Icc]
      exact ne_of_lt (lt_of_le_of_lt h1 h2)
    have hmono : ENNReal.ofReal ((2 * R0) ^ S) ≤ MeasureTheory.volume (liebigHull a b K) := by
      rw [← t11_volume_box m (le_of_lt hR0_pos)]
      exact MeasureTheory.measure_mono hsub_box
    have hvol_ge : (2 * R0) ^ S ≤ liebigVol a b K := by
      unfold liebigVol
      have h1 := ENNReal.toReal_mono hvol_fin hmono
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hrpow := Real.rpow_le_rpow (by positivity) hvol_ge (by positivity : 0 ≤ (1 : ℝ) / (S : ℝ))
    have hsimp : ((2 * R0) ^ S) ^ ((1 : ℝ) / (S : ℝ)) = 2 * R0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hS_pos),
        Real.rpow_one]
    rw [hsimp] at hrpow
    have heq : 2 * c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) = 2 * R0 := by dsimp only [R0]; ring
    rw [heq]; exact hrpow
  exact ⟨K, m, hK_pos, hm_mem, hinsc, hvol_lb⟩

-- Part 3: Covering-number-to-volume and inscribed-cube upper-bound transfer
private lemma t11_part3 (d : ℕ) [NeZero d] (hd : 2 ≤ d) (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (S : ℕ), 1 ≤ S →
      ∀ (a b : Fin d → ℝ) (K : Fin S → Fin d → ℝ)
        (N : ℕ) (centers : Fin N → Fin S → ℝ) (eps : ℝ),
        (∀ k, 0 < a k ∧ a k < b k) → 0 < eps →
        liebigHull a b K ⊆ ⋃ q : Fin N, Metric.closedBall (centers q) eps →
        let r : ℕ := Nat.log 2 S / (d - 1)
        (N : ℝ) ≤ Real.exp (C₁ * (2 : ℝ) ^ ((d - 1) * r)) →
        eps ≤ C₂ * (2 : ℝ) ^ (-(d : ℤ) * (r : ℤ)) →
        (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ)) ≤
          C₃ * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) ∧
        ∀ (m : Fin S → ℝ) (rad : ℝ), 0 ≤ rad →
          InscribedBox (liebigHull a b K) m (fun _ => rad) →
          rad ≤ (1 / 2 : ℝ) * C₃ * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [this]
  set C₃ : ℝ := 2 * C₂ * Real.exp C₁ * (2 : ℝ) ^ d
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₃, hC₃_pos, fun S hS a b K N centers eps _ heps hcov hN_le heps_le => ?_⟩
  set r : ℕ := Nat.log 2 S / (d - 1)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  -- Volume upper bound from union of N closedBalls of radius eps
  have hvol_le : liebigVol a b K ≤ (N : ℝ) * (2 * eps) ^ S := by
    have h1 : MeasureTheory.volume (liebigHull a b K) ≤
        ∑ q : Fin N, MeasureTheory.volume (Metric.closedBall (centers q) eps) := by
      refine le_trans (MeasureTheory.measure_mono hcov) ?_
      exact MeasureTheory.measure_iUnion_fintype_le _ _
    have hball : ∀ q : Fin N,
        MeasureTheory.volume (Metric.closedBall (centers q) eps) = ENNReal.ofReal ((2 * eps) ^ S) := by
      intro q
      rw [t11_closedBall_eq_box (centers q) (le_of_lt heps), t11_volume_box (centers q) (le_of_lt heps)]
    simp_rw [hball, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hrhs_eq : (N : ENNReal) * ENNReal.ofReal ((2 * eps) ^ S) =
        ENNReal.ofReal ((N : ℝ) * (2 * eps) ^ S) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    rw [hrhs_eq] at h1
    unfold liebigVol
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  -- Key integer inequalities for r = Nat.log 2 S / (d - 1)
  have hmul_le_log : (d - 1) * r ≤ Nat.log 2 S := Nat.mul_div_le (Nat.log 2 S) (d - 1)
  have hpow_le_S : (2 : ℝ) ^ ((d - 1) * r) ≤ (S : ℝ) := by
    have hnat : 2 ^ ((d - 1) * r) ≤ S :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hmul_le_log)
        (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast hnat
  have hS_lt_pow : (S : ℝ) < (2 : ℝ) ^ ((d - 1) * (r + 1)) := by
    have hlog_lt : Nat.log 2 S + 1 ≤ (d - 1) * (r + 1) := by
      have hdiv := Nat.lt_mul_div_succ (Nat.log 2 S) (show 0 < d - 1 by omega)
      dsimp only [r]; omega
    have hnat : S < 2 ^ ((d - 1) * (r + 1)) :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) S)
        (Nat.pow_le_pow_right (by norm_num) hlog_lt)
    exact_mod_cast hnat
  have hN_exp : (N : ℝ) ≤ Real.exp (C₁ * (S : ℝ)) :=
    le_trans hN_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le_S (le_of_lt hC₁)))
  -- Bound (2 : ℝ) ^ (-(d : ℤ) * (r : ℤ)) ≤ 2^d * S^{-d/(d-1)}
  have h2pow_le : (2 : ℝ) ^ (-(d : ℤ) * (r : ℤ)) ≤ (2 : ℝ) ^ d * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) := by
    have h2r1 : (S : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (r + 1) := by
      have h1 : (S : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          ((2 : ℝ) ^ ((d - 1) * (r + 1))) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
        Real.rpow_le_rpow (le_of_lt hS_pos) (le_of_lt hS_lt_pow) (by positivity)
      have h2 : ((2 : ℝ) ^ ((d - 1) * (r + 1))) ^ ((1 : ℝ) / ((d : ℝ) - 1)) = (2 : ℝ) ^ (r + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hcast : (((d - 1) * (r + 1) : ℕ) : ℝ) * (1 / ((d : ℝ) - 1)) = ((r + 1 : ℕ) : ℝ) := by
          have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ d by omega)]; norm_num
          rw [Nat.cast_mul, hsub]
          field_simp [ne_of_gt hd1_pos]
        rw [hcast, Real.rpow_natCast]
      rwa [h2] at h1
    have hpow_d : ((S : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ d ≤ ((2 : ℝ) ^ (r + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) h2r1 d
    have hlhs_d : ((S : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ d = (S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hS_pos)]; congr 1; ring
    have hrhs_d : ((2 : ℝ) ^ (r + 1)) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ (d * r) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hlhs_d, hrhs_d] at hpow_d
    have hz_eq : (2 : ℝ) ^ (-(d : ℤ) * (r : ℤ)) = ((2 : ℝ) ^ (d * r))⁻¹ := by
      rw [show -(d : ℤ) * (r : ℤ) = -((d * r : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [hz_eq, Real.rpow_neg (le_of_lt hS_pos)]
    have hinv : ((2 : ℝ) ^ (d * r))⁻¹ ≤ (2 : ℝ) ^ d * ((S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (d * r) := hpow_d
      have hposS : 0 < (S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := Real.rpow_pos_of_pos hS_pos _
      calc (1 : ℝ) = ((S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))⁻¹ * (S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) :=
            (inv_mul_cancel₀ (ne_of_gt hposS)).symm
        _ ≤ ((S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))⁻¹ * ((2 : ℝ) ^ d * (2 : ℝ) ^ (d * r)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ d * ((S : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))⁻¹ * (2 : ℝ) ^ (d * r) := by ring
    exact hinv
  have hmain_vol : (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ)) ≤
      C₃ * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) := by
    have hvol_nn : 0 ≤ liebigVol a b K := ENNReal.toReal_nonneg
    have h1 : (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ)) ≤
        ((N : ℝ) * (2 * eps) ^ S) ^ ((1 : ℝ) / (S : ℝ)) :=
      Real.rpow_le_rpow hvol_nn hvol_le (by positivity)
    have h2 : ((N : ℝ) * (2 * eps) ^ S) ^ ((1 : ℝ) / (S : ℝ)) =
        (N : ℝ) ^ ((1 : ℝ) / (S : ℝ)) * (2 * eps) := by
      rw [Real.mul_rpow (Nat.cast_nonneg N) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hS_pos), Real.rpow_one]
    have h3 : (N : ℝ) ^ ((1 : ℝ) / (S : ℝ)) ≤ Real.exp C₁ := by
      calc (N : ℝ) ^ ((1 : ℝ) / (S : ℝ))
          ≤ (Real.exp (C₁ * (S : ℝ))) ^ ((1 : ℝ) / (S : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_exp (by positivity)
        _ = Real.exp (C₁ * (S : ℝ) * ((1 : ℝ) / (S : ℝ))) := (Real.exp_mul _ _).symm
        _ = Real.exp C₁ := by congr 1; field_simp [ne_of_gt hS_pos]
    have h4 : 2 * eps ≤ 2 * C₂ * (2 : ℝ) ^ d * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) := by
      have h4a := le_trans heps_le (mul_le_mul_of_nonneg_left h2pow_le (le_of_lt hC₂))
      linarith only [h4a]
    calc (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ))
        ≤ (N : ℝ) ^ ((1 : ℝ) / (S : ℝ)) * (2 * eps) := h2 ▸ h1
      _ ≤ Real.exp C₁ * (2 * C₂ * (2 : ℝ) ^ d * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1)))) :=
          mul_le_mul h3 h4 (by positivity) (le_of_lt (Real.exp_pos C₁))
      _ = C₃ * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) := by dsimp only [C₃]; ring
  refine ⟨hmain_vol, fun m rad hrad hinsc => ?_⟩
  have hsub_box : {y : Fin S → ℝ | ∀ i, |y i - m i| ≤ rad} ⊆ liebigHull a b K := by
    intro y hy
    have heq : y = fun i => m i + (y i - m i) := by ext i; ring
    rw [heq]; exact hinsc (fun i => y i - m i) hy
  have hvol_fin : MeasureTheory.volume (liebigHull a b K) ≠ ⊤ := by
    have h1 : MeasureTheory.volume (liebigHull a b K) ≤
        ∑ q : Fin N, MeasureTheory.volume (Metric.closedBall (centers q) eps) :=
      le_trans (MeasureTheory.measure_mono hcov) (MeasureTheory.measure_iUnion_fintype_le _ _)
    have hfin : ∑ q : Fin N, MeasureTheory.volume (Metric.closedBall (centers q) eps) < ⊤ := by
      refine ENNReal.sum_lt_top.mpr fun q _ => ?_
      rw [t11_closedBall_eq_box (centers q) (le_of_lt heps), t11_volume_box (centers q) (le_of_lt heps)]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt h1 hfin)
  have hmono : ENNReal.ofReal ((2 * rad) ^ S) ≤ MeasureTheory.volume (liebigHull a b K) := by
    rw [← t11_volume_box m hrad]
    exact MeasureTheory.measure_mono hsub_box
  have hvol_ge : (2 * rad) ^ S ≤ liebigVol a b K := by
    unfold liebigVol
    have h1 := ENNReal.toReal_mono hvol_fin hmono
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hrpow := Real.rpow_le_rpow (by positivity) hvol_ge (by positivity : 0 ≤ (1 : ℝ) / (S : ℝ))
  have hsimp : ((2 * rad) ^ S) ^ ((1 : ℝ) / (S : ℝ)) = 2 * rad := by
    rcases eq_or_lt_of_le hrad with rfl | hrad_pos
    · rw [mul_zero, zero_pow (by omega), Real.zero_rpow (ne_of_gt (by positivity : 0 < (1 : ℝ) / (S : ℝ)))]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hS_pos),
        Real.rpow_one]
  rw [hsimp] at hrpow
  linarith only [hrpow, hmain_vol]

theorem t11_liebig_zero_log_loss_power_law :
    (∀ (d : ℕ) [NeZero d] (u v : Fin d → ℝ) (h : ℝ), 0 < h →
      ((∃ k₁ k₂ : Fin d, (u k₁ - v k₁) - (u k₂ - v k₂) > 2 * h) →
        parityDiff u v h = 0) ∧
      parityDiff u u h = Real.tanh (h / 2) / (2 : ℝ) ^ (d - 1)) ∧
    (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (a b : Fin d → ℝ), (∀ k, 0 < a k ∧ a k < b k) →
      ∃ c : ℝ, 0 < c ∧ ∀ (S : ℕ), 1 ≤ S →
        ∃ (K : Fin S → Fin d → ℝ) (m : Fin S → ℝ),
          (∀ i k, 0 < K i k) ∧ m ∈ liebigHull a b K ∧
          InscribedBox (liebigHull a b K) m
            (fun _ => c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1)))) ∧
          2 * c * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) ≤
            (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ))) ∧
    (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (C₁ C₂ : ℝ), 0 < C₁ → 0 < C₂ →
      ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (S : ℕ), 1 ≤ S →
        ∀ (a b : Fin d → ℝ) (K : Fin S → Fin d → ℝ)
          (N : ℕ) (centers : Fin N → Fin S → ℝ) (eps : ℝ),
          (∀ k, 0 < a k ∧ a k < b k) → 0 < eps →
          liebigHull a b K ⊆ ⋃ q : Fin N, Metric.closedBall (centers q) eps →
          let r : ℕ := Nat.log 2 S / (d - 1)
          (N : ℝ) ≤ Real.exp (C₁ * (2 : ℝ) ^ ((d - 1) * r)) →
          eps ≤ C₂ * (2 : ℝ) ^ (-(d : ℤ) * (r : ℤ)) →
          (liebigVol a b K) ^ ((1 : ℝ) / (S : ℝ)) ≤
            C₃ * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1))) ∧
          ∀ (m : Fin S → ℝ) (rad : ℝ), 0 ≤ rad →
            InscribedBox (liebigHull a b K) m (fun _ => rad) →
            rad ≤ (1 / 2 : ℝ) * C₃ * (S : ℝ) ^ (-((d : ℝ) / ((d : ℝ) - 1)))) :=
  ⟨t11_part1, t11_part2, t11_part3⟩

end PlanktonZolotarev
