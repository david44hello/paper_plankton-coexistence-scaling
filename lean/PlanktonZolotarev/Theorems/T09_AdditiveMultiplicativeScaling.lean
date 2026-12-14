-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace PlanktonZolotarev

/-!
# Proof of T09 — Multi-Resource Additive and Multiplicative Regime Separation
-/

-- Part 1: Finite-subspace oscillation cube cap
private lemma t09_part1 {X : Type} (mathcalR : Set X) (S : ℕ) (_hS : 1 ≤ S)
    (f : Fin S → X → ℝ) (V : Submodule ℝ (X → ℝ))
    (hfin : FiniteDimensional ℝ V) (h1V : (fun _ => (1 : ℝ)) ∈ V)
    (hrank : Module.finrank ℝ V ≤ S) (ε : ℝ) (_hε : 0 ≤ ε)
    (happrox : ∀ i, ∃ g ∈ V, ∀ x ∈ mathcalR, |f i x - g x| ≤ ε)
    (m : Fin S → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hinsc : InscribedBox (convexHull ℝ ((fun x i => f i x) '' mathcalR)) m (fun _ => r)) :
    r ≤ ε := by
  classical
  -- Choose g i ∈ V approximating f i within ε on mathcalR
  choose g hgV hgappr using happrox
  -- Consider the quotient V / (ℝ ∙ 1); its finrank is ≤ S - 1 < S
  let oneV : V := ⟨fun _ => (1 : ℝ), h1V⟩
  let W : Submodule ℝ V := Submodule.span ℝ {oneV}
  let toV : (Fin S → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => ∑ i : Fin S, c i • (⟨g i, hgV i⟩ : V)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let qmap : (Fin S → ℝ) →ₗ[ℝ] (V ⧸ W) := (Submodule.mkQ W).comp toV
  have hrank_lt : Module.finrank ℝ (V ⧸ W) < Module.finrank ℝ (Fin S → ℝ) := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    have hW_pos : 1 ≤ Module.finrank ℝ W := by
      by_cases hone0 : oneV = 0
      · -- If 1 = 0 in X → ℝ, then X is empty, so convexHull is empty, contradicting hinsc
        exfalso
        have hm_mem : m ∈ convexHull ℝ ((fun x i => f i x) '' mathcalR) := by
          have := hinsc (fun _ => 0) (fun _ => by simp [hr]); simpa using this
        have hempty : mathcalR = ∅ := by
          ext x; simp only [Set.mem_empty_iff_false, iff_false]
          intro _
          have := congrFun (congrArg Subtype.val hone0) x
          norm_num at this
        rw [hempty, Set.image_empty, convexHull_empty] at hm_mem
        exact hm_mem
      · rw [finrank_span_singleton hone0]
    have hfinS : Module.finrank ℝ (Fin S → ℝ) = S := by simp
    rw [hfinS]
    omega
  have hker_nontriv : ∃ c : Fin S → ℝ, c ≠ 0 ∧ qmap c = 0 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective qmap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      exact hall c hc0 hc
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_ne, hqc⟩ := hker_nontriv
  have hmemW : (∑ i : Fin S, c i • (⟨g i, hgV i⟩ : V)) ∈ W :=
    (Submodule.Quotient.mk_eq_zero W).mp hqc
  rw [Submodule.mem_span_singleton] at hmemW
  obtain ⟨c₀, hc₀⟩ := hmemW
  have hlin_g : ∀ x : X, ∑ i : Fin S, c i * g i x = c₀ := by
    intro x
    have hval := congrFun (congrArg Subtype.val hc₀) x
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, oneV, mul_one] at hval
    exact hval.symm
  set N1 : ℝ := ∑ i : Fin S, |c i|
  have hN1_pos : 0 < N1 := by
    have hex : ∃ i₀ : Fin S, c i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ i₀))
  -- For every y in convexHull, |∑ c_i y_i - c₀| ≤ N1 * ε
  have hhull_bound : ∀ y ∈ convexHull ℝ ((fun x i => f i x) '' mathcalR),
      |∑ i : Fin S, c i * y i - c₀| ≤ N1 * ε := by
    intro y hy
    let S_good : Set (Fin S → ℝ) := {y | |∑ i : Fin S, c i * y i - c₀| ≤ N1 * ε}
    have hS_conv : Convex ℝ S_good := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change |∑ i : Fin S, c i * y₁ i - c₀| ≤ N1 * ε at hy₁
      change |∑ i : Fin S, c i * y₂ i - c₀| ≤ N1 * ε at hy₂
      change |∑ i : Fin S, c i * (a • y₁ + b • y₂) i - c₀| ≤ N1 * ε
      have hrew : ∑ i : Fin S, c i * (a • y₁ + b • y₂) i - c₀ =
          a * (∑ i : Fin S, c i * y₁ i - c₀) + b * (∑ i : Fin S, c i * y₂ i - c₀) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin S, c i * (a * y₁ i) = a * ∑ i : Fin S, c i * y₁ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i : Fin S, c i * (b * y₂ i) = b * ∑ i : Fin S, c i * y₂ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2]; linear_combination c₀ * hab
      rw [hrew]
      have htri := abs_add_le (a * (∑ i : Fin S, c i * y₁ i - c₀)) (b * (∑ i : Fin S, c i * y₂ i - c₀))
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
      have h1 := mul_le_mul_of_nonneg_left hy₁ ha
      have h2 := mul_le_mul_of_nonneg_left hy₂ hb
      have hab_mul : a * (N1 * ε) + b * (N1 * ε) = N1 * ε := by linear_combination (N1 * ε) * hab
      linarith only [htri, h1, h2, hab_mul]
    have hsub : ((fun x i => f i x) '' mathcalR) ⊆ S_good := by
      rintro _ ⟨x, hx, rfl⟩
      change |∑ i : Fin S, c i * f i x - c₀| ≤ N1 * ε
      rw [← hlin_g x, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin S, (c i * f i x - c i * g i x)|
          ≤ ∑ i : Fin S, |c i * f i x - c i * g i x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin S, |c i| * |f i x - g i x| := by
            refine Finset.sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul]
        _ ≤ ∑ i : Fin S, |c i| * ε :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgappr i x hx) (abs_nonneg _)
        _ = N1 * ε := by rw [← Finset.sum_mul]
    exact convexHull_min hsub hS_conv hy
  -- Evaluate on opposite corners m ± u with u i = if 0 ≤ c i then r else -r
  let u : Fin S → ℝ := fun i => if 0 ≤ c i then r else -r
  have hu_le : ∀ i, |u i| ≤ r := fun i => by
    dsimp only [u]; split_ifs <;> simp [abs_of_nonneg hr]
  have hp := hhull_bound (fun i => m i + u i) (hinsc u hu_le)
  have hm := hhull_bound (fun i => m i + (-u i)) (hinsc (fun i => -u i) fun i => by rw [abs_neg]; exact hu_le i)
  have hdiff_eq : (∑ i : Fin S, c i * (m i + u i) - c₀) -
      (∑ i : Fin S, c i * (m i + -u i) - c₀) = 2 * N1 * r := by
    have h1 : (∑ i : Fin S, c i * (m i + u i) - c₀) -
        (∑ i : Fin S, c i * (m i + -u i) - c₀) = ∑ i : Fin S, 2 * (c i * u i) := by
      have hsub : (∑ i : Fin S, c i * (m i + u i)) - ∑ i : Fin S, c i * (m i + -u i) =
          ∑ i : Fin S, (c i * (m i + u i) - c i * (m i + -u i)) :=
        (Finset.sum_sub_distrib _ _).symm
      linarith only [hsub, show ∑ i : Fin S, (c i * (m i + u i) - c i * (m i + -u i)) =
        ∑ i : Fin S, 2 * (c i * u i) from Finset.sum_congr rfl fun i _ => by ring]
    rw [h1, ← Finset.mul_sum]
    have h2 : ∑ i : Fin S, c i * u i = N1 * r := by
      dsimp only [N1, u]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hci
      · rw [abs_of_nonneg hci]
      · rw [abs_of_neg (not_le.mp hci)]; ring
    rw [h2]; ring
  have h2Nr : 2 * N1 * r ≤ 2 * N1 * ε := by
    have hb1 := abs_le.mp hp
    have hb2 := abs_le.mp hm
    linarith only [hdiff_eq, hb1.2, hb2.1]
  nlinarith only [h2Nr, hN1_pos]

-- Part 2: Additive specialist-guild product reduction
private lemma t09_part2 (d S : ℕ) (a b : Fin d → ℝ) (guild : Fin S → Fin d) (K : Fin S → ℝ) (r : ℝ)
    (_hab : ∀ k, 0 < a k ∧ a k < b k) (_hK : ∀ i, 0 < K i) (_hr : 0 ≤ r)
    (hguild : ∀ k : Fin d, ∃ m_k : {i : Fin S // guild i = k} → ℝ,
      ∀ u : {i : Fin S // guild i = k} → ℝ, (∀ i, |u i| ≤ r) →
        (fun i => m_k i + u i) ∈
          convexHull ℝ ((fun x (i : {i : Fin S // guild i = k}) => monod (K i.val) x) ''
            Set.Icc (a k) (b k))) :
    ∃ m : Fin S → ℝ,
      InscribedBox
        (convexHull ℝ ((fun x i => additiveMonod
          (fun k => if guild i = k then (1 : ℝ) else 0) (fun _ => K i) x) ''
          resourceBox a b))
        m (fun _ => r) := by
  classical
  choose mk hmk using hguild
  refine ⟨fun i => mk (guild i) ⟨i, rfl⟩, fun u hu => ?_⟩
  -- For each guild k, express mk k + u|_k as a finite convex combination of points in [a k, b k]
  have hrep : ∀ k : Fin d, ∃ (s : Finset ℝ) (w : ℝ → ℝ),
      (∀ x ∈ s, x ∈ Set.Icc (a k) (b k)) ∧
      (∀ x ∈ s, 0 ≤ w x) ∧
      (∑ x ∈ s, w x = 1) ∧
      (∀ i : {i : Fin S // guild i = k},
        ∑ x ∈ s, w x * monod (K i.val) x = mk k i + u i.val) := by
    intro k
    have hmem := hmk k (fun i => u i.val) (fun i => hu i.val)
    rw [convexHull_eq] at hmem
    obtain ⟨ι, t, w, z, hw0, hw1, hz, hcomb⟩ := hmem
    have hz_ex : ∀ j ∈ t, ∃ x ∈ Set.Icc (a k) (b k),
        (fun i : {i : Fin S // guild i = k} => monod (K i.val) x) = z j := fun j hj => hz j hj
    choose xval hxmem hzeq using hz_ex
    let xof : ι → ℝ := fun j => if hj : j ∈ t then xval j hj else a k
    let s : Finset ℝ := t.image xof
    let W : ℝ → ℝ := fun x => ∑ j ∈ t.filter (fun j => xof j = x), w j
    refine ⟨s, W, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [xof]; simp only [hj, ↓reduceDIte]; exact hxmem j hj
    · intro x _
      exact Finset.sum_nonneg fun j hj => hw0 j (Finset.mem_filter.mp hj).1
    · dsimp only [W, s]
      rw [Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem xof hj)]
      exact hw1
    · intro i
      have hcoord := congrFun hcomb i
      simp only [Finset.centerMass, hw1, inv_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, one_mul] at hcoord
      rw [← hcoord]
      dsimp only [W, s]
      have hrew : ∑ j ∈ t, w j * z j i = ∑ j ∈ t, w j * monod (K i.val) (xof j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only [xof]; simp only [hj, ↓reduceDIte, ← hzeq j hj]
      rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := xof)
        (fun j hj => Finset.mem_image_of_mem xof hj)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
  choose s w hs_mem hw_nn hw_sum hw_val using hrep
  -- Product convex combination on Fintype.piFinset s ⊆ resourceBox a b
  let Sprod : Finset (Fin d → ℝ) := Fintype.piFinset s
  let Wprod : (Fin d → ℝ) → ℝ := fun x => ∏ k : Fin d, w k (x k)
  have hW_nn : ∀ x ∈ Sprod, 0 ≤ Wprod x := fun x hx =>
    Finset.prod_nonneg fun k _ => hw_nn k (x k) ((Fintype.mem_piFinset.mp hx) k)
  have hW_sum : ∑ x ∈ Sprod, Wprod x = 1 := by
    dsimp only [Sprod, Wprod]
    rw [← Finset.prod_univ_sum s w]
    exact Finset.prod_eq_one fun k _ => hw_sum k
  have hpt_mem : ∀ x ∈ Sprod,
      (fun i => additiveMonod (fun k => if guild i = k then (1 : ℝ) else 0) (fun _ => K i) x) ∈
        (fun x i => additiveMonod (fun k => if guild i = k then (1 : ℝ) else 0) (fun _ => K i) x) ''
          resourceBox a b := fun x hx =>
    ⟨x, fun k => hs_mem k (x k) ((Fintype.mem_piFinset.mp hx) k), rfl⟩
  have hcomb := (convex_convexHull ℝ _).sum_mem hW_nn hW_sum
    (fun x hx => subset_convexHull ℝ _ (hpt_mem x hx))
  have hcomb_eq : ∑ x ∈ Sprod, Wprod x •
      (fun i => additiveMonod (fun k => if guild i = k then (1 : ℝ) else 0) (fun _ => K i) x) =
      fun i => mk (guild i) ⟨i, rfl⟩ + u i := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hadd_eq : ∀ x : Fin d → ℝ,
        additiveMonod (fun k => if guild i = k then (1 : ℝ) else 0) (fun _ => K i) x =
          monod (K i) (x (guild i)) := fun x => by
      unfold additiveMonod
      rw [Finset.sum_eq_single (guild i)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ (guild i)) h
    simp_rw [hadd_eq]
    have hprod_eval : ∑ x ∈ Sprod, Wprod x * monod (K i) (x (guild i)) =
        ∏ k : Fin d, ∑ y ∈ s k, w k y * (if k = guild i then monod (K i) y else 1) := by
      dsimp only [Sprod, Wprod]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single (guild i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ (guild i)) h
    rw [hprod_eval, Finset.prod_eq_single (guild i)]
    · simp only [↓reduceIte]
      exact hw_val (guild i) ⟨i, rfl⟩
    · intro k _ hk; simp [hk, hw_sum k]
    · intro h; exact absurd (Finset.mem_univ (guild i)) h
  rwa [hcomb_eq] at hcomb

-- Helper: suppEval linearity and tensorFinsupp factorization
private lemma t09_suppEval_add {α : Type*} (μ ν : α →₀ ℝ) (g : α → ℝ) :
    suppEval (μ + ν) g = suppEval μ g + suppEval ν g := by
  unfold suppEval
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma t09_suppEval_sub {α : Type*} (μ ν : α →₀ ℝ) (g : α → ℝ) :
    suppEval (μ - ν) g = suppEval μ g - suppEval ν g := by
  unfold suppEval
  exact Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)

private lemma t09_suppEval_smul {α : Type*} (c : ℝ) (μ : α →₀ ℝ) (g : α → ℝ) :
    suppEval (c • μ) g = c * suppEval μ g := by
  unfold suppEval
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc]
  rw [← Finsupp.mul_sum]

private lemma t09_suppEval_finset_sum {α ι : Type*} (s : Finset ι) (μ : ι → (α →₀ ℝ)) (g : α → ℝ) :
    suppEval (∑ i ∈ s, μ i) g = ∑ i ∈ s, suppEval (μ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [suppEval]
  | insert a t ha ih => rw [Finset.sum_insert ha, t09_suppEval_add, ih, Finset.sum_insert ha]

private lemma t09_suppEval_tensor {d : ℕ} (μ : Fin d → (ℝ →₀ ℝ)) (h : Fin d → ℝ → ℝ) :
    suppEval (tensorFinsupp μ) (fun r => ∏ k : Fin d, h k (r k)) =
      ∏ k : Fin d, suppEval (μ k) (h k) := by
  have hsub : (tensorFinsupp μ).support ⊆ Fintype.piFinset fun k => (μ k).support :=
    Finsupp.support_onFinset_subset
  unfold suppEval
  rw [Finsupp.sum_of_support_subset (tensorFinsupp μ) hsub
    (fun r w => w * ∏ k : Fin d, h k (r k)) (fun _ _ => zero_mul _)]
  have happly : ∀ r, tensorFinsupp μ r = ∏ k : Fin d, μ k (r k) := fun r =>
    Finsupp.onFinset_apply
  simp_rw [happly, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun k => (μ k).support) (fun k x => μ k x * h k x)]
  rfl

-- Part 3: Multiplicative downward-closed telescoping biorthogonality and cube realization
private lemma t09_part3 (d : ℕ) [NeZero d] (a b : Fin d → ℝ)
    (f : Fin d → ℕ → ℝ → ℝ) (lam : Fin d → ℕ → ℕ → (ℝ →₀ ℝ))
    (_hab : ∀ k, 0 < a k ∧ a k < b k)
    (hlam : ∀ k n i, i ≤ n →
      (∀ x ∈ (lam k n i).support, x ∈ Set.Icc (a k) (b k)) ∧
      suppEval (lam k n i) (fun _ => 1) = 0 ∧
      ∀ j ≤ n, suppEval (lam k n i) (f k j) = if i = j then 1 else 0)
    (Λ : Finset (Fin d → ℕ)) (hΛ_ne : Λ.Nonempty)
    (hΛ_down : ∀ x ∈ Λ, ∀ y : Fin d → ℕ, (∀ k, y k ≤ x k) → y ∈ Λ) :
    let telesc : (Fin d → ℕ) → ((Fin d → ℝ) →₀ ℝ) := fun i =>
      ∑ n ∈ Λ.filter (fun n => ∀ k, i k ≤ n k),
        tensorFinsupp (fun k =>
          lam k (n k) (i k) - if i k = n k then 0 else lam k (n k - 1) (i k))
    let Z : ℝ := ∑ i ∈ Λ, suppTV (telesc i)
    (∀ i ∈ Λ, suppEval (telesc i) (fun _ => 1) = 0 ∧
      ∀ j ∈ Λ, suppEval (telesc i) (fun r => ∏ k : Fin d, f k (j k) (r k)) =
        if i = j then 1 else 0) ∧
    0 < Z ∧
    ∀ (e : Fin Λ.card ≃ {x // x ∈ Λ}), ∃ m : (Fin Λ.card) → ℝ,
      InscribedBox
        (convexHull ℝ ((fun r idx => ∏ k : Fin d, f k ((e idx).val k) (r k)) ''
          resourceBox a b))
        m (fun _ => Z⁻¹) := by
  intro telesc Z
  let Δ : Fin d → ℕ → ℕ → (ℝ →₀ ℝ) := fun k n i =>
    lam k n i - if i = n then 0 else lam k (n - 1) i
  have hΔ_supp : ∀ k n i, i ≤ n → ∀ x ∈ (Δ k n i).support, x ∈ Set.Icc (a k) (b k) := by
    intro k n i hin x hx
    dsimp only [Δ] at hx
    have hsub := Finsupp.support_sub hx
    rcases Finset.mem_union.mp hsub with h1 | h2
    · exact (hlam k n i hin).1 x h1
    · split_ifs at h2 with heq
      · simp at h2
      · exact (hlam k (n - 1) i (by omega)).1 x h2
  have hΔ_mass0 : ∀ k n i, i ≤ n → suppEval (Δ k n i) (fun _ => 1) = 0 := by
    intro k n i hin
    dsimp only [Δ]
    rw [t09_suppEval_sub, (hlam k n i hin).2.1]
    split_ifs with heq
    · simp [suppEval]
    · rw [(hlam k (n - 1) i (by omega)).2.1, sub_self]
  have htelesc_supp : ∀ i ∈ Λ, ∀ r ∈ (telesc i).support, r ∈ resourceBox a b := by
    intro i _ r hr
    dsimp only [telesc] at hr
    have h1 := Finsupp.mem_support_iff.mp hr
    rw [Finset.sum_apply'] at h1
    obtain ⟨n, hn, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hin : ∀ k, i k ≤ n k := (Finset.mem_filter.mp hn).2
    have hmem : r ∈ (tensorFinsupp (fun k => Δ k (n k) (i k))).support :=
      Finsupp.mem_support_iff.mpr hne
    have hpi := Finsupp.support_onFinset_subset hmem
    intro k
    exact hΔ_supp k (n k) (i k) (hin k) (r k) ((Fintype.mem_piFinset.mp hpi) k)
  -- Biorthogonality and zero-mass property
  have hbiorth : ∀ i ∈ Λ, suppEval (telesc i) (fun _ => 1) = 0 ∧
      ∀ j ∈ Λ, suppEval (telesc i) (fun r => ∏ k : Fin d, f k (j k) (r k)) =
        if i = j then 1 else 0 := by
    intro i hi
    refine ⟨?_, fun j hj => ?_⟩
    · dsimp only [telesc]
      rw [t09_suppEval_finset_sum]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hin := (Finset.mem_filter.mp hn).2
      have h1 : (fun _ : Fin d → ℝ => (1 : ℝ)) = fun r => ∏ k : Fin d, (fun _ : ℝ => (1 : ℝ)) (r k) := by
        funext r; simp
      rw [h1]
      change suppEval (tensorFinsupp fun k => Δ k (n k) (i k))
        (fun r => ∏ k : Fin d, (fun _ : ℝ => (1 : ℝ)) (r k)) = 0
      rw [t09_suppEval_tensor (fun k => Δ k (n k) (i k)) (fun _ _ => (1 : ℝ))]
      let k₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (hΔ_mass0 k₀ (n k₀) (i k₀) (hin k₀))
    · dsimp only [telesc]
      rw [t09_suppEval_finset_sum]
      have hterm : ∀ n ∈ Λ.filter (fun n => ∀ k, i k ≤ n k),
          suppEval (tensorFinsupp fun k => Δ k (n k) (i k))
            (fun r => ∏ k : Fin d, f k (j k) (r k)) =
          ∏ k : Fin d, suppEval (Δ k (n k) (i k)) (f k (j k)) := fun n _ =>
        t09_suppEval_tensor _ _
      rw [Finset.sum_congr rfl hterm]
      -- Any term with some k having j k < n k vanishes!
      have hvanish : ∀ n ∈ Λ.filter (fun n => ∀ k, i k ≤ n k),
          ¬(∀ k, n k ≤ j k) → ∏ k : Fin d, suppEval (Δ k (n k) (i k)) (f k (j k)) = 0 := by
        intro n hn hnotle
        push Not at hnotle
        obtain ⟨k, hjk_lt⟩ := hnotle
        have hik : i k ≤ n k := (Finset.mem_filter.mp hn).2 k
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        dsimp only [Δ]
        rw [t09_suppEval_sub]
        by_cases heq : i k = n k
        · -- Then j k < i k = n k, so i k ≠ j k and second term is 0
          have hev := (hlam k (n k) (i k) hik).2.2 (j k) (le_of_lt hjk_lt)
          have hne : n k ≠ j k := by omega
          rw [hev]
          simp only [heq, hne, ↓reduceIte, suppEval, Finsupp.sum_zero_index, sub_self]
        · simp only [heq, ↓reduceIte, (hlam k (n k) (i k) hik).2.2 (j k) (le_of_lt hjk_lt),
            (hlam k (n k - 1) (i k) (by omega)).2.2 (j k) (by omega), sub_self]
      by_cases hij : ∀ k, i k ≤ j k
      · -- Restrict sum to the box B = {n | ∀ k, i k ≤ n k ∧ n k ≤ j k} ⊆ Λ
        let B : Finset (Fin d → ℕ) := Fintype.piFinset fun k => Finset.Icc (i k) (j k)
        have hB_sub : B ⊆ Λ.filter (fun n => ∀ k, i k ≤ n k) := by
          intro n hn
          have hpi := Fintype.mem_piFinset.mp hn
          exact Finset.mem_filter.mpr
            ⟨hΛ_down j hj n (fun k => (Finset.mem_Icc.mp (hpi k)).2),
             fun k => (Finset.mem_Icc.mp (hpi k)).1⟩
        have hrestrict : ∑ n ∈ Λ.filter (fun n => ∀ k, i k ≤ n k),
            ∏ k : Fin d, suppEval (Δ k (n k) (i k)) (f k (j k)) =
            ∑ n ∈ B, ∏ k : Fin d, suppEval (Δ k (n k) (i k)) (f k (j k)) := by
          refine (Finset.sum_subset hB_sub fun n hn hnB => ?_).symm
          apply hvanish n hn
          intro hle
          apply hnB
          rw [Fintype.mem_piFinset]
          intro k
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hn).2 k, hle k⟩
        rw [hrestrict]
        -- Factor product over k : Fin d and telescope each 1D sum over Icc (i k) (j k)
        have hfactor : ∑ n ∈ B, ∏ k : Fin d, suppEval (Δ k (n k) (i k)) (f k (j k)) =
            ∏ k : Fin d, ∑ m ∈ Finset.Icc (i k) (j k), suppEval (Δ k m (i k)) (f k (j k)) := by
          dsimp only [B]
          exact (Finset.prod_univ_sum (fun k => Finset.Icc (i k) (j k))
            (fun k m => suppEval (Δ k m (i k)) (f k (j k)))).symm
        rw [hfactor]
        have h1d : ∀ k : Fin d,
            ∑ m ∈ Finset.Icc (i k) (j k), suppEval (Δ k m (i k)) (f k (j k)) =
              if i k = j k then 1 else 0 := by
          intro k
          have htele : ∀ t : ℕ,
              ∑ m ∈ Finset.Icc (i k) (i k + t), suppEval (Δ k m (i k)) (f k (j k)) =
                suppEval (lam k (i k + t) (i k)) (f k (j k)) := by
            intro t
            induction t with
            | zero =>
              simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
              dsimp only [Δ]; simp [suppEval]
            | succ t ih =>
              have hsplit : Finset.Icc (i k) (i k + (t + 1)) =
                  insert (i k + (t + 1)) (Finset.Icc (i k) (i k + t)) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : i k + (t + 1) ∉ Finset.Icc (i k) (i k + t) := by
                simp only [Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_insert hnot, ih]
              dsimp only [Δ]
              have hne : i k ≠ i k + (t + 1) := by omega
              rw [t09_suppEval_sub]
              simp only [hne, ↓reduceIte]
              have hsub : i k + (t + 1) - 1 = i k + t := by omega
              rw [hsub]; ring
          have hjk_eq : i k + (j k - i k) = j k := Nat.add_sub_of_le (hij k)
          have hstep := htele (j k - i k)
          rw [hjk_eq] at hstep
          rw [hstep]
          exact (hlam k (j k) (i k) (hij k)).2.2 (j k) le_rfl
        simp_rw [h1d]
        by_cases heq : i = j
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          have hex : ∃ k : Fin d, i k ≠ j k := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          obtain ⟨k, hk⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      · -- ¬(∀ k, i k ≤ j k), so i ≠ j and every term vanishes
        have hne : i ≠ j := by intro heq; subst heq; exact hij fun _ => le_rfl
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun n hn => hvanish n hn fun hle =>
          hij fun k => le_trans ((Finset.mem_filter.mp hn).2 k) (hle k)
  -- Show 0 < Z
  have hZ_pos : 0 < Z := by
    obtain ⟨i₀, hi₀⟩ := hΛ_ne
    have htv_pos : 0 < suppTV (telesc i₀) := by
      have heval1 := (hbiorth i₀ hi₀).2 i₀ hi₀
      simp only [↓reduceIte] at heval1
      have hne0 : telesc i₀ ≠ 0 := by
        intro h0; rw [h0] at heval1; simp [suppEval] at heval1
      obtain ⟨r₀, hr₀⟩ := Finsupp.support_nonempty_iff.mpr hne0
      unfold suppTV
      have hpos_r₀ : 0 < |telesc i₀ r₀| := abs_pos.mpr (Finsupp.mem_support_iff.mp hr₀)
      exact lt_of_lt_of_le hpos_r₀
        (Finset.single_le_sum (fun r _ => abs_nonneg (telesc i₀ r)) hr₀)
    dsimp only [Z]
    exact lt_of_lt_of_le htv_pos
      (Finset.single_le_sum (f := fun i => suppTV (telesc i))
        (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hi₀)
  refine ⟨hbiorth, hZ_pos, fun e => ?_⟩
  -- Build center μ₀ = (1/Z) ∑_{i ∈ Λ} |telesc i| (supported on S_all ⊆ resourceBox a b)
  let S_all : Finset (Fin d → ℝ) := Λ.biUnion fun i => (telesc i).support
  have hS_all_mem : ∀ r ∈ S_all, r ∈ resourceBox a b := by
    intro r hr
    obtain ⟨i, hi, hri⟩ := Finset.mem_biUnion.mp hr
    exact htelesc_supp i hi r hri
  let w₀ : (Fin d → ℝ) → ℝ := fun r => (1 / Z) * ∑ i ∈ Λ, |telesc i r|
  have hw₀_sum : ∑ r ∈ S_all, w₀ r = 1 := by
    dsimp only [w₀]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i ∈ Λ, ∑ r ∈ S_all, |telesc i r| = suppTV (telesc i) := by
      intro i hi
      unfold suppTV Finsupp.sum
      refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ hi) fun r _ hnot => ?_).symm
      have : telesc i r = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [this]
    rw [Finset.sum_congr rfl hinner]
    change (1 / Z) * Z = 1
    field_simp [ne_of_gt hZ_pos]
  let m : Fin Λ.card → ℝ := fun idx =>
    ∑ r ∈ S_all, w₀ r * ∏ k : Fin d, f k ((e idx).val k) (r k)
  refine ⟨m, fun u hu => ?_⟩
  let wu : (Fin d → ℝ) → ℝ := fun r => w₀ r + ∑ idx : Fin Λ.card, u idx * telesc (e idx).val r
  have hwu_nn : ∀ r ∈ S_all, 0 ≤ wu r := by
    intro r _
    dsimp only [wu, w₀]
    have hsum_eq : ∑ i ∈ Λ, |telesc i r| = ∑ idx : Fin Λ.card, |telesc (e idx).val r| := by
      rw [← Finset.sum_attach Λ fun i => |telesc i r|]
      exact (Equiv.sum_comp e fun x : {x // x ∈ Λ} => |telesc x.val r|).symm
    rw [hsum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun idx _ => ?_
    have h1 : |u idx * telesc (e idx).val r| ≤ Z⁻¹ * |telesc (e idx).val r| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu idx) (abs_nonneg _)
    have h2 : -(Z⁻¹ * |telesc (e idx).val r|) ≤ u idx * telesc (e idx).val r := by
      linarith only [(abs_le.mp h1).1]
    rw [one_div]; linarith only [h2]
  have hwu_sum : ∑ r ∈ S_all, wu r = 1 := by
    dsimp only [wu]
    rw [Finset.sum_add_distrib, hw₀_sum, Finset.sum_comm]
    have hzero : ∑ idx : Fin Λ.card, ∑ r ∈ S_all, u idx * telesc (e idx).val r = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [← Finset.mul_sum]
      have hmass : ∑ r ∈ S_all, telesc (e idx).val r = suppEval (telesc (e idx).val) (fun _ => 1) := by
        unfold suppEval Finsupp.sum
        simp only [mul_one]
        refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (e idx).2) fun r _ hnot => ?_).symm
        exact Finsupp.notMem_support_iff.mp hnot
      rw [hmass, (hbiorth (e idx).val (e idx).2).1, mul_zero]
    rw [hzero, add_zero]
  have hcomb := (convex_convexHull ℝ
      ((fun r idx => ∏ k : Fin d, f k ((e idx).val k) (r k)) '' resourceBox a b)).sum_mem
    hwu_nn hwu_sum
    (fun r hr => subset_convexHull ℝ _ ⟨r, hS_all_mem r hr, rfl⟩)
  have hcomb_eq : ∑ r ∈ S_all, wu r • (fun idx : Fin Λ.card => ∏ k : Fin d, f k ((e idx).val k) (r k)) =
      fun idx => m idx + u idx := by
    ext jdx
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, wu, add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have heval : ∀ idx : Fin Λ.card,
        ∑ r ∈ S_all, u idx * telesc (e idx).val r * ∏ k : Fin d, f k ((e jdx).val k) (r k) =
          u idx * if idx = jdx then 1 else 0 := by
      intro idx
      have hfactor : ∀ r, u idx * telesc (e idx).val r * ∏ k : Fin d, f k ((e jdx).val k) (r k) =
          u idx * (telesc (e idx).val r * ∏ k : Fin d, f k ((e jdx).val k) (r k)) := fun _ => by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hsupp : ∑ r ∈ S_all, telesc (e idx).val r * ∏ k : Fin d, f k ((e jdx).val k) (r k) =
          suppEval (telesc (e idx).val) (fun r => ∏ k : Fin d, f k ((e jdx).val k) (r k)) := by
        unfold suppEval Finsupp.sum
        refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (e idx).2) fun r _ hnot => ?_).symm
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      rw [hsupp, (hbiorth (e idx).val (e idx).2).2 (e jdx).val (e jdx).2]
      have hiff : (e idx).val = (e jdx).val ↔ idx = jdx := by
        constructor
        · intro h; exact e.injective (Subtype.ext h)
        · intro h; rw [h]
      simp [hiff]
    simp_rw [heval]
    rw [Finset.sum_eq_single jdx]
    · simp
    · intro idx _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ jdx) h
  rwa [hcomb_eq] at hcomb

-- Helper: Lebesgue volume of weighted continuous simplex {x ≥ 0 | ∑ I_k x_k ≤ R}
private lemma t09_volume_weightedSimplex :
    ∀ (d : ℕ) (I : Fin d → ℝ), (∀ k, 0 < I k) → ∀ (R : ℝ), 0 ≤ R →
      MeasureTheory.volume {x : Fin d → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k : Fin d, I k * x k ≤ R} =
        ENNReal.ofReal (R ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k)) := by
  intro d
  induction d with
  | zero =>
    intro I _ R hR
    have hset : {x : Fin 0 → ℝ | (∀ k, 0 ≤ x k) ∧ ∑ k : Fin 0, I k * x k ≤ R} = Set.univ := by
      ext x; simp [hR]
    rw [hset]
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ : Fin 0 => Set.univ := by
      ext x; simp
    rw [huniv, MeasureTheory.volume_pi_pi]
    simp
  | succ d ih =>
    intro I hI R hR
    -- Split Fin (d + 1) → ℝ ≃ ℝ × (Fin d → ℝ) via MeasurableEquiv.piFinSuccAbove
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    set A : Set (Fin (d + 1) → ℝ) :=
      {x | (∀ k, 0 ≤ x k) ∧ ∑ k : Fin (d + 1), I k * x k ≤ R}
    set B : Set (ℝ × (Fin d → ℝ)) :=
      {p | 0 ≤ p.1 ∧ (∀ k : Fin d, 0 ≤ p.2 k) ∧
           I 0 * p.1 + ∑ k : Fin d, I k.succ * p.2 k ≤ R}
    have hpre : e ⁻¹' B = A := by
      ext x
      simp only [Set.mem_preimage, B, A, Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.sum_univ_succ]
      constructor
      · rintro ⟨h0, hs, hsum⟩
        refine ⟨fun k => Fin.cases h0 hs k, hsum⟩
      · rintro ⟨hall, hsum⟩
        exact ⟨hall 0, fun k => hall k.succ, hsum⟩
    have hvol_eq : MeasureTheory.volume A = (MeasureTheory.volume.prod MeasureTheory.volume) B := by
      rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding]
    have hB_meas : MeasurableSet B := by
      have h1 : MeasurableSet {p : ℝ × (Fin d → ℝ) | 0 ≤ p.1} :=
        measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin d → ℝ) | ∀ k : Fin d, 0 ≤ p.2 k} := by
        have heq : {p : ℝ × (Fin d → ℝ) | ∀ k : Fin d, 0 ≤ p.2 k} =
            ⋂ k : Fin d, {p : ℝ × (Fin d → ℝ) | 0 ≤ p.2 k} := by ext p; simp
        rw [heq]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le measurable_const ((measurable_pi_apply k).comp measurable_snd)
      have h3 : MeasurableSet {p : ℝ × (Fin d → ℝ) |
          I 0 * p.1 + ∑ k : Fin d, I k.succ * p.2 k ≤ R} :=
        measurableSet_le
          ((measurable_const.mul measurable_fst).add
            (Finset.measurable_sum _ fun k _ =>
              measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
          measurable_const
      exact h1.inter (h2.inter h3)
    rw [hvol_eq, MeasureTheory.Measure.prod_apply hB_meas]
    have hslice : ∀ t : ℝ, MeasureTheory.volume (Prod.mk t ⁻¹' B) =
        (Set.Icc (0 : ℝ) (R / I 0)).indicator
          (fun t => ENNReal.ofReal ((R - I 0 * t) ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k.succ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) (R / I 0)
      · rw [Set.indicator_of_mem ht]
        have hRt : 0 ≤ R - I 0 * t := by
          have h1 := (le_div_iff₀ (hI 0)).mp ht.2; linarith only [h1]
        have hpre_eq : Prod.mk t ⁻¹' B =
            {y : Fin d → ℝ | (∀ k, 0 ≤ y k) ∧ ∑ k : Fin d, I k.succ * y k ≤ R - I 0 * t} := by
          ext y; simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, ht.1, true_and]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith only [h2]⟩
        rw [hpre_eq]
        exact ih (fun k => I k.succ) (fun k => hI k.succ) (R - I 0 * t) hRt
      · rw [Set.indicator_of_notMem ht]
        have hempty : Prod.mk t ⁻¹' B = ∅ := by
          ext y; simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨ht0, hy, hsum⟩
          apply ht
          refine ⟨ht0, (le_div_iff₀ (hI 0)).mpr ?_⟩
          have hsnn : 0 ≤ ∑ k : Fin d, I k.succ * y k :=
            Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hI k.succ)) (hy k)
          linarith only [hsum, hsnn]
        rw [hempty, MeasureTheory.measure_empty]
    simp_rw [hslice]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hprod_pos : 0 < ∏ k : Fin d, I k.succ := Finset.prod_pos fun k _ => hI k.succ
    have hcont : ContinuousOn
        (fun t => (R - I 0 * t) ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k.succ))
        (Set.Icc 0 (R / I 0)) := by fun_prop
    have hnn : ∀ t ∈ Set.Icc (0 : ℝ) (R / I 0),
        0 ≤ (R - I 0 * t) ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k.succ) := by
      intro t ht
      have hRt : 0 ≤ R - I 0 * t := by
        have h1 := (le_div_iff₀ (hI 0)).mp ht.2; linarith only [h1]
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc) (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
        exact hnn t ht)]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (div_nonneg hR (le_of_lt (hI 0)))]
    -- FTC for ∫_0^{R / I 0} (R - I 0 * t)^d / (d! * ∏ I_{k+1}) dt
    let F : ℝ → ℝ := fun t =>
      -((R - I 0 * t) ^ (d + 1) / (((Nat.factorial (d + 1) : ℝ) * ∏ k : Fin (d + 1), I k)))
    have hF_d : ∀ t ∈ Set.uIcc (0 : ℝ) (R / I 0),
        HasDerivAt F ((R - I 0 * t) ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k.succ)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => R - I 0 * x) (-(I 0)) t := by
        have h1 : HasDerivAt (fun x : ℝ => I 0 * x) (I 0) t := by
          simpa using (hasDerivAt_id t).const_mul (I 0)
        exact h1.const_sub R
      have hpow : HasDerivAt (fun x : ℝ => (R - I 0 * x) ^ (d + 1))
          (((d + 1 : ℕ) : ℝ) * (R - I 0 * t) ^ d * (-(I 0))) t :=
        hlin.pow (d + 1)
      have hd_all := (hpow.div_const ((Nat.factorial (d + 1) : ℝ) * ∏ k : Fin (d + 1), I k)).neg
      convert hd_all using 1
      rw [Nat.factorial_succ, Fin.prod_univ_succ]
      push_cast
      have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ne_of_gt (hI 0), ne_of_gt hprod_pos, hfac_ne, hd1_ne]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
      (hcont.intervalIntegrable_of_Icc (div_nonneg hR (le_of_lt (hI 0))))
    rw [hftc]
    dsimp only [F]
    rw [mul_div_cancel₀ R (ne_of_gt (hI 0)), sub_self, zero_pow (Nat.succ_ne_zero d),
      zero_div, neg_zero, mul_zero, sub_zero, zero_sub, neg_neg]

-- Part 4: Weighted integer multi-index simplex volume-packing bounds
private lemma t09_part4 (d : ℕ) (_hd : 1 ≤ d) (I : Fin d → ℝ) (hI : ∀ k, 0 < I k) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (S_set : Finset (Fin d → ℕ)),
      (∀ j, j ∈ S_set ↔ j ∈ weightedSimplex I T) ∧
      T ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k) ≤ (S_set.card : ℝ) ∧
      (S_set.card : ℝ) ≤
        (T + ∑ k : Fin d, I k) ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k) := by
  -- Construct S_set as a filter of the finite bounding box ∏ k, [0, ⌊T / I k⌋]
  let B : Finset (Fin d → ℕ) := Fintype.piFinset fun k => Finset.range (Nat.floor (T / I k) + 1)
  let S_set : Finset (Fin d → ℕ) := B.filter fun j => ∑ k : Fin d, I k * (j k : ℝ) ≤ T
  have hmem : ∀ j, j ∈ S_set ↔ j ∈ weightedSimplex I T := by
    intro j
    simp only [S_set, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, weightedSimplex,
      Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hsum k
    have hle_k : I k * (j k : ℝ) ≤ T :=
      le_trans (Finset.single_le_sum (fun m _ => mul_nonneg (le_of_lt (hI m)) (Nat.cast_nonneg _))
        (Finset.mem_univ k)) hsum
    have hdiv : (j k : ℝ) ≤ T / I k := (le_div_iff₀' (hI k)).mpr hle_k
    have hfl : j k ≤ Nat.floor (T / I k) := Nat.le_floor hdiv
    omega
  refine ⟨S_set, hmem, ?_⟩
  -- Define pairwise disjoint unit cubes Q j = ∏ k, [j k, j k + 1) of volume 1
  let Q : (Fin d → ℕ) → Set (Fin d → ℝ) := fun j =>
    Set.pi Set.univ fun k => Set.Ico (j k : ℝ) ((j k : ℝ) + 1)
  have hQ_meas : ∀ j, MeasurableSet (Q j) := fun j =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_vol : ∀ j, MeasureTheory.volume (Q j) = 1 := fun j => by
    dsimp only [Q]
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Real.volume_Ico]; simp
  have hQ_disj : Set.PairwiseDisjoint (S_set : Set (Fin d → ℕ)) Q := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    funext k
    have h1 := hx1 k (Set.mem_univ k)
    have h2 := hx2 k (Set.mem_univ k)
    have hlt1 : (j₁ k : ℝ) < (j₂ k : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
    have hlt2 : (j₂ k : ℝ) < (j₁ k : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
    have hn1 : j₁ k < j₂ k + 1 := by exact_mod_cast hlt1
    have hn2 : j₂ k < j₁ k + 1 := by exact_mod_cast hlt2
    omega
  have hunion_vol : MeasureTheory.volume (⋃ j ∈ S_set, Q j) = (S_set.card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset hQ_disj fun j _ => hQ_meas j]
    simp_rw [hQ_vol, Finset.sum_const, nsmul_eq_mul, mul_one]
  set simpT : Set (Fin d → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k : Fin d, I k * x k ≤ T}
  set simpBig : Set (Fin d → ℝ) :=
    {x | (∀ k, 0 ≤ x k) ∧ ∑ k : Fin d, I k * x k ≤ T + ∑ k : Fin d, I k}
  have hsub_lo : simpT ⊆ ⋃ j ∈ S_set, Q j := by
    intro x ⟨hx0, hsum⟩
    let j : Fin d → ℕ := fun k => Nat.floor (x k)
    have hj_mem : j ∈ S_set := by
      rw [hmem]; show ∑ k : Fin d, I k * (j k : ℝ) ≤ T
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) hsum
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (hx0 k)) (le_of_lt (hI k))
    exact Set.mem_biUnion hj_mem fun k _ => ⟨Nat.floor_le (hx0 k), Nat.lt_floor_add_one (x k)⟩
  have hsub_hi : (⋃ j ∈ S_set, Q j) ⊆ simpBig := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
    have hj_sum : ∑ k : Fin d, I k * (j k : ℝ) ≤ T := (hmem j).mp hj
    refine ⟨fun k => le_trans (Nat.cast_nonneg (j k)) (hxj k (Set.mem_univ k)).1, ?_⟩
    calc ∑ k : Fin d, I k * x k
        ≤ ∑ k : Fin d, I k * ((j k : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_of_lt (hxj k (Set.mem_univ k)).2) (le_of_lt (hI k))
      _ = (∑ k : Fin d, I k * (j k : ℝ)) + ∑ k : Fin d, I k := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ T + ∑ k : Fin d, I k := by linarith only [hj_sum]
  have hprod_pos : 0 < ∏ k : Fin d, I k := Finset.prod_pos fun k _ => hI k
  have hsumI_nn : 0 ≤ ∑ k : Fin d, I k := Finset.sum_nonneg fun k _ => le_of_lt (hI k)
  constructor
  · have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub_lo
    rw [t09_volume_weightedSimplex d I hI T hT, hunion_vol] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top S_set.card) h1
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h2
    exact h2
  · have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub_hi
    rw [hunion_vol, t09_volume_weightedSimplex d I hI (T + ∑ k : Fin d, I k) (by linarith only [hT, hsumI_nn])] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2

theorem t09_additive_multiplicative_regime_separation :
    (∀ {X : Type} (mathcalR : Set X) (S : ℕ), 1 ≤ S →
      ∀ (f : Fin S → X → ℝ) (V : Submodule ℝ (X → ℝ)),
        FiniteDimensional ℝ V → (fun _ => (1 : ℝ)) ∈ V → Module.finrank ℝ V ≤ S →
        ∀ (ε : ℝ), 0 ≤ ε →
        (∀ i, ∃ g ∈ V, ∀ x ∈ mathcalR, |f i x - g x| ≤ ε) →
        ∀ (m : Fin S → ℝ) (r : ℝ), 0 ≤ r →
          InscribedBox (convexHull ℝ ((fun x i => f i x) '' mathcalR)) m (fun _ => r) →
          r ≤ ε) ∧
    (∀ (d S : ℕ) (a b : Fin d → ℝ) (guild : Fin S → Fin d) (K : Fin S → ℝ) (r : ℝ),
      (∀ k, 0 < a k ∧ a k < b k) → (∀ i, 0 < K i) → 0 ≤ r →
      (∀ k : Fin d, ∃ m_k : {i : Fin S // guild i = k} → ℝ,
        ∀ u : {i : Fin S // guild i = k} → ℝ, (∀ i, |u i| ≤ r) →
          (fun i => m_k i + u i) ∈
            convexHull ℝ ((fun x (i : {i : Fin S // guild i = k}) => monod (K i.val) x) ''
              Set.Icc (a k) (b k))) →
      ∃ m : Fin S → ℝ,
        InscribedBox
          (convexHull ℝ ((fun x i => additiveMonod
            (fun k => if guild i = k then (1 : ℝ) else 0) (fun _ => K i) x) ''
            resourceBox a b))
          m (fun _ => r)) ∧
    (∀ (d : ℕ) [NeZero d] (a b : Fin d → ℝ)
      (f : Fin d → ℕ → ℝ → ℝ) (lam : Fin d → ℕ → ℕ → (ℝ →₀ ℝ)),
      (∀ k, 0 < a k ∧ a k < b k) →
      (∀ k n i, i ≤ n →
        (∀ x ∈ (lam k n i).support, x ∈ Set.Icc (a k) (b k)) ∧
        suppEval (lam k n i) (fun _ => 1) = 0 ∧
        ∀ j ≤ n, suppEval (lam k n i) (f k j) = if i = j then 1 else 0) →
      ∀ (Λ : Finset (Fin d → ℕ)), Λ.Nonempty →
        (∀ x ∈ Λ, ∀ y : Fin d → ℕ, (∀ k, y k ≤ x k) → y ∈ Λ) →
        let telesc : (Fin d → ℕ) → ((Fin d → ℝ) →₀ ℝ) := fun i =>
          ∑ n ∈ Λ.filter (fun n => ∀ k, i k ≤ n k),
            tensorFinsupp (fun k =>
              lam k (n k) (i k) - if i k = n k then 0 else lam k (n k - 1) (i k))
        let Z : ℝ := ∑ i ∈ Λ, suppTV (telesc i)
        (∀ i ∈ Λ, suppEval (telesc i) (fun _ => 1) = 0 ∧
          ∀ j ∈ Λ, suppEval (telesc i) (fun r => ∏ k : Fin d, f k (j k) (r k)) =
            if i = j then 1 else 0) ∧
        0 < Z ∧
        ∀ (e : Fin Λ.card ≃ {x // x ∈ Λ}), ∃ m : (Fin Λ.card) → ℝ,
          InscribedBox
            (convexHull ℝ ((fun r idx => ∏ k : Fin d, f k ((e idx).val k) (r k)) ''
              resourceBox a b))
            m (fun _ => Z⁻¹)) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (I : Fin d → ℝ), (∀ k, 0 < I k) → ∀ (T : ℝ), 0 ≤ T →
      ∃ (S_set : Finset (Fin d → ℕ)),
        (∀ j, j ∈ S_set ↔ j ∈ weightedSimplex I T) ∧
        T ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k) ≤ (S_set.card : ℝ) ∧
        (S_set.card : ℝ) ≤
          (T + ∑ k : Fin d, I k) ^ d / ((Nat.factorial d : ℝ) * ∏ k : Fin d, I k)) :=
  ⟨t09_part1, t09_part2, t09_part3, t09_part4⟩

end PlanktonZolotarev
