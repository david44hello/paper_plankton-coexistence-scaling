-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanktonZolotarev.Core.Basic
import PlanktonZolotarev.Engines.RationalChebyshev
import PlanktonZolotarev.Theorems.T01_MonodBoxExact
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace PlanktonZolotarev

open scoped BigOperators ENNReal Pointwise
open MeasureTheory Filter

/-! ## Part 1: Exact Finite Volume Sandwich `W(θ) / S! ≤ Vol_S(M_S) ≤ W(θ)` -/

private lemma monodHull_isCompact {S : ℕ} (a b : ℝ) (K : Fin S → ℝ)
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) : IsCompact (monodHull a b K) := by
  unfold monodHull
  let C : Set (Fin S → ℝ) := monodCurve K '' Set.Icc a b
  have hcont : ContinuousOn (monodCurve K) (Set.Icc a b) := by
    rw [continuousOn_pi]
    intro i
    unfold monodCurve monod
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun r hr => ne_of_gt (by linarith [hK i, hr.1])
  have hC_comp : IsCompact C := isCompact_Icc.image_of_continuousOn hcont
  let Δ : Set (Fin (S + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin (S + 1), w i = 1}
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin (S + 1) => Set.Icc (0 : ℝ) 1) := fun w hw i _ =>
      ⟨hw.1 i, le_trans (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)) hw.2.le⟩
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {w : Fin (S + 1) → ℝ | ∀ i, 0 ≤ w i} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin (S + 1) → ℝ | ∑ i : Fin (S + 1), w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let Φ : (Fin (S + 1) → ℝ) × (Fin (S + 1) → (Fin S → ℝ)) → (Fin S → ℝ) :=
    fun p => ∑ i : Fin (S + 1), p.1 i • p.2 i
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hdom_comp : IsCompact (Δ ×ˢ Set.pi Set.univ fun _ : Fin (S + 1) => C) :=
    hΔ_comp.prod (isCompact_univ_pi fun _ => hC_comp)
  have himg_eq : Φ '' (Δ ×ˢ Set.pi Set.univ fun _ : Fin (S + 1) => C) = convexHull ℝ C := by
    ext x
    constructor
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      have hcm := (convex_convexHull ℝ C).centerMass_mem (t := Finset.univ) (w := w) (z := z)
        (fun i _ => hw.1 i) (by rw [hw.2]; exact zero_lt_one)
        (fun i _ => subset_convexHull ℝ C (hz i (Set.mem_univ i)))
      simpa [Finset.centerMass, hw.2, Φ] using hcm
    · intro hx
      rcases eq_pos_convex_span_of_mem_convexHull hx with ⟨ι, hfin, z, w, hrange, haff, hw_pos, hw_sum, hz_eq⟩
      have hcard_le : Fintype.card ι ≤ S + 1 := by
        have h1 := haff.card_le_finrank_succ
        have hsub : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (Fin S → ℝ) :=
          Submodule.finrank_le _
        have h2 : Module.finrank ℝ (Fin S → ℝ) = S := by simp
        omega
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let c₀ : Fin S → ℝ := monodCurve K a
      have hc₀ : c₀ ∈ C := ⟨a, ⟨le_rfl, le_of_lt hab⟩, rfl⟩
      let w' : Fin (S + 1) → ℝ := fun i =>
        if hi : i.val < Fintype.card ι then w (e ⟨i.val, hi⟩) else 0
      let z' : Fin (S + 1) → (Fin S → ℝ) := fun i =>
        if hi : i.val < Fintype.card ι then z (e ⟨i.val, hi⟩) else c₀
      have hw'_nn : ∀ i, 0 ≤ w' i := fun i => by
        simp only [w']; split_ifs with hi
        · exact le_of_lt (hw_pos _)
        · exact le_rfl
      have hbij_sum : ∀ {E : Type} [AddCommMonoid E] (g : ι → E),
          ∑ i : Fin (S + 1), (if hi : i.val < Fintype.card ι then g (e ⟨i.val, hi⟩) else 0) =
            ∑ j : ι, g j := by
        intro E _ g
        rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun a _ => e ⟨a.val.val, (Finset.mem_filter.mp a.2).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ heq
          have h1 := e.injective heq
          exact Subtype.ext (Fin.ext (congrArg (Fin.val (n := Fintype.card ι)) h1))
        · intro j _
          let k : Fin (Fintype.card ι) := e.symm j
          refine ⟨⟨⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩, Finset.mem_univ _, ?_⟩
          simp [k]
        · intro _ _; rfl
      have hw'_sum : ∑ i : Fin (S + 1), w' i = 1 := by
        rw [show (∑ i : Fin (S + 1), w' i) = ∑ j : ι, w j from hbij_sum (E := ℝ) w, hw_sum]
      have hz'_mem : z' ∈ Set.pi Set.univ fun _ : Fin (S + 1) => C := fun i _ => by
        simp only [z']; split_ifs with hi
        · exact hrange ⟨e ⟨i.val, hi⟩, rfl⟩
        · exact hc₀
      refine ⟨⟨w', z'⟩, ⟨⟨hw'_nn, hw'_sum⟩, hz'_mem⟩, ?_⟩
      simp only [Φ]
      have hterm : ∀ i : Fin (S + 1), w' i • z' i =
          if hi : i.val < Fintype.card ι then w (e ⟨i.val, hi⟩) • z (e ⟨i.val, hi⟩) else 0 := fun i => by
        simp only [w', z']; split_ifs <;> simp
      simp_rw [hterm]
      rw [hbij_sum (E := Fin S → ℝ) (fun j => w j • z j), hz_eq]
  rw [← himg_eq]
  exact hdom_comp.image hΦ_cont

private lemma monodHull_measurableSet {S : ℕ} (a b : ℝ) (K : Fin S → ℝ)
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) : MeasurableSet (monodHull a b K) :=
  (monodHull_isCompact a b K ha hab hK).measurableSet

private lemma hypVandermonde_succ {S : ℕ} {a b : ℝ} {K : Fin (S + 1) → ℝ}
    (ha : 0 < a) (hab : a < b) (hK : ∀ i, 0 < K i) (hinj : Function.Injective K) :
    hypVandermonde a b K =
      hypVandermonde a b (fun i : Fin S => K i.castSucc) *
        (2 / boxWeight a b K (Fin.last S)) := by
  unfold hypVandermonde boxWeight hypBoxWeight
  rw [← monodRange_eq_hypRange ha hab (hK (Fin.last S))]
  rw [Fin.prod_univ_castSucc]
  -- Split the double product over i < j into (i < j < last) and (i < last, j = last)
  have hsplit :
      (∏ i : Fin (S + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j),
        tanhHalfAbs (hypCoord a b (K i) - hypCoord a b (K j))) =
      (∏ i : Fin S, ∏ j ∈ Finset.univ.filter (fun j : Fin S => i < j),
        tanhHalfAbs (hypCoord a b (K i.castSucc) - hypCoord a b (K j.castSucc))) *
      (∏ i : Fin S, tanhHalfAbs (hypCoord a b (K i.castSucc) - hypCoord a b (K (Fin.last S)))) := by
    rw [Fin.prod_univ_castSucc]
    have hlast_empty : Finset.univ.filter (fun j : Fin (S + 1) => Fin.last S < j) = ∅ := by
      ext j; simp [not_lt.mpr (Fin.le_last j)]
    rw [hlast_empty, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hfilt : Finset.univ.filter (fun j : Fin (S + 1) => i.castSucc < j) =
        insert (Fin.last S) ((Finset.univ.filter (fun j : Fin S => i < j)).image Fin.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [Fin.castSucc_lt_last i]
      · simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last k).ne]
    have hnotmem : Fin.last S ∉ (Finset.univ.filter (fun j : Fin S => i < j)).image Fin.castSucc := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro k _ h; exact (Fin.castSucc_lt_last k).ne h
    rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective S h)]
    ring
  rw [hsplit]
  -- Relate 2 / ((2 / d_last) * ∏_{j ≠ last} coth) = d_last * ∏_{i : Fin S} tanh
  have hprod_coth_tanh :
      (∏ j ∈ Finset.univ.erase (Fin.last S),
        cothHalfAbs (hypCoord a b (K (Fin.last S)) - hypCoord a b (K j))) *
      (∏ i : Fin S, tanhHalfAbs (hypCoord a b (K i.castSucc) - hypCoord a b (K (Fin.last S)))) = 1 := by
    have herase : Finset.univ.erase (Fin.last S) = Finset.univ.image Fin.castSucc := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · simp [(Fin.castSucc_lt_last k).ne]
    rw [herase, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective S h),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    have habs : |hypCoord a b (K (Fin.last S)) - hypCoord a b (K i.castSucc)| =
        |hypCoord a b (K i.castSucc) - hypCoord a b (K (Fin.last S))| := abs_sub_comm _ _
    have hsymm : tanhHalfAbs (hypCoord a b (K i.castSucc) - hypCoord a b (K (Fin.last S))) =
        tanhHalfAbs (hypCoord a b (K (Fin.last S)) - hypCoord a b (K i.castSucc)) := by
      unfold tanhHalfAbs; rw [habs]
    rw [hsymm]
    have hKne : K (Fin.last S) ≠ K i.castSucc := fun h =>
      (Fin.castSucc_lt_last i).ne (hinj h).symm
    have hθne : hypCoord a b (K (Fin.last S)) ≠ hypCoord a b (K i.castSucc) := by
      intro h
      rcases lt_or_gt_of_ne hKne with hlt | hgt
      · exact ne_of_gt (hypCoord_strictAnti ha hab (hK _) (hK _) hlt) h
      · exact ne_of_lt (hypCoord_strictAnti ha hab (hK _) (hK _) hgt) h
    exact cothHalfAbs_mul_tanhHalfAbs (sub_ne_zero.mpr hθne)
  have hd_ne : monodRange a b (K (Fin.last S)) ≠ 0 :=
    ne_of_gt (monodRange_pos ha hab (hK (Fin.last S)))
  have hcoth_ne : (∏ j ∈ Finset.univ.erase (Fin.last S),
      cothHalfAbs (hypCoord a b (K (Fin.last S)) - hypCoord a b (K j))) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod_coth_tanh; norm_num at hprod_coth_tanh
  have hinv : 2 / (2 / monodRange a b (K (Fin.last S)) *
      ∏ j ∈ Finset.univ.erase (Fin.last S),
        cothHalfAbs (hypCoord a b (K (Fin.last S)) - hypCoord a b (K j))) =
      monodRange a b (K (Fin.last S)) *
        ∏ i : Fin S, tanhHalfAbs (hypCoord a b (K i.castSucc) - hypCoord a b (K (Fin.last S))) := by
    field_simp [hd_ne, hcoth_ne]
    nlinarith [hprod_coth_tanh]
  rw [hinv]
  ring

private lemma volume_monodHull_sandwich_aux :
    ∀ (S : ℕ) {a b : ℝ}, 0 < a → a < b → ∀ (K : Fin S → ℝ),
      (∀ i, 0 < K i) → Function.Injective K →
      ENNReal.ofReal (hypVandermonde a b K / (Nat.factorial S : ℝ)) ≤
        MeasureTheory.volume (monodHull a b K) ∧
      MeasureTheory.volume (monodHull a b K) ≤ ENNReal.ofReal (hypVandermonde a b K)
  | 0, a, b, _ha, hab, K, _, _ => by
      have hW : hypVandermonde a b K = 1 := by simp [hypVandermonde]
      have hM : monodHull a b K = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        have hmem : monodCurve K a ∈ monodHull a b K :=
          subset_convexHull ℝ _ ⟨a, ⟨le_rfl, le_of_lt hab⟩, rfl⟩
        have heq : x = monodCurve K a := Subsingleton.elim _ _
        rwa [heq]
      rw [hW, hM]
      simp [MeasureTheory.volume_pi]
  | S + 1, a, b, ha, hab, K, hK, hinj => by
      let K' : Fin S → ℝ := fun i => K i.castSucc
      have hK' : ∀ i, 0 < K' i := fun i => hK i.castSucc
      have hinj' : Function.Injective K' := fun i j hij =>
        Fin.castSucc_injective S (hinj hij)
      have ih := volume_monodHull_sandwich_aux S ha hab K' hK' hinj'
      let M_last : ℝ := 2 / boxWeight a b K (Fin.last S)
      have hM_last_pos : 0 < M_last :=
        div_pos (by norm_num) (boxWeight_pos ha hab hK hinj (Fin.last S))
      have hW_step := hypVandermonde_succ ha hab hK hinj
      -- Measure-preserving equivalence splitting off the last coordinate
      let e : (Fin (S + 1) → ℝ) ≃ᵐ ℝ × (Fin S → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (S + 1) => ℝ) (Fin.last S)
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (S + 1) => ℝ) (Fin.last S)
      have hM_meas : MeasurableSet (monodHull a b K) := monodHull_measurableSet a b K ha hab hK
      let Aset : Set (ℝ × (Fin S → ℝ)) := e '' monodHull a b K
      have hA_meas : MeasurableSet Aset := e.measurableSet_image.mpr hM_meas
      have hvol_eq : volume (monodHull a b K) = (volume.prod volume) Aset := by
        have h1 := hmp.measure_preimage hA_meas.nullMeasurableSet
        rw [MeasurableEquiv.preimage_image] at h1
        exact h1
      -- Express volume via Tonelli integrating vertical fibers F(x) = {y | (y, x) ∈ Aset}
      let F : (Fin S → ℝ) → Set ℝ := fun x => {y : ℝ | (y, x) ∈ Aset}
      have htonelli : (volume.prod volume) Aset = ∫⁻ x, volume (F x) ∂volume := by
        rw [Measure.prod_apply_symm hA_meas]
        rfl
      -- Projection property: (y, x) ∈ Aset → x ∈ monodHull a b K'
      have hproj : ∀ x y, (y, x) ∈ Aset → x ∈ monodHull a b K' := by
        intro x y hyx
        rcases hyx with ⟨m, hm, hme⟩
        have hx_eq : x = fun i : Fin S => m i.castSucc := by
          have h1 := congrArg Prod.snd hme
          ext i
          have h2 := congrFun h1.symm i
          simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.init] using h2
        let proj : (Fin (S + 1) → ℝ) →ₗ[ℝ] (Fin S → ℝ) :=
          { toFun := fun v i => v i.castSucc
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have himg : proj '' (monodCurve K '' Set.Icc a b) = monodCurve K' '' Set.Icc a b := by
          ext z; constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩
          · rintro ⟨r, hr, rfl⟩; exact ⟨monodCurve K r, ⟨r, hr, rfl⟩, rfl⟩
        have hconv : proj '' monodHull a b K = monodHull a b K' := by
          unfold monodHull; rw [LinearMap.image_convexHull, himg]
        rw [hx_eq, ← hconv]
        exact ⟨m, hm, rfl⟩
      -- Fiber diameter bound: ∀ x, ∀ y₁ y₂ ∈ F x, |y₁ - y₂| ≤ M_last
      have hfiber_diam : ∀ x y₁ y₂, y₁ ∈ F x → y₂ ∈ F x → |y₁ - y₂| ≤ M_last := by
        intro x y₁ y₂ hy₁ hy₂
        rcases hy₁ with ⟨m₁, hm₁, hm₁e⟩
        rcases hy₂ with ⟨m₂, hm₂, hm₂e⟩
        have hagree : ∀ j : Fin (S + 1), j ≠ Fin.last S → m₁ j = m₂ j := by
          intro j hj
          have hlt : j.val < S := by
            have := j.isLt
            have hne : j.val ≠ S := fun h => hj (Fin.ext h)
            omega
          let k : Fin S := ⟨j.val, hlt⟩
          have hkj : k.castSucc = j := Fin.ext rfl
          have h1 := congrFun (congrArg Prod.snd hm₁e) k
          have h2 := congrFun (congrArg Prod.snd hm₂e) k
          have h1' : m₁ k.castSucc = x k := by
            simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.init] using h1
          have h2' : m₂ k.castSucc = x k := by
            simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.init] using h2
          rw [← hkj]; exact h1'.trans h2'.symm
        have hy₁_eq : m₁ (Fin.last S) = y₁ := by
          have := congrArg Prod.fst hm₁e
          simpa [e] using this
        have hy₂_eq : m₂ (Fin.last S) = y₂ := by
          have := congrArg Prod.fst hm₂e
          simpa [e] using this
        let mMid : Fin (S + 1) → ℝ := fun j => (m₁ j + m₂ j) / 2
        have hmMid : mMid ∈ monodHull a b K := by
          have hconv : Convex ℝ (monodHull a b K) := convex_convexHull ℝ _
          have hcomb := hconv hm₁ hm₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)
          refine Set.mem_of_eq_of_mem ?_ hcomb
          ext j; simp [mMid]; ring
        let rad : ℝ := |y₁ - y₂| / 2
        let ε : Fin (S + 1) → ℝ := Pi.single (Fin.last S) rad
        have hbox : InscribedBox (monodHull a b K) mMid ε := by
          intro u hu
          have hu_zero : ∀ j ≠ Fin.last S, u j = 0 := fun j hj => by
            have := hu j; simp [ε, Pi.single_eq_of_ne hj] at this; exact this
          have hu_last : |u (Fin.last S)| ≤ rad := by
            simpa [ε] using hu (Fin.last S)
          by_cases hdy : y₁ = y₂
          · have hu0 : u (Fin.last S) = 0 := by
              simp [rad, hdy] at hu_last; exact hu_last
            have heq : (fun j => mMid j + u j) = mMid := by
              ext j
              by_cases hj : j = Fin.last S
              · subst hj; simp [hu0]
              · simp [hu_zero j hj]
            rwa [heq]
          · let t : ℝ := 1 / 2 + u (Fin.last S) / (y₁ - y₂)
            have hdiv_le : |u (Fin.last S) / (y₁ - y₂)| ≤ 1 / 2 := by
              rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hdy))]
              simp only [rad] at hu_last
              linarith
            have ht0 : 0 ≤ t := by
              simp only [t]; linarith [(abs_le.mp hdiv_le).1]
            have ht1 : 0 ≤ 1 - t := by
              simp only [t]; linarith [(abs_le.mp hdiv_le).2]
            have hconv := convex_convexHull ℝ (monodCurve K '' Set.Icc a b) hm₁ hm₂ ht0 ht1 (by ring)
            refine Set.mem_of_eq_of_mem ?_ hconv
            ext j
            by_cases hj : j = Fin.last S
            · subst hj
              simp only [mMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁_eq, hy₂_eq, t]
              have hne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hdy
              field_simp [hne]
              ring
            · simp only [mMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_zero j hj, add_zero,
                hagree j hj]
              ring
        have hsum := (t01_monod_box_exact_characterization.2.1 (S + 1) (by omega) a b ha hab K hK hinj
          ε (fun j => by
            by_cases hj : j = Fin.last S
            · subst hj; simp only [ε, Pi.single_eq_same, rad]; exact div_nonneg (abs_nonneg _) (by norm_num)
            · simp [ε, Pi.single_eq_of_ne hj])).mp ⟨mMid, hmMid, hbox⟩
        have hsum_single : ∑ j : Fin (S + 1), boxWeight a b K j * ε j =
            boxWeight a b K (Fin.last S) * (|y₁ - y₂| / 2) := by
          rw [Finset.sum_eq_single (Fin.last S)]
          · simp [ε, rad]
          · intro j _ hj; simp [ε, Pi.single_eq_of_ne hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum_single] at hsum
        have hApos : 0 < boxWeight a b K (Fin.last S) := boxWeight_pos ha hab hK hinj (Fin.last S)
        simp only [M_last, le_div_iff₀ hApos]
        linarith
      -- Fiber measure upper bound
      have hfiber_le : ∀ x, volume (F x) ≤
          Set.indicator (monodHull a b K') (fun _ => ENNReal.ofReal M_last) x := by
        intro x
        by_cases hx : x ∈ monodHull a b K'
        · rw [Set.indicator_of_mem hx]
          by_cases hne : (F x).Nonempty
          · rcases hne with ⟨y₀, hy₀⟩
            have hsub : F x ⊆ Set.Icc (y₀ - M_last) (y₀ + M_last) := fun y hy => by
              have := hfiber_diam x y y₀ hy hy₀
              rw [abs_le] at this
              constructor <;> linarith
            -- Better: since F x is nonempty & bounded, take yInf = sInf (F x), then F x ⊆ [yInf, yInf + M_last]
            have hbdd_below : BddBelow (F x) := ⟨y₀ - M_last, fun y hy => (hsub hy).1⟩
            let yInf : ℝ := sInf (F x)
            have hsub2 : F x ⊆ Set.Icc yInf (yInf + M_last) := by
              intro y hy
              refine ⟨csInf_le hbdd_below hy, ?_⟩
              have hle : y - M_last ≤ yInf :=
                le_csInf ⟨y₀, hy₀⟩ fun z hz => by
                  have := (abs_le.mp (hfiber_diam x y z hy hz)).2; linarith
              linarith
            calc
              volume (F x) ≤ volume (Set.Icc yInf (yInf + M_last)) := measure_mono hsub2
              _ = ENNReal.ofReal ((yInf + M_last) - yInf) := Real.volume_Icc
              _ = ENNReal.ofReal M_last := by ring_nf
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
            exact bot_le
        · rw [Set.indicator_of_notMem hx]
          have hempty : F x = ∅ := by
            ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy; exact hx (hproj x y hy)
          rw [hempty, measure_empty]
      -- Upper bound
      have hupper : volume (monodHull a b K) ≤ ENNReal.ofReal (hypVandermonde a b K) := by
        rw [hvol_eq, htonelli]
        calc
          ∫⁻ x, volume (F x) ∂volume
            ≤ ∫⁻ x, Set.indicator (monodHull a b K') (fun _ => ENNReal.ofReal M_last) x ∂volume :=
              lintegral_mono hfiber_le
          _ = ENNReal.ofReal M_last * volume (monodHull a b K') := by
              rw [lintegral_indicator (monodHull_measurableSet a b K' ha hab hK'), lintegral_const,
                Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal M_last * ENNReal.ofReal (hypVandermonde a b K') := by
              gcongr; exact ih.2
          _ = ENNReal.ofReal (hypVandermonde a b K' * M_last) := by
              rw [← ENNReal.ofReal_mul (le_of_lt hM_last_pos), mul_comm]
          _ = ENNReal.ofReal (hypVandermonde a b K) := by rw [hW_step]
      -- Lower bound via Cavalieri + homothety
      have hlower :
          ENNReal.ofReal (hypVandermonde a b K / (Nat.factorial (S + 1) : ℝ)) ≤
            volume (monodHull a b K) := by
        -- Pick optimal vertical fiber xStar via T01 sufficiency
        let ε : Fin (S + 1) → ℝ := Pi.single (Fin.last S) (M_last / 2)
        have hsum1 : ∑ i : Fin (S + 1), boxWeight a b K i * ε i ≤ 1 := by
          rw [Finset.sum_eq_single (Fin.last S)]
          · simp only [ε, Pi.single_eq_same, M_last]
            have hA : boxWeight a b K (Fin.last S) ≠ 0 :=
              ne_of_gt (boxWeight_pos ha hab hK hinj (Fin.last S))
            field_simp [hA]
            exact le_rfl
          · intro j _ hj; simp [ε, Pi.single_eq_of_ne hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hex_box := (t01_monod_box_exact_characterization.2.1 (S + 1) (by omega) a b ha hab K hK hinj
          ε (fun j => by
            by_cases hj : j = Fin.last S
            · subst hj; simp [ε]; linarith
            · simp [ε, Pi.single_eq_of_ne hj])).mpr hsum1
        rcases hex_box with ⟨mStar, hmStar, hboxStar⟩
        let xStar : Fin S → ℝ := (e mStar).2
        let yStar : ℝ := (e mStar).1
        -- Every z ∈ M_prev has nonempty fiber F z
        have hfiber_ne : ∀ z ∈ monodHull a b K', (F z).Nonempty := by
          intro z hz
          let proj : (Fin (S + 1) → ℝ) →ₗ[ℝ] (Fin S → ℝ) :=
            { toFun := fun v i => v i.castSucc
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have himg : proj '' (monodCurve K '' Set.Icc a b) = monodCurve K' '' Set.Icc a b := by
            ext w; constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩
            · rintro ⟨r, hr, rfl⟩; exact ⟨monodCurve K r, ⟨r, hr, rfl⟩, rfl⟩
          have hconv : proj '' monodHull a b K = monodHull a b K' := by
            unfold monodHull; rw [LinearMap.image_convexHull, himg]
          rw [← hconv] at hz
          rcases hz with ⟨m, hm, hmz⟩
          refine ⟨m (Fin.last S), ⟨m, hm, ?_⟩⟩
          refine Prod.ext (by simp [e]) ?_
          ext i
          have h1 := congrFun hmz i
          simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.init, proj] using h1
        -- For every t ∈ (0, 1) and z ∈ M_prev, volume (F (t • xStar + (1 - t) • z)) ≥ t * M_last
        have hhomoth : ∀ t : ℝ, 0 < t → t < 1 → ∀ z ∈ monodHull a b K',
            ENNReal.ofReal (t * M_last) ≤ volume (F (t • xStar + (1 - t) • z)) := by
          intro t ht0 ht1 z hz
          rcases hfiber_ne z hz with ⟨y_z, m_z, hm_z, hm_ze⟩
          have hsub : Set.Icc (t * (yStar - M_last / 2) + (1 - t) * y_z)
              (t * (yStar + M_last / 2) + (1 - t) * y_z) ⊆ F (t • xStar + (1 - t) • z) := by
            intro y hy
            let u_val : ℝ := (y - (1 - t) * y_z) / t - yStar
            have hu_abs : |u_val| ≤ M_last / 2 := by
              simp only [u_val, abs_le]
              constructor
              · rw [le_sub_iff_add_le, le_div_iff₀ ht0]; linarith [hy.1]
              · rw [sub_le_iff_le_add, div_le_iff₀ ht0]; linarith [hy.2]
            let uVec : Fin (S + 1) → ℝ := Pi.single (Fin.last S) u_val
            have hm_u : (fun j => mStar j + uVec j) ∈ monodHull a b K :=
              hboxStar uVec fun j => by
                by_cases hj : j = Fin.last S
                · subst hj; simpa [uVec, ε] using hu_abs
                · simp [uVec, ε, Pi.single_eq_of_ne hj]
            have hm_comb : t • (fun j => mStar j + uVec j) + (1 - t) • m_z ∈ monodHull a b K :=
              convex_convexHull ℝ _ hm_u hm_z (le_of_lt ht0) (by linarith) (by ring)
            refine ⟨t • (fun j => mStar j + uVec j) + (1 - t) • m_z, hm_comb, ?_⟩
            refine Prod.ext ?_ ?_
            · have hyz : m_z (Fin.last S) = y_z := by
                have := congrArg Prod.fst hm_ze; simpa [e] using this
              have hys : mStar (Fin.last S) = yStar := rfl
              change (t * (mStar (Fin.last S) + uVec (Fin.last S)) + (1 - t) * m_z (Fin.last S)) = y
              rw [hyz, hys]
              simp only [uVec, Pi.single_eq_same, u_val]
              field_simp [ne_of_gt ht0]
              ring
            · ext i
              have hzi : m_z i.castSucc = z i := by
                have := congrFun (congrArg Prod.snd hm_ze) i
                simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.init] using this
              have hxi : mStar i.castSucc = xStar i := by
                simp [xStar, e, MeasurableEquiv.piFinSuccAbove, Fin.init]
              simp only [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
                MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, Fin.removeNth, Fin.succAbove_last,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul, uVec,
                Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, add_zero]
              rw [hzi, hxi]
          calc
            ENNReal.ofReal (t * M_last)
              = ENNReal.ofReal ((t * (yStar + M_last / 2) + (1 - t) * y_z) -
                  (t * (yStar - M_last / 2) + (1 - t) * y_z)) := by congr 1; ring
            _ = volume (Set.Icc (t * (yStar - M_last / 2) + (1 - t) * y_z)
                  (t * (yStar + M_last / 2) + (1 - t) * y_z)) := Real.volume_Icc.symm
            _ ≤ volume (F (t • xStar + (1 - t) • z)) := measure_mono hsub
        -- Apply layer-cake / Cavalieri to x ↦ (volume (F x)).toReal!
        have hF_meas : Measurable (fun x => volume (F x)) :=
          measurable_measure_prodMk_right hA_meas
        have hF_lt_top : ∀ x, volume (F x) < ⊤ := fun x => by
          refine lt_of_le_of_lt (hfiber_le x) ?_
          by_cases hx : x ∈ monodHull a b K'
          · rw [Set.indicator_of_mem hx]; exact ENNReal.ofReal_lt_top
          · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_lt_top
        let g : (Fin S → ℝ) → ℝ := fun x => (volume (F x)).toReal
        have hg_nn : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
        have hg_meas : Measurable g := hF_meas.ennreal_toReal
        have hlint_eq : ∫⁻ x, volume (F x) ∂volume = ∫⁻ x, ENNReal.ofReal (g x) ∂volume := by
          apply lintegral_congr
          intro x
          exact (ENNReal.ofReal_toReal (ne_of_lt (hF_lt_top x))).symm
        rw [hvol_eq, htonelli, hlint_eq, lintegral_eq_lintegral_meas_le volume
          (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable]
        -- Lower bound the layer-cake integral on (0, M_last)
        have hsub_int : ∫⁻ y in Set.Ioo (0 : ℝ) M_last, volume {x | y ≤ g x} ∂volume ≤
            ∫⁻ y in Set.Ioi (0 : ℝ), volume {x | y ≤ g x} ∂volume :=
          lintegral_mono_set Set.Ioo_subset_Ioi_self
        have hmeas_ge : ∀ y ∈ Set.Ioo (0 : ℝ) M_last,
            ENNReal.ofReal ((1 - y / M_last) ^ S) * volume (monodHull a b K') ≤
              volume {x | y ≤ g x} := by
          intro y hy
          let t := y / M_last
          have ht0 : 0 < t := div_pos hy.1 hM_last_pos
          have ht1 : t < 1 := (div_lt_one hM_last_pos).mpr hy.2
          have hsub_set : (fun z : Fin S → ℝ => t • xStar + (1 - t) • z) '' monodHull a b K' ⊆
              {x | y ≤ g x} := by
            rintro _ ⟨z, hz, rfl⟩
            change y ≤ (volume (F (t • xStar + (1 - t) • z))).toReal
            have h1 := hhomoth t ht0 ht1 z hz
            have htM : t * M_last = y := div_mul_cancel₀ y (ne_of_gt hM_last_pos)
            rw [htM] at h1
            have h2 := ENNReal.toReal_mono (ne_of_lt (hF_lt_top _)) h1
            rwa [ENNReal.toReal_ofReal (le_of_lt hy.1)] at h2
          have himg_vol :
              volume ((fun z : Fin S → ℝ => t • xStar + (1 - t) • z) '' monodHull a b K') =
                ENNReal.ofReal ((1 - t) ^ S) * volume (monodHull a b K') := by
            have htrans : (fun z : Fin S → ℝ => t • xStar + (1 - t) • z) '' monodHull a b K' =
                (fun w => (t • xStar) + w) '' ((1 - t) • monodHull a b K') := by
              ext w
              simp only [Set.mem_image, Set.mem_smul_set]
              constructor
              · rintro ⟨z, hz, rfl⟩; exact ⟨(1 - t) • z, ⟨z, hz, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
            have hadd_eq : volume ((fun w : Fin S → ℝ => (t • xStar) + w) '' ((1 - t) • monodHull a b K')) =
                volume ((1 - t) • monodHull a b K') := by
              have hpre : (fun w : Fin S → ℝ => (-(t • xStar)) + w) ⁻¹' ((1 - t) • monodHull a b K') =
                  (fun w : Fin S → ℝ => (t • xStar) + w) '' ((1 - t) • monodHull a b K') := by
                ext w; simp only [Set.mem_preimage, Set.mem_image]
                constructor
                · intro hw; exact ⟨-(t • xStar) + w, hw, by abel⟩
                · rintro ⟨u, hu, rfl⟩; simpa using hu
              rw [← hpre, MeasureTheory.measure_preimage_add]
            rw [htrans, hadd_eq, Measure.addHaar_smul volume (1 - t) (monodHull a b K')]
            simp [abs_of_pos (sub_pos.mpr ht1)]
          calc
            ENNReal.ofReal ((1 - t) ^ S) * volume (monodHull a b K')
              = volume ((fun z : Fin S → ℝ => t • xStar + (1 - t) • z) '' monodHull a b K') :=
                himg_vol.symm
            _ ≤ volume {x | y ≤ g x} := measure_mono hsub_set
        -- Integrate (1 - y/M_last)^S over (0, M_last) = M_last / (S + 1)
        have hbeta_real : ∫ y in (0 : ℝ)..M_last, (1 - y / M_last) ^ S = M_last / ((S + 1 : ℕ) : ℝ) := by
          have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) M_last,
              HasDerivAt (fun u => -(M_last / ((S + 1 : ℕ) : ℝ)) * (1 - u / M_last) ^ (S + 1))
                ((1 - y / M_last) ^ S) y := by
            intro y _
            have h1 : HasDerivAt (fun u : ℝ => 1 - u / M_last) (-(1 / M_last)) y := by
              have hsub := (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).div_const M_last)
              simpa using hsub
            have h2 := h1.pow (S + 1)
            have h3 := h2.const_mul (-(M_last / ((S + 1 : ℕ) : ℝ)))
            convert h3 using 1
            have hS1 : ((S + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hMne : M_last ≠ 0 := ne_of_gt hM_last_pos
            push_cast
            field_simp [hS1, hMne]
          have hint : IntervalIntegrable (fun y => (1 - y / M_last) ^ S) volume 0 M_last :=
            ((continuous_const.sub (continuous_id.div_const M_last)).pow S).intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
          have hMne : M_last ≠ 0 := ne_of_gt hM_last_pos
          simp [div_self hMne]
        have hbeta_enn : ∫⁻ y in Set.Ioo (0 : ℝ) M_last, ENNReal.ofReal ((1 - y / M_last) ^ S) ∂volume =
            ENNReal.ofReal (M_last / ((S + 1 : ℕ) : ℝ)) := by
          rw [← hbeta_real, intervalIntegral.integral_of_le (le_of_lt hM_last_pos),
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          have hnn : ∀ y ∈ Set.Ioo (0 : ℝ) M_last, 0 ≤ (1 - y / M_last) ^ S := fun y hy =>
            pow_nonneg (sub_nonneg.mpr (le_of_lt ((div_lt_one hM_last_pos).mpr hy.2))) S
          have hint : IntegrableOn (fun y => (1 - y / M_last) ^ S) (Set.Ioo 0 M_last) volume :=
            ((continuous_const.sub (continuous_id.div_const M_last)).pow S).continuousOn.integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))).symm
        have hchain : ENNReal.ofReal (M_last / ((S + 1 : ℕ) : ℝ)) * volume (monodHull a b K') ≤
            ∫⁻ y in Set.Ioo (0 : ℝ) M_last, volume {x | y ≤ g x} ∂volume := by
          have hmeas_fn : Measurable (fun y : ℝ => ENNReal.ofReal ((1 - y / M_last) ^ S)) :=
            Measurable.ennreal_ofReal (((continuous_const.sub (continuous_id.div_const M_last)).pow S).measurable)
          rw [← hbeta_enn, ← lintegral_mul_const (volume (monodHull a b K')) hmeas_fn]
          exact setLIntegral_mono' measurableSet_Ioo hmeas_ge
        calc
          ENNReal.ofReal (hypVandermonde a b K / (Nat.factorial (S + 1) : ℝ))
            = ENNReal.ofReal (M_last / ((S + 1 : ℕ) : ℝ)) *
                ENNReal.ofReal (hypVandermonde a b K' / (Nat.factorial S : ℝ)) := by
                rw [← ENNReal.ofReal_mul (div_nonneg (le_of_lt hM_last_pos) (by positivity))]
                congr 1
                rw [hW_step, Nat.factorial_succ, Nat.cast_mul]
                field_simp
                ring
          _ ≤ ENNReal.ofReal (M_last / ((S + 1 : ℕ) : ℝ)) * volume (monodHull a b K') := by
                gcongr; exact ih.1
          _ ≤ ∫⁻ y in Set.Ioo (0 : ℝ) M_last, volume {x | y ≤ g x} ∂volume := hchain
          _ ≤ ∫⁻ y in Set.Ioi (0 : ℝ), volume {x | y ≤ g x} ∂volume := hsub_int
      exact ⟨hlower, hupper⟩

/-! ## Part 2: Unconditional Hyperbolic Pfaffian Integral Evaluation -/

private lemma normMonodDeriv_integral_eq_one {θ : ℝ} :
    ∫ u in Set.Ioi (0 : ℝ), normMonodDeriv (Real.exp (-2 * θ)) u = 1 := by
  set a := Real.exp (-2 * θ)
  have ha : 0 < a := Real.exp_pos _
  let F : ℝ → ℝ := fun u => -(a / (u + a))
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (normMonodDeriv a u) u := by
    intro u hu
    have hpos : u + a ≠ 0 := ne_of_gt (add_pos (Set.mem_Ioi.mp hu) ha)
    have h1 : HasDerivAt (fun s => s + a) 1 u := (hasDerivAt_id u).add_const a
    have h2 : HasDerivAt (fun s => (s + a)⁻¹) (-(1 / (u + a) ^ 2)) u := by
      simpa [neg_div] using h1.fun_inv hpos
    have h3 := h2.const_mul (-a)
    convert h3 using 1
    · funext s; simp [F, div_eq_mul_inv]
    · unfold normMonodDeriv; ring
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have h1 : ContinuousAt F 0 :=
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simp)).neg
    exact h1.continuousWithinAt
  have htend : Tendsto F atTop (nhds 0) := by
    have hadd : Tendsto (fun u : ℝ => u + a) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun u : ℝ => a / (u + a)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hadd
    simpa [F] using hdiv.neg
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ normMonodDeriv a u := fun u hu =>
    div_nonneg (le_of_lt ha) (sq_nonneg _)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend
  have hF0 : F 0 = -1 := by simp [F, div_self (ne_of_gt ha)]
  rw [hint, hF0]
  ring

private lemma pfaffianIntegralEntry_eq {θ₁ θ₂ : ℝ} :
    pfaffianIntegralEntry θ₁ θ₂ = pfaffianEntry (θ₁ - θ₂) := by
  by_cases heq : θ₁ = θ₂
  · subst heq
    unfold pfaffianIntegralEntry pfaffianEntry
    simp
  · set a₁ := Real.exp (-2 * θ₁)
    set a₂ := Real.exp (-2 * θ₂)
    have ha₁ : 0 < a₁ := Real.exp_pos _
    have ha₂ : 0 < a₂ := Real.exp_pos _
    have hne_a : a₂ - a₁ ≠ 0 := by
      intro h0
      have : a₂ = a₁ := sub_eq_zero.mp h0
      have : -2 * θ₂ = -2 * θ₁ := Real.exp_injective this
      exact heq (by linarith)
    -- Antiderivative G(u) = (a₁ a₂ / (a₂ - a₁)) * (-1/(u+a₁) - 1/(u+a₂) - 2/(a₂-a₁) * log((u+a₁)/(u+a₂)))
    let G : ℝ → ℝ := fun u =>
      (a₁ * a₂ / (a₂ - a₁)) *
        (-(u + a₁)⁻¹ - (u + a₂)⁻¹ - (2 / (a₂ - a₁)) * Real.log ((u + a₁) / (u + a₂)))
    let integrand : ℝ → ℝ := fun u =>
      normMonodDeriv a₁ u * (a₂ / (u + a₂)) - normMonodDeriv a₂ u * (a₁ / (u + a₁))
    have hint_rewrite : ∀ u > 0,
        integrand u = a₁ * a₂ * (a₂ - a₁) / ((u + a₁) ^ 2 * (u + a₂) ^ 2) := by
      intro u hu
      unfold integrand normMonodDeriv
      have h1 : u + a₁ ≠ 0 := ne_of_gt (add_pos hu ha₁)
      have h2 : u + a₂ ≠ 0 := ne_of_gt (add_pos hu ha₂)
      field_simp [h1, h2]
      ring
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt G (integrand u) u := by
      intro u hu
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have h1 : u + a₁ ≠ 0 := ne_of_gt (add_pos hu_pos ha₁)
      have h2 : u + a₂ ≠ 0 := ne_of_gt (add_pos hu_pos ha₂)
      have hd1 : HasDerivAt (fun s => -(s + a₁)⁻¹) ((u + a₁) ^ 2)⁻¹ u := by
        have hinv := ((hasDerivAt_id u).add_const a₁).fun_inv h1
        have hneg := hinv.fun_neg
        convert hneg using 1
        · funext s; simp
        · simp [id_eq]; ring
      have hd2 : HasDerivAt (fun s => -(s + a₂)⁻¹) ((u + a₂) ^ 2)⁻¹ u := by
        have hinv := ((hasDerivAt_id u).add_const a₂).fun_inv h2
        have hneg := hinv.fun_neg
        convert hneg using 1
        · funext s; simp
        · simp [id_eq]; ring
      have hlog : HasDerivAt (fun s => Real.log ((s + a₁) / (s + a₂)))
          ((u + a₁)⁻¹ - (u + a₂)⁻¹) u := by
        have hl1 := ((hasDerivAt_id u).add_const a₁).log h1
        have hl2 := ((hasDerivAt_id u).add_const a₂).log h2
        have hsub := hl1.fun_sub hl2
        have heq_nbhd : (fun s => Real.log ((s + a₁) / (s + a₂))) =ᶠ[nhds u]
            (fun s => Real.log (s + a₁) - Real.log (s + a₂)) := by
          filter_upwards [Ioi_mem_nhds hu_pos] with s hs
          exact Real.log_div (ne_of_gt (add_pos hs ha₁)) (ne_of_gt (add_pos hs ha₂))
        have h' := hsub.congr_of_eventuallyEq heq_nbhd
        simpa [one_div] using h'
      have hd3 := (hd1.fun_add hd2).fun_sub (hlog.const_mul (2 / (a₂ - a₁)))
      have hdG := hd3.const_mul (a₁ * a₂ / (a₂ - a₁))
      have hGfun : (fun s => a₁ * a₂ / (a₂ - a₁) *
          (-(s + a₁)⁻¹ + -(s + a₂)⁻¹ - 2 / (a₂ - a₁) * Real.log ((s + a₁) / (s + a₂)))) = G := by
        funext s; simp only [G]; ring
      rw [hGfun] at hdG
      convert hdG using 1
      rw [hint_rewrite u hu_pos]
      field_simp [h1, h2, hne_a]
      ring
    have hcont : ContinuousWithinAt G (Set.Ici 0) 0 := by
      have hratio : ContinuousAt (fun u : ℝ => (u + a₁) / (u + a₂)) 0 :=
        (continuousAt_id.add continuousAt_const).div (continuousAt_id.add continuousAt_const)
          (by simp [ne_of_gt ha₂])
      have hlogc : ContinuousAt (fun u : ℝ => Real.log ((u + a₁) / (u + a₂))) 0 :=
        ContinuousAt.comp (g := Real.log)
          (Real.continuousAt_log (by simp [ne_of_gt ha₁, ne_of_gt ha₂])) hratio
      have hc : ContinuousAt G 0 :=
        continuousAt_const.mul
          ((((continuousAt_id.add continuousAt_const).inv₀ (by simp)).neg.sub
            ((continuousAt_id.add continuousAt_const).inv₀ (by simp))).sub
            (continuousAt_const.mul hlogc))
      exact hc.continuousWithinAt
    have htend : Tendsto G atTop (nhds 0) := by
      have ht1 : Tendsto (fun u : ℝ => -(u + a₁)⁻¹) atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := a₁)))
        simpa [Function.comp_def] using h.neg
      have ht2 : Tendsto (fun u : ℝ => (u + a₂)⁻¹) atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := a₂)))
        simpa [Function.comp_def] using h
      have hrat : Tendsto (fun u : ℝ => (u + a₁) / (u + a₂)) atTop (nhds 1) := by
        have h1 : Tendsto (fun u : ℝ => (1 + a₁ / u) / (1 + a₂ / u)) atTop (nhds 1) := by
          have ha1 : Tendsto (fun u : ℝ => 1 + a₁ / u) atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          have ha2 : Tendsto (fun u : ℝ => 1 + a₂ / u) atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          simpa [Pi.div_def] using ha1.div ha2 (by norm_num)
        refine h1.congr' ?_
        filter_upwards [(tendsto_atTop.mp (tendsto_id (α := ℝ))) 1] with u hu
        dsimp only [id_eq] at hu
        have hu0 : u ≠ 0 := by linarith
        have h2 : u + a₂ ≠ 0 := by linarith
        field_simp [hu0, h2]
      have ht3 : Tendsto (fun u : ℝ => Real.log ((u + a₁) / (u + a₂))) atTop (nhds 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
        simpa [Function.comp_def, Real.log_one] using this
      have hcomb := (ht1.sub ht2).sub (ht3.const_mul (2 / (a₂ - a₁)))
      simpa [G] using hcomb.const_mul (a₁ * a₂ / (a₂ - a₁))
    have hint_eq : ∫ u in Set.Ioi (0 : ℝ), integrand u = 0 - G 0 := by
      rcases lt_or_gt_of_ne hne_a.symm with hlt | hgt
      · have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ integrand u := fun u hu => by
          rw [hint_rewrite u (Set.mem_Ioi.mp hu)]
          exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt ha₁) (le_of_lt ha₂)) (le_of_lt hlt))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        exact integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend
      · have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ -integrand u := fun u hu => by
          rw [hint_rewrite u (Set.mem_Ioi.mp hu)]
          have : -(a₁ * a₂ * (a₂ - a₁) / ((u + a₁) ^ 2 * (u + a₂) ^ 2)) =
              a₁ * a₂ * (a₁ - a₂) / ((u + a₁) ^ 2 * (u + a₂) ^ 2) := by ring
          rw [this]
          exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt ha₁) (le_of_lt ha₂)) (by linarith))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hneg := integral_Ioi_of_hasDerivAt_of_nonneg (g := fun u => -G u) hcont.neg
          (fun u hu => (hderiv u hu).fun_neg) hnn (by simpa using htend.neg)
        rw [MeasureTheory.integral_neg] at hneg
        linarith
    change ∫ u in Set.Ioi (0 : ℝ), integrand u = pfaffianEntry (θ₁ - θ₂)
    rw [hint_eq]
    have hw_ne : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr heq
    have hG0 : 0 - G 0 = (a₂ + a₁) / (a₂ - a₁) - 2 * a₁ * a₂ * Real.log (a₂ / a₁) / (a₂ - a₁) ^ 2 := by
      simp only [G, zero_add]
      have hlog_inv : Real.log (a₁ / a₂) = -Real.log (a₂ / a₁) := by
        rw [Real.log_div (ne_of_gt ha₁) (ne_of_gt ha₂), Real.log_div (ne_of_gt ha₂) (ne_of_gt ha₁)]
        ring
      rw [hlog_inv]
      field_simp [ne_of_gt ha₁, ne_of_gt ha₂, hne_a]
      ring
    rw [hG0]
    unfold pfaffianEntry
    simp only [hw_ne, ↓reduceIte]
    set w := θ₁ - θ₂
    have he2w : a₂ / a₁ = Real.exp (2 * w) := by
      simp only [a₁, a₂, w, ← Real.exp_sub]; congr 1; ring
    have hlog2w : Real.log (a₂ / a₁) = 2 * w := by
      rw [he2w, Real.log_exp]
    rw [hlog2w]
    set e := Real.exp w
    have he_pos : 0 < e := Real.exp_pos w
    have he_ne : e ≠ 0 := ne_of_gt he_pos
    have ha₂_eq : a₂ = a₁ * e ^ 2 := by
      have : a₂ / a₁ = e ^ 2 := by
        rw [he2w, sq, ← Real.exp_add]; congr 1; ring
      rw [← this, mul_div_cancel₀ _ (ne_of_gt ha₁)]
    have he2_ne : e ^ 2 - 1 ≠ 0 := by
      intro h0
      have : a₂ - a₁ = 0 := by rw [ha₂_eq]; linear_combination a₁ * h0
      exact hne_a this
    have hLHS_e : (a₂ + a₁) / (a₂ - a₁) - 2 * a₁ * a₂ * (2 * w) / (a₂ - a₁) ^ 2 =
        (e ^ 2 + 1) / (e ^ 2 - 1) - 4 * w * e ^ 2 / (e ^ 2 - 1) ^ 2 := by
      rw [ha₂_eq]
      field_simp [ne_of_gt ha₁, he2_ne]
      ring
    rw [hLHS_e]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      have hsinh_ne : (e - e⁻¹) / 2 ≠ 0 := by
        intro h0
        have : e ^ 2 - 1 = 0 := by field_simp [he_ne] at h0; linarith
        exact he2_ne this
      change (e ^ 2 + 1) / (e ^ 2 - 1) - 4 * w * e ^ 2 / (e ^ 2 - 1) ^ 2 =
        (e + e⁻¹) / 2 / ((e - e⁻¹) / 2) - w / ((e - e⁻¹) / 2) ^ 2
      field_simp [he_ne, he2_ne, hsinh_ne]
      ring
    · have hneg : w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw_ne
      rw [abs_of_neg hneg, Real.cosh_neg, Real.sinh_neg, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      have hsinh_ne : (e - e⁻¹) / 2 ≠ 0 := by
        intro h0
        have : e ^ 2 - 1 = 0 := by field_simp [he_ne] at h0; linarith
        exact he2_ne this
      change (e ^ 2 + 1) / (e ^ 2 - 1) - 4 * w * e ^ 2 / (e ^ 2 - 1) ^ 2 =
        (-1) * ((e + e⁻¹) / 2 / -((e - e⁻¹) / 2) - (-w) / (-((e - e⁻¹) / 2)) ^ 2)
      field_simp [he_ne, he2_ne, hsinh_ne]
      ring

/-- Target 05 (Theorem 3.1(1)-(2), Eqs. (7), (9)-(11)): Exact finite volume sandwich
`W(θ) / S! ≤ Vol_S(M_S) ≤ W(θ)`, unconditional hyperbolic evaluation of the ordered
de Bruijn integral entries `P_{ij}` and odd border integrals, and closed-form Pfaffian
volume identity from the cyclic-curve/de Bruijn interface. -/
theorem t05_volume_sandwich_and_pfaffian_identity :
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) →
        hypVandermonde a b K / (Nat.factorial S : ℝ) ≤ monodVol a b K ∧
        monodVol a b K ≤ hypVandermonde a b K) ∧
    (∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
      pfaffianIntegralEntry θ₁ θ₂ = pfaffianEntry (θ₁ - θ₂)) ∧
    (∀ θ : ℝ, 0 < θ →
      ∫ u in Set.Ioi (0 : ℝ), normMonodDeriv (Real.exp (-2 * θ)) u = 1) ∧
    (∀ (S : ℕ), 1 ≤ S → ∀ (a b : ℝ), 0 < a → a < b →
      ∀ (K : Fin S → ℝ), (∀ i, 0 < K i) → StrictMono K →
      CyclicPfaffianInput S a b K →
        monodVol a b K =
          ((∏ i : Fin S, monodRange a b (K i)) / (Nat.factorial S : ℝ)) *
            |pfaffian (pfaffianMatrix (fun i => hypCoord a b (K i)))|) := by
  refine ⟨?_, fun _ _ _ _ => pfaffianIntegralEntry_eq, fun _ _ => normMonodDeriv_integral_eq_one, ?_⟩
  · intro S _ a b ha hab K hK
    by_cases hinj : Function.Injective K
    · rcases volume_monodHull_sandwich_aux S ha hab K hK hinj with ⟨hlo, hhi⟩
      have hW_nn : 0 ≤ hypVandermonde a b K := by
        unfold hypVandermonde
        apply mul_nonneg
        · exact Finset.prod_nonneg fun i _ => le_of_lt (monodRange_pos ha hab (hK i))
        · refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
          unfold tanhHalfAbs
          have hnn : 0 ≤ |hypCoord a b (K i) - hypCoord a b (K j)| / 2 := by positivity
          have hs : 0 ≤ Real.sinh (|hypCoord a b (K i) - hypCoord a b (K j)| / 2) := by
            rw [Real.sinh_eq]
            have : Real.exp (-(|hypCoord a b (K i) - hypCoord a b (K j)| / 2)) ≤
                Real.exp (|hypCoord a b (K i) - hypCoord a b (K j)| / 2) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith
          exact div_nonneg hs (le_of_lt (Real.cosh_pos _))
      have hfin : volume (monodHull a b K) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hhi ENNReal.ofReal_lt_top)
      unfold monodVol
      constructor
      · have := ENNReal.toReal_mono hfin hlo
        rwa [ENNReal.toReal_ofReal (div_nonneg hW_nn (by positivity))] at this
      · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
        rwa [ENNReal.toReal_ofReal hW_nn] at this
    · -- Non-injective case: both W(θ) and monodVol are 0!
      have hex : ∃ i j : Fin S, i < j ∧ K i = K j := by
        by_contra h
        apply hinj
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h ⟨i, j, hlt, hij⟩
        · exact h ⟨j, i, hgt, hij.symm⟩
      rcases hex with ⟨i, j, hij, hKij⟩
      have hW0 : hypVandermonde a b K = 0 := by
        unfold hypVandermonde
        have h0 : ∏ i' : Fin S, ∏ j' ∈ Finset.univ.filter (fun j' => i' < j'),
            tanhHalfAbs (hypCoord a b (K i') - hypCoord a b (K j')) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
          simp [hKij, tanhHalfAbs]
        rw [h0, mul_zero]
      have hvol0 : monodVol a b K = 0 := by
        unfold monodVol
        let sub : Submodule ℝ (Fin S → ℝ) :=
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin S => ℝ) i -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin S => ℝ) j)
        have hproper : sub ≠ ⊤ := by
          intro htop
          have hmem : (Pi.single (M := fun _ : Fin S => ℝ) i (1 : ℝ)) ∈ sub := by rw [htop]; trivial
          change (Pi.single (M := fun _ : Fin S => ℝ) i (1 : ℝ)) i -
            (Pi.single (M := fun _ : Fin S => ℝ) i (1 : ℝ)) j = 0 at hmem
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'] at hmem
        have hsub : monodHull a b K ⊆ (sub : Set (Fin S → ℝ)) := by
          refine convexHull_min ?_ sub.convex
          rintro _ ⟨r, _, rfl⟩
          change monod (K i) r - monod (K j) r = 0
          rw [hKij, sub_self]
        have hmeas0 : volume (monodHull a b K) = 0 :=
          measure_mono_null hsub (Measure.addHaar_submodule volume sub hproper)
        rw [hmeas0, ENNReal.toReal_zero]
      rw [hW0, hvol0]
      simp
  · intro S _ a b _ _ K _ _ hInput
    rw [hInput.vol_eq_pfaffian_integral]
    have hmat : pfaffianIntegralMatrix (fun i => hypCoord a b (K i)) =
        pfaffianMatrix (fun i => hypCoord a b (K i)) := by
      ext i j
      simp only [pfaffianIntegralMatrix, pfaffianMatrix, Matrix.of_apply]
      split_ifs with hi hj
      · exact pfaffianIntegralEntry_eq
      · exact normMonodDeriv_integral_eq_one
      · rw [normMonodDeriv_integral_eq_one]
      · rfl
    rw [hmat]

end PlanktonZolotarev
