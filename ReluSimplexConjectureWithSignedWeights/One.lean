/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Extremal
public import ReluSimplexConjectureWithSignedWeights.SignedGaussian

/-!
# A single positive site

Test against the feature at the positive site itself. Strict monotonicity
of the kernel forces equality to concentrate both Jordan parts there.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

theorem feature_test (hd : 1 ≤ d) (ρ : SignedMeasure (Euc d))
    (hρ : ∀ᵐ v ∂ρ.totalVariation, ‖v‖ = 1) {u : Euc d} (hu : ‖u‖ = 1) :
    2 * signedIntegral ρ (fun v => kernel (inner ℝ u v)) ≤
      signedIntegral ρ (fun v => signedIntegral ρ (fun w => kernel (inner ℝ v w))) + 1 / 2 := by
  rw [signed_gaussian hd ρ hρ]
  rw [SignedMeasure.totalVariation, ae_add_measure_iff] at hρ
  obtain ⟨hp, hn⟩ := hρ
  have hδ : ∀ᵐ v ∂Measure.dirac u, ‖v‖ = 1 := by simp [hu]
  have he := feature_product hd hδ hδ
  have he₁ := feature_product hd hδ hp
  have he₂ := feature_product hd hδ hn
  rw [integral_dirac, integral_dirac, unit_self hu, kernel_one] at he
  rw [integral_dirac] at he₁ he₂
  let F := feature ρ.toJordanDecomposition.posPart
  let G := feature ρ.toJordanDecomposition.negPart
  let H := feature (Measure.dirac u)
  have hF := feature_memLp hp
  have hG := feature_memLp hn
  have hH := feature_memLp hδ
  change 2 * ((∫ v, kernel (inner ℝ u v) ∂ρ.toJordanDecomposition.posPart) -
    ∫ v, kernel (inner ℝ u v) ∂ρ.toJordanDecomposition.negPart) ≤
      (∫ X, (F X - G X)^2 ∂stdGaussian (Euc d)) + 1 / 2
  rw [he₁, he₂, he, ← integral_sub (show Integrable (fun X => H X * F X) _
    from hH.integrable_mul hF) (show Integrable (fun X => H X * G X) _
    from hH.integrable_mul hG), ← integral_const_mul,
    ← integral_add (show Integrable (fun X => (F X - G X)^2) _ from (hF.sub hG).integrable_sq)
      (show Integrable (fun X => H X * H X) _ from hH.integrable_mul hH)]
  refine integral_mono (((hH.integrable_mul hF).sub (hH.integrable_mul hG)).const_mul _)
    ((hF.sub hG).integrable_sq.add (hH.integrable_mul hH)) ?_
  intro X
  change 2 * (H X * F X - H X * G X) ≤ (F X - G X)^2 + H X * H X
  nlinarith [sq_nonneg (F X - G X - H X)]

theorem signedIndicator (ρ : SignedMeasure (Euc d)) {S : Set (Euc d)} (hS : MeasurableSet S) :
    signedIntegral ρ (S.indicator (fun _ => 1)) = ρ S := by
  conv_rhs => rw [← ρ.toSignedMeasure_toJordanDecomposition]
  erw [signedIntegral, integral_indicator_one hS, integral_indicator_one hS]
  simp [JordanDecomposition.toSignedMeasure, hS]

theorem supported_point (ρ : SignedMeasure (Euc d)) (hm : ρ Set.univ = 1)
    {u : Euc d} (hp : ∀ᵐ v ∂ρ.toJordanDecomposition.posPart, v = u)
    (hn : ∀ᵐ v ∂ρ.toJordanDecomposition.negPart, v = u) :
    ρ = (Measure.dirac u).toSignedMeasure := by
  ext S hS
  rw [← signedIndicator ρ hS, signedIntegral,
    integral_congr_ae (hp.mono (fun v hv => congrArg (S.indicator (fun _ => (1 : ℝ))) hv)),
    integral_congr_ae (hn.mono (fun v hv => congrArg (S.indicator (fun _ => (1 : ℝ))) hv))]
  rw [← signedIntegral_one, signedIntegral] at hm
  by_cases h : u ∈ S
  · simp [hS, Measure.real, Measure.dirac_apply' _ hS, h] at hm ⊢
    exact hm
  · simp [hS, Measure.real, Measure.dirac_apply' _ hS, h]

/-- The signed inequality and its complete equality criterion for budget one. -/
theorem one_signed_bound (hd : 1 ≤ d) (ρ : SignedMeasure (Euc d)) (hρ : Admissible 1 ρ) :
    let Q := signedIntegral ρ (fun u => signedIntegral ρ (fun v => kernel (inner ℝ u v)))
    simplexEnergy 1 ≤ Q ∧ (Q = simplexEnergy 1 ↔ Extremal 1 ρ) := by
  obtain ⟨hm, hunit, S, hcard, hs⟩ := hρ
  obtain ⟨hp, hn⟩ := ae_add_measure_iff.mp hunit
  have hm' := (signedIntegral_one ρ).trans hm
  unfold signedIntegral at hm'
  have : (ae ρ.toJordanDecomposition.posPart).NeBot := by
    apply ae_neBot.mpr
    intro hz
    rw [hz, integral_zero_measure] at hm'
    linarith [integral_nonneg (μ := ρ.toJordanDecomposition.negPart) (fun _ => one_pos.le : ∀ _ : Euc d, (0 : ℝ) ≤ 1)]
  obtain ⟨u, hu, huS⟩ := (hp.and hs).exists
  have hp' : ∀ᵐ v ∂ρ.toJordanDecomposition.posPart, v = u :=
    hs.mono fun v hv => Finset.card_le_one.mp hcard v hv u huS
  let f := fun v => kernel (inner ℝ u v)
  have hi : Integrable f ρ.toJordanDecomposition.negPart := by
    refine (integrable_const (1/2 : ℝ)).mono' (continuous_kernel.comp
      (continuous_const.inner continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hn] with v hv
    obtain ⟨hl, hr⟩ := kernel_range (unit_inner hu hv)
    exact (Real.norm_of_nonneg hl).le.trans hr
  have hb : f ≤ᵐ[ρ.toJordanDecomposition.negPart] (fun _ => (1/2 : ℝ)) :=
    hn.mono fun _ hv => (kernel_range (unit_inner hu hv)).2
  have hm2 : (∫ _ : Euc d, (1/2 : ℝ) ∂ρ.toJordanDecomposition.posPart) -
      (∫ _ : Euc d, (1/2 : ℝ) ∂ρ.toJordanDecomposition.negPart) = 1/2 := by
    simp only [integral_const, smul_eq_mul] at hm' ⊢
    linarith
  have ht := feature_test hd ρ hunit hu
  have he : (∫ v, kernel (inner ℝ u v) ∂ρ.toJordanDecomposition.posPart) =
      ∫ _ : Euc d, (1/2 : ℝ) ∂ρ.toJordanDecomposition.posPart := by
    apply integral_congr_ae
    filter_upwards [hp'] with v hv
    rw [hv, unit_self hu, kernel_one]
  rw [signedIntegral, he] at ht
  have hh := integral_mono_ae hi (integrable_const _) hb
  change (1/2 : ℝ) ≤ _ ∧ (_ = (1/2 : ℝ) ↔ _)
  unfold f at hh
  refine ⟨by linarith, ?_, fun h => h.energy_eq le_rfl⟩
  intro h
  have heq := (integral_eq_iff_of_ae_le hi (integrable_const _) hb).mp
    (by unfold f; linarith)
  have hn' : ∀ᵐ v ∂ρ.toJordanDecomposition.negPart, v = u := by
    filter_upwards [hn, heq] with v hv hv'
    have he' : inner ℝ u v = 1 := kernel_strictMono.injOn (unit_inner hu hv)
      ⟨by norm_num, le_rfl⟩ (hv'.trans kernel_one.symm)
    have hm0 := norm_sub_sq_real u v
    rw [hu, hv, he'] at hm0
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖u-v‖ = 0))).symm
  refine ⟨fun _ => u, ⟨fun _ => hu, fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩,
    0, le_rfl, fun _ => rfl, ?_⟩
  simp [atoms, supported_point ρ hm hp' hn']

end ReLUSimplex
end
