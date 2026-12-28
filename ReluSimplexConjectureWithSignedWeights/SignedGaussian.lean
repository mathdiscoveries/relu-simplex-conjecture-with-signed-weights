/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Gaussian
public import ReluSimplexConjectureWithSignedWeights.Atoms

/-!
# Gaussian representation for finite signed measures

For each pair of sphere-supported finite measures, the product of two
rectified projections is bounded by the squared input norm. The resulting
bilinear identity extends by subtraction to both Jordan parts.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {μ ν : Measure (Euc d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The integrated feature for a finite positive measure on the direction space. -/
def feature (μ : Measure (Euc d)) (X : Euc d) : ℝ :=
  ∫ v, max (inner ℝ v X) 0 ∂μ

theorem relu_norm_le {u : Euc d} (hu : ‖u‖ = 1) (X : Euc d) :
    ‖max (inner ℝ u X) 0‖ ≤ ‖X‖ := by
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (by simpa [hu] using abs_real_inner_le_norm u X))
    (norm_nonneg _)

theorem feature_memLp (hμ : ∀ᵐ u ∂μ, ‖u‖ = 1) :
    MemLp (feature μ) 2 (stdGaussian (Euc d)) := by
  have hm : StronglyMeasurable (feature μ) :=
    StronglyMeasurable.integral_prod_right (by unfold Function.uncurry; fun_prop)
  refine (IsGaussian.memLp_two_id.norm.mul_const (μ.real Set.univ)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with X
  exact norm_integral_le_of_norm_le_const (hμ.mono (fun u hu => relu_norm_le hu X))

theorem kernel_integrable (hμ : ∀ᵐ u ∂μ, ‖u‖ = 1) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    Integrable (fun z => kernel (inner ℝ z.1 z.2)) (μ.prod ν) := by
  apply (integrable_const (1 / 2 : ℝ)).mono' (continuous_kernel.comp
    (continuous_fst.inner continuous_snd)).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
    Measure.quasiMeasurePreserving_snd.ae hν] with z hz hw
  obtain ⟨hl, hr⟩ := kernel_range (unit_inner hz hw)
  rwa [Function.comp_apply, Real.norm_of_nonneg hl]

theorem feature_product (hd : 1 ≤ d) (hμ : ∀ᵐ u ∂μ, ‖u‖ = 1) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    (∫ u, ∫ v, kernel (inner ℝ u v) ∂ν ∂μ) =
      ∫ X, feature μ X * feature ν X ∂stdGaussian (Euc d) := by
  let f := fun (z : Euc d × Euc d) (X : Euc d) =>
    max (inner ℝ z.1 X) 0 * max (inner ℝ z.2 X) 0
  have hh : ∀ᵐ z ∂μ.prod ν, ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hν)
  have hi : Integrable (Function.uncurry f) ((μ.prod ν).prod (stdGaussian (Euc d))) := by
    refine (IsGaussian.memLp_two_id.norm.integrable_sq.comp_snd (μ.prod ν)).mono'
      (by unfold Function.uncurry f; fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with z hz
    rw [Function.uncurry_apply_pair, norm_mul, sq]
    exact mul_le_mul (relu_norm_le hz.1 _) (relu_norm_le hz.2 _) (norm_nonneg _) (norm_nonneg _)
  rw [← integral_prod _ (kernel_integrable hμ hν)]
  refine Eq.trans (b := ∫ z, ∫ X, f z X ∂stdGaussian (Euc d) ∂μ.prod ν) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [hh] with z hz
    exact (gaussian_kernel d hd z.1 z.2 hz.1 hz.2).symm
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with X
  exact integral_prod_mul (fun u => max (inner ℝ u X) 0) (fun v => max (inner ℝ v X) 0)

theorem signed_gaussian (hd : 1 ≤ d) (ρ : SignedMeasure (Euc d))
    (hρ : ∀ᵐ v ∂ρ.totalVariation, ‖v‖ = 1) :
    signedIntegral ρ (fun u => signedIntegral ρ (fun v => kernel (inner ℝ u v))) =
      ∫ X, (signedIntegral ρ (fun v => max (inner ℝ v X) 0)) ^ 2 ∂stdGaussian (Euc d) := by
  rw [SignedMeasure.totalVariation, ae_add_measure_iff] at hρ
  obtain ⟨hp, hn⟩ := hρ
  have h1 := feature_memLp hp
  have h2 := feature_memLp hn
  unfold signedIntegral
  rw [integral_sub (kernel_integrable hp hp).integral_prod_left
      (kernel_integrable hp hn).integral_prod_left,
    integral_sub (kernel_integrable hn hp).integral_prod_left
      (kernel_integrable hn hn).integral_prod_left,
    feature_product hd hp hp, feature_product hd hp hn,
    feature_product hd hn hp, feature_product hd hn hn]
  erw [← integral_sub (h1.integrable_mul h1) (h1.integrable_mul h2),
    ← integral_sub (h2.integrable_mul h1) (h2.integrable_mul h2),
    ← integral_sub ((h1.integrable_mul h1).sub (h1.integrable_mul h2))
      ((h2.integrable_mul h1).sub (h2.integrable_mul h2))]
  apply integral_congr_ae
  filter_upwards with X
  simp only [Pi.mul_apply, Pi.sub_apply, feature]
  ring

end ReLUSimplex
end
