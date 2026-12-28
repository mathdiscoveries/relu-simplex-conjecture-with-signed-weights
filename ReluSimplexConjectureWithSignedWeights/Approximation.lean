/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.SignedGaussian
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Finite approximations preserving the positive budget

A single sphere-valued simple function moves both Jordan parts. Its fibers
carry the net masses of a finite list. Dominated convergence in Gaussian
input space transfers uniform lower bounds to the original measure.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ}

theorem simple_sum (T : SimpleFunc (Euc d) (Euc d)) (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (f : Euc d → ℝ) (hf : Continuous f) :
    (∫ v, f (T v) ∂μ) = ∑ a ∈ T.range, μ.real (T ⁻¹' {a}) * f a := by
  have hm : (μ.map T) = ∑ a ∈ T.range, μ (T ⁻¹' {a}) • Measure.dirac a :=
    (Measure.ae_mem_finset_iff_map_eq_sum_dirac T.measurable.aemeasurable).mp
      (Eventually.of_forall T.mem_range_self)
  rw [← integral_map_of_stronglyMeasurable T.measurable hf.stronglyMeasurable, hm,
    integral_finsetSum_measure (fun a _ => (integrable_dirac (by simp)).smul_measure
      (measure_ne_top μ _))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]

theorem simple_list (T : SimpleFunc (Euc d) (Euc d)) (ht : ∀ v, ‖T v‖ = 1)
    (ρ : SignedMeasure (Euc d)) (hρ : Admissible p ρ) :
    ∃ (v : Fin T.range.card → Euc d) (x : Fin T.range.card → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∑ i, x i) = 1 ∧ (Finset.univ.filter (fun i => 0 < x i)).card ≤ p ∧
      ∀ f : Euc d → ℝ, Continuous f → signedIntegral ρ (fun a => f (T a)) = ∑ i, x i * f (v i) := by
  let v := fun i : Fin T.range.card => (T.range.equivFin.symm i).val
  let w := fun a : Euc d => ρ.toJordanDecomposition.posPart.real (T ⁻¹' {a}) -
      ρ.toJordanDecomposition.negPart.real (T ⁻¹' {a})
  let x := fun i => w (v i)
  have hf (f : Euc d → ℝ) (hf : Continuous f) :
      signedIntegral ρ (fun a => f (T a)) = ∑ i, x i * f (v i) := by
    rw [signedIntegral, simple_sum _ _ _ hf, simple_sum _ _ _ hf,
      ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort,
      ← Equiv.sum_comp T.range.equivFin.symm]
    exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
  obtain ⟨hm, _, S, hc, hs⟩ := hρ
  refine ⟨v, x, ?_, ?_, ?_, hf⟩
  · intro i
    obtain ⟨a, ha⟩ := SimpleFunc.mem_range.mp (T.range.equivFin.symm i).property
    exact (congrArg norm ha.symm).trans (ht a)
  · simpa [signedIntegral_one, hm] using (hf (fun _ => 1) continuous_const).symm
  · refine (Finset.card_le_card_of_injOn (t := S.image T) v ?_ ?_).trans
      (Finset.card_image_le.trans hc)
    · intro i hi
      have h : 0 < w (v i) := (Finset.mem_filter.mp hi).2
      by_contra ha
      have hz : ρ.toJordanDecomposition.posPart (T ⁻¹' {v i}) = 0 := by
        refine measure_mono_null (t := {a | ¬a ∈ S}) ?_ (ae_iff.mp hs)
        intro a hva hsa
        exact ha (Finset.mem_image.mpr ⟨a, hsa, hva⟩)
      unfold w at h
      rw [measureReal_def, hz, ENNReal.toReal_zero] at h
      exact (sub_nonpos.mpr measureReal_nonneg).not_gt h
    · exact (Subtype.val_injective.comp T.range.equivFin.symm.injective).injOn

theorem transfer_bound (hd : 1 ≤ d) (ρ : SignedMeasure (Euc d)) (hρ : Admissible p ρ) (B : ℝ)
    (hB : ∀ (n : ℕ) (v : Fin n → Euc d) (x : Fin n → ℝ), (∀ i, ‖v i‖ = 1) →
      (∑ i, x i) = 1 → (Finset.univ.filter (fun i => 0 < x i)).card ≤ p → B ≤ energy v x) :
    B ≤ signedIntegral ρ (fun u => signedIntegral ρ (fun v => kernel (inner ℝ u v))) := by
  rw [signed_gaussian hd ρ hρ.2.1]
  let S := {v : Euc d | ‖v‖ = 1}
  let u := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1 : ℝ)
  have hu : u ∈ S := by simp [S,u]
  let T := SimpleFunc.approxOn id measurable_id S u hu
  have ht (n : ℕ) (v : Euc d) : ‖T n v‖ = 1 := SimpleFunc.approxOn_mem measurable_id hu n v
  let F := fun n (X : Euc d) => signedIntegral ρ (fun v => max (inner ℝ (T n v) X) 0)
  have hrep (n : ℕ) : Continuous (F n) ∧ B ≤ ∫ X, F n X ^ 2 ∂stdGaussian (Euc d) := by
    obtain ⟨v,x,hv,hx,hc,he⟩ := simple_list (T n) (ht n) ρ hρ
    have hfun : F n = fun X => ∑ i, x i * max (inner ℝ (v i) X) 0 := by
      funext X
      exact he (fun a => max (inner ℝ a X) 0) (by fun_prop)
    rw [hfun, gaussian_energy _ d hd v x hv]
    exact ⟨by fun_prop, hB _ v x hv hx hc⟩
  let c := ρ.toJordanDecomposition.posPart.real Set.univ + ρ.toJordanDecomposition.negPart.real Set.univ
  have hb (n : ℕ) (X : Euc d) : ‖F n X ^ 2‖ ≤ ‖X‖ ^ 2 * c ^ 2 := by
    rw [norm_pow, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold c F signedIntegral
    rw [mul_add]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun v => relu_norm_le (ht n v) X)
  have hlim (X : Euc d) (μ : Measure (Euc d)) [IsFiniteMeasure μ]
      (hμ : ∀ᵐ v ∂μ, ‖v‖ = 1) :
      Tendsto (fun n => ∫ v, max (inner ℝ (T n v) X) 0 ∂μ) atTop (𝓝 (feature μ X)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖X‖) ?_
      (integrable_const _) (fun n => Eventually.of_forall fun v => relu_norm_le (ht n v) X) ?_
    · intro n
      have := (T n).measurable
      fun_prop
    · filter_upwards [hμ] with v hv
      have htv : Tendsto (fun n => T n v) atTop (𝓝 v) :=
        SimpleFunc.tendsto_approxOn measurable_id hu (subset_closure (show v ∈ S from hv))
      exact (show Continuous (fun a => max (inner ℝ a X) 0) by fun_prop).continuousAt.tendsto.comp htv
  obtain ⟨hp, hn⟩ := ae_add_measure_iff.mp hρ.2.1
  refine ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (F := fun n X => F n X ^ 2) (fun X => ‖X‖ ^ 2 * c ^ 2)
    (fun n => ((hrep n).1.pow 2).aestronglyMeasurable)
    (IsGaussian.memLp_two_id.norm.integrable_sq.mul_const _) (fun n => Eventually.of_forall (hb n))
    (Eventually.of_forall fun X => ((hlim X _ hp).sub (hlim X _ hn)).pow 2))
      (Eventually.of_forall fun n => (hrep n).2)

end ReLUSimplex
end
