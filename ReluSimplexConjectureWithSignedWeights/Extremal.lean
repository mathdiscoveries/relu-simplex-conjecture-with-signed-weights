/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Atoms

/-!
# Energy of the proposed equality measures

Reflection changes the kernel by a linear term, whose sum over a centered
simplex vanishes. The signed integral calculation works even with zero
reflection coefficient.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Real
open scoped NNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ}

theorem kernel_reflect (t : ℝ) : kernel (-t) = kernel t - t / 2 := by
  unfold kernel
  rw [arccos_neg, neg_sq]
  field_simp
  ring

theorem uniform_positivePart (u : Fin p → Euc d) :
    (positivePart u (fun _ => (p : ℝ)⁻¹)).toSignedMeasure = atoms u (fun _ => (p : ℝ)⁻¹) := by
  rw [positivePart_signed, atoms]
  simp only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)]

theorem reflection_integral (u : Fin p → Euc d) (τ : ℝ) (ht : 0 ≤ τ) (f : Euc d → ℝ) :
    signedIntegral ((1 + τ) • atoms u (fun _ => (p : ℝ)⁻¹) -
      τ • atoms (fun i => -u i) (fun _ => (p : ℝ)⁻¹)) f =
      (1 + τ) * (∑ i, (p : ℝ)⁻¹ * f (u i)) - τ * (∑ i, (p : ℝ)⁻¹ * f (-u i)) := by
  let a : ℝ≥0 := ⟨1 + τ, by positivity⟩
  let b : ℝ≥0 := ⟨τ, ht⟩
  let μ := positivePart u (fun _ => (p : ℝ)⁻¹)
  let ν := positivePart (fun i => -u i) (fun _ => (p : ℝ)⁻¹)
  have he : (a • μ).toSignedMeasure - (b • ν).toSignedMeasure =
      (1 + τ) • atoms u (fun _ => (p : ℝ)⁻¹) -
      τ • atoms (fun i => -u i) (fun _ => (p : ℝ)⁻¹) := by
    simp only [Measure.toSignedMeasure_smul, μ, ν, uniform_positivePart, NNReal.smul_def]
    rfl
  rw [← he, signedIntegral_sub (positivePart_integrable _ _ _).smul_measure_nnreal
    (positivePart_integrable _ _ _).smul_measure_nnreal, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  simp only [positivePart_integral, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹),
    NNReal.smul_def, smul_eq_mul]
  rfl

theorem reflected_sum (u : Fin p → Euc d) (hc : ∑ i, u i = 0) (v : Euc d) :
    (∑ i, (p : ℝ)⁻¹ * kernel (-inner ℝ v (u i))) =
      ∑ i, (p : ℝ)⁻¹ * kernel (inner ℝ v (u i)) := by
  simp only [kernel_reflect, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← inner_sum, hc, inner_zero_right, zero_div, sub_zero]

theorem Extremal.energy_eq {ρ : SignedMeasure (Euc d)} (hρ : Extremal p ρ) (hp : 1 ≤ p) :
    signedIntegral ρ (fun u => signedIntegral ρ (fun v => kernel (inner ℝ u v))) =
      simplexEnergy p := by
  obtain ⟨u, hu, τ, ht, ht', rfl⟩ := hρ
  by_cases h : p ≤ 2
  · rw [ht' h, zero_smul, sub_zero, add_zero, one_smul, atoms_energy, hu.uniform_energy hp]
  have hc := hu.centered (by omega)
  have he (v : Euc d) :
      signedIntegral ((1 + τ) • atoms u (fun _ => (p : ℝ)⁻¹) -
        τ • atoms (fun i => -u i) (fun _ => (p : ℝ)⁻¹)) (fun w => kernel (inner ℝ v w)) =
        ∑ i, (p : ℝ)⁻¹ * kernel (inner ℝ v (u i)) := by
    rw [reflection_integral _ _ ht]
    simp only [inner_neg_right, reflected_sum u hc]
    ring
  simp_rw [he]
  rw [reflection_integral _ _ ht, ← hu.uniform_energy hp]
  simp only [inner_neg_left, reflected_sum u hc, energy, mul_assoc, ← Finset.mul_sum]
  ring

end ReLUSimplex
end
