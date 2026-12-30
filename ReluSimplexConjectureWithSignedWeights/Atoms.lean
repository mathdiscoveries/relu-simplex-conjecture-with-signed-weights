/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Positive
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Passing from lists to signed measures

The two raw sums of positive and negative weights may overlap. Jordan
subtraction removes the common mass without changing integrals, so the
list budget also bounds the size of the support of the positive Jordan part
after cancellation.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory
open scoped NNReal Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n d p : ℕ}

/-- Raw measure of the positive entries of a list, before cancellations. -/
def positivePart (v : Fin n → Euc d) (x : Fin n → ℝ) : Measure (Euc d) :=
  ∑ i, (x i).toNNReal • Measure.dirac (v i)

instance (v : Fin n → Euc d) (x : Fin n → ℝ) : IsFiniteMeasure (positivePart v x) := by
  unfold positivePart
  infer_instance

theorem positivePart_integrable (v : Fin n → Euc d) (x : Fin n → ℝ) (f : Euc d → ℝ) :
    Integrable f (positivePart v x) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (by simp)).smul_measure_nnreal

theorem positivePart_integral (v : Fin n → Euc d) (x : Fin n → ℝ) (f : Euc d → ℝ) :
    (∫ a, f a ∂positivePart v x) = ∑ i, ((x i).toNNReal : ℝ) * f (v i) := by
  rw [positivePart, integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by simp)).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]

theorem positivePart_signed (v : Fin n → Euc d) (x : Fin n → ℝ) :
    (positivePart v x).toSignedMeasure =
      ∑ i, ((x i).toNNReal : ℝ) • (Measure.dirac (v i)).toSignedMeasure := by
  suffices ∀ s : Finset (Fin n), (∑ i ∈ s, (x i).toNNReal • Measure.dirac (v i)).toSignedMeasure =
      ∑ i ∈ s, ((x i).toNNReal : ℝ) • (Measure.dirac (v i)).toSignedMeasure from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Measure.toSignedMeasure_congr (Finset.sum_insert (f := fun j => (x j).toNNReal • Measure.dirac (v j)) hi), Finset.sum_insert hi, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_smul, ih, NNReal.smul_def]

theorem split_coeff (r : ℝ) : (r.toNNReal : ℝ) - ((-r).toNNReal : ℝ) = r := by
  rcases le_total 0 r with h | h
  · simp [h, neg_nonpos.mpr h]
  · simp [h, neg_nonneg.mpr h]

theorem atoms_split (v : Fin n → Euc d) (x : Fin n → ℝ) :
    atoms v x = (positivePart v x).toSignedMeasure - (positivePart v (-x)).toSignedMeasure := by
  rw [positivePart_signed, positivePart_signed, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext S hS
  simp only [Pi.neg_apply, smul_apply, sub_apply, smul_eq_mul,
    ← sub_mul, split_coeff]

theorem signedIntegral_sub {μ ν : Measure (Euc d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Euc d → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) f =
      (∫ a, f a ∂μ) - ∫ a, f a ∂ν := by
  have he : μ + (ν - μ) = (μ - ν) + ν := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add, ← sub_eq_sub_iff_add_eq_add]
    exact Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub
  have hh := congrArg (fun ρ : Measure (Euc d) => ∫ a, f a ∂ρ) he
  rw [integral_add_measure hμ (hν.mono_measure Measure.sub_le),
    integral_add_measure (hμ.mono_measure Measure.sub_le) hν] at hh
  rw [signedIntegral, Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  linarith

theorem atoms_integral (v : Fin n → Euc d) (x : Fin n → ℝ) (f : Euc d → ℝ) :
    signedIntegral (atoms v x) f = ∑ i, x i * f (v i) := by
  rw [atoms_split, signedIntegral_sub (positivePart_integrable _ _ _)
    (positivePart_integrable _ _ _), positivePart_integral, positivePart_integral,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, ← sub_mul, split_coeff]

theorem atoms_energy (v : Fin n → Euc d) (x : Fin n → ℝ) :
    signedIntegral (atoms v x) (fun u =>
      signedIntegral (atoms v x) (fun w => kernel (inner ℝ u w))) = energy v x := by
  simp only [atoms_integral, energy, Finset.mul_sum, mul_assoc]

theorem signedIntegral_one (ν : SignedMeasure (Euc d)) :
    signedIntegral ν (fun _ => 1) = ν Set.univ := by
  conv_rhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  simp [signedIntegral, JordanDecomposition.toSignedMeasure]

theorem atoms_admissible {v : Fin n → Euc d} {x : Fin n → ℝ} (hv : ∀ i, ‖v i‖ = 1)
    (hx : (∑ i, x i) = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    Admissible p (atoms v x) := by
  refine ⟨by rw [← signedIntegral_one, atoms_integral]; simpa using hx, ?_,
    (Finset.univ.filter (fun i => 0 < x i)).image v, Finset.card_image_le.trans hpos, ?_⟩
  · have h (y : Fin n → ℝ) : ∀ᵐ w ∂positivePart v y, ‖w‖ = 1 := by
      rw [positivePart, ae_finsetSum_measure_iff]
      exact fun i _ => Measure.ae_smul_measure (by simp [hv]) _
    rw [atoms_split, SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart, ae_add_measure_iff]
    exact ⟨ae_mono Measure.sub_le (h x), ae_mono Measure.sub_le (h (-x))⟩
  · rw [atoms_split, Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart]
    refine ae_mono Measure.sub_le (show ∀ᵐ w ∂positivePart v x,
      w ∈ (Finset.univ.filter (fun i => 0 < x i)).image v from ?_)
    rw [positivePart, ae_finsetSum_measure_iff]
    intro i _
    by_cases hi : 0 < x i
    · apply Measure.ae_smul_measure
      rw [ae_dirac_iff]
      exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
      exact Finset.measurableSet ((Finset.univ.filter (fun i => 0 < x i)).image v)
    · simp [Real.toNNReal_of_nonpos (not_lt.mp hi)]

theorem simplex_attains (hp : 1 ≤ p) (hd : 1 ≤ d) (hpd : p - 1 ≤ d) :
    ∃ ν : SignedMeasure (Euc d), Admissible p ν ∧
      signedIntegral ν (fun u => signedIntegral ν (fun v => kernel (inner ℝ u v))) =
        simplexEnergy p := by
  obtain ⟨v, hv⟩ := simplex_exists hp hd hpd
  refine ⟨atoms v (fun _ => (p : ℝ)⁻¹), atoms_admissible hv.1 ?_ ?_, ?_⟩
  · simp [mul_inv_cancel₀ (show (p : ℝ) ≠ 0 by positivity)]
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [atoms_energy, hv.uniform_energy hp]

end ReLUSimplex
end
