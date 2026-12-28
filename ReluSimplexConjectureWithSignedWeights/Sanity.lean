/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Attainment
public import ReluSimplexConjectureWithSignedWeights.FiniteTargets
public import ReluSimplexConjectureWithSignedWeights.SharpRates
public import ReluSimplexConjectureWithSignedWeights.Optimum
public import ReluSimplexConjectureWithSignedWeights.LimitLoss
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Examples for the signed simplex statements

The tests use unit vectors on the real line, a point mass, and a symmetric law on
the two ends of the sphere. The witnesses instantiate the hypotheses independently
of the energy bounds.
-/

@[expose] public section

noncomputable section
namespace ReLUSimplex.Sanity

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation "e₁" => (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
local notation "δ" => Measure.toSignedMeasure (Measure.dirac e₁)
local notation "singleV" => (fun _ : Fin 1 => e₁)
local notation "singleX" => (fun _ : Fin 1 => (1 : ℝ))
local notation "pairV" => (![e₁, -e₁] : Fin 2 → Euc 1)

private theorem unit_norm : ‖e₁‖ = 1 := by simp

theorem kernel_one : kernel 1 = 1 / 2 := by
  simp [kernel]
  field_simp [Real.pi_ne_zero]

theorem kernel_antipodes : kernel (-1) ≠ 1 / 2 := by
  norm_num [kernel]

theorem energy_one : simplexEnergy 1 = 1 / 2 := rfl

theorem energy_two : simplexEnergy 2 ≠ 1 / 2 := by
  have h : kernel (-1) = 0 := by norm_num [kernel]
  norm_num [simplexEnergy, kernel_one, h]

theorem point_energy : energy singleV singleX = 1 / 2 := by
  simp [energy, kernel_one]

theorem point_energy_ne_zero : energy singleV singleX ≠ 0 := by
  rw [point_energy]
  norm_num

theorem point_simplex : Simplex singleV :=
  ⟨fun _ => unit_norm, fun i j h => (h (Subsingleton.elim i j)).elim⟩

theorem antipodal_simplex : Simplex pairV := by
  constructor
  · intro i
    fin_cases i <;> simp
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [real_inner_self_eq_norm_sq, unit_norm] at *

theorem coincident_not_simplex : ¬ Simplex (fun _ : Fin 2 => e₁) := by
  intro h
  have he := h.2 0 1 (by decide)
  norm_num [real_inner_self_eq_norm_sq, unit_norm] at he

theorem point_atoms : atoms singleV singleX = δ := by simp [atoms]

private theorem point_mass : δ Set.univ = 1 := by simp [Measure.real]

theorem point_atoms_nonzero : atoms singleV singleX ≠ 0 := by
  rw [point_atoms]
  intro h
  have hm := point_mass
  rw [h] at hm
  simp at hm

private theorem point_jordan : (δ).toJordanDecomposition =
    (⟨Measure.dirac e₁, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition (Euc 1)) := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure]

theorem admissible_point : Admissible 1 δ := by
  refine ⟨point_mass, ?_, {e₁}, le_of_eq (Finset.card_singleton _), ?_⟩
  · simp [SignedMeasure.totalVariation, point_jordan]
  · simp [point_jordan]

theorem zero_not_admissible : ¬ Admissible 1 (0 : SignedMeasure (Euc 1)) := by
  intro h
  simpa using h.1

theorem integral_point : signedIntegral δ (fun v => ‖v‖) = 1 := by
  simp [signedIntegral, point_jordan]

theorem integral_point_nonzero : signedIntegral δ (fun v => ‖v‖) ≠ 0 :=
  integral_point.trans_ne one_ne_zero

theorem extremal_point : Extremal 1 δ := by
  refine ⟨singleV, point_simplex, 0, le_rfl, fun _ => rfl, ?_⟩
  simp [atoms]

theorem zero_not_extremal : ¬ Extremal 1 (0 : SignedMeasure (Euc 1)) := by
  rintro ⟨u, _, τ, _, hτ, he⟩
  have ht := hτ (by decide)
  simp [ht, atoms] at he
  have hm := congrArg (fun ν : SignedMeasure (Euc 1) => ν Set.univ) he
  simp [Measure.real] at hm

theorem identity_penrose : Penrose (M := 2) 1 1 := by simp [Penrose]

theorem zero_not_identity_inverse : ¬ Penrose (M := 2) 1 0 := by simp [Penrose]

theorem unbounded_box : InBox ∞ singleX := Or.inl rfl

theorem zero_box_excludes_one : ¬ InBox 0 singleX := by simp [InBox]

theorem mean_zero_box : clippedMean 2 1 1 0 = 0 := by simp [clippedMean]

theorem mean_no_box : clippedMean 2 1 1 ∞ ≠ 0 := by
  simp [clippedMean, energy_one, Real.pi_ne_zero]

theorem limit_zero_coefficients : limitLoss 3 1 pairV 0 = 3 := by simp [limitLoss, energy]

theorem limit_nonzero : limitLoss 3 1 pairV 0 ≠ 0 := by
  rw [limit_zero_coefficients]
  norm_num

theorem same_network : loss singleV singleX singleV singleX = 0 := by simp [loss]

theorem same_network_ne_one : loss singleV singleX singleV singleX ≠ 1 := by
  rw [same_network]
  exact zero_ne_one

theorem zero_box_best : bestLoss 1 singleV 0 0 false = 0 := by
  unfold bestLoss
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨singleV, 0, point_simplex.1, by simp, by simp [InBox], by simp [loss]⟩
  · rintro r ⟨v, b, _, _, _, rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _

theorem zero_box_best_ne_one : bestLoss 1 singleV 0 0 false ≠ 1 := by
  rw [zero_box_best]
  exact zero_ne_one

local notation "endsLaw" =>
  ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac e₁ + Measure.dirac (-e₁)))

theorem direction_signs : DirectionLaw endsLaw 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · apply Measure.ae_smul_measure
    simp [ae_add_measure_iff]
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
        (integrable_dirac (by simp))]
    simp
  · intro u hu
    simp only [Nat.cast_one, Real.sqrt_one, div_one]
    apply csInf_le
    · exact ⟨0, fun _ hx => hx.1.le⟩
    refine ⟨two_pos, ?_⟩
    have h := abs_real_inner_le_norm u e₁
    rw [hu, unit_norm, one_mul] at h
    have hsq : (inner ℝ u e₁) ^ 2 / 2 ^ 2 ≤ 1 / 2 := by
      nlinarith [sq_abs (inner ℝ u e₁), abs_nonneg (inner ℝ u e₁)]
    have he := (Real.exp_le_exp.mpr hsq).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
        (integrable_dirac (by simp)), integral_dirac, integral_dirac, inner_neg_right, neg_sq]
    norm_num [smul_eq_mul] at he ⊢
    linarith

theorem zero_not_direction_law : ¬ DirectionLaw (0 : Measure (Euc 1)) 2 := by
  intro h
  simpa using h.1

/-! ## Hypothesis witnesses -/

theorem gaussian_kernel_nonvacuous :
    ∃ d : ℕ, ∃ _ : 1 ≤ d, ∃ u v : Euc d, ∃ _ : ‖u‖ = 1, ∃ _ : ‖v‖ = 1, True :=
  ⟨1, le_rfl, e₁, -e₁, unit_norm, by simp, trivial⟩

theorem positive_weights_nonvacuous :
    ∃ p n d : ℕ, ∃ _ : 1 ≤ p, ∃ _ : 1 ≤ d, ∃ (v : Fin n → Euc d) (x : Fin n → ℝ),
    ∃ _ : ∀ i, ‖v i‖ = 1, ∃ _ : (∑ i, x i) = 1,
    ∃ _ : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p, True := by
  refine ⟨1, 2, 1, le_rfl, le_rfl, pairV, ![2, -1], antipodal_simplex.1, ?_, ?_, trivial⟩
  · norm_num [Fin.sum_univ_two]
  · norm_num [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

theorem list_equality_nonvacuous :
    ∃ p n d : ℕ, ∃ _ : 1 ≤ p, ∃ _ : 1 ≤ d, ∃ (v : Fin n → Euc d) (x : Fin n → ℝ),
    ∃ _ : ∀ i, ‖v i‖ = 1, ∃ _ : (∑ i, x i) = 1,
    ∃ _ : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p, True :=
  positive_weights_nonvacuous

set_option linter.unusedVariables false in
theorem gaussian_energy_nonvacuous :
    ∃ n d : ℕ, ∃ _ : 1 ≤ d, ∃ (v : Fin n → Euc d) (x : Fin n → ℝ),
      ∃ _ : ∀ i, ‖v i‖ = 1, True :=
  ⟨1, 1, le_rfl, singleV, singleX, point_simplex.1, trivial⟩

theorem signed_bound_nonvacuous :
    ∃ p d : ℕ, ∃ _ : 1 ≤ p, ∃ _ : 1 ≤ d, ∃ ν : SignedMeasure (Euc d),
      ∃ _ : Admissible p ν, True :=
  ⟨1, 1, le_rfl, le_rfl, δ, admissible_point, trivial⟩

theorem attainment_nonvacuous : ∃ p d : ℕ, ∃ _ : 1 ≤ p, ∃ _ : 1 ≤ d, True :=
  ⟨2, 1, by decide, le_rfl, trivial⟩

theorem strict_decrease_nonvacuous : ∃ p q : ℕ, ∃ _ : 1 ≤ p, ∃ _ : p < q, True :=
  ⟨1, 2, le_rfl, by decide, trivial⟩

theorem frame_objective_nonvacuous :
    ∃ M d : ℕ, ∃ _ : 2 ≤ M, ∃ _ : 1 ≤ d, ∃ v : Fin M → Euc d,
      ∃ _ : ∀ i, ‖v i‖ = 1, True :=
  ⟨2, 1, le_rfl, le_rfl, fun _ => e₁, fun _ => unit_norm, trivial⟩

set_option linter.unusedVariables false in
theorem clipped_optimum_nonvacuous :
    ∃ M p d : ℕ, ∃ _ : 2 ≤ M, ∃ _ : 1 ≤ p, ∃ _ : p ≤ M, ∃ _ : 1 ≤ d,
      ∃ _ : p - 1 ≤ d, ∃ C μ : ℝ, ∃ _ : μ ≠ 0, ∃ B : ℝ≥0∞, True :=
  ⟨2, 2, 1, le_rfl, by decide, le_rfl, le_rfl, le_rfl, 1, -1, by norm_num, ∞, trivial⟩

theorem finite_targets_nonvacuous :
    ∃ M N d : ℕ, ∃ _ : 2 ≤ M, ∃ _ : M < N, ∃ _ : M - 1 ≤ d,
    ∃ A σ μ t : ℝ, ∃ _ : 0 < A, ∃ _ : 0 < σ, ∃ _ : μ ≠ 0, ∃ _ : 0 < t,
    ∃ (W : Measure (Euc d)) (P : Measure ℝ), ∃ _ : DirectionLaw W σ,
    ∃ _ : P Set.univ = 1, ∃ _ : ∀ᵐ a ∂P, |a| ≤ A, ∃ _ : (∫ a, a ∂P) = μ, True :=
  ⟨2, 3, 1, le_rfl, by decide, le_rfl, 1, 2, 1, 3, one_pos, two_pos, one_ne_zero,
    by norm_num, endsLaw, Measure.dirac 1, direction_signs, by simp, by simp, by simp, trivial⟩

theorem sharp_rates_nonvacuous :
    ∃ M N d : ℕ, ∃ _ : 2 ≤ M, ∃ _ : M < N, ∃ _ : Even d, ∃ _ : 2 * M ≤ d, True :=
  ⟨2, 3, 4, le_rfl, by decide, ⟨2, rfl⟩, le_rfl, trivial⟩

end ReLUSimplex.Sanity
end
