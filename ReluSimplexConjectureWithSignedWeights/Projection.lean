/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Geometry
public import ReluSimplexConjectureWithSignedWeights.Angular
public import Mathlib.Tactic.FinCases
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Projection of a standard Gaussian onto two directions

Characteristic functions identify each ordered pair of projections with
a planar pair of the same correlation, including singular pairs.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real MeasureTheory ProbabilityTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {d : ℕ}

/-- Both projections on the same Gaussian input, in the given order. -/
def pairMap (u v X : Euc d) : Plane :=
  WithLp.toLp 2 ![inner ℝ u X, inner ℝ v X]

theorem pairMap_continuous (u v : Euc d) : Continuous (pairMap u v) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun X : Euc d => ![inner ℝ u X, inner ℝ v X]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem pair_char (u v : Euc d) (t : Plane) :
    charFun ((stdGaussian (Euc d)).map (pairMap u v)) t =
      Complex.exp (-↑‖t 0 • u + t 1 • v‖ ^ 2 / 2) := by
  rw [← charFun_stdGaussian, charFun_apply, charFun_apply,
    integral_map (pairMap_continuous u v).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with X
  have he : inner ℝ (pairMap u v X) t = inner ℝ X (t 0 • u + t 1 • v) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm u X, real_inner_comm v X, PiLp.inner_apply, Fin.sum_univ_two]
    simp [pairMap]
  rw [he]

/-- Each planar direction is a point of the unit circle. -/
def circleVec (a : ℝ) : Plane := WithLp.toLp 2 ![cos a, sin a]

theorem circle_inner (a b : ℝ) :
    inner ℝ (circleVec a) (circleVec b) = cos (a - b) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [circleVec, cos_sub, mul_comm]

theorem circle_ray (a : ℝ) (z : Plane) : inner ℝ (circleVec a) z = ray a z := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [circleVec, ray, mul_comm]

theorem combination_norm (u v : Euc d) (a b : ℝ) (hu : inner ℝ u u = 1)
    (hv : inner ℝ v v = 1) :
    ‖a • u + b • v‖ ^ 2 = a^2 + b^2 + 2*a*b*inner ℝ u v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu, hv, real_inner_comm u v]
  ring

theorem pair_integral (u v : Euc d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a θ : ℝ)
    (hθ : cos θ = inner ℝ u v) :
    (∫ z, max (ray a z) 0 * max (ray (a - θ) z) 0 ∂stdGaussian Plane) =
    ∫ X, max (inner ℝ u X) 0 * max (inner ℝ v X) 0 ∂stdGaussian (Euc d) := by
  have h : (stdGaussian Plane).map (pairMap (circleVec a) (circleVec (a - θ))) =
      (stdGaussian (Euc d)).map (pairMap u v) := by
    apply Measure.ext_of_charFun
    funext t
    rw [pair_char, pair_char, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      combination_norm _ _ _ _ (by simp only [circle_inner, sub_self, cos_zero])
        (by simp only [circle_inner, sub_self, cos_zero]),
      combination_norm _ _ _ _ (unit_self hu) (unit_self hv), circle_inner, sub_sub_cancel, hθ]
  let F : Plane → ℝ := fun x => max (x 0) 0 * max (x 1) 0
  have hi := congrArg (fun μ : Measure Plane => ∫ z, F z ∂μ) h
  rw [integral_map (pairMap_continuous _ _).aemeasurable (by unfold F; fun_prop),
    integral_map (pairMap_continuous _ _).aemeasurable (by unfold F; fun_prop)] at hi
  simp only [F, pairMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    circle_ray] at hi
  exact hi

end ReLUSimplex
end
