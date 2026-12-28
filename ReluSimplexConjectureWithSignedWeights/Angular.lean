/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angular integral for a pair of rectified cosines

The integration interval on which both cosines are positive may be empty.
The endpoint formulas therefore also apply to parallel and antipodal directions.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real MeasureTheory Set
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Product of the rectified projections at angular separation θ on the unit circle. -/
def arc (θ x : ℝ) := max (cos x) 0 * max (cos (x - θ)) 0

theorem arc_integral (θ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ π) (a : ℝ) :
    (∫ x in a..a + 2 * π, arc θ x) = (sin θ + (π - θ) * cos θ) / 2 := by
  have hper : Function.Periodic (arc θ) (2 * π) := by
    intro x
    unfold arc
    rw [cos_add_two_pi, add_sub_right_comm, cos_add_two_pi]
  have hc (a b : ℝ) : IntervalIntegrable (arc θ) volume a b :=
    Continuous.intervalIntegrable (by unfold arc; fun_prop) a b
  rw [hper.intervalIntegral_add_eq a (-(π / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc _ (π / 2)) (hc _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hc _ (θ - π / 2)) (hc _ _)]
  have hz₁ : (∫ x in -(π / 2)..θ - π / 2, arc θ x) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)]
    intro x hx
    have hn : cos (x - θ) ≤ 0 := by
      rw [← cos_neg]
      exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hx.2]) (by linarith [hx.1])
    simp [arc, max_eq_right hn]
  have hz₂ : (∫ x in π / 2..-(π / 2) + 2 * π, arc θ x) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)]
    intro x hx
    have hn := cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2])
    simp [arc, max_eq_right hn]
  rw [hz₁, hz₂, zero_add, add_zero]
  have he : EqOn (arc θ) (fun x => cos x * cos (x - θ)) (uIcc (θ - π / 2) (π / 2)) := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    rw [arc, max_eq_left (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2),
      max_eq_left (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1])
        (by linarith [hx.2]))]
  let f := fun x => (sin x * cos (x - θ) + x * cos θ) / 2
  have hf (x : ℝ) : HasDerivAt f (cos x * cos (x - θ)) x := by
    have hd := (((Real.hasDerivAt_sin x).mul ((hasDerivAt_id' x).sub_const θ).cos).add
      ((hasDerivAt_id' x).mul_const (cos θ))).div_const 2
    convert hd using 1
    have hh := Real.cos_sub x (x - θ)
    rw [sub_sub_cancel] at hh
    linarith
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold f
  rw [sin_pi_div_two, cos_pi_div_two_sub, sub_right_comm θ (π / 2) θ, sub_self,
    zero_sub, cos_neg, cos_pi_div_two]
  ring

/-- Projection onto the planar unit vector of argument x. -/
def ray (x : ℝ) (z : Plane) : ℝ := cos x * z 0 + sin x * z 1

theorem ray_integral (θ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ π) (z : Plane) :
    (∫ x in Set.Ioc 0 (2 * π), max (ray x z) 0 * max (ray (x - θ) z) 0) =
      ((z 0)^2 + (z 1)^2) * ((sin θ + (π - θ) * cos θ) / 2) := by
  let w : ℂ := ⟨z 0, z 1⟩
  have hr (x : ℝ) : ray x z = ‖w‖ * cos (x - w.arg) := by
    rw [cos_sub, mul_add, mul_left_comm ‖w‖, Complex.norm_mul_cos_arg,
      mul_left_comm ‖w‖, Complex.norm_mul_sin_arg]
    rfl
  have he (x : ℝ) : max (ray x z) 0 * max (ray (x - θ) z) 0 =
      ‖w‖ ^ 2 * arc θ (x - w.arg) := by
    rw [hr, hr, sub_right_comm x θ, arc, sq,
      mul_mul_mul_comm ‖w‖ ‖w‖, mul_max_of_nonneg _ _ (norm_nonneg w),
      mul_max_of_nonneg _ _ (norm_nonneg w), mul_zero]
  rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * π)]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    show 2 * π - w.arg = 0 - w.arg + 2 * π by ring, arc_integral θ hθ hπ,
    Complex.sq_norm, Complex.normSq_apply]
  simp [w, sq]

end ReLUSimplex
end
