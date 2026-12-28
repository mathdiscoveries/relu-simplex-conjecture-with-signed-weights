/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Projection

/-!
# Gaussian expectations for ReLU networks

We average the planar representation over rotations and apply Fubini using
the finite second moment of the planar radius. Expanding a finite square
then gives the list identity without a sign restriction.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem plane_coord (i : Fin 2) :
    (∫ z, (z i)^2 ∂stdGaussian Plane) = 1 := by
  have hv := variance_eval_multivariateGaussian (μ := (0 : Plane))
    (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one i
  rw [multivariateGaussian_zero_one, variance_eq_integral (by fun_prop)] at hv
  have hz : (∫ z, z i ∂stdGaussian Plane) = 0 :=
    integral_strongDual_stdGaussian (EuclideanSpace.proj i)
  simpa [hz] using hv

theorem plane_radius :
    (∫ z, ((z 0)^2 + (z 1)^2) ∂stdGaussian Plane) = 2 := by
  have ha (i : Fin 2) : Integrable (fun z : Plane => (z i)^2) (stdGaussian Plane) :=
    .of_integral_ne_zero (by rw [plane_coord]; norm_num)
  rw [integral_add (ha 0) (ha 1), plane_coord, plane_coord]
  norm_num

theorem rotation_average (θ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    (∫ a in Set.Ioc 0 (2 * π), ∫ z, max (ray a z) 0 * max (ray (a - θ) z) 0
      ∂stdGaussian Plane) = sin θ + (π - θ) * cos θ := by
  let F := fun (z : Plane) (a : ℝ) => max (ray a z) 0 * max (ray (a - θ) z) 0
  let μ := volume.restrict (Set.Ioc 0 (2 * π))
  have hf (z : Plane) : (∫ a, F z a ∂μ) =
      ((z 0)^2 + (z 1)^2) * ((sin θ + (π - θ) * cos θ) / 2) := ray_integral θ hθ hπ z
  have hi : Integrable (Function.uncurry F) ((stdGaussian Plane).prod μ) := by
    refine (integrable_prod_iff (by unfold Function.uncurry F ray; fun_prop)).mpr ⟨?_, ?_⟩
    · filter_upwards with z
      exact Continuous.integrableOn_Ioc (by unfold Function.uncurry F ray; fun_prop)
    · have hn (z : Plane) (a : ℝ) : ‖F z a‖ = F z a :=
        Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      simp only [Function.uncurry_apply_pair, hn, hf]
      exact Integrable.mul_const (Integrable.of_integral_ne_zero (by rw [plane_radius]; norm_num)) _
  rw [← integral_integral_swap hi]
  simp_rw [hf]
  rw [integral_mul_const, plane_radius]
  ring

set_option linter.unusedVariables false in
/-- Kernel identity for two unit ReLU features, including parallel and antipodal inputs. -/
theorem gaussian_kernel (d : ℕ) (hd : 1 ≤ d) (u v : Euc d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ X, max (inner ℝ u X) 0 * max (inner ℝ v X) 0 ∂stdGaussian (Euc d)) =
      kernel (inner ℝ u v) := by
  have ht := unit_inner hu hv
  have he := Real.cos_arccos ht.1 ht.2
  have h := rotation_average _ (arccos_nonneg (inner ℝ u v)) (arccos_le_pi _)
  simp_rw [fun a => pair_integral u v hu hv a _ he] at h
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul,
    sin_arccos, he] at h
  rw [mul_comm (π - arccos _)] at h
  exact (eq_div_iff (by positivity : (2 : ℝ) * π ≠ 0)).mpr ((mul_comm _ _).trans h)

theorem relu_product_integrable {d : ℕ} {u v : Euc d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Integrable (fun X => max (inner ℝ u X) 0 * max (inner ℝ v X) 0)
      (stdGaussian (Euc d)) := by
  have h (w : Euc d) (hw : ‖w‖ = 1) :
      MemLp (fun X => max (inner ℝ w X) 0) 2 (stdGaussian (Euc d)) := by
    refine IsGaussian.memLp_two_id.norm.mono' (by fun_prop) ?_
    filter_upwards with X
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (by simpa [hw] using abs_real_inner_le_norm w X))
      (norm_nonneg _)
  exact (h u hu).integrable_mul (h v hv)

/-- The second moment of any finite weighted sum of unit ReLU features is its
kernel energy. This also identifies the energy without a mass or sign condition. -/
theorem gaussian_energy (n d : ℕ) (hd : 1 ≤ d) (v : Fin n → Euc d)
    (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1) :
    (∫ X, (∑ i, x i * max (inner ℝ (v i) X) 0) ^ 2 ∂stdGaussian (Euc d)) = energy v x := by
  let f := fun (i : Fin n) (X : Euc d) => max (inner ℝ (v i) X) 0
  let F := fun i j X => x i * x j * (f i X * f j X)
  have hi (i j : Fin n) : Integrable (F i j) (stdGaussian (Euc d)) :=
    (relu_product_integrable (hv i) (hv j)).const_mul _
  have h (X : Euc d) : (∑ i, x i * f i X)^2 = ∑ i, ∑ j, F i j X := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      mul_mul_mul_comm _ _ _ _
  change (∫ X, (∑ i, x i * f i X)^2 ∂stdGaussian (Euc d)) = _
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F f
  rw [integral_const_mul, gaussian_kernel d hd _ _ (hv i) (hv j)]

end ReLUSimplex
end
