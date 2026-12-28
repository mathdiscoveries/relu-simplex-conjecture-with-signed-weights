/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Root

/-!
# Kernel comparison by even moments

For a zero-mass finite functional on correlations, divide its value on
the radially scaled kernel by the scale. The derivative of this quotient
is expressed through the square-root deficit. The first moment determines
the limit at zero.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Filter Topology Set

theorem radial_comparison {ι : Type} [Fintype ι] (w t : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 1) (h₀ : ∑ i, w i = 0)
    (h₁ : 0 ≤ ∑ i, w i * t i)
    (c : ℝ) (hroot : ∀ r : ℝ, 0 < r → r < 1 →
      c * r^2 * (2 * π) < ∑ i, w i * (1 - √(1 - (r * t i)^2))) :
    c < ∑ i, w i * kernel (t i) := by
  let F := fun r => ∑ i, w i * kernel (r * t i)
  let D := fun r => ∑ i, w i * (slopeK (r * t i) * t i)
  have hF (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : HasDerivAt F (D r) r := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    have h : r * t i ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by nlinarith [(ht i).1], by nlinarith [(ht i).2]⟩
    simpa only [one_mul, Function.comp_def] using
      ((kernel_deriv h).comp r ((hasDerivAt_id' r).mul_const (t i))).const_mul (w i)
  have hlim : Tendsto (fun r => F r / r) (𝓝[>] 0) (𝓝 (D 0)) := by
    have hz : F 0 = 0 := by simp [F, ← Finset.sum_mul, h₀]
    simpa only [hz, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul] using
      (hF 0 le_rfl zero_lt_one).tendsto_slope_zero_right
  have hd : 0 ≤ D 0 := by
    simp only [D, zero_mul, mul_left_comm (w _) (slopeK 0), ← Finset.mul_sum]
    exact mul_nonneg (slopeK_nonneg _) h₁
  have hl : Tendsto (fun r => F r / r - c * r) (𝓝[>] 0) (𝓝 (D 0)) := by
    simpa using hlim.sub ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul c)
  have hmono : StrictMonoOn (fun r => F r / r - c * r) (Ioc (0 : ℝ) 1) := by
    have hc : Continuous F := by
      unfold F
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_kernel.comp (continuous_id.mul continuous_const))
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) ((hc.continuousOn.div continuousOn_id
      (fun _ h => h.1.ne')).sub (continuousOn_const.mul continuousOn_id))
    rw [interior_Ioc]
    intro r hr
    obtain ⟨hr, hr'⟩ := hr
    erw [((hF r hr.le hr').div (hasDerivAt_id r) hr.ne').sub
      ((hasDerivAt_id r).const_mul c) |>.deriv, id_eq, mul_one, mul_one]
    rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hr)]
    let z := fun i => (r * t i)^2
    have he : (D r * r - F r) * (2 * π) = ∑ i, w i * (1 - √(1 - z i)) := by
      have ha : ∑ i, w i * (1 - √(1 - z i)) = ∑ i, w i * (-√(1 - z i)) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h₀, zero_sub, mul_neg,
          Finset.sum_neg_distrib]
      rw [ha]
      unfold D F
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold slopeK kernel z
      field_simp
      ring
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2 * π)
    rw [he]
    exact hroot r hr hr'
  have hhalf : (1/2 : ℝ) ∈ Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have hlow : D 0 ≤ F (1/2) / (1/2) - c * (1/2) := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hr hl
    exact (hmono ⟨hr, le_trans (le_of_lt hl) hhalf.2⟩ hhalf hl).le
  have hh := (hd.trans hlow).trans_lt
    (hmono hhalf ⟨by norm_num, le_rfl⟩ (by norm_num))
  simpa [F] using sub_pos.mp hh

theorem kernel_comparison {ι : Type} [Fintype ι] (w t : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 1) (h₀ : ∑ i, w i = 0)
    (h₁ : 0 ≤ ∑ i, w i * t i)
    (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ ∑ i, w i * (t i ^ 2)^k)
    (h₂ : 0 < ∑ i, w i * (t i ^ 2)^2) :
    0 < ∑ i, w i * kernel (t i) := by
  refine radial_comparison w t ht h₀ h₁ 0 (fun r hr hr' => ?_)
  rw [zero_mul, zero_mul]
  let z := fun i => (r * t i)^2
  have hz (i : ι) : z i ∈ Icc (0:ℝ) 1 := by
    have hl : -1 < r * t i := by nlinarith [(ht i).1]
    have hu : r * t i < 1 := by nlinarith [(ht i).2]
    exact ⟨sq_nonneg _, by unfold z; nlinarith⟩
  have hscale (k : ℕ) :
      (∑ i, w i * z i ^ k) = (r^2)^k * ∑ i, w i * (t i ^ 2)^k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold z; rw [mul_pow, mul_pow, mul_left_comm]
  have hroot := root_deficit_pos w hz
    (fun k hk => by rw [hscale]; exact mul_nonneg (by positivity) (hw k hk))
    (by rw [hscale]; exact mul_pos (by positivity) h₂)
  exact hroot

end ReLUSimplex
end
