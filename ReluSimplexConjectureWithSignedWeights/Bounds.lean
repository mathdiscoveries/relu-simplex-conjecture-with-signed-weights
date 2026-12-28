/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Deficit
public import ReluSimplexConjectureWithSignedWeights.Two
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The positive-entry bound

The scaled kernel difference divided by the scale becomes monotone after
a linear correction for the first moment. Its limit at zero pays for that
correction at every scale up to one.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Filter Topology Set
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)

theorem radial_interval {ι : Type} [Fintype ι] (w t : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 1) (h₀ : ∑ i, w i = 0)
    {H : ℝ} (h₁ : ∑ i, w i * t i = H) (hh : 0 ≤ H)
    (hroot : ∀ r : ℝ, 0 < r → r < 1 →
      -(r^2*H) ≤ ∑ i, w i * (1 - √(1 - (r * t i)^2)))
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    H/4 ≤ (∑ i, w i * kernel (u*t i))/u + H/5*u ∧
    (∑ i, w i * kernel (u*t i))/u + H/5*u ≤ (∑ i, w i * kernel (t i)) + H/5 := by
  let c := -(H/5)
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
  have hd : D 0 = H/4 := by
    simp only [D, zero_mul, mul_left_comm (w _) (slopeK 0), ← Finset.mul_sum,h₁]
    rw [slopeK,arccos_zero]
    field_simp
    ring
  have hl : Tendsto (fun r => F r / r - c * r) (𝓝[>] 0) (𝓝 (D 0)) := by
    simpa using hlim.sub ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul c)
  have hmono : MonotoneOn (fun r => F r / r - c * r) (Ioc (0 : ℝ) 1) := by
    have hc : Continuous F := by
      unfold F
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_kernel.comp (continuous_id.mul continuous_const))
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _) ((hc.continuousOn.div continuousOn_id
      (fun _ h => h.1.ne')).sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · rw [interior_Ioc]
      intro r hr
      exact (((hF r hr.1.le hr.2).differentiableAt.div differentiableAt_id hr.1.ne').sub
        (differentiableAt_const c |>.mul differentiableAt_id)).differentiableWithinAt
    rw [interior_Ioc]
    intro r hr
    obtain ⟨hr, hr'⟩ := hr
    erw [((hF r hr.le hr').div (hasDerivAt_id r) hr.ne').sub
      ((hasDerivAt_id r).const_mul c) |>.deriv, id_eq, mul_one, mul_one]
    rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hr)]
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
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2 * π)
    rw [he]
    refine le_trans ?_ (hroot r hr hr')
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (show 5 ≤ 2*π by linarith [pi_gt_three])
      (mul_nonneg (sq_nonneg r) hh)]
  have hlow : D 0 ≤ F u/u - c*u := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hu.1)] with r hr hl
    exact hmono ⟨hr,le_trans (le_of_lt hl) hu.2⟩ hu (le_of_lt hl)
  have hhi := hmono hu ⟨zero_lt_one,le_rfl⟩ hu.2
  rw [hd] at hlow
  simpa [F,c] using And.intro hlow hhi

variable {n p d : ℕ} {x : Fin n → ℝ} {v : Fin n → Euc d}

theorem scaled_finite (hp : 3 ≤ p) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1)
    (hc : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    let m := (p:ℝ)-1
    let H := ‖∑ i, x i • v i‖^2
    let F := (∑ i, ∑ j, x i*x j*kernel (u*inner ℝ (v i) (v j))) -
      (kernel (u*1)+m*kernel (u*(-1/m)))/p
    H/4 ≤ F/u + H/5*u ∧ F/u + H/5*u ≤ energy v x - simplexEnergy p + H/5 := by
  let s := -1 / ((p : ℝ)-1)
  let I := Option (Option (Fin n × Fin n))
  let w : I → ℝ
    | none => -1 / p
    | some none => -((p : ℝ)-1) / p
    | some (some (i,j)) => x i * x j
  let t : I → ℝ
    | none => 1
    | some none => s
    | some (some (i,j)) => inner ℝ (v i) (v j)
  have hp' : (0 : ℝ) < p := by positivity
  have hm : (0 : ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have he (f : ℝ → ℝ) : (∑ i, w i * f (t i)) =
      (∑ i, ∑ j, x i * x j * f (inner ℝ (v i) (v j))) -
        (f 1 + ((p : ℝ)-1) * f s) / p := by
    dsimp only [I, w, t]
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
    dsimp
    ring
  have ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1 := by
    rintro (_ | _ | ⟨i,j⟩)
    · exact ⟨by norm_num, le_rfl⟩
    · have hh := angle_bounds (p := p) (by omega)
      exact ⟨hh.1, hh.2.le⟩
    · exact unit_inner (hv i) (hv j)
  have h₀ : ∑ i, w i = 0 := by
    have hh := he (fun _ => 1)
    simp only [mul_one, ← Finset.mul_sum, hx] at hh
    rw [hh, add_sub_cancel, div_self hp'.ne', sub_self]
  have h₁ : ∑ i, w i * t i = ‖∑ i, x i • v i‖^2 := by
    rw [he (fun a => a), ← weighted_norm]
    have hs : 1 + ((p : ℝ)-1) * s = 0 := by unfold s; field_simp; ring
    rw [hs, zero_div, sub_zero]
  have hh := radial_interval w t ht h₀ h₁ (sq_nonneg _) (fun r hr hr' => by
    rw [he (fun a => 1-√(1-(r*a)^2))]
    have h := signed_root hp hv hx hc hr hr'
    dsimp only [s] at *
    linarith only [h]) hu
  rw [he (fun a => kernel (u*a)),he] at hh
  dsimp only
  rw [simplexEnergy,ite_eq_right (by omega)]
  exact hh

/-- The positive-entry bound for finite real lists, including the precise equality test
when the number of slots is the budget. The one-slot off-diagonal test is vacuous. -/
theorem positive_weights (p n d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (v : Fin n → Euc d) (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (hx : (∑ i, x i) = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    simplexEnergy p ≤ energy v x ∧
      (n = p → (energy v x = simplexEnergy p ↔ (∀ i, x i = (p : ℝ)⁻¹) ∧
        (∀ i j, i ≠ j → inner ℝ (v i) (v j) = -1 / ((p : ℝ) - 1)))) := by
  constructor
  · by_cases h : p = 1
    · subst p; exact (one_budget hd hv hx hpos).1
    by_cases h' : p = 2
    · subst p
      simpa only [atoms_energy] using (two_signed_bound hd _ (atoms_admissible hv hx hpos)).1
    obtain ⟨h₁,h₂⟩ := scaled_finite (by omega : 3 ≤ p) hv hx hpos
      (u := 1) ⟨zero_lt_one,le_rfl⟩
    linarith only [h₁,h₂,sq_nonneg ‖∑ i, x i • v i‖]
  · rintro rfl
    rw [(full_slots hp hd hv hx).2]
    exact and_congr_right fun _ => ⟨fun h => h.2,fun h => ⟨hv,h⟩⟩

end ReLUSimplex
end
