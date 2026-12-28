/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Dual
public import ReluSimplexConjectureWithSignedWeights.Finite

/-!
# Strictness for two distinct, nonantipodal positive sites

The normalized difference and sum of the sites give orthonormal axes.
In these coordinates both sites attain the maximum of the tilted test.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {u v : Euc d}

theorem simplexEnergy_two : simplexEnergy 2 = 1/4 := by
  norm_num [simplexEnergy, kernel_neg_one, kernel_one]

theorem orthogonal_disk {e f : Euc d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : inner ℝ e f = 0)
    (hv : ‖v‖ = 1) : inner ℝ e v ^ 2 + inner ℝ f v ^ 2 ≤ 1 := by
  have h := sq_nonneg ‖v - (inner ℝ e v • e + inner ℝ f v • f)‖
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, unit_self he, unit_self hf, unit_self hv,
    real_inner_comm e f, real_inner_comm e v, real_inner_comm f v, ho] at h
  linarith

theorem pair_coordinates (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) (hn : u ≠ -v) :
    ∃ e f : Euc d, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℝ e f = 0 ∧
      ∃ s : ℝ, s ∈ Set.Ioo (0:ℝ) 1 ∧ inner ℝ f u = s ∧ inner ℝ f v = s ∧
        (inner ℝ e u)^2 + s^2 = 1 ∧ (inner ℝ e v)^2 + s^2 = 1 := by
  have ha : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb : 0 < ‖u + v‖ := norm_pos_iff.mpr (by simpa using sub_ne_zero.mpr hn)
  have h₁ := norm_sub_sq_real u v
  have h₂ := norm_add_sq_real u v
  rw [hu,hv] at h₁ h₂
  let e := ‖u-v‖⁻¹ • (u-v)
  let f := ‖u+v‖⁻¹ • (u+v)
  have he : ‖e‖ = 1 := by
    unfold e; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_cancel₀ ha.ne']
  have hf : ‖f‖ = 1 := by
    unfold f; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le, inv_mul_cancel₀ hb.ne']
  refine ⟨e,f,he,hf,?_,‖u+v‖/2,⟨by positivity, ?_⟩,?_,?_,?_,?_⟩
  · unfold e f
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      unit_self hu, unit_self hv, real_inner_comm u v]
    ring
  · nlinarith [sq_pos_of_pos ha]
  · unfold f
    rw [real_inner_smul_left, inner_add_left, unit_self hu, real_inner_comm u v]
    field_simp
    linarith
  · unfold f
    rw [real_inner_smul_left, inner_add_left, unit_self hv]
    field_simp
    linarith
  · have h : inner ℝ e u = ‖u-v‖/2 := by
      unfold e
      rw [real_inner_smul_left, inner_sub_left, unit_self hu, real_inner_comm u v]
      field_simp
      linarith
    rw [h]
    linarith
  · have h : inner ℝ e v = -(‖u-v‖/2) := by
      unfold e
      rw [real_inner_smul_left, inner_sub_left, unit_self hv]
      field_simp
      linarith
    rw [h]
    linarith

theorem pair_strict (hd : 1 ≤ d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (hn : u ≠ -v) (ρ : SignedMeasure (Euc d)) (hm : ρ Set.univ = 1)
    (hρ : ∀ᵐ w ∂ρ.totalVariation, ‖w‖ = 1)
    (hpos : ∀ᵐ w ∂ρ.toJordanDecomposition.posPart, w = u ∨ w = v) :
    simplexEnergy 2 < signedIntegral ρ (fun a => signedIntegral ρ (fun b => kernel (inner ℝ a b))) := by
  obtain ⟨e,f,he,hf,ho,s,hs,hu₁,hv₁,hu₂,hv₂⟩ := pair_coordinates hu hv hne hn
  rw [simplexEnergy_two]
  refine (tilt_gap hs).trans_le (probe_bound hd he hf (tilt s) _ ρ hm hρ ?_ ?_).1
  · filter_upwards [hpos] with w hw
    rcases hw with rfl|rfl
    · rw [potential, hu₁, cap_boundary ⟨hs.1.le,hs.2.le⟩ hu₂]
    · rw [potential, hv₁, cap_boundary ⟨hs.1.le,hs.2.le⟩ hv₂]
  · exact fun _ hw => disk_support ⟨hs.1.le,hs.2⟩ (orthogonal_disk he hf ho hw)

end ReLUSimplex
end
